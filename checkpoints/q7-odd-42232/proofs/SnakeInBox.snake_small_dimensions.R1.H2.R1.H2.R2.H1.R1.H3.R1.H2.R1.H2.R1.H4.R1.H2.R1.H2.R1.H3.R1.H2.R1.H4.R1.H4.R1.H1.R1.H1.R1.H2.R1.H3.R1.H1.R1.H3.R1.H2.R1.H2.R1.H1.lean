import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456132 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (lf 58827831894059) (lf 127008023044291) (lf 130857387704486)) (node (node (lf 1695889) (lf 2031749) (lf 1695889) (lf 1695889)) (lf 3557187603) (lf 16040845519) (lf 140203773452463)) (node (node (lf 48932092846103) (lf 17046839422) (lf 48932092846103) (lf 48932092846103)) (lf 12416639145) (lf 53332287348809) (lf 3350935)) (node (node (lf 15100813469) (lf 126457259802696) (lf 15100813469) (lf 15100813469)) (lf 12819292319) (lf 123710025162959) (lf 3359031))) (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020251173) (lf 972888033719779464) (lf 13355938164155175485482)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 33538930286643) (lf 5704933395) (lf 2007267)) (node (node (lf 120407194837147) (lf 100066832859176) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 1008925627905638600) (lf 3211535)) (node (node (lf 29139809902627) (lf 128657222615126) (lf 29139809902627) (lf 29139809902627)) (lf 12685090977) (lf 9371954918370892693662) (lf 3277119))) (node (node (node (lf 1368199) (lf 1105925) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 981897982156300482) (lf 68726792478797)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 9002857885867424759972) (lf 1744981) (lf 16712106168)) (node (node (lf 12684861595) (lf 117659824472116) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 6510305357) (lf 3473689)) (node (node (lf 56628540137507) (lf 16644882534) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 1013431976446263456) (lf 3227987))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 6376005711) (lf 69826438291535)) (node (node (lf 47832447049751) (lf 14228267092) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 12617996333166656897094) (lf 210015244632126)) (node (node (lf 12819112095) (lf 16644489270) (lf 12819112095) (lf 12819112095)) (lf 16980091053) (lf 53332690034775) (lf 3309863)) (node (lf 8486285992611741450374) (lf 954875284410613892) (lf 893027) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 8486466154191170060422) (lf 843849)) (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 114912858317001) (lf 16040730801)) (node (node (lf 84628054252200188107210772) (lf 12482723864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16711622837) (lf 48933972287513) (lf 3514795)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 140202833862815) (lf 3506487))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (lf 7315234853) (lf 58829174300739) (lf 131407411962027)) (node (node (lf 5570256915) (lf 14362402902) (lf 5570256915) (lf 5570256915)) (lf 29140480991253) (lf 6107586627) (lf 1859763)) (node (node (lf 102815008776339) (lf 117659019165736) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 1117015867454554312) (lf 3326223)) (node (node (lf 3557138469) (lf 123159932829786) (lf 3557138469) (lf 3557138469)) (lf 104466222612656) (lf 6510338129) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 1187845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 7315497035) (lf 16980484331)) (node (node (lf 117110136283283) (lf 1187864) (lf 117110136283283) (lf 117110136283283)) (lf 9002857885867424645268) (lf 5704818709) (lf 136905573990584)) (node (node (lf 846764701413228692) (lf 128654940913716) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810909) (lf 8389353549) (lf 3195163)) (node (node (lf 88859811120685952352403462) (lf 138554169589866) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15235342531) (lf 876643) (lf 3424597))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 11879702701) (lf 6375989319) (lf 17114718443)) (node (node (lf 100615985488019) (lf 14630920282) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 12617996333166656798742) (lf 17114710206)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 69825498701903) (lf 3195179)) (node (lf 89462576903014139050622984) (lf 56630687899719) (lf 7315677221) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 4899528773) (lf 1925227)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 12148170899) (lf 14027432137) (lf 130857723101360)) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (lf 34638710399027) (lf 136903762043093) (lf 3227913)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 140202699612367) (lf 3359035))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 120410416455883) (lf 1071986469458690218)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782356) (lf 14698586323) (lf 16712114389)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 6107586587) (lf 3277077)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 103366442483872) (lf 123710025179345) (lf 3424585))) (node (node (node (lf 368657) (lf 1089560) (lf 368657) (lf 368657)) (lf 11879702695) (lf 14027432139) (lf 139104127639725)) (node (node (lf 954862087519248516) (lf 12080783412) (lf 954862087519248516) (lf 954862087519248516)) (lf 34638307680279) (lf 972894631594852500) (lf 139104664527037)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 6510256157) (lf 3211553)) (node (node (lf 100617059377319) (lf 139654889193596) (lf 100617059377319) (lf 100617059377319)) (lf 5704851525) (lf 6913024067) (lf 3359063))) (node (node (node (lf 385031) (lf 14630821978) (lf 385031) (lf 385031)) (lf 11879686313) (lf 14027448519) (lf 16040911055)) (node (node (lf 819742003734659206) (lf 15436226662) (lf 819742003734659206) (lf 819742003734659206)) (lf 31339772813337) (lf 999917878962176198) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 69825364451407) (lf 3457327)) (node (lf 792726454291169416) (lf 98530627489893313900199942) (lf 1603340847549022244) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 129205167022243) (lf 114912455614601) (lf 61030076801067)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 1728595) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 2031640) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064422427) (lf 123709622493385) (lf 3260685)) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (lf 12819341473) (lf 9371954918371161194702) (lf 3522875))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 15906218149) (lf 120410416439491) (lf 1941613)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 14430134467) (lf 16443416757)) (node (node (lf 237595) (lf 100067638165556) (lf 237595) (lf 237595)) (lf 846779546229620890) (lf 122060489179290) (lf 3277079)) (node (node (lf 1368103) (lf 16644833376) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 123709958062288) (lf 3244363))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 12819226795) (lf 15906513101) (lf 1957999)) (node (node (lf 30238650343447) (lf 12483436602) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835947542) (lf 1098997070629994644) (lf 16980476092)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 8389304349) (lf 3195173)) (node (lf 127005338427555) (lf 117111478853827) (lf 15504007331) (lf 3490135))) (node (node (node (lf 647215) (lf 15436128358) (lf 647215) (lf 647215)) (lf 1466419) (lf 14966972619) (lf 140203773485287)) (node (node (lf 18143619768341) (lf 2031761) (lf 18143619768341) (lf 18143619768341)) (lf 1405154423310975000) (lf 1777753) (lf 3252619)) (node (node (lf 10625756950164884652048) (lf 116561655005256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819325103) (lf 123710025195735) (lf 3424565)) (node (lf 1400875) (lf 118211393167559) (lf 13208364209366475784230) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (lf 58827831861283) (lf 127008023109831) (lf 127008761233574)) (node (node (lf 1302663) (lf 16912449541) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 8781650092566125297862) (lf 9372022478413690945710)) (node (node (lf 48932092846101) (lf 11274616856) (lf 48932092846101) (lf 48932092846101)) (lf 16711622839) (lf 53332287348761) (lf 3416479)) (node (node (lf 1008894837821505680) (lf 128656283091016) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 17114325175) (lf 140202833862871) (lf 3408183))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 4094009387) (lf 972891882211819656) (lf 131407546245323)) (node (node (lf 1812111379) (lf 14227767303) (lf 1812111379) (lf 1812111379)) (lf 31339638579237) (lf 6107619411) (lf 2007251)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 1117015867454570708) (lf 3244303)) (node (node (lf 3557072931) (lf 16644751446) (lf 3557072931) (lf 3557072931)) (lf 12685025441) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 1630343) (lf 1089543) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 1053955576194228418) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 9002857885867424759956) (lf 5704933445) (lf 136905573990584)) (node (node (lf 10805813397) (lf 119858847760436) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 8389402715) (lf 3490073)) (node (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 123709555343520) (lf 3342675))) (node (node (node (lf 1679517) (lf 13422362629) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 7449747535) (lf 69826438291503)) (node (node (lf 84022336846697872777953286) (lf 14362001425) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552530086) (lf 103366625961301253300994070) (lf 210015244501054)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 69825498701915) (lf 3408169)) (node (lf 8486322024707295297670) (lf 1630279) (lf 811077) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 8486466157489772093574) (lf 843817)) (node (node (lf 1695903) (lf 196615) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 14027448525) (lf 15906513073)) (node (node (lf 84628054252196339615170568) (lf 13422362648) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280873) (lf 53332287234073) (lf 3547567)) (node (node (lf 3422904355) (lf 117661971955796) (lf 3422904355) (lf 3422904355)) (lf 105015911309471) (lf 122610245099727) (lf 3522871))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (lf 11879686315) (lf 58829979607107) (lf 131407411765419)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 33538930286629) (lf 6107586579) (lf 1728691)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276715) (lf 1794139) (lf 3178773)) (node (node (lf 88253503491431971867082756) (lf 126458467762266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104466222612640) (lf 6510338081) (lf 3195205))) (node (node (node (lf 756683911430455428) (lf 1089553) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 663629) (lf 15906726093)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 12544182333624451366932) (lf 2072701)) (node (node (lf 1302559) (lf 16644472884) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 8389353501) (lf 3244315)) (node (node (lf 96218610196643) (lf 139653681234026) (lf 96218610196643) (lf 96218610196643)) (lf 8338874188302428700867) (lf 811075) (lf 3473749))) (node (node (node (lf 385041) (lf 14362001413) (lf 385041) (lf 385041)) (lf 11879702697) (lf 7449731143) (lf 16040943823)) (node (node (lf 118208171532435) (lf 15033171985) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 122610110881991) (lf 17114579134)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 69825498701855) (lf 3244331)) (node (lf 97318121824421) (lf 47834057990211) (lf 892997) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 102816082649251) (lf 99135164195684672269221896) (lf 61030211084331)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 12550856883) (lf 15101206733) (lf 130857723101360)) (node (node (lf 32437673631771) (lf 15033171992) (lf 32437673631771) (lf 32437673631771)) (lf 34638710399019) (lf 123709622509769) (lf 3178765)) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 140202699612319) (lf 3391803))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (lf 11363446580124630417428) (lf 14295916739) (lf 16712114357)) (node (node (lf 981871590655615122) (lf 16644374568) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 12765570287405265141786) (lf 3162391)) (node (node (lf 774711505958748292) (lf 139652607492186) (lf 774711505958748292) (lf 774711505958748292)) (lf 1597507) (lf 123710025179297) (lf 3457353))) (node (node (node (lf 630801) (lf 11274616837) (lf 630801) (lf 630801)) (lf 12819243183) (lf 13758980293) (lf 16980484301)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 1098997070630109332) (lf 16980541676)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 12685107357) (lf 8389402701) (lf 3277089)) (node (lf 127005338443943) (lf 5704884293) (lf 7181459523) (lf 3408215))) (node (node (node (lf 647175) (lf 15033171973) (lf 647175) (lf 647175)) (lf 11879686313) (lf 14966989007) (lf 16040911023)) (node (node (lf 963857191810515078) (lf 15704342545) (lf 963857191810515078) (lf 963857191810515078)) (lf 31339772715033) (lf 999917878962176150) (lf 3195139)) (node (node (lf 1318945) (lf 16644522042) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 69825364418639) (lf 3178801)) (node (lf 828755251310133384) (lf 98531217785703672605851654) (lf 1892455) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 119311039013061) (lf 13355938164705535475786)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 5839167571) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 16912449560) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576050203) (lf 136904298930389) (lf 3293453)) (node (node (lf 15235113123) (lf 119861129461846) (lf 15235113123) (lf 15235113123)) (lf 12819308721) (lf 8265145767599913156766) (lf 3277117))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 15906349229) (lf 129206509461699) (lf 8389501035)) (node (node (lf 29138736029715) (lf 2031623) (lf 29138736029715) (lf 29138736029715)) (lf 99517816152213) (lf 14430134419) (lf 1135043461982617780)) (node (node (lf 237589) (lf 102266661453876) (lf 237589) (lf 237589)) (lf 855786745484361882) (lf 120410617757850) (lf 3375385)) (node (node (lf 30239321546787) (lf 138553498501216) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 1013431976446263456) (lf 3342667))) (node (node (node (lf 9887797121271134814212) (lf 12214255621) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 15906480325) (lf 69826438324327)) (node (node (lf 47830836387863) (lf 13422362641) (lf 47830836387863) (lf 47830836387863)) (lf 11437233557518980268054) (lf 1761367) (lf 2089087)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 12685058221) (lf 12839366270349736509468) (lf 3211559)) (node (lf 127005875298467) (lf 117111747289283) (lf 15772442819) (lf 3539287))) (node (node (node (lf 9961593105864873607174) (lf 15704342533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 16040714443) (lf 131407411994831)) (node (node (lf 31337759301653) (lf 16912449553) (lf 31337759301653) (lf 31337759301653)) (lf 12416639157) (lf 53332287348821) (lf 3260675)) (node (node (lf 10805829789) (lf 117661166649416) (lf 10805829789) (lf 10805829789)) (lf 12819325087) (lf 123710025195727) (lf 3473717)) (node (lf 58827026571307) (lf 127007486189767) (lf 131407143526567) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (lf 10994520702001000833058) (lf 7896134315035445444742) (lf 130857387475110)) (node (node (lf 1433735) (lf 16912523388) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 53331750412361) (lf 16040960209)) (node (node (lf 84626873552489231146975240) (lf 12080021528) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614297257) (lf 48934106505241) (lf 3449251)) (node (node (lf 1335331) (lf 16644636744) (lf 1335331) (lf 1335331)) (lf 17114325167) (lf 123710025162911) (lf 3424567))) (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (lf 7315234859) (lf 972891882211803272) (lf 131407546245291)) (node (node (lf 5570207763) (lf 14228185172) (lf 5570207763) (lf 5570207763)) (lf 31339638579221) (lf 5839151171) (lf 2007219)) (node (node (lf 120407060603027) (lf 109962437656616) (lf 120407060603027) (lf 120407060603027)) (lf 11584834533905444192282) (lf 1117012018962530504) (lf 3260687)) (node (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 12416589985) (lf 1843297) (lf 3547567))) (node (node (node (lf 1122313) (lf 1106053) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 1679437) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 17046757502) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9002839869819446395028) (lf 5704933397) (lf 136905573990584)) (node (node (lf 12684894365) (lf 123157382692916) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 6510305309) (lf 3522841)) (node (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15235326147) (lf 1859683) (lf 3375445))) (node (node (node (lf 1679533) (lf 13422862408) (lf 1679533) (lf 1679533)) (lf 26941189365801) (lf 5302214727) (lf 13503516619794991923246)) (node (node (lf 84023517438318590189256710) (lf 14362484822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552530070) (lf 12617996333166656897046) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 53332690001999) (lf 3457321)) (node (lf 1384489) (lf 47833655337027) (lf 811045) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 8486466157489704943750) (lf 6912811049)) (node (node (lf 1695919) (lf 1105944) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 14027448521) (lf 15973843152)) (node (node (lf 84628054252200188107210760) (lf 14227767320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16711622825) (lf 123709622509781) (lf 3383707)) (node (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 140202699612375) (lf 3178809))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 12175256455500821782594) (lf 129207851638955)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 93089501971846011145191444) (lf 102157552558725185994768402) (lf 134155586912434)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 6376087579) (lf 3195157)) (node (node (lf 99517145063587) (lf 128657491050586) (lf 99517145063587) (lf 99517145063587)) (lf 104466222547104) (lf 6510288929) (lf 3342661))) (node (node (node (lf 900799099506311300) (lf 1187973) (lf 900799099506311300) (lf 900799099506311300)) (lf 91277957943850287122169894) (lf 630853) (lf 15906726061)) (node (node (lf 810733704834072708) (lf 11275477032) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638441930775) (lf 119311307415701) (lf 8389500989)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 11658900734477227884572) (lf 6510256205) (lf 3277083)) (node (node (lf 100616656707747) (lf 16913465468) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 811043) (lf 3490133))) (node (node (node (lf 647185) (lf 14362386518) (lf 647185) (lf 647185)) (lf 11879702697) (lf 7449862223) (lf 16040943791)) (node (node (lf 118209782145171) (lf 15033573472) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 122610110881943) (lf 140203706269886)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 52232909938767) (lf 3260715)) (node (lf 6789194545579406164104) (lf 56630687883331) (lf 892965) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 129204361715875) (lf 114912455614661) (lf 59930565173291)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 12282388643) (lf 15101206729) (lf 15973613744)) (node (node (lf 50031738724379) (lf 15435874328) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 136904298930391) (lf 3195149)) (node (node (lf 11476983971) (lf 16644735060) (lf 11476983971) (lf 11476983971)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3440955))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 12685025453) (lf 129206375243971) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (lf 11363464594523139899412) (lf 14295916691) (lf 16980549845)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 855787295844221082) (lf 122060489244874) (lf 3211543)) (node (node (lf 810742502000967812) (lf 126458870415456) (lf 810742502000967812) (lf 810742502000967812)) (lf 5033730115) (lf 123710025113761) (lf 3162443))) (node (node (node (lf 237573) (lf 11275378728) (lf 237573) (lf 237573)) (lf 16040468655) (lf 15906480331) (lf 16980484269)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 9002984002601856041108) (lf 139104597409980)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 16980091067) (lf 8389402653) (lf 3457315)) (node (lf 127005875314855) (lf 97926090784102505085681668) (lf 15772475619) (lf 3424599))) (node (node (node (lf 385055) (lf 15033475168) (lf 385055) (lf 385055)) (lf 1450157) (lf 16040730831) (lf 17114718415)) (node (node (lf 963870385950048390) (lf 15704662122) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339638497305) (lf 972895731106496662) (lf 3219847)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 11732412989545260630046) (lf 69825364418591) (lf 3375413)) (node (lf 828759099802173576) (lf 118210990497987) (lf 7449927751) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 972891882211819716) (lf 13355938164705535475754)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 6863008549520194945170) (lf 6107603027) (lf 679987)) (node (node (lf 87421711769747) (lf 17046683672) (lf 87421711769747) (lf 87421711769747)) (lf 32439015923739) (lf 136903762026697) (lf 3326221)) (node (node (lf 8338730055520019054755) (lf 123159664394326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819308705) (lf 9371954918371161194654) (lf 3162431))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 129207314800843) (lf 7315742797)) (node (node (lf 46732801122323) (lf 2031751) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 14698569923) (lf 136905641107641)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 999919527894007962) (lf 3408153)) (node (node (lf 30239724216359) (lf 139653010145376) (lf 30239724216359) (lf 30239724216359)) (lf 5570617411) (lf 123709958062240) (lf 3211601))) (node (node (node (lf 1417361) (lf 12214902838) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 1062963875027697860) (lf 69826438324303)) (node (node (lf 47832447000599) (lf 13422960712) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 10805829787) (lf 126456051843126) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 12839492371139302883356) (lf 3227943)) (node (lf 127005875364007) (lf 117111747322053) (lf 15772442787) (lf 3391835))) (node (node (node (lf 1302673) (lf 15704563818) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 14966972615) (lf 131407411994799)) (node (node (lf 31338296188951) (lf 16912621692) (lf 31338296188951) (lf 31338296188951)) (lf 101717107974313) (lf 48934106603593) (lf 3285391)) (node (node (lf 123705863954589) (lf 119860189937736) (lf 123705863954589) (lf 123705863954589)) (lf 17114325179) (lf 140202833862875) (lf 3506485)) (node (lf 32438613270563) (lf 127008023060679) (lf 131407143297191) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (lf 10994736874783114616866) (lf 8486430125394151096454) (lf 1071983720075411622)) (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 3959840803) (lf 12396576851988690042896) (lf 16040960177)) (node (node (lf 84628054144109948558278664) (lf 12214255640) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12416622761) (lf 53332287332377) (lf 3482023)) (node (node (lf 2885984291) (lf 138551887888456) (lf 2885984291) (lf 2885984291)) (lf 17114325151) (lf 140202833862863) (lf 3473719))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (lf 4094009381) (lf 1663051) (lf 130307900334251)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 5839151123) (lf 1859795)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 1117015867454570696) (lf 3293455)) (node (node (lf 3557105701) (lf 139652339056726) (lf 3557105701) (lf 3557105701)) (lf 855787295642878112) (lf 6510338137) (lf 3490115))) (node (node (node (lf 40134926082057) (lf 139269) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 5167996997) (lf 8389500973)) (node (node (lf 117108525670547) (lf 196625) (lf 117108525670547) (lf 117108525670547)) (lf 9002857884217955877012) (lf 5973385237) (lf 16711876792)) (node (node (lf 12684861589) (lf 126455917625396) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 8389353557) (lf 3162395)) (node (node (lf 88859811084653856798556166) (lf 16644915306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 843875) (lf 3391829))) (node (node (node (lf 918828892453732484) (lf 14227767301) (lf 918828892453732484) (lf 918828892453732484)) (lf 1369121227842879504) (lf 6375989323) (lf 16040943847)) (node (node (lf 84023517546408279781031942) (lf 14630469649) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 828762948696850582) (lf 12617969311018801217558) (lf 17114710238)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 69825498701911) (lf 3162411)) (node (lf 2751782949) (lf 47834058006599) (lf 7315677253) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 1646665) (lf 598057)) (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 15101206735) (lf 15973843120)) (node (node (lf 84628054252200188107194376) (lf 14362001432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 119311441764553) (lf 3178761)) (node (node (lf 87650737709102135901454371) (lf 123159530176596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 122610245099679) (lf 3309881))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 113813212455107) (lf 1071986469458690250)) (node (node (lf 14161191059) (lf 15033171975) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608782372) (lf 14430150867) (lf 16980582645)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 6107586635) (lf 3227925)) (node (node (lf 99517413499043) (lf 16644784218) (lf 99517413499043) (lf 99517413499043)) (lf 104465954111648) (lf 12986944728738332016672) (lf 3342663))) (node (node (node (lf 237585) (lf 196613) (lf 237585) (lf 237585)) (lf 11879702699) (lf 893005) (lf 139104127639757)) (node (node (lf 954848892909928580) (lf 12080021521) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772698647) (lf 1098997070630109380) (lf 208915598770236)) (node (node (lf 4228128799) (lf 139650057355316) (lf 4228128799) (lf 4228128799)) (lf 12685107381) (lf 8389402709) (lf 3178785)) (node (node (lf 127004935774371) (lf 17047683198) (lf 127004935774371) (lf 127004935774371)) (lf 5704818755) (lf 7181492323) (lf 3539285))) (node (node (node (lf 253959) (lf 14630469637) (lf 253959) (lf 253959)) (lf 1450159) (lf 14027448523) (lf 17114718439)) (node (node (lf 118209782210711) (lf 15435874321) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 122609976533143) (lf 3162371)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 69825364451415) (lf 3309867)) (node (lf 828759099802173604) (lf 56630687948871) (lf 565285) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 119311039013063) (lf 59930564976683)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 8265082710607389065360) (lf 15839396016)) (node (node (lf 50031738740763) (lf 15704342552) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 136903762043081) (lf 3244301)) (node (node (lf 12013854883) (lf 138552693194836) (lf 12013854883) (lf 12013854883)) (lf 12819341497) (lf 140202699579551) (lf 3473723))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 12684992677) (lf 129207314784459) (lf 1071985919098699946)) (node (node (lf 7748434236364146507923) (lf 15704342535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464596172608667668) (lf 14698602707) (lf 16980549813)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 122060489244826) (lf 3227927)) (node (node (lf 810742502202318980) (lf 128657893703776) (lf 810742502202318980) (lf 810742502202318980)) (lf 5570601027) (lf 123709622460577) (lf 3195211))) (node (node (node (lf 368645) (lf 12080021509) (lf 368645) (lf 368645)) (lf 11745452199) (lf 14027432133) (lf 1135037413930401964)) (node (node (lf 47830433718291) (lf 12482723857) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947558) (lf 1098995421161226388) (lf 16980541628)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 8389304397) (lf 3522851)) (node (lf 100617059360931) (lf 112713432342723) (lf 15504007363) (lf 3473751))) (node (node (node (lf 647199) (lf 15435874309) (lf 647199) (lf 647199)) (lf 1450153) (lf 13893198023) (lf 17114718383)) (node (node (lf 963870386419851398) (lf 2031633) (lf 963870386419851398) (lf 963870386419851398)) (lf 1405154423445192728) (lf 999917328870719638) (lf 3227907)) (node (node (lf 10625473221738958618640) (lf 139650460008506) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325111) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 828759099802157192) (lf 127007083520195) (lf 7449927719) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 936859236700815496) (lf 13355929156955920744490)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 5704933443) (lf 203416228479026)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 136904298930377) (lf 3162383)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 12685090993) (lf 9371954918371161129118) (lf 3244351))) (node (node (node (lf 1237127) (lf 57349) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 129207314768067) (lf 7315742765)) (node (node (lf 29139004497941) (lf 16912449543) (lf 29139004497941) (lf 29139004497941)) (lf 6936804533563976614036) (lf 14698569875) (lf 16712106200)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 6510305365) (lf 3424537)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 97322144410151951708749891) (lf 123709957996704) (lf 3162451))) (node (node (node (lf 1679505) (lf 12482723845) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 1695823) (lf 69826438324271)) (node (node (lf 47832446984211) (lf 14227767313) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 52232641372183) (lf 210015244632158)) (node (node (lf 10805829783) (lf 128655075131446) (lf 10805829783) (lf 10805829783)) (lf 16980091061) (lf 1826911) (lf 3260711)) (node (lf 6715398561535624495238) (lf 918844288368394372) (lf 1053968771877191842) (lf 3490139))) (node (node (node (lf 1433745) (lf 2031621) (lf 1433745) (lf 1433745)) (lf 3557187619) (lf 16040714439) (lf 140203773452495)) (node (node (lf 48930482233367) (lf 17046683665) (lf 48930482233367) (lf 48930482233367)) (lf 136901614297269) (lf 48934106603545) (lf 3326211)) (node (node (lf 15100813471) (lf 123158724870216) (lf 15100813471) (lf 15100813471)) (lf 12819292335) (lf 123710025195679) (lf 3522869)) (node (lf 58827831877675) (lf 127007486173379) (lf 130857387704518) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc098807d00cd 0x26e24e9c02f015a 0x27564ca89a309f6 0xff44ebc1d50c05) (w 0x276e0e7860293b3 0x277625c84bb0041 0x277e1e283c30c5d 0x1ea4f0c7051051)) (q (w 0x208439049e38e42 0x2796006807b0de6 0x13c20e1c1c10386 0xdac37049e787fa) (w 0x275e35489d693d3 0x27ae146834f0669 0x27b621e85910a69 0x1946328864f00cd))) (q (q (w 0x1e024f7c65500cd 0x207c38949f19066 0x344f9c05b0dde 0x176c21f863493eb) (w 0x1bbe377800c93ef 0x27e602d86f50e29 0x9740ce49fb8e42 0x8ec22a806693fb)) (q (w 0x27ca4ffc6310c6e 0x1ab24f9c00d0352 0x1ddc1584a018baa 0x37416c4a038e06) (w 0x281e0d3892c940b 0x14da504c7070fed 0x20343fe4a0b825e 0x38406f81c28ffb)))) (q (q (q (w 0x283633a86e681c3 0x1ba2507c4550da5 0x8c40334a11871e 0x17243104a1388aa) (w 0x285e130808e942b 0x1ffe41188330ffd 0x28662e4863b0c35 0x23a50dc6670c6d)) (q (w 0x86431b4a1d8ce2 0x285e23f8a16943f 0x1ea63da881f0f51 0x1ed6257851109e5) (w 0x288613e8343055d 0x1d343b6c80b0ed9 0xc0008119040a 0x13d2511c05700aa))) (q (q (w 0xff428b86030d4e 0x289e28a86be944b 0x28a614582ff05cd 0x1a52515c35f0761) (w 0x143c27a4a2d8cde 0x12742654a2f895e 0x180c2e2869e9463 0x180a519c4e107c6)) (q (w 0xc243604a3587fa 0x28943078862946f 0x374435887f1473 0x28ee43b81b901a6) (w 0x28f63ea881d106d 0x1c343e8880f1465 0x28a442b82ad0eea 0x39c2b684a310fe))))) (q (q (q (q (w 0x1c8c39c811b00f6 0x1bd437c86fd0e92 0x7243ad875d0ebe 0x20fc43b8a3b10b6) (w 0xa401380030002 0x3f40698055108e 0xc6418e81b901fe 0x182c0a882411446)) (q (w 0xc661598856855b 0xff4517431d8612 0x1d7618186c28adb 0x288e01480270565) (w 0x1c343c84a3384fa 0x215a51fc31f1477 0xc743604a419466 0x6fc51c8876863b))) (q (q (w 0x28e60dc887f01a6 0x20fc03c860b0391 0xc0c36040038006 0x220c0e4c6af00f3) (w 0x1ec123831f0686 0x1dd438687910006 0x1d7c08c827d1466 0x1be437e87490e46)) (q (w 0x1cdc39c88570dea 0x216c0738a290e6a 0x20fc435887f1472 0x34c02a88470002) (w 0xab40dc80fd02a2 0xa5c14a80208007 0x1afa156c8410046 0x1a9436046fd8a36)))) (q (q (q (w 0xc0c51cc2e70ebf 0x1ac403c4a438372 0x216c521887e948b 0xe069800301ba) (w 0x1f1a521c8331061 0x1fbc3be4a47904e 0x1fdc40687ca9493 0x1c243e647cb8996)) (q (w 0xa2c17e82e69497 0xd861b08066949b 0x7d2527c30d0d81 0x294e1868a5184ee) (w 0x1b1c28b804d14a1 0x2104011887f061a 0xc42981b91092 0x1c2c3bf4a5590d6))) (q (q (w 0x1dfe331807a8e17 0x295e38688310dc1 0x6e443f83051471 0x295406e885b10a6) (w 0x1e2001c0d30006 0xe1c3764a398d4a 0x13dc20185fd011e 0x23a52ac8491082)) (q (w 0x210452a85950b2e 0x9dc1d84a559092 0x296e13b83ae94b3 0x297614582fb05c9) (w 0x13cc52fc6a30d7d 0xdf44f545838b06 0x298e4f8877494c3 0x9c13d82b305ae)))))) (q (q (q (q (q (w 0x145c35f4a658052 0x29a63598a3694cf 0x1afa535ca6510ae 0x29be3588a6d8a22) (w 0x1d7c1724a7190ce 0x29d6182838314e7 0x28c601580271461 0x1ed4288847d09e9)) (q (w 0x1c343e28a3110ce 0x1ec33186e51062 0xe044ee808f08be 0x28a452e81d1039a) (w 0x21044238023107e 0x19843bf4a779092 0x1dd438688310dca 0x29dc42b827d0566))) (q (q (w 0x29d444381790ac6 0x211c0148027107e 0x10044eb477f80aa 0xab60ea82e7055a) (w 0x1dfe182877f10ee 0xebc14a825103c1 0xc0c1c182e505d2 0x1b1253ac1731082)) (q (w 0x1afa53bc6b305fe 0x29ee4338a798d62 0x1df438487cd1462 0x29dc42b827d0566) (w 0x29f601480270a2a 0x33c53fc5110d85 0x64416082c506ba 0x297412e81e10036)))) (q (q (q (w 0x8c1458a290d66 0x99a540c3031082 0x1d8c37281e90cc6 0x1ddc38687031062) (w 0x215c13e82b30eea 0x29f443985631502 0x942f98a75110e 0x15c4238029004e)) (q (w 0x77452a4a7590a6 0xe0c17282e90d56 0x8fc0f44a558606 0x1c0c41887630dca) (w 0x28c43e287c70e1a 0x1ec27a851110ce 0x2774047845f0806 0x29740ee81db0702))) (q (q (w 0x94011883f1452 0x212442088470052 0x99a4eeca55110e 0x1d8c37281e9047e) (w 0x1ddc38687031062 0x215c13e82b30eea 0x2954443856313ba 0x214c53a887702f2)) (q (w 0xa401380250efe 0x1dfe02b8055108e 0x29fa156c3050559 0x1dfc08d49dd8d62) (w 0x1dcc3a487230232 0x1bc437a86f90e9e 0x39c39987350e6e 0x441f8a6b10b6))))) (q (q (q (q (w 0x3f40a880d300aa 0x21ac43f800301fe 0x1cce41388248df3 0x1dfe25b858d0a6d) (w 0x29c2412c66f0dd1 0x1df438487cd1462 0x21bc53488570566 0x1dfe01480270efe)) (q (w 0x1abc433854f1105 0x99c0f44a298d62 0x1d8c5148a4f10a6 0x1dcc3bb81790e06) (w 0x215c37882b30e9e 0x217c08c89eb0e8e 0x1dfc443836b06e2 0x9c012800105a2))) (q (q (w 0x15c02a88470052 0x3fc07e81510222 0x219a001c3670006 0x1c243e68a3114fe) (w 0xacc3a4877d0236 0x215c37a82790d4a 0xc0c52e873505ca 0x21fc001885b01ce)) (q (w 0xa40138001107e 0x3f40a880d300aa 0x1be41b3886b01fe 0x15e1ed84ce8007) (w 0x99e2c5843d0a79 0xb9237cc7070ec9 0x132a3b1c28b05fe 0xac01387738936)))) (q (q (q (w 0x295628d86c48eff 0xbfc535c6b30d81 0x1bf635886fc85ff 0x1c243e6877f10ce) (w 0xa4c1724a718efa 0x1c3441886e294eb 0x6440f581b294fb 0xec416082e70466)) (q (w 0xd7c14586b705f6 0x29c415941eb8046 0x9c0f5885704fa 0x288442b41eb8052) (w 0x29c60148a7105fe 0x46443f81eb1106 0x5e43a786f10e8e 0x15442380010b4a))) (q (q (w 0xcd20f5c85b02e6 0xc0c539474f86aa 0x29f653e877494e7 0x14743624a7f8566) (w 0xc0c51486c09503 0x7ac439887f1507 0xa4c3a741eb90b6 0xc06e81ea8e9f)) (q (w 0x54406980fd01fe 0x3f641087488007 0x3fe03d811b0e42 0x219a0f5c28d0669) (w 0x1a7443f84cb0f6a 0x2a1637182d70abe 0x11b6371846d0dc1 0x1afa543c1bf10a5))))))) (q (q (q (q (q (q (w 0x1acc35f4a898d5e 0x1d1e40f87469517 0x21ca546c4f914f1 0x2a3443385070b06) (w 0xf74267458389f2 0x2a3e32d85f8951b 0x1afc3598a6510ad 0x20c43e38a8494cb)) (q (w 0x1cf438687030f02 0x9c012810f0e76 0x1fbc3a147c78056 0x404532887e950b) (w 0x2984443410189f2 0xa0c42b885f0f8e 0x1c343c082d704f6 0x9c012810f0e76))) (q (q (w 0x1f1e41387f28f03 0xbc442b8a6b10fd 0x34c080878105da 0x215a080c0030222) (w 0x157c361830914fe 0xa401387b50d62 0x21dc1868a868f03 0x14244318a250d8e)) (q (w 0x13e40dc878110ce 0x160c43f478190fe 0xc622c1c781110e 0xc6601480270d66) (w 0x21bc3c0c57909e5 0x1fce2658a310932 0xc6401480270639 0x1c0c3bb887f063b)))) (q (q (q (w 0xb4c2c1810f0e7a 0x9c0128101059e 0x1dda080c00301a6 0x182c43b42cf904e) (w 0xc3427a885307fa 0xb4e35f86c70d46 0x21cc43386b1144d 0xb4c431850b0a12)) (q (w 0x1ddc18e42d389f2 0xb4c087873d0e06 0x1b7a2c1c027004a 0x160c43f446388c6) (w 0x216c08082cd05a2 0x406435800301a6 0x11f412e8381011d 0x13cc27a82e705ca))) (q (q (w 0xb3636186a30d4a 0x212442084f90606 0x21fc080886b01a6 0x21cc29f886685a3) (w 0x29dc2c1c5150a22 0x1c0c3bb8a3310ae 0x9c012810f0e7a 0x28ce12e808e9463)) (q (w 0xb3642488410599 0xb4451882ed0b06 0x464435800301a6 0x1cd437a87490236) (w 0x20fc08082cb01ce 0x21fc02a81510002 0x466167873c8203 0x9c012810f056e))))) (q (q (q (q (w 0x290c3f442d18052 0x75452645838dbe 0x21261fe85fe9083 0x1a52518c67f0dcd) (w 0x29ec43f4a4d88fe 0x3fa532c4f909fe 0x1b842b9856f047e 0x211c000883f0dc6)) (q (w 0x159c3714a7780aa 0xa4c1c6833494f7 0x29fe0ea8600871b 0x21dc43d88530baa) (w 0x924331865f03d2 0x1d2437a872100f6 0x15cc2b786590236 0x20fc3718a770dc2))) (q (q (w 0x211c01480250002 0xddc53a400180aa 0x1c34418800080ab 0x1d0438387650e76) (w 0x60128027021e 0xc0c18b83190d81 0x4443838d10be 0xbfc42b82d1067a)) (q (w 0x43c39e87030eee 0x60888027004a 0x2a0218bc77f10cd 0x1ac418b43198d62) (w 0xc5e17687c50d82 0x126c43b85c70d3d 0x1ac4173886703aa 0x9f442986c10d4a)))) (q (q (q (w 0x203c535885705ea 0x15442f83170e1a 0x216c532800105da 0x544001810101ba) (w 0x27843bc400181a6 0x41b38a728007 0x40406e885b01a6 0x4061c18a5c8003)) (q (w 0x1a5a1c6c65313dd 0x443f46f58ca6 0x21ac06982d28003 0x1c0e27c86be85a7) (w 0xb323a0c6610dbd 0xb4c43f47498606 0x1b7c32c869485a7 0x1dde38688310ecb))) (q (q (w 0xb4a3bfc12f0675 0x9c3f942d394ca 0xf0420347f38056 0x21cc51486be908f) (w 0x1df438487cd0fe6 0x9ec53c88670566 0x2a2c3a4885710b6 0xb4c0698029004e)) (q (w 0x1c143ca474990d6 0xadc13e87790642 0xd7c1aa885710be 0x153c44186d7067a) (w 0x219c5148029004e 0x1fce28a88730a22 0xc74184827b10ad 0x1fdc2f8431d8d82)))))) (q (q (q (q (q (w 0x132c3bd86990e0e 0xd7c31c8857056e 0x220c36b86d3067a 0xac01480270a9e) (w 0x1d8c520885e8e0f 0xc7442d830300aa 0x1c1c3e687090efa 0x219c3f983671452)) (q (w 0x1d2428a851110e6 0x21ac169800101a6 0x1acc1788856863b 0xbb416686c310b6) (w 0x1c1e17686c0859b 0x214c156860910ed 0x215c17882f510b6 0x145c43187070d66))) (q (q (w 0x21ac069831d059a 0xb3625b8780855b 0xab406e807910b5 0x2a0c5388872863b) (w 0x217c18e86af1106 0xb4c069830300aa 0xc7615680dd10b6 0xd9c384c3430641)) (q (w 0x29ea3a4c2e51106 0xbb4535476386ce 0x1abc3a44781863a 0x215c13e86c10d4a) (w 0x217c38687910f02 0xc741768055062e 0x216c169800101a6 0x1ca2000c2ad01ba)))) (q (q (q (w 0x1f9c156c07b0e02 0xc1c13b83a685a7 0xa341a782c0862f 0xe9e1838a58863b) (w 0x1b5a380c30714b5 0x118a394c35f0d6e 0x202c3d0446188c2 0x118e03d83750e4a)) (q (w 0x1f42000c00110fd 0x20743ea47499066 0x1e4651e84e08f03 0x208a3d0c6690dcd) (w 0x442747d19486 0x1fce1b58a7a8fcf 0x17fa3fbc28d1401 0x20343d9485b8ce2))) (q (q (w 0x217e13881f68f67 0x278634b82550d19 0x28724f7c2770751 0x16042dc4a1d8ce6) (w 0x29061fd85fe9453 0x1a5252cc3830dd5 0x1a52532c675091a 0xeb2535c47b08de)) (q (w 0x13da538c15f02d6 0x2492539c4f3082e 0x24ba53ac6090c16 0x29d453bc9810c1e) (w 0x269c28889989503 0xbd4023810e9507 0x2a461b186d6950f 0x1b4c32a865300ce))))) (q (q (q (q (w 0x2a4e30788648cab 0x17c04e86570d2d 0x19cc34a405d80ba 0x145c28f899c952b) (w 0x25fc28a897a952f 0x19cc0ef4a97952e 0x7c20085ff0c06 0x19c4077808e9533)) (q (w 0x2a642ff84f70ce6 0x216a54dc4b90802 0xc04171485b8806 0x19cc0ec8600953b) (w 0xd861b18360953f 0xc04550c1d503e9 0x2a9605980f09547 0xad4176833d0761))) (q (q (w 0x1ad436b4aa78566 0xd8432986d29553 0x14da555c6b51552 0x114c1f04aad8962) (w 0x12dc1334aaf8786 0x2ac606082b084cf 0x138202ec09b00b9 0x1bc43774ab387d2)) (q (w 0xf8c1e6841e8ddf 0x1a52378c4e10996 0x196455ac09d0136 0x17435788f8956f) (w 0x27404d869680bb 0x1c4e389805a9573 0x28b255dc55f0a6d 0x1dca516c09d0136)))) (q (q (q (w 0x112421647738182 0xb6a224c6210c3a 0x27ec03d4abd81ba 0x1bce41086f293f7) (w 0x1b3a55fc2830d3d 0x12943774ac18c76 0xeb41aa88d89587 0x1b0246cc36706d6)) (q (w 0x2342562c8f900ba 0xc3418488cd034e 0x17c2562c8f9158a 0x159c36f47cb8f96) (w 0x2b260ed8602958f 0x1b02565c1db0c0d 0xc141734acd8616 0x183c52788cc959f))) (q (q (w 0x2352569c05d15a3 0x2b4c46e4ad58606 0x1f143ea86f095a7 0x20c441b870d0e0a) (w 0x1bc624d809d012e 0x1bc404e809b0ec9 0x240428f88ed0ace 0x2b4c27c851d11c2)) (q (w 0x1c163a487748de3 0x37413d82b309ca 0xc1418588d511a2 0x23c4176860b119a) (w 0x17427c8a2d0d82 0x238424d88c9158a 0x1c363788ad30a3a 0x9ec1598a6305b1)))))))) (q (q (q (q (q (q (q (w 0xc2c46a88d101ba 0xd9c30588cd060a 0x1b0437588f105da 0x1bc4386855f145a) (w 0x1764648ac500ba 0x1392378c7050561 0x69c159470581ba 0x1f4c41388108e1b)) (q (w 0x6c00e85de8fab 0x1f643f787888bbf 0x1fee40e87fa9063 0x20dc3c2c81d0f09) (w 0x2b5e06082b295a7 0x108a56cc5170d89 0x27404b83fd0a2e 0x2b6e314833a812f))) (q (q (w 0x14f256ec1950439 0x1aac21f89f70662 0x1ffe3ff861c93ef 0x1fb256fc4af13cd) (w 0x182447847ed8fde 0x1c8e391807a95c3 0x38616c80e105ad 0x28aa571c9f10f89)) (q (w 0x28ae04d80990612 0xac2572c83105b1 0x13c23e6c7cd1492 0x73c3004a49895e) (w 0x26c04c88d895cf 0x236456a83ae91b3 0x236604d809906ce 0x1a4a56ac66f0dcd)))) (q (q (q (w 0x1e943c54ae98cce 0x2bae06482c28f17 0x1ec256fc50f15bd 0x182c46647b1903a) (w 0x1cfe40e873e95db 0x1f643f7883b0dbd 0x1fd640e87f495df 0x1f22578c2930d59)) (q (w 0x199c2ff47c9903a 0x2bd613e82ae95e7 0x2bde017803309ad 0x2be634f87d509c1) (w 0x2bee01781470719 0x1c7a57ec3c30885 0x1f54382471f903e 0x50429d47d5957e))) (q (q (w 0x171c2e489be957f 0x2c06304897895ff 0x25ea581c16b09ed 0x22f40474b058c12) (w 0x12bc28884d2960f 0x9f413d89509613 0x46608c82b09617 0x2c36017803309a9)) (q (w 0x2c3e13686770d29 0x28ca508c6771421 0x204434f4a338082 0x2c4622c84969023) (w 0xb141608147019d 0x37428284e69627 0x2b262ec8ac8962b 0x2c5e1b985750dc5))))) (q (q (q (q (w 0x2c660b5816f0f69 0x8ec0a08a0f00cd 0x1b5c5568b1b8a6a 0xdac1904b1d8962) (w 0x7541714b1f8506 0xccc0a089fe9643 0x125434a4b238676 0x2c9e251898c964b)) (q (w 0x60a594c4f90d8d 0x2cae1d783a9028a 0xc0402a815f14b5 0x147c13b8b2a94b7) (w 0x296c363860912f2 0xb8c0ea8991132a 0x296e180829311c2 0x60a595c1730b5d))) (q (q (w 0x13c2596c15d027a 0x6440da4b2f87ea 0x2cce1fa84f49663 0x1b7a59ac2190665) (w 0x145c3634b378cb6 0x13cc25d81329673 0x6e416d4b3b859a 0xabc53182da967b)) (q (w 0x7dc0fa819f0372 0x1acc18e4a6384f6 0x19641f185fe863b 0x65c0ca8332967f) (w 0x2d060c981b4832f 0x1fbc0f787891679 0x43419d87431682 0x1a9428f8045165a)))) (q (q (q (w 0x1b0459486c714c6 0xcf406e88e110d2 0x9ec1d7817306a2 0xea41a7893f05e2) (w 0x1d0e52d8955121a 0x1eaa52dc3550da9 0x1bcc00647ab9042 0x298e0c083ac8de7)) (q (w 0x7da16ac2d50211 0x2cf6026833b1682 0xbc416d883109d1 0xeba5a0c27b01ba) (w 0x116434a4b4382c6 0x16dc34b44598d1e 0x2d1e2a1898c968b 0x1c6e02d87e50e35))) (q (q (w 0x2d2605f83490561 0xdcc5a5c56b0dc5 0x92c12482d6969b 0xd1c2a9805a969f) (w 0x8725a8c6cf0692 0x1c7c03d4b538462 0x1ade35b86d48e3f 0x2d56325864d00cd)) (q (w 0x16fa5abc0bb0211 0x5a419a4b598926 0x190c320805a96b7 0x1c84410871516a2) (w 0x19062aa865d00f6 0xea438ac30d1329 0x1d0e3a1898a8e43 0xd4c1a8845900cd)))))) (q (q (q (q (q (w 0x1c8647088690e42 0x20025a8c13d0755 0x20743bc4801904e 0xc3459c87428ef3) (w 0x1c8613b87208e87 0x26525aec3710dc1 0x203440247438e86 0x1d0e13b8742900b)) (q (w 0xd4450e815d1679 0xea41d786a50d66 0x2384434830d149e 0x18244c88721114a) (w 0x9dc4ca874312f2 0x1d0e1788a048e43 0x1a5a50ec7051219 0x1a5259ec68f08ea))) (q (q (w 0x14d45afc48108e6 0x29ac3518543131a 0xde41bd808f0d82 0x1c8413b88a511c2) (w 0x1abc4ca4b61932a 0x2d844cb83550dae 0x1b5632486d496c3 0x2cc238ac71516c1)) (q (w 0x1340fb81f50472 0x1b1c59e86b30a3e 0x265413b830d0d82 0x23c4348715131e) (w 0x2294470837906f6 0xd5436b47158e42 0x2abe0198aae8e43 0x2cb257ec45315f9)))) (q (q (q (w 0xc40d94b2d8132 0x6d601881b48367 0xf821efc03307bd 0x1040f043e18066) (w 0x78e02081e283c3 0x3420dbc031036d 0x1040ef40d1805e 0x3d601f80f483bf)) (q (w 0x3ca07bc03f01ed 0xfc07840f3807e 0x285e0218a1681e3 0x1320c1c0990305) (w 0xf4025404d807a 0x33e01780ce8097 0x125a066c02f0199 0x10c2034497813a))) (q (q (w 0x102e021840a880f 0x1012204c0430811 0x10c20644058086 0x2a9601f8aa4881b) (w 0x2c22423c043108d 0x2745884b098d62 0xc76184831c9623 0x121a024c0250091)) (q (w 0xac1ea4487812a 0xfce01d83f287ab 0x7121f8c03b07e1 0xe40e341c58072) (w 0x38e01b80e2838f 0x6aa073c03701cd 0x9c06241ab8052 0x5e60498178818b))))) (q (q (q (q (w 0x286a0bbc09302ed 0xdc0724a1b8baa 0x2a7e2ec8a9e81cb 0x2a3a566c6b31599) (w 0xe40e14a8f8b9e 0x2a6600c8a988387 0x287a54dc0191535 0x1bdc0064a1f8bba)) (q (w 0x1bee37d800c8def 0x16a006c6ff0019 0x1c5c02d46ff8e32 0x16e38e805a8e2f) (w 0x1ea38cc72500f5 0x1d5c0c7407b8e4e 0x63e3aa818e8e3b 0xefa126c7710499))) (q (q (w 0x1f0425643bf8f4e 0x1c9e3e184ac8e4b 0x1a7a256c7bf0959 0x203c34f4755902a) (w 0x1dc6409869e8eaf 0x1a7a3d3c8170d3d 0x20340c7469f9032 0x936406824c831f)) (q (w 0x1f7a3dfc7ef0fb1 0x1fbc1df47c18fde 0x1d163d28744877f 0x1c723ccc7a50f31) (w 0x20cc3ab471d8f4a 0x1e4e41387928eaf 0x20423d2c8270fb9 0x20743b847c3904e)))) (q (q (q (w 0x1d9e40f87668ee3 0x12b23cec81f0f39 0x208439644ad903e 0x1d6641087588e5b) (w 0x1eda3b4c8210ed1 0x206c38847b79042 0x1cbe40d872e8e23 0x1bda39bc81b0e6d)) (q (w 0x206c39246f79036 0x1bee40586fa8e4b 0x1c6237fc80b0dfd 0x1f9403d47199016) (w 0x363d1800c80f7 0x8202dc7a300b5 0x21c010403f807e 0xf601e8020810f))) (q (q (w 0x82020c0410041 0x20c01040438086 0x21604280208107 0x823d1c8ad0041) (w 0x224401047d9913a 0x1f7e45a80208fbb 0x823f2c88d0041 0x228401047ef912a)) (q (w 0x203645c80209017 0x82407c8c50041 0x22c40104811917a 0x205646080209027) (w 0x8240bc8990041 0x22a40104819914a 0x5600a808e8043 0x23a00bc017011d))))))) (q (q (q (q (q (q (w 0x211404740198032 0x24401a8048811f 0x136016804c8093 0xf2025c02d0095) (w 0x2134047403d805a 0x1d3e1bb874e811f 0x1f623d1c8710f45 0x21543ee47d990c2)) (q (w 0x1f7e43c87de8fbb 0x1fba3f2c8510fc9 0x219440547ef90b2 0x203643e880c9017) (w 0x2042407c889101d 0x21d440948119102 0x205644288149027 0x206240bc85d102d))) (q (q (w 0x21b4010481990d2 0x206e2eb8a988043 0x18da40ec5d71535 0x6ca40fc62f0462) (w 0x208616282c3046e 0xb6a413c1a71441 0x10430344dd89ba 0x10417448338086)) (q (w 0x2462422c29d007e 0x21f64dc89a30a06 0x22363d185431025 0xb92448c22b0c61) (w 0x209c49c489581da 0x63e0c787869133 0x1ab23c3c5d70bfd 0x168244ec4b30bb6)))) (q (q (q (w 0x1662450c0870106 0x1ab22ccc59d0116 0xb122cec5dd051e 0x1682452c031005e) (w 0xdac37148a98112 0x20403e85a0915b 0x22d60b481309163 0x26b245cc63b1395)) (q (w 0x13d245ec9b70a86 0x86a460c043007e 0x18ba462c637103e 0x2d543184a9996aa) (w 0x97c0ce4a9b8432 0x58c0c1419d84b6 0x26f42a189b29663 0x2d8e31d895e96c3))) (q (q (w 0xb0a5b2c0dd09d1 0x2d9e35c80cb06ba 0x2c8a20dc41b0d21 0x150c4d74b698432) (w 0xb5a5b6c9b916d7 0x15844d94b6f8506 0x266a5b8c9bd134e 0x26725b9c5630ace)) (q (w 0x2dc45b989a90ade 0x251429f894296e3 0x14fc4954b73927e 0x14fc4d74b75924e) (w 0x2de64ca89b916ef 0x1c325bdc33f13e9 0x19e44db470d8182 0x15844c54b7d936a))))) (q (q (q (q (w 0x25025bfc98f131a 0x25145c0c9430ac2 0x2e162e389909707 0x1c4a5c3c60b1381) (w 0x2f419f86ef0a9a 0x2bd42e585cd0186 0x9f416787c30566 0x2e2e03c89589713)) (q (w 0x2e2441a8b8d915a 0x69c47388ab10de 0x1abc383849b0d5e 0x26a449589b11336) (w 0x2e225c7cb711366 0x229c471886b0e0e 0x2e4e29f899c9723 0x11941f9800d0f5d))) (q (q (w 0x1bfc3a943f38076 0xcf436b4b9582ee 0xb3c3838b9795ea 0x116c36947078d5e) (w 0x1b5a5ccca0f0796 0xa5c4228b9906c2 0xb9435486ab052a 0x34c4ad88458606)) (q (w 0x138427288ad07c6 0x1abc38387d3106a 0x26f44dd887511da 0x12745b88b930a7e) (w 0x1f0c41a4b99834e 0x244a5cec8ad1737 0x243a5cfc4ff09f6 0x2e7c4ce8ba18a0e)))) (q (q (q (w 0x1e44904b999732 0x2e6429f892c9747 0x21144aa4b8f971e 0x139445683e301a6) (w 0x23843e9883509c2 0x1abc4c684a310d2 0x1b5c1b18650908b 0x2e964c98b998da6)) (q (w 0x21143e18ba78b92 0x2634251886911c2 0x140c48648458d5e 0x262c4cb88451753) (w 0x2dc45c78999131e 0x1e449c484584fa 0x2dca5d5c8ad171f 0x14fc4b64845908a))) (q (q (w 0x21145d6c96f12d2 0x1c1a422cb790dd6 0x14fc4dd892d034e 0x14fc4de4707906a) (w 0x1c1e38386e3175f 0x1c1e383853f1289 0x20d45c482f51221 0x24ac4a186e3034e)) (q (w 0x26a443788ab11ce 0x1c1e24d87071366 0x69c24e8b911069 0x25044ce86e30d5e) (w 0x269c4d289291336 0x1dc2383cb710e0e 0x9f43578837174e 0x24fc4cb86e30946)))))) (q (q (q (q (q (w 0x2664434898d1316 0x1c1e5b8870711c2 0x2de25c8c27d0f85 0x2df2383cbad0e0e) (w 0xad25bec5c70b92 0x18e419e85f10992 0x282438586d30dae 0x2df4264c7550d3e)) (q (w 0x1b9c0d3827d16fb 0x26ec49689450d5e 0x3044814ba78936 0x2e9e29f8ba69763) (w 0x17244d586791359 0x1abc37384c90b8e 0x26c40d3827d0993 0x126c5d3892b1286))) (q (q (w 0x2e4e5c9899a974f 0x19e44c94ba7974e 0x2ece2e385c91322 0x1efc1c18a1d12a9) (w 0x9f43738bb30f4e 0x26344c5893f0946 0x2a244dd4a1d974e 0x26925d3c4f909f6)) (q (w 0x2e9e27c8ba71512 0x2e9c4c78ba91315 0x1e8a50ecb79143a 0x23a400c8015002e) (w 0x1b9c0d38b7c96f3 0x9f44dd892d0d5e 0x26c40d384c896fb 0x126c5be85611256)))) (q (q (q (w 0x13265c18b9304fa 0x26bc4dc85611345 0x2eb450e8b7f0992 0x132642283670e0e) (w 0x20d452288ad12b5 0x2e644db85c90f86 0x21d4476894504fa 0x1c1e35889bd1376)) (q (w 0x25604a80930b5d 0x257c42e88d51731 0x1724358807906d6 0x24045cc89ca908b) (w 0x1ac442289cb9112 0x1e44b148458b92 0x27445bec36b143b 0x312422c6b1108a))) (q (q (w 0xad457a80a105ea 0x15142a08713067e 0x1c6438f873104fa 0xec1b686df08d6) (w 0x1c5a5bfc157012a 0xacc062833f0e5e 0xbbc38280df15ea 0x15142a0807912ca)) (q (w 0x1f9c0d3827d0946 0x13943f38b7f01bf 0x1dd43df8835012a 0x1e9c3e18af90fd2) (w 0x1ac426088450eae 0x21160d3827d0946 0x245c46488511731 0x1bcc39a80e296ff))))) (q (q (q (q (w 0x28417782f5022e 0xcf415a8af50642 0x139401d87e70dae 0x1de43c0879309c2) (w 0x1ac453d8837106a 0x172c0d3827d0946 0x19243694b838b9a 0x1ac45c189ca9727)) (q (w 0x2dec57a4b838b92 0x13945bdc2f501ae 0x20dc3bc87811236 0x23ec44189d114f6) (w 0x172c2e68b83117e 0x15042a281a70946 0x139437180de9707 0x1dd43df8835012a))) (q (q (w 0x1d5c3d387c30fd2 0x128c35884c11706 0x24c206fc84504fa 0x233435885c91732) (w 0x2154555484590aa 0x37e06f8935119a 0x21642e48b991291 0xdac5c74b8391a2)) (q (w 0xc0c1724b8f8d62 0xa0c0698939174f 0x1e043b884e504f2 0x2e0c5c78a7b106e) (w 0x1ac406f894f129a 0x1ac45bf40df8946 0xec3f38b7b0b92 0x150427084e5012a)))) (q (q (q (w 0x1de43c087ed0a8a 0x128c53d88371076 0x69c2e685cb06ce 0x21142e486b11396) (w 0x211603c89648fcf 0x1b8c358891d0e0a 0x1e9c3e187bf106a 0xd9c251827d0fce)) (q (w 0x197c100824c8fcf 0x1bdc391871704ca 0x36c49e83e507ce 0xb9c482851d0372) (w 0x2e6418189490d86 0x234442b88590d62 0x150406988cf1126 0xa0c14489390a8a))) (q (q (w 0x13842728279050e 0x20dc41c87810ee2 0x253c48f8a7b1706 0xd9c25186b10fce) (w 0x15045bd891a849b 0x13942e585cd0a8a 0x20dc3bc87810ee2 0x274413e81a714f6)) (q (w 0x22fc47d8883126a 0x37c1b3824d129a 0x2e6a06fc4a30e0e 0x1c0c06f424d8506) (w 0x1bec39840df8d62 0x6ec06e8341018a 0xb5c16c8af50566 0x29144ac836b05de))))))))) (q (q (q (q (q (q (q (q (w 0x1e143b884a5094e 0x17245c688370ef2 0x69c13e8b99135a 0x24ac47489431362) (w 0x26cc43788ab10e2 0x37e35884c101be 0x996456807912ad 0xcfc37b85410e2d)) (q (w 0xb5c57a81bb0682 0x29144ab836b05de 0x1e143b884ab0952 0x172413288370ef2) (w 0x69c13e8b991342 0x229c4cd8941133a 0x24a443588e511c6 0x37c43689a7134a))) (q (q (w 0x2aaa06fcb710d62 0x27ea132c8f91102 0x2732143c36f06da 0xc3c26480df04ca) (w 0x11c424b40df8b32 0xa2623f840484cb 0xb62255c8350dbd 0x22b450e44c986d6)) (q (w 0xcfc0d282ae8a83 0x23bc45989fa8a8b 0x2c3447c8aaa8df7 0x261425786b50a1e) (w 0x1c1e35a8a6d0c1e 0x37c3838a6f1399 0x1ad453689328e0f 0x1c1e06f8707126a)))) (q (q (q (w 0x25e23f3c6b51731 0x1afc28b886b8c1e 0x1724438c7c3093a 0x2e92474c83504fa) (w 0x2e22477c8e110d2 0x25447780c11116 0x20d434c86bf09f2 0xacc511883b0fda)) (q (w 0x21c441b877904fa 0x21c60d3883504fa 0x21c417a853f1219 0x183c4be487191d2) (w 0x23be35f851711d3 0x272e24f84a10ddd 0x23ba438c87111dd 0x2652438c8710ac6))) (q (q (w 0x21c643888ef96ee 0x21c643886af11dd 0x1abc456807912a9 0x14fc4ca48ef8a7e) (w 0x1abc5c648ef91de 0x25f2477c8ef135e 0x2a145bbca8714ce 0x69c17a82b30efa)) (q (w 0x169c2d584c51222 0x2dda5bdc56304fa 0xbd40608b890e7a 0x69c47388ab10de) (w 0x158c2d385ab1222 0x26344d786af16f6 0x21c643888ef0ac6 0x265c477c53f1361))))) (q (q (q (q (w 0x9f42a2487190e2 0x15442a689f88a8b 0x37c4388b7496ef 0x14fc4cc40df8e0e) (w 0x37e38380df1366 0x244a438c2f51225 0x21c413e82b30182 0x2e4c4db4b75834e)) (q (w 0x2dd43ba87570b92 0x2dd649686af04fa 0x26ea5bdc7991079 0x263c4d4849d16ea) (w 0x37c4dc870701be 0x29f206fc70716e6 0xbb403382b111b2 0x1b0c05c814708b6))) (q (q (w 0x2bdc2888b09099e 0x1c1e11d833d0d5e 0xf7c03383c3157d 0x134c26b851d08b6) (w 0x8ec25886af15ee 0x14ec05688b494fb 0x29f40a38067141e 0x8ec2588af7163a)) (q (w 0x22d635786d70da6 0x29f653d8b7b0641 0x22c455688d90222 0x1abc36b833d11ca) (w 0x2afe23c8afc9163 0x2c2438389d31575 0x8ec45a805f1162 0xc3c25886d70da6)))) (q (q (q (w 0x195202fc6af04fa 0x14da383c86911c2 0x22c636b86d31636 0x2432383c6af0e0d) (w 0x91407f49d385ea 0x17e02f87069577 0x17c48088b51331 0xb6450e405f861e)) (q (w 0x3e6358827d01f2 0x112c02d87e30ab9 0x112e44188fb0b5e 0x258a07cc0f91235) (w 0xd9c1b583ab0606 0xcfc225817301f2 0x2bd4159833d0682 0x20ec3bc87850fda))) (q (q (w 0x1c0c0d3827d106e 0x150449a89970d62 0x246a07cc9970d62 0x3e649a80f905ea) (w 0x3e42b38a6d1349 0x17c4cb89d10d62 0x2bd202fc0df0a56 0x23e432a40f9834e)) (q (w 0x265425886b515ee 0x1506051811a8897 0x157600c80150081 0x2732381c1630759) (w 0x17e06f805f0896 0x9f41a080c30561 0x1c1e24d87708897 0x23343f1c6af0ca9)))))) (q (q (q (q (q (w 0x126c2724a1d90aa 0x177410786309637 0x127c2e98770841f 0x2dce28b8424963b) (w 0x30435788510ca9 0x1abc36b4b758566 0x2dec19e80f896f7 0x287436f88370ef2)) (q (w 0x2dfe0a882d881f3 0x2e5a5c1c1a71439 0x2e2635788370ef2 0x2e5a5c6c6af0da5) (w 0x17244d04b8f8d5e 0x22c424c84b70eae 0x2e343578a910ca2 0x22c603c885c8ca3))) (q (q (w 0x9f45c787750ca2 0x1b844f488d90d5e 0x157c2b38b831712 0x1de45ba40f981f2) (w 0x1952328c27d106e 0x194445686af1162 0x20dc3bc8af48ca3 0x236436b86e3067a)) (q (w 0x2a4a328c6af0ca2 0x1abc3f1886d14ce 0x69c3288567156e 0x1b0207cca1d01f2) (w 0x3e417686518d5e 0x22c65bb89e281f3 0x24621dcc3b90f85 0x287615988d98182)))) (q (q (q (w 0x2a4613e88370ef2 0x1b6432f8649138d 0x2bd45bb833d13c6 0x23dc45d887f0a8a) (w 0xcfc12289fa956f 0x1dd451d8321064a 0x153429b8111156e 0x22ec43f827d0aa2)) (q (w 0x9f450e4ab791ee 0x268c25b8ab6943b 0x29ec2af85690ad6 0x69c54886e30dc2) (w 0x2dd62838918956f 0x10dc1b086490db1 0x44419181ff138e 0x22c419f85370a6a))) (q (q (w 0x12dc50e87751476 0x157c2b485671346 0x23e4440887f04fa 0x271a5c1c8f71176) (w 0x178c3ab4b898b92 0x7f419145e38996 0x127c250811b0dee 0x22c402c833f0bc6)) (q (w 0x1c8c43f827d11b2 0x23dc45d89e301fa 0x1dd43be8a4b1476 0x1660d3852b143a) (w 0x18bc21b83610db1 0x27044e386490baa 0x196402c87410cba 0x69c5488b830dbe))))) (q (q (q (q (w 0xdb45ba88f91102 0x3e44998ab706de 0x3f61e884ca80b3 0x7f60ed84030ab9) (w 0x3e42f1c2f51231 0x16607c893300b2 0x1abc48088890ca9 0x126c4d340f9939e)) (q (w 0x37c02c80f891b3 0x65410d405980be 0x258c5a788b081f3 0x1b842b5856900f2) (w 0x23ec45f8b7d0dc6 0x290c4f8833f1106 0x30413e82b30eea 0x2cac1d54a1d85ea))) (q (q (w 0x22c4181856908c2 0xdbc1b5836d12c6 0x220c47d88bf06ce 0x11c42489869523) (w 0x8fc12489c303d2 0x15a432c88b10cc6 0x1b8c37089a50ad6 0x28743508a9114f6)) (q (w 0x1df437c8a430fda 0x9f4159877b0eea 0x141c44188fb117e 0xcfc19e80c105ea) (w 0x11e42ae41e9834e 0x14ec29b81db02da 0xd9430581411386 0xeac1d7823504a2)))) (q (q (q (w 0xb94069810902e6 0x1e435186a505c6 0xd9c1b589630606 0xbd447e8885061e) (w 0x39e05380e6847f 0x261c069851709e5 0x12dc2d58a870212 0x29ec37189a50abe)) (q (w 0x1dd45218507047e 0x7a4158877d150a 0x30413e82f5139a 0x127c25086f28213) (w 0x2744084891a83d3 0x37c02f8059126a 0x21d43f189b880b3 0x16602c89bb11da))) (q (q (w 0x195202fc5671635 0x37e35788d110b2 0x252a084c5c91291 0x16602c894d01be) (w 0x209a06fc54f1371 0x926414823f8ef2 0xcfe2b987910e81 0x5e45438a970d8d)) (q (w 0x21cc32389f90ea2 0x1df4542830311d6 0x1be61a1827d0562 0x126c3ab85e70995) (w 0x1b3c2ab85590df2 0x1df43858a4b105e 0x244c06082b10eea 0x2ca4496827d0686))))))) (q (q (q (q (q (q (w 0x24b44ad88710606 0xdbc1b580df0a9e 0x2f408d45e780b2 0x1be613e844b0562) (w 0xc823c8c0c30569 0x208c3bc8a3b0df2 0x1dd23f1c27d1052 0x15141128885947e)) (q (w 0x155c2ac87131163 0x1c7c3a687e30d9e 0x1f8e13e83430e32 0x155c37c87470e25) (w 0x1e4c22585450642 0x1be641b88350ef2 0x9f41a187e308da 0x21cc457852b10e2))) (q (q (w 0x1e523f1c92d11d6 0x91418f8a1d847e 0x1b8251fc27d0686 0x9f41a18a3f0df2) (w 0x1f8c43888eb10e6 0xc8237cc92d0a56 0x9f41a18155143a 0x287611f88368fc7)) (q (w 0x21c43f18a878dc6 0x179c2a7892d0df2 0xbd448e45e780b2 0x179c2a789bc8df3) (w 0x5dc2d745e780b2 0x1fac3a889e308c2 0x191c4fc47e3906e 0x28c3a6811a9523)))) (q (q (q (w 0x9f42a282b10dfe 0x129c05384e4952f 0x15140d089f4956f 0x190436f4b2995ea) (w 0x278c3b78569040e 0x6844fc871b0646 0xd0c57a8545152e 0x15541b6836f04fa)) (q (w 0x2cae41b87950aa6 0x89419181111559 0x15a44f18b4f93f2 0xdbc13e83430abe) (w 0x2a43ab4b7586da 0x7e4191811b0bc2 0x1d044e085d50c62 0x27e437f89e30e9a))) (q (q (w 0xdb41b7852b04fa 0x1b7c32c87950c72 0x19044e38647106e 0xdbc4ca8b750dbe) (w 0x1b3c2a9855506da 0x1dd441b87950686 0x21fc45d852b1656 0x178612488f7047e)) (q (w 0x81c4538613158d 0x228c19187671612 0x2a5c0d087130172 0x2bd42a282b11656) (w 0xdb41b7827d1446 0x1b3c2aa88370f2a 0x2cae41485530686 0x278c486884f169d))))) (q (q (q (q (w 0x9f41a1855f0ad2 0x2a425a7c36d06de 0x154c1a186cf0aaa 0x2d3c3f1884f1523) (w 0x15543ca836d06de 0x20a42a983430d9e 0x39c5ab4b4f9116 0x27e411283230236)) (q (w 0x278c168874d0e72 0x15a42b385ab0e32 0xdb41b5836f04fa 0x114420b849681cf) (w 0x17fc346862f0d8e 0x117c3a089910baa 0x2a444f147198cb2 0x1c6239cc36d06de))) (q (q (w 0x1c664aa89930606 0x1a3428e8437092d 0x25742ea86bf0c5e 0x1c643588a4512be) (w 0x190439c845f0e82 0x18e41b6836b06de 0x1b7c32c83430d9e 0x94000810a92bf)) (q (w 0x39c4af4a91804e 0xd0c36785550a56 0x229a073ca910aa6 0x2e42d58b0909d2) (w 0xd4451810b021a 0x2d3c073803b006e 0x1dd43be8749150a 0x1e5441488371656)))) (q (q (q (w 0x185410340e78a56 0x154c5ca85ae8c2b 0x243a230c56908c2 0x8fc073495f8a22) (w 0x237c52288d281cf 0x1c62073c36b01ce 0xdbc39c864114f2 0x1b3c31c836d0e33)) (q (w 0xdac44586df0686 0xdac38c4739909e 0xd0c367863906da 0x408247198dbe) (w 0x2c22548c027004a 0x228c45381050172 0x2a4438c8037006a 0x16b454287390a06))) (q (q (w 0x20dc595877d0b4e 0x8fc27c852b1052 0x1b0a082c5e101ce 0x234c11fc3030d62) (w 0x39c27c810511be 0x13a2073c36b0bc2 0x1cc423580c50142 0xad44fc86ff13c6)) (q (w 0x16ba082c1a70c8e 0x1d444f18177090a 0x11ae32d89c082ef 0x1642f385e301cd) (w 0x27e423089e28b5b 0x28425384e488c3 0x17864e980e68143 0x5da082c5670209)))))) (q (q (q (q (q (w 0x1de43c081050b06 0x154c32389f90fc6 0x9f41a185550d9e 0x213c463836d06de) (w 0x28406241058ace 0x5dc0d2872d056a 0x1fb42a9855508c2 0x20b43bc87811486)) (q (w 0x159c08288291046 0x257c463884f1216 0x9f41a1875d0a3a 0x1ac4445836d06de) (w 0x2861b582f5120e 0x1ac405084f90d91 0x39c17685ad0bc2 0x24ca050c5e700b2))) (q (q (w 0x2844938921148a 0x22c2050c5e706d6 0x2a5c19040e784fa 0x20dc41a87790f26) (w 0x27e44f18a3f0dc2 0xd0c367855301ce 0x4162b4856b04fa 0xc7c37080bb1575)) (q (w 0x28ec52182b10642 0x41441488230ef2 0x15a42b5827d0686 0x1b8c486855502ef) (w 0x237c433852b143a 0xef437b41a59146 0x5440d084e909ca 0x2adc062811b056a)))) (q (q (q (w 0x6964e981a4877b 0x213a230c8bb0209 0x16ac23082d185a2 0x121a230c3430b4e) (w 0x121e2d7810d008e 0x14ac47b8461150d 0x1c47b817688c3 0x81c30c87710e4a)) (q (w 0x1d34397876d018a 0x9142b5811b0e96 0x1b8437181a10146 0xac4190831f14f6) (w 0x290c5118af50a8a 0x20a441187791476 0x14ac13e834308c2 0x43439f8794800f))) (q (q (w 0x1d3408d888b0642 0x1bfc0028037006a 0x154c2aa827d020a 0x15ac1a186cf01ce) (w 0x432002c5ab0b4e 0x231c05c80d30232 0x2444718b090f6a 0x9f41a182d1000a)) (q (w 0x16ac2d385670abe 0x53424380c4800b 0x1ef4397807702a2 0x2544fc8717152e) (w 0x2e405184d309f2 0x1fb451182b10642 0x20ec39f87790f26 0x143718837106a))))) (q (q (q (q (w 0xd0c367855301ce 0x924358855504fa 0x12c42958555000e 0x257c3614005834a) (w 0x1e2b389190d62 0x31208cc0171021 0x1cbc0d382b50146 0x53643f88f70e2e)) (q (w 0x1bfc397874d0779 0x257c04a884f0e2e 0x1ac444586c309f2 0x1b3c2a98225029a) (w 0x14ac13e83430aaa 0x1fb4190831f0e66 0x20ec3bc87810f26 0x1c3718837106a))) (q (q (w 0x69400282ed05ea 0x24ca002c27d0686 0x1e2b3892914de 0x46c5608075040d) (w 0x1c6c37f876f0e9a 0x8840c380a30aa6 0x2bd41588321063e 0x20d43bc87330f26)) (q (w 0x155400386e3106e 0x214c465827d0686 0x53600b87dc800f 0x1ac448182f11745) (w 0x1449380071266 0x179c29580590142 0x156c37f87e0800b 0x263c52289b8800f)))) (q (q (q (w 0x1e52050c36b12b6 0x4ec19082b10ef2 0x113c07380070272 0x39e13e83430d9e) (w 0x28c51f815501fd 0x1b84371846d026e 0x28ec52182b10642 0x39c41488230ef2)) (q (w 0x21cc457827d0686 0x24b4050887111d6 0x179c2958059000a 0x185c1df87a6800b) (w 0x28612182070c2a 0x1382073c153152d 0x1ec43c084130b52 0x28407383230f2a))) (q (q (w 0x11c59484a507ca 0xf3448e89890176 0x135c4d384f90a3a 0x2e43b78b0909a6) (w 0x151415881a10e36 0x230c443827d15ea 0x104a050c6b111fe 0x432073c48507ce)) (q (w 0x39a07fc157029e 0x2112073c9e30bd6 0x11c07f80e706d2 0x13e4541851d1312) (w 0x221c4fc891d14f2 0x266435888ff1186 0x1df43d98a850c8e 0x1b3c2a980a10ef6)))))))) (q (q (q (q (q (q (q (w 0x273c29583430aaa 0x9244cc89370962 0x1449b89bd00b2 0x29c08d40a18bce) (w 0x5d42a040a782a2 0x2624023810d0216 0x247453c84f90a3a 0x154c37f874d014e)) (q (w 0xc8418f86cf044a 0x1c2c51d8a85105e 0x273c41387750efa 0x1641a180a10aaa) (w 0x221c4de852b04fa 0x144cc893711fe 0x1449b86f90bce 0x2862a78b46800b))) (q (q (w 0x2dac35885431715 0x1b8a073c0a106d6 0x1c2c521882f020a 0x22ac47388270eea) (w 0x39c2aa854310de 0x263a073c00500b2 0x256c4dc8547148a 0x1b8a07fc9a906d6)) (q (w 0x28ec52183210a5a 0x26a407f88270eea 0x9f402c834301ce 0x150c49540e7800a) (w 0x16407380ff925a 0x150c48840e7800a 0x39c17a800500b2 0x3fc07382f51226)))) (q (q (q (w 0x145b0800500b2 0x5c3f7400580b2 0x39e46880150032 0x251207fc451092d) (w 0x191c36741058a9e 0x4e6002894a826f 0x25020a7c2830991 0x2eac358856714da)) (q (w 0x24fc09c86b1128a 0x1402c894f020a 0xdbc1b689e282eb 0x686522893e82ef) (w 0xd143678225063d 0x1974214861a834b 0x278c36682070ba6 0x6f419083250dde))) (q (q (w 0x36406a80a70376 0x241417982d916de 0x27e438987470ece 0x24e4141836b034a) (w 0x20042a985550342 0x20d43c287330f26 0x14ac09c8175106e 0x224c42b8945123e)) (q (w 0x1644a78105119e 0x150c4a14139800a 0x16400289450272 0x16609f84d6800b) (w 0x4e609f80ad0199 0x18020bac1d705c5 0x5a429d41a183ba 0x9262008786834b))))) (q (q (q (q (w 0xa54168c5dd0d59 0xdb61b58a0486d3 0x13820d2c1a50a69 0x129427043bd8936) (w 0xe00182b0877f 0x1852209c2f51561 0x143c267418d831a 0xf941df4429895e)) (q (w 0xf963888716877f 0x11861e1845307bd 0x1392242c1bf16dd 0xa540ba40e381c6) (w 0x121e307891e82eb 0x183c49e44c9927a 0x150628989e68a5b 0x1e422a2c0c10995))) (q (q (w 0x1f0a2adc27d0682 0x1a8c27845838b9e 0x16a625784d28b4f 0x16ae04c809d0b85) (w 0xbc01984d910d1 0x16be28f86be8b5b 0x249a169c2d30aed 0x292c3d345778936)) (q (w 0x131c07145e18996 0x1b1a071c49b017a 0x30408544c78606 0x61c11082068bc7) (w 0x185605580cc8bcf 0x8fa30cc4930b85 0x11f4423423f8a36 0x123c51446c989ea)))) (q (q (q (w 0xbc01984d88d9b 0x1c4633386008df3 0x1c6600b8019007d 0x16e2214c3dd0851) (w 0x1aa446247258abe 0x2ec14082b08e5b 0x75418281f28e5f 0xb6412382da8e73)) (q (w 0x11a40ad89e28edb 0x1ec60b280f08f23 0x1e4601d89f90f21 0x1ece2e6827f0f85) (w 0x2bca09bc347026d 0x68c4f947bd8baa 0x1f8e35185368fc3 0x23b400b80151025))) (q (q (w 0x20b63528a5a8fdb 0x812417c44707a9 0xcea120c2410312 0x1e0a117c335045e) (w 0x213e16c88459406 0x2714433c60b126d 0x22c624a85c2910f 0x108a462c3c10819)) (q (w 0x1f3426548d1892a 0x1f3624d84ff0182 0x257e16d8ae30995 0x151624d84ff0a89) (w 0x195a4f3c78b0d3d 0x16a24f9c06300c2 0x22d43d145a98a1a 0x1c1458d84a31032)))))) (q (q (q (q (q (w 0x37416c87890f7e 0x21340098011001e 0xd7c1aa829c8f13 0x1f7214ec011001e) (w 0xa7436b484d9526 0x22d623c853a853b 0xa763528a390539 0xa74501c54f1029)) (q (w 0x21a400780110026 0x21d435286ab15ee 0xf4c1e789f4853b 0x287630487de93eb) (w 0x23a511c37d0dd5 0x69c3ee4a298cea 0x30437887049477 0x205a378c49b09fe))) (q (q (w 0x4c35282f100f2 0x28fe428800f0022 0x1f941798acd10a9 0x28fc42c828b10ba) (w 0x28fe00780110026 0x2c323afc3090ebd 0x296e35586a50a36 0x1c2c1868a3b0565)) (q (w 0x21941e884cb0f9e 0x30435f86c10a3e 0x1d7c3f787e509fe 0x28fc52d88690936) (w 0x44007886d053a 0xa7613c86a50026 0x23a3afc27703ed 0x1ba42cb8595070a)))) (q (q (q (w 0x2a4c18688549477 0x1a9435f86c10a2e 0x1734377429d853a 0x19cc0ef4a3f8b96) (w 0x2a2a52dc5ff0c06 0x19dc5144a838a2a 0x5bc0b483369453 0x3c14e8810950f)) (q (w 0x1d7a14ec0130022 0x21223afc02d0062 0x2bdc40c4a918cce 0x4c008800f0a9e) (w 0x2a5e10b86309527 0xba2558c1a9055d 0x98a55bc1d106fe 0x2d2a55dc1d304d6))) (q (q (w 0xd3c1994ae386de 0x1e8c251886c95e7 0x2c3618482c495ef 0xbb417788a510b1) (w 0xd7c16348a5853a 0x2ca614e802f0062 0x3c2c9859715ed 0x1baa57bc0130022)) (q (w 0x28a457b8b2b870e 0xbc0188b0c95ef 0x19bc43c402f853a 0xc340f9429d837e) (w 0xb6c0dc829d10aa 0xbc3f7827b05e2 0x4c008800f0062 0x205214ec0dd005a))))) (q (q (q (q (w 0x1e2c14e86af111a 0x1f9428187050fb6 0x164c2cb887510da 0x3c375855f0b12) (w 0xa761c380130022 0xcea586c5890dd5 0xa744084b478c56 0x3c42e8a2915ee)) (q (w 0x14f214ec0130022 0xd2a514c12d168e 0x1b9a1a5c6ff0f36 0x140c3c44af7853a) (w 0x23c2c3887510a2 0xd9c1be8385070e 0x28ec436855f0dd2 0x4c59487ef04f6))) (q (q (w 0x444088011001e 0xa7457b800f0026 0x14fc43a478990ba 0x23c2c885870f46) (w 0x1ba44348385070e 0x4400787890d6a 0x1e2614e8af70026 0x4400786af1021)) (q (w 0x293c42a4a3b8026 0x1e2451d8881114a 0xa74374478990ba 0x10b61da842c853b) (w 0x2232452c6570d19 0x4c00885910b0e 0xe141c3808f001e 0x2bdc3c48815053a)))) (q (q (q (w 0xa760098011001e 0x153c40c86b11021 0x3c009801110ea 0x2a4c25888188f13) (w 0x4c008800f0a9e 0x28ee1788850911b 0x150c3d187891119 0x4c008800f10ea)) (q (w 0x1e0c16788268f13 0x289c43680dd05b2 0x3c3ee8a3b0506 0x23a446c0130022) (w 0x216c30085850ce6 0x6fc010887909e6 0xb5c06980dd0372 0x209c3ba89f105b2))) (q (q (w 0xa0c44686a10d46 0xc343ee87e51476 0x1b1c0098011001e 0x213a047c88906d6) (w 0x21a43f280dd0182 0x23c28a851b10da 0xa0c0098011001e 0x28ec1a1888906d6)) (q (w 0x4c008800f1022 0x2204359802e811f 0x21743c4808f10b2 0x16b2017c861053a) (w 0x4400788190a36 0x2112047c6af0026 0x30436b82d9067a 0x145443687e501ba))))))) (q (q (q (q (q (w 0xa0c51d808f1512 0x2ca43f7886106d6 0x4400780130d5e 0x16b65278004811f) (w 0x22240478b2910c2 0x2054357885d053a 0x3c0088013005e 0x440078810805f)) (q (w 0x1e6a017c02f0026 0x135a047c34d0dfe 0x144c212434d8962 0xce019802d092a) (w 0x3661b980d905b1 0xdcc16c81590dc5 0xdce32e871e82b3 0x199c3c4c1df0c01))) (q (q (w 0xc343af479b842e 0x213e30588550ebf 0xb32001c0030d9d 0x8443a87a30a2a) (w 0x34c06e854f0a8e 0x3c3ba89f105b6 0x11b23d1c0130022 0x1d4c4f1817905aa)) (q (w 0x153c2ab86ff13f2 0x4dc00181bd0692 0x212c42180230f46 0x20a43be8a851486) (w 0x1dd44f880d90ef2 0xbc406081a70566 0x1e6c318402384f6 0x18ec40686670baa)))) (q (q (q (w 0x1d7c3ee80230c72 0xa74444884f10f2 0xbc440831d0fde 0x4400780130062) (w 0x2d02011c85110ba 0x142442841bd87d2 0x141c0198874853b 0x4414e880b0fca)) (q (w 0x2142019c013001e 0x8c019886d09fe 0x14743af884c8047 0x3c00986b10df2) (w 0x220401188190022 0x8e008800f0026 0x2dea019c5151511 0x8c40a829d86aa))) (q (q (w 0x44007802f1102 0x85c31b40238026 0xb5612b8630805f 0x1812236c60f0fb9) (w 0x13fc38246f983a6 0xa1425087c28ea7 0x14d4240862e850b 0x1e6e24d84e68ebf)) (q (w 0x8c01680310e71 0x10f4335862e805b 0x128c2b084e48063 0x210e3588a548f47) (w 0x1392425c48f0d19 0x196c370484d8ade 0x3c0168a1c909f 0x220423680130022))))) (q (q (q (q (w 0x21940098011001e 0x11b6251884c805b 0xeba16ac25f05a9 0x1944408484d84a2) (w 0x4c008800f102a 0x21a42a7887490a3 0x2044363851d0a3e 0xb40098011001e)) (q (w 0xb540f0402d90a2 0x214607782ea85ab 0x204242ac40709ed 0x4c008800f0606) (w 0x16fa007c02d0046 0x59407940118d0a 0x175433e8a968027 0xb628f86c68047))) (q (q (w 0xaca408c30105d1 0x139242cc1a304fe 0x107a234c4e708d2 0xf3c3f0485d892a) (w 0x15bc36f43d387a6 0x218622d83de8fc3 0x19a432c00f13fd 0x3c5094067801e)) (q (w 0x1956007865490d3 0x2aaa1b0c00f06c1 0x3c1c6486d801e 0x21d60078b12871b) (w 0x2c8a43cc00f16a9 0x3c4194881801e 0x10e00780429067 0x102444c00f1181)))) (q (q (w 0x3c0434041801e 0xfe007803e810f 0x2a62041c00f0105 0x3c450488d801e) (w 0x21600780849143 0x2a6a460c00f16d1 0x3c2ae49ff801e 0x7f600781fc8abb)) (q (w 0x1c623f3c00f0fcd 0x2bc43a400f801e 0x12144b54719858a 0x37448a4485933e) (w 0x121416b82d9037e 0x6400a87e485b3 0x3f2c8c9002e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,37782916629923850497703956),(2,1144037462735388731),(3,237711691473129644083082559492),(6,15089733908562725355524),(7,7600842271575050961040),(8,1076490618170753184),(9,117658147283090),(10,927837191354343568),(11,927837191689978000),(12,927848737300267152),(16,963876983758012502),(17,1062978720179380399),(22,136904298799288),(23,8781708649256550097071),(24,1062978719844098255),(25,139104932864215),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(36,145140367032329),(37,11275468937),(38,13422952585),(42,102816686727318),(43,9002984002601856114883),(44,9002970490152766644379),(45,15089778950057228369924),(46,9187532510326904512532),(47,103367843486943064869216278),(51,112161730035856),(60,16712106167),(61,14942214005766452543494),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,307032101584110996091390001156),(74,1585320401457315857),(75,1121523315238314129),(80,119860995530849),(83,1270064574820999191),(98,10182981046451145187346),(102,98966516703378),(103,116558702747794),(104,116560313417877),(108,93696436745360302324047897),(111,136354475253845),(112,3456755716564354659121853792878012350811127812),(113,56830135562433993389433435078000836629),(114,10256777031044749778962),(115,927840490963058740),(120,100066162565266),(121,117658348609682),(122,117659959222418),(123,117659959279767),(124,837765199746654375),(126,12544182333624451407892),(127,1008921229322182856),(128,140200014946454),(130,1008905280966795316),(132,128654940856372),(140,74961001748459372992938128),(155,208915598319661),(156,12080865429),(166,510089935508051612032952303656),(167,11437553315291949621270),(172,115463853326510728799469599),(186,855785096552505507),(187,118479416146543790858043398),(188,1297089471455674396),(193,123156108132508),(198,10994750414719189090347),(199,93997598262078939068661795),(203,855787295844130979),(206,8818561578617231671459),(208,1071983720075288751),(210,120410617757855),(213,10773132750418941878306),(217,94569275629730),(218,98967590576290),(219,98967590600869),(222,2089320948503085798941928148221977),(225,2089281327771555914135819929124868),(226,10846928735012546469922),(227,10847144907794660253730),(228,16980582583),(239,819750800968704162),(240,1035923583082487970),(241,1035927981531652258),(244,14499523693536048365572),(245,855787295844245658),(254,571993285255278369058466283664),(263,1071986469458256035),(279,855786745484386458),(287,136904298897591),(288,1342104577746755623),(292,130857387614403),(294,1724932538856071223),(306,1008921229187940551),(307,1058466323385409690),(322,1878054926387961875),(323,21103076649220553042591711637287256068),(324,1076477972109123778),(334,16980582587),(342,15089787958356128956422),(358,1013430327178879126),(359,3416373),(360,1099007515788984483),(361,1947346557762028715567063146561542),(362,71335294362929935181734050),(364,6288116494234482923782149209735209),(383,16711606453),(395,855787295441494176),(396,136903493492920),(398,136901748498596),(415,38387195198408261932539974),(421,188185324230183448801647394820),(422,1098998719897436308),(432,139101912670352),(436,1099007515789025443),(438,767561210961707746907247755289),(441,963155738054457713162245505030),(454,139104126992528),(467,103366241099936),(476,1878046129221296178),(478,12617996333166656921670),(479,12617996333166656823363),(489,1724175668055445663579429754945540),(490,11953868503918762827842),(495,112163609419970),(496,116561924366530),(498,9777116656828877504516),(504,12027664488512367419458),(505,252562438029986288850331385860),(514,963883583378350274),(515,1035941177416278210),(516,1035945575462789314),(517,1035945575865450695),(518,1035945575865442498),(521,93090424327064095132295193),(525,8781713147908308115632),(532,1098996520874254537),(534,12175256455500821782597),(548,7343049350197241128486661276581930),(549,11363577187812761837597),(556,15973589168),(560,13624737989),(561,193137688850243785514731831302),(564,12617969311018801291286),(565,1117019159948812395),(566,12618144953603694714902),(578,6288116494234483031871838868660265),(579,98967321387060),(587,1008921229322191048),(597,228706942304350),(598,117571356758811707972272146),(611,16711876791),(612,109963243749428),(622,767549121555991691221352726566),(662,109963242799145),(672,8523409194030192017609),(674,12544177830023884349465),(685,11363577187812560371741),(686,7600842276523591581840),(694,1040449725718405270),(699,954855485818429480),(705,1878059875398467634),(716,1144037465621479638),(718,1099007515789009059),(723,1103503968993730758),(724,1099002018566676628),(725,15101264017),(726,9372067519907119923259),(727,136905574064329),(751,128658297348243),(752,29621929590366440528429076),(753,693273021504043199033845661704),(755,1342130966160039973),(778,98966516719765),(780,123709555318944),(800,4237314471934653280185028529401894961879760900),(808,16980582584),(810,16980541584),(847,237501088940082),(859,139104060145845),(868,569519823655680271254642270358),(870,123709555400911),(874,139104597401788),(887,14351864145614343290884),(888,1906761930001980204350408436891673),(889,14499438098204019703812),(890,139102181236912),(891,14647012050793696116740),(892,1071983718196175017),(893,4665206772184756009858194104090628),(894,16711950549),(895,14794631044877875544068),(896,104465752727712),(897,1004407183126167711),(898,103366625961301253300871193),(899,1896069325031907378),(900,94905288805022433649508378),(901,3547445),(902,93090424309049696622813209),(904,129208120262822),(905,14315015698961427202052),(906,116560783286356),(907,14610163604140780027908),(908,73752297366340321100054692),(909,14942204997467551956996),(910,130869835760325128897200163),(911,14351918195407746891782),(912,16980541627),(913,14610172612439680614406),(914,123709555343455),(915,123313754401981196552126482),(916,2072757),(918,71939757146614470708412578),(919,11363464596172608577555),(921,3416445),(923,3252503),(924,9187518980837935972488),(927,3449113),(928,1720444883556876367),(929,93694961032856003525623833),(930,3547417),(931,3186971),(932,3383639),(935,139100771770522),(937,103366625956796554161872921),(938,233103042428978),(939,227055728476210),(940,3219749),(942,136905573990583),(943,71335294344911691200454858),(945,1720480069539602519),(946,1720489418677018718),(947,3186987),(948,3219755),(950,11437233557518980341782),(952,231453774987314),(953,102761941686060354120359961),(955,1860101007125504094),(956,3449141),(959,8080529691030267969683),(960,3449175),(962,3449143),(963,130857387475139),(964,71939609680746072730042530),(965,3547447),(968,1927017100693637863179502787624964),(969,3416379),(972,3547451),(973,12617969311019002544150),(974,3187007),(976,17114685662),(977,12618009845614873600022),(978,3416411),(979,235302065684530),(980,2711877),(981,3219781),(984,100065961238674),(985,229253677752355),(986,1121518367436087446),(987,3219787),(990,15772475590),(991,3514711),(992,3514715),(993,229254751731762),(995,3416421),(996,3449173),(997,267424670415232505818739146772),(998,215427259018350419494434127897),(1000,3137917),(1002,242664660703714292890232872985),(1004,873800593164091450),(1006,873790697559441448),(1007,1035934577795940454),(1008,1720444884026613847),(1009,134705074364570),(1010,113261375897624),(1011,139103993241744),(1014,8265069193209423577184),(1015,873797294629208116),(1017,14093884482798926389303),(1018,3449189),(1019,9003069580890380656821),(1021,3449191),(1022,3481959),(1023,14056914439506498437162),(1024,3416427),(1026,3481963),(1029,900826588974825544),(1030,1053948976305422442),(1031,1144020968852832382),(1032,855784545857093782),(1033,1008912980031717472),(1034,1135013769598091388),(1035,873798394140835894),(1036,954869784503271508),(1037,1040449724510290088),(1038,8523395679381676687504),(1039,1071985919098699949),(1040,73751264213560905136619668),(1042,17114652862),(1043,11363757331797856657449),(1046,139104060137651),(1047,11953868503369007013954),(1048,2810167),(1049,8781690634857503539346),(1056,1040432131384615062),(1057,136904298897592),(1058,11474145060614866092052),(1059,1035941177416278213),(1060,1071983720075550921),(1061,130857723240655),(1062,855785096015569056),(1063,1720444883825385534),(1064,7932955736241568268447),(1066,569519521387309359252769357974),(1068,1387139475112747028),(1069,127008761372879),(1070,1013420430366113928),(1071,828757450534715528),(1072,130305551278274),(1074,71939757254702510428618896),(1075,139649252048999),(1076,1067464723593920656),(1077,116561655005225),(1078,16980287632),(1080,1008859096914763817),(1082,73752297244741481692168338),(1084,130307899752592),(1086,136354475982937),(1088,589330491430527478378198810768),(1090,11400367093718708535338),(1091,139653413142654),(1092,7969961829224152318098),(1094,8781708649256549843088),(1096,8781713157805590323373),(1098,7932955736791659724947),(1100,762626076965977563893521104937),(1102,1099007515990450354),(1104,76775054691294352141205650),(1106,9298230998517748957356),(1108,9371954918370892693679),(1110,1720444882952609847),(1112,123709555286176),(1114,1004423127521419418),(1116,1144042956669296749),(1118,1053965472737763434),(1120,589330491430527478378198753424),(1122,1035945575865442501),(1128,1013428676904665224),(1132,1144031961552691283),(1140,119860189937705),(1143,1135026961187086421),(1199,14623232161493105241946788684185649172),(1253,14351949740946371952644),(1257,954809304316551209),(1258,1117015867253227609),(1259,1040440377856123049),(1260,8523413693780588945577),(1261,1040455772025462947),(1262,136903627808952),(1263,1071986469458452675),(1264,15839396015),(1265,14462598659850004201478),(1266,1582191371073917402547305542893572),(1267,170980635459634),(1268,1720444884026351671),(1269,104466155479194),(1270,1148547112294301903),(1271,104466222612649),(1272,3383607),(1273,138554371817629),(1274,1724175665335251888982071854546948),(1275,71335294326897291684176051),(1276,14499483139698522718212),(1277,1582216129875072045039775274549252),(1278,68311356266199657768845475),(1279,71939757254701410447229072),(1280,1099007517198532786),(1281,9298032800547564429397),(1282,93694961032856553415655449),(1283,1008898681950609445),(1284,3481957),(1285,999919527893885075),(1286,17114579151),(1287,139104597156043),(1288,17114292399),(1290,1630363545428901930),(1291,1076469725167599760),(1292,1630371791967707210),(1293,129208120066218),(1295,1071985917487964323),(1296,11363757331797856657444),(1297,17114579131),(1298,9187518998432269516950),(1299,136905574064343),(1300,4848077794194676968429187528802463),(1301,139104932503697),(1302,17114652817),(1303,968391031363518614),(1304,140203236507855),(1305,927846537807249552),(1306,1040455773166575782),(1307,16712106165),(1308,16711606451),(1310,3137879),(1311,1751954682080706564),(1312,1071983720075485385),(1313,3383679),(1314,16711852215),(1315,3416405),(1316,999917878962200774),(1317,3514709),(1318,114363102453936),(1319,16712106153),(1320,101166412513416),(1321,136900540416136),(1323,227057674862654),(1324,17114579127),(1325,8523413684433464918178),(1326,104465887043734),(1327,16711876819),(1328,140200283381914),(1329,1013414382380908701),(1330,140201625723056),(1331,136905573982409),(1332,2039989),(1333,13893198000),(1334,136905573982421),(1335,16711868629),(1336,103365905473687),(1337,8191322758109673889942),(1338,13423149159),(1339,126457260343398),(1340,16711876821),(1341,1720444883154165822),(1342,314466089639624969573531795482),(1343,1071983720075288745),(1344,15436677288),(1345,136904298913973),(1346,3514649),(1347,1004406083547381919),(1349,16711876789),(1350,9002984002601856114889),(1351,13208440772759499882534),(1352,1058472921193439433),(1354,127007553093807),(1358,855784546461098150),(1359,15503581347),(1360,8523224525002375504008),(1361,1040432131049070728),(1362,100067571908759),(1363,93093782084845473007697940),(1364,16980287676),(1366,122060489269402),(1367,14228742341),(1368,11363464596172608782381),(1369,103366958029716727928602697),(1370,1949841),(1371,828762948495548566),(1372,1933457),(1373,8781690615065019236521),(1374,93694961005834405559975961),(1375,128657827389637),(1376,208915598762044),(1377,117571246064808974679588868),(1378,15704662053),(1379,1720444884026662999),(1380,127006882062499),(1381,8781690634857772146851),(1382,16711590057),(1383,9187302805307043135638),(1384,136905573408841),(1385,3137847),(1386,17114652894),(1387,93090424309049696622772249),(1388,1121530462063894712),(1389,72241988714110318246510746),(1390,1053937981860438183),(1391,1040453574143418569),(1392,15436226633),(1393,1720444883153936415),(1394,12654745688531666354198),(1395,1071983720075174051),(1396,1062978720179552432),(1397,73752334156245677089636499),(1398,11275477095),(1399,188574767890526),(1400,1099002567986733239),(1401,855786745685754026),(1402,11363464597822077575204),(1404,29622150964808873643917362),(1405,1139541010537422992),(1406,128656686538949),(1407,15705358435),(1408,116561655160916),(1409,8191322758108935610527),(1410,117661166788694),(1411,1117005968963780752),(1412,136903627808916),(1413,102266795630643),(1414,140202833592479),(1415,140201692618921),(1416,1067476271016558792),(1418,103366367679854926216224793),(1419,1720444882482815007),(1420,1121514519010992287),(1421,12617996333166656921622),(1422,1896074272699867186),(1423,11585127268431583174682),(1424,8523251547150365376681),(1426,130856984846512),(1427,981901272838471763),(1429,17114579103),(1430,15033704603),(1431,8191327264458147438787),(1432,123160268906652),(1433,7969961829224622350486),(1434,8670825501939333480611),(1435,1720444883825385566),(1436,136903627710648),(1437,557140121031371536258101895318),(1438,15839387824),(1439,127008760520775),(1440,232759326963731764562383650841),(1441,1004407182857732255),(1442,1062973221681627297),(1444,93091900048575593386844185),(1446,1720444883153903647),(1448,855787295642722459),(1449,1067481766225600674),(1452,123709957972128),(1453,8228103644170304241823),(1454,1720444884026318895),(1455,14966972592),(1457,1053942376752324662),(1458,103366625961301252495564825),(1459,959367887847833757),(1462,136354476015741),(1463,11437260581316170539046),(1464,1144037465285902431),(1465,9187446936989941137544),(1467,14499577737831759609860),(1468,981897980142665818),(1471,93694038668630720082337819),(1472,8043744285420178628660),(1474,126458065084500),(1475,16644882473),(1476,16644915299),(1480,1878054926186668085),(1481,16980541675),(1486,38387010757986372278476850),(1487,123151275712597),(1488,963823652544626773),(1491,1121500773102272662),(1495,1144037459110879317),(1496,756651470199521301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456132,get4 s2456132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d625888b51559 0xafe16486a5057d 0xa3439683c70bfd 0xa442ea828f1066) (w 0x1cb613b86968593 0x5c00a8019102d 0xe14374481791aa 0x165c59548d58d02)) (q (w 0xdd43ce87129427 0x18023cec343068e 0x14642dc4a1d83a6 0x14442674a3b892a) (w 0x20ea52ac4af0d62 0xc2c025483b8f82 0x8e44fe88808617 0x19a4fec5dd0c46))) (q (q (w 0x18d21acc35706b2 0x1a7426e4a898432 0x2a4e18286c089bb 0x109254bc2770d1d) (w 0x1ef2462c423118a 0x2cc3564a9987c6 0x65c0ef40b3816a 0x2a6e3e98704816b)) (q (w 0x1f0c555c7831409 0x2c4e28a85aa95ef 0xf7a591c3c510c1 0x15f45bc43c5878a) (w 0x2042a7854711da 0xb92594c07f00fa 0x1ddc3f84b478602 0x23d456285c90be2)))) (q (q (q (w 0x240431c809d0136 0xbd43e6477787a2 0x157c324877691eb 0x2ae404e80990b7e) (w 0x146c470851f11ba 0x28b45704ab98b56 0x16ac28f88dd1572 0x10fc29a4a2d91f2)) (q (w 0x239458988f89573 0x282e25f8a0a958b 0x1392570c3011641 0x1ab2589c0db0aea) (w 0x1ef43bb4b4b897a 0x237455988f10d2e 0x13841f188f90a3e 0x13fc04d88370f02))) (q (q (w 0x157c2d5849b1192 0x1b6c04e80990b7e 0x16fc2af8765158a 0x26e04e809b0132) (w 0x24045168b2911f9 0x27404c85bf0136 0x26e0ab84e48133 0x146c47c409d8dc6)) (q (w 0x26604c88e10b56 0x2aca0abc01b0261 0x101a2d5c4a30ade 0x25c4724765878e) (w 0x17e27d805e812f 0x23b23bbc30d15d9 0x1b02472c0990a9e 0x239447e86af0eee))))) (q (q (q (q (w 0x237402e80968eef 0x199c464860f0182 0x39c4668ab50d7e 0x2043578a2b149e) (w 0x1ddc478807f00fa 0x1742a788fc80bb 0x29e202ec09911da 0x174470807d8a3a)) (q (w 0x20600e80cc80ff 0x2b4204bc27b0e85 0x238403f88dd0d62 0x101202ec8f900ba) (w 0x27c45b7407f803e 0x9ec16d40998eea 0x1d0e1be86e8819b 0x18c23bbc1cd05c5))) (q (q (w 0x64c0d948c98432 0x137626e8704919b 0x1d0246ec3430d9d 0xbc415848e18ad2) (w 0xd0c00148e58182 0x23b600e81308007 0x23c62748a3d14f5 0xb8a47cc36b16dd)) (q (w 0xb6a47ec2fb0706 0x1d143e749018506 0x274402f89a48e8b 0x5c2ae47cf932e) (w 0x27c602e8a328abb 0x28ae49981d51381 0x28b64b186af12c1 0x5400c80171065)))) (q (q (q (w 0x2c4009483380ba 0x20ce52088328027 0x5c00a80190fbd 0x2c43d84a3380ba) (w 0x1d9623b87648f63 0x63207cc25701f1 0xed4417418d844a 0xed61808ab6844b)) (q (w 0x2872417c5dd1511 0xeec1f94a898ce6 0x1bee43b86fa87e7 0x12378c2f10de1) (w 0xa41e94ab58db6 0x38e06080e287a7 0x19a3cec3490f39 0x225255bc05d027e))) (q (q (w 0x9ec3784895852e 0x2ad614f8ab48de3 0x13ca2aec05d0ab9 0x97c2ae4ac581de) (w 0x2bb6305892895a3 0xf82594c16b142d 0x2d3e210842308ae 0x20525aac60b1269)) (q (w 0x17400b8019002a 0x161c2c48677102b 0x2d5e35786e90dd6 0x161c0b783851029) (w 0x18244c34b618d5e 0x21164228a0496d3 0x9841c386751029 0x1abc5ab8b610dce)))))) (q (q (q (q (q (w 0x2d861fc85a696af 0x3825b5c0971235 0x1a7c1f783ed0f16 0x38624d84fb15f2) (w 0x2dae34f878b16d5 0x1b9c2ca89a50936 0xe1c1c288150cea 0xd9c1c18a2d04f6)) (q (w 0x1acc4a686b1132e 0x23ba516c6af0b8e 0x120433b88150b26 0x265c51686e90dd6) (w 0x2d5c4dd89c30d62 0x85c44048ef8d5e 0x220602e86a50d42 0x26a2516c1d105c5))) (q (q (w 0x286050898f0a8e 0x3e02e8015001d 0x14d25abc0b10261 0x22644904b758d46) (w 0x2dee1fe85a69133 0x2df649d82831271 0x17025c1c53d1285 0x2e2e28f86c7073a)) (q (w 0x2e2c5c6c6091279 0x11d63388475128e 0x286421385471705 0x1a8c2e48755100a) (w 0x1abc4a686b1127e 0x18244a34b838d66 0x2e0c4a48667171f 0x1ac4359893f0936)))) (q (q (q (w 0x12545c54b838cb2 0x24ec1418b83127a 0x59c1c0837b1272 0x1acc130847501ce) (w 0x2e0e28f85b888eb 0x19cc5c74b8b892a 0x2e5e3388b8e972b 0x17040bf8b9501ce)) (q (w 0x9540fa8a80972b 0x2e5c0738ad10ce6 0x5fc2df4b99927a 0x1af40268b991737) (w 0x1acc5c5893d172a 0xc342434b9580ba 0x19cc073817f075e 0x2e3c3598b8b127a))) (q (q (w 0x11d45cb8b950d12 0x11d63598b8b127a 0x1a2621e843f0809 0x147c5cac30d0d8d) (w 0x182c49e891f172f 0x2e6635989470c12 0x2e8e19983151275 0x250c2bf867301cd)) (q (w 0x25342408b990a8e 0x1ac4359893f0d5e 0x2e962a389429733 0x1abc4a686b1127e) (w 0x12542964ba98d66 0x2a24128891f0d2a 0x11f45d4857f01ce 0x1acc35086010bfe))))) (q (q (q (q (w 0x12545c6452d9732 0x25342bf8ba49753 0x1acc358893f0d5e 0x2e962bd8ba49757) (w 0x9bc5d28bab01cd 0x1ac449f8ba90d2a 0x14b44a386af129a 0x39a296cb990d66)) (q (w 0x151c49f4b99870a 0x1acc357894d0d62 0xebc0a28864974b 0xb8c12b82510752) (w 0x1a8445689390606 0x1acc440893b0d4a 0x9bc3474ba980ba 0x24e43a989049757))) (q (q (w 0x19a5d6c49b0606 0x1a840a088650416 0x9a4033420b80ba 0x2eb41d583a90302) (w 0x14d421b820b00ba 0x14b45d289430a6e 0x1a8c35986b1127e 0x212105c8370f02)) (q (w 0x49c097806713fa 0x9a602e843f086e 0x1f0c19285cd040d 0xdfc3b789390506) (w 0x9a449d83450e36 0x96431886390d9e 0x1ccc3c9820b06ce 0x215c35286a1106a)))) (q (q (q (w 0x15642ab823d119e 0x44429a86af129a 0x14b45d289430a6e 0x1acc358893f0936) (w 0x2ea2105c6110d46 0x253c10586e306ce 0x82e359852d0dce 0x286432d8601128d)) (q (w 0x27c437188351002 0x1abc4a686a106ce 0x7e45d145cd8d66 0x2004560861f067a) (w 0x20dc41a87710e66 0x253431d85c90d4a 0x110a432c6b30d5e 0x18041e3825108b2))) (q (q (w 0x1b7c32d89470bfe 0x82c4a485cd10ca 0x2e944a18535084e 0x24fc24d86a30d42) (w 0x14b4373894f0d62 0x2e3a105c08d0d66 0x110c49e83c70bfe 0x94434a8459092a)) (q (w 0x1736359808d0d42 0x49c48f8869152d 0x14dc49d860b0666 0x20ac560833d0622) (w 0x286440188050ee2 0x18044a3865b109e 0x1a9435186a10b9a 0x250c358893f0936))))))) (q (q (q (q (q (q (w 0x1b9c4a7820b0ade 0x25344a485c90a5a 0x17421386b30d5e 0x2e0a105c6b3128a) (w 0xf1c22184050922 0x151c4a1853508ee 0x1a8432d89470bfe 0x2534358893f0d46)) (q (w 0x253c4a484db0d5e 0x1736359852d0dce 0x10c4043820d00cd 0xccc10580e70872) (w 0x24ec0968127025e 0x20ac560833d0622 0xd9c40188050ee2 0x126c35286e11432))) (q (q (w 0x1844373894f0b4a 0x14d421385370b92 0x1abc4a685471286 0x14b435986b1127e) (w 0x18442e6805d0d46 0x1c4c3b382048417 0x9140c583150446 0x14d4213861f1432)) (q (w 0x155c2a385591286 0x1dc439988011582 0x18ec1058837106a 0x233c42b86a30b92) (w 0x14b4358893f0936 0x62e35986af129a 0x9840ce82370665 0x1fbc10a82690c62)))) (q (q (q (w 0x10dc21f80e700ce 0x4b435286a1087a 0x82e02e812f024e 0x1a8c2a385351285) (w 0x1abc4a686b1127e 0x11f44f8420d8d66 0x5bc35086010bfe 0x153c2968944848b)) (q (w 0x1abc4a686b1127e 0x20d437242698d66 0x212426443118f86 0xc5635986a11512) (w 0x182449e84950b71 0x250428a8315128e 0xc5635982690316 0x13c2264c2691715))) (q (q (w 0x13245c6452d8a2a 0x1acc18a8673128e 0x2534358893f020a 0x253218ac6b30d5e) (w 0x1ac449f86af0a9e 0x57c2de45cd8d66 0x216c28a80e709e6 0xc5413486a30d42)) (q (w 0x11d40c543158d66 0x1acc13483151282 0x2e3c35985cd128a 0x24fa0c5c6b3127a) (w 0x62a18ac6b10a9e 0x1ac449f81050992 0x41635986af129a 0x1a4a0c5c1d11539))))) (q (q (q (q (w 0x1742da818110f2 0x5b40b782e488eb 0x173618184c98d4a 0x1d9e1b5828305b9) (w 0x215e35286a31451 0x21961b5828315c9 0x3fa434c83513d1 0x10f44a140ff88de)) (q (w 0x1ac449f8547041a 0x4144a486af129a 0x2e3a4fec2690d66 0x2e2c49e4a298d66) (w 0x1acc13489451452 0x2534358893f0a9e 0x1012514c6b30d5e 0x27f44a283c71716))) (q (q (w 0x1abc4a6854f041a 0x24fc26d8a290f7a 0x4144a482690d62 0xbb45b74ae58d66) (w 0x20dc28a87850d8e 0x24e4456800506d6 0x2a2444081dd1276 0x1e844a789f101ce)) (q (w 0x199c30081b904d2 0x250442d81051292 0x28a435986a115ca 0x22240e784869707) (w 0x9a435184f301d6 0x24f43de84010c02 0x28a433386a11092 0x2b944a081051292)))) (q (q (q (w 0x2512243cb830d66 0x25042438515062a 0x1acc357894d15ca 0x11041058536862b) (w 0xf1c228822b01f2 0x1a8c31786310d1e 0x1a84333860104d2 0x4144a487bd08e2)) (q (w 0x1fba105c6b31452 0x48409280e7153e 0x1a8c1e384410a6e 0x28a43de847104d2) (w 0x4144a4864b10f2 0x82c106805d0d66 0x5f42e0412584d2 0x158c4a089450a2a))) (q (q (w 0x48429b417d8ade 0x253c351817d1286 0x21e418a82690f42 0x28a433381250d1a) (w 0x17435981051292 0x5f44fe80e682fb 0x1804092869504a2 0x28a408289490cce)) (q (w 0x20a082c6a10d66 0xd8436c40eb81d6 0x49602e868d0926 0x2d7a0bec3871731) (w 0xfe4278420b84ee 0x8ae0938338841b 0x2d5a134c4770bfd 0x74079431582ca)))))) (q (q (q (q (q (w 0x11dc1e38440890f 0x5400c87d88b83 0x5c23f7c05d002e 0x14641ef49fd81ea) (w 0x2d6a514c4d309ae 0x2ac0784ae582de 0x180c594860096af 0x532594c05d05ce)) (q (w 0xd620a6c05d0032 0x6fc4da435980ba 0x116c26b4b5b92b6 0x16442c98b069707) (w 0x6408c4b0780ba 0x8dc0da411980ba 0x5c0218604846f 0x1742ae80150032))) (q (q (w 0x19c41fd8604971f 0x19e02e80669733 0x13250bc05d142d 0x174025404d80ba) (w 0x195602e86548097 0x21b21b0c05d06c1 0x1741c6486d80ba 0x207602e881c871b)) (q (w 0x21e257dc05d15f5 0x17400c487980ba 0x5602e80148033 0x223200bc05d002d) (w 0x174460488d80ba 0x27fe02e89fe9183 0x1f9a0fec05d03f9 0x17418547e780ba)))) (q (q (q (w 0xc2e1f48af880bb 0x1724560863b0ffd 0xd4c1a880668fff 0x85610a80169747) (w 0x180a586c3871619 0xb02144c6010512 0x14445244ba5835a 0x49c21b80669753)) (q (w 0x12c45568bad8a6a 0x2eb65d685369767 0x29540a3845b00cd 0xd6c0334bb59612) (w 0x754173435b86ba 0x2ee61c386e8976f 0x2be21b9c65f06e5 0x6a40474bbb8936))) (q (q (w 0x1bc42a785510a9a 0x11c4202408f95ae 0x18040ee8832977b 0x33c03081b2977f) (w 0x175c01f487590ea 0x12c2114bc18bb2 0x2f161ae81829787 0x10bc24184570795)) (q (w 0x7740fe84f6885f 0x5400b8020978f 0x540214bc98032 0x2c825e5c4010806) (w 0x3a5e6c28b05fa 0x2f2a5e7c6710ce6 0x3c1734bd1802e 0x27c414582fb06fe))))) (q (q (q (q (w 0x644074bd38702 0x2ca4570480f802a 0x2f5e0768bc097ab 0x2f525ecc3610db1) (w 0xcd25edc1d50602 0xdfc5e84bdd86ee 0x275a5e8c4030702 0x143c1064bdf87ee)) (q (w 0x2f8e33b86e897c3 0x3a15fc1b1057d 0x14ea5f2c66b0cda 0x2f9e25888b515fa) (w 0x13763e9878309b9 0x203a5f4c4570b85 0x12f455c480f802e 0x18c03283649573))) (q (q (w 0x21e41ac822a97d7 0x8ae14686310c96 0x2fb603384371119 0x2e864ce8ba11315) (w 0x2e7c4868503131d 0x159c4dc4b9f9742 0x17643564ba19346 0x26942b389ba97df)) (q (w 0x2d544e14bf193a2 0x11ae23589c697e7 0xb025fac6b90581 0x24b25fbc35b05f6) (w 0x173c4c84b5b96b6 0x9f43844bf99326 0x2fee09f81308e13 0x2fdc06581af00cd)))) (q (q (q (w 0x59c29c41af852a 0x9643184bf782de 0x182c4934bfd84c2 0x5a600c99117ff) (w 0x1012601c38f0722 0x18244e244eb89d6 0xe742e14c059312 0x2b45fd439d8d86)) (q (w 0x301e002896897f7 0x302625e84bf010d 0x2222605c3c10809 0x30362c58019002a) (w 0x303e57e83c3010d 0x269a608c65b0dc9 0xc82609c98909fa 0x30564b9894b04fa))) (q (q (w 0x12164ab84851251 0x13da4abcc131331 0x303c29a4c138f62 0x12dc6064c0f9416) (w 0x305e1ac82c6981b 0xb0a1cac08d0729 0xd6c1614c1985f6 0xe5604583949837)) (q (w 0x307614782911111 0x307e4cb849b1349 0x6fc2b385010379 0x259c4b8896b1212) (w 0x254449189771276 0xa3460b41bd92de 0x30861088634982f 0xeb2611c3090585)))))))) (q (q (q (q (q (q (q (w 0x540984c25965a 0x30a60d3894c984f 0x24ca615c4610a69 0x258a616c9850c1e) (w 0x2652617c97506d6 0x141e4dc89190a0e 0x2552618c16917f5 0x75c0074c3386d6)) (q (w 0x75e17282e3007e 0x20a585cb0b16f9 0x4840958067041e 0x177410a8630841f) (w 0x13d40558888842b 0x30d61a1832296fb 0x2bf261bc17f1161 0x6c45fa4c3988f6))) (q (q (w 0x4ae09580829877 0x265c4a687731235 0x23744a54c3d934a 0x25c4456895c987f) (w 0x18bc12d86349883 0xb1618382c49887 0xfa622c54f1369 0xa0c4b04c478156)) (q (w 0x26742a7898a9893 0x25604a88ea9897 0x31364a98ab312b9 0x81a5a8c14116a1) (w 0x313e19183210486 0x268c4ca84ff1231 0x25143b9891298a3 0x2452629c98f133a)))) (q (q (q (w 0x204262ac99f0e0a 0x1d7a408c03f0082 0x23644cc475f887a 0x315e0b2853891b3) (w 0x315a5d0cba1139d 0x153c4b44c5782da 0xfa62cc97512de 0xc5429b40b18162)) (q (w 0x23744a34c5b8302 0x157400782e898bb 0x311662289c298bf 0x2642625cc4b1349) (w 0x7741714c61988a 0x22a604688a898c7 0x264a0dec0050379 0x86419d4c658a9e))) (q (q (w 0x30a6614893498cf 0x31a623e84810c0d 0x319a635c12d0675 0xca431a4c678532) (w 0xa6459a43298a76 0x31b61988634966b 0x6943af8c430031 0x1204349475f897a)) (q (w 0x18244e04c6f88e6 0x126c5594c71930a 0x24fc0d3892698e7 0x255455e890c98eb) (w 0x31de2e489c8957b 0x24c263cc26f0759 0xea263dc9830c1e 0x26da63ec333049e))))) (q (q (q (q (w 0x183c49a4c6598ca 0x62640c98718ff 0x62641c57b0afe 0x1ab2642c58b0b1e) (w 0x2e8c19b4c878516 0xce412c821c9913 0x149c26741eb83d6 0x31e61bc8c789917)) (q (w 0x215600c800f10a9 0x13da440c66d1101 0x5408c4c8d8eca 0x323e17682e28233) (w 0x14d4093843300cd 0x2832648c4bd0a6e 0xa4c5ee4c938b22 0xd44118833297bb))) (q (q (w 0x325e2ba86e4992b 0x32661a1827d063d 0xb4e47188a705a5 0xb9241cc8051071) (w 0xfd40214c9b97a6 0x144c2dc4c9d81da 0xd5436c4c9f892a 0x119e233842c9943)) (q (w 0x19a466c22d1199 0x22540eb4ca38422 0xa2c1fc83f517a6 0x49c65141d785f6) (w 0xa1a651c3350666 0xa1c3714ca58aaa 0x540a64ca78e82 0xa341ac8ca29953)))) (q (q (q (w 0xe2c1c481189957 0x177414c88c0995b 0x163c10b80149183 0xa6c50582670676) (w 0x10dc4174267825e 0x176c21f881e995f 0x5c3368214903f 0x1c4a10ac5dd0062)) (q (w 0xd143674cb1826e 0xa3416043458c8e 0x32ce35c83570362 0x9dc183835b0751) (w 0x32961a28ca4996b 0x328a154c2a90995 0x1ae46454ca39746 0x1dde14a87769917))) (q (q (w 0x32de1b0830113dd 0x32e64bd856712fd 0x32ee4b7827d1289 0x32f63bb88951021) (w 0x32dc4b04cbf8602 0x1ab265bc36706d6 0x7b22efc5df0536 0xeb20f6c3070362)) (q (w 0x1fb2660cba306f2 0x10dc5ec47ed8032 0xd8c6134cc38c92 0x14ec0d283291886) (w 0x19240188cc30db2 0xc632a86a30d42 0x2bec0a08be70699 0x2aa45c986d3071a)))))) (q (q (q (q (q (w 0x19b423a43298d6a 0x9f43ab447584de 0x96612c83349553 0xc42381c16f0e05) (w 0x268c1d6849b06ce 0x2bee2af85790302 0x32ba5f3c2990671 0x2940624c438c96)) (q (w 0xde461283349987 0x2cbc60e4cc586aa 0x50c0a282c2965f 0x331e0978086983b) (w 0x2062255cb910955 0xe446018019002a 0x33262c686e69807 0x1d7e2ed843f0ebd))) (q (q (w 0x1ba2665c1810b7d 0x31944e44ccd8726 0x31960d388ca9393 0xd365568bfb0699) (w 0x309e0ae813d184d 0x333e33b83850dd9 0x33461c283871029 0x1d5a60dc3071835)) (q (w 0x2064141849b0b8e 0x5c5e48015102e 0xe1c3f78a330032 0x5040334cd384c2) (w 0x335e23d844299ab 0x46266cc7071345 0xb6a66dc385070e 0x249a66ec0dd05e6)))) (q (q (q (w 0x24d266fc9790c1a 0x2622670c9870c1a 0x25a2671c9830cb6 0x740784c339866) (w 0x15de2bb892899cb 0x339e27e85051219 0x24a2674c7bf0f4d 0x311c4104ceb8c1e)) (q (w 0x33be12e81e299db 0x14dc29a87651825 0x18244b34cf1896e 0x33d6204848299e7) (w 0x241e17782f5120d 0x248a67bc60b1259 0x1abc5c94cf98c16 0x33f6002897099f7))) (q (q (w 0x33fe4c4860f126d 0x14491860b19f9 0x171c17780e09a03 0x258c49a8bf1129a) (w 0x2c2c44188bf11f6 0x340e4e889a5185e 0x29d2682ca7519f9 0x4fc0674d078a2e)) (q (w 0xd9c53e40cf815a 0x26646038277075e 0x316413e854f0686 0xbd413b8934827f) (w 0x35c1e98ad7154e 0x1f143ba87cf0ee6 0x3045c887570fa6 0x246c2e385510936))))) (q (q (q (q (w 0x4fc45f88fb132e 0x3164625827d165a 0x1a8c08285370222 0x1b1c27c8a690d82) (w 0x38617880e0827f 0x10f423d846f1149 0x1845a8837f001e 0x13dc077831500c6)) (q (w 0x14dc29a8cf10eca 0x1dce36384b70a2e 0x4fe3b9813f18c1 0x1143a88179020d) (w 0x9dc0fb89f901ae 0x24b40cf81a907a6 0x3045898413056a 0x15642ab891318a6))) (q (q (w 0x1cf43e987c50eea 0x171c24d8b910eae 0x25144ce8cbb0686 0x263c4b789b5137a) (w 0x26ec43988af11d6 0x1b1c27c8773027e 0x153c681404594d2 0x1ec429b413f980e)) (q (w 0x12dc683817989e6 0xdac04c413f827e 0x256c5ad88270133 0x25bc4de8945125a) (w 0xc0c67e813f1376 0x29a402282ed061a 0x18c0988536808b 0x5400c8b7519ae)))) (q (q (q (w 0x1bac1c381318d46 0x1b9c33b87a11926 0x323429e413f808a 0x145c42a816702d6) (w 0x209c0a64751896e 0x334c00a87ef0eea 0xc34668838702fa 0xbb43a88a590612)) (q (w 0x19dc09f86c10d7e 0x11437386eb1926 0x4fe6798970808b 0x97434a85b7075d) (w 0x7dc0c881e304be 0x29d40a6c27703ea 0x114363851f009a 0x147c026814d14ee))) (q (q (w 0x2d120bec0450d8e 0x8dc0da83b10472 0x9dc0fa81f70322 0x26041e888f484bb) (w 0x24bc4c88915133e 0x9f41a1825d14ea 0x5f403c8a69020a 0x1b1c28a851f009a)) (q (w 0x1b1c28f813f008a 0x18244a9417d808a 0x248c30789668b6f 0x2e2c1868a808ea3) (w 0x1f320bec04502fa 0x1dce141834305e2 0x270c0228b8b16d1 0x2b4c04b404582fa))))))) (q (q (q (q (q (q (w 0x2554619890d0fe6 0x5f64cc898f127e 0x1f3606082f11089 0x7d2422c4a71585) (w 0x1d1c08d485595a2 0xac455487748e8f 0x23d63578654914b 0x2cf424b4045808a)) (q (w 0x33dc4da4a778d2e 0x13cc64e84f094fb 0x31544ae4aa78a2e 0x28e0518c4e9587) (w 0x1baa589c567166d 0x10b25a2cc9319b6 0x11f4275442d888e 0x119e223846689d7))) (q (q (w 0x7f24ffc5dd13fd 0x12c429d41fd83ba 0x2f862578be096eb 0x2ed2565c5d91595) (w 0x9f461a4bb58476 0x7b613881ec980f 0x2cba619c4fd18e5 0x9f40014b2f8d56)) (q (w 0x6be35c81ae8007 0x31f20f5c28d03d5 0xfbc19f4c3586f2 0x314e5cf8c52867f) (w 0x23a135c26b1989 0x163c606408f85e2 0x1f3613d87cc981b 0x2eea320c65f0c81)))) (q (q (q (w 0x273c5d084ab0bea 0x268c24d827d168a 0x124437a44ab9382 0x265425589728deb) (w 0x27042e3804513aa 0x17bc15a44ab808a 0x1f1448c80c10a8a 0x268c24d87570eea)) (q (w 0x9f44e68343132a 0x31ce1d1869698ab 0x186c2df86390db2 0x261432d8427092a) (w 0x273c4e385351006 0xc435187710c12 0xc624d8655168a 0x315263ec8050ea9))) (q (q (w 0x268c4ca89c10062 0x12ac022897304fa 0x12ae1d286968063 0x1144e085c70061) (w 0x12941f68af88063 0x8d611a869287db 0x202a62ac0171031 0x323600a8019002e)) (q (w 0x315600a801918a9 0x1f5264ec38517c5 0xe0c62f4cbb8936 0x315465d88170606) (w 0x164c64e8bc90fca 0x32ee5cf855f0b22 0x2a4c5af85cd0b41 0x262c0be800504ee))))) (q (q (q (q (w 0x30bc070896282fb 0x23ec45f89d11236 0x38613e854f1106 0x26ec4ad83430de1) (w 0x38662580e11226 0xbd42d0820b1269 0xf4c03c8ad70b9a 0x1f3c61e855101ae)) (q (w 0x1d5c3e9870b0f8a 0x22fc48d8b910d3e 0x9f414f854f11f6 0xf4a105c49b173e) (w 0xad42a280d70ab2 0x1f4c38587c51636 0x2e441a1869f0eae 0x23ac48989bb0182))) (q (q (w 0x157c24d820b115e 0x3846258b9f04fa 0x23d42af8cbb02fa 0xc447a8c59053e) (w 0x264447a8c4481c3 0x2c4434740e181c2 0x33ec57f417d8d2a 0x16840b78b428417)) (q (w 0x1736186827716be 0x38410585c718c1 0x278624a89e081c3 0x2c4628f8b9517fd) (w 0x976186825d1729 0x29d6588804d14ea 0x125445884ab0d8d 0x227c65344ab8a3e)))) (q (q (q (w 0x12ac4c488db10c6 0x237409b85570c72 0x1f0c41188350ab2 0x9f424d86090eae) (w 0x147c5ca8aec8957 0x13412e8cea90c7 0xa7c255886312f6 0x2e5402588c48957)) (q (w 0x2c4628f849510c7 0x157c14f84ab14e9 0x2c444c344ab8afa 0x126c3d387bf1866) (w 0xa7c53a84ab134a 0xc4070857b0abe 0x147c45844ab84fa 0x12ae47a84aa94eb))) (q (q (w 0xb8c0e8860d1245 0x9e4585830306fe 0x259c1f484fd1776 0x1fbc4b5829f1622) (w 0x15fc2af84ab12d2 0x12ae01880e10af6 0x24544c083d10a89 0x9f43d38a4b1622)) (q (w 0x26444cf849b12e2 0xc4070857b0956 0x2bfc23a83ae8957 0x1bc44ae830306fe) (w 0x26442af826f122a 0x270c1a18a33133e 0x15ec2bf820b0b8e 0x82c2e389708417)))))) (q (q (q (q (q (w 0x38601880e10956 0x2f8a105c54f1399 0x12ae2c88b0719b6 0x2582105c20b1371) (w 0x24cc1b3836b168e 0x1a942fa860b0dca 0x17c10580d30caa 0x2e445dd87d3106a)) (q (w 0xc42af84ab139e 0x26544d1849b1382 0x27544dc897304fa 0x3844e085c701c2) (w 0xad40f381c480bf 0x1cdc1f780e30bf2 0x1c6c38b82870ec2 0x155c2ac81ff0406))) (q (q (w 0x271c30e836b06de 0x196433686390dca 0x9bc24a8b250d2e 0x8f445d88f710fe) (w 0x1d5c3ba88350ff2 0x1f4c619898504fa 0x27341a1849b1722 0x15fc2bd81190abe)) (q (w 0x2bea071c57d139e 0x1a5c32c838d0da2 0x19541378495164a 0x273c2bf857b0232) (w 0x30cc4c280e30afa 0x2e4466c87d31006 0x268c24d89c10abe 0x25cc02f85c704fa)))) (q (q (q (w 0xc407089951382 0x17e1c98be28063 0x16442c98c9d01cd 0x38c2e6800481c7) (w 0xc2a071c0451276 0x29a407141c58506 0x25741268c4081c7 0xc407141e792e2)) (q (w 0x82e2558b4481c7 0x2732126c2831739 0x252c4ca80df0e52 0x2312018c0e30062) (w 0x147c24a86c700ba 0x251c5888b8c80bb 0x2c0206fc0450af6 0x171c0e240e380ba))) (q (q (w 0x7164ab898912ca 0x171c24d824d0b6d 0x15f42af849b038a 0x716022857b00ba) (w 0x11d41d8845906b5 0x2c12185c26f0cda 0x1142bd805d038a 0x16cc4268c5e80bb)) (q (w 0x1d741458bd305c6 0x17407141c58612 0x1142bf857b038a 0xc2c57f81e680bb) (w 0x267c51989c50936 0xc242af805d1322 0x15fc2bd81c50afa 0x171c126405d808a))))) (q (q (q (q (w 0x7162ed8b4a81c7 0x1b7c1b386591181 0xe3c60141e78dc6 0xe3e1498ace8617) (w 0xc2c62a85930dd5 0x1baa185ca111926 0xb8a1c9c5930722 0x8bc10e457d8526)) (q (w 0x19b410b822a8b6f 0xce462183588e6f 0x8ac3358017025a 0xa342ee82190e6e) (w 0xd6611285f08457 0x1cde21e8c090a75 0x1d4c3e982cf011d 0x246c047c27b0936))) (q (q (w 0x215a3b0c8fb12c6 0x2fb416a8be50b9a 0x192c65780790d42 0xb94651806300ca) (w 0xddc14983030afa 0x2fc43b042d58062 0x1d862a7894d1106 0xb5447a8031061e)) (q (w 0xb545278cf685ab 0x215e38a8bfe909b 0xec2426c031109a 0x1841a8812d0306) (w 0xc342e68bad0a6e 0xb5467b48c584ee 0x318442686a3118a 0x23145ff803111ea)))) (q (q (q (w 0xc4630884d0d46 0x22a456e42d591ea 0x1e43f1833b045e 0xc0c172857d0026) (w 0xc416a829306ee 0x139c1a38790909b 0x23945028b490eda 0x111c17880dd0e0a)) (q (w 0x1f1450c8c531226 0x1e0c3e988050e16 0x160c3aa869f0eae 0x196c5ca827b09f2) (w 0x26dc4dd8a7d12b6 0x251443988eb137a 0x215c57f849b0ec2 0x23d4018830f109a))) (q (q (w 0xb5647a8c6105aa 0xe4c40a854f0fd9 0xb541858c9d1926 0xc653488f50062) (w 0x312a16ac6a30d81 0xb9a018c03111ea 0x14d2185c03f0082 0x111e25b84f10eca)) (q (w 0x28b23b0c14701a1 0x30323b2c2930712 0x1e462c5858f002e 0x163c276855d071d) (w 0xc1459c438f8b16 0x5e625b8178909b 0x1e441828765071d 0xb421c7c3050eca))))))))) (q (q (q (q (q (q (q (q (w 0x9b40fa42d18532 0x1b3c31d89c88f23 0x22240788b3290af 0x2316077800e90e7) (w 0x261a491c63b1291 0x33844e149498c1e 0x2576306893c92af 0x240a4c4c60d12fd)) (q (w 0x19b401749d58c1a 0xbe2ed843f190a 0x215a12cc2590671 0x18244e14a2d8fa2) (w 0x9b40e881f494fb 0x204421c8534959f 0xe3c3b287770aba 0xddc44a857d096e))) (q (q (w 0xc4181805501de 0xcec59683ae871f 0x7843b2c25104ae 0x15f425b8af10332) (w 0xe3c14983030062 0x5d400b41e186ee 0x2a0428b8aa716c2 0xc425b805501de)) (q (w 0xe3c1bb81e10606 0x162c3b28c5e83c3 0x3bc2be829303c2 0xddc018830300aa) (w 0xe3e1788ad683c3 0x34605b835301a1 0xc42bec30d1671 0x1d9601881e119e2)))) (q (q (q (w 0x95c0e582370665 0x7d40fb89f10aba 0x2ce41868277009a 0x1a943b2858b0b1e) (w 0x2b34018830d149e 0x1d9667880308397 0x20463ee860f1015 0x162c13383790029)) (q (w 0xb4440842678b1e 0x5c1bc8880912b 0x99c44a88111103 0x1d942c5858f005e) (w 0x72c0f08031096e 0x2a9e0db819c912b 0x12dc27987b10fc5 0x99c440888895bb))) (q (q (w 0x2b742c5858f005e 0x12dc44a851714ce 0x13da017c1e10062 0x27ea133c043007e) (w 0x21ee43d88b711e6 0x1f7a3b2c1e10ec9 0x1f7640587dd0c1a 0x5405b876104b1)) (q (w 0x1b7a3b0c29b025e 0x202e60287df945a 0xccc32c8881867a 0x9bc109819904c6) (w 0xa6400b86ad06f2 0xcf4612833684c7 0xde432c825b1016 0x1f74642826f02fa))))) (q (q (q (q (w 0x177c2c58bf304c6 0x1d942af858f096e 0xc40e588f5005e 0xcec12d817c84c7) (w 0x4bc00a837904de 0x6740be45df8d4a 0x84c1998351036e 0x67600b837904de)) (q (w 0xcca0dbc5df0fb9 0x5f432c825b1102 0x6dc642837904de 0x1a943598bf3033a) (w 0x162c2c782630d42 0x72c01887650abe 0x5e2017c02f11ea 0xc4017851703c2))) (q (q (w 0xc4533802e82f3 0x96427780d0833b 0x740978015169e 0x3462c7858b096e) (w 0x2e8c1a88aa708b1 0x84c1bc826f0666 0x12c0688873002e 0x67435086a50d66)) (q (w 0x145c0bc858b0b1e 0x12dc0f081cb005e 0x183c654402f8062 0xad20bccc8d01a3) (w 0x29a4682419d8182 0xc4533802f149e 0x5f40268854836f 0x34140e5c30d04ee)))) (q (q (q (w 0xbc022858f0b16 0x7860db86b30062 0x78428b8b951a01 0xc401781b70d66) (w 0x16345118044805f 0x2392017c031005e 0x1340fb403184f6 0x253c378891c808b)) (q (w 0x6de4cc89a712ca 0x32320f0c2390369 0x2da44e142138c1e 0xd463e886ce84c7) (w 0x536186814d1729 0x5e212ec04d04b9 0x1b022c6c57b0afe 0x2a022efc5bf074a))) (q (q (w 0x1f46017876584ba 0x23323eec0cf13d5 0x1340678339029a 0xc2416187dd06ee) (w 0x1f44146831d069e 0x17409f414d805e 0xbc0a680e101be 0x37e14d877e80bb)) (q (w 0x1872070c49b0ea5 0x16bc02e413f8b9e 0x147c431405d805e 0xbc513805c829b) (w 0xc76671898080bb 0x174359825d005d 0x1d4e0178b8b1502 0x15ec58886b30ec9)))))) (q (q (q (q (q (w 0x17602e802f0ea6 0x111a3a9c12d0fc5 0x15e428a8b8b0af2 0x180a02ec02f00ba) (w 0x9a2223c60108fe 0x2b442ff426988f6 0x31ac5c747658c06 0x76630081d9032a)) (q (w 0x96e12b825b0c01 0x99e2eb85d904cd 0x1dfe02080430c05 0x258c48d86f11299) (w 0x10a378cbf1134a 0x14dc0968765078e 0x1743bf84bd0a6a 0xe844fe47d19416))) (q (q (w 0x1f8c19a80790d82 0xa6454f8017025a 0x1f76505805d0fa2 0x17644098a031031) (w 0xb5429a480b8bae 0x21c0cb8695073e 0x9a42ff83ff08e2 0x202c3ee8671088e)) (q (w 0x65e14e8a0b00ba 0x2a7c5f78753002d 0x99c42d87d10532 0x1745058197096e) (w 0x186c41c86e0832f 0x27c450b860084cf 0x12fc3bf42d58eca 0xdec16a47dd897a)))) (q (q (q (w 0x331a409c19700ba 0x9a42ff853d07fe 0x1743ee88130ce2 0xe6c29086c690ab) (w 0x20cc2ff8bbd0d2a 0x204c045867110b6 0x65c42a801f153e 0x282c405419780ba)) (q (w 0x65e02e829d032e 0x65419c83970675 0x1afc28f84050c06 0x14dc35184b70d82) (w 0xa6454f8017025a 0x65c02e87d1003e 0x202e55e898a8fa3 0x147c2118b950095))) (q (q (w 0x14b6201852c9027 0x1a5429a86a30bbd 0x1f44338848f04d2 0x21a2efc19700ba) (w 0x20c0bc47d19416 0x293c3e88a0b010a 0x175c2ec86bf0a3e 0x1740cb85df0d42)) (q (w 0x11f424085fe832f 0x1f462d886be8bbf 0x94612a82510c01 0x15fc64180150efd) (w 0x16de2db833a84ab 0x21562d08bcb0ec9 0x2bc206fc25b01bd 0x330212dc3030992))))) (q (q (q (q (w 0x2a5422c85b58b6a 0x952431c67304de 0x9562ef8863002e 0xb5442a80df1021) (w 0x16841fe81cb0802 0x65c2ef876504aa 0x2a7c00b40df80ba 0x65c2ef80df0397)) (q (w 0x148435f40df80ba 0x199c1fb85b70d4a 0x7c0ef86010c06 0x20c14d85b684ab) (w 0x1bc44cb42d58112 0xcf40db87df0de3 0xa640ec8ae50cb2 0x177c14e855f05aa))) (q (q (w 0x173412d825514d2 0x15fc2c7812d02de 0x17406f8089032e 0x199c6338788836f) (w 0x4b4044825b036e 0x1742c785cd02de 0x6de0cb80df0afe 0x196437887ff1391)) (q (w 0x319c0ec833d03f2 0x1f7403c8ae50676 0x5bc0db86a30d56 0x37c2bf858f025a) (w 0x17414e85df14d2 0x20e431040df832e 0x293c431858c836f 0x1a840cb86bf0a3e)))) (q (q (q (w 0x20420ecc05d01be 0x2f044508041144a 0x2e62020c5d90bae 0x1684454852103be) (w 0x162c276876084ab 0x29a435f804104aa 0x1a840cb81d9149e 0x17406f85d90d4e)) (q (w 0x10606f86a100f2 0x104096816f05a9 0x37c2eb85d90baa 0x2e3a020c05d032e) (w 0x284464980df8cde 0x1041c9804100ba 0x76643a8820832f 0x95613483c70ec9))) (q (q (w 0x96e0ea830517a9 0x2caa14ec67d1439 0x183451943938b26 0x293c6548c8d01be) (w 0x1ac4649807d193a 0x2c8c31b43938726 0x13b6230863308c2 0x1ccc3c084dd16c9)) (q (w 0xa545f7458d9052 0x1bc614c8bee8cfb 0x10123b0c5d70d59 0x8b419c47898bae) (w 0xd5e1468c1706ae 0x110c29b80630629 0x18ec4e647dd8a6a 0x1e2430247df938e))))))) (q (q (q (q (q (q (w 0x30b434081d30c02 0xe4c2c98591171e 0x4c41a647898cde 0x19bc3c486e68263) (w 0xd343378cc8869b 0x7dc11c8690869b 0xe4c638478984e6 0x1340f8434d869a)) (q (w 0x9cc0d881f683e3 0x1ffe304898484e7 0x18cc22b824f0d21 0xfb2127c46107be) (w 0x21e410743ed8ba2 0x14d429b84370242 0xfdc1e5420f9572 0x8943d4842c8ba3))) (q (q (w 0x20465c389328f53 0x333c41cc3930955 0x218e41c8a2290ab 0x14dc37581670261) (w 0x218c37386750962 0x195a098c83910aa 0x1234532868d04ea 0xf7429a8c3915fa)) (q (w 0xd3419484b10262 0xe4c08c41319072 0x19a4107885513da 0x4c625881311072) (w 0x2462107c5c91551 0x5141b243298faa 0xebc5d1835b0476 0x175414e434d8752)))) (q (q (q (w 0x12ac06f805c86cb 0x4c42c88593193a 0xe4e2e48af881bf 0x12ae27983fd0a51) (w 0x2032294c3d11309 0x1fbc073849b041e 0x2f2400a8019002e 0x15962b283bc841f)) (q (w 0xec01b879b114d 0x15961f785648b23 0x2082116c22d0439 0x2b522c9c6a10bb2) (w 0x6440f140df81be 0x1e6e0ca81de83c7 0x14da078c01b01e1 0x1efc273480d825a))) (q (q (w 0x20e61e3840489cf 0x82c09880df00b9 0x4c634086e681bf 0x82e32688910d1d) (w 0x252a294c5291329 0x24e2001c9730006 0x2472340c95111ba 0xafc03348558062)) (q (w 0x122420f42bf86b6 0x74c3c8441f87f6 0x127424d899a8913 0x7b60f680668f23) (w 0x166e2cd80df0b41 0x168635486ab0795 0x7d40f982710369 0x21ce134844290c7))))) (q (q (q (q (w 0x96a43ac5d504b5 0x265a440c6a50d42 0x2844d889bb0a7e 0x22565ca8a809123) (w 0x1e8e06e85030f45 0x22c0b688471751 0x12bc36487b49143 0x30ec03346c98a22)) (q (w 0x22864508b569153 0x2c9a466c2511529 0x183c4a948e58f22 0x23a449548f39242) (w 0x254e1e8898691d3 0x27264d8863b1359 0x258a45cc8b913a1 0x1e444c549ed96c6))) (q (q (w 0x77c302479191ca 0x236406f879091cb 0x267424d898e91b3 0x27f6307897e93f7) (w 0x280e41b8785029d 0x266c6488a0b0041 0x762010c9a50a86 0x2672055c8210156)) (q (w 0x150c4cd40218042 0x2fba0ecc99d134a 0x183c4814821851e 0x23fa505c90b1337) (w 0x32ca50bc8e701be 0x2f5c12d4a1d860e 0x13d2516c28b1082 0x1a8c2ef876502da)))) (q (q (q (w 0xff453385a70d42 0x5b43b245a78a2e 0x153c4e844ef89de 0x78c0fb45df9332) (w 0x29963588a4e83c7 0x174e25285d30f85 0x134a553c6590c09 0x12bc4444ab98d6a)) (q (w 0x2af628f88d09113 0x3c2ae8a250425 0x1444444400f9952 0xc0c51c830a8427) (w 0xc2e00c8017002a 0x12743c185c71721 0x1740df8b7905ae 0x32a4177827b1466))) (q (q (w 0xc2c40b880f06d6 0x5c00c80151032 0x2b5c10787749113 0x1ef40d387e5001e) (w 0x9ec14f80431112 0xc2c40b8ca905de 0x6400a88190fb2 0x209c40a400f802e)) (q (w 0x25c3c182cf0caa 0x1ac41098bc90fca 0x543ec836b001e 0xbbc40780170032) (w 0x3e18588171952 0x1fb2107c07d02f1 0x10c01e8abd0a7e 0x5c00c80151032)))))) (q (q (q (q (q (w 0x3c107804116f2 0x29a4073400f82f2 0x5401e8a53001e 0x3e2ae8019002e) (w 0x5401e8a5301a1 0x1062ae8019002e 0x1f43f6853f1031 0xf40208c8d157a)) (q (w 0x5c00c80150086 0x3e00780df16f2 0x56236856f15dd 0x46200bc2771649) (w 0x14644684019801e 0x190c1a386ce807b 0x10e509800e8083 0x133c269845b156d))) (q (q (w 0x39e22d84ce81a3 0x46636f824b0dc5 0xdc01c80cd112d 0x83e2ea888c82f3) (w 0x1362109c5d50e21 0x278a125c4d10d46 0x1492185c177192e 0x13462df85bd092a)) (q (w 0x136633986710031 0x2a4c02681e303e9 0x75410941e38d62 0x2e8c1bd83ac83eb) (w 0x192c249868c8a4b 0x190e090853a8abb 0x192c3488451041d 0xb22107c66700c6)))) (q (q (q (w 0x1dfa388cc1b0cce 0x12d425982c5035a 0x1c42162c6b90d56 0x1ae4162829d1706) (w 0x1340f942c58baa 0xb241e585d10bfa 0x175414e86ab08aa 0x19c026885e853b)) (q (w 0x17fa164c45b07b2 0x1341fb85d10c46 0xa74033827103ee 0x1754183877f0592) (w 0xa3c35580cb0192 0xd32138c2c50576 0x6214ec3b102c2 0x952042c087010a))) (q (q (w 0x9cc02685d1053a 0x1aac183835b00ce 0xa4414786a90efe 0x21b4138827713e6) (w 0x135c15d8044810f 0x9dc04384550ba2 0x1dfc35586b9060e 0x21e148828f0d52)) (q (w 0x27cc15f82bb0591 0x9c4436808708b6 0x1aa414782910efe 0xd6c4544087860e) (w 0x1d82138c30716ce 0x9ce04386b90966 0x9cc041c0830109 0x9ce5e98bcc810b))))) (q (q (q (q (w 0x1ae406484b509ad 0xb1613b81ee853b 0x214164c1cf035a 0x9c422d829d060e) (w 0x5bc5814085810e 0xa7625584f6810f 0x12ae25f84bd0105 0x273c4d18015135d)) (q (w 0x12fe1bd8018897b 0x1c62388c37b0665 0x134a38cc6a30d56 0x26123b0c6b90196) (w 0x1dfe4d189190a0a 0x1f6627a84ef09e1 0x175c20084f10b02 0x1fb61ec841c8fcb))) (q (q (w 0x60a407c21917cd 0x9ec1c74815983a 0x205e1aa8332871f 0x20a40ccba30669) (w 0x1abc52740c7818e 0x165e2cb801890bf 0x152444c9d7176d 0x5bc00c488d8602)) (q (w 0x22a637386e91422 0x12ee25d84b90105 0x18c431b84550881 0x18c423d863491a3) (w 0x1b844e749d78d4e 0x1b3c509c8231486 0x289619e8367139a 0x2c6428e81e30379)))) (q (q (q (w 0x2e8c1cb86c71122 0x441c08a2506ba 0x1a1c32c863917ee 0x208a0dec16102de) (w 0x18e462e435d94ae 0xc244e04a2592e2 0xdec1d8835d144a 0x584343865906ce)) (q (w 0x440658890944b 0x5bc0b3814917ee 0x279c5b740cb82c2 0xc3467c4a338506) (w 0x237448f4a3992e6 0x30fa52bc60b0c72 0xd7431c8a57061a 0xdec1d880cb1472))) (q (q (w 0x584343865906ce 0x6432581bd144a 0x21e4311866d0cd6 0x32e33486670c92) (w 0xd76336866b097d 0x24dc1868a1311b9 0x27141b3894f0c16 0xe9c433497792ee)) (q (w 0x27141d8835d12ee 0x1a1c32c86390196 0x6432581bd02c2 0x21e4311866d0cd6) (w 0x32e33486670c92 0x182c49a830d1399 0x32c4e181610762 0x188c3348019037a)))))))) (q (q (q (q (q (q (q (w 0x19b433586670d0e 0x32e32588790c92 0x6f6335866d0031 0x273c4b286b11525) (w 0x1764144435d85e2 0x1345504289803e 0x219e4408a928c47 0xfec0264977939e)) (q (w 0x2f3c3028a5104e6 0xbf44208bcd02d6 0x78434842fd83aa 0x9b456781ef0832) (w 0x7543028b990032 0x1e240da81f284db 0x3b41368bbd009a 0x2f3c5e085d90c0a))) (q (q (w 0x2c845db816b1652 0x139c3d341f383aa 0x10145de8a4c84db 0xa6e14d808289cf) (w 0x166a2c4c5890031 0x161c2c447898902 0xa3c14880828b0f 0xa460b7859a851f)) (q (w 0x37417988650e09 0x159c06f894e8b13 0x2962420c9411702 0x1e2437448658b0e) (w 0x271631d8930929f 0x1f62432c05f10c9 0xdac60847d98902 0xfe074803e9427)))) (q (q (q (w 0x3a600c859b199d 0x18142ff819903bd 0x2f8c2c386ea8333 0x2de05b8082944b) (w 0x1a0a12ac5d704a9 0x26aa51cc08b0112 0x128c4be892b0c1a 0x24ac24e8926949b)) (q (w 0x24ac2b7893694af 0x2ade13e87a6926f 0x28d2086c73f0219 0x16545064a35839e) (w 0x297e28a8a5e95bb 0x96e35586a704b5 0x297c47a84b71121 0x183c4964a5f895e))) (q (q (w 0x2bee307892695df 0x28c409883910031 0x176404141318dd6 0x23447243918bae) (w 0x2a8411981b491cb 0x19f402682338e72 0x19f6182888115b2 0x163c2fe8c130a6d)) (q (w 0x13400c817d14a6 0x2e5428a851710b6 0x2a2444086a304ee 0x17f602e8a4f0d42) (w 0x1ce65ca825d0a41 0x29ac1d781670031 0x173429b8535165a 0x2a242fe8739172e))))) (q (q (q (q (w 0xc3413b86a10d46 0x17406f8a69149e 0xb3429687dc8b9b 0x14b635185790fca) (w 0x16322fec48d0845 0xc1411947dd8a06 0x6d40328a768467 0x136430241b583c2)) (q (w 0x218e1448862860b 0x28c648982f112b5 0xe4253bca650b99 0x5f21c8c6a915d6) (w 0x9dc28e81e3011a 0x17320f1c30d172a 0x19ec4194aa18dfa 0xa6414d467b8032))) (q (q (w 0x13dc28984068533 0x177c4de429b89e6 0x2acc06e890a95b3 0x2ace5618c4d09ca) (w 0x203a059c0b301e9 0x249a07ac145027a 0x3ca09ec92b0a8e 0x6c09940f38036)) (q (w 0x7600e81328037 0x20a04fc09f0105 0x2b40414133852e 0xa5e25a8082815b) (w 0x20a057c0af0105 0x3b4041412f825e 0x4a6094808281db 0x20a08ec11d0105)))) (q (q (q (w 0x32404141238246 0x32614a81328107 0x322099c4b3052d 0x5b43a9429797be) (w 0x12d64fb82988967 0x303a25cc4b90fc9 0x12ec5be47538956 0xb5609482d48fcb)) (q (w 0xdb22b2c4fb0ac9 0xa3c67642838506 0x27de47a8cb686db 0x23c2127c66d049d) (w 0x136c559466d8ace 0x2ace09986ac91e3 0x5560aa815b1829 0x2b0e2eb85d9188d))) (q (q (w 0x2bae14080bd0565 0x2bf64ba86af12e5 0x1b2c4b986b118b1 0x1ce43a84afd95fa) (w 0x2bf44a88303005a 0x1ce626d86b10d66 0x16e446681630fdd 0x147c24a8a7507f6)) (q (w 0x1a840258751157a 0x29d60ed803e8fdf 0x1c0c1d682610031 0x2bf666581810902) (w 0x125400b8697071a 0xc041d44b0184ee 0x57c5e24b038706 0xe0c0808b030e02)))))) (q (q (q (q (q (w 0x18244b84b0584ee 0x151c47a8974960f 0x2c4602e896d12d2 0x2a02016c3030059) (w 0x14745ca4b199526 0x2c44583896719f2 0x1fbc2d7497192e2 0x1d423f7c971172e)) (q (w 0x2c1e3f786c7061a 0x257a588ca4f0ea1 0x1d4443183d10372 0xbc406e8b110d7a) (w 0x136c4b889511616 0x1344b384fd0936 0x1af649d89090182 0x1af4165873900f1))) (q (q (w 0x16f235ec7ef160e 0x1ce62bc851518b6 0x25d42a3896d059a 0x25ac28a803314be) (w 0x42a019c96f0d7a 0xca35ec4cb0e8a 0x23d462c403394d2 0xce26080330b4a)) (q (w 0x2c423a2c1d510c5 0x25a23a8c6b10a3a 0x25a43a8803314f2 0x167404140338066) (w 0x1fbe0b580f28ea3 0x8ca148c4790521 0x28b433e4863809a 0x242601989728cfb)))) (q (q (q (w 0x125446684d91065 0x1464458493b8d42 0x1a8c3ec8b7a9163 0x1f66350884907fa) (w 0x2546109820b01f1 0xb8a4afc6670d42 0x100c27849679652 0x105460549698a1a)) (q (w 0x59400e4415899e 0x59400d401d8162 0x19bc3a1401d803a 0x596246868c8163) (w 0x19a4b5c5870dd9 0xeac1d4818104ea 0x18ec48b496d86b6 0x25be4e282f3122f))) (q (q (w 0x25bc49a82f31235 0xbd417f894c92df 0x27b449a891b0fbe 0x41403c497192de) (w 0x245c4e282f50fbe 0x25be4b789ed12e2 0x624b8c28b1935 0x260a583c37f0702)) (q (w 0x18ec4c94b118c76 0x268631d89a09647 0x26da04ec5750139 0x26de2b385758c76) (w 0x21ee31d864710f5 0x276e35389db0975 0x2c9e26c8bab0031 0x3b2594c5810b0a))))) (q (q (q (q (w 0x2c9a599c4d90492 0xca425c4d91096 0x29a40cb85cd000a 0x28f45634b3981be) (w 0x18041f1865916ca 0x77c16a85d714b6 0x2d1604486cb13da 0x19643c28837158d)) (q (w 0x10140dc85ff019a 0x2d1400f82890bb2 0x29a4491808b06f6 0x27b44d080dd12de) (w 0x101636580b11172 0xe6c1cf80b50c09 0x1a34347808d08e2 0x18e420284d9164e))) (q (q (w 0x2b4e56987f2968b 0x18ec63d4b478506 0x153c5328b229697 0x2d8e2a78b22969f) (w 0x1231dc63b137d 0xa7c2d28b6781be 0x29bc4d04b4f969e 0x2d3c2a189c896d3)) (q (w 0x2cf43414b4f8d96 0x10643484b3d8d1e 0x13641298acf0df2 0x2c845db816b0032) (w 0xc040ea8b99052e 0x153c2ba42538c72 0x15b427a8b230a26 0x10661fe8ac90976)))) (q (q (q (w 0x2b2420c80ef1665 0x59400c441987fa 0x18e426c860503ba 0x1f7c18c8b3883bb) (w 0x15d428180151392 0x272218cc6cb1172 0x3144557801518ae 0xc6455e803d10ba)) (q (w 0x22e448b80d31342 0x196433782df0d96 0x12c2eb87870c06 0x94c56481dd007e) (w 0x29d417140158832 0x2c1c0648303164e 0xfec36586390fbe 0x1f7a00ac01507ee))) (q (q (w 0xf8201ec6cb1716 0x64212816317d2 0x1f7c4f0851f0dfa 0x18e43658495007a) (w 0x2d8a01ec2530096 0xf43ef857500fa 0x1f7a01ecb110d96 0xb520eec6cb14d2)) (q (w 0x1b2c3ef42df8716 0x10660258abc8633 0xcc149838b174d 0xc645348419000a) (w 0xfdc3c387650cde 0x54129803d0bae 0x18e40b240159622 0x5600a86711622))))))) (q (q (q (q (q (q (w 0x2d2a01ec60f1389 0x2204360416584ba 0x54433803c84a7 0x75430240158632) (w 0x16042c28018807b 0xb842eb86068633 0x14d2170cacb01da 0x27aa20cc47d08ee)) (q (w 0x123400c4477825a 0x29d62a38b228c0b 0x1f7c06f89c90dfa 0x29a44914aaf8d96) (w 0x2af636587df169e 0x22a609884731151 0x15d44548abd0065 0x1f7c31c868d155e))) (q (q (w 0x14b44e448a98d96 0x26842a38a270a2a 0xc3c00a89ed0f9a 0x248c1a186fd1646) (w 0x245c36587df14d2 0x22e41b58abd0aea 0x1b2c00a89ed1152 0x289e2a389c88a5b)) (q (w 0xcc37e8b23032e 0x2abe36587df0a5a 0x1b044d089b71689 0x27240cb86b114de) (w 0x54588850b0a86 0x142e2ba86cb0fbe 0x1f7c03e8b391121 0x29dc2854abd8d96)))) (q (q (q (w 0x1f7c55e85431392 0x22e448b85750d96 0x14b40198aaf0d96 0x142e36588a90fbe) (w 0x29bc2ba87a31341 0x27b43c08a750dfa 0x14b636587df002a 0x21ec53785591645)) (q (w 0x1f842b883711342 0x14b441b86df0dc2 0x1f7c32289c9122e 0x22e426c814b0cb2) (w 0x544f6850b0cde 0x26dc4d0452d8d96 0xcc0cb86fd14de 0x19643ef89e90dbe))) (q (q (w 0x27b4285866f1172 0x21ee29686cb002a 0x268427c89b70809 0x1453786bf0066) (w 0x22e426c8a6900fa 0x1ac400a850b0cde 0x1b2c3ef86fd0aea 0x10143868b22880b)) (q (w 0x14b453b896f138a 0x9ec43d88370ef2 0x27b43ef8a691246 0x5648b86cb002a) (w 0x10e64e8add0085 0x101613786770d1d 0x1a5a285c0150c75 0x165a296c277092a))))) (q (q (q (q (w 0x2b3454045958b2a 0x2684491810514ce 0xcc00a8561169e 0x27243ef855f1446) (w 0x2c422cbc6cb01be 0x165c2ba8b8b0c12 0x1b2c3ef855f0a16 0x22e42b38b688b2f)) (q (w 0x18ee36587df0b2e 0x1c365ca860b1389 0x142c31d85750a36 0x59231dc6cb0fbe) (w 0x15d44d08b8b1506 0x1744e485630ade 0x157c2cb88b90c76 0x59636587df002a))) (q (q (w 0x288a2bacb9704b9 0x289a2cbca110b0e 0x1b2c3ef801500ba 0x1474386463b9646) (w 0x1b2c3ef863b0a16 0x1f7c00a88948e1b 0x294a43dc70d0d96 0x18345a089c50372)) (q (w 0x13e40ee892302ca 0x26841f4804d122e 0x1f7c31d887b0a22 0x142c3868b110d96) (w 0x59458c89ec82cb 0x1f7c31d86b10e1a 0x2b1200ac0150d96 0xfd43f641658b0a)))) (q (q (q (w 0x293c03e88f283bb 0x18ee522850b8d62 0x20a441b8b4d0c81 0x1fb62eb80ec8e1b) (w 0x21ee48880c11319 0x22a64d685471325 0x241c48282f31271 0x642c38a0c9173)) (q (w 0x245e63b8b6a91e7 0xe1e1c2838711e5 0x1b9a479c17f0031 0x2752122c6e9048a) (w 0x261a491c3e9162a 0x1dd44918925104e 0x293455b87570f7e 0x161a491caed0b8e))) (q (q (w 0x1ba41c2c6e7070a 0x19de33b85869273 0x24e433b83870dd5 0x16e422b84ce870f) (w 0x51c19b467780ce 0x33941ef84d492df 0x65c01944d596ae 0x1d7c0974993800a)) (q (w 0x8ac21b864b0a76 0x2d92115c4b11956 0x1ab24d0c3e90a0a 0x2405149ad8d62) (w 0x1aac26740a3818a 0x199c31849b78d4a 0x264c53b80a0938b 0x145428880a114d2)))))) (q (q (q (q (w 0x27261a180309327 0x2bda4eac51b1515 0x27b625182f104f6 0x28362eb85d90105) (w 0x17642eb80830b25 0x27b448945938d52 0x26744ad89a9128a 0x28461228a4e93db)) (q (w 0x35e06d80d713c9 0xf042d786b107c1 0x36e28f84250846 0x18c431a847b0881) (w 0x1afc61b893a87c3 0x59c00d44238a3e 0x11ee211888682cf 0x33fa443c17f0a49))) (q (q (w 0x5b426a447b88f6 0x14443588ba909ea 0x1f42ef44d5895e 0x33fc23d89bd11ea) (w 0x177e14c86ac88f7 0x2da49dc51f1515 0x12ac0a38643087e 0x6942cd85348c87)) (q (w 0x15b40b680f0937b 0x2afc29d40f195be 0x11ea3a9c4ab0ea6 0x4bc19c4a27949e) (w 0xede1db83b894eb 0x231c17a8aa11195 0xee61a1827d0562 0x23dc1dc80c1118d)))) (w 0x153c2a388eb11ce 0x3b9859e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,74960263815619088436625428),(2,1144037462735388731),(3,237711691473129644083082559492),(6,15089733908562725355524),(7,136903023509662),(8,1076490618170753184),(9,14362566807),(10,15704498285),(11,130856984846505),(12,13825851550),(13,981874339568910491),(14,119857237680279),(16,623989487837048319646121607254),(17,1062978720179380399),(22,136904298799287),(23,1121522766086627540),(24,11363577188362450542617),(25,16711630906),(30,1071983718196240553),(31,873798943896756375),(32,1711436585058607149),(33,17114800343),(34,900821092356399268),(36,145140367032329),(37,1376393),(38,1638537),(42,102816686727318),(43,9002984002601856114883),(44,9002970490152766644379),(45,15089778950057228369924),(46,136904634491092),(47,17114259631),(51,13691617436),(60,16712106167),(61,14942214005766452543494),(62,16711852233),(63,963883583378350243),(64,107214464581781),(65,959373385405841557),(66,1067480119575486633),(67,968389381894693023),(71,16118796210822106865371530018479538180),(74,1585390220445679633),(75,11437373172956055117849),(76,11400659827144530518054),(77,103366625961301253300936735),(78,115465033918149040544563231),(79,13020446739),(80,123159933780093),(81,3501622658611193589859203467763243903359320085),(83,1270064574820999191),(85,604178819028922218022511591575),(86,106663500800149),(87,116011497177237),(88,17114652859),(89,1099002568255127703),(90,57430913249739798144680103),(91,63475763668198435427893396),(98,10182981046451145187346),(99,959373384130732181),(100,13020618931),(101,131407546245311),(102,11437233557519181594646),(103,14228349077),(104,73753219726077949579198619),(107,14456936645532034035208933836733857796),(108,93696436745360302324047897),(109,9187491972986416210056),(111,2089179),(112,12617996332616766644249),(113,4685936917166395187255),(114,10256777031044749778962),(115,9003078579843499704525),(116,1148541064644771998),(117,968380583385489559),(118,968380584794800279),(120,8523364153085176234147),(121,117658684211351),(122,1058448727709327517),(123,117659959279767),(124,102266125508775),(126,12544182333624451407892),(127,123159329726664),(128,140200014946454),(130,16712114228),(132,128654940856372),(134,127242689393615866515603464),(140,210015244501039),(142,873787398823321755),(145,873801142919995547),(146,139104194756833),(148,873801142920011931),(149,986394981894971547),(151,986394983572717723),(152,140203236507835),(153,14295916706),(155,208915598319661),(156,12080865429),(158,981901278274625576),(159,13355938164705535516714),(166,75264118786712150382067913),(167,11437553315291949621270),(170,94909827262577443265282079),(171,837759151493054619),(172,115463853326510728799469599),(178,8302007728900404600991),(179,981889733067243675),(186,855785096552505507),(187,118479416146543790858043398),(188,1396215943801511943),(190,1071979870442553520),(193,123156108132508),(197,855784546461147305),(198,1342132618984276011),(199,93997598262078939068661795),(203,136903896236219),(204,8781690619463535542440),(206,93090424327064095132254233),(208,1071983720075288751),(210,120410617757855),(213,10773132750418941878306),(215,7859231810341714550933),(217,94569275629730),(218,8265042163915212234914),(219,14130701415250976653354),(222,16040943774),(225,2089281327771555914135819929124868),(226,1099007516393103538),(227,10847144907794660253730),(228,16980582583),(229,127007418769566),(235,7933005284633898033310),(236,1135030266031161430),(238,7969961830874359603395),(239,819750800968704162),(240,130304208838818),(241,9187550531877542207657),(243,14094370921041806483550),(244,14499523693536048365572),(245,70729097265500169176367258),(246,7527086826525925015688),(248,900816693840101540),(249,69822624248208382976475305),(250,129208119910569),(254,8523364145387386757278),(261,130857656139949),(262,8191327264458147487945),(263,129208120090800),(265,15772475558),(266,1062978719373877406),(274,1459212463790161989),(277,8670956120072623972533),(278,1053937981793280162),(279,855786745484386458),(281,75264155491030419136331912),(282,1071986467646447789),(283,103915929772194),(287,136904298897591),(288,1342104577746755623),(290,140204176163047),(292,130857387614403),(293,118761551593620),(294,4685914399168258334775),(295,8707921658667725242543),(296,127008761061551),(297,1121523313157791913),(298,127007217705118),(300,846779546229661850),(301,1121523314969731241),(302,1121520015696625833),(305,138553901777020),(306,1008921229187940551),(307,38387453542908282603651134),(308,127008761307339),(309,9335061410429848117417),(310,29621929599373639917387798),(312,959378882964111529),(313,1040444775902650537),(321,93696436884974090198638617),(322,1878054926387961875),(323,21103076649220553042591711637287256068),(324,1040449175089889443),(327,13020602547),(328,1008928926440448191),(331,1040442027123564713),(332,13020651699),(333,569520428339951007454146871446),(334,614088083216772623535689056406),(340,841825826218405933860268695589),(342,15089787958356128956422),(351,7527100343922078220436),(354,101166412513444),(356,1040432681140428963),(358,1013430327178879126),(359,3416373),(360,1099007515789058211),(361,529867354539100254012531130398),(362,8633950029289935356063),(364,6288116494234482923782149209735209),(367,8633950027640399478943),(368,71939609631215274062962839),(382,127005875413161),(383,16711606453),(386,127006881923230),(389,65139919988399491358999267965487153158),(392,38387453497865138430525490),(394,102265051635863),(395,855787295441494176),(396,123710025162926),(398,9371999958214516793416),(404,614047881636513425223609442359),(415,4685936913868196036687),(418,208915598368813),(421,188185324230183448801647394820),(422,9298226478424239046832),(424,210564866211900),(427,73752002110347100885827732),(428,881511234947517659560595226660),(429,13691756725),(430,76774648619681962946633753),(432,16980213949),(434,129208119845033),(436,1099007515789025443),(438,73751633161954827477205143),(441,117572721930475793989894150),(450,140203706294463),(451,2089185),(454,16980484252),(455,11363577185613537116185),(456,73752998414688659489358005),(457,32342234058941789287006258),(458,1144028117624897718),(462,9187577550725990449343),(467,103366241099936),(474,100617059377302),(475,229252805451826),(476,15385147554160391397393),(478,12617996333166656921670),(479,12617996333166656823363),(482,124808261599429),(489,210470662604424519479910858758),(490,11953868503918762827842),(495,112163609419970),(496,71335294344911141041881258),(498,9777116656828877504516),(502,3800452665933491101746),(504,12027664488512367419458),(505,30830375736082308503060484),(514,17114693807),(515,1035941177416278210),(516,1035945575462789314),(517,1035945575865450695),(518,1035945575865442498),(521,93090424327064095132295193),(522,604180029061690609857273118919),(524,120410617798855),(525,8781713147908308115632),(527,8523328119890110873736),(529,136904701649097),(532,1098996520874254537),(534,1486237360290619461),(535,589327771199949475862355165379),(547,127008761307302),(548,7343049350197241128486661276581930),(549,11363577187812761837597),(556,15973589168),(560,13624737989),(561,193137688850243785514731831302),(563,1486240109874995269),(564,12617969311018801291286),(565,1117021365884412015),(566,12618144953603694714902),(570,1058469622456901793),(571,986392784549617823),(573,139654688211070),(578,6288116494234483464275679225823288),(579,117660831694999),(580,1040432680737775752),(587,1008921229322191048),(597,14698569890),(598,117571356758811707972272146),(601,1103502317779673239),(602,8707921670763829485747),(604,1040455223477985475),(605,14430134434),(606,76775940112491886425079830),(607,113262516986030),(611,16711876791),(612,1103504516601798815),(616,9150598492536249680032),(618,75263565330341245471998134),(620,16040911006),(622,8437715154446058632630768436035609),(627,963880284776317104),(629,1004422027338637506),(630,1071985917353828522),(631,8523413698179575169175),(643,136354475966553),(645,136903493337142),(658,918837140133249183),(660,136353670561861),(662,129757473218729),(672,8523409194030192017609),(674,12544177830023884349465),(685,11363577187812560371741),(686,130857656131789),(690,12618036870511105581135),(694,1040449725718405270),(698,136904298627241),(699,963886879764799528),(702,136903627710633),(705,1878059875398467634),(707,140202833862830),(708,2576098778990725929651257982918681),(710,943338722939239514189217447961),(712,1540348726211158023),(713,8523418196279563821224),(714,140202699579566),(715,17114603707),(716,1144037465621479638),(717,1008928926440472734),(718,1099007515789009059),(720,909835989534924979),(723,136904701567177),(724,1099002018566676628),(725,103367843513966311968006217),(726,9372067519907119923259),(727,136905574064329),(730,68010305542544250394509487),(731,70729171052474814881349786),(736,119860459299015),(742,136903896236201),(744,69823804956933137469309123),(745,1878059874324602930),(751,1099002567986790587),(752,29621929590366440528429076),(753,693273021504043199033845661704),(755,1342130966160039973),(766,972891332456005768),(770,114912455409822),(778,98966516719765),(780,123709555318944),(785,8523296583146639065257),(797,16711852086),(800,517250301749835605491336490396707723460612),(801,4766908531723662293540040319647894),(808,16980582584),(810,2072820),(822,38386973837479376612474902),(827,604182749439946160400485417116),(829,8671010170415716090014),(830,9187518998432873636009),(832,114854815871939288167710774),(836,8670956120623252308167),(847,237501088940082),(859,139104060145845),(862,1785062519713513823463338049437704),(868,75264118741675603815604374),(870,123709555400911),(874,139104597401788),(887,14351864145614343290884),(888,1099005316765802659),(889,14499438098204019703812),(890,139101979877552),(891,14647012050793696116740),(892,1071983718196175017),(893,569483248557709473859642834972),(894,16711950549),(895,14794631044877875544068),(896,104465752727712),(897,122608164405407),(898,103366625961301253300871193),(899,1896069325031907378),(900,11585118262331840045082),(901,3547445),(902,571695480457185759645476436605634275753988),(904,846779546229620895),(905,14315015698961427202052),(906,116560783286356),(907,14610163604140780027908),(908,954879131828789412),(909,14942204997467551956996),(910,130869835760325128897200163),(911,14351918195407746891782),(912,16980541627),(913,14610172612439680614406),(914,123709555343455),(915,123313754401981196552126482),(916,2072757),(918,15839396009),(919,11363464596172608577555),(921,3416445),(923,1058466322848170138),(924,75263934292250365412196503),(927,3449113),(928,1720444883556876367),(929,17114710203),(930,571992983060721462096893911176),(931,14351972229807048187922),(932,3383639),(935,139100771770522),(936,73753145925589205517770901),(937,8634062623128910315674),(938,233103042428978),(939,227055728476210),(940,3219749),(942,136905573990583),(943,129758144454851),(944,972894631594729629),(945,1720480069539602519),(946,1040455772562571422),(947,11437553315291882373142),(948,3219755),(950,11437233557518980341782),(952,231453774987314),(953,309511307094174456653900324889),(955,855785096552456355),(956,3449141),(959,136353804779609),(960,3449175),(962,3449143),(963,130857387475139),(964,1076483471210889374),(965,3547447),(968,119861130461267),(969,3416379),(972,3547451),(973,819750801170038951),(974,20770729053268071102268319071845089284),(976,17114685662),(977,12618009845614806229017),(978,3416411),(979,235302065684530),(980,3320792278522405650501),(981,3219781),(984,12215083159),(985,229253677752355),(986,1121518367436087446),(987,3219787),(990,15772475590),(991,3514711),(992,3514715),(993,229254751731762),(995,3416421),(996,3449173),(997,267424670415232505818739146772),(998,26297272802366881110859801),(999,846827762958868537010020950038),(1000,1121530462735163601),(1002,242664660703714292890232872985),(1004,1103508916796055753),(1006,943339629854965154045613096985),(1007,138555110015085),(1008,1720444884026613847),(1009,134705074364570),(1010,7969961822627082551445),(1011,16980467925),(1014,8523418197379008184471),(1015,117660563300503),(1017,14093884482798926389303),(1018,3449189),(1019,9003069580890380656821),(1021,3449191),(1022,3481959),(1023,16644636775),(1024,3416427),(1026,3481963),(1029,767587509710524341666581987366),(1030,999919527893885087),(1031,1058449279075770522),(1032,16644882600),(1033,1121520016233668806),(1034,73752739966599250721382558),(1035,1139515171880190122),(1036,918838790139035802),(1037,1040449724510290088),(1038,1040453574143271080),(1039,1071985918628880557),(1040,1099005316765753507),(1042,17114652862),(1043,11363757331797856657449),(1046,139104060137651),(1047,1062978718233223331),(1048,2810167),(1049,8781690634857973399710),(1052,963883583579685063),(1053,3137883),(1056,963869282814124084),(1057,136904298897592),(1058,14351958748145626693636),(1059,1035941177416278213),(1060,1071983720075550921),(1061,129757876068510),(1062,1121514518205620393),(1063,1720444883825385534),(1064,7932955736241568268447),(1066,93096659623816177224441909),(1067,114857251076368393546211388),(1068,1387139475112747028),(1069,127008761372879),(1070,1013420430366113928),(1071,16980582569),(1072,130305551278274),(1073,75264155567593262807326882),(1074,17114603703),(1075,136904701305001),(1076,1873567271356948535),(1077,116561655005225),(1078,2072789),(1080,1008859096914763817),(1081,8634116682268498550978),(1082,9187537021625664159913),(1084,15906726044),(1085,981901273039544341),(1086,136354475982937),(1088,1121531012893302953),(1090,11400367093718708535338),(1091,1013422078895194271),(1092,8523287575947384266902),(1094,102816619503766),(1096,138553499271380),(1098,136904634466504),(1100,762626076966171254961583095862),(1102,1099007515990450354),(1104,5050889508714959228579277161291925),(1106,242661032893111665791353634836),(1108,1053962173800226922),(1110,1720444882952609847),(1112,123709353959584),(1114,120410819125402),(1116,100067638190121),(1118,1053965472737763434),(1120,1071985916682657955),(1122,968387181864665239),(1124,8781713157805590405283),(1126,127008761315503),(1128,71939757254718455763452074),(1130,17114652847),(1132,117661972283475),(1134,1711436585125765173),(1136,1720444883556900943),(1138,71939609595186476439896226),(1140,119860190576730),(1142,878304192523108507),(1143,1148554810620690556),(1144,846820507485345285507501449298),(1145,123708883976353),(1146,2072825),(1148,11437553315291949621286),(1150,1148518522441580710),(1152,11437247068867953737750),(1155,100059383767081),(1156,1523770),(1163,5111746613538517015654947988348978),(1169,2810206991018229595240820199962944618109509682),(1179,9371927866528571777064),(1180,17114710241),(1181,136904298799285),(1188,138551887888425),(1191,9408848406518311665822),(1192,8781708652006939771051),(1193,1135017065582338117),(1195,1135033563357708412),(1198,900818888433238057),(1199,1103511116825706667),(1203,8523413676736950714534),(1204,69823768117495333209653455),(1205,1148548761964232878),(1206,1013422079096586421),(1207,7010605014608973611157),(1208,927842690590482582),(1211,1144041311227420798),(1220,1008916274606768169),(1225,1144051209114148989),(1229,11274887192),(1232,103366958029716177233043481),(1238,1121520566325100722),(1243,118761551593651),(1246,8265127751002111983818),(1250,1062978720179699882),(1252,93091900179183281451212825),(1253,14351949740946371952644),(1257,954809304316551209),(1258,136904298897589),(1259,1062978718837366954),(1260,8523413693780588945577),(1261,1040449725584162985),(1262,136903627808952),(1263,1071986469458452675),(1264,129757473218735),(1265,14462598659850004201478),(1266,1582191371073917402547305542893572),(1267,170980635459634),(1268,1720444884026351671),(1269,104466155479194),(1270,554663031953045578087322615870),(1271,104466222612649),(1272,113262516822174),(1273,138554371817629),(1274,1724175665335251888982071854546948),(1275,9334971328538272587835),(1276,14499483139698522718212),(1277,1008923978503028819),(1278,123158724870185),(1279,1071985916481134748),(1280,1099007517198532786),(1281,14130777950053544157206),(1282,93694961032856553415655449),(1283,1008898681950609445),(1284,3481957),(1285,13423149080),(1286,1040456322788008085),(1287,139104597156043),(1288,1148554810150936745),(1289,115457101728133599696740407),(1290,1630363545428901930),(1291,8456454161),(1292,1630371791967707210),(1293,129208120066218),(1294,959369537115234473),(1295,1071985917487964323),(1296,11363757331797856657444),(1297,17114579131),(1298,17114603710),(1299,139654688833662),(1300,73752776990707731997933716),(1301,1116993324109840424),(1302,9187518998431061680297),(1303,968391031363518614),(1304,1008906378532036661),(1305,29621708125842119395303462),(1306,8523413693780588830883),(1307,16712106165),(1308,1144045712696983711),(1309,123709958037705),(1310,3137879),(1311,1751954682080706564),(1312,1071983720075485385),(1313,3383679),(1314,16711852215),(1315,3416405),(1316,999917878962200774),(1317,3514709),(1318,8486484168587598291027),(1319,16712106153),(1320,101166412513416),(1321,136900540416136),(1322,136903627808964),(1323,981901278274281512),(1324,17114579127),(1325,8523413684433464918178),(1326,104465887043734),(1327,16711868627),(1328,140200283381914),(1329,1013414382380908701),(1330,16711852201),(1331,136905573982409),(1332,2039989),(1333,13893198000),(1334,136905573982421),(1335,16711868629),(1336,103365905473687),(1337,8191322758109673889942),(1338,66195846807381092850811042),(1339,16711901353),(1340,16711876821),(1341,1720444883154165822),(1342,138553901154377),(1343,1071983720075288745),(1344,15436677288),(1346,3514649),(1347,1004406083547381919),(1348,127008761045161),(1349,16711876789),(1350,9002984002601856114889),(1351,13208440772759499882534),(1352,1058472921193439433),(1353,136905573720233),(1354,127007553093807),(1355,15973843113),(1356,15772475463),(1357,125731753624171893032935449),(1358,855784546461098150),(1359,15503581347),(1360,136904298946729),(1361,1040432131049070728),(1362,100067571908759),(1363,127006881923183),(1364,1860040527677186101),(1365,125731495252644226545369113),(1366,122060489269402),(1368,11363464596172608782381),(1369,1099002568187986082),(1370,1008898684031033397),(1371,1927594522087743541),(1372,1139529467276443796),(1373,8781690615065019236521),(1376,208915598762044),(1377,127008827957397),(1379,1720444884026662999),(1380,127006882062499),(1381,1071983718196240547),(1382,16711590057),(1383,828762948495548552),(1384,131405465313438),(1385,11474446824332170059831),(1386,17114652894),(1387,93090424309049696622772249),(1388,1144052858851328126),(1389,72241988714110318246510746),(1390,17114521807),(1391,1040453574143418569),(1392,1040435979809603753),(1393,1720444883153936415),(1394,1004406083547447455),(1395,1071983720075174051),(1396,1062978720179552432),(1397,11363577186163292930067),(1398,117659019305046),(1399,123156577386569),(1400,1099002567986733239),(1401,855786745685754026),(1402,11363464597822077575204),(1403,242662544862056434120058617881),(1404,29622150964808873643917362),(1405,116559507521609),(1406,8818557091511151231133),(1407,15705358435),(1408,1139534414273282217),(1409,1148521271354851497),(1410,1148541062564192425),(1411,13825990839),(1412,136903627808916),(1413,102266796671027),(1414,17114603679),(1415,140201692618921),(1417,14093884488297558581335),(1419,1720444882482815007),(1421,12617996333166656921622),(1422,1896074272699867186),(1423,11585127268431583174682),(1426,130856984846512),(1428,1062976520753766615),(1429,17114579103),(1430,15033704603),(1431,8191327264457543295155),(1432,123160268906652),(1434,1058450378654703779),(1435,1720444883825385566),(1436,136904231837908),(1437,557140121031371536258101895318),(1438,9372008967614808588462),(1439,127008760520775),(1440,232759326963731764562383650841),(1441,1004407182857732255),(1443,38386973832960382882734105),(1444,93091900048575593386844185),(1446,1720444883153903647),(1448,104465953955995),(1449,1067481766225600674),(1450,138549740404839),(1452,123709957972128),(1453,8486511180289757937703),(1454,1720444884026318895),(1455,14966972592),(1456,9039904513996642443465),(1458,103366625961301252495564825),(1459,1008926725135204411),(1462,136354476015741),(1463,11437260581316170539046),(1464,1144037465285902431),(1465,9187446936989941137544),(1466,120410819084442),(1467,14499577737831759609860),(1471,93694038668630720082337819),(1474,126458065084500),(1476,16644915299),(1477,136904298971337),(1480,1878054926186668085),(1481,16980541675),(1482,16711876777),(1483,136904298799273),(1484,127007486189734),(1485,123709957996703),(1487,123159665344601),(1488,1144050659828088927),(1489,13691756731),(1490,73751411801025943633731747),(1495,1144037459110879317),(1496,756651470199521301),(1497,8670969634171584471212),(1498,1121526613773295805),(1500,17114710175),(1502,963885232645791938),(1503,8781690634857973473438),(1505,972891882211819688),(1507,571995401465880107155968999574),(1509,8523364145386782736542),(1512,1040449724778799287),(1514,69823804839829100253487270),(1516,16980476108),(1517,1040455771018903721),(1518,103366643867802),(1520,999917329072120009),(1524,1013428677173092512),(1525,1135019818724311220),(1527,1099005316765728931),(1528,9372081019710214209631),(1530,7859159753297432559780),(1532,1053968770869780564),(1533,102265185853589),(1534,1062978719843868847),(1535,116559507677268),(1536,126458065649748),(1539,11585118260682169860122),(1546,94909827262577441050689562),(1548,9002857885317668946068),(1551,1135024768069632083),(1552,8707921672961711890605),(1553,9187577530382676279444),(1554,1008910782753538203),(1555,927843789497966747),(1556,1135006073419169829),(1557,999919527893991621),(1560,122608030015637),(1562,846779546632339631),(1563,123709555286175),(1566,841875396936855634202470318148),(1571,106663500767381),(1572,136351656140851),(1575,6369414459848786694579663816376346),(1576,136353804877913),(1585,8523251547150365376687),(1586,92362533806097),(1587,1058450378587398298),(1588,1040455773703495846),(1590,71335294344902343807885467),(1591,129757339050160),(1592,16644882632),(1593,129756332269729),(1594,954862088324022309),(1595,138554169589859),(1596,103366643802272),(1597,128656283598954),(1598,199567937781810),(1599,138549740404809),(1600,138551888248956),(1603,1099002567986700469),(1604,918838790138970266),(1605,614085967227612881314211463349),(1607,855784546461073465),(1610,1067457577842262189),(1612,11585118262331840045098),(1614,2089135),(1615,123709958054089),(1616,16980476091),(1618,517250301749800934404749589343792422502404),(1622,1117005970104869047),(1624,960756323050346804231322861572),(1626,112162938200233),(1628,8265105225301822791752),(1630,7932973754488771240105),(1631,968380585264734377),(1633,10182981076687983411221),(1637,123709957996701),(1638,140203705950383),(1639,17114579119),(1640,1148556457270567036),(1642,112162871017627),(1644,15533275520425351880754),(1646,93694961001328056549556249),(1647,954873083440455764),(1651,116554205945929),(1652,188572821504050),(1655,1035932929870848162),(1658,4827783005190447967763901791666370),(1659,123156577443936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293c46382f51195 0x14740224a838d62 0x1165ca830d04ee 0x2a0c510819f18ca) (w 0xee446f88f7059e 0x2a0e30880148773 0x2bd24e2c5d51389 0x2e5463a813d13a6)) (q (w 0xb3c1a1829f1326 0x2e5209ec49d0f22 0x1e443058a571326 0x1b6c13e85c70f86) (w 0x26442a389aa93a7 0xbb412949d393a6 0x104c15889591256 0x9f4488887b1392))) (q (q (w 0x94e167898d0686 0x257c31b855d0b81 0x172445486670f7a 0x4f436086a10f86) (w 0x1b6c129827d061e 0x2ec463a413d93a6 0xac4510829f104e 0xc34129c34304fa)) (q (w 0xb3c09e887b85da 0x3f4492413d8142 0x104c12e80fd8aee 0x13e4523829f0182) (w 0xd0c36385150a3e 0x15de167887b04fa 0x15dc485825d1335 0xa7c43d86c70a3e)))) (q (q (q (w 0xbd44934577859e 0xa7c2ba890d04a6 0x18c22bbc577059e 0x215c31c866712a2) (w 0xd0c365830f11ba 0x4f402e87330aee 0x21ec2ea885690f7 0x4f402e83430d96)) (q (w 0x46a09ec7330aee 0x215e2f3857780ea 0x21ee1788a031159 0x215a454c0451241) (w 0xdac1268c990152 0xdbc1038c9890af 0xda404f811b00ea 0x14dc2af88571152))) (q (q (w 0x1dbc3a68c4f0222 0x68c2f4871b0dfe 0x9f40cf8029034e 0x150c35883b90f26) (w 0x4dc308844f0aaa 0xd0c3af813d0962 0x81e39988dd0c72 0x12040ab821b09d9)) (q (w 0x1944de8b75034a 0x11841278c2b00c6 0x2c24269851d07be 0x81c15a80b909ae) (w 0x9f418784b10ebe 0x18e409e86b1059e 0x1ccc46e80150686 0x2564549892a82af))))) (q (q (q (q (w 0xad405182f105ea 0xb3c1a1827d15ea 0x81e35884c10f26 0x67c0d380451255) (w 0x1bfc3b78731040e 0x4dc0ab886f0e36 0x15542a1813d0772 0x237400a8611089e)) (q (w 0x11449641578e66 0x28c2103c19f034e 0x2bd4438892d1526 0xb3c1a18157040e) (w 0x240a0abc13d0d62 0xa7c45c892105e2 0x55c37e813c840f 0x28840cf8044827b))) (q (q (w 0xb3c48e847b06ba 0x37c02e8045827a 0x86e06f804482af 0x11ec4bb885512c9) (w 0x55c10d899901be 0x4f4167834301be 0x1b2c1c3889082af 0x151c4cc421b82ae)) (q (w 0x55c09e821b1366 0x3a2022c045027b 0x18cc276847914aa 0xd9c0b78c9903f2) (w 0x1f43d086690dd2 0x1e4c09e8639070e 0x11439988dd002a 0x3a606f8b6d008b)))) (q (q (q (w 0x19a41c2840512d5 0x3a602289c701d2 0x1254128807f03bd 0x1a3c30085ff091e) (w 0x21fc4f2407f8d1a 0x16c420a41579176 0xea45f5834c8437 0x18e454180e8849f)) (q (w 0x632074c73311ba 0x54c64c87090aee 0x131405e87c30236 0x156446e879304fa) (w 0x28c62785470e66 0x1c6c3a687310ede 0x9f409b87b30dfe 0x113c01383b90f26))) (q (q (w 0x1ccc1a1813b11ba 0x18441678343056a 0x9f439988dd002a 0x22ec51f8cb08147) (w 0xee43e180a30176 0x23742278027008a 0xd0c15a87330276 0x1bfa051c2cf04fa)) (q (w 0x113c1dc8731026e 0xed20a9c73311ba 0x8542cd801901da 0x52c3af8537116a) (w 0x1c08d89af0b4a 0x265424c81110a62 0x17e20c6c6ff0e9a 0x23841f788370ff6)))))) (q (q (q (q (q (w 0x1c4c34c8007095a 0x6f431842158cc2 0x16a428686a102ca 0x8542958b6d097a) (w 0x7e400581890cc2 0xc846038c4f050e 0x1c6c4e0876f031a 0x2584499813703ea)) (q (w 0xbd445d89cf132a 0x314178810301f6 0x126426280a502a6 0x1e4c00a86110146) (w 0x2bd407480450772 0x113c31c80b9004e 0xad4399813b11ba 0x2e167827d0686))) (q (q (w 0x14b400c804d159d 0x2c1c1d7824f02fe 0x19ac00a40a384ee 0x1ccc46e86390d1a) (w 0x15e44d140c5891e 0x28a43e187e3094a 0xa437b83b30b96 0x7c207dc4b11176)) (q (w 0x19644e08b2503a6 0x1e1441b86e51426 0x55406c80190bce 0x1dac08d814b00ea) (w 0x15244d780fb0e96 0x67c14f830f088a 0x44405c893304ee 0x2c7c1b58c99030e)))) (q (q (q (w 0x3044ca879312c2 0x24645a4872f0562 0x11400580c5059e 0x1f0a03ac34304fa) (w 0x1c37b85310b96 0x61c11080750e2e 0x258458f836b1932 0x2c01483b90f26)) (q (w 0x1cbc5a488bb0b4a 0xd0c13e82b10182 0x1e0228919059e 0x1a03ac3010145) (w 0x24cc03a896105e2 0x314365829f061e 0x2c0d380451232 0x29c0aa887a800f))) (q (q (w 0xc3c58f80a90236 0x1d340228793053e 0x113c11483b90dfe 0xa439988dd0686) (w 0x27c0c640758016 0x68c560875f189e 0xc040f781cd0fbe 0x9dc3e1807512c2)) (q (w 0x1dbc0d389330bd2 0x14ac2a785550e36 0x9f448c8b6d1372 0xa40cf83b90f26) (w 0x113c00582290c72 0x1b2c00388dd0686 0x273c003c733008a 0x6d2005c04501d2))))) (q (q (q (q (w 0x294c56681f70322 0x2b62014c30d04ee 0x289a03ac47b10be 0x11ea03ac0750d62) (w 0x97204fc0751542 0x28e23d8075159a 0x1d40518b9708f5 0x28e546806680eb)) (q (w 0x2fd2053c075139d 0x2a6183834f051a 0x9c205cc5d51521 0xa2c60c40c5851e) (w 0x1a342288bd881d3 0x175433386490c5e 0x765a8801c81f7 0x2542b3899311c5))) (q (q (w 0x40e27c88eb11fe 0x1f409dc54f11bd 0x108c47a88eb11f6 0x54e47b860f11b6) (w 0x1bea0aac3d9099d 0x13c02981530c16 0x1a4035805100da 0x14614588fc809f)) (q (w 0x14e06483d9136d 0x285a034c67104e5 0xd82035c5610ace 0x1b62968b010ca6) (w 0x5c33a8b9b0031 0x54e24a8b0f0b0e 0x16e20c3c48f0031 0x61a0c4c48f16be)))) (q (q (q (w 0x61e1d6869502fe 0x13c465866f1421 0x9120c6c8ff11ee 0x23d447b41918cde) (w 0xc344ee813a836b 0x23ec02788cb11ee 0x65c39c413b836a 0x151c47382cd096e)) (q (w 0x14540da88fb0982 0x85647b813b11d6 0x23ac10a86fd11bd 0x23ea09dc8f70276) (w 0x231a10ac1b50a8e 0x235c1a1836b0f9a 0x237c10a88e7032e 0x6d447d818d11ee))) (q (q (w 0x1faa10ac13b11c6 0x40c06e82f1021a 0x1bf436288c709f2 0x24c18682150d62) (w 0x13c46588f70122 0x6d447d818d0db6 0x234a048c13b11c6 0x232c47b809110ce)) (q (w 0x29a44674091809e 0x23da048c8f70122 0x151c46f809394f2 0x237a081c1b511f6) (w 0x23dc081851b0a8e 0x23aa081c1b511f6 0x6d447d81030a86 0x2b1c32c81e28207))))))) (q (q (q (q (q (q (w 0x140c04a87e91486 0x13c46588eb00d6 0x285c463813b11c6 0x24408188e700ba) (w 0x146c049404f91ee 0x40c473805d009e 0x122027c8f70122 0x96027802507ca)) (q (w 0x2d02035c6b11565 0x19e450840918a06 0x25612286c08127 0x134081c25d0051) (w 0x105c34a410d8d66 0x199c36387bd04ee 0x26ba086c10d061a 0xd7c35b413b91ea))) (q (q (w 0x182c3968932831b 0x23d424880fb1382 0x31c20dac3610c92 0x6d436c41e391ea) (w 0x3ee32480fb03c6 0x222a0dac8411289 0xdc01d84e90a06 0x37c46188af0ace)) (q (w 0x224c115803283c7 0xdc01d8b410ece 0x85606f88c30072 0xd9c10a8079112d) (w 0x22dc4458a7b0a06 0x1ff43c58837151e 0x78c3eb87db0f02 0xe401d88af0ace)))) (q (q (q (w 0x17435880df1186 0x1bf402e41e38be6 0x78e45d85f303c6 0x158403a8387115d) (w 0x2e5c44742158ade 0x886304860b113e 0x22bc47a8543117d 0x22ec0f188ab0442)) (q (w 0x22fc2a788a283c7 0x296402f85948443 0x1b9c5fe859480bf 0x15f444742298dd2) (w 0x229c304860b113e 0x223a0f1c8bb03c6 0x22cc2d3889f0c1e 0x2b34081422b83c6))) (q (q (w 0x22cc2d3804d0456 0x29a4449410383c6 0xf4435e80c10457 0x13f424d8035006e) (w 0x93e08188a71146 0xbc44478745112d 0x22cc534889305ea 0x103c026810303c6)) (q (w 0x93e445824f05da 0x1e744048ac10cc9 0x224c09b8b4113f2 0x2b1c4458a690aaa) (w 0x1e0439988370aa6 0x159c274866d0fa6 0x1bc01b883f0076 0x22fc03980710072))))) (q (q (q (q (w 0x1bf4457850111ea 0x40c453824f03c6 0x11444d4039809e 0x1f4c18480b11126) (w 0x22ac251821509c6 0xe446180df0d82 0x1bf445f88af0a02 0x22cc01b803b11ea)) (q (w 0x1ac408188a703c6 0x1f444f4039849e 0xbb40bc40458072 0x1e2c11086510392) (w 0x228c27d83bd0fb6 0x230c2b3803b008a 0x8ac08188a7115e 0x1f429f88a28077))) (q (q (w 0x22bc01d80df1156 0x42a01dc039113e 0x222c48380c109fe 0x223c44984c71146) (w 0x2e5c49d851f0dfa 0xd401b873b0076 0xe444f8103114e 0x164427f888a806b)) (q (w 0x229c01a87491146 0xd601d86fd0206 0xde1fe89db0a81 0x1fb201cc4d9177d) (w 0xc044ec88891592 0x333c00c403b87fa 0x13640bf88b0808b 0xd445d406f802e)))) (q (q (q (w 0x11656e8044806b 0x1c62eb85d901d5 0x1ce31b847911a1 0x25cc4e080e312c1) (w 0x31244b940e3939e 0xb9c3f782e28207 0x70e02781c282f3 0x72602780350c81)) (q (w 0x27e20f1c04f0e25 0x13c38b4215809e 0x16e027805a8443 0x1bfa115c04f0e35) (w 0x13c03d424f809e 0x13c156407b806a 0xd438f4251806a 0x13c39142ad809e))) (q (q (w 0x13c4f142cd806a 0xd43774309806a 0xd7e01a86f686bb 0x321b4c0350de5) (w 0xd4143400d806a 0x13c0bb4287809e 0x13c5bb4177806a 0xe1601a89ca86df)) (q (w 0xf4a0f4c03503d1 0xdca1dcc035009e 0xd2a1b9c035009e 0xd4652434b809e) (w 0xd442243d1809e 0x23e027808e87a7 0xf9601a804f13e9 0xc2e02780350615)))))) (q (q (q (q (q (w 0xfbe01a804f08c5 0x101601a804f0e19 0xd601a804f01ad 0x9b2027c04f02ad) (w 0x24c406e85050b9e 0x293430683e91206 0x25c41889a081af 0x24dc48f8903124a)) (q (w 0xd740f141579252 0x25042518942882b 0x113e1af82cc882f 0x78a231c5431225) (w 0x37c4d7447b8e8e 0x26e44d18ba10ac2 0x12f608187568903 0x14ea262c3830dd9))) (q (q (w 0x2e8a271c4ab025e 0x8740d28a870866 0x87600f80890962 0x10dc633864300cd) (w 0x8be0968335045e 0x1b7a27dcac11399 0x273c4e38b89036e 0x14c651c868c836f)) (q (w 0x14c43008659036d 0x114422a84270abe 0x7e4045844301be 0xcec16a819b032a) (w 0x20340b781a5025a 0x66c4d684b10532 0x20340b7833b05aa 0x65614c812d0962)))) (q (q (q (w 0x5b40cdc22f0349 0x65414c84b102de 0x16da0b7c12d155a 0x1a94259837b0336) (w 0x7c09680890962 0x10fc0d2419582de 0x2020cdc16f0962 0x1d4c26b821d00c2)) (q (w 0x5bc00f812d0962 0x66c1bd8477032a 0x2a20b7c12d155a 0x5b45524195835a) (w 0x13640d080188337 0x73c14441a590b6 0x87630689b4836f 0x8be4bd860d133d))) (q (q (w 0x4ca10ec21d12fd 0x175c2e841b7836e 0x110e04184d28513 0x5e20eec50f03b9) (w 0x22843644179852a 0x15b433884ee88a3 0x166a23bc84915be 0x2bca259c08d0112)) (q (w 0x168414c44ef851a 0x1ba4148862e8a63 0x29542288b088523 0x2244534857488a3) (w 0x22422bbc13b14ca 0x4ee09d85a50982 0x263403e857711d1 0x108c4d5413b8276))))) (q (q (q (q (w 0x24ac307860b12fa 0x745ee45778aee 0x76181805506ee 0x123c24988870031) (w 0x15dc4d4457d8d26 0x15de4d7813b8276 0x134a2c3c3fb0bf9 0x2f522c8c6a10d4e)) (q (w 0x166e180829703aa 0x8d2098c13116e1 0x12d43198a7501fe 0x6f43268211103e) (w 0x5bc2588bb305a2 0x1d406f813a81ff 0x24a411ac5670ac2 0x8d44cf44b5925a))) (q (q (w 0x1ac40504235936a 0x159e3078cb88ac3 0x2f605e80c30829 0x3fa061c7690611) (w 0x157c0cb86b100fa 0x16b207fc6db16e2 0xcc36d841594d2 0x293a07fc0ff0d62)) (q (w 0xcc5348005021a 0x1e845b8802f032e 0x1e8403a80ff0abe 0x1f42b3402f8abe) (w 0x293c06f8075096a 0x81c49140ff8d62 0x2b5452782cb046a 0x1ac4365807d0c76)))) (q (q (q (w 0x2dc4511803304fa 0x28dc07f81b50abe 0x182c11a40ff8d62 0x158452784b515aa) (w 0x43603a80df0abe 0x43436d8b3916e1 0xe6c5af40ff81fe 0x19bc412809519a2)) (q (w 0x4364ab809595aa 0x2a4c4b1827b122d 0x2094049824506ce 0x10c4d284a30cde) (w 0x2b344a680df0276 0x24e4c38a7d021a 0x1afa086c2570f35 0x224204ac09511de))) (q (q (w 0xe1c06f80950a3a 0x2b4c0a740938126 0x6d61b981e2812b 0x24d4307807d130d) (w 0x2e5463f423594ca 0x4ec24e85e0848b 0x265c4e1805d0b8e 0x9144c34257846a)) (q (w 0x291c5348c3c848b 0x24c4e8846d0fa6 0x258c4d280dd046a 0x17344d8446d9236) (w 0x265c4a9851508da 0xa412284f9046a 0x9164c38c7f009a 0x261c11a85cd18fd)))))))) (q (q (q (q (q (q (q (w 0x261c5168a7c88db 0x12d61228949126a 0x19f428480c104ad 0x265c4a989871236) (w 0x297c13e8245046a 0x252449a84b5129a 0x2aa43e28c3c84af 0x4ec24e8953129a)) (q (w 0x269427e846d18ee 0x261c11a899704ae 0x2fbc431425794d2 0x29a4131888104b6) (w 0x91412b89750526 0x8ca12bc98718fe 0x320453e8875052a 0x9144c3804d14d2))) (q (q (w 0x4a419a423384ae 0x25d419e801c848b 0x12741678b91056e 0x7611a89970276) (w 0x224212bc58116c1 0x2d5212dc23500ba 0x270c12d851f172a 0x29dc448425b8466)) (q (w 0x8cc12d8423046a 0x13fc2c4808e84c7 0x138454c8c76852b 0xacc3ba87490eae) (w 0x34c3e987ce88db 0x25d40cb8055003a 0xc0c236869b04fa 0x30a417a829512c6)))) (q (q (q (w 0x26ec5f88263126a 0x269460f84ff0846 0x220c48d85a70182 0x2534119899713a2) (w 0x24c11a825b14d2 0x2bba02ac8f5003b 0xa6026897f0052 0x1362049ca4f1501)) (q (w 0x1a942ff82e50702 0x256c03c83030d42 0x34c1f189130e0a 0x1f4c5cf8b1b077a) (w 0x29a40198945027a 0x27ec07f899d032e 0x4f626080a10982 0x4f4260805d0141))) (q (q (w 0x26d44268cf68143 0xa405085170fb2 0xe3c5ca8a06827b 0x256c13d87570eea) (w 0x4ec24e8913027a 0x1f6402e89b50b8e 0x28428b84c1020a 0xa40508a670052)) (q (w 0x28651e80e08053 0x253a014c54f0051 0x13da070c6eb0992 0x116c4f0413d85c2) (w 0x109406dc0db0032 0x2e545c5804b0b0a 0x147c24a8a6704ae 0x11f40a642338052))))) (q (q (q (q (w 0x12542118b8b1026 0x8ce0148233029b 0x16042c280db16e5 0x2e5c5c5814d0096) (w 0x1a2450d40db892a 0x84c3de820b01f2 0x16fa07cc5d50cce 0x13ac5de84e7074a)) (q (w 0x1f4429c414d8a2a 0x77c04488cd11da 0x27cc0a6801f078e 0x1b042ff860100fe) (w 0x1fe35f851501f2 0x1de452189e91131 0x2bda0a6c8291046 0x24144a0836b0936))) (q (q (w 0x2c2c46e86810212 0x17143834235802a 0x22b40ac807f05a6 0x196432e865f1132) (w 0x5343bc87851486 0x31ec11a88291046 0x2c2c28a82ed01f2 0x65c35f86c10066)) (q (w 0x1b2c2d2852b00ba 0xa41c3807504ba 0x4ea03fc2330982 0x1fe03f80f98a8e) (w 0x4ee45c8207123d 0x271203fc07900fd 0x1454263414d92be 0x94c209820701fa)))) (q (q (q (w 0x8cc01487c90ef2 0x65c019834304fa 0x1fc08280c10982 0x18e40a6801481fb) (w 0x17403f810511ba 0x53626081970066 0x3f420985091249 0xcc1a1827d0466)) (q (w 0x1fc08284c1032e 0x282c0a688290ef2 0xa203fc0f90466 0x29a403f823304ba) (w 0x1fe13488388053 0x124c2478b0712d9 0x9ec3b640f985f6 0x12ec07684f481fb))) (q (q (w 0x144c1fe8ac90972 0x6044f881ec829b 0x32d41ad83a702c2 0x29620f6c48f0926) (w 0x142c4aa4207929e 0x8ce47a89630052 0x1f4288807f1435 0x4343de85d50d7e)) (q (w 0x1ae43fb407f8426 0x2a5c0b084d8846b 0x58613b83a9074e 0xcec45a82170031) (w 0x5bc3af8299025e 0x4cc35c844284a7 0xf74063806684af 0x96e09984cf09a6)))))) (q (q (q (q (q (w 0x6b4637813301cd 0x1ae41d482c1160e 0x976145827104ee 0x6b415e813309a5) (w 0x15c12b42638d72 0x1ddc02bc6b90266 0x18642dc825d0732 0x976145827101f2)) (q (w 0x2354586867f0031 0x191410a42699272 0x9dc18383a8852b 0xb4e1bc84be8583) (w 0xb8636c8ccb0719 0x4941c6868b14c5 0xe8c349412585c2 0xd8424986530b7e))) (q (q (w 0x3540e14125824a 0x2f620e1c14f01b2 0xd8457e42e196b2 0x1a143438653071a) (w 0x1ae40aa82568747 0x55412d43a58266 0x50400d41558266 0x96e59a8c6702d2)) (q (w 0xef617d828b05c5 0x1652022cb2b0089 0x6ca022c045193a 0xa3416382c3060e) (w 0x1a1c41641b3869e 0x1ba43c48ae50e06 0xb1e1aa837d0dd6 0xd7a1e3c8d50b29)))) (q (q (q (w 0x11341ea44138502 0x110e0068726884b 0xb540768bc705d5 0x2bc450085d90bae) (w 0x177446442d58526 0x11b604084d6889b 0x1c5225ac02900a9 0x12fe47a801d0052)) (q (w 0x131e03c86af1121 0xb443544e1832e 0x74014892709c2 0x291425f80790d5e) (w 0x13ae3d485f089c3 0x12c4168873705a5 0x114c26b44f58d62 0x13f628d85ba88a7))) (q (q (w 0x308c40780af0ea1 0x1ac4146889d069e 0x1f42458cf4815f 0xe742cc44ff8f6a) (w 0x1ac422e84cd0fca 0x19c27f847308fa 0x3da063c0c7188e 0x18a406380b71612)) (q (w 0x175410886270c5a 0x1ac414c85df0672 0x13d41bd82d30266 0x18da063c4e106fa) (w 0x176c21d832b0cd6 0x3de16986b1113a 0x277428d854313d9 0x31c2e283970d86))))) (q (q (q (q (w 0x1f9c00e80f70bbe 0x15dc1b386b109c2 0x2be09980af09ea 0x2bc407835310f1) (w 0x31c4eb82d2818f 0x1ac405782d10432 0x1e9441a81e6815f 0x11bc27e8b710a66)) (q (w 0x44450f8073084e 0x12642ee889d065e 0xcb416980f50aee 0x12c403a80af02ce) (w 0x1ac416884af06fa 0x59c03183e10196 0xcbc16885dd0962 0x1ac4057832d113a))) (q (q (w 0x1f427684d680e7 0xcbc169866b018f 0x1ac444e8133015a 0x1ce057832d00e6) (w 0x230409986b1018d 0x4e44b740af80e6 0x1cc14682990102 0x2b419d40c7815e)) (q (w 0x2bc06380cb913a 0x2be03988c10d62 0x22d427183310389 0x5bc5d9801908f2) (w 0x1662063c2170422 0x115c20484830dd2 0x164426b851b0a3a 0x4a400c862d018e)))) (q (q (q (w 0x48c0338b09042e 0x227405680af0422 0x1ac2ea81330d62 0x1b0a07ac0731182) (w 0x33a427240f78742 0x251413d81398946 0x27ac0b3c54303b2 0x3d42e2823301a6)) (q (w 0x15dc03584e109f2 0x1cc46080af018e 0x144400e802f0d62 0x59c11941c58a36) (w 0xbc2bb84e109f2 0x59e28d8511003a 0x86628d80dd08c5 0x8644cf8a4f15d9))) (q (q (w 0x71405b875102ce 0x3d42e281330466 0x1ac2ea84e1113a 0x230405780c70aee) (w 0x144400e86b100e6 0x5c400740b791ea 0x2fa42cc41678906 0x10243a180f702ce)) (q (w 0xf1422b8c4708a2 0x2dc26784d302aa 0x175431680f5066a 0x4cc270889d00d6) (w 0x2bc06382170422 0x1ae35880731182 0x1e2c16d854316b5 0x128c47882190fb6))))))) (q (q (q (q (q (q (w 0x1a2c1d482ed0042 0x5ec30380190906 0x19c527814903be 0xf6c1e183c113be) (w 0x9e42bb82170466 0x7401784e10662 0x13e43a185990fce 0xc9c37e8a790a3a)) (q (w 0x31c03586a90532 0x230405782110d62 0xffc049402180e6 0x4cc01084d68127) (w 0x8635880731182 0x6421d80930a61 0x1334040814302e2 0x29e428e80b30042))) (q (q (w 0x13843a186fd0b32 0x1cc46080c7042e 0xa6414686a90d62 0x86057806b0662) (w 0x133a049c59902e1 0xf0426a40af93be 0x39c26780b787b2 0xa640108511015e)) (q (w 0x1384460813300d6 0x342010c0730d62 0x2ed419b887900c2 0x144401080730c4a) (w 0x3082030c6b1095e 0x1ae35482990786 0x8442678b090196 0x12bc168851100e6)))) (q (q (q (w 0x31b2057c0610d62 0x2b444e85db086a 0x22741468080815b 0x32e3588b09018f) (w 0x34614c8adb0bbd 0x19c58480ad0196 0xb440108073015e 0x18603086b1095e)) (q (w 0x14442678063016d 0x342056c6b1095e 0xb4403080ad0246 0x1cc35884e1095e) (w 0x5ec0de40618042 0x18d444e83270292 0x1cc01080d10bb6 0xf0c26b40ad8d62))) (q (q (w 0x1cc01080d1015a 0x19e404940ad8d62 0x146c28e840b0032 0x18429884cf08fe) (w 0x1cc01080d1113a 0x133435f40938d62 0x2cc10b862b0126 0x51c0a1833704a6)) (q (w 0xb4403084e1015a 0x1cc01080d10bb6 0x34406380938d62 0x2b635880730042) (w 0x135c1ed806b00cd 0x34444e8093015a 0x1ae35880730042 0x1ac426b81470101))))) (q (q (q (q (w 0x24c1ed8c888127 0xa340358625066e 0x8403980d1113a 0x47c0de406b8d62) (w 0x24e43c802100d6 0x11b2056c83b0dbd 0x24c31a83c3051a 0x1ac444e83310bb6)) (q (w 0x18d41e1805900d6 0x22742ed83310126 0x6f202cc06b0d62 0xb4403580590252) (w 0x16f202cc0210d62 0x6c0ae825b0a36 0x319c2588b350282 0x6e03980590266))) (q (q (w 0x196421380ad0a65 0x79a035c075005e 0x20ba049c63906a2 0x1e8403a809300d6) (w 0x184010801d005e 0xcf412d85770932 0x319c2588b350222 0x6c03980590266)) (q (w 0x23d4448401b8fce 0x18da010c01b032e 0x2ffa017c10d0b82 0x16602a80290036) (w 0x15742ff802f0c01 0x1644c885d50cce 0xa400d84e1032e 0x6c38a802100aa)))) (q (q (q (w 0x2bea00dc0550052 0x263a010c9790e2a 0x23d4211801d0a86 0x12d40cb85770042) (w 0xbe2af81308043 0x8202cc6fd0041 0x1e8c494406194ca 0x86409c406b9206)) (q (w 0x29bc01784f903b2 0x172401086b10d7e 0x8cc13d801b117a 0x29a42a1894509c2) (w 0x14ac02c88f5003a 0x24b403e89fc805f 0x3c20c830480e7 0x9bc1cd839f016a))) (q (q (w 0x5bc258806109c2 0x3e01086b10d82 0x1a540be847111c9 0x184270807d001e) (w 0x136435884b10de2 0xbc2bb802102de 0x299425f400f80b2 0xa40078c010043)) (q (w 0xbe53788f5003a 0x8b202cc0c30409 0x1f44ae40618326 0x29a44a3893f123e) (w 0xa4082800f149e 0x24fa049c8f5003a 0x36c66f40ad8dfa 0x154014800f1322)))))) (q (q (q (q (q (w 0xc3442140af8dfa 0x15401480af0e2a 0x24b403e8988815f 0x2bc00789b5131e) (w 0x23d400e80290042 0x27c18e8ac68167 0x160c41b8a4d01be 0xb6c26e89830f0a)) (q (w 0x140c06e80910c1a 0x8413d800f0036 0x2bc47a801d01fe 0x24c17780b3005e) (w 0x1f42708233037e 0x244306890a8123 0x1e0c405409180fa 0x65c3c88bf90f86))) (q (q (w 0xbc00d81bf0122 0x74014827b001e 0x138411982ef11ea 0x150c2bb40918126) (w 0x20dc2028ac6816f 0x3f40dd844e8187 0xbbc13d80cd01b2 0xefc05d83e70f0a)) (q (w 0x1cfc3c0810b16ca 0x2dc06f809f0186 0x2454280804701ba 0x21dc4c8807d1302) (w 0x8cc1778091137e 0x24c00784e10036 0x23d400e80ff0052 0x11e059802f015e)))) (q (q (q (w 0x37c04f87810185 0x249448180d71342 0x24c4493885300fa 0x3c00d8047125e) (w 0x84270823304f6 0x7407f80930052 0x2cc01780af11ea 0x24a403e822e8037)) (q (w 0x74014801b1316 0x3c017802111ea 0xfd40cd8a2e801f 0x15da00dc28f165e) (w 0x33342ca402181be 0x2c3e9402f8dce 0x37c04a809e808f 0x72048c00f0066))) (q (q (w 0x15dc47a80938a86 0x242c06e82f30122 0x1f41198a65124a 0x2aaa048c6b100f2) (w 0x24f41b582ed0016 0x8cc361890b1616 0x8fc4ea851b00ea 0x1f44bf838700aa)) (q (w 0x1ac400780330122 0x2561868ab48123 0x2443588a6d12f5 0x36c002407d80fa) (w 0xcc28b8b951516 0x2e141264091801e 0x36c00e8b710052 0x1d4007803311ea))))) (q (q (q (q (w 0x8cc048805d0f22 0x1abc2d78414813f 0x24fa057c00f0066 0x1fcc41a800b14d2) (w 0x1d40078033131e 0x108c03e80291316 0x8cc04f80af003a 0x2a7204fc07d0122)) (q (w 0x75414b88350ec6 0xcc49f80050016 0x2444c58075001e 0x74014802d131e) (w 0x24653483030ca2 0x3c019802d0009 0x2e5c263402d85fe 0x27c048805d005a))) (q (q (w 0x11c382402d80fa 0x3fc4c5890d127e 0x2e7c00780330052 0x2364534838700aa) (w 0xb403e80450db6 0xb8c12f8594808f 0x1a9407086eb005e 0x8cc181838300f2)) (q (w 0xb60168387008e 0x1f401684b512f1 0xbc41868484805b 0x243c11986c306d6) (w 0x262c358823f0a36 0x2c3c1838700ea 0xbe007803300aa 0xc341b582d902ad)))) (q (q (q (w 0x8fc361823305da 0x1e0c13e840f0d62 0x12d401785ab09f2 0x15400587d30aee) (w 0xe1c03a800f0066 0xb42d58ce7005a 0xcc02a800b0fa6 0x1d425a802f001e)) (q (w 0x23c2023c577070e 0x264411f89150a0a 0xbc251856f008e 0x3c019800b0fa6) (w 0x12d42bb802d081e 0xbe1c3807500aa 0x103c10e8a4f1259 0x12d44c786b1005a))) (q (q (w 0x11c01780ac808f 0x103c44a402f896a 0x1142023c515005a 0x1ac43ae802d081e) (w 0xbc023898f0a22 0x23d42bb8093096a 0xcc28d8004805f 0x1ac452780df001e)) (q (w 0x1ac435f802f00ba 0x2b52017c02f00ba 0x69c0354047878e 0x20a43bc80731442) (w 0xcc00588dd0fa6 0xbb437e8a6f001e 0x1fc00a82330d82 0x74358802f00f2))))))))) (q (q (q (q (q (q (q (q (w 0x4243ea405591ea 0x1544a08417120a 0x13e400780330a56 0x1e403f82330d7e) (w 0x23d400e80ff0d62 0x156537802f0dfa 0x1bf402a8b670aed 0x1ac4527800f0066)) (q (w 0x3c04a803280ab 0x103c4c98520801f 0x1d400786c7005a 0x23d400e8029127e) (w 0x15d457d400f80aa 0x23d400e8029005a 0x10c007401d80aa 0xb420786bf0a42))) (q (q (w 0x3a014c01d00aa 0xbc00e80290322 0xa64122400f94d2 0x115c20d8496803b) (w 0x37c5b689cc8053 0x3c3ff402d801e 0xce3348938805f 0x25844d1832912e5)) (q (w 0x37c05b4043801e 0x1b9c114829080ab 0x192401986690d42 0xcc016405d9726) (w 0x3c43e402d80ba 0x17600785068067 0x2702035c00f1021 0x3c48c4073801e)))) (q (q (q (w 0x1e6007894a80eb 0x268a03ec00f1329 0x3c293407f801e 0x24e00789848123) (w 0x1aea04ac00f1399 0x3c4b0409f801e 0x2be00789c6815b 0x21fa059c00f0a45)) (q (w 0x3c4dc40b7801e 0x31e00789328187 0x3142065c00f1455 0x3c60a40cd801e) (w 0x35e0078c8a81a3 0x32b206cc00f19b1 0x3c3ef40db801e 0x386007852881bf))) (q (q (w 0x1dfa001c00f0005 0x3c26840f5801e 0x3f60078b8881ef 0x13a071c00f01c5) (w 0x3c14e404f801e 0x40e007810281ff 0x13ea082c00f0979 0x3c2404109801e)) (q (w 0x3e007846a823f 0x1e45680071069 0x29fc1e486a903e5 0x14f42bb4123807a) (w 0x4c629c85768253 0x28d2091c4d90245 0xc1c15f41418bb2 0x5263388a40828f))))) (q (q (q (q (w 0x25c20aac6a10721 0x12bc4b4415785f6 0x59e35a86d282bb 0xb1a0b7c4af036d) (w 0xdfc0c5417b8b2e 0x62e032835682fb 0x2c12015c02b07c9 0x175433d419190ca)) (q (w 0x600080348327 0x28a013c0270179 0x3240f940358a32 0x2f6239821a8147) (w 0x81a064c30704b9 0x154c1e841978706 0x58618381608337 0x15da0dbc4b10aed))) (q (q (w 0x12ac2bb41c5896e 0x79e21b857683b3 0x15da0f9c43f0aed 0x162c2bb42058862) (w 0x84621e8576840f 0x15da10cc5790aed 0x15fc2bb421b8af6 0x8a62c78576843b)) (q (w 0x15da116c4330aed 0x49c2bb412d825a 0x4860908576824f 0x15da117c4390aed) (w 0x4ac2bb412f825e 0x8ce29b85768257 0x15da11fc5350aed 0x14ac22042458a76)))) (q (q (q (w 0x96e295859e84a7 0x57212ec52b0b45 0x1140bd415d8b02 0x6e287801a82f7) (w 0x259a13cc1d30609 0x2292148c5d903b6 0x11e4129429784fa 0x18c431b801f0c9e)) (q (w 0x31a086c10d03be 0x14fc01041df8c16 0x21b403e429d8186 0xa7606f829d057f) (w 0x8ca163c60900e5 0x175c09785b70966 0x2c4c0398af10bb2 0xa4c06180af00fe))) (q (q (w 0x8fc618824485a3 0xb1e163809285b3 0xb6e19186170a65 0xa1a171c60f018d) (w 0xbfe191831f022a 0x37a181c7990649 0x63403c42bf857e 0x912186c27d060b)) (q (w 0x60a18ec3250222 0x1b4c35282e501de 0xd9c4fb83af00c6 0xc720c1c30104ee) (w 0x1e4c4008621084e 0x80c0c186e5106a 0x78a18ec5c903be 0xc74191c3850aa2)))))) (q (q (q (q (q (w 0x18e424c849b00fe 0x30c31f853f0c7a 0x1544143431d816e 0x30c05b807f0aca) (w 0xca617a8074864f 0x1efc193818303bd 0x1e418e8ab70622 0xc340078073031a)) (q (w 0x29c15f86390c7a 0x2bc2e4863f053a 0x70438e431d81be 0xc9e2e482030346) (w 0xe140f185ed0ab5 0x18f405b8079064e 0xdac188883d0c7e 0x172450988370ef2))) (q (q (w 0x3c18e818d015a 0xafc18680a700e6 0x18e405780df053a 0xc9e31c818c863b) (w 0x1e4c2ad847b0649 0x52c41b88350ef2 0xcae32c84d90dca 0x4ec0dd818f16dd)) (q (w 0xcac54b80ad018e 0x80c0d1824d093a 0xdac2e480b70012 0x78a004c079015a) (w 0xa141ae831f0682 0x20dc41a8b1d0f26 0x1e2c5bf8324831f 0xe143b8869f0f2a)))) (q (q (q (w 0x6ee10a81e30612 0x6ec1a088850ab5 0x2a5c063813b034e 0x1b9432c865d0cbe) (w 0xdac2e480b7031e 0x4ee0048079015a 0x44c0e380e505b9 0x112c58f803105de)) (q (w 0x1de43c287930682 0x20d439a875b03c6 0x126c0f48385106e 0x184c18886e50942) (w 0x1e4004813b0402 0x18e4056836b064e 0x18fc31e85c9016e 0xc42004c5f3014e))) (q (q (w 0x39606180b70646 0x392089c60f0125 0x29c31f863d0b92 0x132a072c2030c26) (w 0x6743be8a4b0bd6 0x130403a805d0182 0x18f406180b70646 0x60c06381a70c7e)) (q (w 0xfac013413b8c72 0x1c2c2a882b5050e 0x126c1c981a70d3e 0x2b8403f8b9f018e) (w 0xc4c36986a50276 0x18e410180e506ce 0x18f42e480c3016e 0x2426080a70c7e))))) (q (q (q (q (w 0x15442328286804f 0x1dc41888803142a 0x1fc5cf849b0726 0x29c2e480c3016e) (w 0x3bc07f40e58982 0x1b4c35081a50452 0x14fc09dc4c1038a 0x30a0c7c0c30c72)) (q (w 0x63c072419d8a7e 0x9c004863f0c7a 0x6ee424811281cb 0x71e18f833d0db1) (w 0xa1c18481510649 0x1efc2a88b1b042a 0x126c3b88ab70f2a 0x197c0c7807f173e))) (q (q (w 0x2dc01380e50cba 0x18fc31e85c90186 0x2600484c1014e 0x9e11482070031) (w 0xc3418e80090609 0x2bc06f829d057e 0x68c2ad40098c72 0x2dc184804f042a)) (q (w 0x31c13b8b3c81cb 0x1284072823d0c16 0x1cc3bc8771163a 0x4a20a8c0af0b92) (w 0xc943108111084e 0x2b40c18004831f 0x54441b884f06d6 0x15a42b580af00e6)))) (q (q (q (w 0x1e408f80c3014e 0xdac09d80ac82a3 0x34408882328277 0x80418482150682) (w 0x71418780af016e 0xd040da40d180f2 0x200c068831f031e 0x71405780b70f2a)) (q (w 0x128407240d180f2 0x172432f8771163a 0x1eec22440e58ef2 0x68c3cb800d100a) (w 0x17241a0855b063e 0x201a006c49f0942 0x1d34224811b0606 0x3402d824f0f76))) (q (q (w 0x1dc42e484a1093e 0x3941b783090402 0x54409d80d10ef2 0x15ac2b4818d00f2) (w 0x242af811f0ac6 0x30c05b8639061a 0x37c31f863d0b92 0xafc057829d014e)) (q (w 0x3631c8ca08013 0x2606f80091212 0x1ca006c00d01bd 0x18438840d18c16) (w 0x30403a40618112 0x46e097833a81cb 0x337202cc24300b1 0x9c119413b837e))))))) (q (q (q (q (q (q (w 0x60e13b81f082a3 0x206c40e82290349 0x18e40b380de831b 0x1b942b882ac82cf) (w 0x454309820103c6 0x20dc190831f022e 0x184c4f441158f2a 0x1d208bc771106e)) (q (w 0x11403c807f012e 0x1e2c08b80a70e52 0x1e6431c81c70d3e 0x289405340978d3e) (w 0x25a08bc36706d6 0x8ca04bc117093a 0x184c08883110abe 0x1a7c3cc831f163e))) (q (q (w 0x494339829a8223 0x8b41028315184e 0xb8411f82330732 0x44424d807f0432) (w 0x1b645ec833d06c6 0x8436980a70d46 0x18e407e8117012e 0x59c03e80ad015e)) (q (w 0x25e00481031212 0x37a088c2f100e9 0xdc41564097812e 0x360068096822f) (w 0x25e247821b0b7d 0x5fc11981c501ed 0x1a4a0b3c12d043a 0xa5a0c7c26f04be)))) (q (q (q (w 0x63c36986a5191e 0xd541b089090926 0xdfc03a80c1067a 0x1ca403c886d00fa) (w 0xc6424e86d9036b 0x71e436807d0432 0xbfc08a831b05b5 0x4562af845f0436)) (q (w 0x1d417680c1052d 0x6d408a80190992 0x1a7c3b887c10f32 0x242413e8ab70da6) (w 0x126c36c833d06aa 0x1f403c81c700fe 0x18fc053886d0e52 0x37c07e88650c7a))) (q (q (w 0x3405780b70c72 0x124c639400d8012 0x18e406f836105c2 0x37a004c00d0012) (w 0x2600486390db2 0xb92006c12f0465 0x8fa06fcc63118a 0x8fa08ac499093a)) (q (w 0x71e10881b58436 0xaac3d683d50be1 0x154c2aa84a500b6 0x1ccc3e181370d9e) (w 0x1e20f4c54f0f8e 0x72088c0ad0222 0xb4c00c801d9746 0x18bc10881f303ce))))) (q (q (q (q (w 0x8e01185d5089a 0x21a20f8c21105a5 0x1764573423d8016 0x83c1328ae88487) (w 0x176c317424d8f7a 0x27fc097425f83e6 0x4ca12fc12704be 0x99635c86ab174a)) (q (w 0x1ae41478ba50105 0x287c0318252850b 0xbaa129c01f13fe 0xa641bb81db01e6) (w 0x283c66a4297803e 0x1b5c11d823f0466 0xf64144423b8da6 0x1cc03681de8513))) (q (q (w 0x2f0a14ec073005e 0x144c33984950df2 0x76c0bc42ab87fa 0x26e0ad809a857f) (w 0x5e20adc22d0105 0x5e62578133039a 0x6d216dc05700cd 0x89430f41b5845e)) (q (w 0x8be50686ac844b 0xb7626b84610489 0x97e12f812d0379 0x13da0f3c1e7048a) (w 0xe241c580ed1796 0x176457882d50bae 0x9fc20942d595e2 0xf04342878685cb)))) (q (q (q (w 0x133c0a188610b86 0x50e1c686b51572 0x8fa006c1d90019 0x87400c42eb838a) (w 0xbc60e2854085df 0x13c217fc21b0031 0xb7a181c1c50432 0x6842ff883307ee)) (q (w 0x4b410e823285bf 0x96417f8232860b 0xc141c686d1024e 0x69217fc7210d46) (w 0x139a0d2c1d510a2 0xaa42f8430d8bae 0xaa63e38a470f86 0x32c0d2844701b5))) (q (q (w 0x534049860f018e 0x7aa06dc5f30526 0x5363d88c470316 0x16420c5cc7d0c39) (w 0xf8c55341a59586 0x8be257822e83d7 0x13c2189c2991929 0xc562af8563038a)) (q (w 0x37a18dc377102d 0x31a400c40df960e 0x19e42ea8bb9021a 0x43656a88d50042) (w 0xc763338649152d 0x6e41b381151465 0x18040c3890910e6 0xe8c36885250492)))))) (q (q (q (q (q (w 0x5fc2df82e10926 0x2a2442d83190032 0x45618e82770d42 0x6e42f8819f0305) (w 0x61e3aa8a331412 0x126424e82190475 0x1c84484836b030e 0x444056827b022a)) (q (w 0xc74004807900da 0x188a023c047014e 0x3f402341158602 0x45418e807d01c2) (w 0xe32023c27700da 0x5fc11982e10242 0x61e16983ac8243 0x50c396849317b1))) (q (q (w 0x1b4023850d095e 0x3fc3d88232808f 0x50e0e28a89004e 0x14fc0a186a10ca9) (w 0x9dc08a80c300fa 0x3540854115808e 0xe3c0d483b9004a 0x1c2c2a685510996)) (q (w 0x1e9c34f8a4b150a 0x1f206ac0c104f6 0x1c0c07f410b833a 0x1be430240ff94e2) (w 0xd8407f84d90d2a 0x5041fe86f50976 0x21b40238277022a 0x5fc1c083ae808f)))) (q (q (q (w 0x456023829c81ff 0x29ca0a1c047058d 0x1a8c0de8a710e06 0x192436a8a970e5a) (w 0x67613b86f506c2 0x2f62085c1150215 0x1b9211dc2770dea 0x20d416b81c30ad2)) (q (w 0x78a0e1c36b0f06 0x216411383850a9a 0x30416780310566 0x9ac0a8403184f6) (w 0x70a0a8c1c5024e 0x2b406a849f0062 0x30c05b81e50222 0x1e413e800f00e6))) (q (q (w 0x9c59682328063 0x714180817d0762 0x1f4018807481ab 0x3544848aff00ba) (w 0x42c36b86a502a2 0x9dc37a8361081e 0x67411d838d026a 0x29c02381150286)) (q (w 0xc6394886d008a 0x162023c56f0271 0x11a442c82b10446 0x1f4c385809b06d6) (w 0x1f0c34f8af70316 0x1f406680c10936 0x1fc03a80dd04f6 0x9f439480788137))))) (q (q (q (q (w 0xd9c1bb83111212 0x47c37a836113de 0x196c304829d0126 0x3ec05782770be6) (w 0xc04018807f0936 0xe0411b83a881ab 0x1ca40518123003e 0x35403980cb058a)) (q (w 0x3f413b81e50602 0x32e436807d01f6 0x1d403c87d5011d 0x30c08f8b9f0e52) (w 0x1fc03e849b016e 0x1d2047c0ad0062 0x9ec3d38a4b0a8a 0x1b439480e100f2))) (q (q (w 0x126c06580ad011e 0x3ec07e886d00fa 0x482047c03100fe 0xbfc36c40cb843a) (w 0x35639086a506aa 0x29641c18b43032d 0xc413b8301014e 0x84053410b811e)) (q (w 0x2ebc4cc4115811e 0x10a090c86d005a 0x3f40bd886d173e 0x128c01880a7023e) (w 0x23c08581150242 0x21b429f898a8217 0x42c4d3899d0042 0xb1a018c08f0062)))) (q (q (q (w 0x1b404780a704d2 0x2cc21040318062 0x17c404983cd0096 0xe4c3f883e30c1e) (w 0x2bc004827d1552 0xc406381a701f6 0x1fc24d8b9f023e 0x3282036c86d00fa)) (q (w 0x23e3a78127071a 0x2b24114812b0465 0x5241fe8765031a 0x242403680d10226) (w 0x195435086a3011e 0x1f2036c031018e 0x1b4436808f8a7e 0x3ec03c80fd0186))) (q (q (w 0x49c1c6406d8e52 0x19543528ca1066a 0x216c16940b386aa 0x2ce32a86a10166) (w 0x61432c83f30c35 0x183c52d85ff15d6 0x1a7c1f188030e16 0x47c24d8af90ee2)) (q (w 0x195435080b300fe 0x30c05b8111011e 0x3f400481a704f6 0x31c057860b00e6) (w 0x2b403e80790062 0x6e404c408f80da 0xff403a8603071e 0x1f40d3860f0126)))))))) (q (q (q (q (q (q (w 0x2be459f83108133 0x26403f811f0936 0x24241b586550d42 0x3f43058073011e) (w 0x9ec01880c70222 0x1f403c806d015a 0x662047c0fb014e 0x2354337839307c6)) (q (w 0x114039807f023e 0xc406380af0c16 0x1e403680ad04f6 0x26408680d08133) (w 0x1b40478021093a 0x17403e8031018e 0x24a02ec72910da 0x182c307807308ee))) (q (q (w 0x640bf83aa80db 0x1a8c065408f85a6 0x2b5c03a40998caa 0x69c13e8aa90eea) (w 0x5a414b8b528167 0x1d3c18d80db024a 0x1c8435286a106ee 0xe340c08c790746)) (q (w 0xb4c05a40cb86aa 0x17fc300809307f6 0x60463c80cb0c1e 0x328435083a3071a) (w 0x2cc48483550e42 0xc4063805d053a 0xc40638329093a 0x1fa05ac07d00f2)))) (q (q (q (w 0x31c059849b0376 0x242432a86a10062 0x26414e84d901aa 0x3f405a832900ba) (w 0xc4063807900fa 0xc6394886d01f6 0x3da02ec2771545 0x5fc2a38099843a)) (q (w 0x151c0b340b589b2 0x116c484841f0032 0x9d413786570166 0x125405a86950d1a) (w 0x31c17a860f0126 0x126c03a80950096 0xc407e807d00fe 0xc0407f81228167))) (q (q (w 0x151c10e40b584ee 0xfc08e817f02e2 0x1a340ed819310f2 0x2c1c1fb82130342) (w 0x24c0a485ff092a 0x2cc30785d50cce 0x1e403e80b5018e 0xbba059c031012a)) (q (w 0x19c0c08ccb012e 0x2c942ae820b04de 0x32e33385d5092a 0x1f0c57b86dd1535) (w 0x2405780fd0136 0x1fc24d8075019a 0x32a04dc27b00fa 0x25430780930a8e))))) (q (q (q (q (w 0xd4c0c340d18062 0x3543b9890881ab 0x21e4070848f0302 0x9dc54b80170d2a) (w 0x26c33380d1018e 0x1d4053807f015a 0x44404a807900fa 0xbc204dc0310166)) (q (w 0x151c18140b38432 0x8640e282d481a3 0xc404a85470006 0x31a06dc0790182) (w 0x27c06d82f5016a 0x1d403e80790136 0x144c06840b58062 0x72c09740d187fa))) (q (q (w 0x8cc0b38a6b04aa 0x8640e28277047e 0x30408885470006 0x344049860f018e) (w 0x2d403c809b012a 0xc403a807d0012 0x24c0fa82e2816b 0x177c00140d18172)) (q (w 0x2a5c12484bb0c72 0x44430780c70486 0x199c05c809301a2 0x1d406080b50baa) (w 0x26c04a807900fa 0x1f204dc031013e 0x8404a809f8a8e 0x13ca04dc0310136)))) (q (q (q (w 0xc6205ac219038a 0x125464f85c308ea 0x21e412f40d18a26 0x9408740db824e) (w 0x11140b9873d0182 0xd341d782a900ea 0x9dc1bb83010c72 0x1a74063840f0a5a)) (q (w 0x9ec056827d1212 0xc413f82810056 0x182c2e380950ab2 0x1e404d807300fa) (w 0x39415b40c18062 0x6a409b88290ef2 0x1e404a80c1068e 0x178a060c03100fa))) (q (q (w 0x91c2fc807509be 0xc2433181190dc2 0x2742ab8215004a 0x1f0c39e87d30ff2) (w 0x36424d833f106e 0x1cc2e380b700fe 0x2542ac80a7081e 0x86464f40258062)) (q (w 0x1f404a8547013b 0x1e401280e18062 0x26c039860b00fa 0x130c2f840258182) (w 0x1dec3ba8a090eae 0x191c1a381a9055e 0x1e404a80c1004a 0x26c03985c700fa)))))) (q (q (q (w 0xac3e540258062 0x18e4296402b8ab2 0x31c2e380950056 0xae01880730c16) (w 0x7ec03b83750dc9 0x286409f842d08ce 0x1de3238803106e 0x1cfc08380d31119)) (q (w 0x2bc32c82cb00ee 0xbdc1d781bd02e6 0xddc00b827702ce 0x242416582ed012a) (w 0x151c0248031018e 0x1e7c3dc870f0f1a 0x1f2c1e782e506ba 0xa94305802b0c8e))) (q (q (w 0x9f413f82810546 0x1f404a80b70d3a 0x29c20780730b8e 0xddc484402b8062) (w 0xd0c13b83a90093 0x17842f782b5067a 0x25430580c701ca 0xc42e387570eea)) (w 0x444176807d00f2 0xef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26297014565956549695709207),(1,6862999512079604842516),(2,1144037462735388731),(3,4686035996356653801525),(4,1917037),(5,229256563482677),(6,999905782454829146),(7,128658296529007),(8,1076490618170753184),(9,14362566807),(10,15704498285),(11,130856984846505),(12,13825851550),(13,7933059328928870998195),(14,7527145384867362259103),(16,2089050),(17,8781713157805925949530),(18,76775091535235755893522488),(19,122609976328282),(20,589330793588317015027100459184),(21,42207654377517017012169405827947864115),(22,2089195),(23,1638503),(24,253),(25,15034138713),(26,73752776990707731796426908),(27,8523409194030191943849),(28,1040455772226904222),(29,1040449724912951465),(30,1071983718196240553),(31,873798943896756375),(32,1711436585058607149),(33,64684394357887095360127058),(34,2089175),(35,38387010744478873810255894),(36,12819292218),(37,1376393),(38,1638537),(39,2877989338365145890834),(40,140200014946470),(41,972894630990766259),(42,17113784417),(43,972894631259185314),(44,23576378033471526839533598),(45,1842014031989407748),(46,127005875314824),(47,17114521783),(48,8633923006042299736223),(51,13691617436),(52,1076487316816961705),(53,1884328),(54,124259244089385),(55,1040455223276544169),(56,1040456322922045591),(57,1884262),(58,24),(59,64079709731361027332186162),(60,1474612),(61,222656339492894),(62,1736788),(63,1753174),(64,107214464581781),(65,959373385405841557),(66,1067480119575486633),(67,968389381894693023),(71,8301962678059180425390),(72,123159866687688),(73,1638472),(74,2064508),(75,123708950970458),(76,8301998720048526778458),(77,127008694239412),(78,123709488177242),(79,14228103259),(80,14130629346660949876761),(81,8523269561548874875049),(83,2080894),(84,959369537115201700),(85,604178819028922218022511591575),(86,1490998),(87,1917034),(88,17114652859),(89,1040455223410761818),(90,1013428677843796058),(91,5),(92,129208120172745),(94,604182749476830641348650082503),(97,1835104),(98,959378883836551337),(99,1376296),(100,8302007727799081017513),(101,1058472921126215770),(102,14363033689),(103,14228349077),(104,129207717519561),(106,927844339387990173),(107,67707742064264964245848245),(108,1896133097444515890),(109,129205166891098),(111,8523364149235744694450),(112,123709488267465),(113,9371981919625543401554),(115,9003078579843499704525),(116,1098981675453816980),(117,968380583385489559),(118,968380584794800279),(120,8523364153085176234147),(121,117658684211351),(122,14362935385),(124,123709085376693),(126,1917027),(127,1013411083510481055),(128,140200014946454),(129,12483739699),(130,1860088912900014162),(132,208924121587772),(136,12215287865),(137,1638441),(139,14352138889383889002526),(140,210015244501039),(141,58639912856328522865852506),(143,15034138719),(148,999914579554418778),(150,102815008776282),(151,873801142919979098),(152,122059347935322),(153,14295916706),(155,208915598319661),(156,29622150978320222617223190),(157,93695551441256352714137625),(158,589329282357246513795758022839),(159,13355938164705535516714),(160,1040449724912836771),(163,918833841128571028),(164,127008761307337),(166,4949487357869232210766209893023895),(167,11437553315291949621270),(169,140202833682601),(170,8523418196279832281269),(171,113261980065942),(172,115463853326510728799469599),(173,64382863973879465500647514),(174,1040455223410860239),(176,1062976518270394537),(178,8302007728900404600991),(179,1013426476941566042),(183,1040448626072551593),(186,855785096552505507),(187,1765480878152605755),(188,959382731456176297),(190,100617260753065),(193,109962505535652),(196,123709555335344),(197,33249445018061265269309482),(199,129756332155047),(200,140200014946473),(202,959369537115201699),(205,940872817863784683876055998468),(210,1040456322989596823),(213,10773132750418941878306),(215,7859231810341714550933),(217,9002853380617925836948),(218,1013425378772410458),(219,14295916634),(222,16040943774),(226,14430134362),(227,1058469621584748634),(228,7707630123940640769769795095871492),(235,7933005284633898033310),(236,14161297498),(238,968391031833305283),(239,1376359),(240,130304208838818),(241,1747438439814627332),(243,8707921664165820194906),(244,567611759402302399129164490915785382182916),(245,127004733988935),(246,1013424827271553160),(248,1058457525681610842),(249,129206240960602),(254,8523364145387386757278),(258,113813212455002),(259,122609976598618),(262,8191327264458147487945),(263,129208120090800),(264,129206509461594),(266,1769956437951479812),(268,123710025162842),(269,123710025097306),(272,1783467236833591300),(274,7343034494312306794112748962226218),(277,1823999633479925764),(278,112713566543962),(279,73752998360645463491100821),(281,122059884806234),(282,8671010163269494595765),(283,103915929772194),(286,4686036005152746823733),(287,122059885199450),(288,1342104577746755623),(289,130857387237539),(290,115462278168666),(292,130857387614403),(293,118761551593620),(294,8707921675711967461552),(295,1805985234970443780),(296,224855362748446),(297,8781708638260426989659),(298,127007217705118),(299,972894630520987810),(300,846779546229661850),(301,9371954918370355429467),(302,9371950409822925733979),(305,7969952810479153127589),(306,7859263338288086687913),(307,38387453542908282603651134),(308,17114652897),(310,29621929599373639917387798),(312,959378882964111529),(313,1040444775902650537),(316,1040440377319170206),(321,93696436884974090198638617),(322,64382458077957500022628501),(323,314460346836157933512206548996),(324,8523355144236721316035),(327,13020602547),(328,1040432681274720419),(330,14499703851815465615364),(331,8523359635190689587358),(332,13020651699),(333,569520428339951007454146871446),(341,1040455223410761903),(342,213860246470686),(351,1040449174016286883),(352,104466222588073),(355,1884360),(356,1040432681140428963),(358,217708537167902),(360,519992002855703921183530533518256664207450),(361,13825990843),(364,945866984905678938),(365,7969952806080502579356),(366,73752334255333663172624474),(367,589330189383702152741771468962),(369,1376329),(370,1787965339506991108),(373,122060220743770),(375,1013432525530710106),(382,127005875413161),(385,1013428677844189274),(386,1013425377429938266),(388,215509513912350),(389,970660447901479771122325479470),(390,8523418196830393524400),(392,38387453497865138430525490),(393,1067459777066918061),(394,7969961822622585725023),(395,855787295441494176),(396,123710025162926),(404,3825639465),(418,208915598368813),(421,22971841336692315527544836),(428,881511234947517659560595226660),(429,13691756725),(430,1751936541212688388),(431,1787965338231652356),(434,129208119845033),(436,1769950939722170372),(438,73751633161954827477205143),(441,1751970081485447198),(458,1144028117624897718),(466,972894630990749858),(467,103366241099936),(474,100617059377302),(475,229252805451826),(478,104465887043750),(489,1751948089373245444),(490,11953868503918762827842),(495,112163609419970),(502,3800452665933491101746),(503,2877975834164675854366),(504,12027664488512367419458),(515,1035941177416278210),(518,1035945575865442498),(527,8523328119890110873736),(530,1459212463588810818),(532,1098996520874254537),(534,1486237360290619461),(535,589327771199949475862355165379),(545,222855202075917003447540531204),(553,9002970490153371000980),(556,15973589168),(571,1040455773166674121),(579,117660831694999),(580,1040432680737775752),(598,117571356758811707972272146),(604,1040455223477985475),(605,14430134434),(610,140203706269879),(620,16040911006),(629,7220805243570483685901536854605860),(631,104466155479210),(662,129757473218729),(694,1040449725718405270),(702,8781713152305414930606),(707,1040450275071565960),(710,943338722939239514189217447961),(713,8523418196279563821224),(715,17114603707),(717,1040455772226904233),(718,1099007515789009059),(730,68010305542544250394509487),(745,1878059874324602930),(778,98966516719765),(780,123709555318944),(827,604182749439946160400485417116),(870,123709555400911),(896,104465752727712),(908,954879131828789412),(914,123709555343455),(921,3416445),(928,1720444883556876367),(940,3219749),(944,972894631594729629),(947,11437553315291882373142),(952,231453774987314),(956,3449141),(960,3449175),(962,3449143),(980,3320792278522405650501),(981,3219781),(984,12215083159),(987,3219787),(990,15772475590),(993,229254751731762),(1006,943339629854965154045613096985),(1008,1720444884026613847),(1017,14093884482798926389303),(1018,3449189),(1021,3449191),(1024,3416427),(1026,3481963),(1034,73752739966599250721382558),(1036,918838790139035802),(1040,1099005316765753507),(1043,11363757331797856657449),(1059,1035941177416278213),(1061,129757876068510),(1063,1720444883825385534),(1068,1387139475112747028),(1069,127008761372879),(1070,1013420430366113928),(1074,17114603703),(1084,15906726044),(1112,123709353959584),(1134,1711436585125765173),(1136,1720444883556900943),(1145,123708883976353),(1148,11437553315291949621286),(1152,11437247068867953737750),(1156,1523770),(1206,1013422079096586421),(1267,170980635459634),(1272,113262516822174),(1273,138554371817629),(1282,93694961032856553415655449),(1286,1040456322788008085),(1289,115457101728133599696740407),(1292,1630371791967707210),(1294,959369537115234473),(1296,11363757331797856657444),(1303,968391031363518614),(1309,123709958037705),(1313,3383679),(1316,999917878962200774),(1320,101166412513416),(1324,17114579127),(1326,104465887043734),(1328,140200283381914),(1333,13893198000),(1344,15436677288),(1351,13208440772759499882534),(1354,127007553093807),(1355,15973843113),(1358,855784546461098150),(1359,15503581347),(1362,100067571908759),(1368,11363464596172608782381),(1373,8781690615065019236521),(1379,1720444884026662999),(1381,1071983718196240547),(1384,131405465313438),(1391,1040453574143418569),(1393,1720444883153936415),(1403,242662544862056434120058617881),(1409,1148521271354851497),(1411,13825990839),(1417,14093884488297558581335),(1419,1720444882482815007),(1426,130856984846512),(1428,1062976520753766615),(1432,123160268906652),(1435,1720444883825385566),(1437,557140121031371536258101895318),(1443,38386973832960382882734105),(1444,93091900048575593386844185),(1446,1720444883153903647),(1454,1720444884026318895),(1458,103366625961301252495564825),(1484,127007486189734),(1489,13691756731),(1505,972891882211819688),(1509,8523364145386782736542),(1512,1040449724778799287),(1517,1040455771018903721),(1520,999917329072120009),(1533,102265185853589),(1554,1008910782753538203),(1562,846779546632339631),(1563,123709555286175),(1571,106663500767381),(1603,1099002567986700469),(1604,918838790138970266),(1615,123709958054089),(1626,112162938200233),(1630,7932973754488771240105),(1631,968380585264734377),(1633,10182981076687983411221),(1655,1035932929870848162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3b400c837f02e9 0xc0c05a83f507f2 0x127403f851302ca 0xac03b84990936) (w 0x1e401282ed0222 0x9604d807300fa 0xc401085470129 0x1cc017807d004a)) (q (w 0x62456840258136 0x9dc1808a9d01fe 0x832015c377002e 0x73456883190976) (w 0xc0407f81ef03a2 0x2cea03bc277002e 0x3061998c89154a 0xbc01280e10199))) (q (q (w 0x8a012c09b00e6 0x175c05140238cce 0x13402e409b8b36 0x26e180809a80bb) (w 0xc404a854f0185 0x9601280a380fa 0x161c592826f0031 0x146461b804b09b2)) (q (w 0x26e04d805c81c3 0x356247818101a9 0x12e42b680eb09b1 0x692072c0170282) (w 0x3ae23b856d0a1e 0x52072c51901c9 0x3d207bc639049a 0x1854125406f80de)))) (q (q (q (w 0x1004249818107be 0x1f0a07dc5b90b7a 0x68c2f282a707a6 0x18e40118014820f) (w 0x1660d180588047 0x15b40388279004d 0x1c623b8adf07fa 0x6f2085c1b90305)) (q (w 0x43628c8017186e 0x1032087c50d0605 0x92c23f89f30102 0x125400b852d083a) (w 0x45601880250a32 0xddc18a83f51979 0x844094411d8602 0x48e32581e68243))) (q (q (w 0xcd414c81f30489 0x49609180db1746 0x211c20380810495 0x16e451d8181091e) (w 0x143408782190b7a 0x4940f882448103 0x1f0a093c1b701b6 0x884215852f05ca)) (q (w 0x152c020861b0a92 0x5600a87331002 0x482020c6470529 0x49406d82d3040e) (w 0xc432b40db895e 0x25601880948243 0x422092c03113e5 0x9dc07b40318062))))) (q (q (q (q (w 0x34096825481ef 0x73c0138233047e 0x31c038818303a6 0x36257819f034e) (w 0xa1c18486630dc1 0x20d402088e115c6 0x1914323800b0aaa 0x36c2a180948213)) (q (w 0x25405b81091212 0xd9c65f80ac8213 0x2c41a86e3000e 0x2f845834129812a) (w 0x17dc47c412b997e 0x4b60058783047a 0x110c01383b30255 0x13a095c4db0982))) (q (q (w 0x4ac2b184a90232 0x2b418081ef03a2 0x28840cf81a3025a 0x238457187790ee2) (w 0x237405d88351052 0x2424001827d0016 0x171c03c8095016e 0x31c13b86090126)) (q (w 0x36a001c0750c16 0x25408480030a86 0xdc4056404f80f2 0x213c2b5811d0612) (w 0xfc205dc8e1166e 0x90454784650776 0x1fec400813f1432 0x1ebc05d8837106a)))) (q (q (q (w 0x8ac02d82150ede 0x2dc09b85530aaa 0xc3c04984db012a 0x17c40d480588177) (w 0x2cdc42787a90ad6 0x290c09f8a1911c2 0x20ac41187f5100a 0x150c18780bb1052)) (q (w 0x24057800f0006 0x24c063850f009e 0x17cc2e386090c16 0x30c03c80950982) (w 0x3dc0634003814e 0x242ea80b900da 0x1c4085404f812a 0x26c056854311f2))) (q (q (w 0x2884413819f018e 0x1e0c46e88290ef2 0x1e404a80250016 0x83c00e8bca80b3) (w 0x94c063827706ca 0x216c036824905a6 0x175433387bd01b6 0x1b842b48116803b)) (q (w 0x1b65a681c90dbe 0xacc05283b70959 0x1fd43bc87710be2 0x340368837106a) (w 0x4dc2a9855503c6 0x136c04a80b70982 0x111440c400d84f6 0x90c0f18299025e)))))) (q (q (q (q (q (w 0xd9c32c83730492 0xab2036c6e30dbe 0x15a4038c37316ba 0x1d2036c06d03c6) (w 0x2ac2052c0951692 0x154c052806d068e 0x1de43c28a4302b2 0x2dc00688291046)) (q (w 0x2b42a1827b012a 0x2bc03c80950136 0x164484801d01fa 0x1cc06180a7009e) (w 0x24a006c0250006 0x34063860f01d6 0xe012800300e6 0x2b2006c543024d))) (q (q (w 0x25400380050136 0x8a002c0a700f2 0x2882003c0950a86 0xfb43bc80010346) (w 0x1d4019882909d2 0x46436f819b0bea 0x1f4c41a88e10dc6 0x25405b827d0016)) (q (w 0x1fc08f80a70186 0x30c00680948003 0xd62000c0011212 0x78c02d81070f5a) (w 0x200401881371432 0x154c2aa87f50e66 0x3c5898837106a 0x18240008009015e)))) (q (q (q (w 0x2dc26080730b8e 0x1fc05380c3012a 0x183c16f80928003 0xb4414b80c70d42) (w 0x52c58b80ad0136 0x2dc2a181c9036e 0x3405786e306ce 0x1fc002890900f2)) (q (w 0x196401280950186 0x76053811f0dbe 0x187c2eb81f90235 0x150c14987a905be) (w 0x183c14b85f10126 0xfbc063814b034e 0x9426082cb0136 0x2bc4848079012a))) (q (q (w 0x1f72011c36701fa 0xd2430f8cc30482 0x17c4157842d068e 0x1dbc1af81a310b2) (w 0x1294253872b0f76 0x1c4166825100f6 0x9ec58b87710a86 0x1de44028023015a)) (q (w 0x74414882b0fea 0x46436f86590cba 0x2bc05b84c10dc6 0x2424003800d01fa) (w 0x1fc03c8001000a 0x30c0538003023e 0x89200ec025012a 0x31c199860f03f2))))) (q (q (q (q (w 0x130404d83770526 0x10445b24023804a 0xacc66183d50a06 0x2b413d87c30ba6) (w 0x1cc408385f10046 0x16c12781e30f5a 0x4dc2a98555067a 0x1e0439988010062)) (q (w 0x20dc41a87f50ef2 0x3405780fd003a 0x40028909000e 0x25405b80250982) (w 0x1fc08f80c300f2 0x30c04a80550006 0xc0c07d80b48003 0x9428682190166))) (q (q (w 0x1a5406a88788007 0x163338277152e 0xea407f80f3046d 0xc0458381ef05d2) (w 0xc040400784ee 0xb4c1894003804a 0x86c1ec83dd00ce 0x28ec29681150302)) (q (w 0x7600180251162 0xdac3c18a0500e9 0x8e13d80950016 0x8c41698abb0031) (w 0x116434a8121091e 0x242418284d91096 0x9dc04d80ad0046 0x1fc01281b700f2)))) (q (q (q (w 0x15f2001c0010006 0x302011c08d0cd6 0x645d180670412 0x16e40c0817f0926) (w 0x16d2027c6cd0b7a 0x2a7c0f040558926 0x13cc0c183191652 0x53c47c80d30372)) (q (w 0x12bc04d80e5015a 0x1e0c01280010a1a 0x16604a80790016 0x9dc18c80551529) (w 0xb4c286809b009e 0x1d202ac02502ba 0x1e400587830506 0x1c9436f405b812a))) (q (q (w 0x2c41a80170cb2 0xaa036c495012a 0x1b448482930a32 0x182c06380a700f2) (w 0x1cc30480930a32 0x1fa015c001004a 0x1f842af8367009e 0x5441a86df109e)) (q (w 0x196408680af003a 0x31c2e380b7002e 0x182404985190c16 0x4b44848001004a) (w 0x29c039802b015a 0x1a00ac09500f2 0x384089400795a2 0x16403f401d818e))))))) (q (q (q (q (q (q (w 0xae04d80ad00b6 0x1fc06e806f008d 0x15407e800300ea 0x9ec0158909000a) (w 0x9400e809b015a 0x54053800100f2 0x40a9802e8007 0x1630580c70006)) (q (w 0x4002826900e5 0x2c1c1d740018006 0xdc5e14003812e 0x1624a851307fa) (w 0x96a00ac0dd0271 0x2c1c65f402b81de 0x5f201bc3f507f2 0x143c524802700a6))) (q (q (w 0x31c088802f006e 0x1e4000807505ea 0x32fc0948048804f 0x2924246802a808f) (w 0xdc28781dd145e 0x9c2b18047005e 0x9403a82f5018e 0x29c03c80010222)) (q (w 0x482013c0c300e6 0x1dc20e845b0472 0x1254068852d006e 0x31c012802f0a1a) (w 0x44403c807505ea 0x9e01380730002 0x17c415a80bf0081 0x1dc425383690346)))) (q (q (q (w 0x20a421287f50ef2 0x1d040bb819b0f56 0xd0c1f688350dc6 0x2e2e3827d0016) (w 0x1ccc0f482a10061 0x2bc0048b13106a 0x2540058909001a 0x18242e384c1016e)) (q (w 0x1e40008073004a 0x1fc08f80750066 0x2e01380a70186 0x44413b80ff000d) (w 0x14640c4800105da 0xbd40638277002e 0x9403c800100ea 0x2c0138073005e))) (q (q (w 0x5145988a58800f 0x31c13b8b03075e 0xbb41c180730c16 0x2e0008111000e) (w 0x1c00088650221 0xca403c40078016 0x1c088809b018e 0x1e14f80018002)) (q (w 0x2e00086b90851 0x1b343498ad103dd 0x124c073826302fe 0x1ae465a82c10e02) (w 0x9dc183850d095e 0x6b416d40258002 0xc62013c0010362 0x1940738677031e))))) (q (q (q (q (w 0x1d8435c83bd12da 0x3e417d84af0a1a 0x1b34583402b8002 0xc0a015c50d0056) (w 0x714289816503ae 0x146406440378002 0x428c83a48083 0x11740ad84d6808f)) (q (w 0x25b404b8b068093 0x417d80630302 0x14e0c88000809f 0xe41fb803f02ad) (w 0xa442ea87bd0292 0xe6000828b05f6 0x1600282ab0631 0x107a02ac17f0131))) (q (q (w 0x9d4033801908b6 0x212c592812504de 0x22412e405989b2 0x6b438c405b811a) (w 0x4f2031c00103b2 0x321c000406597a2 0x13dc1c081fc80cf 0xbec14582e714ba)) (q (w 0x164c033406d8002 0x1be00086b905f6 0xb6200dc01b0001 0x135c1428071845a) (w 0x1ae4145827107ba 0x20a03bc00102f2 0xaf40f781cd00e2 0x9dc1ee84d700ee)))) (q (q (q (w 0xa2c13881790d72 0x33c11940718002 0x297203bc001028e 0x8fa03cc0e90732) (w 0x1ee0278077040a 0x327c3668847099d 0x86435c850d021e 0x312040c001038a)) (q (w 0x27c400f817f0c32 0x940f7839519de 0x12bc2868761004e 0x2c1a012c00104ee) (w 0x13c65a80770436 0x7c06240278002 0x1464296804701ce 0x7e0db80010d72))) (q (q (w 0xe9c1ca826111e5 0x13e000835b196a 0x6242dc805b0d05 0x125400b8519021a) (w 0x86c177405b84ee 0x134c1ee81ae80ef 0x6dc28c8047099e 0x2044c0010d72)) (q (w 0x114c09840418082 0x3cc0098487188e 0x1e2046c0010d72 0x64102813117f6) (w 0xc2d9808d076a 0xac35c827701fe 0xa2c13880c902f2 0xec02e40038002)))))) (q (q (q (q (q (w 0x414580de8077 0x1e617e800080bb 0x1be15f813300dd 0x1a401e8b990619) (w 0x7545ed827704e6 0x10ba01ec0010516 0x2ac076896d0d42 0x2b2c25d806d00ca)) (q (w 0x17433884030b02 0x4145802b0076 0xf5c1fb885c8077 0xe040ab896d007e) (w 0x401c80590116 0xfe16480008073 0x176338848b0d21 0x20c12b802909ad))) (q (q (w 0x1ae425d82490d22 0x1ab2014c00100ba 0x9dc13880290bf6 0x404286b90976) (w 0x21c0b183168053 0x216c200801909ee 0xa4354828f0572 0xc5a02ec0010976)) (q (w 0xae4552816b02be 0xa6000805d0052 0x12441ee85430091 0x12600081330d72) (w 0x214024835b02c1 0x35a024c001007e 0x134a02ec00108ae 0x435c82710576)))) (q (q (q (w 0x196000816f00ae 0xd3c530837d1849 0xbaa034c00104ee 0x1ae4000406d8432) (w 0x21e18380008107 0x2045c34f0001 0xb0c000408d851a 0x26600381aa812f)) (q (w 0x204dc00705f1 0xe9c00040a585f6 0x2ce08080008157 0x205ac3170001) (w 0xdb400040b98b3a 0x1e003834a8177 0x205fca1d0001 0x21400040c184e2))) (q (q (w 0x3160aa8000810b 0x2064c5930001 0x14400040a98152 0x33e277800080a3) (w 0x2068c8210001 0x65400040d3941a 0x35e0b0800081ab 0x206dc1b30001)) (q (w 0x7b400040df874a 0x396160800081c3 0x202bc0570001 0x8d400040e7902a) (w 0x3ae142800081d3 0x2076c2650001 0x53400040ef845e 0x2340db86ac8003))))) (q (q (q (q (w 0x20c16e40f38106 0x2fc06d40f7836e 0x85c06740f98106 0x21e401140cf86f2) (w 0x2ac13b808f0302 0x23e04280d68047 0x3442eb812f01ed 0x20c04680f301de)) (q (w 0x2f402e40d7895e 0x11741e58289047e 0x15c07584cd045a 0x35406080f9018a) (w 0x20c046808b010e 0x1dc1194057836e 0xb4a02ec08d04b2 0x354072812f036a))) (q (q (w 0x17604581b700ba 0x33c04580870045 0x2f6116823e8047 0x77c01780a500e1) (w 0x153c03e407180e6 0x28a067c0c3018b 0x2c060407180e2 0x2e039802f0036)) (q (w 0x23e43b380dd0135 0x8ac1ae878f0382 0x154c1a2855503c6 0x20d425387850e66) (w 0x1fcc1f680e3106e 0x2c03f8033023e 0x30c053807303ca 0x1c408180ad1212)))) (q (q (q (w 0x1cc0ef8095016e 0x1824275400b8146 0x99c22f88370fea 0x157c1b382d30dc6) (w 0x18407380bd016a 0x3ac0578009001e 0x30404b819f0246 0x171c05380870152)) (q (w 0x1304045808d00e6 0x77c00581b70106 0x25406180c500e6 0xc0448a808017) (w 0x11c0174003814a 0x6dc04180730172 0x28ec163401b8016 0x7c06340478abe))) (q (q (w 0x1e14304813b0126 0x2bc0238a13106e 0xc05681030036 0x1d405380731212) (w 0xe005808100fe 0x1cc001805d03bd 0xdc01740038016 0x1dc03d80188037)) (q (w 0x29413b80ff00c6 0xed400982448033 0x14b401384550032 0x18c00d86090126) (w 0x2c03981df014a 0x1ec414d40138006 0x1b40e3823303e6 0x24a00cc1c50432)))))))) (q (q (q (q (q (w 0x6f4136801707d2 0x1d4066805501ba 0x171c00c807f0936 0xc03e800b00e6) (w 0x660098103015a 0x2c039809d005d 0x26421685f08037 0x15cc18587590f6e)) (q (w 0x1fc40ff82030402 0x4140c583110c36 0x36424d8803106e 0x24007801b00fe) (w 0x171c0f28019015e 0x40c001807d00e6 0x242400980ad06d6 0x2603981df014e))) (q (q (w 0xb4c03b8a6b047d 0x9dc0728c3500c6 0x77c045808d010e 0x1cc00580030012) (w 0x262a180c28007 0x92005c0950006 0x1cc0ef802b010e 0x10401740138016)) (q (w 0x10c02d80f48033 0x2c03985c70032 0x4c03f856f0946 0x27c0358003014e) (w 0xba009c0950006 0x20c05f80ed006a 0x327a00cc0870116 0x284372401b8b02)))) (q (q (q (w 0xbc00d807f0ade 0xb4c056801900fa 0x60403a836706ee 0x8c05580e5001e) (w 0x77c04580a700e6 0x1cc001800b0026 0x10a005c0450007 0x173c03480530066)) (q (w 0x128c039802d015e 0x47c001802100fe 0x3e03981df0016 0x242408189e71201) (w 0x6fc1798597015a 0x54c03a80c701ba 0x3c43280ad005e 0x84005807f0946))) (q (q (w 0xc01680af0b9e 0x244032400380e6 0x122452881f70052 0x1e401f8049009a) (w 0xc061808704ee 0x12bc033400b812a 0xc05280c90106 0x2c00180a500de)) (q (w 0x143c07880de801f 0x4e06380030226 0xbcc0098b4700fd 0x29c03a800f015a) (w 0x2c06380c31212 0x1a5c249804e8017 0x9dc03c8085152e 0xa009c00b0006))))) (q (q (q (q (w 0x2e009800b003a 0x3442b685d70001 0x3a404180d701e6 0x3c0458009095e) (w 0x604a80030016 0x36a004c08500ad 0x20c07980d101a6 0x1554003821f036e)) (q (w 0x2bc18785530062 0xc00580c3001a 0x2b1a003c095016e 0x290c0dc84e903d6) (w 0x20a4411858d0f02 0x47c06180a7000e 0xbcc03f80dd0066 0x2c0008009018e))) (q (q (w 0x1d400780ad0006 0x604a80c30a86 0x22c00e808f0005 0x6000800b0006) (w 0x5b40ed84870175 0x17c0598051014a 0xc3378053098a 0x52003c0010106)) (q (w 0x1d403f811f0066 0x3f40108045015a 0x40588103005a 0xc13480070006) (w 0x25406780018002 0x12c01c8112800f 0xec01e82bf018e 0x2600180a5000e)))) (q (q (q (w 0x1a5426c817f0021 0x86413b80e10d2e 0xb8c0018005009a 0x1c00180050126) (w 0x2e02a84d8800b 0xc0028001002e 0xdac57b400d800e 0x1640b389090206)) (q (w 0x34063804b05e6 0x29c00180cb01fa 0x1c00480ad0042 0x1f4002807f0936) (w 0x1a52004c0750002 0xc13b80e10016 0x24c02682e30002 0x151c00380050012))) (w 0x4a800100fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h46 h50 h52 h58 h59 h60 h61 h64 h76 h96 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456132 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z1786,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u71 Z303 71),(R Z3934 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2850⟩,⟨⟨Z537,Z4014,Z537,Z537⟩,(R u96 Z1406 96),Z2228,Z3328⟩,⟨⟨(R u96 Z781 96),Z4107,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1566 96),Z2413,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1063 6),(R Z1849 u116 116),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1270,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨Z610,Z4033,Z610,Z610⟩,(R Z1451 u61 61),(R Z2271 u76 76),Z3384⟩,⟨⟨Z847,Z4127,Z847,Z847⟩,(R u96 Z1625 96),Z2433,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2761⟩,⟨⟨Z437,Z3976,Z437,Z437⟩,Z1317,Z2117,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R u46 Z2331 46),Z3436⟩,⟨⟨Z913,(R Z4155 u60 60),Z913,Z913⟩,(R u65 Z1670 65),(R Z2486 u128 128),Z3701⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2823⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,Z1365,(R Z2191 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),(R Z4074 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1522 96),Z2383,Z3505⟩,⟨Z947,(R Z1744 u114 114),(R u52 (R u50 Z2542 50) 52),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,Z1796,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1235 57),Z2038,(R u120 Z2895 120)⟩,⟨⟨Z550,(R Z4018 u76 76),Z550,Z550⟩,(R u96 Z1414 96),Z2238,Z3337⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1571,Z2418,Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3876,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),Z1864,Z2739⟩,⟨⟨(R u1 Z386 1),Z3960,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1277,(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,Z1462,(R Z2275 u76 76),Z3390⟩,⟨⟨(R u50 Z863 50),Z4132,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u96 Z1635 96) u128 128),(R u46 Z2437 46),Z3632⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,(R u7 Z1129 7),(R u6 Z1915 6),(R u120 Z2781 120)⟩,⟨⟨Z457,(R Z3980 u76 76),Z457,Z457⟩,Z1321,(R u46 Z2135 46),(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R Z682 u110 110),Z4058,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1500,(R u46 Z2337 46),Z3443⟩,⟨⟨Z924,Z4160,Z924,Z924⟩,(R u65 Z1682 65),(R u57 (R u50 Z2493 50) 57),Z3710⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1191 96),(R u7 Z1976 7),(R u120 Z2834 120)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,(R Z1373 u123 123),(R Z2195 u59 59),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1545,Z2390,Z3519⟩,⟨Z972,Z1754,(R u50 Z2548 50),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R u52 Z1802 52),Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R u120 Z2049 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z580,(R Z4023 u76 76),Z580,Z580⟩,Z1429,Z2252,Z3353⟩,⟨⟨(R u65 Z821 65),Z4117,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2422,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3880,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z1880,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3964,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R u121 Z2096 121),(R u121 Z2975 121)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,(R u46 Z2283 46),Z3417⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,(R (R u96 Z1639 96) u128 128),Z2466,Z3654⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3904 u76 76),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2788⟩,⟨⟨(R Z473 u76 76),Z3984,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1334,(R Z2165 u110 110),Z3202⟩,⟨⟨(R u7 Z697 7),Z4063,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1509 96),(R u46 Z2342 46),Z3470⟩,⟨⟨Z929,Z4167,Z929,Z929⟩,(R u50 Z1707 50),(R u57 Z2502 57),Z3716⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3922,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 Z1200 96),(R u71 Z1991 71),(R u120 Z2838 120)⟩,⟨⟨(R Z521 u76 76),Z4004,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1378,(R Z2217 u123 123),Z3318⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,Z1552,Z2396,Z3540⟩,⟨(R Z1000 u116 116),Z1768,(R (R u50 Z2566 50) u58 58),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1048,Z1832,Z2713⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),(R (R Z4029 u60 60) u76 76),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1436,Z2260,Z3376⟩,⟨⟨(R u65 Z834 65),Z4122,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1616 96),Z2429,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z1889,Z2753⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,Z1300,(R u121 Z2104 121),(R u121 Z2982 121)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4048,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1479 u125 125),(R (R Z2326 u110 110) u125 125),Z3427⟩,⟨⟨Z898,(R Z4144 u60 60),Z898,Z898⟩,(R u1 Z1650 1),(R (R Z2482 u110 110) u128 128),Z3665⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2806⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,(R Z1345 u59 59),(R Z2169 u110 110),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z704 7),Z4068,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R u46 Z2348 46),Z3489⟩,⟨Z937,Z1721,(R u121 Z2529 121),Z3722⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3928,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1216,(R u71 Z1999 71),Z2843⟩,⟨⟨Z528,(R Z4010 u60 60),Z528,Z528⟩,(R (R Z1401 u32 32) u60 60),Z2223,Z3322⟩,⟨⟨(R Z763 u32 32),Z4102,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1562 96),Z2409,Z3566⟩,⟨Z1004,Z1777,(R Z2620 u59 59),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1022,Z1789,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z308 71),Z3935,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1229 57),Z2005,Z2858⟩,⟨⟨Z543,(R Z4015 u76 76),Z543,Z543⟩,(R u96 Z1408 96),Z2230,Z3331⟩,⟨⟨(R Z787 u76 76),Z4108,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u96 Z1567 96),Z2414,Z3574⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u6 Z1065 6),(R Z1850 u116 116),Z2729⟩,⟨⟨(R u1 Z373 1),Z3957,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1271,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,(R Z1453 u61 61),(R Z2272 u76 76),Z3385⟩,⟨⟨(R u50 Z854 50),(R Z4129 u60 60),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1627 96),Z2434,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3897,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2762⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,Z1318,(R u46 Z2122 46),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u70 Z670 70),Z4054,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R u46 Z2332 46),Z3437⟩,⟨⟨Z916,Z4156,Z916,Z916⟩,(R u65 Z1673 65),(R (R Z2487 u110 110) u128 128),Z3706⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3915,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u7 Z1968 7),Z2824⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R Z1370 u123 123),Z2192,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4075,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1523 96),Z2385,Z3509⟩,⟨Z950,Z1746,(R u52 (R u50 Z2544 50) 52),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,Z1797,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u71 Z312 71),(R Z3943 u76 76),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),(R u120 Z2040 120),(R u120 Z2901 120)⟩,⟨⟨Z551,(R Z4020 u76 76),Z551,Z551⟩,Z1416,Z2241,Z3339⟩,⟨⟨(R u1 Z809 1),Z4113,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1572,Z2419,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3877,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),Z1869,Z2742⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1280,(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,Z1465,Z2276,Z3412⟩,⟨⟨Z866,Z4134,Z866,Z866⟩,(R (R u96 Z1636 96) u128 128),(R u46 Z2439 46),Z3633⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3901,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1130 7),(R u46 (R u6 Z1920 6) 46),(R u120 Z2782 120)⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,Z1322,(R Z2141 u58 58),Z3158⟩,⟨⟨Z686,(R Z4060 u60 60),Z686,Z686⟩,(R Z1502 u32 32),(R u46 Z2339 46),Z3445⟩,⟨⟨Z925,Z4161,Z925,Z925⟩,Z1687,(R u57 (R u50 Z2496 50) 57),Z3712⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3919,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u96 Z1194 96),(R u7 Z1977 7),(R u120 Z2835 120)⟩,⟨⟨Z513,Z3999,Z513,Z513⟩,(R Z1374 u123 123),Z2201,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z729 71),Z4080,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2392,Z3521⟩,⟨Z978,Z1757,(R u52 (R u50 Z2553 50) 52),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,Z1821,Z2704⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1255 121),(R u120 Z2051 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z583,(R Z4024 u76 76),Z583,Z583⟩,Z1430,Z2254,Z3372⟩,⟨⟨(R u65 Z824 65),Z4118,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2424,Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3881,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3967,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1293 u58 58),(R u121 Z2098 121),(R u121 Z2976 121)⟩,⟨⟨(R Z628 u69 69),(R Z4045 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),(R Z2302 u61 61),Z3422⟩,⟨⟨(R Z894 u114 114),Z4139,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1640,Z2468,Z3656⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3905,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R u120 Z2793 120)⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,Z1336,(R Z2166 u110 110),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z700 7),Z4065,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1510 96),(R u46 Z2343 46),Z3472⟩,⟨Z931,(R u50 Z1710 50),(R u57 Z2505 57),Z3718⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3923,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u120 Z1202 120),(R u71 Z1993 71),(R u120 Z2839 120)⟩,⟨⟨(R Z522 u76 76),Z4005,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1383,(R Z2219 u123 123),Z3319⟩,⟨⟨Z739,(R Z4087 u60 60),Z739,Z739⟩,Z1553,Z2399,Z3545⟩,⟨(R Z1001 u116 116),Z1769,Z2594,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1836,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),(R Z4030 u76 76),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1442,Z2261,Z3378⟩,⟨⟨(R u65 Z837 65),Z4123,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1618 96),Z2430,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z1890,(R u50 Z2758 50)⟩,⟨⟨Z424,(R Z3973 u60 60),Z424,Z424⟩,Z1303,(R u121 Z2106 121),(R Z2998 u114 114)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4049,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1480 u125 125),(R (R Z2327 u110 110) u125 125),Z3432⟩,⟨⟨Z900,Z4145,Z900,Z900⟩,(R u1 Z1653 1),(R Z2483 u110 110),Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2817⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,(R Z1346 u59 59),Z2170,Z3211⟩,⟨⟨(R u7 Z706 7),Z4069,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1518 96),(R u46 Z2351 46),Z3500⟩,⟨Z939,Z1724,(R u121 Z2531 121),Z3724⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3929,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2844⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,(R u96 Z1402 96),Z2224,Z3323⟩,⟨⟨(R u96 Z768 96),Z4103,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1563 96),Z2410,Z3568⟩,⟨Z1008,Z1778,Z2633,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1025 u5 5),Z1794,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z309 71),Z3936,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1232 57),Z2016,(R u120 Z2888 120)⟩,⟨⟨Z548,(R Z4016 u76 76),Z548,Z548⟩,Z1410,Z2232,Z3333⟩,⟨⟨Z792,(R Z4110 u60 60),Z792,Z792⟩,(R u96 Z1569 96),Z2415,Z3575⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3874,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1067 6),(R Z1851 u116 116),Z2730⟩,⟨⟨(R u1 Z377 1),Z3958,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1272,(R u57 Z2078 57),(R u121 Z2934 121)⟩,⟨⟨Z613,Z4036,Z613,Z613⟩,(R Z1454 u61 61),(R Z2273 u76 76),Z3386⟩,⟨⟨Z856,Z4130,Z856,Z856⟩,(R u96 Z1630 96),Z2435,Z3620⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,(R u7 Z1126 7),Z1905,(R u50 Z2770 50)⟩,⟨⟨Z443,Z3978,Z443,Z443⟩,Z1319,(R u46 Z2124 46),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4055,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R u46 Z2333 46),Z3439⟩,⟨⟨Z919,Z4157,Z919,Z919⟩,(R u65 Z1676 65),Z2488,Z3707⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3916,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1164,(R u7 Z1971 7),(R Z2829 u56 56)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R Z1371 u123 123),(R Z2193 u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4076,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2387,Z3512⟩,⟨Z951,Z1748,(R u52 (R u50 Z2545 50) 52),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,Z1798,(R u52 Z2657 52)⟩,⟨⟨(R u71 Z313 71),(R Z3944 u76 76),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),(R u120 Z2043 120),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z552,(R Z4021 u76 76),Z552,Z552⟩,(R u96 Z1419 96),Z2250,Z3341⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,Z2420,Z3581⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3878,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R Z1874 u5 5),Z2745⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1290,Z2086,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1466,(R u46 Z2280 46),Z3413⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,(R (R u96 Z1637 96) u128 128),(R u46 Z2448 46),Z3641⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3902,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1132,(R u46 (R u6 Z1923 6) 46),(R u120 Z2783 120)⟩,⟨⟨(R Z468 u76 76),Z3982,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1328,Z2158,(R u46 Z3178 46)⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1505 u32 32),(R u46 Z2340 46),Z3446⟩,⟨⟨Z926,(R Z4165 u60 60),Z926,Z926⟩,Z1693,(R u57 (R u50 Z2497 50) 57),Z3713⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3920,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1196 120),(R u7 Z1978 7),(R u120 Z2836 120)⟩,⟨⟨Z516,Z4000,Z516,Z516⟩,Z1375,Z2203,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2393,Z3522⟩,⟨Z998,Z1760,(R u52 (R u50 Z2554 50) 52),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z1826,Z2707⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u120 Z2054 120),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z590,(R Z4026 u76 76),Z590,Z590⟩,Z1433,Z2255,Z3373⟩,⟨⟨(R u65 Z830 65),(R Z4120 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1586,Z2425,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z1884,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3968,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1294 u58 58),(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,(R Z1477 u125 125),(R (R Z2323 u110 110) u125 125),Z3424⟩,⟨⟨(R Z896 u114 114),Z4141,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1647 1),Z2470,Z3661⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3906,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1146 71),(R u70 Z1941 70),(R u120 Z2794 120)⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1339,Z2167,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u7 Z701 7),Z4066,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1511 96),(R u46 Z2345 46),Z3483⟩,⟨Z933,Z1715,(R u121 Z2525 121),Z3719⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3924,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1994 71),(R u120 Z2840 120)⟩,⟨⟨(R Z524 u76 76),Z4006,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1389,(R Z2220 u123 123),Z3320⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,(R Z1555 u32 32),Z2401,Z3563⟩,⟨(R Z1002 u116 116),Z1774,(R u52 Z2600 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),(R Z1846 u116 116),(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1263,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z607,(R Z4031 u76 76),Z607,Z607⟩,Z1445,Z2263,Z3380⟩,⟨⟨Z840,Z4124,Z840,Z840⟩,(R u96 Z1619 96),Z2431,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,Z1892,(R u50 Z2759 50)⟩,⟨⟨Z431,(R Z3974 u60 60),Z431,Z431⟩,Z1312,(R u121 Z2107 121),Z3094⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R Z2328 u125 125),Z3433⟩,⟨⟨Z903,Z4146,Z903,Z903⟩,(R u1 Z1655 1),(R (R Z2484 u110 110) u128 128),Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3910,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),(R Z1952 u110 110),Z2820⟩,⟨⟨Z484,Z3992,Z484,Z484⟩,(R Z1348 u59 59),Z2185,Z3231⟩,⟨⟨(R u71 Z714 71),Z4071,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1519 96),(R u46 Z2354 46),Z3501⟩,⟨Z942,Z1730,(R u121 Z2532 121),Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3930,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2845⟩,⟨⟨Z533,Z4012,Z533,Z533⟩,Z1403,Z2225,Z3324⟩,⟨⟨Z769,Z4104,Z769,Z769⟩,(R u96 Z1564 96),Z2411,Z3569⟩,⟨Z1009,Z1780,Z2639,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1027 u5 5),Z1795,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1234 57),(R Z2034 u56 56),(R u120 Z2889 120)⟩,⟨⟨Z549,(R Z4017 u76 76),Z549,Z549⟩,(R u96 Z1412 96),Z2236,Z3335⟩,⟨⟨(R u1 Z798 1),Z4111,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1570 96),Z2416,Z3577⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),Z1852,Z2733⟩,⟨⟨(R u1 Z379 1),Z3959,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1274,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z616,Z4037,Z616,Z616⟩,Z1459,(R Z2274 u76 76),Z3388⟩,⟨⟨(R u50 Z860 50),Z4131,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1634 96),(R u46 Z2436 46),Z3629⟩⟩,⟨⟨⟨Z161,Z3899,Z161,Z161⟩,(R u7 Z1127 7),(R u6 Z1912 6),(R u50 Z2771 50)⟩,⟨⟨Z454,(R Z3979 u76 76),Z454,Z454⟩,Z1320,(R u46 Z2130 46),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4057,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R u46 Z2335 46),Z3441⟩,⟨⟨Z921,(R Z4159 u60 60),Z921,Z921⟩,(R u65 Z1679 65),(R u57 (R u50 Z2490 50) 57),Z3708⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3917,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1973 7),(R u120 Z2833 120)⟩,⟨⟨Z500,Z3997,Z500,Z500⟩,(R Z1372 u123 123),(R Z2194 u59 59),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2388,Z3517⟩,⟨(R u52 Z955 52),Z1751,(R u50 Z2547 50),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,Z1799,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3945,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),(R u120 Z2045 120),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z553,(R Z4022 u76 76),Z553,Z553⟩,Z1428,Z2251,Z3351⟩,⟨⟨Z814,Z4115,Z814,Z814⟩,Z1575,Z2421,Z3586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3879,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z1879,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3963,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1291 u58 58),(R u121 Z2093 121),(R u121 Z2973 121)⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,Z1468,(R u46 Z2281 46),Z3415⟩,⟨⟨Z876,(R Z4137 u60 60),Z876,Z876⟩,(R (R u96 Z1638 96) u128 128),(R Z2460 u64 64),Z3651⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3903 u76 76),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R u46 (R u6 Z1925 6) 46),Z2787⟩,⟨⟨(R Z469 u76 76),Z3983,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1330,(R Z2164 u110 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4062,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1508 96),(R u46 Z2341 46),Z3469⟩,⟨⟨Z928,(R Z4166 u60 60),Z928,Z928⟩,(R u50 Z1701 50),(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3921,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u120 (R u96 Z1198 96) 120),(R u71 Z1988 71),(R u120 Z2837 120)⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,Z1377,Z2214,Z3317⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2394,Z3524⟩,⟨(R Z999 u116 116),Z1763,(R u52 (R u50 Z2557 50) 52),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1045,Z1830,Z2710⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),Z2059,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z596,(R Z4027 u76 76),Z596,Z596⟩,Z1434,Z2257,Z3375⟩,⟨⟨(R u65 Z832 65),Z4121,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1614 96),Z2427,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z1886,(R Z2752 u125 125)⟩,⟨⟨Z417,Z3969,Z417,Z417⟩,(R Z1295 u58 58),(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),(R (R Z2325 u110 110) u125 125),Z3425⟩,⟨⟨(R Z897 u114 114),Z4142,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1649 1),Z2479,Z3663⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3907,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R Z2804 u114 114)⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,(R Z1344 u59 59),(R Z2168 u110 110),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z703 7),Z4067,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,(R u46 Z2346 46),Z3486⟩,⟨Z935,Z1720,(R u121 Z2528 121),Z3721⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3927,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z1997 71),(R u120 Z2841 120)⟩,⟨⟨(R Z525 u76 76),(R Z4009 u60 60),(R Z525 u76 76),(R Z525 u76 76)⟩,(R (R Z1400 u32 32) u60 60),(R Z2222 u123 123),Z3321⟩,⟨⟨(R Z760 u32 32),Z4089,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1561 96),Z2404,Z3564⟩,⟨(R Z1003 u116 116),Z1775,(R u52 Z2601 52),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R Z1848 u116 116),(R Z2725 u61 61)⟩,⟨⟨Z368,Z3955,Z368,Z368⟩,Z1269,(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z609,Z4032,Z609,Z609⟩,(R Z1450 u61 61),Z2266,Z3382⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,(R u96 Z1624 96),Z2432,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1120 7),Z1895,(R u50 Z2760 50)⟩,⟨⟨Z433,Z3975,Z433,Z433⟩,Z1316,(R u121 Z2109 121),(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u46 Z2330 46),Z3434⟩,⟨⟨Z907,Z4153,Z907,Z907⟩,Z1661,(R (R Z2485 u110 110) u128 128),Z3697⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3911,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z1958,Z2821⟩,⟨⟨Z490,Z3993,Z490,Z490⟩,Z1356,Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1520 96),Z2382,Z3503⟩,⟨Z945,(R Z1742 u114 114),(R Z2537 u114 114),Z3739⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3933 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2849⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,Z1405,Z2227,Z3327⟩,⟨⟨(R u96 Z775 96),Z4105,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1565 96),Z2412,Z3570⟩,⟨Z1013,Z1784,(R (R Z2641 u116 116) u123 123),Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
