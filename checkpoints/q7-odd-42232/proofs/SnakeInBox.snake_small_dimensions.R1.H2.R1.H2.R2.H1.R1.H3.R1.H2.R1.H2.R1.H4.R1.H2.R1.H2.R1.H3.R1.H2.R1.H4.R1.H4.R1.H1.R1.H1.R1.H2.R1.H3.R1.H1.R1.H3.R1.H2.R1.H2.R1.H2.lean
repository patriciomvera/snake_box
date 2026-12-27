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
private def s2437642 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (lf 12819226791) (lf 14295916691) (lf 3293453)) (node (lf 139273) (lf 31339772813337) (lf 8389353549) (lf 3490145)) (node (lf 120407194837147) (lf 105015911309487) (lf 15772442819) (lf 17046683653)) (node (lf 774711505958748292) (lf 120410282221763) (lf 16040960209) (lf 14630469656))) (node (node (node (lf 73733) (lf 17047535742) (lf 73733) (lf 73733)) (lf 3959873587) (lf 9002984002601856041108) (lf 3178785)) (node (lf 14161191059) (lf 855787295844221082) (lf 69825498701903) (lf 3375481)) (node (lf 12684861595) (lf 1597507) (lf 130857387475110) (lf 14362001415)) (node (lf 92919941079177) (lf 15906480331) (lf 1859763) (lf 16912810108))) (node (node (lf 1122313) (lf 33538661834789) (lf 1777753) (lf 3424567)) (node (lf 117110136283283) (lf 12685107357) (lf 122610245099727) (lf 1089543)) (node (lf 14966579355) (lf 117111478853827) (lf 68726792478797) (lf 1376401)) (node (lf 129204361715875) (lf 14966989007) (lf 139104597409980) (lf 117659958689846))) (node (node (lf 385041) (lf 9002857884217955877012) (lf 123159866687688) (lf 3162443)) (node (lf 118209782145171) (lf 69823216705591) (lf 123710025113761) (lf 1638405)) (node (lf 6644129827) (lf 7896134315035445444742) (lf 16040943847) (lf 15033573472)) (node (lf 15906218149) (lf 15101206729) (lf 3219847) (lf 14228717652)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702697) (lf 14698569923) (lf 3244303)) (node (lf 1319057) (lf 12416639157) (lf 6510256157) (lf 3391851)) (node (lf 120407194820755) (lf 140200551866527) (lf 7315677221) (lf 196615)) (node (lf 100616656707747) (lf 129206509461699) (lf 130857723101360) (lf 16912449560))) (node (node (lf 1122437) (lf 3959840787) (lf 47834326425623) (lf 3391779)) (node (lf 14161240211) (lf 1548349) (lf 69825364418639) (lf 3506553)) (node (lf 1302559) (lf 6644359235) (lf 61030076801067) (lf 15033171975)) (node (lf 792726454291169416) (lf 1062963875027697860) (lf 16980549813) (lf 13423247412))) (node (node (lf 237585) (lf 11363446580124630417428) (lf 6510288983) (lf 3391803)) (node (lf 30238247673875) (lf 139100906021037) (lf 140202699612319) (lf 1089553)) (node (lf 8191210140627843104918) (lf 954875284410613892) (lf 16980484331) (lf 12215001142)) (node (lf 1053937981860438178) (lf 14966972615) (lf 210015244632126) (lf 128655075131446))) (node (node (lf 9961593105864873607174) (lf 11437260579666835947558) (lf 6376087579) (lf 3391829)) (node (lf 963870385950048390) (lf 69823216672799) (lf 123709957996704) (lf 14362001413)) (node (lf 15235063971) (lf 972891882211819716) (lf 17114718439) (lf 15704662122)) (node (lf 3154468903) (lf 6107603027) (lf 3416479) (lf 1884360)))) (node (node (node (node (lf 1204359) (lf 138553095848026) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 5704933397) (lf 3277077)) (node (lf 1812111379) (lf 101717040857256) (lf 8389304349) (lf 3309935)) (node (lf 981871590655615122) (lf 12819341473) (lf 7315431461) (lf 12080021511)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 811091) (lf 12483625018))) (node (node (lf 73735) (lf 12148170899) (lf 12617996333166656798742) (lf 3195179)) (node (lf 46730922074131) (lf 68723570860077) (lf 123710025195727) (lf 3391869)) (node (lf 4228112407) (lf 15235326147) (lf 131407546245323) (lf 15704342535)) (node (lf 1400875) (lf 5302214727) (lf 2072701) (lf 123157382692916))) (node (node (lf 9887797121271134814212) (lf 99517816152213) (lf 5973385241) (lf 3277119)) (node (lf 47832447000599) (lf 16980091061) (lf 8265145767599913156766) (lf 1376261)) (node (lf 10625756950164884652048) (lf 118210990497987) (lf 139104127639725) (lf 1638545)) (node (lf 4094009381) (lf 1513254010252525584) (lf 17114710238) (lf 116560715481146))) (node (node (lf 1302663) (lf 11437260579116744491030) (lf 122060489244874) (lf 3408215)) (node (lf 84628054252200188107210772) (lf 12819325103) (lf 876643) (lf 15033171973)) (node (lf 12013887651) (lf 972891882211803272) (lf 17114718383) (lf 17046839422)) (node (lf 7449468967) (lf 5839151171) (lf 3383707) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 119311307415701) (lf 3408153)) (node (lf 5570256915) (lf 11584834534455804051482) (lf 53332690034767) (lf 3424627)) (node (lf 237589) (lf 104466222612640) (lf 131407143297191) (lf 1638407)) (node (lf 127005875364007) (lf 630853) (lf 2007267) (lf 14631108698))) (node (node (lf 1122439) (lf 12550824099) (lf 999917878962176150) (lf 3424565)) (node (lf 46732801187861) (lf 11658617006051033448476) (lf 140202833862871) (lf 3359103)) (node (lf 12819112095) (lf 5704818755) (lf 1062978719843958954) (lf 17046757502)) (node (lf 102815948431523) (lf 7449731143) (lf 16980541676) (lf 139650057355316))) (node (node (lf 1679517) (lf 6936804533563976614036) (lf 123709622509769) (lf 3178821)) (node (lf 84023517438318590189256710) (lf 139100905971869) (lf 1843297) (lf 12214255621)) (node (lf 1008894837821505680) (lf 127008023060679) (lf 1957999) (lf 14362484822)) (node (lf 12684992683) (lf 15101206735) (lf 140203706269886) (lf 15436562490))) (node (node (lf 1695903) (lf 828762948696850582) (lf 999919527894007962) (lf 3162463)) (node (lf 1269787) (lf 12819292319) (lf 7181459491) (lf 15704342533)) (node (lf 3557072931) (lf 12175256455500821782594) (lf 140203773485263) (lf 12482723864)) (node (lf 16040468655) (lf 102157552558725185994768402) (lf 3178765) (lf 128657088397396))))) (node (node (node (node (node (lf 286739) (lf 15436791894) (lf 286739) (lf 286739)) (lf 16040452263) (lf 14698602707) (lf 3326221)) (node (lf 270353) (lf 3825655861) (lf 8389353501) (lf 3514795)) (node (lf 102814874558611) (lf 105015911309471) (lf 15772442787) (lf 17046741118)) (node (lf 810742502000967812) (lf 129206375243971) (lf 16040960177) (lf 15033171992))) (node (node (node (lf 172037) (lf 138554169589866) (lf 172037) (lf 172037)) (lf 3691405347) (lf 1098995421161226388) (lf 3211553)) (node (lf 10403111059) (lf 855787295844155546) (lf 69825498701855) (lf 3408249)) (node (lf 10805813397) (lf 4765294659) (lf 1071983720075411622) (lf 14362402902)) (node (lf 101716168335497) (lf 14027432133) (lf 1728691) (lf 17047027838))) (node (node (lf 1188959098322862084) (lf 29140480991253) (lf 53332287348821) (lf 3506487)) (node (lf 117110136348821) (lf 16980091067) (lf 140202699612375) (lf 1106053)) (node (lf 12819095703) (lf 117111747289283) (lf 68726792478765) (lf 12080021521)) (node (lf 129205167055019) (lf 13893198023) (lf 2089087) (lf 119858981978166))) (node (node (lf 647185) (lf 9002857885867424645268) (lf 123159866671304) (lf 3178833)) (node (lf 118209782210711) (lf 69823216705583) (lf 123709958062288) (lf 1638533)) (node (lf 87650737709102135901454371) (lf 119311039013063) (lf 17114718443) (lf 1884177)) (node (lf 15906349229) (lf 8265082710607389065360) (lf 3227907) (lf 14362935382)))) (node (node (node (node (lf 1204357) (lf 123159932829786) (lf 1204357) (lf 1204357)) (lf 11879702697) (lf 14698569875) (lf 3260687)) (node (lf 1450129) (lf 101717107974313) (lf 8389402701) (lf 3457387)) (node (lf 120409073901723) (lf 140200551833775) (lf 6644342821) (lf 1105944)) (node (lf 127004935774371) (lf 129207314800843) (lf 130857723101360) (lf 17046683672))) (node (node (lf 1220741) (lf 12282405043) (lf 12617996333166656897094) (lf 3211559)) (node (lf 7748434236364146507923) (lf 33539064504365) (lf 69825364418591) (lf 3187075)) (node (lf 4228128799) (lf 5570650179) (lf 13355938164705535475786) (lf 15033491552)) (node (lf 828755251310133384) (lf 1695823) (lf 16443416757) (lf 116560312827956))) (node (node (lf 368657) (lf 11363464594523139899412) (lf 53332287348761) (lf 3277117)) (node (lf 47830433718291) (lf 139100906021021) (lf 140202699579599) (lf 1187973)) (node (lf 1318945) (lf 954875284611965060) (lf 15906726093) (lf 12482723857)) (node (lf 3020251173) (lf 16040714439) (lf 210015244501054) (lf 138550679928886))) (node (node (lf 1302673) (lf 11437260579666835947542) (lf 6107586635) (lf 3424597)) (node (lf 963870386419851398) (lf 11732412989545260630046) (lf 1013431976446263456) (lf 14362386518)) (node (lf 11476983971) (lf 936859236700815496) (lf 16040911055) (lf 16912449553)) (node (lf 4228243499) (lf 5704933443) (lf 3449251) (lf 15705112682)))) (node (node (node (node (lf 1335431) (lf 139652607492186) (lf 1335431) (lf 1335431)) (lf 1450157) (lf 5973385237) (lf 3211543)) (node (lf 5570207763) (lf 1531963) (lf 12839366270349736509468) (lf 3482023)) (node (lf 1286173) (lf 12685090977) (lf 1603340847549022244) (lf 12080701492)) (node (lf 100617059360931) (lf 1679437) (lf 811059) (lf 1638568))) (node (node (lf 188423) (lf 12550856883) (lf 122609976631447) (lf 3309867)) (node (lf 46732801122323) (lf 68723570860061) (lf 140202833862875) (lf 3416479)) (node (lf 6375596055) (lf 13624729795) (lf 130307900137643) (lf 16912449543)) (node (lf 10994520702001000833058) (lf 6375989323) (lf 8389500989) (lf 15436513332))) (node (node (lf 1417361) (lf 103916265447589) (lf 6510288921) (lf 3309887)) (node (lf 47832446984211) (lf 16980091053) (lf 9371954918371161194654) (lf 1376389)) (node (lf 10805829789) (lf 127007083520195) (lf 16980484301) (lf 14227767313)) (node (lf 7315234853) (lf 114912858317001) (lf 17114710206) (lf 117660227125306))) (node (node (lf 1433735) (lf 105015642742935) (lf 122060489244826) (lf 3424599)) (node (lf 84628054252196339615170568) (lf 12819325087) (lf 811075) (lf 15033475168)) (node (lf 15235113123) (lf 1663051) (lf 140203773485287) (lf 1376280)) (node (lf 7449600047) (lf 5839151123) (lf 3178761) (lf 119860995244116)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 1098997070630109380) (lf 3490073)) (node (lf 10134659219) (lf 11584825526706189451290) (lf 69825498701915) (lf 3506547)) (node (lf 499741) (lf 104466222547104) (lf 130857387704518) (lf 1638535)) (node (lf 6715398561535624495238) (lf 893005) (lf 2007251) (lf 15033761888))) (node (node (lf 1237127) (lf 12550824083) (lf 972895731106496662) (lf 3522869)) (node (lf 83418980732527781374738436) (lf 11658900734477227884572) (lf 123710025162911) (lf 3383707)) (node (lf 14966595743) (lf 5704884293) (lf 1071985919098699946) (lf 196625)) (node (lf 129204227498147) (lf 7449862223) (lf 139104597409980) (lf 102266795671606))) (node (node (lf 1679533) (lf 9002857885867424759972) (lf 123709622493385) (lf 3227973)) (node (lf 84023517546408279781031942) (lf 9298010295745849426076) (lf 6510338137) (lf 12214902838)) (node (lf 2617548835) (lf 127007486173379) (lf 69826438324303) (lf 14630469649)) (node (lf 15906218155) (lf 123709085556937) (lf 3162371) (lf 128655343566906))) (node (node (lf 1695919) (lf 855785096552431766) (lf 6510305365) (lf 3318163)) (node (lf 10404368998033204142098) (lf 17114325175) (lf 15772475619) (lf 15704563818)) (node (lf 3557138469) (lf 113813212455107) (lf 140203773452495) (lf 1638424)) (node (lf 11745452199) (lf 14430150867) (lf 3195149) (lf 138552693194836))))) (node (node (node (node (node (lf 548883) (lf 128657222615126) (lf 548883) (lf 548883)) (lf 16040583343) (lf 14430134467) (lf 3162383)) (node (lf 663569) (lf 3825655833) (lf 6510256205) (lf 3391845)) (node (lf 120409073885339) (lf 140200551866551) (lf 1053968771877191842) (lf 1187847)) (node (lf 1368103) (lf 129207314784459) (lf 15973843152) (lf 1884184))) (node (node (node (lf 303109) (lf 139653681234026) (lf 303109) (lf 303109)) (lf 3691405331) (lf 1098997070629994644) (lf 3244321)) (node (lf 12013723795) (lf 846779546229620890) (lf 69825364451415) (lf 3424633)) (node (lf 12684894365) (lf 5033730115) (lf 1925227) (lf 14630469639)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 134155586912434) (lf 100067638165556))) (node (node (lf 756683911430455428) (lf 11363464596172608782372) (lf 5973401685) (lf 3522871)) (node (lf 954848892909928580) (lf 103916399665325) (lf 122610245099679) (lf 139269)) (node (lf 14966579351) (lf 117111747322053) (lf 8389501005) (lf 12080783412)) (node (lf 129205167022243) (lf 14966972619) (lf 69826438225983) (lf 123157516910646))) (node (node (lf 385055) (lf 1499191) (lf 1794139) (lf 3342673)) (node (lf 819742003734659206) (lf 69823216705567) (lf 1013431976446263456) (lf 14227767301)) (node (lf 11208532131) (lf 114912455614601) (lf 16040943823) (lf 1884305)) (node (lf 8707709976289488486564) (lf 1728595) (lf 3326211) (lf 14631370842)))) (node (node (node (node (lf 1335429) (lf 15436824666) (lf 1335429) (lf 1335429)) (lf 1450159) (lf 8043744303020015894674) (lf 3293455)) (node (lf 1712273) (lf 12416639145) (lf 8389402653) (lf 3211631)) (node (lf 120409073868947) (lf 140200551833759) (lf 892965) (lf 1376263)) (node (lf 100617059377319) (lf 129207314768067) (lf 15973613744) (lf 12080971828))) (node (node (lf 1351813) (lf 12550840499) (lf 12617996333166656897046) (lf 3227943)) (node (lf 1220629) (lf 33539064504349) (lf 105784551419033653416149022) (lf 3219847)) (node (lf 4228112411) (lf 13356277955) (lf 13355938164705535475754) (lf 1884167)) (node (lf 828759099802173576) (lf 6376005711) (lf 138554908508340) (lf 117659824472116))) (node (node (lf 630801) (lf 11363464596172608667668) (lf 5973401625) (lf 3162431)) (node (lf 30238650343447) (lf 12685058221) (lf 140202699579551) (lf 196613)) (node (lf 53328528793625) (lf 1630279) (lf 15906726061) (lf 12483436602)) (node (lf 4094009387) (lf 16040845519) (lf 1720444884026638398) (lf 139650191573046))) (node (node (lf 1433745) (lf 11437233557518980268054) (lf 6107586587) (lf 3490133)) (node (lf 18143619768341) (lf 11732696719070832476190) (lf 123709555343520) (lf 14630469637)) (node (lf 12013854883) (lf 972888033719779464) (lf 16040911023) (lf 16912621692)) (node (lf 7449468971) (lf 5704933395) (lf 3514795) (lf 16913072252)))) (node (node (node (node (lf 1597575) (lf 15436873824) (lf 1597575) (lf 1597575)) (lf 1450153) (lf 5704818709) (lf 3227927)) (node (lf 1812127763) (lf 34638710399019) (lf 1826911) (lf 3359091)) (node (lf 237595) (lf 855787295642878112) (lf 131407143526599) (lf 12214255623)) (node (lf 127005338427555) (lf 5167996997) (lf 679987) (lf 14228455508))) (node (node (lf 319495) (lf 12282388643) (lf 122609976533143) (lf 3375413)) (node (lf 29139004497941) (lf 68723570810925) (lf 123710025195679) (lf 3441021)) (node (lf 10805829787) (lf 8338874188302428700867) (lf 1071986469458690250) (lf 16912539772)) (node (lf 10994736874783114616866) (lf 7449731147) (lf 208915598770236) (lf 128654940913716))) (node (node (lf 1679505) (lf 103916265447573) (lf 123709622509781) (lf 3350935)) (node (lf 47832447049751) (lf 16980091037) (lf 9371954918371161129118) (lf 12080021509)) (node (lf 15100813471) (lf 118211393167559) (lf 16980484269) (lf 14228267092)) (node (lf 11879686315) (lf 14027448525) (lf 17114579134) (lf 119859250413626))) (node (node (lf 1695879) (lf 855785096552530086) (lf 122060489179290) (lf 3490135)) (node (lf 84628054252200188107210760) (lf 17114325179) (lf 811043) (lf 1884165)) (node (lf 8338730055520019054755) (lf 58829979623499) (lf 131407411994831) (lf 12080021528)) (node (lf 11879702695) (lf 6107586627) (lf 3211529) (lf 123159530176596)))) (node (node (node (node (lf 873787397950718084) (lf 15705358442) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187619) (lf 972894631594852500) (lf 3195163)) (node (lf 10403094675) (lf 11584834533905444192282) (lf 53332690001999) (lf 3539315)) (node (lf 10805813403) (lf 104465954111648) (lf 130857387704486) (lf 14227767303)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 2007219) (lf 1884328))) (node (node (lf 1368199) (lf 6863008549520194945170) (lf 999917878962077846) (lf 3359031)) (node (lf 99516339626131) (lf 12685107381) (lf 140202833862863) (lf 3408255)) (node (lf 10671579287) (lf 11953868503918561476612) (lf 1941613) (lf 1187864)) (node (lf 129205167038635) (lf 14027448523) (lf 16980541628) (lf 13423263798))) (node (node (lf 918828892453732484) (lf 9002857885867424759956) (lf 123159866687700) (lf 3162439)) (node (lf 100615985488019) (lf 1564735) (lf 6510338081) (lf 12482723845)) (node (lf 2885984291) (lf 127008023044291) (lf 69826438324271) (lf 14630920282)) (node (lf 11879686309) (lf 14027432137) (lf 3187075) (lf 138550948364346))) (node (node (lf 927837191354318982) (lf 855784546461073558) (lf 8389402715) (lf 3342687)) (node (lf 87421711769747) (lf 17114325167) (lf 15504007363) (lf 16912449541)) (node (lf 99517145063587) (lf 120410416455883) (lf 140203773452463) (lf 14227767320)) (node (lf 12819226795) (lf 14698586323) (lf 3244301) (lf 139652204838996))))) (node (node (node (node (node (lf 548899) (lf 138552827412566) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 14430134419) (lf 3211535)) (node (lf 1187977) (lf 3825639449) (lf 8389402709) (lf 3359083)) (node (lf 102815008776339) (lf 140200551866543) (lf 811045) (lf 1187975)) (node (lf 1324083581831888902) (lf 120410416439491) (lf 15973843120) (lf 15704342552))) (node (node (node (lf 565253) (lf 139654889193596) (lf 565253) (lf 565253)) (lf 3959840803) (lf 1761367) (lf 3277089)) (node (lf 14161207443) (lf 855786745484361882) (lf 69825364451407) (lf 3449251)) (node (lf 12684861589) (lf 5033746499) (lf 59930565173291) (lf 14630838362)) (node (lf 828759099802173604) (lf 15906480325) (lf 16980549845) (lf 102266661453876))) (node (node (lf 900799099506311300) (lf 11363464596172608782356) (lf 48934106603545) (lf 3359035)) (node (lf 1237015) (lf 103916399665309) (lf 140202699612367) (lf 1187845)) (node (lf 14966841503) (lf 918844288368394372) (lf 8389500973) (lf 12214255633)) (node (lf 837765199746654370) (lf 16040714443) (lf 210015244632158) (lf 15436529718))) (node (node (lf 647199) (lf 34638307680279) (lf 6376087635) (lf 3277139)) (node (lf 963857191810515078) (lf 69823216672815) (lf 123709958062240) (lf 14228168788)) (node (lf 11476967587) (lf 119311039013061) (lf 16040943791) (lf 15704342545)) (node (lf 1433647) (lf 5839167571) (lf 3350935) (lf 15034024032)))) (node (node (node (node (lf 1597573) (lf 128657491050586) (lf 1597573) (lf 1597573)) (lf 11879686313) (lf 1744981) (lf 3326223)) (node (lf 1204243) (lf 12416622761) (lf 8389304397) (lf 3285391)) (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 565285) (lf 1376391)) (node (lf 127005338443943) (lf 981897982156300482) (lf 15839396016) (lf 12215189558))) (node (node (lf 1613957) (lf 12148170915) (lf 12617969311018801217558) (lf 3162411)) (node (lf 29138736029715) (lf 68723570860085) (lf 123710025195735) (lf 3375485)) (node (lf 6375596059) (lf 13624713411) (lf 13355929156955920744490) (lf 1884295)) (node (lf 828759099802157192) (lf 7449747535) (lf 25233653816) (lf 119858847760436))) (node (node (lf 237573) (lf 103915996995749) (lf 6510288981) (lf 3211583)) (node (lf 47830836387863) (lf 12685058205) (lf 9371954918371161194702) (lf 1089560)) (node (lf 10625473221738958618640) (lf 1468216364241534982) (lf 139104127639757) (lf 1638417)) (node (lf 7315234859) (lf 8781650092566125297862) (lf 1720444884026638398) (lf 13423296570))) (node (node (lf 1695889) (lf 11437260579666835849238) (lf 120410684874907) (lf 3359063)) (node (lf 31337759301653) (lf 12819325111) (lf 1859683) (lf 14630821978)) (node (lf 15235080355) (lf 972891882211819656) (lf 17114718415) (lf 17046683665)) (node (lf 4228243495) (lf 6107619411) (lf 3547567) (lf 17047289982)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 12544182333624451366932) (lf 3277079)) (node (lf 5570224147) (lf 11584834534455804051498) (lf 53332690034775) (lf 3391859)) (node (lf 270365) (lf 104466222612656) (lf 131407143526567) (lf 12482723847)) (node (lf 127005875298467) (lf 630859) (lf 203416228479026) (lf 14362673238))) (node (node (lf 581639) (lf 12282388627) (lf 999917878962176198) (lf 3391797)) (node (lf 46732801155093) (lf 68723570810909) (lf 123710025162959) (lf 3473789)) (node (lf 10805829783) (lf 1613893) (lf 1071986469458690218) (lf 17046683655)) (node (lf 102816082665643) (lf 6375989319) (lf 139104664527037) (lf 138550545711156))) (node (node (lf 1417373) (lf 103915996881045) (lf 119311441764553) (lf 3547567)) (node (lf 84022336846697872777953286) (lf 139100905971885) (lf 9371954918370892693662) (lf 12080685108)) (node (lf 15100813469) (lf 127007486189767) (lf 1135037413930401964) (lf 14362001425)) (node (lf 11611234469) (lf 14027448521) (lf 140203706269886) (lf 123157785346106))) (node (node (lf 1433759) (lf 855785096552530070) (lf 120410617757850) (lf 3277149)) (node (lf 84628054252200188107194376) (lf 12819292335) (lf 7181459523) (lf 1884293)) (node (lf 1351717) (lf 58829979607107) (lf 131407411994799) (lf 12214255640)) (node (lf 12819243183) (lf 6107586579) (lf 3227913) (lf 15436775508)))) (node (node (node (node (lf 1089541) (lf 16913318012) (lf 1089541) (lf 1089541)) (lf 3557187603) (lf 1098997070630109332) (lf 3277083)) (node (lf 12013707411) (lf 855787295844221098) (lf 69825498701911) (lf 3252619)) (node (lf 10537361557) (lf 103366442483872) (lf 127008761233574) (lf 14228185172)) (node (lf 97318121824421) (lf 13758980293) (lf 1859795) (lf 15704850538))) (node (node (lf 1630343) (lf 1482805) (lf 999917328870719638) (lf 3408183)) (node (lf 117108525670547) (lf 12685107373) (lf 140202833862815) (lf 3441023)) (node (lf 12819095707) (lf 112713432342723) (lf 8389501035) (lf 1376273)) (node (lf 102816082649251) (lf 14027448519) (lf 16980476092) (lf 116560447045686))) (node (node (lf 253969) (lf 9002839869819446395028) (lf 119311374647496) (lf 3342663)) (node (lf 118208171532435) (lf 34638576148511) (lf 12986944728738332016672) (lf 12483338298)) (node (lf 2886000675) (lf 127008023109831) (lf 1648378493627121710) (lf 15033171985)) (node (lf 12684992677) (lf 15101206733) (lf 3195139) (lf 139650460008506))) (node (node (lf 1187857) (lf 1515577) (lf 8389353557) (lf 3440993)) (node (lf 102815008792731) (lf 17114325151) (lf 15504007331) (lf 16912523388)) (node (lf 99517413531813) (lf 129206509478091) (lf 9372022478413690945710) (lf 14362001432)) (node (lf 16040452267) (lf 14295916739) (lf 3260685) (lf 119861129461846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a622784451001 0x20a43f884490fe9 0x20ae0c8851e9053 0x62c28f482d86b2) (w 0x1014203801c905f 0x20ce35d86a09063 0x181a41ac60700d1 0x2403485df0d5a)) (q (w 0x20e61ac8436906f 0x20aa41dc2e10b91 0xaf4150482b8b42 0x131c238483d845a) (w 0x153c02e483f8716 0x155402e454f8aa2 0x210635d863c8aa3 0x1aac2fc48438d42))) (q (q (w 0x24422c0510bb6 0x176e2ed8008908f 0x212602885e10bf5 0xe8402e484b8c0e) (w 0x213629b853b03c6 0x213e11c823b0039 0x2116004817b1089 0x9aa428c4fb0b49)) (q (w 0x434239485381a2 0x215e1e285d090ab 0x1ec242cc4010b49 0x1a8a42dc783016e) (w 0x15bc2e8485d8d66 0x21861d085b890bf 0x1f2431c3070ba5 0x1aec3434865840a)))) (q (q (q (w 0x14aa433c6af0d0f 0x14ea295c4f10a7e 0x15ac03e48698ac2 0x21b60e2853a90d7) (w 0x22432c3cb10c9 0x17862f085df09e6 0x21be10d82af0489 0x18da438c2d1063d)) (q (w 0x15a42c6487390ba 0xfec22b843a90eb 0x21e61f4841690ef 0x147a438c28910e1) (w 0x1a9c35f487b86b2 0xd6443b487d8ce6 0x94011824890ff 0x191a441c21b1103))) (q (q (w 0x1a7c31646478be2 0x8dc11a801c8c5b 0x221e35d86b8910b 0x1acc33448898d42) (w 0x19b62f6866c9117 0x2236115828b04f1 0x172447c8890b5d 0x1a8c2d742d385a6)) (q (w 0x6b2449c5e91123 0x17bc31d4895842a 0x18ee44986368bdf 0x85418f48978492) (w 0x226e35085ae9133 0x10e244ec2150639 0x227e1fd84550972 0x9da450c3e109d5))))) (q (q (q (q (w 0x10e2451c22b0512 0x126c2e548a5892a 0x22a617a883c914f 0x21e6013802310f1) (w 0x174a455c6b30d61 0xd0c20d48ad8ad2 0x22be11982768687 0x22c621583b90b8d)) (q (w 0x22ce11982c30541 0x3ec30386ad0c39 0x8b4150461d80d2 0x172c1dd85c8916b) (w 0x17ae2f586a4916f 0x22e643b83590de9 0x1b8245dc3450835 0x22f637288b99172))) (q (q (w 0xd6421e48bf88a2 0x230e341861a9183 0x10e2342c6b30d09 0x21e41f286ed095e) (w 0x1acc31b48c5882e 0x17b435485ae918f 0xebc2e345ed8c36 0x232625084df075f)) (q (w 0x1862100c20100f9 0x8407b824d118e 0x223230cc0250046 0x64437a48cb8322) (w 0x1b4436a888d119b 0x146a467c287111b 0xf2c2c648d186b2 0x235624f85ca91a7)))) (q (q (q (w 0x228a457c2ef115d 0x154c2a848d785f6 0x23662a9858e8aa3 0x22fe37480c7117d) (w 0x236e2e385590b19 0x231245fc44d117d 0x105a462c0270046 0xabc14c48dd8b2a)) (q (w 0x227c46286e491bf 0x1a42f3860e918b 0xc52307c67d0bcf 0x96a33ec28f042a) (w 0x1b82470c22d057a 0xa3c36848e388b2 0xb8436e82bd0632 0x21e445e48e585ba))) (q (q (w 0x18842ee8679095a 0x172c1dd84dd02a2 0x1ae433488e50b92 0x1a8435185f10bd2) (w 0x52c02786c50b5e 0x31c06685ed01ee 0x8c14288bf0dd2 0xa3c44c404f8042)) (q (w 0x13e02786d4819b 0x121c37288b90dd1 0x19a447188c48bdb 0x2272334c6a30bd2) (w 0x19a42d74679851e 0xa1437485ed0de2 0xb442d485bc8bdb 0x1c042f686fd0cd3)))))) (q (q (q (q (q (w 0x31c45f86d5009e 0xeb61d683ae809f 0xa2413c88cd0da1 0x31c44643af8456) (w 0x225a027c04f0db2 0x17b601280230432 0x1b42362c287117e 0x220c36e88af051a)) (q (w 0xa1c449863710f3 0x22fc02786c50db2 0x21e436a404f818e 0x1a8c2f48637075e) (w 0x1b6445f80c70b5e 0x19421d7c04f01a2 0x1a4175860b0d1e 0x1b6446783ae8ca3))) (q (q (w 0x13e063804f01a2 0x19ca1d7c6bb0cdd 0x15842c246738d4e 0x21e644386ae8d8b) (w 0x19be2f8866f0855 0x1472441c2e111a9 0xd34291488d8ad2 0x225e2b5851a9127)) (q (w 0xc5a44cc20f035d 0x15b4435489d842a 0x22e625b84e290d7 0x175245ec3570a35) (w 0xf5c2c648bf85f6 0xef42c648c58ade 0x50c18d48cd878e 0xd8c21f48cf826e)))) (q (q (q (w 0xb542de43638872 0x16e42aa855300ba 0x238e2ab858e8aab 0x23960298055011a) (w 0x66a473c56d0b19 0xd7428d851f0ada 0x38c03e48e98036 0x146c21f856d0ad6)) (q (w 0x23ae202835d11d2 0x9d244bc35f112d 0x65428e48ed851a 0xb5416948ef8ada) (w 0x23c60c881ac85a7 0x29407248f3851a 0x23d62d385bc814b 0x23d416985530b71))) (q (q (w 0xff423948f78b4e 0x1986355866091f3 0x157c306867b0d21 0x22c47248fb80d2) (w 0xb74154831a91cb 0x176e2ee85da91fb 0x1d422eec33706d5 0x24063ac88ff88b2)) (q (w 0x240e0d681910e91 0x1cf4482c2870b5d 0x22c044831a920f 0x5dc0d482909213) (w 0xa041348249030a 0x22c043873d016e 0x1d143a6821b0c7a 0x163a148c6370e92))))) (q (q (q (q (w 0x217414846378a7a 0x1d2418f82830b5e 0x17243b882f505f6 0x1d14220808b0112) (w 0x1632148c6b905ba 0xa442ac808d0116 0x16a43a289071066 0x110448485a70eaa)) (q (w 0x20ce28784168523 0x163a148c29111c9 0x14242ec08d0116 0x16dc42e45f98bf2) (w 0x21d2148c8e50522 0x1d122dbc08d0116 0x8641354875851e 0x212e425806891cb))) (q (q (w 0x234043835906d5 0x177e35685de920f 0x9fc136821910e9 0x171c2ac851a90eb) (w 0xd2424a83311213 0x115c1ac8907087e 0x165c3ac83e50ea2 0x1d1439e821901a2)) (q (w 0x13c402a86cb051e 0x1a842f886b90d2e 0x31c220827f0b5e 0x1a842f8863d10ea) (w 0x9fc3a484410b5e 0x6bc3b485b70ee2 0x21c0d481850322 0x17c63b281770116)))) (q (q (q (w 0x1d9231ec53f0b69 0x17c43a049078b6e 0x242e1f885da8be3 0x1d040d7827f0b5d) (w 0x1a8c0bb808b010e 0x17a622085f10bd2 0x16922f8c49f0b8d 0x6bc3a045058a0a)) (q (w 0x954486c08b010e 0x18ec126490f84ae 0x11044878745050e 0x16f415480ad0bd2) (w 0x65c28f463b8522 0x24460cb8522921f 0x240a489c5590b8d 0x22c043827f050a))) (q (q (w 0x5360a684de9207 0x154029863b11c5 0x18ee39e808d0116 0x10b2471c5590b11) (w 0xebc350491581a2 0x19c43598696922f 0x19d434186428ce3 0x22c04488709233)) (q (w 0x1906353864090e3 0x2dc124491b8d7e 0x247e16e85d2923b 0x24863b084530e79) (w 0x248e3a088f30ec9 0x14b2492c3ef1229 0xd643b2486790ce 0x24a61fd8838924f))))))) (q (q (q (q (q (q (w 0x1d02340c6830d01 0x241c3b849039206 0x1d244388744920f 0x21c639e8285050e) (w 0x1032304c60900d1 0x9aa206c0170036 0xfec21b492b9232 0x24be0c5851c925b)) (q (w 0x1742498c44d0e79 0x1c1c44249338ad2 0x15842c548858d96 0x191632b8644926b) (w 0x24a232bc0c104b9 0x8cc2d2492988ae 0x24e62b985d0926f 0x146a335c6a70cd5))) (q (q (w 0x86c122493b8ac2 0x182c3478616927b 0x1dc206bc06901ae 0xbc21145b78b6e) (w 0x19c4215493f8056 0x49c2a846718b2e 0xcbc1c849418056 0x250e3558604865f)) (q (w 0x10fa4a2c4f11039 0x8643dd49478286 0x15c42c649498436 0x15c4431494b8416) (w 0x80601e820090c7 0xf8a34bc6970b2d 0x49c062494d874a 0x2192093c25f04b6)))) (q (q (q (w 0x13fc487494f8606 0xba425585ca921f 0x254e0cb827c92a3 0x255611082e10531) (w 0x19724abc19104e9 0x484426465d8d56 0x171a426c2a7053e 0x256635286a70d7e)) (q (w 0x1fca4adc3e10b19 0x15242d6495d87de 0x9d40c887f692bf 0x1df24b0c28d0466) (w 0x5624b1c7f1089a 0x10da4b2c135023a 0x71414f496786a2 0x25ae4b282a092d3))) (q (q (w 0x1741ee86370b69 0xb0c16082bf0ff6 0x61413646378552 0x167c417883092db) (w 0xb0409d81589063 0x16d24b7c317063a 0x146a4b8c6b30d62 0x213e427897386a6)) (q (w 0x25d60b6816b053d 0x10c24bbc1670305 0xd3421848939126 0x15642e2889292f3) (w 0x25ee154829e9127 0x196a4bec1c3053d 0x25ac18d465b8d3e 0x177e2ef800892d7))))) (q (q (q (q (w 0x18de3aa86e70c6d 0x3cc07a80b502a1 0x1aac31385f30086 0x1a430586050d1e) (w 0x10c22f9c49f0952 0x344140826d1232 0xe942c646058432 0x11f43f943a58b0e)) (q (w 0x14433d86009233 0x25fe08c82468c03 0x2d605a82b7048d 0xba44c0c4a30b95) (w 0x7cc0f882689307 0xad42458050930b 0x1a24c3c5b5056e 0x153402e49439286))) (q (q (w 0x2bc07849898a96 0x26361ef84e89317 0xa824c7c1410541 0x25c43514991826a) (w 0x17ec29f898692e3 0x260c03486070d5a 0x1acc35386b10d7e 0x114c2d786a30d4a)) (q (w 0x9fc147877d0f56 0x1ac63a986e50e3a 0x261c2a1854100a1 0x1a430386ad0bf6) (w 0x213a2a0c48d0ab6 0x256c4b545fb8b42 0x1fdc2fd87550c0f 0x1f84373871f0ab2)))) (q (q (q (w 0x25ae1d2805c909f 0x1b9c42782c1057e 0x1812427c5590eaa 0x8544274605893e) (w 0x1a263598688909f 0x181a31cc6a70c71 0x1d5437387f70bf6 0x17c22fdc2150e3e)) (q (w 0x1fc44148607911e 0xb044b548298fea 0x17ec15f87550dce 0x17222fdc7e1042a) (w 0x1afc30d85f305ce 0x256435386830956 0x3442d786a50d52 0x1b9438e87f112c6))) (q (q (w 0x1df43df85f38ea6 0xd64418843e8c37 0x1ff4467813b0be6 0x1d54373856910d6) (w 0x25843df831b0e3e 0x1df413f85fb109e 0x1fdc44e828f0f56 0x25c42d745f3842a)) (q (w 0x1fdc2b485fa8dcb 0x25bc09b843e92d7 0x20a41ac883102b2 0x213c38f87550dce) (w 0x25843df82830582 0x1ff42f982bd0f56 0x20a618e87f712d6 0x186c1ac845906d1)))))) (q (q (q (q (q (w 0x1743fb884f07b6 0xafc3aa86e70582 0x1eac4b087bf0506 0x17cc4b587fd057a) (w 0x1ac43fa43db9052 0xecc173849509ce 0x17242e383130882 0x1ae41ed85af0a56)) (q (w 0x1aec1d386a50d16 0x1abc2c786a70d26 0xf743fc86b50d6e 0x25ac3fe85610c6e) (w 0x213c4b087bf0506 0xb0402e87f70bf6 0x1fec15f87550dce 0x17cc15e87ab0586))) (q (q (w 0xece349868a8627 0xc4e3f082150625 0x148a1edc28110a5 0xf042c645f389f6) (w 0x15242dd45fb879a 0x186e1af85228b77 0x21ac2c683d70fc1 0xbcc03e87f7042a)) (q (w 0xc4c38f875505e2 0x18de16185bc8627 0x2452345c23312ad 0xe7c1974693889a) (w 0xe7e0448964865f 0x60a0c0c02d0301 0xbc1a54183805a 0xd1e01783468697)))) (q (q (q (w 0x6721a4c02f0691 0xf40cd419d807a 0x3a601d80e88337 0x39a075c03b01d5) (w 0xec07240e78076 0x1a9601f886481cb 0x11a0acc08902b1 0xe402240478072)) (q (w 0x31601580c4808b 0xd821f1c08d07c5 0xec0524361807e 0x1ac6046894c814b) (w 0x10a35cc1d712ed 0x2141e840438042 0xcf6013833c87a3 0x61a1a7c037069d))) (q (q (w 0xcc06d4187806a 0x2ee01180ba81b7 0x53a0a8c08302a1 0x13ec434414f8106) (w 0x36601980d89053 0x23ba2f6c2830bd9 0x8d44a9483189fe 0x219601f894e909f)) (q (w 0x23aa434c01511d1 0x140c436486b802a 0x178e2f1800890db 0x142004c5e50011) (w 0x17f402845e58bfe 0x14630180508bfb 0x1a22ffc60b00d1 0x18a40b140698c1a))))) (q (q (q (q (w 0xfe633383f882c7 0x165a301c6950b2d 0x1a6c2cb460b8d32 0x165e34e85968c1b) (w 0x180a314c6830ce9 0x1acc32446038d76 0x58e35981628c93 0x182a333c6b30d2d)) (q (w 0x1aac317460b8d4e 0x1936355864c8c5f 0x17da318c6ad0c61 0x1a7c30a45f78d3e) (w 0x178e34f85e28c2b 0x17fa2f2c68f0bc9 0x19ec03445ff8d1e 0x2632a800880d3))) (q (q (w 0x72028c65500a1 0x1d400e403b8076 0xe601c801c80eb 0x7201ec03d0039) (w 0x1c400e403f807e 0x1ce039801c80e3 0x7232ac7070039 0x1c3c00e46758e4e)) (q (w 0x1a0e397801c8cf7 0x72347c70b0039 0x1c6c00e46958e26 0x1a6639c801c8d2f) (w 0x7234dc72b0039 0x1c7c00e469d8e6a 0x76391801c8d3f 0x1f2008c01100f9)))) (q (q (q (w 0x5403e40138026 0x1f6361807c802b 0xc604080310085 0x112021c029008d) (w 0xb435c40458052 0xe60148038808f 0x1f232ac6cb0ca9 0xbbc459407d8d96)) (q (w 0x19d637786748d4f 0x1a0a33dc6d30cf5 0x1b3c34746838dee 0x1a5636b86948d1f) (w 0x1a6234bc6e30d2d 0x1bcc34d46998e06 0x1a7637f869c8d37 0x7234fc6e70d3d))) (q (q (w 0x13f4434401d8dd6 0x1ab627e886a8d57 0x76e29a81db0a75 0x97c12e81df0301) (w 0x10a6214826c83bf 0x1ace01f803d0a45 0x1ae6015802f0839 0x1aee33a847d0d35)) (q (w 0x1b0e34d84490039 0x1b2e22484530efd 0x9da0eac1d50a6d 0x8c442c46ef81c2) (w 0x5c41c7853a8dff 0x11343c147078036 0x1f0a365c6cb1002 0x146a385c78101a2)))))))) (q (q (q (q (q (q (q (w 0x114c3bd470f89fa 0x51407347138fce 0xffc28085a48e37 0x134c03c84ce8e3f) (w 0x140c11785a4899f 0xb4015825e89a7 0x1c9e17085ca8e47 0x3aa395c53f1049)) (q (w 0xec21d40eb828a 0x76c0e3472f807e 0x262429a47358a76 0x7144c485368e73) (w 0x7fc101817490b3 0x21ae29f87c890d3 0x22ce3c782850ee5 0x972474c0d10861))) (q (q (w 0x23ae2d580c3059e 0x1e5a1b3c3670b11 0x23be2d7879b0892 0xdba4a6c1c51099) (w 0x9a24a7c3c10792 0x125c40949538442 0x1ffa4b0c81b1012 0x20024b2c49b093e)) (q (w 0x25844b2880b094a 0x2324242884a92c3 0x1e5423d879892d7 0x1eb24b8c79b12df) (w 0x197a4bbc7af092e 0xdc1d8834f0012 0x53c2f286268013 0x185630a86088763)))) (q (q (q (w 0x16e42de82d50a9d 0x189e23d881a85ab 0x19d24c3c0b70ee5 0x1d7400a80110026) (w 0x21404184de8ebb 0x26562a485b89327 0x199a16ac2d50f3d 0x1b4c16a499789e2)) (q (w 0xb5627885a70e82 0x31c28d85a104ed 0x10b43ce827f069a 0x1e3c22488ef0ce2) (w 0x1c9c2e382dd0ab2 0x18a430186a10b96 0xfbc33386bd0c1a 0x212a477c7a30436))) (q (q (w 0x1e624ccc2e505c6 0x25843cd82d511de 0x25c43d087970f1a 0x23be1df83e285ab) (w 0x9aa4b8c3cb06c1 0x19bc350499b85c2 0xf340a284d48cdf 0x2676494887f11a2)) (q (w 0x212a4a7c045129d 0x13524cfc7630e5a 0x24a443f8145129e 0x1d043c9879d08ae) (w 0xfdc2f142d585aa 0xfac1f685da87ef 0x12242428848929f 0x1e6c16a896e9343))))) (q (q (q (q (w 0x198e33183d085ab 0x155230ec1ed0c39 0xff449f896f8e82 0x157a4d1c7950b4e) (w 0x4401e49a58d22 0x4ec18d49a7802a 0xb544d187a09353 0xab405c82469347)) (q (w 0x15243cf49ab8436 0x26be1f3842c935b 0x14da4b7c6d312dd 0x20120ddc5030376) (w 0x268431149b189e2 0x261430a80d88c47 0x268441a461584d6 0x128c25082e31367))) (q (q (w 0x1a8444385c70b92 0x26b24dac44f0b5e 0xaa42df89b30ab6 0x188c0a780b7048e) (w 0x172c17282e312d6 0x1a0435088870436 0x26d446389ab0d52 0x113c2d786a302f6)) (q (w 0x53e39f86d10e1a 0x20d407c81ed0539 0x12842e289a108e6 0x166c0a784950946) (w 0x86c0bd89b512de 0x192438686d10e7e 0x53e22785af0d46 0x231c0a789870491)))) (q (q (q (w 0x86c22785af0d46 0x7b60f6884a829f 0x188e0cb835f134d 0x53c4b5c2870ee5) (w 0x8d411b8698829f 0x261e1f3880892df 0x268c16a814f0f45 0x172c06388a4829f)) (q (w 0xb5631f86bd04d6 0x36a0e3c16b038d 0xfb42ef40db812a 0x53c3d048a587d6) (w 0x127c4d7414f8f36 0x178627a85e09343 0x1e324d1c4f10f69 0x121c3cd414f829e))) (q (q (w 0x22c625488b09357 0x17e2294c5290369 0x1c1fc49ad8a8e 0x36c4c540078006) (w 0x21240e7829b01f6 0x20d430c861f0c2e 0x128424f84dd0bfe 0xb8c17082e50436)) (q (w 0x8402780f281b7 0x149c0da44dd8046 0x122c1d884de8a4f 0x212441a84a1075a) (w 0xa6c0bc81b48763 0x187c317854101f6 0x36c2f285f90b8e 0x91c24581d3015e)))))) (q (q (q (q (q (w 0x230c24685b5127a 0x22ac4638649110e 0x16bc35186a10d52 0x86c157877308a6) (w 0x1b4439f82e305ca 0x53c232896b0e1a 0xb8e2f686d881b7 0x7b22ffc4531209)) (q (w 0x24f414b85c903a6 0x1a844638649110e 0x136c2d7821b0d46 0x1cfc15785b50916) (w 0x128c246870d0da2 0x24430e41ed8942 0x91c14c82970b92 0x1abc31c8647110e))) (q (q (w 0x128c25081ed0d6a 0x1c3439f821b055e 0x1940da41ed891a 0x18cc30f80fb0c7a) (w 0x24424586010bca 0xa6414b81cb02ba 0x22ac324893d048e 0x172c35f86bd0c72)) (q (w 0x86c157848d03da 0x19ea0f6c6d10e7e 0x25ac0f644db8026 0x36e232814f01b6) (w 0x7b624985e50ced 0x3d206dc0db0f35 0x1e8a095c1310256 0x121c48c40db81b6)))) (q (q (q (w 0xa6423485ca8927 0x1a8c3508649110e 0x1e6c23e879888d3 0x202206dc0db029e) (w 0x4c34a414f8892 0x185e3a28011002a 0x1ec230cc39d07c5 0x151c2da4677890e)) (q (w 0x2466110899a8db3 0xac42da81cf052d 0x36e06d878c9317 0x264a156c2ad12fd) (w 0x18724bfc6a90d02 0xa6414b80b3025e 0xab2097c21b048e 0x25fc2d742ad8436))) (q (q (w 0x25fe0cc851c8c3b 0x1c3a4cdc14108ed 0x140c2d249b586ba 0xb8442949b7846a) (w 0x102c11b85a49373 0x26f62ff87729377 0x199a4cdc99b08e1 0xf9c21549bf914a)) (q (w 0x16d424589ac9383 0x10aa4d6c2af091a 0xff44b049c387e2 0x58429349c587f6) (w 0xfec22b841a82c3 0x17de2fb85fc8a4f 0x105a41cc4591071 0x57c0da49c7816e))))) (q (q (q (q (w 0x27262cd843682bf 0x107a4e5c4f10c05 0x23427649cd87f6 0x109437349cf8112) (w 0x182a4e8c02b005e 0x180a305c6bf09e2 0x183c25649d38bc2 0x183e4e98834895b)) (q (w 0x3ca4e9c3e70f29 0x245c2d749d5816e 0x72c0da49d7885a 0x11144d741cb82ba) (w 0x2414439824693b3 0x13b2439c451016e 0xf6445c49db87be 0xac01784249173))) (q (q (w 0x27762b0851c884b 0x277e00980150075 0x1cd2293c3450a4d 0x87c12347358b42) (w 0x7bc13640af815e 0x4f407249e184d6 0x13d410e866693c7 0x1b6615a86d893cb)) (q (w 0x211249dc4fb1275 0x4434d484582f2 0xcf234dc7610026 0x7641534395872a) (w 0x127447449e78542 0xf84276449d8896 0xf9c22389c693d3 0xb5c16c805c938f)))) (q (q (q (w 0x16402b855685af 0x273622a89cc85b3 0x2c16882c30479 0xf1423b423d801a) (w 0xcec19c884693d7 0x27b617a85d4908f 0x1f24f7c215035d 0x174c26684cb05fa)) (q (w 0x27be4f786d293e3 0xdc24f9c4510d9d 0x27ba4fac6f307c2 0x22b24f7c029005a) (w 0x16041b549f785f6 0x27e637b88d106b2 0x1b9a4fdc56111a1 0x110421089f393e6))) (q (q (w 0x168c2ce802f0056 0x27f6146867a8843 0x2c4f785bd047a 0x8f62ce800f001a) (w 0x105a4ffc4150491 0x5e44a786030a16 0x1b6405b85f90492 0x2c14786950d1e)) (q (w 0x1b04007800d003e 0x2d4247827f0d92 0x1b4c14786950d1e 0x1a8444588ab118e) (w 0x8f434e85af0d46 0x168c2ce893f0dce 0x3c006800b042e 0x8f621089ef04fe))))))) (q (q (q (q (q (q (w 0x2c243893f0d3d 0x14da210c00f001a 0x26142e446d38386 0xbdc13d4a0185ce) (w 0xabc3724a03831a 0x63c1048206940b 0x281e1438872840f 0xa7a4c0c2e51301)) (q (w 0x1c8c36b4a09857a 0x1c8e11e827f0506 0xac01682d104c1 0x180c3504a0b847a) (w 0x283e14286ce941b 0x1752508c2ff0ba9 0x15a43414a13897e 0x2856007800d0016))) (q (q (w 0xae62f2864b0571 0x174250bc84104d9 0x148437b4a19942a 0x165c3228269030a) (w 0x131c375867507de 0xbfc03e84cb0792 0x16942e984ef05fa 0x282c34a8219047a)) (q (w 0x247c006800b001e 0x191636d8a19142a 0x1bde068892b1229 0x1f425e86c30d1e) (w 0x174c16e82fd05fe 0x1a5410c864507ca 0x1254007800d1416 0x28644f886eb0016)))) (q (q (q (w 0x1bca322c6db142a 0x131c25e867508f6 0x1b9c17e82ff00fa 0x2c32285a70ba6) (w 0x285450c800f001a 0x16a414186948c8b 0x1c8c007800d0016 0x174a322c6db0c8a)) (q (w 0x12f435d46c3942a 0x2c007800d098e 0x1b0c17e82ff00fa 0x2c50c86450d3a) (w 0x250a03ec00f001a 0x9a424585f903d2 0x262c14b8983116e 0x19244438841091a))) (q (q (w 0x16bc35186a11156 0x9fc154868f08a6 0x2c016825f04c2 0xac007800d003e) (w 0x88411e86c90d82 0x121c37341e985c2 0x1b7c36d81e90b56 0x11ca0f4c07d0e06)) (q (w 0x1c9c14c849501f2 0x88435788870c8e 0x72a322c59b05c2 0x91414b85c9130a) (w 0x231c32488871082 0x16bc31786a30d42 0x1104141863d135a 0x1914243869f0d72))))) (q (q (q (q (w 0x884364801f0b36 0x1bcc23e8675055e 0x2c007800d05c2 0x10841fe869e8c8b) (w 0x3c006800b090e 0x1ae614086ce8843 0x11f433a86450841 0x2c37981e90d2a)) (q (w 0x1b7c36d800f001a 0x7b20f4c07d0e06 0x11a4156839b025e 0x262c2e48727116e) (w 0x22ac4638649110e 0x1b942d786a30d42 0x88436486c1003e 0x1072097c2af05c2))) (q (q (w 0x104c34f84250b36 0xac007800d0016 0x17e2209c441005e 0x4cc4a1839b022a) (w 0x261414c898b0b6a 0x172439388b704d6 0x221c42086470d6a 0x104c12386350c72)) (q (w 0x7c15786b9025e 0xb8411086c90d82 0x27ca08ac4d90e06 0xa3c33d412f8b56) (w 0x4bc210c25f0827 0x3c006800b005a 0x1082097c23d0056 0x3c006800b005a)))) (q (q (q (w 0x57a210c23d0056 0x17e20afc2970c7a 0x1b9c0af82b3091e 0x250c31984210b56) (w 0x9a44c2813300d2 0x172439388b704d6 0x192444388411316 0x16bc35186a11156)) (q (w 0x1b24360801f025e 0x1c0c50782e10442 0x1b6c03e81150dae 0x108a08ac6df03d2) (w 0x1a844438727138a 0x169c50586950bfe 0xac007800d0016 0x4be38184d9005e))) (q (q (w 0x26fa0afc5a91415 0x261406488350bc2 0x9ac134815b0266 0x92439385c9116e) (w 0x1a8446388871082 0x1b0400f89050d46 0xa1417082210d92 0x1b9c00fc0b708a2)) (q (w 0x3c0af86950b4e 0x1c0a0adc00d0016 0x340058695003e 0x3c34e815f001e) (w 0x1a4a00fc00b001a 0x9ac25286430c52 0xf941fe80d10cea 0x274422a893f0dd6)))))) (q (q (q (q (q (w 0x7c34f812f0de6 0xb84110828502b6 0x34005869d0e06 0x11142d7401f801e) (w 0x45400f86ce825f 0x7e36d807d0dbe 0x92203ec3fd0845 0x143c12441158a0e)) (q (w 0x165c33685ef082e 0x27e434b415b8c1a 0xa4007800d0016 0x56c1f3801d005e) (w 0x16642a486fb09e2 0x3400585bd0b7e 0x1b9c05b8451001e 0x1a74161868f11ea))) (q (q (w 0x7c007800d0016 0x57e36d82830432 0x16bc2ff844113e9 0xdc20f4c02f0052) (w 0xbc01483e108b2 0x1a7c22b841c8567 0x1bcc35d84870806 0x9b4068801d0566)) (q (w 0x1a3c0f486a11082 0xb410a81a9030a 0xa4007800d0016 0xa0c10c802f0056) (w 0x9b40c288928053 0x16bc48b842e805f 0x1b6c01486e283d3 0x4cc2e5402982be)))) (q (q (q (w 0x250a099c2e904d6 0xa433d415f8ab6 0xa6007800d0016 0x1b5c15e841304b1) (w 0x34005802d0052 0x7c11e802b001e 0xa624b8692803f 0x1482015c1c3054d)) (q (w 0xb74456402d831e 0xace25e85d0847b 0xba611283ed0ccd 0x14d21f6c2fb0ba5) (w 0x10ba209c471079a 0x125c216441d87ce 0x12942e5442187de 0x11a618285d2884b))) (q (q (w 0x27f2287c3d90b09 0x7c007800d0016 0x1604274400b93de 0x3e09e8110801b) (w 0x1b4a00fc13d01cd 0x3c231cc4fb0aee 0xa3413d40f181a2 0x5e410e824884f7)) (q (w 0xa34177868a8c87 0x10bc1db842c8c8b 0x191e1f0836a876f 0xcee19d83391089) (w 0x23da345c22d061d 0x171a32ac00b0caa 0xe9c1a34695894a 0x153e005854e8d3b))))) (q (q (q (q (w 0x155202ec00b00b9 0x2c16945558016 0x1a7e00588f685a7 0x49a2a8c00b0aa1) (w 0x2c4c441278016 0x1aee005884c8d73 0xfa359c00b0d65 0x2c397403f8016)) (q (w 0xf6005803c8d83 0xea03ac00b00e9 0x2c038403b8016 0x1b0e005873880e3) (w 0x2532039c00b00e5 0x2c42c46c98016 0x1b4e00589a68d9f 0x277a311c00b0c45))) (q (q (w 0x2c16b46d78016 0xb5e19189c28017 0x28612f80a1024d 0x4c00a80110d1d) (w 0x29c38d468f8e7a 0xff44f588f8814f 0xba411185e28db7 0x98c2ce82588dbf)) (q (w 0x1cd4199851a84b3 0x13ec11786b3045a 0x8542c742638462 0x15f417e85d28dc7) (w 0xbac32685f88dcf 0x1472375c2af056a 0x116c27146f3831e 0x47408846fb87c2)))) (q (q (q (w 0xfd61fa83f6823b 0xd3a1fbc5090ccd 0x127c2e3842b0772 0xb14163805c8e07) (w 0x1c6e0e28538858f 0x10a2391c0190189 0x8542c344298b2a 0x1cd6481873c8e5f)) (q (w 0x125424f84e50ec1 0x1d0239cc08d0112 0x1d24442827d0322 0x172c16e873d11d2) (w 0x221c1d78431018e 0xcb439a85af0d42 0x21c1b78371069a 0x1d4439c8765011a))) (q (q (w 0x1ce60c2851e86e3 0x66a1b8c93106e1 0xcc41a3484592ea 0xcc61988348868f) (w 0x11fc3b084b30eb9 0x1b4035806f090e 0x213627d87648967 0x167c211841b0c76)) (q (w 0x238c2e3463b8b32 0x241c046808b093e 0x1a1444385130a7a 0x240c2d786a30d42) (w 0x1cf442685e90eca 0x116c22b87610eb2 0xd1c19b84ef0882 0x241a19bc0550c76))))))))) (q (q (q (q (q (q (q (q (w 0xdba1b8c33706e2 0x21c1b88759124e 0x15431d8347011a 0x2dc46e4337866e) (w 0x49a1a3c28710e6 0x16321b8c25f0136 0x21c3a8836b0a2a 0xcdc198808d0116)) (q (w 0x244a02ac76500aa 0x15241484331910e 0x3da148c85d139e 0x177c08b85f50062) (w 0x93432183390676 0x1cf406580b7082e 0x1104382807f0d8e 0x1a8c463888b07ce))) (q (q (w 0x16f415486a91186 0x11041d7842d0522 0x2242748495139e 0x11042d783e7011a) (w 0x110444d407f939e 0x45e22d875081ef 0x273c07b807f0eaa 0x1fc168874480ff)) (q (w 0x273c48082910b7a 0xe34238407f90e2 0x22447f84e481ef 0x1d72126c759011a) (w 0x1bc12684af08fe 0x1fc3b6806d00d6 0x102c42a424d8eb2 0xebc44388b08523)))) (q (q (q (w 0x13be1468956866f 0x16bc07785dd082d 0x103c046808708be 0xf9c39e8447084e) (w 0x17ac216842b069a 0x111c35f866b0ce6 0x12544e783e70e7a 0x934046808909d2)) (q (w 0x224274849511b6 0x1db2077c08d0116 0x3bc3b8807f0966 0x1fe046808909d2) (w 0x3be2e581310859 0x1fc3aa8117139d 0x45e22189a080ff 0x4c603f84870ec1))) (q (q (w 0x912126c21907b5 0x8ac34543db8c6a 0x1db2221c06d00d6 0x2482098c6690262) (w 0x98c2d2444780fe 0x16ac02a87650ac2 0x1d8423e875d07fa 0x1bc334876d00fe)) (q (w 0x4c43aa806b00da 0x19f422185a48967 0x1da431e82a90e82 0x170c02a80890966) (w 0x1d741fe88ab0b56 0x1db403f876108fa 0x1ac036806f0cd2 0x248a044c1310eaa))))) (q (q (q (q (w 0x1d92098c08b010e 0x22435185af0e6a 0x17fc39e4089888e 0x22430b807f0ec2) (w 0x1fe037806d00d6 0xd642b085e906dd 0x21d4068875911a2 0x5dc48681a9030a)) (q (w 0x154046808b010e 0x1d0403f86a11082 0x4c43a487510eca 0x21fc3ac40558e7a) (w 0xa7a046c0c701a2 0x6a40c180470472 0xb7417081850e9a 0x1d54046826b04da))) (q (q (w 0x154122891d0552 0x1d2439e89030432 0x4c43a087650ea2 0x1a8c35088c71082) (w 0x1bc044861700fe 0x21c036806b00a6 0x9b2029c5b70116 0x14c3b240558432)) (q (w 0x1ae17a85d280a7 0x62413a406d8ac6 0x1fe0e2853680df 0x16d2043c1670301) (w 0xb741354089855e 0x2dc14082468117 0x10c443e88d4811b 0x8cc18282748263)))) (q (q (q (w 0x110e170895284d7 0x1fec4138117100d 0x12ce00986d2888f 0x1aca100c0530401) (w 0x14c00880150026 0x7e051801e8b6f 0x1a0a2eec8bd0b6d 0x14c0098011002a)) (q (w 0x17d605189e28bd3 0x5820e3c1fb038d 0xc941ca4161839e 0xc961468a02839f) (w 0x1c6a1cac5730be5 0x16ac37f45f38a06 0x18d62b686f28c2f 0x267a004c3270011))) (q (q (w 0x168438343278dea 0x19ae2e180da8c77 0xd1a19dc0250675 0xadc375434788a2) (w 0x1a2e2c986de8d07 0x19aa359c2370ddd 0x158c402466b847e 0x14c25946c78a7e)) (q (w 0x1b4e07184388967 0x1a9236fc2030965 0xe8c1a446eb8286 0x27221a4c36d06de) (w 0x15e42e8436d86aa 0x16640e186ba8af3 0x9d235dc0530b3a 0x11fc40546ef831a)))))) (q (q (q (q (q (w 0x1b5a249c4930fea 0x174236bc0530022 0x1bfe02985d50dd6 0x11c2382c0a3021d) (w 0x8843d247078b36 0x554274471b8f4e 0x1cf610685868e6b 0x173a3a0c3c90401)) (q (w 0x23b22e7c6670d7a 0x1ae42c54745831a 0x138602984e102ae 0x9c6170822104e1) (w 0x1c21dec3bd0c31 0xb4c2df40df81be 0x1866029858507be 0x17ea3a4c4530ee9))) (q (q (w 0xa143d2474d842a 0x1d561e1851a8ea3 0x722382c13d0e09 0xe3a1c4c01b0712) (w 0x263a3acc3c30666 0x26c0724761828e 0x147c375851c81cb 0x136a375c05304f2)) (q (w 0x14da26dc053002a 0xb1a3b2c0530a9e 0xe9c21142c780a6 0x174c36f827c8ed3) (w 0x4c01f85208edb 0x14c2598011002a 0x21361ab85208ee3 0x283409748558ad6)))) (q (q (q (w 0x14c2a7485987ce 0x176029805c8a9f 0x10a352c0530d49 0x14c022404380a6) (w 0x15560298554808b 0x1a7a169c05305a5 0x14c2a8469f80a6 0x1ab602986ac8aa3)) (q (w 0x1ae242ec0531281 0x14c43246b980a6 0x56029801490cb 0x4a008c0530021) (w 0x14c361401380a6 0x1b2602986c88d87 0x188a367c0530d9d 0x14c005462380a6))) (q (q (w 0x172445b88fa8017 0x21c6142877e80a7 0x1e5c0c482ef04e9 0x10041ff801d0b46) (w 0x1f02439c27f07f6 0x21c61fd887310e2 0x15ec2ec83c90a45 0x228436548738b3e)) (q (w 0x21a436b8145026e 0x11041fd85a30b3e 0xa9c090800e90d3 0x16bc4348167053e) (w 0x21c41fe85a3109e 0x65c28e83cb06c2 0x74401890f0b3e 0x21941fd840107fe))))) (q (q (q (q (w 0x167c0cb890f0a3a 0x200c20083ff003a 0xbcc352400f87f6 0x200c2cf851d0a3e) (w 0x62c3cb486587f6 0x200c20083ff003a 0x180c1ed486987f6 0xa7c3d682a90432)) (q (w 0xf6e0bb816702fa 0x13c431e853f10cd 0xb2c2a885b890cf 0x166c1548867100e) (w 0x1b2a43ac3fb0ab2 0x4d402e83dd09ca 0x21d4150876101fe 0xf6c0ba81b10372))) (q (q (w 0x1584009880509e2 0xf2c1b087970c6a 0x21a428e851f10ca 0x3c3e085af0882) (w 0x168c1f2859f1006 0xfec20083ff003a 0x18dc403400f90e2 0x166c296853f026b)) (q (w 0x71440284f10362 0xfec20083ff003a 0x156428e88028373 0x1a8c344859f0372) (w 0xffc00e816b001e 0x4a0dcc3fb0802 0x200409f83070566 0xaa423e82a5053e)))) (q (q (q (w 0x215c1c742b38c7a 0x201429b854b10da 0x1ffc2d1859f0566 0x16d4184897a8567) (w 0x15bc2b886c70026 0x741fe85a30566 0x22ac1fd840107fe 0x4d40dc800f0d46)) (q (w 0x200a09ac3fb0b36 0x201429e85370ac2 0x1f8a159c63d0b6a 0x27141fd84e708b6) (w 0xb7408e85cb092a 0xaa4152829f027e 0x167c34f88070566 0x1a8c45584010b46))) (q (q (w 0x6e400786a1110e 0xfec09a880907fa 0xb2c164805c801f 0xb0415f805c823b) (w 0x6e60e08012826b 0x167c434888d1005 0xbfc50941c187f6 0x884305883a8567)) (q (w 0x202400787d307ca 0x158440285590382 0x200c2cf88690a3a 0xbe4476400f87f6) (w 0x15ac00985a30f2e 0x20c42cf88690a3a 0x10041ff801d1006 0x3e1fd800f0f82))))))) (q (q (q (q (q (q (w 0x70628e89710a3d 0x96a005c5530015 0x2c2dc42bf82fa 0x71a005c8f50b4e) (w 0x167c29d81db83b6 0xb3c166805c8583 0xb2e22889048593 0x174a166c19104f1)) (q (w 0x15740af43cb85fe 0xf6e18285d882bf 0x1772272c3bf06c1 0x602305c51d0332) (w 0x49e09380c500ae 0x1b1e27f84fd0075 0x56242bc04506dd 0xe8c19a4865859e))) (q (q (w 0x10fa1bdc37b079e 0x72434c1990c46 0x7600a80110026 0xd741af8011007d) (w 0x8ac145895690e3 0x21f62b485d690eb 0x22162b5856d0dad 0x224e2bb85750dad)) (q (w 0x9e244dc01310e1 0x8ac14482f70dae 0x1a62450c2f90402 0x13ba34cc011002a) (w 0x38436348b18dd6 0xb4c2df48db90fe 0x64414688b091bb 0x23de17782a091c7)))) (q (q (q (w 0x226a47dc35d0a45 0x226e1af82f905ee 0x23fe07182f904f9 0x2132480c4510ef5) (w 0xd4c415484d8af6 0x241e2b885d29207 0xa9c3b081d90391 0x19520ecc1410466)) (q (w 0x148232ac237046a 0x5fc12c490d86b2 0x16642d0825e84b3 0x247e2b985d89227) (w 0xcfc1b5839d0669 0x1b6c19784769243 0x4c34c46db87fa 0x3de20480f68d33))) (q (q (w 0x248e02c805b05b5 0x249e0a1813d054d 0x16920a7c14f1035 0x127c401492b89fe) (w 0x127c40c4931902a 0x96a49fc827100e 0x5b42d249418b56 0x86c46f416d8a46)) (q (w 0x253608f810e91bf 0x25c610281fd0a6d 0xc1e18383090025 0x1e2a4bdc1bf02e9) (w 0x2744a6498988a6 0x262e27887da929b 0x98226ec4dd0d99 0x112440346cd858e))))) (q (q (q (q (w 0x1ec187498f9032 0x267e164825c861f 0x268622884450efd 0x1f4c4d3c0d10ef1) (w 0xc3e03c830e935b 0x1b0611782310d81 0x26fe3fd83e7100d 0xc6a366c22d0d99)) (q (w 0xb843e549c3873e 0x5044a649c98fba 0x1c6e4a4871a939f 0x42402e81bb00e1) (w 0xabc14d41bb8202 0x27460aa89e89293 0x1ec24efc3c7065d 0x5fc4a049e38112))) (q (q (w 0x426084807093d7 0x27be3ec87270f8d 0x27c614182870eed 0x27ce29a81ff0a71) (w 0x205212fc28f04bd 0x26c01d49f5890e 0x200424387f093f3 0x220644086d493fb)) (q (w 0x6d2501c10100b9 0x6d614d829903d6 0x1e1214cc9a112c5 0x3ea4b1c803122a) (w 0x127c3e949a1825a 0xf413d4a0b8fae 0xe2c2094a0d8076 0x261e4c387fc8827)))) (q (q (q (w 0x1f743eb84870fa1 0x28e051803a941f 0x284e3bd844d0fc5 0x207a32ac6550b49) (w 0x27f440349f593ea 0x28660cc8274942b 0x1fe24bdc97b0025 0x6540094a1b890e)) (q (w 0x65611c84ff12f6 0x28761e483cd0a45 0x25a250fc84100a9 0x27cc00a49698472) (w 0x27ce204899b0826 0x28861e083cd0b15 0x152511c5ad0b49 0x14fc3ed4a2581a2))) (q (q (w 0x28a62788822944f 0x205a515c20d0635 0x121c3df4a1b9436 0x8ac2d24a2d8f8a) (w 0xa8e09a82a2945f 0x722518c337064d 0x22d645a82a503fa 0x28ce3f0844f0fcd)) (q (w 0x1aea515c2f11455 0x25c44be46bb8ace 0x4141c0805c92fb 0x28d6204847308e2) (w 0x1f9a51bc4c710bd 0x28ee3f08a39890e 0x4d447bc23311ed 0xabc10d8296947b)))))) (q (q (q (q (q (w 0x29064508276947f 0x138a480c9010fc1 0x16fa521c3e108b2 0x75c0434a458586) (w 0x291e06d87d6810f 0x532524c4530e75 0x2124332883507a2 0x8e4364405180a2)) (q (w 0x5fc0f2414d8a06 0x7961628211037a 0xf462a382b10b69 0xb140bf822d04b5) (w 0x15340f246658b56 0xa3c164831683cb 0x90c20b46c9842a 0x1be11a806e8487))) (q (q (w 0x292e3eb821b0f61 0x1ace03786b31419 0x5fc0d24a0d851a 0x5c06241a5851e) (w 0x1a6e00a869a949b 0x1f2527c3e70f7d 0x154442e81210db6 0x169c47a89950b72)) (q (w 0x8342b384e08db7 0x217610d860289c3 0x26a20fec1fd0541 0x8e415248f5828e) (w 0x29460ab80cc9353 0xb0c17889c30541 0x1b064b386c094a7 0x259e091812504b9)))) (q (q (q (w 0x23920bac1c502e9 0x114c3c448e58506 0x1d243d84a559032 0x114c22887f48e93) (w 0x130e26185d094af 0x27ce280838d13e5 0x13a226dc01109b5 0x286c4114a5982ae)) (q (w 0x23e44a6807c9047 0x15c417e85d680fb 0x286e1078314929b 0x1724cfc28f133d) (w 0xf1c1c84a5b8242 0x274e4e9879694bb 0x1e5a52fc6290c19 0x47c0624a61822e))) (q (q (w 0x43c239409d813a 0x543838a5d00b2 0xbfc062c59b0022 0x242a087ca370baa) (w 0x258c3e3411f87e6 0x24604881b48e0f 0xe22053c433014d 0x140c367438980f6)) (q (w 0x188e0cc86228867 0x2522367c4ff1221 0x83c0d2490b8436 0x1b062d186c0834b) (w 0x762488c23912f5 0x13fc0b641d980ee 0x19562d3865482db 0x294a45ac22d1169))))) (q (q (q (q (w 0x112438142098412 0x1464c980508e07 0x15020ecc14703b1 0xf7446c45418aba) (w 0x54009869691b3 0xbf448346978022 0x1e2c48a87cc9293 0x1634358858692c7)) (q (w 0x241e18589068d63 0x7224bdc0b70f15 0xe9c1a549e793ce 0x8cc18086ee8697) (w 0x294e10581ac8ddf 0x29762da853f1045 0x1ed2531c0e30dad 0x7f41524a658a7e))) (q (q (w 0x82c0c681ac83fb 0xa06140891c94cf 0x8643db87cb0f12 0x1aea534c7b70f96) (w 0xec21f46bb85e2 0x1d9c4254a6b807e 0x2323b3c6f90e62 0x293c3e0408d8432)) (q (w 0x293e02181ae9097 0x6fc0db8a3500e5 0x7840c141bf8522 0x1d561e387548523) (w 0x1b7e28f86df0a35 0x28d60fd81ff0a39 0x29ae00a801314d5 0xf601e803f0a3d)))) (q (q (q (w 0x1b7c10086a50a39 0xf1c1e186ce8d4b 0x29be0b5851c94db 0x1ee43e6824d0f15) (w 0xf3428d424d9012 0x7d428e4a718792 0x279c15341f583f2 0x20c6418801283f3)) (q (w 0x1dc038823b03f1 0x29ce2b4877093cf 0x1b7a093c12703bd 0x1bca53ac7550666) (w 0x269c3dd45778aee 0x13f42d246f38fa6 0x29de27e8360934f 0x1b3416281d70549))) (q (q (w 0x16438242c5845a 0x1b36238839108e6 0x1f5a53cc5a70c6d 0x29dc29049e393c6) (w 0x1e4c2be818f0a3a 0x15a426484c70ee2 0x1f6062807c94ef 0x3162b48a770ba1)) (q (w 0x130a2dbc2ff0b6d 0x1622062c0c50ad2 0x130e10881af03c2 0x6ba062c0c50fd1) (w 0xa6a0bfc21102fe 0x1ae40dd42119342 0x11c423983850202 0xd4c19a40f781ee)))))))) (q (q (q (q (q (q (q (w 0x27c43a887748377 0x1f2c1438a248537 0x1d4640387890f6e 0x9f247cca0311f1) (w 0x64e1858193046a 0x25244d0ca730bd1 0x2534263c4c9098e 0x280e26389ec8993)) (q (w 0x1f2426c1911099 0xff423985d5027e 0x132450185d10ade 0x84c2ab407d898e) (w 0xcbc1eb88c50b0a 0x1f41a2847113be 0x131c06286db07fa 0x3163b885e880fb))) (q (q (w 0x31209fc0f50e75 0x158c07b84c9107e 0x1f61fe807d098e 0xb240f1812505b5) (w 0x3de18b831d026a 0x35a092c4fb0aed 0x1f43fb42db8066 0x10e41ac846280fb)) (q (w 0x176c06983b6865f 0x107439043b79286 0x216220ec0370066 0x75c0e445d58432) (w 0x155408785d083af 0x43e26484c713da 0x1b6e2cc84ff03bd 0x178c1db80d313c1)))) (q (q (q (w 0x17521dbc5fd0bf2 0x1dc627885d58506 0x1f241fc4c71265 0x1f641f810f13ea) (w 0x131c03e85630bb1 0x17660b5819a821f 0x247c2b984fb0b6d 0x16de03e84c9098e)) (q (w 0x16dc08782ff0bd1 0x131c2bc410f8992 0x29aa03ec07d021e 0x62c446410f8022) (w 0x1df42278782898f 0xccc1b0457994ae 0x1f415985e88b6f 0x1f651b883f0992))) (q (q (w 0x7562a681d50b0d 0x16ba264c1b30a5d 0x61429045e9850a 0xa61f78028907f) (w 0x14ea446c07d0fa9 0x168431d85370742 0x96402e463b82e2 0xf4c1b542598592)) (q (w 0x63c52949df86ae 0xb2450d805c9407 0xfa41f387fe944b 0x245e48b89d8946f) (w 0x135a0d2c1a500b9 0x1622268c4d100fa 0xf744ef856b074e 0x35c002834e89af))))) (q (q (q (q (w 0x197c1f389af0856 0x51426840058bce 0x1e9c302877881af 0x1f7c3e987bb0fae) (w 0x13e627c8666869f 0x204440c847b0ff5 0x27ac02e44938926 0x7d60fa88e68bcf)) (q (w 0x1ffa302ca3712b9 0x14fc407465f8e16 0x1cac413470b9022 0x254c4d6826e8e57) (w 0x21ae43587ca84df 0x18163028a370fe1 0x1fd2473c98700fa 0x1f2a4a9c80107ce))) (q (q (w 0x26c093495d945a 0xd6c387412783be 0x201c23e87fe83bf 0x8bc495435b9002) (w 0x1f3403e87c29257 0x1dba4c3c49f092e 0x19924d7c75b00fa 0x3c20f4665851e)) (q (w 0x1654143824693d7 0x10d40a286de946f 0x1ff42438826886b 0x230622c88c094a7) (w 0x19ea48bc917025d 0x13dc333467b912a 0x6f43b244f787e2 0x12cc33d476580ae)))) (q (q (q (w 0x5400980110072 0x112c347467b84fe 0xdbc1f0869b003a 0x54008803f0072) (w 0x21dc34b84410026 0xe436b86970692 0x4c00a8011007e 0x169c20f403f8882)) (q (w 0x1b5e24a87268d1f 0x163a52bc21512b5 0xa3c34b83e10522 0x4401c81ad0352) (w 0x8542598013002a 0x3162ac80c48073 0x1a84443849b0b8e 0x268434c803f0b5e))) (q (q (w 0x17020d6c0390d36 0x100c08744b38a9e 0x171c24a849f003a 0x16bc35088870cea) (w 0x268434c81ad007e 0x4400980390d36 0x4633d80c5002a 0x36a009c6671121)) (q (w 0x4426d40159146 0x150c15a85b4803b 0xfe1d3841a8073 0x1f02062c44d0b5d) (w 0x172a087c7cd0d2a 0x1c520d6c5c703e6 0xd6019803500aa 0xc2c186884d0039)))))) (q (q (q (q (q (w 0x2294191841683e7 0x5940cd430b8bbe 0x66e2b488d082cb 0xc363e982210f81) (w 0x2492191c88f0e4d 0xb400e44db889a 0x132c26683590bbf 0x19ee27d86c28ceb)) (q (w 0x20a234bc4fb13b9 0x1b41e28a1d03b6 0x1b627d856b1272 0x13a427383e108bd) (w 0x15b42b5801c83b7 0x1a660c8869689cf 0x15842c683e10fdd 0x152c1ef85848d37))) (q (q (w 0x1a6e10a869a8d87 0x19ea426c1850d2d 0x1642a58589073a 0x165450b467b8ac2) (w 0x34406281e90d42 0x1e2c3658809050a 0x1a6c34c87cd11a2 0x146c1a68697030a)) (q (w 0x1a6e3f7856109f6 0x223e3e682850f15 0x22464cf856104c5 0xffc12f817d0079) (w 0x24962d585a30802 0x24942bb87691121 0x6aa3b4c4fb0b56 0xcd40dd85190086)))) (q (q (q (w 0x15dc2d183a104c6 0x10c44c426389f6 0x14661d3834100ba 0x6ec298c5310a35) (w 0x83c0d7804306a6 0xf428c826300ba 0x30c06084fb051e 0x1da4128822f0b46)) (q (w 0xc7c09c80f6841f 0x1d4039801c84c7 0x6ec1318a7480e7 0xb2402e817f0086) (w 0x168401e85a3051e 0x85416c8231045e 0x293a03ac69f041e 0xe840dd842304a2))) (q (q (w 0x16ac147821500ea 0x8bc2d0803d0b46 0x94428c40758462 0x1d41d382d904b2) (w 0x8c401e820f0d3e 0xf614785a1045e 0xa3c47582c90bcd 0x16ac1ff89a680eb)) (q (w 0x1c4039420f807a 0x21d2039c20f00e3 0x1004211420f9142 0x69a131c5ab0182) (w 0x14660c5817d042a 0xe9c131828f00e6 0x251a01ec03d00ea 0xcbc21f4073828e))))) (q (q (q (q (w 0x102c204807084c7 0x1026179801c865f 0x14c2205c2f3053d 0x14c627d83a10eb2) (w 0x15de14c83591201 0x2862cd85a30141 0x6022f3ca710dbd 0x68448941e183c2)) (q (w 0xd2429080450346 0x6404d84e70bce 0x240421b843b028a 0x26e22085770532) (w 0x51404d86c70bcd 0x15dc220843b086e 0x62c022409b8532 0x1c42cf83490a3e))) (q (q (w 0x240404d8407080a 0x26e22082990aee 0x68e2d580c3083d 0xd2621d8435086d) (w 0xd742bbc437096e 0xd041b4475989fa 0x22460e289a88ed3 0xa020acc96702b1)) (q (w 0xb0c14f42818432 0x2fe05f80709133 0xb32266c4cd0039 0xc0401548a19056) (w 0x22be14688ae8057 0x101e203840500e1 0xe3a492c3c30a75 0x251e29b853b0742)))) (q (q (q (w 0xa9230dc5750c35 0x159c00e4967845a 0x13fc0e045678aca 0x10c47841c18036) (w 0x147c1a987ee9343 0x10a4d3c19109fa 0x148444a820f06ae 0x232c43a8143110a)) (q (w 0x16224d4c1910516 0x299c0d383650522 0x148442a801d0416 0x60c0d549dd8322) (w 0x277427280430986 0x1b1c27f852101c2 0xb340a186eb110a 0xa340c1c19112ae))) (q (q (w 0x6ae4d3896f1352 0xd861b084e511a5 0x7211dc23b00e1 0xf3426844c3897e) (w 0x12f625e84c289cb 0x1c205ec0bd00e1 0x1342117c22f0462 0x1f43dc4231828e)) (q (w 0x130e3d68977093e 0x1e32363c4bd117d 0x14fc3cf488592d6 0x1b1e48386c6917f) (w 0x20fa01dc0dd0075 0x2ac03840dd869a 0x1e4410d878c8157 0x241e4a2866691a7))))))) (q (q (q (q (q (q (w 0x25be3e083ef0f85 0x217a4bbc18b10f5 0xb0428e485f8996 0x12e42e842c190da) (w 0x13f427f8070934f 0xdbe1eb836e93bb 0x261e3e289870f81 0x277250bc4e70a41)) (q (w 0x1a9232bc5a10cae 0xb3c18a49dd828e 0x179c1398868859f 0x21a644d82f90a3e) (w 0x157a527c35d0691 0x1772033c06500ce 0x8ea2afc01d0aea 0x111419b423b8472))) (q (q (w 0x19bc0974a6b87ce 0x1e12337c3e7088a 0x1c2539c8150bfe 0x206a4dbc9bb136e) (w 0x1c7c03849bb94a6 0xa3c16746178c2e 0x39e00b80e6859f 0x3a200bc0170221)) (q (w 0x6408840e98032 0x23e04780708033 0x1c2088c23700e1 0x2a403842378802) (w 0x27e04f80708153 0x1c2086c10d00e1 0x41c03840e181c2 0x3f607e8070820f)))) (q (q (q (w 0x1c2081c10300e1 0x8d408840718182 0x4461ff82368183 0xaa11bc9030181) (w 0x10143ac402b8466 0x100608389e687ff 0x4c2202c2211371 0x109c3834131893e)) (q (w 0x15de22c85768e0f 0x1d6627e84ff13f1 0x16742cc88e30fb1 0x2782481c7bb0f22) (w 0x188431289430d16 0x105c078833902a2 0x222c142844507ce 0x10542f0851281e3))) (q (q (w 0x1b940e880f10162 0x12a4255849f0a8e 0x21043518685122e 0x4bc35488c30d42) (w 0xa14248848f1092 0x1b743a58717088a 0x2c621389ad0ef2 0xb9c13781f10b91)) (q (w 0x221c42080b1106a 0x245c35084ab0952 0x26b43a58717025e 0x1f743bc8285084e) (w 0x3c614287788163 0x81400841518f76 0x55c1e688f50636 0x295c2c7855114b2))))) (q (q (q (q (w 0xc5a0f8c21507c2 0x2192137c2fb051a 0x235c1378679026e 0x1f7a137c21505f6) (w 0xce62508499111a 0x10560c8823704f9 0xd3a24cc88712a1 0x146c28e834d030a)) (q (w 0x12a62698070869f 0x26da269c14301cd 0xf14118451d89f6 0x16742cc88e28bc3) (w 0x18963dd87910c43 0xf840fa84e70bb9 0x177233cc59903eb 0x166437385690796))) (q (q (w 0x3c607885ae8bbb 0x17c42d58559069d 0x16643ee84870fa2 0x3c4350888704ca) (w 0x1f4c22485dd0fbe 0x24221a7c6250fae 0x169c3e889c1069a 0x1a8444383af069e)) (q (w 0x1f5c224849f01e2 0x1f7c31287d30b32 0x158430c40f18bba 0x216427887db12be) (w 0x169c0a8871b0fa2 0x116c4f441518b52 0x54405887d1069f 0x9943e9867902aa)))) (q (q (q (w 0x3c42ee87df0c4a 0x3c628589fe8163 0xd642cd85990aed 0x9b4190868a82a3) (w 0x98c3ea80c70d9a 0x125419c849b0c12 0x21042e485c705ce 0x1f4435186a1110e)) (q (w 0x114c14284570b5e 0x1de43ef83490252 0x27ec0cd889709ce 0x166c36e874b0e2e) (w 0x147c0c288d10ab2 0x54448187d706b2 0x2c63ec85990162 0x4ca0a8c8890849))) (q (q (w 0x1f3a0cdc2830432 0x1bac13a40b18162 0x11541af843685cf 0x28c09e80188673) (w 0x28c09e80168147 0x1ad42f585ae8147 0x1ae2b4806a8693 0x175a285c3d70b09)) (q (w 0x84c02e451f897a 0xb2418c831702ae 0x175e29f87868aef 0x29022eec8bf0f41) (w 0xbe400e46098456 0x14fc3f5461985ee 0x19e629f87f88c4b 0x3ba345c53f1009)))))) (q (q (q (q (q (w 0x14fc40b40ef8956 0x1d9a36ec49f0d9b 0x162238bc53f0a8e 0x20bc2034767842a) (w 0x88c27c482f8b3e 0x139c39e801c89f3 0xbfe17f887c8e7b 0x143e273850f0e79)) (q (w 0x207239ec91b1105 0x11f438548658a7e 0x1314260801c90fb 0xb41b285889113) (w 0x7427381f714ce 0x8dc4ab82cd0286 0xa340fbc19110aa 0x25642d742cd8a7a))) (q (q (w 0x16c416685dc86cb 0x112430342cd8c4a 0x22360c885208c0f 0x235e25b84bb0039) (w 0x38413984fd0a45 0xf0c23842738d9e 0x42c41e49038792 0x13fc44b88309213)) (q (w 0x20c627389b5021a 0x6fe00e84d1037d 0x21541eb87671089 0x20c40df807b0c4a) (w 0x8b415e883d053e 0x14f428784e7059a 0x23a42a383b0837f 0xd44c987170772)))) (q (q (q (w 0x1264340848d035a 0x1aa44438841075e 0x181c2f685af0d42 0x1b342a286dd0892) (w 0x16c443582830e56 0xf741de84768a8b 0x8ec15081350b0a 0x1a2c20189b51062)) (q (w 0xb340df8a650a8a 0x1f429e850f09ce 0x742858624837f 0x14f427381bf05e2) (w 0xc8c14285d6837f 0x1b3443586dd0892 0x721dec5b10e56 0xb42c4854787ae))) (q (q (w 0xd642ee84e7042a 0x289c1de868b0b62 0x14f4287807d037e 0x16c443e8625059a) (w 0x6fe29e850f0d9a 0x299444485450d15 0xbcc085890908e6 0x24a4312454580ee)) (q (w 0x289c1de868b098a 0x121c33c83fd0a8a 0x16c42e1847d0e16 0x6fe26c81bf059a) (w 0x6fc395807d10f9 0x12fc17f41bf8b62 0x163c1f08624859b 0xbfe29e88bf042a))))) (q (q (q (q (w 0x6fe17f81bf0d99 0x161a17fc4bd0ba1 0x21921dec20d0ae2 0xf842c741bf837e) (w 0x132c26644bf842a 0x218c25e89ec8997 0x151625d86d2899b 0x15022c3c3510ed1)) (q (w 0x170e35a86bf1306 0x1fca2ebc4fd01c1 0x14122f6c781016e 0x55400e45058152) (w 0x174417e84bc8c4b 0x12f233cc5d305fb 0xe8c20d45718ae2 0x242345c05d09c6))) (q (q (w 0x106a048c0bb0006 0x2082366c59d0b46 0x2aa369c7a30d36 0x13fc03846dd817a) (w 0x19d4494470b89fa 0x13f403886da8e2f 0x21d2395c5a109fe 0x32c41b41f383e6)) (q (w 0x8644b640cb819e 0xc0c180801c819f 0x8ec2d24301853e 0x1864481843e8ecf) (w 0xa3419282771112 0x20c60c881a68ed3 0x20de11582891281 0x1c92422c71f00e1)))) (q (q (q (w 0x281c39d486380fa 0x21ba432c2af0436 0x1474193450d8a1a 0x12402582830e8e) (w 0x18c030805f009a 0x6fc4f9850d07fa 0x1d4c46388ab0112 0x1424044404990ca)) (q (w 0xfbc4e687568097 0x86c437804b0cce 0x1d7c46388650ea6 0x22ac024875b08fa) (w 0x12e143873a8093 0x14f404440498092 0x1d3a024c8ab0092 0x1da43a3404d897e))) (q (q (w 0x15c07c870512aa 0xa4c44488f908e6 0x241439d405f80ee 0x112426f867f0bd6) (w 0xe1402f8757093e 0x20c04282af1336 0xb843a3405f8ebe 0x6c40fd829711da)) (q (w 0x442b389710a6e 0x1d6c4d7841300be 0x1924026875f08fa 0x16742cd85990e7e) (w 0x22415781bf0a7a 0x22ac10d88650ea6 0x2b402582468023 0xabc10d80110092)))))))))) (q (q (q (q (q (w 0x14940df4011918e 0x13603280fa8093 0x1cba02fca7113b9 0x6fc2b1879b0a7a) (w 0x186455808908fa 0x6c429b84fb1019 0x19242e982dd147e 0x2240df85630a7a)) (q (w 0x18603e88ab00c2 0x11b41fa815d1215 0x216143878680c7 0x158c17e83bd0a3d) (w 0xb3428740f980c2 0x5ec2fe8063120e 0x21443784810906 0x3e440787310df2))) (q (q (w 0x4432488c70436 0x3da042c06100fa 0x10da07bc3171246 0x12e422a889f0dfe) (w 0x22ac024808881f3 0x14f40248084852f 0x28fa024c8ab0112 0x18c1fb40858396)) (q (w 0x22ac04486490436 0x237c026816080c7 0x199c07d812d147e 0x192410d84110166) (w 0x11fc45584910112 0x18443198091036a 0x27942f286010c3e 0x44324821b0db2)))) (q (q (q (w 0x464044839b0046 0xabc12588ab055e 0x2240df8525118e 0x24f4143821b1156) (w 0x1792026c8c7055e 0xe6c00886110db2 0x2ea0b0c8ab0112 0x10440498161050e)) (q (w 0x464011893d009a 0x231c10d82af0496 0x740218a66809b 0xc7407b8155097e) (w 0x6fa05dc2150c32 0x22429e85850aca 0x17f207bc3d91156 0x94008848300c6))) (q (q (w 0x22ac04481d30736 0xa5c0da4063809a 0x7b4031846d0002 0x192446382470822) (w 0x74c300863309b2 0x2241cd85090cce 0x13401288ab055e 0x2212000c21b0022)) (q (w 0x8fc13f89f10176 0x2ec15680008177 0x3dc46385b10526 0x2ee14688308003) (w 0x1a8407d88871301 0x18cc2ff8179036a 0x179430081ed0c3e 0x231c10d8287016a))))) (q (q (w 0x74c01280110c92 0x224157839b009a 0x3843b440b59156 0x178c33383f10efe) (w 0x12340bc85090bfa 0x23c05a87090f06 0xa3406081a70312 0x940bb80110436)) (w 0x8541cd804d03a6 0x27cc292866b08ca 0x4044853d037e 0x23e1fe840f1156))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1878124748060713013),(2,3813555389741971563807845075196699275849498630),(3,14757800630218742456355),(4,337809006997422084),(5,16980287669),(6,1076490618170753184),(7,14295916630),(8,1878069768050090001),(9,441401147497316402),(10,76775054542658520262819899),(11,981874339568910491),(12,981891931754954907),(14,13825851550),(15,14362566807),(20,12618009845614806229017),(21,1058448729051619482),(22,1071983718196175017),(23,31243054427912282425159634401272026868148097925142),(24,2162697),(26,1396215943801511943),(28,1711436585058607149),(29,873798943896756375),(30,1067480119575486633),(31,9003078579843499704525),(33,1638537),(34,1376393),(35,12080996517),(36,1878141240735129653),(37,3825639441),(38,1878069768050090020),(39,1677910021),(40,3925063200119968992693610475341464865832222724),(41,945824577319792286593330577414),(42,11437233557519181594646),(46,13691617436),(47,127008761438399),(48,15385733098532436926517),(49,15385147557458926280710),(51,201218077835295),(52,14942214005766452543494),(53,17114652859),(54,140203505017039),(55,855785096552456355),(56,959373385405841557),(57,968389381894693023),(58,959378882964111529),(62,2089179),(63,8781713157805590405283),(66,6369414465592881451719680963493925),(67,11476992165),(68,1711436585125765173),(69,11437841544018766741526),(70,11363577188362450542617),(71,1032508189311768254172640010293),(72,3501622658611193589859203467763243903359320085),(77,127007821570137),(78,14228349077),(79,106664641708181),(80,954879131828789412),(81,119857237680279),(82,100067571908759),(83,14967005335),(84,116011497177243),(85,63475763668198435427893396),(87,11363464596172608577555),(88,16443195450),(90,69288585455825453313611908791505461266),(93,1040432131049070756),(94,873797844385112213),(95,959373384130732181),(96,13020618931),(98,206714024951833),(101,14456936645532034035208933836733857796),(102,103366241099936),(103,11437733457627709874198),(107,1008928926440472727),(108,10256777031044749778962),(109,1144037462735388731),(110,130857386434599),(111,968380583385489559),(112,968380584794800279),(114,100066162565269),(115,117658684211351),(116,117660831891607),(117,122609909285015),(119,115465033918149040544563231),(120,93090940948496946179776562),(124,1148541614467752146),(126,873787398823321755),(129,873801142919995547),(131,873801142920011931),(132,986394981894971547),(134,986394983572717723),(135,115461787683056913834795062),(136,14295916706),(138,11363640236558076231700),(139,12618144956902162472982),(142,139101912670395),(143,14351958748145626693636),(146,129208119845033),(147,604178819028922218022511591575),(149,84628054283738580041015304),(151,206714025189432),(152,38386973837479376612474902),(153,115463853326510728799469599),(154,13691756731),(159,84628054252200187905843208),(166,1071985916682657955),(167,1144037465016746073),(168,1697926884614660158),(172,73752739966599250721382558),(173,242662847204281874212022796308),(175,117572721930475793989894150),(177,126034132481866612198375459),(178,819750800968704165),(182,9003083091689262858403),(186,71032730672951778725888163),(191,828761848849703048),(192,94569275629730),(193,69822624248208382976475305),(195,161631296610338),(201,1148518522038804630),(202,8523323606392395554974),(205,14094708658021262073887),(206,1035923583082487970),(209,972894631594729629),(210,7527086826525925015688),(213,1144041311227420798),(214,210015244501039),(218,6369414459848786694579663816376346),(220,1058459173606678686),(221,69823804956933137469309123),(223,15704498285),(224,1040449175089889443),(227,102266125508775),(231,178126521458757),(234,130857656139949),(235,1053937981793280162),(236,8634080632029593223327),(237,1013431976312078496),(239,130857387548867),(240,130303403532450),(242,1058448728917385385),(244,3247018815225137135638),(246,237711691473129644083082559492),(248,1139534414273282217),(249,9408879919618994905257),(250,1040455773837664414),(251,8707903644818099069097),(252,70729171052474814881349786),(254,846779546229661850),(256,113262516822174),(259,8781690615065019236521),(260,9335061410429848117417),(263,1040444775902650537),(264,52177918696914427649436388845980712978),(279,13020602547),(280,1008928926440472767),(283,1040442027123564713),(285,13020651699),(286,17114652735),(289,841825826218405933860268695589),(294,93701122929993593387991102),(300,7527100343922078220436),(303,9002826357370692862100),(305,69823731224007185723441302),(309,1148520721666203814),(311,1148541062564192425),(312,11437553315291882373142),(313,71939609631215274062962839),(317,855784545857093782),(320,11363577185613537116185),(328,130304208838818),(332,14363033689),(333,12215287865),(337,918838790138970266),(342,1387141124581662749),(345,17114603679),(348,188185324230183448801647394820),(351,73751411801025943633731747),(352,71939757277240852282425507),(354,73752002110347100885827732),(355,112162871140533),(356,13691756725),(357,206713890709529),(359,7010577996310549627037),(361,16980213949),(362,8438017250203577189429330403844146),(363,12617996333166656790595),(364,138554371817629),(365,193134968324319696343904960528),(369,100061464141829),(371,8523413676736950714534),(372,1878054926387961875),(383,140203706294446),(384,7600905337914900496554),(387,1148531167496462499),(389,65305221530102373031828195004328755204),(390,963872587053187123),(391,1144028117624897718),(393,116560783286356),(401,4685896381469670441015),(402,100617059377302),(403,69516112662215539636289564),(407,14698569890),(408,227065191194718),(411,15237582610421116452943),(412,69823768117495333209653455),(413,210470662604424519479910858758),(414,1459212463857246274),(417,9002984002601856114883),(419,12544168813478243901465),(420,25569198136),(421,130306356609221),(423,123709353959584),(429,1135030266031161430),(432,963880284776317104),(433,8191322758109673889942),(434,572017632124534840),(435,8781713147908308115632),(438,9039904513996642443465),(439,972891332456005768),(440,73752297244741481692168343),(445,589327771199949475862355165379),(452,932356736383549611),(458,1148547113099509926),(463,15033704603),(466,15973589168),(470,210015244394575),(471,3383639),(472,2341916595716227675152216090423849792861348126395499331588),(473,3481963),(475,140706207402770414577313733230421839910680591713272024777334243332),(485,17114710175),(488,208915598368813),(493,1148548761762881719),(497,1008921229322191048),(502,17114710199),(508,120895902762751938202714130),(511,1040455223477985475),(512,8633950029289935356063),(514,93696436884974090198638617),(515,14430134434),(516,113262516986030),(517,846779546229620895),(518,981902380739748003),(522,8523301090044801261718),(526,1540348726211158023),(528,12618009845614873600022),(530,1720444882751512638),(532,93694961127440391994794022),(537,1071985916481134748),(538,8523413698179575169175),(545,11437553315291949621286),(547,846827762958868537010020950038),(564,140203705983159),(585,138553499271380),(588,1860056470931300383),(590,103366736637257697078992921),(596,73753145925589205517770901),(598,1947346557762028715567063146561542),(601,1139544861915447452),(606,140202833862830),(607,129757473218729),(609,963869282814124084),(611,1148544913740472483),(612,60153611234756722313895573175625154594),(613,140202699579566),(614,17114603707),(615,1144037465621479638),(616,1008928926440472734),(617,117660563300503),(619,8523328119890110709896),(621,12617996334815924117529),(622,153937533927429),(624,1058469622456901793),(626,1076483471210889374),(627,16040911006),(631,1040435979809603753),(635,1878059874324602930),(636,1878059873988960291),(642,73753109108653454597046427),(645,130857723093193),(647,129757876068510),(652,1040432681140428963),(659,1098996520874254537),(660,90069069184355891866329122),(661,1630371791967707210),(664,1067482319807004875),(672,517250301749835605491336490396707723460612),(674,8302007728900404600991),(675,114912455409822),(679,139104127639708),(680,16980484252),(682,2072820),(687,8671010170415716090014),(691,16040943774),(696,140203773403359),(699,1013422079096586421),(700,15034122329),(707,7969961830874359603395),(715,237501088940082),(731,963883583579685063),(733,139104597401788),(737,571695480457185759645476436605634275753988),(743,38387453497865138430525490),(746,441400597942820917),(747,8523418197379008184471),(748,819750801170038951),(749,14351864145614343290884),(750,138554169950317),(751,8781690623862655754398),(752,1008928926440448191),(753,14647012050793696116740),(754,14794631044877875544068),(755,1040455773703422110),(756,206714092052505),(757,3449209),(758,981901273039544341),(759,3547445),(760,1720444884026662999),(761,1062978718233223331),(762,12215083159),(763,9777116656828877504516),(764,14315015698961427202052),(765,14966972592),(766,14610163604140780027908),(767,206714696015897),(768,14942204997467551956996),(769,227055728476210),(770,119861130461267),(771,572017632325853240),(772,927842690590482582),(773,8781690634857973473438),(774,235302065684530),(775,68623058633117540774133881577303752708),(778,28317832031714857941190544562782150670487830790150),(779,73753145984137649068589218),(780,13825990839),(781,8671010170416655884454),(782,436900846807482385),(784,134705678049449),(785,8523364145387386757278),(786,123708883976353),(787,1144037459110879317),(788,3514711),(790,3252519),(791,3186987),(792,3219755),(794,127008761045161),(795,16980541627),(796,1062978720179380399),(797,8781708644858771955875),(798,208915598762044),(800,3449143),(801,1387139475112747028),(802,127006143865001),(803,1013420430366113928),(804,3416379),(806,3187007),(808,193137688850243785514731831302),(810,9335070431924901658807),(811,73752998414688659489358005),(813,3252549),(814,3187015),(815,981902378725490711),(816,3187019),(817,213310692245580),(818,959369537115234473),(819,229254751731762),(820,2072757),(821,1008898684031033397),(822,3514709),(823,423386199433461816),(824,29622150964808873643917362),(825,3449175),(826,77077802691065819533222057),(827,1008905280966795316),(828,17114710241),(829,129208120090800),(830,855787295441494176),(832,3514721),(833,20770729053268071102268319071845089284),(834,3416421),(835,3383659),(836,3416427),(837,604182749439946160400485417116),(839,1139529467276443796),(841,12617996332616565317657),(842,1720444884026613847),(843,15772475558),(844,129208119910569),(845,1144043513471901822),(846,130305551278274),(847,2072789),(850,1040455772562514078),(851,139100771770522),(853,1040449724510290088),(854,1040453574143271080),(856,1071979870442553520),(857,7932973754488771240105),(860,15906726044),(861,134705946517679),(864,8191327264457543295155),(865,130857656131789),(866,129758144553168),(867,17114603703),(868,112162938200233),(869,15034138713),(870,118761551593651),(871,1071983718196240547),(873,17047576702),(875,1720497661725335607),(876,208915598319661),(877,69823841733316148160954516),(878,519993456080634109460114260118),(879,1040455772562571422),(881,15839396009),(882,563009332955283512),(883,17114652847),(885,69823804871354847736512678),(887,842274297670394025),(889,963872587052957719),(891,1906764406487333368679663697018905),(893,123709958037705),(897,945889565199456727360825081922),(899,103371643899031515965349970),(901,1040456322788008085),(903,130857387475139),(905,15034024025),(907,77077802691061421352493225),(909,102266796671027),(911,1099007515990450354),(913,116561320050837),(915,1720444882952609847),(917,8523418196279563821224),(919,15973843113),(922,123709957996703),(924,127008761233447),(926,11474446824332170059831),(928,1004412131129745566),(930,855784546461147305),(932,123157382635572),(934,14966972585),(936,93701049143017298549768230),(938,127008761307339),(940,127008827957397),(942,981897980142665818),(944,1004406083547447455),(946,9335124487216131694765),(947,1099002567986790587),(950,77076621914775524683792534),(952,481932994589155381),(1041,1135035763991937130),(1044,129208120066218),(1045,1040440377856123049),(1046,8523413693780588945577),(1047,1040449725584162985),(1049,12544182333624451112980),(1050,14462598659850004201478),(1051,959370087005331620),(1052,8523409194030192017609),(1053,1720444884026351671),(1054,104466155479194),(1055,130857387474983),(1056,3383607),(1057,3088695),(1058,73753145925573261525270677),(1059,1724175665335251888982071854546948),(1060,14499483139698522718212),(1061,963886880704323638),(1062,15772475431),(1063,1040435979809480854),(1064,1099007517198532786),(1065,93694961032856553415655449),(1066,127007486189734),(1067,972891882211819688),(1068,441400597942829106),(1069,1008905279020638229),(1070,1860040527677186101),(1071,17114521807),(1072,139104597156043),(1073,17113497607),(1075,563010433741979690),(1076,8523413693781192990903),(1078,1071985917487964323),(1080,8523364145386782736542),(1081,9408879925118163730598),(1082,1040435979809628329),(1083,968391031363518614),(1084,3137917),(1085,1040455773166575782),(1087,1040449725718405270),(1088,1387207645035118597),(1089,14093884482798926389303),(1090,12080971833),(1091,3383679),(1092,122610245099694),(1093,3416405),(1094,1071983718196240553),(1095,139650191573049),(1096,1058449279075770522),(1097,1076489519061254295),(1098,101166412513416),(1099,127008761372879),(1100,1139515171880190122),(1101,1040449724778799287),(1102,104466222612649),(1104,8523287575947384266902),(1105,104465887043734),(1106,14499523693536048365572),(1107,1720444883154198590),(1108,140200283381914),(1109,3416445),(1110,17114652862),(1111,102816619503766),(1112,69823804839829100253487270),(1113,12215189561),(1114,70729097265500169176367258),(1115,210015244378174),(1116,123709555400911),(1117,9002984002601856114889),(1118,1071983720075485385),(1120,8523409194030191943830),(1121,3514649),(1122,140201625723056),(1123,3416373),(1124,115465402853035462605004832),(1125,1040432131384615062),(1126,13893198000),(1127,103365905473687),(1128,1071983720075550921),(1129,102266662354995),(1130,1720444883154165822),(1131,123710025162926),(1132,139101979877552),(1133,8523418197381021769911),(1134,16980476108),(1135,11585118262331840045082),(1136,1098981125765111972),(1137,1040455771018903721),(1138,1396149973036736534),(1139,117661972283475),(1140,103366625961301252495564825),(1141,959367887847833757),(1142,855784546461098150),(1143,1008921229187940551),(1144,8523224525002375504008),(1145,1040432131049070728),(1146,122608164405407),(1147,103366643867802),(1149,8781690634858913095846),(1150,96767761178685),(1151,968374537145335967),(1152,14228717657),(1154,206714092036121),(1158,1071983719337238694),(1159,127006882062499),(1160,68311909709049317496742046),(1161,1022418282630906004),(1162,103366625961301253300871193),(1163,423386199433347094),(1164,11437553315291949621270),(1166,93090424309049696622772249),(1167,1148547113099706558),(1168,68312057364085944201273480),(1170,8781708649256885739690),(1171,842270998262964375),(1172,1040453574143418569),(1173,1099005316765753507),(1174,999917878962200774),(1175,1071983720075174051),(1176,1035951073959862367),(1177,17114652894),(1178,1062978720179552432),(1179,1099002567986733239),(1180,140203505017054),(1181,15772475590),(1183,9372081019710214209631),(1184,7859159753297432559780),(1185,14351918195407746891782),(1186,15705358435),(1187,71939757254718455763452074),(1188,2089135),(1189,140201692618921),(1190,17114579119),(1191,14351949740946371952644),(1193,1008923978503028819),(1194,11585127268431583174682),(1197,130856984846512),(1198,1135030265628246070),(1200,1144037465285902431),(1201,846827760375927985049873080402),(1202,981902375034560607),(1203,846779546430947482),(1204,1058450378654703779),(1205,11274756149),(1207,981902378725433398),(1208,1062978719843868847),(1209,1071983720075436227),(1210,855787295844130979),(1211,8523413693780588830883),(1212,12618469214426132832278),(1213,1143983580289343509),(1214,71335294344894647226482863),(1215,1071983720075288751),(1216,1720444883153936415),(1217,1720444883153903647),(1218,11437481256048577101871),(1219,1008923976489754678),(1220,139646433239129),(1221,128655343509562),(1222,123709957972128),(1223,1135030265761988697),(1224,7010609527555859161247),(1226,16980541675),(1227,229255355711538),(1228,21103076649220553042591711637287256068),(1230,628943363761993171978040287433),(1231,9002929941811993845908),(1232,8523296583146639065257),(1233,128654940856372),(1234,1819515279467200558),(1235,140203706294487),(1236,127005875413161),(1237,123156577624149),(1238,963872578731434007),(1239,8456454161),(1240,128657222557782),(1241,1967604204936641326884543763890180),(1242,130857387614403),(1245,1144052858851328126),(1246,206719461105717),(1247,1135024768069632083),(1248,12617996333166656921670),(1249,1008910782753538203),(1250,1144037464950333535),(1251,12544177830023884349465),(1252,9297996782744386895935),(1253,227056332455986),(1254,1099002018566676628),(1255,122608030015637),(1256,123709555286175),(1257,117661972627539),(1258,693273021504043199033845661704),(1259,3468384250458863501334),(1260,1540282755446382614),(1261,123709555318944),(1263,8523328119890110873736),(1264,11437233557518980341782),(1265,114856217842503288603115616),(1266,229253677752355),(1269,1098997070629601366),(1271,14094348402495188885598),(1272,12214280245),(1274,138553901973589),(1275,17114652855),(1276,106663500767381),(1277,1058472921193439433),(1278,1008923978503266390),(1280,115463853326510728799469615),(1281,1040432680737775752),(1282,4612172455569615421493),(1283,382838957232504857),(1284,855786745685754026),(1285,8265105217605241397306),(1286,968380585264734377),(1287,1135030265628278842),(1288,17114579103),(1289,14362935385),(1290,1135030265762709590),(1291,127006881923230),(1292,8523251547150365376687),(1293,7010609525906256240800),(1294,1040455773703495846),(1295,15237262836703349227542),(1296,129757339050160),(1297,9298176943227726626994),(1298,61662227391855946120822940),(1300,138554169589859),(1301,103366643802272),(1302,1008922876978372662),(1303,1099002567986700469),(1304,562184688034353081380679391645083621376028),(1305,123159531028569),(1306,127008761045163),(1307,11363568181163061354516),(1308,123158725107797),(1309,123159531028605),(1310,112162736890010),(1311,11585118262331840045098),(1313,123709958054089),(1314,16980476091),(1315,9371954898027645567072),(1316,6510288913),(1317,1008908583192756275),(1318,116559172567189),(1319,69823804983961882663174339),(1320,1013413282399461533),(1322,138553498501209),(1323,130856984846505),(1324,123709957996701),(1325,112162871017627),(1326,114857251076368393546211388),(1327,188572821504050),(1328,103371053540188905022332950),(1329,968387181864665239),(1332,93096586089093692616515620),(1333,1860056470931546191),(1334,1040445327000658083),(1335,1071983720075190435),(1336,127008761438415),(1337,206723622895669),(1340,16980287675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2437642,get4 s2437642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2437642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c04880930169 0x180428486110c66 0x27c412382ad0bca 0x231c10d840f011e) (w 0x74c01280110c92 0x1194157839b009a 0x22ac04481bf0a4a 0xa1c05780b4811f)) (q (w 0x24646382af0efa 0x24424383470f05 0x6fc292808f0a22 0x4044804d1116) (w 0x23e23288ab055e 0xa1c057863d0169 0x124c20788c70f02 0x24645582af0b62))) (q (q (w 0x24423e872900c5 0x212000c001011e 0x26407d8065025a 0x192410d863d036a) (w 0x180431985e50c3e 0xabc1cd8011004a 0x134455808903a6 0x237c0ae846d00c7)) (q (w 0x1960268649147e 0xab4042c2870f15 0x23e0248001118e 0x116c4e884e71041) (w 0x295c3c580b70ffa 0x231c10d82470fde 0x2140248001055e 0x842042c0490002)))) (q (q (q (w 0x194031800302ba 0x1794284861f0cce 0x11f404481d30736 0x22ac157821b1036) (w 0x13401280110c92 0x21404780490002 0x4602480010f46 0x2502012c8bb00b9)) (q (w 0x12614782bd045a 0x27ea026c5670b15 0x8bc03a406389f6 0x16141ce88dc80cb) (w 0x13ec2b085490a6a 0x23e06880f4810b 0x1b32048c3410835 0x83a049c0c10682))) (q (q (w 0x215402140998ad6 0x1d8c0c8820f11e2 0x9fc39d82850e8e 0x1d0a057c73f042a) (w 0x101a025c0af0096 0x2be1b8843702fa 0x2d624b849f135d 0x64427788550c31)) (q (w 0x3de39f87630e9e 0x1cfc3a782370ec5 0x31c09f40f781ee 0x466025861c81f7) (w 0x20c04740b5816a 0x3dc3a3804b0102 0x40e081805c811f 0x12fc0f8855305a5))))) (q (q (q (q (w 0x15bc39a801c825b 0xf844a584bd14ae 0x15a44a582fe827f 0x295c39f415d87c2) (w 0x13ac25d875682c3 0x23020bbc441089a 0x3d424a8757018e 0x221c46185c7011e)) (q (w 0x5dc2d786a10d52 0x5842ac81550e76 0xf8402580810106 0x1cfc3b1815d0ede) (w 0x23c2738a56811f 0x2d2047c73f0ec6 0x125419140b58892 0x21fc21f874b0af2))) (q (q (w 0x1cc06f876f0802 0x13fc27e84e70ad2 0x24341ac859f09f6 0x1d7c05a875710f6) (w 0x1d1c0258763011e 0x72047c74f01ee 0x17ec27140f587b2 0x11041b240f787b2)) (q (w 0x160400684ed092a 0x23f42e4400d8ab2 0x1a8445588870b6a 0x55407a415d8d46) (w 0x1cfa07ac31b0b1a 0x16ba0b0c74f025a 0x5540ae873b02ee 0x1dbc2ac84e70a7a)))) (q (q (q (w 0x85409f8a57097e 0x1cfc1f081610ed6 0x5863b1874f0096 0x24a424a8a490231) (w 0x5843af80b50eae 0x10fa0bbc74f0ec6 0x1aa424a88c301f6 0x1d4c22785af0232)) (q (w 0x1d5c203835902ee 0x12c0408083016a 0x1cfc3b1818b0e9e 0x12e0b0875f011e) (w 0x12c01085f70061 0x20ec4c385c68043 0x1ac41df858c8063 0x3fc1c1805c8103))) (q (q (w 0x20e0e281bd020e 0x972047c4c30f61 0xa2c46586eb0eb2 0x2d6115819110ea) (w 0x172c0d682670c1d 0x2764069888714d6 0x1c22069c04b075e 0x25c426540fb8896)) (q (w 0x1cda08cc5d30ba2 0x10c4210849f10c6 0xce07d8033006e 0xde38882870e11) (w 0x20e207dc2850e11 0x182a0b0c359105e 0x111420e417789ce 0x12ec27341b58e42)))))) (q (q (q (q (q (w 0x1c640e5c16114ae 0x1cb435083af036a 0x295a0e9c70d0e3a 0xa1438c87150132) (w 0x74c16585af0e22 0x1c24228870d0e5a 0x19a414841d38e3a 0x2ec14681f7121e)) (q (w 0x19a438840bb842a 0x2ec38a8285006a 0x1c641ac84870e66 0x1a8442083af036a) (w 0x74c39487090e3a 0x83a01ac72d0e1a 0x1c5405dc19110aa 0x16bc38882850e32))) (q (q (w 0x1c3439680350596 0xd638e870908a2 0x20b4450890f0bad 0xd20dac359051a) (w 0x253400e41d38d3e 0x16bc229870883e3 0x139c0aa834e8423 0xd4396824794ae)) (q (w 0x844394824b8e32 0x92c38642118e1a 0x1a841d780328497 0xce12587290422) (w 0x171c2ac802d0e19 0x1c9403e88890e6e 0x844350888708fa 0x74c399824b0e52)))) (q (q (q (w 0x1c84494849506b2 0xd439687190066 0x7da01bc0370067 0x1c64396870d007a) (w 0xd401b803304fe 0xd407d8714806b 0x1d6436d40338066 0xa740e68528806b)) (q (w 0x254319866712aa 0xeec30a8069012e 0xb8448c8a010266 0x1924110883b0e4e) (w 0x7c201bc04b0066 0x168401a409590be 0x13f427f80de806b 0x14ec1e2894681f7))) (q (q (w 0x7c64f7882083a7 0x84613c84d304e9 0x92e02580330a81 0x2122133c04b0bf1) (w 0x12c2fe428b8096 0xa5e02586008523 0x1a214ec04b0bc9 0x250a034c0330096)) (q (w 0x20d2156c04b0066 0x176a157c0330096 0xcc2f142cd8066 0xcc025861485fb) (w 0xcc02583b085ff 0x7b602581ec868f 0xd3e02580331331 0xd9602580331365))))) (q (q (q (q (w 0x22921b8c033129d 0x12c19d43838066 0x12c341433b8066 0xcc025815e8737) (w 0x12c019805282bf 0x12c01984ac80a7 0x1460198050873b 0x47a15cc04b0571)) (q (w 0x12c16d411f8066 0xcc02583b685b7 0xcc02588468763 0xcc0258004876f) (w 0xc2e019830a800b 0xeee019804b0ca1 0xef6019804b0b85 0x12e019804b0195))) (q (q (w 0x99a019c03301a5 0xb3413340cb855a 0x95c12a81ae81a7 0xefe2d0897284ab) (w 0x7f20f6c11b03d9 0x113440143c5858e 0x5f402443f58f0a 0x1ea404487ce87ef)) (q (w 0x10060a280a48113 0x225c273897f0039 0x4440c581c08827 0x6ee27e81ba8383) (w 0x107627d85750a75 0x161a218c071083d 0x8d4108444b88ae 0x11b60a387408423)))) (q (q (q (w 0x24a443f856b0869 0x8b4504443591a2 0x174c2f08534895b 0x4c61a681308973) (w 0x287a1b7c35706dd 0x167c20f44bd818e 0x64445844c38b32 0x179a269c28d046e)) (q (w 0x14264948359098a 0x20610a80810a35 0x2ce05980b901a5 0xaba05cc1210145) (w 0xc240fc450d8c62 0x7ec2ec430980ee 0x147639e89188a23 0xeb61d682ad0cc5))) (q (q (w 0xdb228fc1070541 0x2dc3bd436d896e 0x280c00e45298f52 0x9ce139843e8a77) (w 0x20722a0c7550b6d 0x18642bb45878ab6 0x167e14483df07b2 0x207c2dbc47d1029)) (q (w 0x101c070843a8b87 0x11641ac890f07fe 0x1ae42b385848877 0x55c10081a48ba7) (w 0x1b2416480cd0272 0x1e220d2c3d907be 0x1c6a100c7cb0bd2 0x2e4e5800b14f2))))))) (q (q (q (q (q (q (w 0x1f1403e847d0f85 0x175c00587ca8baf 0x2e3e4807d12de 0x334397813909cd) (w 0x19209cc215062e 0x158433d8075077e 0x16ac21843bf842a 0x101c21f44318222)) (q (w 0x8e40ba45d786b2 0xcdc24780ca82eb 0x2032065c5af0d42 0x203c3e187990d32) (w 0x8e6122863d0432 0x176640584530f01 0x185a2edc0b9053d 0xa1c3c045e18b56))) (q (q (w 0x1e022f2c7af0bc7 0x2ec3e145e7850a 0x17943f2880d0bce 0x44401f40bb8f32) (w 0x96c30c817d1442 0x1d410a85ab062e 0xd0c21845e58456 0x1bc1a1c5ab0222)) (q (w 0x276c27185e50622 0xc4611580750b3e 0xc540ac81370c11 0x566144822b0c32) (w 0x1b9c159857b0039 0x55c35c42b38cf2 0x8541478316862b 0x102617884088af7)))) (q (q (q (w 0xdfc1c481031479 0x4a40cd801d0f86 0x40a2f2c1c3037a 0x20c00e837f0712) (w 0x1e62041c1c3037a 0x2802081c7e514ae 0x263446e437f8432 0x1f9425f87988713)) (q (w 0x554273880c8bd3 0xf3400e45f78206 0xc6c2748205028e 0x154c2a882d302ae) (w 0x322a9c5810b06 0x40c2f480bb0bee 0x342b88812801b 0x17dc274400d8206))) (q (q (w 0x40c2f48581001a 0x1e64446880c801b 0x203448687e48207 0x2e605c82a68ae3) (w 0x10c22c1c2330602 0x24608885ab0122 0xf6a2f4c9271125 0x1ac3ea45f78ad2)) (q (w 0x5060a083088bf3 0x51c0b58a1d0371 0x21fc3f241b983a6 0x62c2884309828a) (w 0xf2450e81d30d9e 0x6c18484d5079a 0x62e00684cf0a06 0x2104184ca0100a5))))) (q (q (q (q (w 0x16bc25186a1110e 0x2ec006880b0646 0x1f921e4c22105c2 0x144600686cb1252) (w 0x1a8c00882890f5d 0x275a2fec27f0b5e 0x19541f2800f138a 0x7142f44601801a)) (q (w 0x20442fe87d5029a 0x31c13a827f0c02 0x6c11a884f032e 0x17a60c585110a06) (w 0xf243ea85610299 0x18ec2d2414d8a4a 0x1ffc00781850c36 0x221c42088830886))) (q (q (w 0x17f6006880b0a06 0x14442f4814d0f85 0x1baa0a6c8130316 0x179c3e18235032e) (w 0x1564367418b84fe 0x271421585cd069a 0x6c32a83e5001e 0x10ae46a800e846b)) (q (w 0x1d9c3ea85610bf9 0xebc11a87c30856 0x62c2d786a1110e 0x202c40985030036) (w 0x169c0a682dd001a 0x17e02f85108317 0x62e0a685030316 0xabc3e182191309)))) (q (q (q (w 0x122c3ea828b05de 0x1ebc00086d9091a 0x3440586ed0b56 0x226c36740018176) (w 0x1d9c3ea83c90f86 0x258425189c50002 0x17242e588b70ab2 0x1a8c35088871082)) (q (w 0x2ec02f85af0692 0x53416e818b1022 0x6c006880b1026 0x18ea000c5030a4a) (w 0x21440b68171124a 0xe5202fc5730a06 0xc1c43681850786 0x18442087d504d2))) (q (q (w 0x16bc10c86a30d42 0x16ac40887af0176 0x1f0c2b9800d0b4e 0x428882dd13ee) (w 0x15cc281851a80c3 0x29bc4a3414d8002 0x15cc281801b0786 0x17c0a682c10002)) (q (w 0x42b9850300c2 0x15cc281801b0372 0x29bc0e9405f8002 0x42b9805f123e) (w 0x5a000c5030036 0x440640178242 0xb7413d87988003 0xa24115827480bf)))))) (q (q (q (q (q (w 0xb442d485ba80c3 0x5b62d48636829b 0x10d20b8c00d0bb1 0x124c15485ab0cae) (w 0x1a8c455828f0c7a 0x3405d81710b5e 0x1f9440686691022 0x284404a418b8f32)) (q (w 0x2544a484ca812b 0x150c15886e4812b 0xa3c01e81388373 0x124c3cc82a903a7) (w 0x16bc35188ab0c7a 0x3436588110176 0x1e6211ac18b101a 0x20342d482d1016a))) (q (q (w 0x210404588ac84d3 0x16bc28e86a11026 0x8843c0865f050a 0x5b43ea82690f86) (w 0x1b2c3ff880b046a 0x22e406800d0316 0x5b6045814d101d 0x22c40786990f31)) (q (w 0x430b418b901a 0x13ec00684930b56 0x5c41e487d5045a 0x62c3e1816d1026) (w 0x1d720b6c08b101e 0x5b4373806d0796 0x22e045880f0ac2 0x98412e828f0301)))) (q (q (q (w 0x20320b6c2bd045a 0xd7c28d408b8116 0x5c627d84090aea 0xa7c08381c30eb9) (w 0x41e4b4823b0542 0x1a84420873900a9 0x10fc22080c70b5e 0x101c14184fb086e)) (q (w 0xd74083418b92d2 0x1ebc0b8818b06be 0x5c6161880d0116 0x62e3e186450f31) (w 0x202c4b2849502e2 0x23ea11ac80d001a 0x9ec06080e31126 0x64430d861909de))) (q (q (w 0x14443f9426989f6 0x9d6006880b089e 0x128c3ea82e10611 0x34405881302e2) (w 0x16bc3508841110e 0x2034292849504ea 0xb0604587af0432 0x1f0c3ea82690cd5)) (q (w 0x24e440982c1046a 0x203404587af001a 0x24e44b04235892a 0x1254406800d046a) (w 0x1e640da87e4846b 0x17b43214269901a 0x280433382af0706 0x13c413487c30432))))) (q (q (q (q (w 0x221c35188c70dda 0x1ebc2d786a11082 0x203c160c7f30116 0x204c25084a3046a) (w 0x3449989611016 0x1a7c406849504ea 0x1a7c16042358176 0x203c2e3819b0ab6)) (q (w 0x1f0c19187d502e2 0x1a84443884104d2 0x22c3d780bb0b5e 0x24cc4098275046a) (w 0x18140194171901a 0x8d4376869f0fe6 0xa0c2d786a10932 0x5c43ff808b0f5e))) (q (q (w 0x2034499881304ea 0x8dc3f242698f86 0x202c46a82dd09de 0x20aa11bc80d001a) (w 0x17c27780c712f2 0x19cc406819105ba 0x4c202fc2370d7e 0x13bc13d882b018e)) (q (w 0x21543f241318322 0x64402f81310c32 0x5c43ff82690f32 0x202c13a89331026) (w 0x17e11a880d001a 0x1a84420865f11c9 0x202c22482830b5e 0x27dc04587af0f86)))) (q (q (q (w 0x3402f8427099e 0x109c267823d101a 0x4c602f880d001a 0x1f920b8c6e70995) (w 0xc8c3e1423780c6 0xb0c14684530faa 0x85447a831d0f02 0x51c09d85e30f32)) (q (w 0x22c3d7800d1016 0x1ffc0b88813046a 0x8d6406805f0262 0x8d426a874d0f31) (w 0x4c43ff8171001a 0x17e202fc80d00be 0x133c2d786a30022 0x203404587af0d96))) (q (q (w 0x3402f88110176 0x1e640c785708263 0x203409884cb0afa 0x21dc25e86a082e3) (w 0x121c3c087f30bfe 0x40c0c287e50f86 0x13541af83cd0ae2 0x1ebc405813102e2)) (q (w 0x204405d880d0116 0x203a081c00d00be 0x133c2e38063077a 0x221c3ea806b1026) (w 0x1a8c35085eb0022 0x10543e187810bfe 0x202c37687990fca 0x2044406808b0f5e)))))))) (q (q (q (q (q (q (q (w 0x51c24a800d00be 0x171a081c103028a 0x1a8445588870496 0xbd448f41318d46) (w 0x34245880a828f 0x25820b8c05f1022 0x1a8444381ad046e 0x443ea81471026)) (q (w 0x40c13a85af0d46 0x204400680bb101a 0x8d604587af00be 0x5e4063818700a9) (w 0x1d740a582390292 0xeac46482dd05d6 0x194c11a82af00a6 0xa4414b828b0c5a))) (q (q (w 0x1aa434088c70dda 0x5c4455848d0a4a 0x20c31c85b31016 0x124c00085370bca) (w 0x14d435088871082 0x204c27d85610a7a 0x1a8c00887d5028e 0x203408182750b5e)) (q (w 0x17c408800d0176 0x22ac36c808b0f5e 0x40c13a85af0d46 0x1ebc40880bb101a) (w 0x148a02ac05f0116 0x52419980c7019e 0xb743ae81070296 0xabc02983ab1192)))) (q (q (q (w 0x23dc3e182191402 0x14d429b80830bca 0x1a8442088870c72 0x13ec29286a90d02) (w 0xaa424980010ac2 0x1542da82b50516 0x1f540a3848d1026 0x22ac04587af0022)) (q (w 0x40c13a85af0d46 0x17c40880bb101a 0x1bb40b8800d1016 0x128c03385c68003) (w 0x2034298800080cf 0x5244da80e88107 0x41c00e814b01fe 0xeac46482dd04ca))) (q (q (w 0x8d415780530736 0x19c04188290386 0xa2c34880010d72 0x16d415482b5052e) (w 0x12342b0817100aa 0x1bb429281471026 0x1a8444388ab1016 0x443ea86a90d02)) (q (w 0x40c13a85af0d46 0x204400680bb101a 0x604587af00be 0x15609884a1055d) (w 0x221c02a89830315 0xa2c00887d50d42 0x1bb4407848b0072 0x22c3d78001091a))))) (q (q (q (q (w 0x9d42d786a31156 0x204405d880d0206 0x6006880b00be 0x221c000837f0315) (w 0x443ea86a11082 0x40c13a85af0d46 0x22c3d780bb101a 0x204a000c05f1022)) (q (w 0x203408180011266 0x3610f82fc8003 0x131a01cc3990679 0xc17f405f89fe) (w 0xe45b8221006e 0x16ba01bc50300fd 0xdd4069407f9312 0x140c0ba408386ee))) (q (q (w 0x5ac05c89748117 0xfbc52f842c8173 0x33e28681b28177 0x2074c16703ad) (w 0x944422410388fa 0xd442008876820f 0x2098c22f0d82 0x8ec28f414780fa)) (q (w 0xa7c00b82a68297 0x10842b48814802f 0xd6c063807d0002 0x9fc2d786a1075e) (w 0x1f418280b904d6 0x249c00b41718466 0x72402b80a2802f 0xd9c1f140a383f2)))) (q (q (q (w 0x5042fb41758746 0x1f402b81418032 0x15e182884f0466 0x72414f81210281) (w 0x213c0fc80a900ae 0x1e74119830500fa 0x5bc035819c80af 0xc1413e80570b4a)) (q (w 0x176a02bc8af0466 0x1e1a051c1f90146 0x6fc372844d10ce 0x1f405c88ec8153) (w 0xf6a0a0c3050466 0x4f4488856f014e 0x5c0b985a502ce 0xc1402b80a30172))) (q (q (w 0x1e7209ec23300fa 0x2a43d0416790e6 0x74071840d001e 0x29c1ed855902ce) (w 0x5cc2d281410362 0xa84154827f002e 0x28c05c826b027a 0x8cc03e830500ae)) (q (w 0x1db40ff8582801f 0xc14119807d08d2 0xfb200bc07700f6 0x1ec182858303fe) (w 0x6202bc00f00fa 0xa7c15385050242 0x9f40c981fb0332 0x1f4007807700ae)))))) (q (q (q (q (q (w 0x672007c3050466 0x8cc182827d115e 0x6243ce4057802e 0x8cc182827d00ae) (w 0x764538801c80af 0x213c0cc856907b6 0xc14119827d00ae 0x39a007c00f0b32)) (q (w 0x28c1ed81450996 0x1f4182800f002e 0x1b2c0b840578466 0x15c2b7801d01c6) (w 0x8cc03e80170146 0x3e00784cd060a 0xec200bc5630cf1 0x134202bc4f309ea))) (q (q (w 0x158c499806d0796 0x40a036c095002e 0x1b440f807d80fa 0x1b600b806d102a) (w 0x16642e881190971 0x26542a480170ac6 0x2f4511401780da 0x146a036c09f017e)) (q (w 0x11f43d8409f8a82 0xbdc00a40a38f6e 0xa143c24015864a 0x2a62d780a78f8e) (w 0x2e62d78a730e91 0x205ec4790001 0x5c34d40bf88ea 0x40e27f897681cf)))) (q (q (q (w 0x96208cc45906d9 0x15ac45e4121851e 0x5062cc8656827b 0x18220a2c56b0a15) (w 0xfec19c41678512 0x5c6119830082df 0x1d120c5c3fb0381 0x16c162419385ee)) (q (w 0x9e01383b68333 0x9ba0cec28f1449 0x13ec2af41c18d8e 0x12e027804a83af) (w 0x92011c0230165 0x3040c1402588b6 0x2ce284899c809f 0x12a2060c28f0621))) (q (q (w 0x16c452e41838b56 0x4e6147813883b3 0x15a0fcc28306fd 0xff400040578b26) (w 0x7fe201800083f7 0x211ac32f0001 0xe340004237870a 0x8f61be80008473)) (q (w 0x2125c4c10001 0x12bc00042598716 0x9ae258800084d3 0x2137c4b50001) (w 0xe040004275898a 0xa5e23780008507 0x2085c10b0001 0x4040004105820a))))) (q (q (q (q (w 0xa7e1c380008203 0x2086c10d0001 0x11cc00041098212 0xb062388000854f) (w 0xe3a000c4770001 0x119400c42c588ca 0xb4623284d48033 0x4c20b7c4b702dd)) (q (w 0x164c078413188ae 0x15e2c8805681e3 0x741aa8119015d 0x285a057c45911ae) (w 0x65c1734119831e 0x4fc3d4418f89fe 0x11ec3d542e78f1a 0xb9c3d881470d3e))) (q (q (w 0xb9e0a382e70146 0x1fea17bc7490b5d 0x217ec8070cde 0x7217fc2c1139e) (w 0x102a180c2750496 0x3a203bc07701d2 0x33a074c96703fa 0xc0415340cf83d6)) (q (w 0x1ab413a8412860b 0x168c15343078d56 0xc46085826f0542 0xc961ec826b09d1) (w 0x55415381ff03b5 0x162a197c10b04de 0x139a101c20d0406 0xf842c2433382aa)))) (q (q (q (w 0x286453182768673 0xd2620482a084ef 0x3e3e5800f0fb9 0xb021adc1050001) (w 0x1721b3c25904d6 0xb021b6c535046e 0x4d40a54375892a 0x8e411b8409003a)) (q (w 0x13ec01b853504b2 0xa7432540378c72 0x52e24484850576 0x24d215dc4ff125d) (w 0xdde49d867b11de 0xdf611c85010a69 0x4141be84330219 0xdfe11b853886fb))) (q (q (w 0x16ac11782bf00e1 0x14b42ad8378857f 0x16416243798a5e 0x6e00d843310da) (w 0x296a162c2590581 0x78c16082a710c2 0x16ba0f1c5b90b7a 0xb442b43818d96)) (q (w 0xd6422c856d07c2 0xe160cb82108707 0x8421c3c28300e1 0xfec08882118312) (w 0x1c7c0c182608717 0x229c21288008307 0x125c24d8808871b 0x171c24d8800871f))))))) (q (q (q (q (q (q (w 0x73c29743958d2a 0xe8e536841c839f 0xec63bc80290fa5 0x6a207cc3fb01f1) (w 0x42c2b3418d831a 0x8dc00081a986fa 0x15242e0811d06fb 0xee403489a4876f)) (q (w 0xef608282a080d3 0x1c3a006c21d0019 0x1a74276832d0b02 0x169c347841b0246) (w 0x41444841238aa2 0xdb62a7836c865b 0x35625580d5122d 0xca1e1c26f0039))) (q (q (w 0x7fc41c43c987ce 0x5460a8812e8797 0xf660ff8269086d 0xa9a05fc391017d) (w 0xd821c8c10b04de 0x90c289436189fa 0x90e342888b0cce 0x98a171c2e30da9)) (q (w 0x1a844208919018e 0xeb407684de87b7 0x8a411382db0616 0x199c24282af0776) (w 0xf9c07781171382 0x6b41d7888b089e 0x2dc4194117910e 0x89e463888b123a)))) (q (q (q (w 0x7402e825906b5 0xa9411a8303037a 0x8cc08e88910542 0x17cc11a402b8056) (w 0x6a4015823706fa 0x1d84268402b8a92 0x8e0118114823b 0xca08ac7590985)) (q (w 0x6f63d587ad094a 0x16fc15080ff0a9d 0x1eb2114c2c305e6 0x8ea152c7ab07ce) (w 0x4c403a42db92e6 0x26b401787d28263 0x1a841d788410646 0xcb411a402f8b5e))) (q (q (w 0xbce16183b70966 0x8a41ad82590039 0x16742cd854f0412 0x96408e422985e6) (w 0xb0c082835b054e 0x476179859d0b36 0xc0e191849507b5 0x72185c47b0fa1)) (q (w 0xb14196c2a70216 0x4743b2836c858b 0xb14180876109ca 0x16642cd859d12fa) (w 0x200208ec22905e6 0x8a63e2878309b6 0xf9c44389830065 0x7fc18082c48067))))) (q (q (q (q (w 0x476161811c85e7 0x125424d81ff086d 0x281c155836486db 0xa1c3d542ab8436) (w 0xbbc44c43658efa 0xede30c8276875b 0x7221ddc28713a9 0x1bc44c839f1436)) (q (w 0xbbc35382330dde 0xa8a037c28d0586 0x152439743db820a 0xa344d043e38ac2) (w 0xff627887ea87db 0x14a43de821902b5 0xa6c1f483fd0f52 0xe2408085508803))) (q (q (w 0xc6a080c155054e 0x4021c4c2c30812 0x235c00e89010802 0x16642cd8635112e) (w 0x85409683ed07c6 0x100648084008807 0x100413481ff03c5 0x4b41f683e30806)) (q (w 0x78e09687e1042a 0x48c37183df11b9 0x4b40f1845507f6 0x98c2fa82a68247) (w 0x78e0ff86350602 0x78e0f185990aa9 0xfa410c852902b5 0x100423d87c48803)))) (q (q (q (w 0x78c1fe87a90536 0x28cc10a83ed07c6 0x3ca0f1c7e10246 0x5ec19d80210192) (w 0x121424484170502 0x165c33688c30bde 0x32605b82190c1a 0x3ce46788f504c5)) (q (w 0x139c2c6802d0a8d 0x236420382d301e6 0x8540f1810306b2 0xc72016c69f0246) (w 0x1fa2079c15505f2 0x78e0168123825a 0xd8a140c02d0fd1 0x166c2b388cf11ea))) (q (q (w 0x15242dd872f0dc6 0xc7610a88d905a6 0x20543e380c90f09 0x251414d87b30193) (w 0xa1c0ad433b87d2 0x1ec4525878310b6 0xfa419d806f08f6 0x1fdc016894503c6)) (q (w 0xc740f18579005a 0x236446e406f8502 0x1214133433b842a 0x92432181d106e2) (w 0x86405b88c7011a 0x4141048304811b 0xe7c153430583fe 0xa340c9831f0602)))))) (q (q (q (q (q (w 0x2343c2436383fe 0x1a8c33387b30f8e 0x251440a82e30172 0x1c6c14d85510226) (w 0x167418283630fee 0xb4c2bc806f0b7a 0xcec2a8821511b2 0xb40f18281063a)) (q (w 0x2ea016c6690d3e 0xb8437b406f894a 0x17ec46680bc811b 0x227418f8619073e) (w 0xa3410a88d905a6 0x238c3f485550b36 0x2ee2aa85990b3a 0x1fda089c6210aa9))) (q (q (w 0x1a7c05d881508f6 0x44c09180bb8226 0x78e24f83228227 0xa0636589531096) (w 0xc8c3ec847b0239 0x1fdc22288151262 0xb41f188030d3e 0xf8c14d87c70246)) (q (w 0xa08ec113029a 0x210441d8a010556 0x1a8425184a1110e 0x1fc41c083230d46) (w 0xa9414082e10dd2 0xa6c36589531096 0x1f240f188168007 0x1c6c14d801309e2)))) (q (q (q (w 0x48c4d880128247 0x1b2c38d80b10006 0x17543d940038536 0x146a009c9450f8e) (w 0x4bc1a686a10662 0x56a091c49f0cde 0xa6c01686cb10b6 0x1f1433487b10432)) (q (w 0x48c40b84f10226 0x4c1f385990536 0xb42aa80030626 0x44c08e86690d3e) (w 0x10244c8801c8027 0x202091c2c30712 0x200c091856b027a 0x167400182090026))) (q (q (w 0xb42aa869f0b32 0x44c334811d042a 0x1f2419187da8007 0x18fc22187bc8027) (w 0x40613781008103 0x1fa431a80f7003a 0x1a7c2cc859b08be 0x4b410a802d0aaa)) (q (w 0x297c383414d8006 0x20437941e3928a 0xfbc509806f0cce 0x1e1a037c71b0536) (w 0x262c27887c9011a 0xc6a040c71b0536 0x1b8c16e83df05a6 0x15642a981550b9e))))) (q (q (q (q (w 0xd340c28521142e 0x78c040867100de 0x44c50982150e36 0x474001812d005a) (w 0x1f8c0a684a507de 0xc0968669005a 0x18d407b812280df 0x18dc2ce8599042a)) (q (w 0x1bc53c845f0fd2 0xe0168003025a 0x56a037c1470da5 0x13c43e6821912f6) (w 0x1ff4473806f104a 0x53c34f829b0f72 0xc01681470cd2 0x189c3fe406f8176))) (q (q (w 0x258a040c69f002e 0x864278860d0c52 0x1f3441287b9071e 0x1bc04083ef1036) (w 0xb436580bb0006 0x251406487f6811b 0x24cc47a801c8193 0x231416980c90dce)) (q (w 0xa6c1f7821511b2 0xb9c34f802d0d96 0x2ec0378081011a 0x1d34118406f8006) (w 0x1bc3f48933115a 0x1fc2037c02d011a 0x20040a3869f08f6 0xb4334806f1012)))) (q (q (q (w 0xacc3f4402d8006 0xb409680030fde 0x9d408482a68007 0xd6436f8307121e) (w 0x36c058402d827a 0xc015855500df 0x36c185402b802e 0x29140018a470006)) (q (w 0x1a7c00b85490056 0xc06d87908057 0xbec456879c8103 0x722040c0030102) (w 0x28ac18d816b0426 0xeb400f839f04fa 0xb0c17786a70466 0x1e72046c02b0102))) (q (q (w 0x25d447f8911112e 0xc6c10981c902e6 0xeb41cf80471456 0xb0c17786a70466) (w 0xc046802b0102 0xc3cd402b8cd2 0x206001879c808f 0x11c001847b0f29)) (q (w 0x2362a48a44808f 0x291415081050aa1 0x2ee16185550b3a 0x20405d88970811) (w 0x15542cc80db0162 0x2060018047028e 0x1e3c3c687710f2d 0xac04080030f3e))))))))) (q (q (q (q (q (q (q (q (w 0x1ba015c0030f2a 0x51c2aa802b011a 0x19a434f8003008e 0x154407f801c8057) (w 0x1e4c5228a35027a 0x1a9c1d685990f3a 0x56c10b88d30c6e 0x13c41f48451016e)) (q (w 0x1e3c3c687950ee6 0x11e00188850f3e 0x56a037c1550631 0x1dcc040c451016e) (w 0x1e54278821907d2 0x99414d879f0f1a 0x402023c003008e 0x1e4a046c5550b36))) (q (q (w 0x1664046879d03ea 0xac00180470aaa 0xc042879c8057 0xe334869f0056) (w 0x295c0798515142d 0x8540c884d3051a 0x11e00185dc8057 0x124410e821f004d)) (q (w 0x1dcc046c081010b 0x1b9435182b50486 0x13c43d089d30b5e 0xac02380030532) (w 0x1e5401588850f3e 0x23ca023c02b0f1a 0x10c3c980bb842a 0xc3d04047808e)))) (q (q (q (w 0x32423f87948193 0xec0aa814904de 0x65c0eb86b901fa 0x25fc2c2861906a6) (w 0xf8409e851b0d2e 0x1e4c34c856109f6 0x76a023c0470d32 0x2429740fd84de)) (q (w 0x88c34482b9039a 0x7a43518221044a 0x124437285af10b2 0x1e940df80d1091e) (w 0x1eac3ba87ad054a 0x1edc36a89a30f6a 0x3fe001829b0532 0x1e244df82190101))) (q (q (w 0x40600187cb1452 0xdc420b80f10119 0x231c44580b70c86 0x1dda046c5af0d46) (w 0x2343c3877f0ee2 0xad415b848f04ce 0x6fc14d86e505c6 0x3c614d82990202)) (q (w 0x1e5450283130fa1 0x4063fc87fb0a7e 0xa6c14c80ff01e2 0xc540ed40f18006) (w 0x10143d38561006e 0x1a840de84951082 0x3442d780d5122e 0x1dd43d682a50f4a))))) (q (q (q (q (w 0xa6436a87b90f56 0x35602380f10536 0xc3d08a570fd9 0x296419283c281ff) (w 0x754106805d02ae 0x13ec1f0895b0d86 0x66c02b41138ac2 0x1ef43f1848f0baa)) (q (w 0x221c171847f0226 0x124435083af1082 0x16bc35188ab0db2 0x158407f82990536) (w 0x15e06a804701e2 0x3c402b80e70f45 0xc4c3ca4057808e 0x16bc35180110fa2))) (q (q (w 0x35402b87fb01e3 0xc023829b0532 0x11c21d87a8808f 0x35600187ec80af) (w 0x123c26e808d04cd 0x1aa415a82b71186 0x6fc14389050dca 0x3fe21d80d50ef6)) (q (w 0x10ec07f86990f25 0x10ec48080570fc2 0x9a41e54057808e 0x1edc23f87a901ff) (w 0x47602387ab0006 0xfa413488390fd9 0x1e2410c808107ca 0x48e00187cb1452)))) (q (q (q (w 0x99c41c808d0ef5 0x11fc247826903fe 0xb8c37282b5056e 0x23614d8123037e) (w 0x24041ac847f07b1 0x11c091808d0882 0x23608e80570536 0x48e00180630fd9)) (q (w 0x2041b8848f04cd 0x169410b891d0a0e 0x1b64248864303fe 0x1a8c45588c708fe) (w 0x2dc14d82e30b5e 0x16b4091877b09f6 0x18c480811d00ae 0x2060018047011a))) (q (q (w 0x2402046c0030201 0x4063ca808d0396 0x20408080630fc1 0x11c02b829b023a) (w 0x190c1f580d2808f 0x231c1748667091e 0x86c0ad40578432 0x1e243ee8287016e)) (q (w 0xfa423f80031452 0x133400b82e70103 0x269c14c40d3828e 0xd9404641018ad2) (w 0x40400b82e701a6 0x7fc21c4047808e 0x3bc065408d84d2 0x16bc35083af110e)))))) (q (q (q (q (q (w 0x159c0a9815c8197 0x295c29e86b90ab2 0x1eca069c4bf042a 0xc40f4101808e) (w 0x271c36c8084823b 0x1a8c44588ab044e 0x200c14380c507ce 0x21614c811d0f0a)) (q (w 0x290c27684e111ad 0x632091c45907c2 0xeec0b4820b0082 0xd5406380e1003a) (w 0x2342a2893706a2 0x11fc3ec81ff07b2 0x1a8c35480111186 0x1e743c284510596))) (q (q (w 0x15a020c459023a 0xad415b80d3128a 0x8641658a070d46 0x208437a87c7016e) (w 0xa6c08e879d0f0a 0x11c2d680850082 0x11c3f480030202 0x41435c81a88083)) (q (w 0x2de2288784810b 0x11c020813f0f39 0x11c3fb80470fd2 0xc33b87b68083) (w 0xc4d587a0808f 0x1f7432287ca8203 0x121c42d412d8006 0x1b642488027082e)))) (q (q (q (w 0x87410f8101025a 0x11c2ca821b0432 0x16bc35188ab1116 0x123c01140278082) (w 0x104080402389e6 0xca402580048203 0x199c0198a6b01de 0x111c17e81ad13ca)) (q (w 0x1a8c49f89bf100e 0x16bc35083af110e 0x160018819104e 0x281c0bd83030295) (w 0x20bc3c487cb14d2 0x20640028359036a 0x231c4408047104e 0x40402085af0d46))) (q (q (w 0xda002c003004e 0x216450a40338ac2 0x13d4011404b8006 0x28b420880568047) (w 0x8c333804b036a 0x40400284910db2 0x22ac46380271102 0x10402385af0d46)) (q (w 0x5c0358080800b 0x1040238005028e 0x27d2002c0410af2 0x10400280238006) (w 0x1fec07887aa800b 0x1042bc80050006 0x134c27e804e800b 0xa1c13f8785004f))))) (q (q (q (q (w 0x104023829b12d6 0x9c3fb4047800a 0xa6c02387ab12d6 0x201a002c00504fe) (w 0x260c37e893f0792 0xc40c8827110e 0xc00287ec808f 0x10602080051472)) (q (w 0x1ac42c683c10ba1 0x2ea025c569042a 0x143f0404f8086 0xa3401340058082) (w 0x256c106801c804f 0x274402284e706de 0x9c027404188b6 0xc2202bc78d004f))) (q (q (w 0x1e9c38d82e10266 0x6fc29f8561006e 0x221c3d287b70a7a 0x1cba040c0031082) (w 0x14f40df80bb8ac2 0xc12380a281e3 0x21fc06f84e68147 0x40652b810307fe)) (q (w 0x1e3400280a30f51 0x40e29982a28147 0x20425f86a105ed 0xae2040c7a90a7a) (w 0x52641d852d039a 0x7440e681cf0a25 0x5240af865904ce 0x1420787b51346)))) (q (q (q (w 0x6b403441498daa 0x1eb404788e90c0e 0x260c0a4852500c6 0x1a143448887075e) (w 0x16bc37286a30d42 0x1ec43a4848b091a 0x1dd43db8005048e 0x1e9404080030f52)) (q (w 0x1e3402b87b90146 0x10423e879a80af 0x1400187a10f26 0x1ad42f589bc80d3) (w 0x21fc22b81148103 0xa4403808f886a 0x9c3e580050f12 0x402014c0031032))) (q (q (w 0x1a5440340a388b6 0xc52b80a30ab2 0x221c1d787ed0052 0xc03480050d42) (w 0x113405188068053 0x16bc3f6878914aa 0xc03480050052 0x40622687888053)) (q (w 0x55c39786b90fd5 0x171c18d855902be 0xabc1d584a70812 0xa2c13381f90336) (w 0x91c37080890f7a 0x3c42da84810552 0x120c0028027042a 0x1a8442088870293))))))) (q (q (q (q (q (q (w 0x52e35188ab0db2 0x53629e8377037d 0xe342e2847d0451 0x1a841d78887072a) (w 0x11f43f34153804e 0x52c0028153011e 0x52e014805700d2 0x21c446b80df0871)) (q (w 0x158449d81250576 0x91c509412587fe 0x221c36c814882a7 0x4d407a41499082) (w 0x15640d883a5040e 0x13c410a852b0a5e 0xb843e7846b01eb 0x52445582d505ba))) (q (q (w 0x86407886870c06 0x1fac27880270f7a 0x1405183fb024a 0x81c0db85568293) (w 0x139c287801d074a 0xaa4204831b02aa 0x52435785b50112 0xfec051816f024a)) (q (w 0x1410a80f102a6 0x28e2d780030882 0x2ce059811510fd 0x28c36584410e26) (w 0xa40348057000a 0x1fba014c14b0b5e 0x206a051c005048e 0x28c001882708fa)))) (q (q (q (w 0x2ca014c0690052 0x1043c9406988ae 0xdc3c840a3800a 0xde29e81bf0ac2) (w 0x127c32d82d70071 0x46c1cc81ed0522 0x90408f86668073 0x1c0a059c1790a0e)) (q (w 0x2cc289859109e6 0xe424582670cba 0x1a1436887970f36 0x1b6435083af110e) (w 0x1a8c45585b50236 0x32401b86cb0b5e 0xa402b8005081e 0xf6a01bc0a301b6))) (q (q (w 0x152c35c82f10386 0x1e4a01cc03305e6 0xde01b8005011e 0x28e29e8033037d) (w 0xc00282470fd9 0x55c35c850e81b7 0x3d418d83110fd6 0xe5c3bd885305ba)) (q (w 0x16d404482a903da 0x22ac34488410db2 0x85426c86a30d42 0x16ba07ac2190dc2) (w 0x1f8c3de80f51426 0x2fa07ac247081e 0x23427185f507be 0x5bc22a812507fe))))) (q (q (q (q (w 0x9c07880f504d2 0x23606d800503f6 0x14bc2ad8179019d 0x2fe278852b0a26) (w 0x1e243a880dd11d1 0x156400188070f96 0x221c42083af0b8e 0x1b2c49f85af0d42)) (q (w 0xc02067c003004e 0xd6443f80fb0232 0x1fb406dc4351252 0xdc0468005019e) (w 0x33e00180570052 0x1eec2f8802f11a9 0x1f5c3e98a0b0e36 0x9c0df80a309f6))) (q (q (w 0x1b2c2d786a1110e 0x9b44268816805f 0x1e0c42980d1017e 0xe6401387c50432) (w 0x20040f6819b072e 0xb8c002840f0f8a 0x221c3448685004e 0x16d436c86a11082)) (q (w 0x1a8c4558011005e 0x2fe04686cb0b5e 0x172c0d6812b0735 0xef206ec9870eee) (w 0x13ec01986b905b6 0xee424e87d3100a 0x22dc2e382dd0ab2 0xd1c15680550942)))) (q (q (q (w 0x8406e898303f2 0x1a841d78841110e 0xaa435486811186 0x9c171828b04ce) (w 0x4401785b5056e 0x1b2c2d786a31156 0xd6c082810281bb 0x2014019854b0d72)) (q (w 0xb741dc849d0fa6 0x15425088b70b8e 0x260c0fc8347055a 0x99c14580dd0f7a) (w 0x16d415b80bf0916 0xebc34086d9005e 0x22ac00888871082 0xb8c35186a10d52))) (q (q (w 0x140fd86cb0b5e 0x1faa017c027011a 0xa2c02a80890072 0x8644c181f91102) (w 0x1b64245848d0f7a 0x22ac46388871082 0x36c01386a30d42 0x1c4c2d74033800a)) (q (w 0x36c0a687e70066 0x2340028215005e 0xdc0148057019e 0x91c019c7a3005f) (w 0xde01787ef000a 0xbb40f781eb02c5 0x193416680b30256 0x84133878b049a)))))) (q (q (q (q (q (w 0x13dc33383f30916 0x210446182b5056e 0x281437284f10432 0x53c35186a10d52) (w 0x6fc41287cd1012 0x39c0d580db00fe 0xa402b80050066 0xdc40d8701104e)) (q (w 0xbc3f78003005e 0xc07c88068043 0x1a8408085ae8053 0x1f7401483ef10ba) (w 0x5c5148147099a 0x15a439740298006 0x217410c800e805f 0x16bc35186a10cce))) (q (q (w 0x1c5c403898f07de 0x28a406480290fda 0x51c0028569002e 0x3e001802105ce) (w 0x278a014c2b30041 0x5c0df847d00d6 0x2043cd4033828e 0x8417380290066)) (q (w 0x1c5c3894037801e 0x1ad42f585af0d96 0x8400285690066 0x3e00780370052) (w 0x18bc26440218f3a 0x207a014c2670106 0xa2019c003001e 0x1b64241821f0902)))) (q (q (q (w 0x1a2400889e50cce 0x256a014c1bf1156 0x1af434a87e90ab2 0xde4a283ef0052) (w 0x256c1cb85590a55 0x1b642da87e903da 0x6fc26c88ab0d12 0x3c1fa85ae8073)) (q (w 0x12940d6803680af 0x1a8c3508039110e 0x208440e880300ae 0x1420786f50f66) (w 0x8410a8033001e 0x79c2358028806f 0x3dc2ac857f0a56 0x251434487e912b6))) (q (q (w 0x171c24a86fa8053 0x1af43f4895b0ab2 0x8410a80330052 0x1bd4002803708aa) (w 0x3c40e88210f66 0x9a437d87e88053 0xdc00780050052 0x48c06980568053)) (q (w 0x208401480210fd2 0x1fa2010c033001e 0x3c010879d027e 0x221c0778a308043) (w 0x16cc2894029875e 0x47c0bc8245067a 0xa42c8859507e2 0x6b414882670cb6))))) (q (q (q (q (w 0x221c246848b0db2 0x1a8434288ab118e 0x1b2c40185af0d46 0xa637a88151262) (w 0xc8414682ef0d65 0x1bd410c800d0f8e 0xbcc35d89ea801b 0x141c23e8249015a)) (q (w 0xa440068667128a 0x122c24686d90fb2 0x1bd445588c70022 0x1fa422b879d084e) (w 0xde35180b8801b 0x1ecc0148815001a 0x14207800f0042 0xa841548a36801b))) (q (q (w 0xc84464823b01da 0x25c06c83f908a6 0xb74175808504da 0x1540298327103a) (w 0x193c309829d0b2a 0x21043ec86f50516 0xe635486810d42 0x14fc297832b06f1)) (q (w 0xe405c40538b22 0x61c0d9805300ce 0xa2c346862b0d12 0x4413386610c5e) (w 0x34463847d000e 0x2054245848d053a 0x109c45586d90dea 0x3c01087b30052)))) (q (q (q (w 0x1aca003c005081e 0xa34177836d06a2 0x280442180b88073 0x1c0d680390f8e) (w 0x1e7400887d90b2a 0x205400687e908ae 0x3c01087b30052 0x2e2002c005081e)) (q (w 0x8400286bf0bd6 0x3c4108037001e 0x2f2002c0330042 0x7f4204830104b2) (w 0xdf2003c0850542 0x170c0a3400d8a96 0xc0078021000a 0x3e00187dc800b))) (q (q (w 0x209a008c003100d 0xc40c40218006 0xce00187fa8053 0x1f2a01bc0030f11) (w 0xc37e40398006 0x15600182d880a7 0x283a02bc0031391 0xc49f40678006)) (q (w 0x206001882280ff 0x2572041c0031451 0xc4dd40898006 0x25e0018200811b) (w 0x2952036c00300d9 0x1ae439740038006 0x96411d8348815b 0x2ce04280bd0472)))))))) (q (q (q (q (q (q (w 0xc0444b81ff0659 0x116427540b98c6a 0x2f60aa83e10976 0x11641ac816110ad) (w 0x20ec3e940bf87c2 0x1e12067c10f0d2a 0x34e3d98005050e 0xd441aa86191419)) (q (w 0xc04049819281b3 0x24e06c8457125a 0x34c14d80271109 0xb942e54005800a) (w 0xd9c00e40278956 0x11fc3fa40d38722 0x8fc00240db88fa 0xb441e0836881bb))) (q (q (w 0xd1443b892d01c6 0x8ac03a80d90126 0x1e743f4800508ae 0x142d5852681cf) (w 0x1407387e90262 0x112c03240e78f3a 0x1fa401283e100b6 0x39c22a81a30b56)) (q (w 0x235a032c00507f6 0x16c01f868b0406 0x68c2d580610aee 0x167c14483fb08aa) (w 0x22e430c403f800a 0x1e7201fc455007e 0x9641e7406180ca 0x39e24387f680cb)))) (q (q (q (w 0x474076c061102a 0x14f402681be81df 0x142cf828901e6 0x2bc46b843c809b) (w 0x64c22c80d9017a 0xa24115879d0fd2 0x2be03080ef000a 0x280445b81330739)) (q (w 0x884443884103e2 0x2f63ec87c705c2 0x2f205bc0b70fed 0x2dc2d786a108fe) (w 0x2bc03084270fee 0x47441080ed09b2 0xc9c2a5858680c3 0xf4401381ad0b12))) (q (q (w 0x123445588870ab2 0x24c435186a10c0e 0x1e1401280c5102a 0x1d41ee805b0726) (w 0x7ec3ce87e9042a 0x8ac47585ab1006 0x16da013c0050512 0x1d41c5805b004a)) (q (w 0x23ac013879d0fd2 0x14144822b0b56 0x29640aa85d2804f 0x125440e859f09d2) (w 0x32c2e585c90aba 0xcdc1e88491069e 0x1a8440a88ab110e 0x121c22283e70d46))))) (q (q (q (q (w 0x9c3fb812f091e 0x1f6437a88211006 0x242013c00500c2 0x101202dc00508b6) (w 0x1e14057c0c51086 0x1843ec87c71006 0x9e08e8821004e 0x1861d483870845)) (q (w 0x55c2bb83250c31 0x166002828900b2 0x1e743f4813f0b6d 0x1fda013c027028e) (w 0xec43eb40b788fe 0x9c08e40bd8f76 0x31646d8434804f 0x4f40c081dd02b1))) (q (q (w 0x16ac05a8141106e 0x141158289031e 0x14f436281be8197 0xaa416486e507ba) (w 0x1406286cb0196 0xd3441f842881db 0x171c48a88e90ab2 0x1de450587bb0fa6)) (q (w 0x220c3bf40ef8fbe 0x3ce3c587830eee 0x280414588b7055d 0x2604245848d05c2) (w 0x20043e0830d07a2 0x221c35188ab1012 0x1b2c2d786a11082 0x4c1df878e81eb)))) (q (q (q (w 0x12340d680510ab6 0x261c1e880310916 0x1a8c45587cd0f8a 0xebc07780f30d02) (w 0x137435088871082 0x1b2c2d786a91186 0x1401380ed011e 0x14bc1da82ae8027)) (q (w 0x6e414a828b0a5a 0x209424585b509e2 0xb7c24686d3037e 0x2bc42989e11036) (w 0x3d400980d10442 0x230c26e80ef01e6 0x1a244438841075e 0x1a8c35086a91156))) (q (q (w 0x3b404786cb0b5e 0x16640164013804e 0x175c1258166805b 0x101c06d802d024e) (w 0x8ac144818f036a 0xec0b3402d800a 0x24ec09e817706a6 0x8ac144818f09f6)) (q (w 0x188405a4031800a 0x35c1534051800a 0x1141b78167003e 0x16d411a82a900a2) (w 0xa240c781bf01b6 0xc4016845d0456 0x1a8c455802d800a 0x146002809b0b5e)))))) (q (q (q (q (w 0x36c05ac1ff0605 0x9c0468067145a 0x9c02885790b5e 0x2bc51640678026) (w 0x3bc07980f5011a 0xebc46184dd00ce 0x1a8435488871082 0x4c02885790b5e)) (q (w 0x9c4fb8013804e 0x8a4233899680a3 0x11f405e8221102e 0x1a8c35083af0016) (w 0x51c04786cb0b5e 0x4c00b802700a2 0x2e009814701b6 0x96c0b381e10289))) (q (q (w 0x8ac144818f024e 0xbe40374013800a 0xaa4009859902ee 0xa2401881bf0dca) (w 0xac020843b0532 0x4e0058027000a 0x14020803d097d 0x2fc1c188d680a3)) (q (w 0x1f4436b87be80cf 0x55c23f81db0ffa 0x158408983390d72 0x332037c06700a2) (w 0x2360028a570666 0x277a057c15501f9 0x84c02e801d074e 0x143c4ad8055041a)))) (q (q (w 0x57c06740bd89ce 0x12043fc82670ffa 0x2f409480af08fe 0x23402287910562) (w 0x6fc372811b0552 0x1aa446184dd00ce 0x16bc350888700de 0x2c00980510136)) (w 0x9c1598005004e 0xb8016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115462278168666),(1,15033401433),(2,180),(3,71032324948170447512813658),(4,337809006997422084),(5,110513401864248),(6,1058461374911832154),(7,12483264570),(8,14362312790),(10,9371954896378042433595),(11,2089195),(12,878288799226093659),(13,8781708638260426989659),(14,13825851550),(15,14362566807),(16,17046683772),(17,15436873813),(18,73752776990707731796426908),(19,15436562488),(20,15033401440),(21,1040455222471090345),(22,114856476268074703663849597),(23,140203572125865),(24,129208120058039),(25,14228095060),(26,8523418180336443785367),(27,1015832),(28,12214829110),(29,873798943896756375),(30,1067480119575486633),(31,123709488275639),(32,1040455223276544168),(33,1638537),(34,1376393),(35,124830962830123879337992247),(36,959369537115201700),(37,1148544913606508713),(38,1013410533284487277),(39,127007016280233),(40,127008694247625),(41,1015813),(42,15906717853),(43,837769594772881471),(44,123707340333146),(45,123709353959586),(46,13691617436),(47,140203236073635),(48,40546241047532328933656812379624980570),(49,129208120172745),(50,71939757236698559762972762),(51,127008694264009),(52,9371986444118107267273),(53,17114652859),(54,8338874183901965951125),(56,959373385405841557),(57,968389381894693023),(58,959378882964111529),(59,8633923006042299736223),(62,17113784417),(63,1144037465016729695),(64,128657894572138),(65,15704490083),(66,129205166891098),(67,11476992165),(68,123159530881078),(69,1058448727910678691),(70,1040455222471131305),(71,127008023158985),(72,972894630990749858),(73,7933059328928938008666),(74,2089175),(75,206720400851032),(76,1076487316816961705),(77,127007821570137),(78,14228349077),(79,8781690634858846052552),(80,954879131828789412),(81,1040434326649282650),(82,100067571908759),(83,15436529721),(84,206723622551640),(85,63475763668198435427893396),(86,130857655672988),(87,1013427578130915418),(88,16443195450),(89,8670969629222104424538),(90,513184195318945621861220211860780389695543),(91,126458065297499),(92,8523413693779649306714),(93,129758144553129),(94,8634116681718541041800),(96,8302007727799081017513),(98,1040449725718405303),(100,1376380),(101,8523404685481822617783),(102,103366241099936),(103,945862964699620292117985607771),(105,8670983140020919320666),(106,1638524),(108,968384434159411369),(109,123159530414171),(110,53),(111,968380583385489559),(112,968380584794800279),(114,100066162565269),(115,126458065297505),(116,70729097265500169579045018),(117,122609909285015),(120,127004935430253),(125,1040456322922045591),(127,1040455223410761818),(131,73753145925573260652855445),(132,873787398823305306),(133,102815008776282),(134,873801142919979098),(136,14295916706),(137,1058472921126215770),(139,38094992005958829986393035112857165869070951038980),(142,1884284),(144,918833841128571028),(147,604178819028922218022511591575),(150,1040424430977105974),(154,13691756731),(156,1062976518270394537),(158,127008761307337),(163,2089050),(168,4685882870122777395256),(178,819750800968704165),(179,113261980065942),(182,9002853380617925836948),(184,927844889882189994),(186,589330793588317015027100459184),(191,828761848849703048),(193,604185771422426768303044575396),(197,1040448626072551593),(199,1040432681274720419),(201,100617260753065),(202,8523323606392395554974),(204,9002853380617992880276),(206,7527127365519842476188),(210,1013424827271553160),(218,1040449724912951465),(221,8523341629039725543619),(223,15704498285),(224,140200014946473),(227,102266125508775),(233,1040448624528892073),(236,14020579461491594338364),(239,130857387548867),(242,1058448728917385385),(249,9408879919618994905257),(251,8707903644818099069097),(253,14295916634),(254,846779546229661850),(255,14430134362),(263,1040444775902650537),(264,963871487609348259),(276,103371422682266198575136859),(279,13020602547),(282,14161297498),(283,129206375243866),(286,113813212455002),(293,122609976598618),(298,6973684508163130433672),(303,9002826357370692862100),(305,69823731224007185723441302),(309,123710025097306),(312,11437553315291882373142),(313,589329282357246513795758022839),(314,122609976205402),(315,69823399110542519138967730),(317,855784545857093782),(321,112713566543962),(331,116012101099610),(335,113813078171738),(339,122059884806234),(345,17114652897),(348,22971841336692315527544836),(349,130857387237539),(351,64382458077957500022628501),(352,122059885199450),(354,8670969629222037209178),(355,112162871140533),(356,13691756725),(359,7010577996310549627037),(372,1878054926387961875),(383,945866984905678938),(384,122609976328282),(391,1144028117624897718),(393,116560783286356),(401,4685896381469670441015),(407,1013426476941566042),(417,972894631259185314),(421,130306356609221),(432,8523418196830393524400),(439,1040450275071565960),(442,115462277685338),(445,589327771199949475862355165379),(447,8707921672961913077850),(450,1040449174016286883),(453,959382731456176297),(463,15033704603),(465,8671010159969147633827),(471,3383639),(473,3481963),(475,8523364149235744694450),(482,7527113854721564467354),(502,1040441477367726249),(507,959369537115201699),(515,14430134434),(516,13825990843),(526,1058472919918264490),(536,972894630520987810),(549,968391031833305283),(566,122608902725799),(598,104466155479210),(607,129757473218729),(619,8523328119890110709896),(627,16040911006),(636,1878059873988960291),(652,1040432681140428963),(661,1630371791967707210),(669,8523323604743463616648),(699,1013422079096586421),(700,15034122329),(701,104466222588073),(731,126458870603867),(751,8781690623862655754398),(752,8670987645269411512482),(780,13825990839),(785,8523364145387386757278),(786,123708883976353),(794,127008761045161),(800,3449143),(802,127006143865001),(803,1013420430366113928),(818,959369537115234473),(819,229254751731762),(825,3449175),(826,77077802691065819533222057),(830,855787295441494176),(832,3514721),(836,3416427),(841,12617996332616565317657),(850,1040455772562514078),(860,15906726044),(867,17114603703),(868,112162938200233),(869,15034138713),(871,1071983718196240547),(878,519993456080634109460114260118),(879,1040455772562571422),(882,563009332955283512),(901,1040456322788008085),(905,15034024025),(913,116561320050837),(917,8523418196279563821224),(919,15973843113),(922,123709957996703),(1044,129208120066218),(1054,104466155479194),(1066,127007486189734),(1068,441400597942829106),(1076,8523413693781192990903),(1080,8523364145386782736542),(1084,3137917),(1085,1040455773166575782),(1091,3383679),(1094,1071983718196240553),(1095,139650191573049),(1096,1058449279075770522),(1098,101166412513416),(1099,127008761372879),(1101,1040449724778799287),(1105,104465887043734),(1108,140200283381914),(1113,12215189561),(1114,70729097265500169176367258),(1128,1071983720075550921),(1130,1720444883154165822),(1131,123710025162926),(1136,1098981125765111972),(1137,1040455771018903721),(1141,959367887847833757),(1147,103366643867802),(1152,14228717657),(1161,1022418282630906004),(1168,68312057364085944201273480),(1172,1040453574143418569),(1173,1099005316765753507),(1181,15772475590),(1193,1008923978503028819),(1197,130856984846512),(1203,846779546430947482),(1204,1058450378654703779),(1231,9002929941811993845908),(1236,127005875413161),(1242,130857387614403),(1249,1008910782753538203),(1254,1099002018566676628),(1261,123709555318944),(1276,106663500767381),(1278,1008923978503266390),(1281,1040432680737775752),(1289,14362935385),(1302,1008922876978372662),(1303,1099002567986700469),(1309,123159531028605),(1318,116559172567189),(1319,69823804983961882663174339),(1320,1013413282399461533),(1323,130856984846505),(1328,103371053540188905022332950),(1333,1860056470931546191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2437642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1411a817d0141 0xd141e983a88027 0x8ac1078075047a 0x1b4056406f800a) (w 0x8bc06f81090156 0xaec49d89b510e2 0x7fc2b084fb0c6a 0x2c0138793000a)) (q (w 0x158401e872e80db 0x27c41440a1800a 0x15340218895038e 0x158427d828f0176) (w 0x14036800b004e 0x1e4a036c00b0f26 0x27e013800b0176 0x2c01380a10f25))) (q (q (w 0x1452880da8143 0x1ae416480a10f26 0x1b4005809f0a96 0x74c013406d800a) (w 0x2734389409f800a 0x27c15482550dca 0x1b40df800b0086 0x27e00282150b56)) (q (w 0x284c37282a90271 0xf403681bf013e 0x1e4c00280270016 0xc3c29d409f8016) (w 0x3342bd804302aa 0x240437282a91476 0x1b40df800b07da 0x854013828f013e)))) (q (q (q (w 0x226c139406d800a 0x2c0368792813f 0x286517800480db 0x228c21f82f90c45) (w 0x14144822b04f2 0x1401e802e8157 0x1e4c159804a805f 0x2e036800b004e)) (q (w 0x8ac44b886904ed 0x282025c0050512 0xa24037806d8e56 0x1be00281fb0b56) (w 0xc8c24a892900fd 0x8403780390006 0x10625f804080df 0x1cac1c281110141))) (q (q (w 0x16ac14480c503ee 0xc19140a1800a 0x1bc24d80a10072 0x3c01380410052) (w 0x1b2001c00b0042 0x10600285ab0512 0x9c001803d0191 0x2aa001c0050016)) (q (w 0x35200ac0150602 0x52001c00b0006 0x8d402581b5006a 0x141158289031e) (w 0x23545358116802b 0x20c00a801100fe 0x8402982650062 0x11a01ac8870052))))) (q (q (q (q (w 0x1a0401a8039016a 0x16bc35186a10d52 0xd601980210af2 0xe4015c02b0191) (w 0x20c00888590442 0xcc01a811301fe 0xa623d8028806b 0x15c03381510021)) (q (w 0x9c01a80290056 0xc0198021001e 0xe00580d50016 0x35400281f30191) (w 0xfbc04a80108043 0x101c21b402b828e 0xda01ac3590cea 0x17c01a8011089a))) (q (q (w 0x1a8c2d780c90882 0x20c2b4802b0cce 0xe411080d5002e 0x3c01380030042) (w 0xd141b440038016 0x192005c07507ba 0x29344fc400f8aca 0x1541d0829f0242)) (q (w 0x3c10a8589079e 0xf1c160400f800a 0x38c00e83d7001e 0x7fc0498301087e) (w 0x1406c822b0326 0x1422b800a801f 0x8ac06c800f01b6 0x2e3ce87e9000a)))) (q (q (q (w 0x3e3e282850f05 0x2c008c0a70005 0x5e14182fe8017 0x1d41a28423057e) (w 0x141c585ab0456 0x62400b80708043 0x108c0108257034e 0xe2c2d58215068a)) (q (w 0x5e002822b00ea 0x5c23082110685 0x39c002822b00ea 0x2054005800304fe) (w 0x2e00885b70f3a 0x14090809d054d 0x8411e82c08043 0xa143be402780b2))) (q (q (w 0xd623f802b8f7e 0xc13f80170fd1 0x841358618802f 0x8600280590d92) (w 0x1abc44383750b8d 0x14e00982a90b6a 0x15ec30c826b004d 0x4c01083a100a6)) (q (w 0x1452b8559097e 0x85402680170fd2 0x2c410800304fe 0x30422d87e8802f) (w 0x2c00b80b7000a 0xc3c10286248017 0x1416486c9019a 0xc00580a6802f)))))) (q (q (q (q (q (w 0x12a005c11d0f3a 0x3141fd804f0e56 0x13a010c00504fe 0x11fc00a4027836a) (w 0x9c01087910f2a 0x9c3c980030016 0x8ac1db40158016 0x540644021800a)) (q (w 0x1200ac00b004e 0x444020404b9352 0xc025827f070a 0xd82020c00b002a) (w 0x83c04c888d10aa 0x8ac0c888e3042a 0x29843ca404b800a 0x1ad40b38673018e))) (q (q (w 0x14025802d06de 0x1e6c22e80450f26 0x10400580150096 0x2c00a804b0192) (w 0x2c00a804b0f46 0x15dc2cc837a802b 0x2ac04f812701c2 0xd7c25b86cf080e)) (q (w 0xfc01380210ad6 0x191a010c0050456 0x15dc01d833f06a6 0x2f403c82f902ce) (w 0x1143c980050062 0x54010804b070a 0x56005800304fe 0x92a010c5190009)))) (q (q (q (w 0x139c2ef402788fe 0xb423f8274805b 0xda013c359004e 0x98a018c039050a) (w 0x135a013c407004e 0x1664489899f0342 0x1e409e885501ca 0x1f2201bc005042a)) (q (w 0xecc29580b104e2 0x1adc1b9825f0c82 0x7640dd81a10d6a 0xaa40c2833f1242) (w 0x21ec2ac819d0e46 0x3ec4da82cf0cfa 0xb40a180df026e 0x85401380c7006e))) (q (q (w 0xc413f8021080e 0xc015806306b2 0x11fc1804027800a 0x14ac23e8816805b) (w 0x1adc1b982830766 0xaa419f81d90376 0x4dc167867d033a 0x1564039802d04c6)) (q (w 0x18d446888970dbe 0xac01385a1045e 0x8541ac806300d2 0x223c13f8021080e) (w 0xc00a80310016 0xf542c44027800a 0x5d421140378ad6 0x26d42c480710862))))) (q (q (q (q (w 0x1401b85ab080e 0xdc28b85a4806f 0x16ac203821500ea 0x19f201bc005007a) (w 0x7421f80730276 0x8bc127889706ba 0x1420380370b42 0x50c09b867c8077)) (q (w 0xec01b824f014a 0xb41314037800a 0xb421b403b880e 0x3ec527402d86be) (w 0x7401d840701be 0xdc231802b005a 0x10c44a8a03035e 0x842038215004e))) (q (q (w 0x54018800b04fe 0x1cd427340278006 0x694501858d11ae 0x85401380670086) (w 0x14005800304fe 0x9e00180151166 0xf741a2847d00c1 0xb600281110b56)) (q (w 0xf401682c90271 0x12016c0050042 0x121c01540378dba 0x5400780310057) (w 0xc4007802d0006 0x2c00a800304fe 0xee43c80ce805b 0x16ac03a8251083d)))) (q (q (q (w 0x140c58343000a 0x10c23081af0056 0x5401680d5001e 0x9fc0108215004e) (w 0x2ba015c00b0006 0x156427385b50076 0x23452b80510552 0x117c4ed402d81e2)) (q (w 0x139c00b803d02aa 0x10c0d2858d0b1e 0xac4478031005a 0x540058003042a) (w 0xa005c005004e 0x2e00580151166 0x2a00ac4950b95 0x4400bc0050382))) (q (q (w 0xc401a800b005e 0xc00b800b028e 0x32403e879a8023 0x22cc36380110016) (w 0xe00580110006 0x7fc15e822d000d 0xbd44e14007800a 0x1410a82bd1152)) (q (w 0x11c47b80388017 0xc15e8007010a 0x152c1bf4011800a 0x7144488503058e) (w 0xf1200bc005010a 0x8d400080d3046e 0x141168085002e 0x5e2d580048003))))))) (q (q (q (q (q (q (w 0x12013c28f0009 0xaf4002402b84a6 0xbe1168004805b 0x12018c25d0009) (w 0x20f4002403584c2 0xee06180048073 0x1201fc8a30009 0x238400240418cfa)) (q (w 0x13647580048097 0x12027c8b50009 0x37415c405383ca 0x15e0bf800480ab) (w 0x1202cc1990009 0x1d4002405f8cca 0xf601e800480c3 0x12032c9670009))) (q (q (w 0x1c400240678136 0x126024800480d3 0x12036c4ad0009 0x1c2c002406f9256) (w 0x1ce1fb800480e3 0x1203ac1390009 0x244002407982da 0x1fe2bd800480fb)) (q (w 0x12041c1070009 0x60c00240918bc2 0x1607480048127 0xc017800d00c1) (w 0x67c18b409583f6 0xbbc47b801f04f6 0xc0138049005a 0xbc40e1806c8133)))) (q (q (q (w 0x2004252881a8137 0x21c049409f8452 0x34042813500ca 0x3600b802f03f6) (w 0x24e365808f0e25 0x5c1fd806f0121 0xf403a406f89f6 0xd201ec003005a)) (q (w 0xd5c0b2836b0832 0x5c42a836f07ae 0xc04a800c806b 0x16c1b7801a801b) (w 0x5c200dc56108b6 0xe141d1808b0056 0x13ec04881c5032e 0xae001802f00de))) (q (q (w 0x27f404486930f05 0xb140698953092a 0x16e001809b090e 0x25a414b841d0811) (w 0xb411a81c51122 0x1d619780bc80df 0x1cc024808300f1 0x14e001801700a6)) (q (w 0x13f4025810d0009 0x9c05c80210b32 0xb02041c02d005e 0xb7400a40898506) (w 0x6402080891042 0xb40278077073e 0x2a435088870092 0x1a422586cb0132))))) (q (q (q (q (w 0x2c03083dd00f2 0x17c0398111004a 0x1fa40178027009a 0x1e740298003002e) (w 0x23dc00f803e8017 0x56001802d05de 0x6600580230fed 0xf1c23f80130581)) (q (w 0x256c03f8409079a 0x2c3fb87e90032 0x9c001802d023a 0x2005c79d042a) (w 0x2a000c00308fe 0x1c02d4019807a 0x7e35083af0006 0x13e421782e90011))) (q (q (w 0x254c278852f01a2 0x7c04180811002 0x15434483af039a 0x16bc37286a30d42) (w 0x28b43c1800f0de2 0xa4c243848f0922 0x28c322831300ce 0x9c009800b0006)) (q (w 0xc404e80048013 0xc016802f0096 0x23400c8008800b 0x26001802d0016) (w 0x11f435083af013d 0x11fc004400f8b5e 0x2600180190626 0x3ac2368335006d)))) (q (q (q (w 0x19435c834b0a66 0x21405d80b30072 0xb401784fb000e 0x10c44a80210c8a) (w 0x9c00980030016 0x139c0ef86a4800f 0x1dc086806d0b32 0x1c02781c9000a)) (q (w 0x84001802d005e 0x6bc02b800b1406 0x1610a80270086 0xc189800908fe) (w 0x1b2c00740078032 0xac00688b30036 0x2c03180450006 0x7a004c0070f26))) (q (q (w 0x42d7800f00de 0x18c00180151166 0x1e5400580670f26 0x72000c0070012) (w 0xe4036810b036e 0x248414f805d0812 0x106403481bb06a6 0xc00580710076)) (q (w 0xd04086400983f6 0x2403c842300b2 0x7ec001801700fa 0x7f401a84088013) (w 0x32c022802f0072 0xb43c9800b00a2 0x21c036400d8006 0x2c0018409032a)))))) (q (q (q (w 0x4c03d80348027 0x3c004800d0216 0x32c459808f0126 0xc017802d00a2) (w 0x1c3c980450016 0x11fc03a879a8013 0x1e4c0228003090e 0x243ca800b0002)) (q (w 0x2c001806b000e 0x11c00880828003 0x19c04680970d42 0x191400c80050066) (w 0x414980c9025a 0xc005806b005a 0x3540468028800b 0xb406480190066))) (w 0x1400080030016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h46 h50 h52 h58 h59 h60 h61 h64 h76 h96 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437642 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1153 71),(R u121 Z2100 121),Z3378⟩,⟨(R u7 (R u6 Z316 6) 7),Z1378,(R u46 Z2337 46),Z3762⟩,⟨Z610,Z1571,(R u121 Z2531 121),Z3937⟩,⟨(R Z894 u114 114),Z1883,(R u120 Z2888 120),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4157 u51 51),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1229 57),Z2167,Z3469⟩,⟨(R u65 Z403 65),(R Z1477 u125 125),Z2390,Z3858⟩,⟨(R u70 Z667 70),Z1640,(R (R Z2645 u116 116) u123 123),Z3959⟩,⟨Z980,(R u70 Z1941 70),(R u121 Z2943 121),(R Z4046 u20 20)⟩⟩,⟨⟨Z141,Z1274,Z2223,Z3575⟩,⟨Z457,(R u96 Z1510 96),Z2419,Z3897⟩,⟨(R u71 Z727 71),Z1721,Z2761,(R Z3982 u20 20)⟩,⟨Z1043,(R u71 Z1993 71),(R (R Z3209 u110 110) u125 125),Z4067⟩⟩,⟨⟨(R u7 Z286 7),Z1320,(R (R Z2274 u76 76) u124 124),Z3661⟩,⟨Z516,Z1547,Z2470,(R Z3915 u36 36)⟩,⟨(R u1 Z811 1),Z1794,(R u120 Z2833 120),Z4000⟩,⟨(R u70 Z1102 70),(R u120 Z2054 120),Z3320,(R Z4102 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1194 96),(R u121 Z2107 121),Z3385⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1402 96),(R u46 Z2342 46),Z3803⟩,⟨Z619,Z1576,(R u50 Z2548 50),(R Z3943 u76 76)⟩,⟨Z926,Z1890,(R u120 (R Z2908 u116 116) 120),(R Z4030 u76 76)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1235 57),Z2185,Z3479⟩,⟨(R u65 Z412 65),Z1481,Z2399,Z3863⟩,⟨Z686,(R u1 Z1656 1),Z2713,Z3963⟩,⟨(R Z1000 u116 116),(R Z1952 u110 110),(R u121 Z2979 121),(R Z4051 u36 36)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1293 u58 58),(R u60 Z2229 60),Z3591⟩,⟨Z477,Z1516,Z2424,Z3901⟩,⟨Z735,(R Z1744 u114 114),(R u120 Z2781 120),Z3986⟩,⟨(R Z1053 u69 69),(R u71 Z2002 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1344 u59 59),(R u46 Z2280 46),Z3708⟩,⟨(R Z524 u76 76),Z1553,(R (R Z2485 u110 110) u128 128),Z3919⟩,⟨(R u65 Z828 65),(R Z1846 u116 116),(R u120 Z2837 120),Z4006⟩,⟨(R u7 Z1122 7),(R u57 Z2070 57),Z3331,(R (R Z4107 u36 36) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1202 120),(R u46 Z2124 46),Z3417⟩,⟨(R u1 Z373 1),(R (R Z1425 u76 76) u124 124),(R u46 Z2348 46),Z3824⟩,⟨(R Z628 u69 69),(R u96 Z1616 96),(R u50 Z2560 50),Z3947⟩,⟨Z933,(R Z1901 u69 69),(R u57 Z2926 57),(R Z4034 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1252 121),(R Z2195 u59 59),Z3519⟩,⟨Z425,Z1490,Z2410,Z3874⟩,⟨(R u7 Z703 7),(R u65 Z1676 65),Z2729,Z3969⟩,⟨Z1004,(R u7 Z1971 7),Z3158,Z4055⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1303,(R u60 Z2239 60),Z3610⟩,⟨Z484,(R u96 Z1520 96),Z2430,(R Z3905 u20 20)⟩,⟨(R Z763 u32 32),Z1774,Z2788,(R Z3992 u36 36)⟩,⟨(R u6 Z1074 6),(R (R Z2034 u36 36) u56 56),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4079⟩⟩,⟨⟨(R u71 Z308 71),(R Z1348 u59 59),(R (R Z2323 u110 110) u125 125),Z3718⟩,⟨Z550,(R u96 Z1562 96),(R u57 (R u50 Z2493 50) 57),Z3923⟩,⟨(R u65 Z835 65),(R Z1851 u116 116),(R u120 Z2841 120),Z4014⟩,⟨(R u7 Z1129 7),(R u57 Z2078 57),Z3341,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1220 57),Z2158,Z3433⟩,⟨(R u1 Z386 1),(R Z1451 u61 61),Z2384,Z3837⟩,⟨(R u46 (R u6 Z651 6) 46),(R (R u96 Z1636 96) u128 128),Z2639,(R Z3955 u36 36)⟩,⟨Z942,(R u46 (R u6 Z1923 6) 46),(R u121 Z2932 121),(R Z4039 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1260 121),(R Z2219 u123 123),Z3566⟩,⟨Z440,(R Z1502 u32 32),Z2414,Z3880⟩,⟨(R u71 Z720 71),(R u50 Z1701 50),(R Z2751 u125 125),Z3978⟩,⟨Z1035,(R u7 Z1977 7),(R (R (R Z3205 u110 110) u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u70 Z278 70),Z1316,Z2254,Z3632⟩,⟨Z496,Z1526,Z2435,Z3909⟩,⟨(R Z787 u76 76),Z1780,Z2806,Z3996⟩,⟨(R u70 Z1091 70),(R u120 Z2045 120),(R (R Z3263 u123 123) u125 125),(R Z4084 u51 51)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1372 u123 123),(R Z2328 u125 125),Z3750⟩,⟨Z580,(R u96 Z1566 96),(R u57 Z2506 57),Z3929⟩,⟨(R u50 Z854 50),(R Z1874 u5 5),Z2846,(R Z4018 u76 76)⟩,⟨(R u71 Z1146 71),Z2086,Z3372,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4126 u51 51),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u121 Z2102 121),Z3380⟩,⟨(R u7 (R u6 Z317 6) 7),(R u60 Z1379 60),(R u46 Z2339 46),Z3763⟩,⟨Z612,Z1572,(R u121 Z2532 121),Z3938⟩,⟨(R Z896 u114 114),Z1884,(R u120 Z2889 120),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4160,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1231 57),(R Z2168 u110 110),Z3470⟩,⟨(R u65 Z405 65),(R Z1478 u125 125),Z2392,Z3859⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),(R Z2646 u123 123),Z3960⟩,⟨Z985,(R u70 Z1944 70),(R u121 Z2944 121),(R Z4047 u20 20)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1277,Z2224,Z3578⟩,⟨Z466,(R u96 Z1511 96),Z2420,Z3898⟩,⟨(R u71 Z729 71),Z1724,Z2762,Z3983⟩,⟨Z1045,(R u71 Z1997 71),Z3211,Z4068⟩⟩,⟨⟨(R u7 Z287 7),Z1321,(R (R Z2275 u76 76) u124 124),Z3689⟩,⟨Z519,Z1549,(R (R Z2482 u110 110) u128 128),(R Z3916 u36 36)⟩,⟨Z814,Z1830,(R u120 Z2834 120),(R Z4003 u51 51)⟩,⟨(R u70 Z1103 70),Z2059,Z3321,(R Z4103 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1196 120),(R u121 Z2109 121),Z3386⟩,⟨(R u71 (R u70 Z344 70) 71),Z1403,(R u46 Z2343 46),Z3806⟩,⟨Z622,Z1578,(R u50 Z2551 50),(R Z3944 u76 76)⟩,⟨Z928,Z1892,(R (R u120 Z2909 120) u128 128),(R Z4031 u76 76)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z1246 121),(R Z2191 u59 59),Z3500⟩,⟨Z417,Z1486,Z2401,Z3866⟩,⟨(R u7 Z694 7),(R u1 Z1658 1),(R Z2721 u61 61),Z3964⟩,⟨(R Z1001 u116 116),Z1958,(R u121 Z2982 121),Z4052⟩⟩,⟨⟨(R u6 Z256 6),(R Z1294 u58 58),Z2230,Z3602⟩,⟨Z478,Z1517,Z2425,Z3902⟩,⟨Z739,(R Z1745 u114 114),(R u120 Z2782 120),Z3987⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u71 Z301 71),(R Z1345 u59 59),(R u46 Z2281 46),Z3710⟩,⟨(R Z525 u76 76),(R Z1555 u32 32),(R Z2486 u128 128),Z3920⟩,⟨(R u65 Z830 65),(R Z1848 u116 116),(R u120 Z2838 120),Z4011⟩,⟨(R u7 Z1124 7),(R u57 Z2072 57),Z3333,(R Z4108 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 (R u96 Z1204 96) 120),(R u46 Z2130 46),Z3424⟩,⟨(R u1 Z377 1),Z1428,(R u46 Z2351 46),Z3830⟩,⟨Z633,(R u96 Z1625 96),(R (R u50 Z2566 50) u58 58),Z3948⟩,⟨Z935,Z1905,(R u57 Z2927 57),(R (R Z4036 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1255 121),Z2209,Z3524⟩,⟨Z431,Z1491,Z2411,Z3875⟩,⟨(R u7 Z704 7),(R u65 Z1679 65),Z2736,Z3975⟩,⟨(R Z1025 u5 5),(R u7 Z1973 7),(R u46 Z3178 46),(R Z4057 u51 51)⟩⟩,⟨⟨(R u70 Z272 70),Z1306,(R u60 Z2242 60),Z3611⟩,⟨Z490,(R u96 Z1522 96),Z2431,(R Z3906 u20 20)⟩,⟨(R u96 Z768 96),Z1775,(R u120 Z2793 120),Z3993⟩,⟨(R u6 Z1076 6),Z2038,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4080⟩⟩,⟨⟨(R u71 Z309 71),Z1365,(R (R Z2325 u110 110) u125 125),Z3719⟩,⟨Z551,(R u96 Z1563 96),(R u57 (R u50 Z2496 50) 57),Z3924⟩,⟨(R u65 Z837 65),Z1852,Z2843,(R (R Z4015 u20 20) u76 76)⟩,⟨(R u7 Z1130 7),(R u57 Z2080 57),Z3351,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4146,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1223 57),(R Z2164 u110 110),Z3437⟩,⟨(R u65 Z396 65),(R Z1453 u61 61),Z2385,Z3840⟩,⟨(R u46 (R u6 Z653 6) 46),(R (R u96 Z1637 96) u128 128),(R (R Z2641 u116 116) u123 123),(R Z3956 u36 36)⟩,⟨Z945,(R u46 (R u6 Z1925 6) 46),(R u121 Z2933 121),(R Z4040 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1261 121),(R Z2220 u123 123),Z3570⟩,⟨Z443,(R Z1505 u32 32),Z2415,Z3881⟩,⟨(R u71 Z721 71),(R u50 Z1710 50),(R Z2752 u125 125),(R Z3979 u76 76)⟩,⟨Z1037,(R u7 Z1978 7),(R (R Z3206 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u70 Z279 70),Z1317,Z2260,Z3635⟩,⟨Z500,Z1532,(R u46 Z2436 46),Z3910⟩,⟨(R u1 Z795 1),Z1784,Z2820,Z3997⟩,⟨(R u70 Z1093 70),Z2048,Z3317,Z4085⟩⟩,⟨⟨(R u71 Z313 71),(R Z1373 u123 123),(R u46 Z2330 46),Z3756⟩,⟨(R Z602 u5 5),(R u96 Z1567 96),(R u121 Z2525 121),Z3930⟩,⟨(R u50 Z863 50),Z1879,Z2849,(R (R Z4020 u36 36) u76 76)⟩,⟨(R u71 Z1148 71),(R u121 Z2093 121),Z3373,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),(R u121 Z2104 121),Z3382⟩,⟨(R u7 (R u6 Z319 6) 7),(R u60 Z1385 60),(R u46 Z2340 46),Z3776⟩,⟨Z616,Z1573,(R Z2537 u114 114),Z3940⟩,⟨Z898,Z1886,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R Z4026 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4161,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1232 57),(R Z2169 u110 110),Z3471⟩,⟨(R u65 Z408 65),(R Z1479 u125 125),Z2394,Z3860⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),Z2700,Z3961⟩,⟨Z998,(R u70 Z1947 70),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4048⟩⟩,⟨⟨(R Z188 u76 76),(R Z1291 u58 58),(R u60 Z2226 60),Z3579⟩,⟨(R Z469 u76 76),Z1512,Z2421,Z3899⟩,⟨(R u71 Z730 71),Z1730,(R u50 Z2770 50),Z3984⟩,⟨Z1048,(R u71 Z1999 71),Z3231,Z4069⟩⟩,⟨⟨(R u7 Z295 7),Z1322,Z2276,Z3696⟩,⟨(R Z521 u76 76),Z1550,(R Z2483 u110 110),Z3917⟩,⟨(R u65 Z821 65),Z1832,(R u120 Z2835 120),(R Z4004 u51 51)⟩,⟨Z1105,Z2064,Z3327,(R Z4104 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4134 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 (R u96 Z1198 96) 120),Z2112,Z3388⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1406 96),(R u46 Z2345 46),Z3820⟩,⟨Z625,Z1579,(R u52 (R u50 Z2554 50) 52),(R Z3945 u20 20)⟩,⟨Z929,Z1895,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4032 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z1249 121),(R Z2193 u59 59),Z3501⟩,⟨Z421,Z1487,Z2404,Z3868⟩,⟨(R u7 Z700 7),(R u65 Z1670 65),(R Z2722 u61 61),(R Z3967 u51 51)⟩,⟨(R Z1002 u116 116),(R u7 Z1967 7),(R (R Z2998 u114 114) u124 124),Z4053⟩⟩,⟨⟨(R u6 Z257 6),(R Z1295 u58 58),(R u60 Z2233 60),Z3606⟩,⟨Z480,(R u96 Z1518 96),Z2427,(R Z3903 u76 76)⟩,⟨Z746,Z1746,(R u120 Z2783 120),Z3988⟩,⟨(R u6 Z1065 6),(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u71 Z302 71),(R Z1346 u59 59),(R u46 Z2283 46),Z3713⟩,⟨Z528,(R Z1558 u32 32),(R (R Z2487 u110 110) u128 128),Z3921⟩,⟨(R u65 Z832 65),(R Z1849 u116 116),(R u120 Z2839 120),Z4012⟩,⟨(R u7 Z1126 7),(R u57 Z2074 57),Z3337,(R Z4111 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4141 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 (R u96 Z1207 96) 120),(R u46 Z2135 46),Z3425⟩,⟨(R u1 Z379 1),Z1430,Z2382,Z3833⟩,⟨(R u46 (R u6 Z642 6) 46),(R u96 Z1634 96),Z2632,Z3949⟩,⟨Z937,(R u6 Z1912 6),(R u57 Z2928 57),(R Z4037 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1257 121),Z2214,Z3563⟩,⟨Z433,Z1499,Z2412,Z3876⟩,⟨(R u71 Z714 71),Z1687,(R Z2747 u125 125),Z3976⟩,⟨(R Z1027 u5 5),(R u7 Z1974 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u70 Z273 70),Z1307,Z2250,Z3613⟩,⟨Z493,(R u96 Z1523 96),Z2432,Z3907⟩,⟨(R u96 Z775 96),Z1777,(R u120 Z2794 120),Z3994⟩,⟨(R u70 Z1086 70),(R u120 Z2040 120),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4081⟩⟩,⟨⟨(R u71 Z310 71),(R Z1370 u123 123),(R (R Z2326 u110 110) u125 125),Z3722⟩,⟨Z552,(R u96 Z1564 96),(R u57 (R u50 Z2497 50) 57),(R Z3927 u51 51)⟩,⟨Z840,Z1860,Z2844,(R Z4016 u76 76)⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),Z3352,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4153 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1225 57),(R Z2165 u110 110),Z3443⟩,⟨(R u65 Z399 65),(R Z1454 u61 61),Z2387,Z3841⟩,⟨(R u70 Z661 70),(R (R u96 Z1638 96) u128 128),(R (R Z2642 u116 116) u123 123),Z3957⟩,⟨Z947,(R u70 Z1935 70),(R u121 Z2934 121),(R (R Z4042 u20 20) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1263,(R Z2221 u123 123),Z3572⟩,⟨Z453,(R u96 Z1508 96),Z2416,Z3882⟩,⟨(R u71 Z723 71),(R Z1715 u36 36),Z2753,(R Z3980 u76 76)⟩,⟨Z1039,(R u71 Z1988 71),(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z4065 u36 36)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1318,(R (R Z2272 u76 76) u124 124),Z3642⟩,⟨Z512,Z1534,(R u46 Z2439 46),Z3911⟩,⟨(R u1 Z798 1),Z1786,Z2821,Z3998⟩,⟨(R u70 Z1095 70),(R u120 Z2049 120),Z3318,Z4088⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1374 u123 123),(R u46 Z2332 46),Z3757⟩,⟨Z607,(R u96 Z1569 96),(R u121 Z2528 121),Z3935⟩,⟨Z873,Z1880,Z2850,(R Z4021 u76 76)⟩,⟨(R u71 Z1150 71),(R u121 Z2096 121),Z3375,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4130,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,(R u121 Z2106 121),Z3384⟩,⟨(R u71 (R u70 Z342 70) 71),(R u60 Z1391 60),(R u46 Z2341 46),Z3801⟩,⟨Z618,Z1575,(R u52 (R u50 Z2545 50) 52),Z3942⟩,⟨(R (R Z921 u20 20) u51 51),Z1889,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4167,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1234 57),Z2170,Z3472⟩,⟨(R u65 Z409 65),(R Z1480 u125 125),Z2396,Z3861⟩,⟨(R u70 Z676 70),(R u1 Z1653 1),Z2707,Z3962⟩,⟨(R Z999 u116 116),(R u70 Z1950 70),(R u121 Z2978 121),Z4049⟩⟩,⟨⟨(R Z189 u76 76),(R Z1292 u58 58),Z2227,Z3589⟩,⟨Z474,Z1513,Z2422,Z3900⟩,⟨(R u71 Z732 71),(R Z1742 u114 114),(R u50 Z2771 50),Z3985⟩,⟨(R Z1051 u69 69),(R u71 Z2000 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4071 u51 51)⟩⟩,⟨⟨(R u7 Z296 7),Z1334,(R u46 Z2277 46),Z3703⟩,⟨(R Z522 u76 76),Z1552,(R (R Z2484 u110 110) u128 128),Z3918⟩,⟨(R u65 Z824 65),Z1836,(R u120 Z2836 120),Z4005⟩,⟨Z1110,(R u57 Z2067 57),Z3328,(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1200 96),Z2117,Z3390⟩,⟨Z368,(R u96 Z1412 96),(R u46 Z2346 46),Z3823⟩,⟨(R Z627 u69 69),Z1586,(R u52 (R u50 Z2557 50) 52),(R Z3946 u20 20)⟩,⟨Z931,(R Z1900 u69 69),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z4033 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z1251 121),(R Z2194 u59 59),Z3517⟩,⟨Z424,Z1488,Z2409,Z3873⟩,⟨(R u7 Z701 7),(R u65 Z1673 65),(R Z2725 u61 61),(R Z3968 u51 51)⟩,⟨(R Z1003 u116 116),(R u7 Z1968 7),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),Z4054⟩⟩,⟨⟨(R u6 Z258 6),Z1300,(R u60 Z2235 60),Z3608⟩,⟨Z481,(R u96 Z1519 96),Z2429,(R Z3904 u76 76)⟩,⟨(R Z760 u32 32),(R (R Z1769 u36 36) u51 51),Z2787,(R Z3991 u36 36)⟩,⟨(R u6 Z1067 6),Z2005,(R (R Z3237 u59 59) u61 61),(R Z4078 u36 36)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1347 u59 59),Z2320,Z3716⟩,⟨Z530,(R u96 Z1561 96),Z2488,Z3922⟩,⟨(R u65 Z834 65),(R Z1850 u116 116),(R u120 Z2840 120),Z4013⟩,⟨(R u7 Z1127 7),(R u57 Z2076 57),Z3339,(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,(R Z2141 u58 58),Z3427⟩,⟨(R u1 Z383 1),(R Z1450 u61 61),Z2383,Z3835⟩,⟨(R u46 (R u6 Z648 6) 46),(R (R u96 Z1635 96) u128 128),Z2633,Z3951⟩,⟨Z939,(R u46 (R u6 Z1914 6) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4038 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1258 121),(R Z2217 u123 123),Z3564⟩,⟨Z437,Z1500,Z2413,Z3877⟩,⟨(R u71 Z717 71),Z1693,(R Z2748 u125 125),Z3977⟩,⟨Z1032,(R u7 Z1976 7),Z3202,Z4061⟩⟩,⟨⟨(R u70 Z277 70),Z1312,Z2251,Z3620⟩,⟨Z495,Z1525,Z2433,Z3908⟩,⟨(R u96 Z781 96),Z1778,(R Z2804 u114 114),Z3995⟩,⟨(R u70 Z1089 70),(R u120 Z2043 120),(R (R Z3262 u123 123) u128 128),Z4082⟩⟩,⟨⟨(R u71 Z311 71),(R Z1371 u123 123),(R (R Z2327 u110 110) u125 125),Z3746⟩,⟨Z553,(R u96 Z1565 96),(R u57 Z2505 57),(R Z3928 u51 51)⟩,⟨Z845,Z1869,Z2845,(R Z4017 u76 76)⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),Z3353,(R Z4117 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4156 u51 51),Z35,Z35⟩,(R u57 Z1226 57),(R Z2166 u110 110),Z3446⟩,⟨(R u65 Z402 65),(R Z1476 u125 125),Z2388,Z3854⟩,⟨(R u70 Z664 70),(R (R u96 Z1639 96) u128 128),(R (R Z2644 u116 116) u123 123),Z3958⟩,⟨Z978,(R u70 Z1938 70),(R u121 Z2942 121),(R Z4043 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1269,(R Z2222 u123 123),Z3574⟩,⟨Z454,(R u96 Z1509 96),Z2418,Z3883⟩,⟨(R u71 Z726 71),Z1720,(R u50 Z2758 50),(R Z3981 u20 20)⟩,⟨Z1041,(R u71 Z1991 71),(R (R (R Z3208 u110 110) u125 125) u128 128),Z4066⟩⟩,⟨⟨(R u7 Z285 7),Z1319,(R (R Z2273 u76 76) u124 124),Z3651⟩,⟨Z513,Z1546,(R Z2460 u64 64),Z3912⟩,⟨(R u1 Z804 1),Z1789,(R (R Z2829 u51 51) u56 56),Z3999⟩,⟨(R u70 Z1100 70),(R u120 Z2051 120),Z3319,Z4089⟩⟩,⟨⟨Z315,Z1375,(R u46 Z2335 46),Z3760⟩,⟨Z609,(R u96 Z1570 96),(R u121 Z2529 121),Z3936⟩,⟨Z882,Z1881,Z2858,(R Z4022 u76 76)⟩,⟨(R u71 Z1152 71),(R u121 Z2098 121),Z3376,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
