import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2456874 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (lf 10847144907794593103878) (lf 5704884293) (lf 53332555735073)) (node (node (lf 1433745) (lf 12080021511) (lf 1433745) (lf 1433745)) (lf 4058562945784431853606) (lf 981897982156300482) (lf 15638257865)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 51132995624981) (lf 16040943791)) (node (lf 14832345237) (lf 12685058205) (lf 68725987057755) (lf 3219847))) (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (lf 15637880997) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 15704342535) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 14027432133) (lf 495455339819909162)) (node (node (lf 88520954929301) (lf 136351656640566) (lf 88520954929301) (lf 88520954929301)) (lf 1515703) (lf 14967054487) (lf 15906709713)) (node (lf 12819095707) (lf 11732696719070832476190) (lf 123709890978005) (lf 3244303))) (node (node (node (lf 1630343) (lf 10200743941) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 40136872591368) (lf 15504007331)) (node (node (lf 801725406134829203) (lf 13422362641) (lf 801725406134829203) (lf 801725406134829203)) (lf 33538661834773) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 10404224882845128286226) (lf 128656283091016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279255615845777434) (lf 16711884953) (lf 16711876792)) (node (lf 15100813469) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 3277089))) (node (node (node (lf 1417349) (lf 15435874309) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 58829979623499) (lf 60480052543558)) (node (node (lf 117110136283283) (lf 17046683665) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 114912858317001) (lf 16980484301)) (node (node (lf 4093878299) (lf 139652607492186) (lf 4093878299) (lf 4093878299)) (lf 68723570860085) (lf 423388948615282714) (lf 2089087)) (node (lf 12013887651) (lf 5570650179) (lf 17114603743) (lf 3178813)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282355879) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 1695879) (lf 12482723847) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 6241755211) (lf 16712016073)) (node (node (lf 12282159251) (lf 126455917625396) (lf 12282159251) (lf 12282159251)) (lf 855785096552431766) (lf 50583239802900) (lf 17114718415)) (node (lf 6375612447) (lf 139100905971885) (lf 51133398294557) (lf 3350935))) (node (node (node (lf 1122437) (lf 3309935) (lf 1122437) (lf 1122437)) (lf 1044936279761125512) (lf 13893165251) (lf 1013430876934635680)) (node (node (lf 5570207763) (lf 16912449543) (lf 5570207763) (lf 5570207763)) (lf 12148170915) (lf 15906480325) (lf 131407546245323)) (node (node (lf 119309428007063) (lf 116560715481146) (lf 119309428007063) (lf 119309428007063)) (lf 1515701) (lf 14497136790) (lf 15973843152)) (node (lf 14966841503) (lf 17114325179) (lf 121510733455565) (lf 3195157))) (node (node (node (lf 13490135177) (lf 12214255621) (lf 13490135177) (lf 13490135177)) (lf 129204361715875) (lf 119311039013063) (lf 7315677253)) (node (node (lf 46731190509587) (lf 14630469649) (lf 46731190509587) (lf 46731190509587)) (lf 270246767524986916) (lf 13893198023) (lf 7315742797)) (node (node (lf 102814874558611) (lf 119860995244116) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276715) (lf 136903762026697) (lf 68726792364093)) (node (lf 2617548835) (lf 104466222612640) (lf 1826911) (lf 3309861))) (node (node (node (lf 1679533) (lf 16643981317) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 12175256455500821782594) (lf 60480052314150)) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 14027432137) (lf 69826438324327)) (node (node (lf 6241394717) (lf 138553498501216) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 122610379350219) (lf 8523595838)) (node (lf 3557072931) (lf 15235326147) (lf 14967070927) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 954873085387358340) (lf 123710025179345)) (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 7315529805) (lf 1925227)) (node (node (lf 18143619768341) (lf 139650057355316) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136309) (lf 121510599237781) (lf 131407411994799)) (node (lf 4228112407) (lf 34638576148527) (lf 68725987057749) (lf 3178765))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 8486430125394151096454) (lf 811075)) (node (node (lf 5570256915) (lf 10200743953) (lf 5570256915) (lf 5570256915)) (lf 12282388627) (lf 5436465223) (lf 130307900137643)) (node (node (lf 7969822190145161576596) (lf 128655343566906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515673) (lf 14564368585) (lf 811059)) (node (lf 53328528777241) (lf 17114325167) (lf 139103053766813) (lf 3227927))) (node (node (node (lf 630801) (lf 13422362629) (lf 630801) (lf 630801)) (lf 1053937981860438178) (lf 128107668906181) (lf 7248560196)) (node (node (lf 46732801155093) (lf 15435874321) (lf 46732801155093) (lf 46732801155093)) (lf 270246767524872212) (lf 16040714439) (lf 8389501005)) (node (node (lf 120407194820755) (lf 136353669906516) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221098) (lf 9150593986187708924056) (lf 68726725247036)) (node (lf 3422871587) (lf 12752191648) (lf 69825498701855) (lf 3309863))) (node (node (node (lf 647185) (lf 17046683653) (lf 647185) (lf 647185)) (lf 3288719399) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 7822230220957885309060) (lf 123155503644696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 279253966913945638) (lf 6107603027) (lf 69826438324271)) (node (node (lf 10805813403) (lf 138553901154406) (lf 10805813403) (lf 10805813403)) (lf 12685107373) (lf 122060556427466) (lf 17114710206)) (node (lf 12148056227) (lf 1613893) (lf 140202699612319) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 12416508069) (lf 56629748359235) (lf 123709890961569)) (node (node (lf 663569) (lf 15033171975) (lf 663569) (lf 663569)) (lf 3557187603) (lf 14027432139) (lf 61030076801099)) (node (node (lf 252219172996694036) (lf 119858981978166) (lf 252219172996694036) (lf 252219172996694036)) (lf 1405189058262908952) (lf 118761551593620) (lf 140203773452463)) (node (lf 10805829783) (lf 69823216705567) (lf 68725718556749) (lf 3293453))) (node (node (node (lf 581639) (lf 139269) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 44535120453641) (lf 7181459523)) (node (node (lf 12013707411) (lf 12214255633) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 7449731147) (lf 129207851638955)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 16711950553) (lf 1851570)) (node (lf 123705863954589) (lf 140200551866551) (lf 139103322218701) (lf 3244315))) (node (node (node (lf 1286289) (lf 14630469637) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 8560262138234951729288) (lf 7248314404)) (node (node (lf 83418980840616371454885892) (lf 16643981329) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 99517816152213) (lf 53331750412361) (lf 15906726093)) (node (node (lf 981871590655615122) (lf 126458467762266) (lf 981871590655615122) (lf 981871590655615122)) (lf 855786745484361882) (lf 52233044189211) (lf 16980345020)) (node (lf 11476967587) (lf 5033730115) (lf 15101321435) (lf 3309867))) (node (node (node (lf 647199) (lf 1105937) (lf 647199) (lf 647199)) (lf 7449468971) (lf 120410416439491) (lf 1044962122311188646)) (node (node (lf 10256524826167014998022) (lf 138548666662936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 279253416822489110) (lf 6107586579) (lf 13503584176538449985582)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 122060489179290) (lf 140203706269886)) (node (lf 1368103) (lf 5704818755) (lf 1843297) (lf 3162443))))) (node (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (lf 11745419427) (lf 97926090784102505085681668) (lf 53332622934096)) (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 1053955576194228418) (lf 1908967)) (node (node (lf 10671562903) (lf 116560312827956) (lf 10671562903) (lf 10671562903)) (lf 855785096552530086) (lf 46734814781461) (lf 17114718439)) (node (lf 14832607389) (lf 16980091061) (lf 53332555816989) (lf 3227907))) (node (node (node (lf 172037) (lf 3162479) (lf 172037) (lf 172037)) (lf 101166211170440) (lf 13893181639) (lf 1013431976714764448)) (node (node (lf 1543675923) (lf 15704580202) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 14832771277) (lf 486447590205374506)) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (lf 12416639129) (lf 14966907031) (lf 130857723298000)) (node (lf 14966579355) (lf 12819325111) (lf 123709890977997) (lf 3260687))) (node (node (node (lf 1122313) (lf 10201636888) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 43985364631560) (lf 15772442819)) (node (node (lf 1220629) (lf 13422960712) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 10404368998033204142098) (lf 136352864600136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 123709622493385) (lf 136904768684216)) (node (lf 15100813465) (lf 12819341497) (lf 9298167940976811278492) (lf 3178789))) (node (node (node (lf 1679493) (lf 15436128358) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 50033081278531) (lf 60480052543526)) (node (node (lf 99516339658901) (lf 17046839422) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 14027448525) (lf 16980484269)) (node (node (lf 6241361947) (lf 126458870415456) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 423388948615217178) (lf 69826438225983)) (node (lf 15235113123) (lf 3615931174303144902723) (lf 15101321375) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 117111747322053) (lf 53332488618016)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 7315497035) (lf 2040041)) (node (node (lf 12282224791) (lf 128654940913716) (lf 12282224791) (lf 12282224791)) (lf 855784546461073558) (lf 46734747664404) (lf 17114718383)) (node (lf 2080595991) (lf 139100905971869) (lf 68725718605901) (lf 3178761))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (lf 127555698213000) (lf 127007486173379) (lf 1859683)) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 15906611405) (lf 131407546245291)) (node (node (lf 119307817394325) (lf 119859250413626) (lf 119307817394325) (lf 119307817394325)) (lf 12416622745) (lf 122060287819926) (lf 15973810384)) (node (lf 8191210140627843104918) (lf 12819292335) (lf 139103053766869) (lf 3227925))) (node (node (node (lf 7379382255801213173892) (lf 12214902838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 128107668906183) (lf 7315677221)) (node (node (lf 46732801122323) (lf 14630920282) (lf 46732801122323) (lf 46732801122323)) (lf 270246767524986900) (lf 14966972619) (lf 7315742765)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (lf 105015911276699) (lf 136904298930377) (lf 8389492828)) (node (lf 2885984291) (lf 12752224440) (lf 69825498701915) (lf 3162407))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 12175328513094859710530) (lf 128108608643271)) (node (node (lf 6641530511650192507012) (lf 109961363914776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638441930791) (lf 15101206733) (lf 61030076833871)) (node (node (lf 4093878293) (lf 139653010145376) (lf 4093878293) (lf 4093878293)) (lf 11658617006051033448476) (lf 122610379350171) (lf 69826371108926)) (node (lf 3557138469) (lf 13624729795) (lf 17114587355) (lf 3309887)))) (node (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 954875284410613892) (lf 123710025179297)) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 6241755205) (lf 61030211084363)) (node (node (lf 18143619768329) (lf 102266795671606) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136281) (lf 120960776315076) (lf 140203773485263)) (node (lf 6375596055) (lf 34638576148511) (lf 53332555767837) (lf 3195149))) (node (node (node (lf 73735) (lf 1105925) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 1646665) (lf 811043)) (node (node (lf 3025491222364862709779) (lf 10201735192) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550824099) (lf 6376005711) (lf 131407411962059)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2039993) (lf 16711885013) (lf 679987)) (node (lf 10625473221738958618640) (lf 17114325151) (lf 123709890928845) (lf 3277079))) (node (node (node (lf 237573) (lf 13422862408) (lf 237573) (lf 237573)) (lf 1417261) (lf 128107668971721) (lf 7248560164)) (node (node (lf 46732801187861) (lf 15436226662) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 16040845519) (lf 8389500973)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221082) (lf 1794139) (lf 139104127525053)) (node (lf 6644129827) (lf 12617973920) (lf 69825364451407) (lf 3162411))) (node (node (node (lf 253959) (lf 17046741118) (lf 253959) (lf 253959)) (lf 4228259887) (lf 120410282221763) (lf 1071984270166999238)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 279253966913945622) (lf 5704933443) (lf 69826438291535)) (node (node (lf 10537361557) (lf 139653412798566) (lf 10537361557) (lf 10537361557)) (lf 12685107357) (lf 122060556427418) (lf 17114579134)) (node (lf 99517413499043) (lf 4899512387) (lf 17114587343) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (lf 11208532105) (lf 56630151028807) (lf 123709890896033)) (node (node (lf 1187977) (lf 15033491552) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 13758980293) (lf 61030076801067)) (node (node (lf 252215324504653832) (lf 123157516910646) (lf 252215324504653832) (lf 252215324504653832)) (lf 12416639157) (lf 120960574849172) (lf 9372022478413690945710)) (node (lf 12819112095) (lf 69823216672815) (lf 68725718556701) (lf 3326221))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 44535120437257) (lf 7181459491)) (node (node (lf 10403111059) (lf 12215001142) (lf 10403111059) (lf 10403111059)) (lf 31339638579237) (lf 6375989319) (lf 1071986469458690250)) (node (node (lf 50031738724379) (lf 119860189937736) (lf 50031738724379) (lf 50031738724379)) (lf 279256166205636650) (lf 15101272217) (lf 2039929)) (node (lf 10805829785) (lf 140200551866543) (lf 139103322218653) (lf 3277083))) (node (node (node (lf 1417361) (lf 14630821978) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 99516071190675) (lf 16644186232) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 53331750395977) (lf 15906726061)) (node (node (lf 981886983952629915) (lf 128657491050586) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 51133398278171) (lf 139104060407996)) (node (lf 12013838499) (lf 5570601027) (lf 123710025195727) (lf 3326251))) (node (node (node (lf 647215) (lf 1187975) (lf 647215) (lf 647215)) (lf 4228243495) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 10256632915856606773254) (lf 139648178307096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101717107957911) (lf 12470404363979179180050) (lf 16040943847)) (node (node (lf 12684894365) (lf 138555109113976) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 1810525) (lf 3162371)) (node (lf 56628540137507) (lf 46734412161093) (lf 53332690051153) (lf 3195211))))) (node (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (lf 12282290339) (lf 112713432342723) (lf 53332622934048)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 1679437) (lf 16712016103)) (node (node (lf 12282175639) (lf 119858847760436) (lf 12282175639) (lf 12282175639)) (lf 855785096552530070) (lf 51132995510293) (lf 16040911055)) (node (lf 1302559) (lf 16980091053) (lf 51133398294605) (lf 3293443))) (node (node (node (lf 303109) (lf 3211631) (lf 303109) (lf 303109)) (lf 127555698213028) (lf 127007486189767) (lf 1013431976714698912)) (node (node (lf 1812111379) (lf 16643981319) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 15906513101) (lf 495454789460115498)) (node (node (lf 119307280507029) (lf 139650191573046) (lf 119307280507029) (lf 119307280507029)) (lf 16711622839) (lf 14899937478) (lf 15973843176)) (node (lf 12819095703) (lf 12819325103) (lf 139103322218715) (lf 3293455))) (node (node (node (lf 9739988966106397196292) (lf 12080021509) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167038635) (lf 43985364615176) (lf 15772442787)) (node (node (lf 29138736029715) (lf 14227767313) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286629) (lf 14966989007) (lf 1941613)) (node (node (lf 10404369013426501156891) (lf 138551887888456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916399648923) (lf 136904298930389) (lf 136904768684216)) (node (lf 8264866511433774596240) (lf 12819341473) (lf 9298154428528259072156) (lf 3195173))) (node (node (node (lf 1417373) (lf 15704342533) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 58829979639883) (lf 495452590436827174)) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 14027448521) (lf 1135037413930401964)) (node (node (lf 2214830101) (lf 128657893703776) (lf 2214830101) (lf 2214830101)) (lf 68723570860061) (lf 414381199000682522) (lf 8523726942)) (node (lf 8338730055520019054755) (lf 13356277955) (lf 140202833862863) (lf 3162431)))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 7822338331541218279556) (lf 123710025212121)) (node (node (lf 1695903) (lf 13422362631) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 5436448837) (lf 1908937)) (node (node (lf 6715326495144419672198) (lf 136351522422836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 50583239688212) (lf 140203773485287)) (node (lf 4228112411) (lf 9298010295745849426076) (lf 68725718605853) (lf 3211529))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 127555698196616) (lf 15503777987) (lf 843875)) (node (node (lf 5570224147) (lf 17046683655) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 8707854109071898132676) (lf 130307900334283)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622837) (lf 14899789974) (lf 15839592656)) (node (lf 1318945) (lf 12819292319) (lf 121510733455517) (lf 3277077))) (node (node (node (lf 237585) (lf 12482723845) (lf 237585) (lf 237585)) (lf 129205167022243) (lf 119311039013061) (lf 6644342821)) (node (node (lf 29139004497941) (lf 15033171985) (lf 29139004497941) (lf 29139004497941)) (lf 252230719546621972) (lf 16040714443) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 123709622395033) (lf 8389492796)) (node (lf 3422855203) (lf 104466222612640) (lf 53332690034719) (lf 3211559))) (node (node (node (lf 253969) (lf 16912449541) (lf 253969) (lf 253969)) (lf 1062952877763674276) (lf 12175328519692063703115) (lf 131407143526599)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638307680295) (lf 15101206729) (lf 61030076833839)) (node (node (lf 6241361941) (lf 128658296356966) (lf 6241361941) (lf 6241361941)) (lf 11658900734477227884572) (lf 121510733373595) (lf 140203773386943)) (node (lf 10773132750418740527108) (lf 15235342531) (lf 14967070879) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 954875284611965060) (lf 123710025113761)) (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (lf 3959857203) (lf 7315497029) (lf 61030211084331)) (node (node (lf 18143619751945) (lf 109963377180726) (lf 18143619751945) (lf 18143619751945)) (lf 66524279119897) (lf 990910679573102740) (lf 140203773485231)) (node (lf 6375858207) (lf 69823216705591) (lf 68725987057741) (lf 3244301))) (node (node (node (lf 188423) (lf 1089543) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 44535120453701) (lf 7181492323)) (node (node (lf 10134659219) (lf 12080021521) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 7449747535) (lf 131407411962027)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622809) (lf 14564368537) (lf 6577340466)) (node (lf 10625756950164884652048) (lf 105015911309487) (lf 139103322218709) (lf 3162395))) (node (node (node (lf 630813) (lf 14227767301) (lf 630813) (lf 630813)) (lf 3020251173) (lf 8560262142083443769540) (lf 6577225764)) (node (node (lf 83417800140907063963435012) (lf 15704342545) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996995749) (lf 8781650092566125297862) (lf 13429788191944845393964)) (node (node (lf 120409073868947) (lf 139652204838996) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 52233044189267) (lf 16980476124)) (node (lf 3615787041520735256611) (lf 1597507) (lf 69825364451359) (lf 3195179))) (node (node (node (lf 647175) (lf 139271) (lf 647175) (lf 647175)) (lf 3154468903) (lf 129206375243971) (lf 1071984270166999206)) (node (node (lf 30238247673875) (lf 128653061865496) (lf 30238247673875) (lf 30238247673875)) (lf 252231819058266134) (lf 5704933395) (lf 69826438291503)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 16980091067) (lf 999920078253801626) (lf 140203706269886)) (node (lf 12148121765) (lf 46734412128323) (lf 17114587295) (lf 3260743)))) (node (node (node (node (lf 873787397950718084) (lf 3244397) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637733541) (lf 12027628456416746422278) (lf 123709622460577)) (node (node (lf 1319057) (lf 15435874311) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 14832738507) (lf 495455339820105802)) (node (node (lf 252219172996694024) (lf 126456051843126) (lf 252219172996694024) (lf 252219172996694024)) (lf 12416639157) (lf 990910679573102740) (lf 16040960209)) (node (lf 14966595743) (lf 69823216672799) (lf 105180088500219139439820828) (lf 3162383))) (node (node (node (lf 1237127) (lf 1089553) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 43985364631620) (lf 15772475619)) (node (node (lf 12013723795) (lf 12482723857) (lf 12013723795) (lf 12013723795)) (lf 31339638579221) (lf 7449731143) (lf 1071986469458690218)) (node (node (lf 50031738740763) (lf 123158724870216) (lf 50031738740763) (lf 50031738740763)) (lf 279256166205636634) (lf 16711885001) (lf 16712007896)) (node (lf 15100813471) (lf 140200551866527) (lf 139103053717709) (lf 3178785))) (node (node (node (lf 1679505) (lf 15033171973) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 117108257235091) (lf 16912449553) (lf 117108257235091) (lf 117108257235091)) (lf 6936804533563976614036) (lf 12396576851988690042896) (lf 139104127639757)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 52232909905947) (lf 139104060407996)) (node (lf 15235063971) (lf 6644342851) (lf 123710025195679) (lf 3178809))) (node (node (node (lf 9961593105864873607174) (lf 10200743943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841239) (lf 1744981) (lf 17114718443)) (node (node (lf 14832378013) (lf 139654620758136) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 53332555817045) (lf 3187075)) (node (lf 56628540203047) (lf 5167980613) (lf 53332690051105) (lf 3244363))))) (node (node (node (node (node (lf 548899) (lf 3162451) (lf 548899) (lf 548899)) (lf 15503515811) (lf 117111478853827) (lf 436900847076114464)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 5167996997) (lf 15638257865)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 828762948696850582) (lf 50583239802948) (lf 16040911023)) (node (lf 4228128799) (lf 16980091037) (lf 68725718605909) (lf 3326211))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 127554490237064) (lf 15503794375) (lf 1013431976446263456)) (node (node (lf 3422724115) (lf 16644104312) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 14832738501) (lf 131407546245347)) (node (node (lf 119307280507017) (lf 109963645616186) (lf 119307280507017) (lf 119307280507017)) (lf 12416639129) (lf 14899937430) (lf 130857723298000)) (node (lf 14966579351) (lf 12819325087) (lf 123709890977949) (lf 3326223))) (node (node (node (lf 9740205138888510980100) (lf 12080685108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102816082649251) (lf 128106595147973) (lf 1053968771877191842)) (node (node (lf 46730922074131) (lf 14228267092) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 16040730831) (lf 8389501035)) (node (node (lf 120407194837147) (lf 139651399532616) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 123709622493337) (lf 2072701)) (node (lf 1335331) (lf 12685090977) (lf 9298167940976408625308) (lf 3227941))) (node (node (node (lf 1679517) (lf 15704563818) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 58829979607107) (lf 56631426072614)) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 15101206735) (lf 1957999)) (node (node (lf 4093911069) (lf 136354475212896) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 423388398255423514) (lf 8523726910)) (node (lf 1351717) (lf 13624713411) (lf 140202833862815) (lf 3211583)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 918844288368394372) (lf 123710025212065)) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (lf 1071961176664260774) (lf 6241787981) (lf 16712016073)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 121510599237829) (lf 131407411994831)) (node (lf 6375596059) (lf 1564735) (lf 53332555767885) (lf 3227913))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 15503843527) (lf 876643)) (node (node (lf 3422773267) (lf 17046757502) (lf 3422773267) (lf 3422773267)) (lf 12282388643) (lf 1695823) (lf 130307900334251)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622745) (lf 15101272277) (lf 811091)) (node (lf 53328528793625) (lf 17114325175) (lf 139103053766861) (lf 3211543))) (node (node (node (lf 368657) (lf 12483338298) (lf 368657) (lf 368657)) (lf 837765199746654370) (lf 128107132035269) (lf 7315431461)) (node (node (lf 46731190542357) (lf 15033573472) (lf 46731190542357) (lf 46731190542357)) (lf 270245118056103956) (lf 14966972615) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 128657088397396) (lf 102815008776339) (lf 102815008776339)) (lf 102816351084699) (lf 136904298930329) (lf 8389361724)) (node (lf 2886000675) (lf 12752224416) (lf 69825498701903) (lf 3227943))) (node (node (node (lf 385041) (lf 16912523388) (lf 385041) (lf 385041)) (lf 1433647) (lf 120410416455883) (lf 131407143526567)) (node (node (lf 7822230220957683957892) (lf 119856968712216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 8265082710607389065360) (lf 69826438324303)) (node (node (lf 6241624093) (lf 136354877866086) (lf 6241624093) (lf 6241624093)) (lf 12685107381) (lf 122610245001371) (lf 17114710238)) (node (lf 11611185315) (lf 1017924579749298371) (lf 140202699612367) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1630279) (lf 123709890961617)) (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (lf 3557187619) (lf 7315628109) (lf 59930565173291)) (node (node (lf 31338296188937) (lf 116560447045686) (lf 31338296188937) (lf 31338296188937)) (lf 1405154423445291032) (lf 120960776315028) (lf 140203773452495)) (node (lf 10805829787) (lf 69823216705583) (lf 68725987057693) (lf 3260685))) (node (node (node (lf 319495) (lf 1106053) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 40136939708425) (lf 6913024067)) (node (node (lf 10403094675) (lf 12080783412) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 6375989323) (lf 131407411765419)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 15101272265) (lf 1859763)) (node (lf 10805829789) (lf 105015911309471) (lf 123709890928797) (lf 3195163))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009387) (lf 8560226109437932765320) (lf 59380205125668)) (node (node (lf 83418980732527781374738436) (lf 15704662122) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996995733) (lf 1712209) (lf 16980484331)) (node (node (lf 837756402579759250) (lf 123159932829786) (lf 837756402579759250) (lf 837756402579759250)) (lf 846779546229620890) (lf 52233044189259) (lf 16980476092)) (node (lf 11208532131) (lf 4765294659) (lf 12913153249393756454942) (lf 3244331))) (node (node (node (lf 385055) (lf 1187847) (lf 385055) (lf 385055)) (lf 4228243499) (lf 129207314784459) (lf 8781695141208057757862)) (node (node (lf 30238650343447) (lf 136349643374616) (lf 30238650343447) (lf 30238650343447)) (lf 279253966913847318) (lf 6107586627) (lf 13503516619794991923246)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 120960977551514) (lf 140203706269886)) (node (lf 810742502000967812) (lf 5167947843) (lf 9371954918371161129118) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 15637880999) (lf 13490512067) (lf 1013431976714764496)) (node (node (lf 1712273) (lf 15436144742) (lf 1712273) (lf 1712273)) (lf 3691405331) (lf 15906480331) (lf 495455339820105770)) (node (node (lf 252219172996677640) (lf 128655075131446) (lf 252219172996677640) (lf 252219172996677640)) (lf 101717107974297) (lf 14967054535) (lf 16040927441)) (node (lf 10671579287) (lf 11732412989545260630046) (lf 105181121531399715726917660) (lf 3211535))) (node (node (node (lf 1368199) (lf 1187973) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 360328107062231048) (lf 15504007363)) (node (node (lf 12013756563) (lf 12483436602) (lf 12013756563) (lf 12013756563)) (lf 33538661834789) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 50031738707987) (lf 126457259802696) (lf 50031738707987) (lf 50031738707987)) (lf 270248416591036442) (lf 14564270233) (lf 16712007864)) (node (lf 10805813401) (lf 140200551833775) (lf 139103053717661) (lf 3211553))) (node (node (node (lf 1286277) (lf 15033475168) (lf 1286277) (lf 1286277)) (lf 7315365933) (lf 1663051) (lf 61029808136231)) (node (node (lf 99516339626131) (lf 16912621692) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571364) (lf 12396644407632502292496) (lf 139104127639725)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 33539064504349) (lf 423388948615282762) (lf 139104060407996)) (node (lf 11476983971) (lf 5570617411) (lf 15101321423) (lf 3277113))) (node (node (node (lf 1302673) (lf 10201653272) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 129207314768067) (lf 16712016103)) (node (node (lf 10268893331) (lf 102266661453876) (lf 10268893331) (lf 10268893331)) (lf 100617327796375) (lf 51132995625029) (lf 16040943823)) (node (node (lf 12684861589) (lf 139654889193596) (lf 12684861589) (lf 12684861589)) (lf 12685058221) (lf 53332555817037) (lf 3195139)) (node (lf 10846928735012479320070) (lf 5704851525) (lf 53332689952801) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea4c0c20d0cf1 0x1f24c1c3e907ce 0x20c43cf49858f3e 0x261e004807d0efe) (w 0x24f24c4c1fb03fa 0x109c292498b87fe 0x263e1ca8766931b 0xd4a4c0c7371301)) (q (w 0x15c24c8c2a706de 0x1b7403549938bde 0x199c4b146dd8dbe 0x1e7441788008dbf) (w 0x1dec4178790932b 0x2666004899780ae 0x191400e499b81a6 0x267e361899d8c86))) (q (q (w 0x2686321847f0d81 0xa3a4d1c77b0011 0x1e043c949a58416 0x26a63cf89a780ae) (w 0x26ae38a87130121 0x1b0c135849f00d5 0xad400e49ad8d7a 0x16bc03549af8566)) (q (w 0x240f589969363 0x26ce31e8738932f 0x13524c5c98b1295 0x5542b949b5882e) (w 0x23c40688906936f 0x26ee384876e9373 0x26f61de83bb0121 0x1a924dfc49f0ea9)))) (q (q (q (w 0x190400e49c18c5e 0x271614680909387 0x271e31786c70d39 0x2424e4c6fb0d85) (w 0x13444e249cb8e0a 0x1dfc3188008938b 0x12744df47818f02 0x27362788734937f)) (q (w 0x19524e7c62d0ca5 0xd8416449d187fe 0xe0c3ab49d3852a 0x275e1c183d293ab) (w 0x14a24ecc7030e55 0x13c428549db8a62 0x277e31a873493bb 0x19e24f0c82d0fe5))) (q (q (w 0x109c4ed49e3884e 0xc96192874093cb 0x279e01280230599 0x1c0c33d49e9852a) (w 0x20b43e749eb8d02 0xac4157801c8f9f 0x94316865493db 0x106c33049ef804e)) (q (w 0x27ce4f7886093e3 0x14b24fac5810e9d 0xc7418349f78bd6 0xe1403549f9854a) (w 0x27f6199822a93f7 0x1dda4ffc5a10ae5 0x10bc33880910766 0x280641d88330a5a))))) (q (q (q (q (w 0x28042f985f50121 0x14b2500c83b1066 0x279c4224a038bda 0x14bc2f0852693cf) (w 0xa9418d8304940b 0x28262e48526940f 0x2642505c5cb0ed1 0xa4c1664a0d8752)) (q (w 0x1da2507c0250046 0x8c4ee4a118b92 0x14e439e49dd804e 0x28562de87549427) (w 0x1cfa50bc7030ee1 0x286e3428a198666 0x144a50ec5910a19 0x11f42bc44098812))) (q (q (w 0xab41824a1f8bd2 0xab41ba83529443 0x1ede41887b69447 0x289603e81430f3e) (w 0x1d9a513c2a706a5 0x1ed2514c769097e 0x284429347b5905e 0x1cf6344873c9457)) (q (w 0x1aa516c313023d 0x17642934a2f8dc6 0x28ce4ee88591463 0x1d0251ac5c90ec9) (w 0x12d43b24a37865a 0x28ee2e786091473 0x28f62e986ef0ed5 0x27e251fc2890121)))) (q (q (q (w 0x1bd43b34a41841a 0x291621386729487 0x1dba523c43f10a1 0x19d2524c5f30e2e) (w 0xe8c5104a4b841a 0x293631686669443 0x281a527c62d0cc1 0x1b845174a51875e)) (q (w 0x2956370872c94a7 0x1d6252bc6f30ec9 0xf942184a598706 0x2976399850a94b7) (w 0x15e252fca1b13e5 0x1cdc35e4a6182aa 0x2996286885494c7 0x2152533c3610679))) (q (q (w 0x1e9a519ca051466 0x291a3d3c07d0f12 0x149c2968531082e 0x17fc2fe850d10aa) (w 0x9c01180210b92 0x17fe19483c88bfb 0x291e153836f05bd 0x29a601380231439)) (q (w 0x10fa535c2a71365 0x14b4312841709ae 0x14dc28688510af6 0x21341b783ce887f) (w 0x28aa536c38f072a 0x175c4ee88550a5e 0x6d43de877d1026 0x1da425f85fd10ba)))))) (q (q (q (q (q (w 0x14c41c8a6d0ece 0x3cc07b811f035a 0x8c52f88690626 0xca41e940538042) (w 0x14e02988448bfb 0xf4411583b11401 0x279402583290d06 0x20ec419801f10c2)) (q (w 0x21544f787bd835a 0xc4c08f810f14d2 0x28ca409c0210046 0x9c0118021087e) (w 0x10fe50288550bc2 0x2172500c32907a1 0x47c0d68813087e 0x10fe18980230042))) (q (q (w 0x9c01187bd14c9 0x1d642bd811f13de 0x21c421f886d0706 0x43c011802100a6) (w 0x297c43488450626 0x12cc51c405381e6 0xc1c10689f2887f 0x3cc42282a50636)) (q (w 0x283a029c0531092 0x1ef652f8869062a 0x2134409c3211441 0x1ef4424831513d2) (w 0x3cc52f886900a6 0x1e8c41387e880a7 0x19ca3dec07d073e 0x1b1c43247e98c7a)))) (q (q (q (w 0x28ae0fc867c93d3 0x19ca519c6e70ec9 0x108c2954a398e0a 0x1d9a532c5df14bf) (w 0x8141834a6d8dce 0x29c6101822894df 0x28ba507c311141d 0x144a517c17d0956)) (q (w 0x109c2944a738b66 0x29de38389ca94eb 0x14a253cc5df0c3d 0xe0c1704a7b8a6a) (w 0x29fe2a6862694fb 0x1caa540c3af0ee5 0x1dda541c70909ca 0x1caa3bbc3b10e16))) (q (q (w 0x26c2542c4cd0982 0x6941e749b18b62 0x11242964a878332 0x16c40ab44498a4e) (w 0x15e42b8852d0176 0x1d5c1c289b09513 0xe1c3ac4a8b8eaa 0x1b844d8806b151b)) (q (w 0x189a545ca8b0dc6 0x27404f88cf0a72 0x2a46383872a951f 0x1032549c4a70825) (w 0x16ec372440d894e 0x28e254ac4ab00d6 0xecc4e24a39885e 0x188a54bc76f0ee6))))) (q (q (q (q (w 0xc0a54cc1c10b76 0x84433a4a9b8642 0xe1c4fd42118e0e 0x2a76106822a93f7) (w 0x2f40864a9f8642 0x1d5c2df8a52817b 0x1b8450a4aa18eb2 0x104a50acaa113f6)) (q (w 0x1fe2551c3e70936 0x205c41447f9905e 0x2a9603e86f70f4a 0x1d9c3b484bf0ba2) (w 0x2aa61ff8650954f 0xf42555c0d10595 0x230a556c8bb075e 0x1b1c3a54aaf8a6e))) (q (q (w 0xe3c1ad83ce9563 0x268e3be89a29567 0x115a55ac52f118d 0x15c44654ab787e2) (w 0x2aee3638aa89573 0x233c55ec5910e95 0x2b060688508957f 0xf3a561caa91185)) (q (w 0x172c55c4ac58752 0x19844694ab98b92 0x2b263c88056958f 0x233c278857d0a0d) (w 0xffc2f585e11196 0x276604f89d89597 0x198a566c6e70ee1 0x89c3738acf83f2)))) (q (q (q (w 0x7e420b866495a3 0x1cac11384570dce 0x199604f809b0d1a 0x46c0c380c51311) (w 0x20ec04982f3023a 0x2622569c29310ee 0x20ec04980f501ee 0xca445b4ad590ee)) (q (w 0x2b4e56a8ad315af 0x22ea56cc0f30a59 0x22cc5698adb8642 0x198c21b841b0a6a) (w 0x2b3447144378cc2 0x2b541794ad38dd2 0xcc445b88b30526 0x22ec569838f0652))) (q (q (w 0x261a569c6eb0642 0xbdc0e6829f01ee 0x21dc41d809305e2 0x1dc41c78adb15bb) (w 0x238c56985351166 0x1b9c37486ed0dd6 0xffc46383f3086e 0x79c1f886651186)) (q (w 0x22ea21bc8d70c5e 0x1dc41c78add075e 0x1bac47185351166 0x198c37386e90dda) (w 0x26c21b822303f2 0x230c1ff88c707e6 0x18bc0f383f10cca 0xebc3b8443791ae))))))) (q (q (q (q (q (q (w 0xc444eb88b695a7 0x1b9456988bb15b7 0x1b9c374872911c6 0x27c04e805d00b6) (w 0x7e4331830d11ae 0x236c21b830d0446 0x230c1ff88c70a66 0x26c32883f10cca)) (q (w 0x10de0f388d70c5e 0x232c09485a50aa1 0x2b2c28384f10a5a 0x230c20b857b118e) (w 0x2b2e06682ca8ccb 0x1e443e1805703da 0x13e4004877b0efa 0x21dc41d80930e66))) (q (q (w 0xc2c29087728ef7 0xa5445d88bf0772 0x22fa1dcc2910526 0xc741bd88bb0536) (w 0x1dec39a83b9116e 0x16ac29a88cb1166 0x19840e484190cca 0x18bc186821f0cc6)) (q (w 0x2ab210fc35b1186 0x88a1bdc09d0622 0x1d5c3aa821f159e 0x1b9c38d868b0d1a) (w 0x193c394872d11be 0x1b1436386cb0d92 0x26c0418081086e 0x79c46b862f013e)))) (q (q (q (w 0x122c234421f8cb6 0xbca1dcc6a50d3e 0x14cc46344378526 0x148629e88c307fe) (w 0x199617a829315ad 0x1f6c23487890ffd 0xf6424385cf0b96 0x9540e58277046e)) (q (w 0x1a743b28767131e 0x1b9c39546a58d3e 0x193c317809f0d4a 0x1a9646b89d911c6) (w 0x233c55a83ff155d 0x89c10688bb0d4a 0x87c469809b0d06 0xd6c1e446a583ce))) (q (q (w 0x1e264d4807c8ef7 0x1dfa332c30d0cc9 0x1b14396477f9062 0x18bc328809f0fb7) (w 0x234c35288d70d06 0x33c4cc421f843e 0x21dc41d8093018e 0x26a6363874c8d4b)) (q (w 0x18bc36484010ca1 0xaa4155801c93b3 0x13cc27a8998955b 0x2ad61c182e4955f) (w 0x194256bc6c70ea1 0xc6c1e94add87fa 0x2b86374866295bf 0x88a571c375117d))))) (q (q (q (q (w 0xbca572c09b041a 0x14f44614ae78536 0x19fc323873895d3 0x195c04f86c50e5a) (w 0x3b416b80170032 0x20fc299852101e2 0x87c46b862f00b2 0x18bc32940f1821e)) (q (w 0xb42323c8d705af 0x191a575c8b7062a 0x87c5754647843e 0x3c446d835b0186) (w 0x191c36388df0706 0x1d5c46f40f191ae 0x3c436288d70d8e 0x2bae241857881e3))) (q (q (w 0x19e2078c0f10c8d 0x84c33e46478426 0x14fc4e888c295db 0x22cc29a88c70c5e) (w 0x3c646b821f01e2 0x1982577c38f0ed1 0x77439c4af18dce 0x2bd61ad82c895e7)) (q (w 0x1ca257bc3ff0a0d 0x2be604f86fd0dae 0x1d3a57dc36f0781 0x1d4c1e74afd86b6) (w 0x20fc31f89c295ff 0xa4c39a49c390f6 0x18b40fd86629603 0x171c2ec85c49607)))) (q (q (q (w 0x4d2582c05d00b2 0x2c264598b07820a 0x275e04e830d13ad 0x1da41c78383079d) (w 0x2c1447185c9013a 0x1b9c35d88d69617 0x1d9422f862b0d32 0x2c2234cc55f0e6a)) (q (w 0x27404d830d062a 0x13c42e486989613 0x41419181348d33 0x2c3e04e809b161b) (w 0x15ec5878ac11165 0x1d4c57783ce9623 0x17242bd809d0d32 0x17644658b05118e))) (q (q (w 0x22dc58888bb0526 0x231c278860d1616 0x183647185d91196 0x194234cc0d10599) (w 0xffc3948b0b8d8a 0x2c4e04f872a9623 0x143412e816500ad 0x27641ff89d11552)) (q (w 0x2c4c34088c30c5e 0x1f43ce877d0f22 0x1ba44698605030e 0x1da4373827f0dde) (w 0x21dc41d80930eca 0x1df646b88e30af6 0x27c58aca330e51 0x1834467877d0dae)))))) (q (q (q (q (q (w 0x2c1446385c911c6 0x17842f585c08c1b 0x183602e80590c1a 0x2b544c4839305e5) (w 0x1cd420c841b09f2 0x22ec45986630cc2 0x1a3419083311186 0xc3443b883b0126)) (q (w 0x22fc45b8b05852a 0xdd41c186350e5a 0xf441e788d30ea6 0x274373876d0e06) (w 0x170c57c88d7013e 0x232c02c805d0bc2 0x13dc56a4b178bd6 0x1bac17882f30e6a))) (q (q (w 0xca445988b7160a 0xa6c317830d0662 0x2c1434188d2960b 0xea41e988bb117e) (w 0x1dc43a9838f075e 0x27458b8b130e52 0x2be446b88cb013e 0x17ac02c85e10b86)) (q (w 0xfc428c4b0580ba 0x2c660828a7a962f 0x2c5a58dc0e105c9 0x105c5784b178186) (w 0x2c7e14982c8963b 0x17da590c6350cc1 0x20c03f85ab0b6a 0xe8c45f460d8c1a)))) (q (q (q (w 0x2c961b0874e9647 0x39c09b4b27917e 0xc4c45b88b30a6a 0x27404d830d0622) (w 0x1dee1c7877a9653 0x1da41c78afd079d 0x2d40864b2b813a 0x48e03f887b0246)) (q (w 0x1b9c596c6c50e51 0x15ec5954b2f8e96 0x183446f88e30b92 0x18b4469460d960a) (w 0x1b143a54b058d02 0x234c31a88d69657 0x1ca2598c7030dfa 0x22fa599c8d70dfa))) (q (q (w 0x2ac446b4ae795ce 0x1d3a59bc6fd166b 0x3cc1794b398af6 0x640aa8aea9677) (w 0x2cfe1d48772967b 0x2a0445d4b418c1a 0xe3c1794b439652 0x2a0445d87730536)) (q (w 0x14cc46d8b4301e6 0x2d063068b41117e 0x1d925a1c3950ed1 0xa9439c4b458dd2) (w 0xe3c57f8728968f 0x2743b287690dce 0x2d264718aff813e 0x2d225a5c6e70e51))))) (q (q (q (q (w 0x2d045a4c8e30b96 0x209c3e081b29683 0x2bfa5a6c07d0f46 0x2b1a57fc8cf0b96) (w 0x105c37387031662 0x238c306852d0ede 0x170c4678b4115fe 0x232c02c805d0b82)) (q (w 0xdec4eb88b6958f 0x1e8403e437b861a 0x2bfe2788af693af 0x14bc29b88c71186) (w 0x2b1e465857b158e 0x93a5a0c2ab0e71 0x2c2445d4b4f935e 0x81c33a4b099652))) (q (q (w 0x1c9c37d88d69653 0x2d4604f86c50d8e 0x2d4e04f809d0c4d 0x16402e85c30c1a) (w 0x18b439a4b55958e 0x1ca436b88d696af 0x2d6604f86e70dd2 0x14925adc5cb0eca)) (q (w 0x2b1c3068661082e 0x238c3b786e70c5a 0x233c465860d16b6 0x2d6e4698b550b6a) (w 0x2d245aec7030edd 0x233c465860d16b6 0x1ce25a4cb550b6a 0x189c2e04b55933a)))) (q (q (q (w 0x16402e8ac71692 0x2b1e306809f013a 0xdec1c783a915cd 0x2ec1a9437b8ee6) (w 0x1fc43d810d017a 0x2d261c7876695cf 0xf225adc3ff0879 0xffc2864b5f8662)) (q (w 0x2d8e37386bc96c3 0x1dba5b2c1f91535 0x11fc00e4b678e1a 0x42415682af1512) (w 0x2da639c8a898a5a 0x16415682b102ad 0x21ec4f64b6b80fe 0x2db639c89ed907e))) (q (q (w 0x1645b7c0bf02ad 0x18343b94b7180fe 0x2dd61c783ce96e7 0xdd41e4812915cd) (w 0x22ec04e8395117e 0xe3c5b94129871e 0x78c4ce825095cf 0xdd41a9835102aa)) (q (w 0x2b9c4718395117e 0x16c41f887b071e 0x2b9e39b8ac70102 0x1dba559cab30ecd) (w 0x2ec5754b778c1a 0x2cdc5bb4aeb8032 0x2b625bbc8df0af6 0x22ec330837b082e)))))))) (q (q (q (q (q (q (q (w 0x1dbc3738773075e 0x2d743b788d31662 0x2da21bdc60d16ee 0x20fc43d8b31933a) (w 0x2b1c306810900fe 0xf5c3f9841c96d3 0x87c3d08655105a 0x173c3b3827b00fa)) (q (w 0x198c5b4877d0ba2 0x10cc43b80930cc2 0x1cec30685250aa2 0x1694467810511a6) (w 0xdec47185ab118e 0x2adc283477d958e 0x27c04d872f160a 0x1ba459888d68f43))) (q (q (w 0x183403f883f10f6 0x1fce563837b11c6 0x231c2bd87a10ef9 0x16ac30685250aa2) (w 0x41439d8ac70b4a 0x1df608488d30fe6 0x1a0433c82ff0e71 0x14942a8877d1386)) (q (w 0x16ac2d2873b0c1a 0x1df60828109158e 0x1e864e1842d16d9 0x238c3f9cb59149d) (w 0x105c3d08ab791a6 0x1df61bd81090efa 0x1e8620b837b156d 0x19b6335866d1625)))) (q (q (q (w 0x1e8421689ed0e72 0x1df6306877d0a5a 0x1bec35e81e1049d 0x2dc42bc84830dae) (w 0x10b43368739135e 0x20fc43d808300ba 0x2b1c306808100b6 0x11fc0f08b4e8cdb)) (q (w 0x1e8639c86bb0d7a 0x238c46984170fe5 0x1d9a3f9c37b0cda 0x4a446988e316b2) (w 0x18343f985250a5a 0x270a55bc37b11c6 0x19f445f8691167a 0x9f40fc829b154e))) (q (q (w 0x1d9c17b82f30dce 0x21dc049808300ba 0xc3456d49c38cb6 0x3cc0948ab71386) (w 0x22ec3f985250a5a 0x238c306809d0efa 0x2b1c2d288cf06f6 0x1df607082e08253)) (q (w 0x2cea3f9c1670c09 0x2dd43b349c3871e 0x1b141ad87290dce 0x27c04e874b0e9e) (w 0x238c46f857b154f 0x14c44c6437b86f6 0x4a6094837a956f 0x1742e385330649))))) (q (q (q (q (w 0xc9609488db00b2 0x183419285f9151d 0x171a192c12911b6 0x27402c805d0c4e) (w 0x15e21bdc60d013e 0x2cf41ac87390d72 0x2a3e1c78395117e 0x2bac2bc86b30edd)) (q (w 0x28dc46d4adb8e72 0x2ec56d4aeb8252 0x1745474adb8a4e 0x2b6c47182f30106) (w 0x22cc086830f0176 0x1fc43d808300ba 0x22dc149852701e6 0x267459a4a8f9176))) (q (q (w 0x21ec54780ff0e72 0x18342938aeb107e 0x15ec56388df064a 0xd2c09183c8951f) (w 0xf942bc8519068a 0x20fc43d89af07d6 0x18342938525013a 0x22dc5478b27158e)) (q (w 0x237c2bd837b15d6 0x14e42e34123864a 0x236c02c805d0a66 0x1d02091c1230252) (w 0xfac2bc43258666 0x4a419288da868b 0x2dac1a289ec86f7 0x1c344c788e2868b)))) (q (q (q (w 0x10c402e84830dce 0x14f443d808307d6 0x2d9c1e083ce93db 0x22fc4f687a10ea6) (w 0xfac2418431135e 0x20fc43d808300ba 0x274040807f00b6 0xd1445d837b0a7a)) (q (w 0x48c09488db0e72 0x2c821a2c60d158e 0x235c47187a18dd2 0x27b436b89a093db) (w 0x26bc5b9842d11a6 0x15e45b8834b069e 0x20fc43d8739068a 0x105c0918ac70c1a))) (q (q (w 0xfb43368430868b 0x48c43d8083068a 0x4a446d837b0a7a 0x148410f8654868b) (w 0x48a290c62b069f 0xc3c179466d956a 0x79c33688b70526 0x2d445d8ae713a2)) (q (w 0x20fc43d899d0212 0x150445985ab118e 0x3cc1bd853d1186 0xd1429687370c56) (w 0x2b1c091812911b6 0x236c1bd85210c1a 0x18d41a745218252 0x2f441f8a8911ae)))))) (q (q (q (q (q (w 0x18341a2852d00fe 0x1504290873910f6 0x48c09488db06f6 0x19fc33c4123958e) (w 0x2f417f812311a6 0xd1429685210e72 0x4a446d837b0a82 0x48e306807f10f6)) (q (w 0x2ab2094c2ad0e71 0x199a1a2c83f10f6 0xa54164434f83f2 0x1486417882286f7) (w 0x19b6015802f0a35 0x19fe015817f14a5 0x1e72411c3e70905 0x5d42bb499d905e))) (q (q (w 0x18b4317896c93db 0x2a3e0d2852c9513 0x26f4556c5f50ee5 0xdd43ac49bd8122) (w 0x2b9e299851695b7 0x2bae14a82931225 0x1cf2582c68b1431 0xbc28c4b138a7a)) (q (w 0xec43b84b218056 0x1caa598c70b164f 0x17cc4dd4b3d8e16 0x1c2c1dd8770969f) (w 0x2dae278850696d3 0x2aa251fc03f147d 0x12942774b6d8c5a 0xb7c0bf80ec96e3)))) (q (q (q (w 0x16ec0354b7385c6 0x16f40354b758b72 0x19043234b778b7e 0x165c3f9874e8c8f) (w 0x5d44df806a8fe7 0x2de62b9857104d6 0xcf25bdc5ab0eb2 0x253a5bec29b072a)) (q (w 0x8341814b5596aa 0xc441d1891696ff 0x2e0e1b783c89703 0xd641a881751359) (w 0x2e1e3168662970b 0x253a5c4c4ed0e55 0x1b9c4d586630c6a 0x224c46385f30ef2))) (q (q (w 0x2e2e23d83ee9357 0x8344a686e916a9 0xab41818a210212 0x2e1c44988570642) (w 0x82404889ab12aa 0x28840858893118e 0xc0c0fc820d129a 0x1d324d5c321055a)) (q (w 0x5c40e24b5586b6 0x1c2c4de4b8d832e 0x26f63b887730be6 0xb225c7c5c90a49) (w 0x9341a84b9183ce 0x2e562e587649727 0x2e5e20b8a350a59 0x265626e899500f9))))) (q (q (q (q (w 0xd4a5ccc5cb1689 0x1f6c3a64b9b971a 0xdc44a9806b09d2 0x1f6e1ad837506e6) (w 0x231c42b868d0796 0x2e7e3738a34973b 0x7e417a4ba18a5a 0x2e962c0874a9747)) (q (w 0x2e9e05b817301dd 0x2e425d4c3750ead 0x2e461e5822d06b6 0xd6c5d5c0c30595) (w 0x9cc13882f0975b 0x9ce41687ee84e3 0x1fbe02b84030f2a 0xda41b3859507b6))) (q (q (w 0x2ebe3a6874b0ca2 0x2e5a531ca6306a1 0x19a617a866901e6 0x26f644988c71379) (w 0x225cbcb9b079d 0x3143c6877f8efe 0x2e6e08e8119008e 0x254c3168baf0e69)) (q (w 0x1c944a586c50dae 0x1ba44a7868d1712 0x1b9c21988c510aa 0xdd41b886e4975f) (w 0x2e2439284a5172e 0x19cc39b863d0e56 0x2ebc4a684270d0e 0x255414988c70dce)))) (q (q (q (w 0xcc41948903137a 0x2ec64d58917173a 0x293c20b8b8f0ec9 0x2ece0e083ce971f) (w 0xf545cd82ef0ecd 0xf3c5cb81ad135e 0x215444888c710ae 0x26be4768893118a)) (q (w 0x1f6e46388570fb5 0x255414989af0cd1 0x2e3a334cb03137a 0x25543ed86690a6e) (w 0x1982334c433137a 0x1a3433449af87be 0xc3419883291206 0x2ec44d58917173a))) (q (q (w 0x28d456c82f48cd3 0x2e5c39b867903f2 0x2a444e54ad9918e 0x2b642768b89037a) (w 0x224c46387db079e 0x19a44a68687084e 0x26f44aa82931762 0xc3419883291206)) (q (w 0x19a64d58917173a 0x1caa3edc19d07a1 0x1cb24e5c725094a 0x16044a44ad98c3a) (w 0x2e5e3978650971f 0x1e6602b88170f31 0xb2a5cdc5711291 0xda43a78b9d82da))))))) (q (q (q (q (q (q (w 0x2ed61cd87889763 0x2ede06683690595 0xe745dcc5d10ed1 0x9fc13e82f09777) (w 0xd9c2ca8056977b 0x2efe3a6874b06d2 0x165c5e0c3690e9d 0x1b4436980569787)) (q (w 0x20c43c98bbf178b 0x224451d807d0f3e 0x2ef45dd88c510aa 0x2f1e5e182930622) (w 0x19d25e4c1ad0c15 0x1a0c31e81131746 0x1bbc4a68443129e 0x180403e86f3097a))) (q (q (w 0x22443738bc7177a 0x1e743a582931776 0x23145df8791105e 0x173c03e460190aa) (w 0x18043b387650736 0x2efc3c8882f0f3a 0x2eec46288551122 0x20c43c98bc48c03)) (q (w 0x22443c8c07d0f3e 0x2ef45e188c510aa 0x454165479d8526 0x12f430184430e92) (w 0x2f1c3ce85cf096a 0x1e423cec2931776 0x1d9c3b2839b0b9e 0x231442a88910f3a)))) (q (q (q (w 0x18043c8cbc31776 0x1e762f087728c03 0x9424dec9bd12a9 0x267403e4ba384ca) (w 0x1d9c51d8bb4933b 0x121412e8bbb1786 0xc445e382c90e9a 0x240c4a9806b0526)) (q (w 0xdd41b98371035a 0xf2c1e8835b06de 0x215444888c710ae 0x26f44d58917118a) (w 0x198a5dacb0512a2 0x253437381f90c96 0x79c34187290446 0x1d341648b910d8a))) (q (q (w 0x12c149831109d6 0x70c481895300d6 0xdbc1ba837306e2 0x252c1e583d106b6) (w 0x224c4638857176a 0x245c58289510cd2 0x1b743ab4b919356 0x1b6436d806a976b)) (q (w 0x13ac122806a978b 0x2f2e5e2872914c6 0x1ac04882651349 0x1cac4e5872509ce) (w 0x2f2c4a749a58d06 0x6f44d2894d0dd2 0x6b45e3894b0382 0x224c4638857079e))))) (q (q (q (q (w 0x2c144a889ab122e 0x2e441948903137a 0x13ac4a54bc78dce 0x1ac36287910e52) (w 0xd6c1b983710e9a 0x26f44638857178e 0x240c4d58917061a 0x2e4419888ed0652)) (q (w 0x2c144a886691272 0x28bc3ac47918dce 0xdd41e78a2f8eae 0x215c3c88bc792a6) (w 0x8f41364791918e 0x139c110806b0122 0x2f36394872509d6 0x2f3e38086ff0121))) (q (q (w 0x1a742aa845f1735 0x15ec2e4863513be 0x262406281188aab 0x19841ef82ef0836) (w 0x253431a89df0cc6 0x231c5e7894f14ee 0x224c46288551122 0x15544a742ef8526)) (q (w 0x1d2c46388571796 0x26945e6894d0d8a 0x6b40e081bd05de 0x224c4638857079e) (w 0x1d9c1ce87650526 0x240c3c886011296 0xc3419888ed0652 0x2c144a889bd1722)))) (q (q (q (w 0x26ac48b86691272 0x1556275862485df 0xdc43a7806b0af6 0xbbc1ad8373078e) (w 0x1d942e486011296 0xc344de88c710ae 0xca448189ab122e 0x24e45c8833111da)) (q (w 0x1e4458289510cd2 0xbbe4638857178e 0x15a300c1a306a5 0x1e4c5df86cf0d9a) (w 0x1bbc03e879f1062 0x5c41e646699786 0x1e4e35885768f23 0x11523cfc049026d))) (q (q (w 0x267a4d2c4270a6e 0x11f450f834d02aa 0x1c3c35d499f9292 0xbc24d5c47d0c7a) (w 0x131c39649bd83f2 0x13143954b918e4a 0x172c4cf4b9b89a6 0xe3c44988570ed2)) (q (w 0x24437386e9129e 0x224c46383a5074e 0x253417783a912aa 0x2efe0df83d2933f) (w 0x25541c7899f0ecd 0x1aea4cfc2ef0752 0x28bc1e94bc788fa 0x1b5c3ab4bcb86ea)))))) (q (q (q (q (q (w 0x2f3e0e083d2979b 0x2f144a74bd186e6 0x215c37386e90e52 0x70c2fe4bd3918e) (w 0x23b45ebc36f17ab 0x245c5c083131206 0x1d9a5c0c2ef0746 0x25541c78bd117a6)) (q (w 0xe9c04884e70752 0x224c46382ef074a 0x64c07a898897a3 0x1da417882f307e6) (w 0x24e4362862d0ca2 0x22443738baf0e52 0xa4c4a688c510aa 0xca447689030ece))) (q (q (w 0x25445c08bd10662 0x267c4a584e7160a 0xe9c04884af071e 0x255444988c7074a) (w 0xbbc1d189170752 0x10bc33e499f929a 0x149407f85509703 0x18fc50d801d0a5a)) (q (w 0x131433d8673040e 0x1cac27284e70986 0x215c4cf8a770d06 0x231c1d283a70122) (w 0x15c2177c2ef1126 0x12409a499f88fa 0x2ebe1568b7e94ef 0x208a551c02f1545)))) (q (q (q (w 0xac5d348238936 0x2e3604e8b8c974f 0x10520fbc02d03ed 0xbc2074415805e) (w 0x104e0178412881f 0x43210bc03f042d 0x1044e2410d807a 0x71604e81c4938b)) (q (w 0x3ba025c03b0095 0xac07640ef8056 0x3ae01580ea81db 0x1042277c09f09dd) (w 0x1042184411805e 0x2f601e80bc8863 0x1032549c02f1525 0x10452d440d805e))) (q (q (w 0x2dc604f8b7094b7 0x11a06ac02301a9 0x26426e40478042 0x137e04c84de89bb) (w 0x100a022c0210089 0xe420e4403804e 0x7fe01b81fe883b 0x3ea100c0370401)) (q (w 0x940f640fb806a 0x36601180d883db 0x6d206bc02301ad 0x25c0d941b5812e) (w 0x272631e89c88367 0x84207cc03501f1 0x10454b42118c82 0x28be04e8a2e952f))))) (q (q (q (q (w 0x27324c4c0371311 0x1e0c0044bd18c5e 0x1e163c280088f07 0x15a004c7870011) (w 0x1e5402b47878f2e 0x15e3cd80568f2b 0x1f23cbc7a300f9 0x202427d407d8f4a)) (q (w 0x1e8e40684fa8f37 0x13ea3d2c80709f5 0x20bc3e544fb9016 0x1f4e41787d28f97) (w 0x1e923f2c82f0fc9 0x20c43d447a5905e 0x1f1641887c48f53 0x1fea3eac8310fa9))) (q (q (w 0x20c440d47fb9062 0x1e3e416878e900f 0x1ec23d5c82d0f55 0x20b43e347b1905a) (w 0x1e0e41687828f8f 0x1fd23cdc82d0f35 0x209c3c347f5904e 0x1e5e41387968f0f)) (q (w 0x1f23c2c8170f09 0x1fb4004407d902e 0x15e3f680568013 0x7201ec03d0039) (w 0x20cc00e40898112 0xc6018801c8fdb 0x7201dc03b0039 0x10400e403f807e)))) (q (q (q (w 0x216042801c8083 0x72043c0870039 0x21ec00e480990f2 0x203644b801c9017) (w 0x7240bc88b0039 0x21fc00e481b913e 0x20b6441801c904f 0x72417c88f0039)) (q (w 0x22bc00e48319146 0x21e6453801c9067 0x7243dc89b0039 0x221c00e487f9156) (w 0x76449801c9107 0x242008c0110121 0x5404840138026 0x24641b8090802b))) (q (q (w 0x112023c033008d 0x25402340458066 0x11604a8044808f 0x1fb2025c0290095) (w 0x20d401847ed803e 0xee014803a8063 0x202a404c83d1011 0x20fc048480b907e)) (q (w 0x20de1d18a228123 0x205a406c85b1019 0x218c40d4817909e 0x209e42188269037) (w 0x20ba416c8471059 0x219c418482f90a6 0x20ce43988329063 0x21ea43cc86b10f1))))))))) (q (q (q (q (q (q (q (q (w 0x21bc43f487b90be 0x21fe425888290df 0x1b0a00ec8570039 0x19f2132c6bb04ca) (w 0xb9a441c041007e 0x55a443c02d0056 0xbc28a488b80ce 0x424182488f8056)) (q (w 0x2c00682b69127 0x226e0ab8576912f 0x1ce244fc63f0ce5 0xaa439c48a38c86) (w 0xac17148a78c8a 0x18bc32848ab805a 0x1942511c831115f 0x2f665448bd38d8e))) (q (q (w 0x55a5edc8af12f1 0x1b1c4bc4bdd8346 0x256a5edcbdb17bf 0x2b825f0c9650b02) (w 0xf42944ae18c6a 0x170c3364be38082 0x19ca5f2c06300be 0x9941274be78d02)) (q (w 0x23c2658be98d86 0x2fb65e286ba97d7 0x2fbe1268bc50d79 0x17da5f8c19d0389) (w 0x247a5f9c08300fe 0xe041704bf58d8e 0x11443934bf781d2 0x9345c2444d889a)))) (q (q (q (w 0x2f8c1f68528970b 0x1314267845a97f3 0x259c2c0895c97f7 0x14641f2852897fb) (w 0x300611f86be97ff 0x141a601c29b05e1 0x301e2c78c058802 0x30260d987870f81)) (q (w 0xfbc25484a70ea9 0x1ec44eb4c0b937e 0x1d641c386dc981b 0xcd43a04c0f8eaa) (w 0x304614a87348e83 0x5400880131019 0x27ec3ab48cb9196 0x303c2df85bd0dba))) (q (q (w 0x26404b86088b7b 0x304e09f89988dbb 0x1cd260ac0f30609 0xe5c3c44c178c5e) (w 0x1b244d34c198732 0x13ba60dc653130a 0xe541794c1d8986 0xcd619a8744983f)) (q (w 0x3443a2c57d0a11 0x308e08283049843 0x291426981a70bed 0xf3a612cab713ca) (w 0x136c3014c27835a 0x144a615c57f1853 0x135c3944c2d8a6a 0x30c627b8734985f))))) (q (q (q (q (w 0x4142934c338c72 0xb3261bc535186b 0x2b2258bc655162e 0x22743c44c398f4a) (w 0x15c4104c3b91a2 0x13e43c14c3d8daa 0x31062be8af6987f 0x15043a04c4389e2)) (q (w 0x31162c78c288e83 0x311e27984f51345 0x15f4624c4f11581 0x1cbc28186549897) (w 0x269a626c2cd0a07 0x19ca627c5930b1e 0x16146024c518df6 0x314e1ff89008b0b))) (q (q (w 0x27b219cc3390ac1 0x12a4207806b07ce 0x19b428b851b0a92 0x2f722a4c26b0b56) (w 0x1ac4df8577016e 0x19b45bd854902fe 0x16ac3ac875504d6 0x27b626588228a93)) (q (w 0x2de63ac8b790ea9 0x1962512c2791449 0x1bc460d4b7b87e2 0x10b433e4c1b8c5e) (w 0x54008803e98ab 0x31660ce83ce98af 0xa541af80d30595 0x191412186bc98b7)))) (q (q (q (w 0x317e0688b6098bb 0x344630c7411085 0x10d621a860898c7 0x3e2632c43f0c05) (w 0x30361798bbd181a 0xfd627983f50a0d 0x319e27a80cb0a11 0x2b2462783f50f06)) (q (w 0xfd64ce89d7130a 0x2b2462784010a19 0x2b22634c99d130a 0x14242868c470802) (w 0xf761ee873498d7 0x315a636c3ff0a15 0x29d2109c213085e 0x20ca53ac1050a7e))) (q (q (w 0x2822637c2af0562 0x77c1274a0981e6 0x13cc27a877e98e3 0x31d66278ac118e7) (w 0x308a63bc6e912c9 0x18cc3c04c798646 0x31ee3408a448f03 0x274263ec7fb1309)) (q (w 0xffc2204c7f8c5a 0x2b24064877e9903 0x1424283840107f2 0x26744c28c4f18e6) (w 0x320e317890a8193 0x8e2632c5cf18c9 0x1c27d469b8d36 0x1eec0a14c85800a)))))) (q (q (q (q (q (w 0x32260828132990f 0x8c01080530235 0x1a5e34b823880a7 0x10fc2ca8c090c11) (w 0x30da604c5cf18ca 0xf9401f4c8b8b92 0xc2415782b10a26 0x3236082830514f6)) (q (w 0x25ba647c4d90c11 0x30244c24c918dd2 0x14d46464c09934e 0x30a62ca8c28991b) (w 0x472507ca0f1091 0x32564588c9381e6 0x203a64bc01310f1 0x47264cc59d0f0e))) (q (q (w 0x50a64dc191030e 0x1da20c5c18b0156 0x2e3a2acc33d0ab2 0x4c4164b8f8b22) (w 0x327645b8011002a 0x1d3264fc49909dd 0x328e1b18ca18da6 0x31941b184910f11)) (q (w 0xe643a7874b0c06 0x307a652c769072e 0x12f42214c1f8536 0xe5c4c24ca7887e) (w 0x96419d4ca98732 0x182a655c3630e9a 0x2b2a656c099012e 0x2612565c29506be)))) (q (q (q (w 0xcf412b8279189e 0xd7c5ce4caf8682 0x1e5c40a85d686bf 0x32c0c78a248baf) (w 0xa54165833d0676 0xd7e14a835e902b 0x3aa512c5310a4d 0xc0a5cec173016e)) (q (w 0x123c3024cb1841e 0x68c2bb448f8c12 0xabc32287389967 0x32ce6598570996b) (w 0x32de1f28447081d 0x10f265ccc730e69 0x74c34b4cbb89b6 0x1a5e2d5851683a7))) (q (q (w 0x181a3c7c78f0f29 0x126c2074607835a 0x144c65fc3e7197b 0x2ac65785089983) (w 0xbcc60684f50146 0x30a45644caf8536 0xabc6584cc38fe6 0x33161b2874e9963)) (q (w 0x14dc4c64cc78b2e 0xc8c29d8b06931b 0x15c4024b078386 0x16942ec86229993) (w 0x15cc0de81569997 0x2c42d85a51996 0xe145ba485b9532 0x145a54ccc0f176a))))) (q (q (q (q (w 0x18343144bb58b6a 0x1472306c09d013e 0xac01788570b6a 0x18363068b528a3b) (w 0x27404f81230c49 0x178c2ef8c5696a7 0x303c2dd8a989997 0x303e0e186229533)) (q (w 0x333619d86950ecd 0x333e0e582550471 0x1efc07d81b50231 0x13c42b04cd18f5e) (w 0x3356275862899a7 0x26404a84451181 0x336627889de99af 0x29e266dc3f10a25))) (q (q (w 0x1bec33a4a7989ce 0x337e2e98a5699bb 0xf2670c1c3026d 0x2fa2671c013002a) (w 0xa641654be98e6e 0x9ec17a4ce5818a 0x6544c24ce785e6 0x67c0864ce98976)) (q (w 0x33b61b082ca99d7 0x1492677c0f71311 0x14bc2894a97952e 0x33ce4d38ce899e3) (w 0x33ca67ac3d70839 0xa5c39a4cf38072 0xd9c6504cf78c66 0x314631e8c509943)))) (q (q (q (w 0x21ea4cbc1e9132d 0x33e646780130022 0x194c67dc7310591 0x18ac66d865099fb) (w 0xd5c1428ba299ff 0x73c11b4ba3944e 0x98c1ac4d0184ea 0x5342bb4d0386a6)) (q (w 0xe241c5806a9a0b 0x19c03286e48717 0x342607382e09a0f 0x145a16bc1eb05ad) (w 0x14cc5904d0b8a5e 0xe0c1ba82b69a1b 0x4b215bc00d0016 0xac01481bb0202))) (q (q (w 0x343e26585768203 0x2662688c5910e9d 0x242689c40107f2 0x1c343b84d159662) (w 0x34662a78ce09a2f 0xffc5098a1d10bd 0xcd2509cd0d10ae 0x284c06888430a82)) (q (w 0x142a2a0cd0d10ae 0x15044294a138e5e 0x14f419987428a83 0x32222a0c68b0a82) (w 0x2a5a3a1c02b0052 0x13cc4cb4a1d8bc2 0x2c2c3aa4a9789ea 0x18b4286857b1913))))))) (q (q (q (q (q (q (w 0x318406886851036 0x21bc686885707fe 0x2c006800f0a82 0x150650c868f10a6) (w 0x1a1631886331345 0xcb62a0832d108d 0x1a3e62387c303d9 0x217a50cc539146d)) (q (w 0xe0c4378a191a22 0x215c007800d0016 0xcb4443835b1a1a 0x242196c541108e) (w 0x1dcc38587090bea 0xecc04845418ee2 0x1dcc3b7870b0e12 0x17cc2fa8d149a37))) (q (q (w 0x17245a14d159a36 0x213c152884b1a37 0x161c4064d1d854e 0x4e4336857310ae) (w 0x2c3a78b7d0af6 0xe0c437800f001a 0x221c1ad82a7109e 0x3400582a51096)) (q (w 0x34544398d1d001e 0x20342e5885e910f 0x2c28d85ab0b6a 0xbc015800f001a) (w 0x347e55588269a3b 0x3486014802d0459 0x85a691c7050ce9 0x1af4141824f055a)))) (q (q (q (w 0x194441886e70d8a 0xffc3168ae10cc6 0x88c429881b03f2 0xb4690868d0d06) (w 0x3c39b80610052 0xf42030c00d0016 0xebc44b4d258386 0x1f6c04848978752)) (q (w 0x1dc43b9870b0e12 0x221c0308873112e 0x221c44b854080c3 0xe3c0d683d08a83) (w 0x16d442f87690c0a 0xac28d857b1a3a 0x742a08873005e 0x34007800b00c2))) (q (q (w 0xd245b187668fb7 0x1b1c41883cb071e 0x2c94362835b102e 0x1f6c437874b0e9e) (w 0x146c2bd854110e6 0x221c4168061003a 0x2c39b802f0056 0x20c2030c00f001a)) (q (w 0x1b1c5f284ef178e 0x1ca4392861708a6 0x1b9c437874b0d8a 0xe3c3b487671a3a) (w 0x34005873700c6 0xd26590857b001e 0x11f429884ef0e51 0x1aec590806317ca))))) (q (q (q (q (w 0x1b9c29784538e6e 0x1e222a0cb210ece 0x181463287f3030e 0x1d8c13f852f10be) (w 0x15ec41e8835003e 0x5ac08c47db9642 0x14b467980f302ce 0x10c4413866104f6)) (q (w 0x14c429a862d0cc6 0x114c37d86ff1036 0x184186883d003e 0x2c84007800d0016) (w 0x1f6c3b2852f0b92 0x1b1c36888310a82 0x1d2c3a786c504be 0x3c006800b0e8e))) (q (q (w 0xada229cb210af6 0x1f6e3ab85418642 0x1f6c3a98c270c09 0x21bc68e85b510be) (w 0x2c030834908a6 0xd262bd800f001a 0x2c006868d105d 0xe6c4c24453801e)) (q (w 0x7a45dd8c7505e2 0x212c41381f905ae 0xc841988227105a 0xb432984530652) (w 0x20f441a8029003e 0xa44433862f1552 0x3c006800b18ca 0x20342d2885f061a)))) (q (q (q (w 0x219c317873509e2 0x2c14886c50dae 0x114e2bd800f001a 0xadc41683231a3d) (w 0x114c3ab835b05a6 0xc341a488570522 0x3c006800b00c2 0x1cd43248506856f)) (q (w 0x114e37d8c7a85a7 0xa9419581bd0179 0x14dc42386270a4e 0x140c41782cd09da) (w 0x184186829113a2 0x2c007800d0e5e 0xb1c19488468ea7 0x17643a9864f0a1a))) (q (q (w 0x171c3a5874f05a6 0x215c15b886f0b8a 0xa4402f80630692 0x3c006800b00c2) (w 0x15043ac40638af6 0xb3215bc06300c2 0x193428543498a0a 0x7a462387350a0b)) (q (w 0x32840688ac9059a 0xca4198882d104e 0x3c006801f0016 0x1506186883d106a) (w 0x1d2a2e2c4ff0e69 0x166463542d385a6 0x2edc166854103d2 0x20b44138ca101a2)))))) (q (q (q (q (q (w 0xadc43783290662 0x7c031866d10ae 0x2c148883d106a 0x184186800f001a) (w 0x18e1d98aac80c3 0x1860308d1510e5 0x7215bc5ab0a35 0x2c2bd85910cda)) (q (w 0x1af22a0c00f001a 0x33cc527466d8496 0x1d9c3b2881b0736 0x7c00586e70df6) (w 0x1d4e41e800f001a 0x1f6e1cd8bbd0ecd 0x225e4d38887930a 0xc22556c53b0a4d))) (q (q (w 0x15ca5e3c2090756 0xa45834be59a1e 0x31ae1b0874c960f 0x261263ac5411649) (w 0x13c42844d0f873a 0x347e18a8aaa9a3b 0xd425dcc3991771 0xb455a4d2786de)) (q (w 0x1dca55ac0610056 0x15c2694c3b30bce 0x14c42184d2b8be2 0x1f8c1b54d2d8a5a) (w 0x31d442f4d2f8f0e 0x34ce15b880c9a63 0x11a269acc1710cd 0x9d44ce4d3787b2)))) (q (q (q (w 0x28a417885951592 0x331c655833b1776 0xb94186835b0e9e 0xac00f802d05c6) (w 0xa6c030883d106a 0x21cc427884b072a 0x31d441642759a2a 0x34005885f04ea)) (q (w 0x21aa13ac84f001e 0xc3c18888431a32 0x31d60158029061a 0x3386015802919c1) (w 0xd7c24b88151931 0x1d9c5a18a290ab2 0x7c3a68b251956 0xe5414d883d106a))) (q (q (w 0x223c00e481586c2 0x21cc63a8814911f 0xca417148158bf2 0x184015802d18eb) (w 0x212c68a8815108e 0x147213ac84f04ea 0x34005801d0a8a 0x176442d4545801e)) (q (w 0x2c278880d0a72 0x15162a2800f001a 0x1cd43168a1b10c5 0x1516427829b0a8a) (w 0x311c56483fb0a19 0x20d400f82f10392 0x14f4429829b107a 0xb2c1ae82cd18b6))))) (q (q (q (q (w 0x1d642bd8ac10536 0xe5414d82cb06b6 0x2c0078ab5105a 0x318c4398c61001a) (w 0x2ad4416884f064a 0x20fc406854910ae 0x9d4437884b1a2a 0xd76005800d001e)) (q (w 0x20b41ae830f18c1 0x3c13a886f156a 0xd76425800b001a 0x31846258d0d0039) (w 0x20b42a2885f06ba 0x9d4437884b156a 0xd76005800d001e 0x2c5a185cb1a65))) (q (q (w 0xbc015800f001a 0x1e0465c453d90e6 0x64c5de80f5130a 0x28a417982f10392) (w 0x7c1668b430ece 0xe5414d883d106a 0x20b443980d10626 0x3c006800b10f2)) (q (w 0x34007886f156a 0x14bc28e45458016 0x151400e853d10be 0x3c006800b10de) (w 0x3cc29a81328a3b 0xa400e833105e6 0x21cc1ca829b0056 0x3c55a882d0622)))) (q (q (q (w 0x32ba29ec00d0016 0x7c5dc87671452 0x15161ca883d106a 0x70c1988b3b0259) (w 0x210c29e854510be 0x2ad4416851d0622 0x9d4437835d10f2 0x2c427829b072a)) (q (w 0xac014800f001a 0x9d64258d1510e6 0x88c34183a5042d 0x340168d210796) (w 0xcc413a83750052 0xdb43c387e286bb 0x11c0b3811e8a3b 0x9c45de82808a7b))) (q (q (w 0x26740e481cb0736 0x20f441a801f188e 0xe3c09c835284e3 0xa062e587690ac2) (w 0xade017802b056d 0x1da4302838f184d 0x15ec2da885f0b96 0x2c15b8759101a)) (q (w 0x2b022a2c00f001a 0x3440684f10af6 0x152642b800b001e 0x15243ad86d71a69) (w 0x34005880d09e2 0x2b222a4c857001e 0x31cc623878d0a7a 0x194c4ec82cb03d2)))))))) (q (q (q (q (q (q (q (w 0x18bc39a8aa905ae 0x1d6c36286d710ce 0x34441e8835003e 0x47c21d84dc8a7b) (w 0xdb402a81670c16 0x96c13887e11002 0x14341668bbb18ca 0x169442f8aab0a12)) (q (w 0x3442a4853d0af6 0xd74413854510ae 0x34005886f06ea 0xcdc68a8873001e) (w 0x212c188829304ea 0xbc413b823a84e3 0xfcc4d181fb03aa 0x7c05482c70caa))) (q (q (w 0x18b43e98293106a 0xbcc6738d0e86bb 0x106c20c89a3015a 0x10f441e8835003e) (w 0xd7416681e90c9e 0x1a0c40d862d0e6a 0x1d4c394872509ae 0x1b1c56489a71062)) (q (w 0x32841b486c50da2 0x7c005874f0e96 0xa4c41e800f001a 0x1b4444b435d8622) (w 0x2f0c5dd8c6506ce 0x20d400f874f0e96 0x14f61888293107a 0x115c1458671042d)))) (q (q (q (w 0x1a3427682271712 0x14f442f835d105e 0x3c006800b005a 0x21cc425802f0052) (w 0x9c413a83371a2a 0x13b429b845c86bb 0x1452014c02f0052 0x217c2c8801d0a62)) (q (w 0x34005868d0052 0x15ec017802b001e 0xbe1988ce08053 0x14f61ce80f705e5) (w 0x2b240f48c470a15 0x166406882cd07fe 0x151641e8835003e 0x209c5db8ca1111e))) (q (q (w 0x3c006800b005e 0x214c2bd83110526 0x14ec421402f8052 0x215c2cd85450a93) (w 0x214c1498ca10a5e 0x212c01783110052 0x217a014c35d04e2 0x9c41ae80290a82)) (q (w 0xbe249874a8053 0xe7417981930ed1 0xd76377899c84e3 0x288a2a0c35b1671) (w 0x2c43385458d8e 0xb923a9c00f001a 0xb4014884706de 0xa613a80610056))))) (q (q (q (q (w 0x21aa13ac68b1a41 0x175a014c029065a 0x1452196c7691452 0x15ec31148158a5e) (w 0x212e3e78200907f 0xd6242dc4bb0cc1 0x82c33d48638496 0x13c42c38508911f)) (q (w 0x288e518880c912f 0x141a59dc5870e9d 0x284c5544c2787f2 0x12cc26e4a1387fe) (w 0x12c426f44b38c16 0xa7c27a87348963 0x318e24b860298c3 0x28c2657c57b0e95))) (q (q (w 0x2882518c1050a76 0x33861918cb9820a 0x6260c381890ed1 0x343e2b884d30d75) (w 0x14a2583cb070051 0x211a68ac1050a76 0x209c18a8d1985c6 0x34005802d160e)) (q (w 0xc34030802b001e 0x34ce1ad8d10960f 0x211c55a82dd10de 0x34005802d062a) (w 0xc34030802b001e 0xa40308c22908f 0x834374881a9a6b 0x41450f830710ce)))) (q (q (q (w 0x1da43b385cb101a 0xeac43981570122 0x2c1c783af0746 0x18402f800f001a) (w 0x34d4080c0290202 0x217c4238843061a 0x1844554847960e 0x11f437f86ba90cf)) (q (w 0x1a2c1868d209157 0x217a423c84710d6 0x1d0c01441018202 0x219c41683151086) (w 0x746868879061a 0x2c007800d108e 0x20b418a88430a6a 0x343443c830d10ce))) (q (q (w 0x340058847003a 0x18c432a4843801e 0x14d43a1484787e6 0x2c1e374876690d7) (w 0xf42435c86b0051 0xc140858d0d838a 0x21ac014806100be 0x21ba435cb210a5e)) (q (w 0x172c40682b71a62 0xebc42788730ed2 0x217c435838f0746 0x219c4168b210a5e) (w 0x3c006800b0052 0x13c42c38506856f 0x2c3a98a1f101a 0x15223a9c00f001a)))))) (q (q (q (q (q (w 0x172c285885f01a2 0x4042a8454989e2 0x152440685730b4a 0x1d4c4378ab5105a) (w 0x24443987690b92 0xeac1d683af02ae 0xa402f838f0746 0xffc007800d0016)) (q (w 0x269a048c85310ae 0x5a44e88cd103d6 0x125c39784f50312 0x284c286850b0232) (w 0xba441e801f01a2 0x4061ff88430052 0x184015802d1a32 0x5a43ce887282d3))) (q (q (w 0x41441385510bf2 0x184048830501e6 0x3400582750052 0x214c15b8857001e) (w 0x5a61d7879c8123 0x34441642758052 0x16446998b6105ba 0x3c006800b005a)) (q (w 0x343216ec0610056 0xebc182810b04ea 0x17e014806100be 0x164c3978a9713a1) (w 0x284c286850b092e 0x21bc55a882d01a2 0x3400f800b05ba 0xffc41e8835001e)))) (q (q (q (w 0x3cc2788a22803f 0x2c06881010a16 0x217c1ff800f001a 0x17c439801f1a32) (w 0xb40488743104e 0x2c01480610056 0xadc42b800f001a 0x55c2b9400b90a6)) (q (w 0x3e0858304801b 0x348200fcb8d0799 0xb42005c00b0d1a 0x1da2015c369019a) (w 0xc84014402d8baa 0x16343a7400b8016 0x17e218852c8053 0x292a030c63d08a5))) (q (q (w 0x1c7431240918d06 0x18f4388866c819b 0x9d619083088203 0xa5c16642b7875e) (w 0xe8c5d742d183d2 0x1bec33b42dd8642 0x2eb428d44538c7a 0x265a2a4c5ab0eba)) (q (w 0x80233bc40107f2 0x2a623a1c341039e 0xa9c1e047538016 0x20f61888b1e906b) (w 0x2c1c18a2f07a5 0x213e0be81c49087 0x1d5a421c3291085 0x98412748538dc6))))) (q (q (q (q (w 0x217e2da875490af 0x1202433c17502ad 0x104296486b8936 0x103a439c00b007a) (w 0x16443f749978952 0x1d2c5e183db0b2a 0x5dc1aa47ef8e6a 0x2c4d64a238306)) (q (w 0x1ae005806a935b 0x2a2a4d8c00b1361 0x2c4fd4a8b8016 0x28560058a1493f7) (w 0x2a52529c00b14a5 0x2c5504a958016 0x2a660058b72952f 0x2dd2550c00b1789))) (q (q (w 0x2c5bb4ab58016 0x2c860058bca963f 0x2fe2517c00b145d 0x2c4414b738016) (w 0x10600580409107 0xfa5bac00b17c5 0x2c044403f8016 0xf6005803c8113)) (q (w 0x2fb2042c00b0109 0x2c0434b778016 0x2e160058b84810f 0x315a5d7c00b17dd) (w 0x2c1094bc58016 0x2f2e0058c8c8427 0x16f25bcc00b16f1 0x2c67145bd8016)))) (q (q (q (w 0x2fb60058cca97c7 0x88a005c00b0715 0xdec17881e703f2 0xebc45f88bb15d6) (w 0xe3c04d83750786 0x1144206438b86b6 0x2fbe0bf80ea881b 0x4c00a8011104d)) (q (w 0x1b9c5154bf99166 0x28ae1ca898f05e2 0x196262bc64b19f5 0x18a2646c027004a) (w 0x1a0c3394ccb89da 0x220c1538be907d6 0x3346155863d0552 0x4c008801510fd))) (q (q (w 0x1c645934ce39176 0x13640b3878899f7 0x343661486030c0a 0x19d256ec6d115b9) (w 0x34863418d198416 0x34c627685430c3d 0x26521bec37d0ead 0x3194301818d04fe)) (q (w 0x10041ff8cd30ed2 0x26562e58b950a0e 0x2fb2699c2a10e69 0x227c29286790e0e) (w 0x338a69ac01b07d2 0x2adc0d385df1522 0x269469a8a9313ca 0x1a04213853709da))))))) (q (q (q (q (q (q (w 0x2d428b4a919176 0x177c671821110fe 0x2a444f28ab7034e 0x14dc27689a51a6a) (w 0x34e645d8681084e 0x135269dc7070e4d 0x14aa69ec7050bbe 0x338c2f186210332)) (q (w 0x2a8c2548d3b1a7a 0x2a4469a8d390826 0x22ec2138537134a 0x30fa548c4ed0d02) (w 0x60c0354c3f89ee 0x147c28a4d358956 0x147e2bb8571016e 0x1cd269cc5330a25))) (q (q (w 0xde40354d3b8c96 0x9343604d3f86ee 0x350e00c80ec9a83 0xd4a65ec9831979) (w 0x1e461d1831b0f22 0xb325c1c09d1705 0x145a6a2c6550e62 0xa9c39c4d4781ce)) (q (w 0xa5459188ba9a93 0x17845a94b238526 0x352e1f4899696a7 0x103a562c09d1589) (w 0x1b1c5994d4d87d2 0x15da599c09f0d8a 0xfa42094d4f82aa 0x233c55c87649aa3)))) (q (q (q (w 0x1bf435988e30a72 0x2c4419281230dce 0x274229cc62b013e 0xc943158539043e) (w 0x14cc19288c715d2 0x161c3a54539864a 0x2ba602e8d4c9573 0x17844658581119d)) (q (w 0x20403f80830bd6 0x355640184dc9aa7 0x1ca2664ccc909b9 0x2cde6a9809f166e) (w 0x2cdc3628d530e95 0x354e346845c966f 0x27c04d805d1aa2 0x1acc22387269aaf))) (q (q (w 0x2d42bb89db0d5a 0x355c2898517016e 0x1914405809f17e6 0x2746658b370c86) (w 0x33fc55e88c68d67 0x233c35988d70d8e 0x2c4446346b38c1a 0x1d943738ae90a26)) (q (w 0x238c2e4862b013e 0x1ace35988c3166e 0x124c1a88c19117d 0x194c1ad816f04b6) (w 0x1abc3a5874d0ca2 0x21dc049883b0d8a 0x1abe1c787370c56 0x2ba639b83210609))))) (q (q (q (q (w 0x1ba446b86af0e51 0x1d943b48a570dce 0x238c2e4809f11a6 0x1b1c32946af966e) (w 0x356646b821f166f 0x18ac35986af0c7a 0x1ace3158d588d5f 0x356628d80b70ae5)) (q (w 0x85c21881090a59 0x20c11682230d1a 0x356e405809b0102 0x356a0eac23b03a9) (w 0x1914357805b03ee 0x232a11dc63d0c86 0x3842b988c7112e 0x1fc04180c3016e))) (q (q (w 0x1c9a6adc6af0102 0x230c3468457163a 0xfc428d88c713a2 0x79c32986550d8a) (w 0x26c11d8d5b05c6 0x202c39b862b013e 0x18f446986430c8a 0x1acc6adc3290477)) (q (w 0x1b1456887269abb 0xfc46a6865108a2 0x18ac04f809b00ba 0x2b46359863d11a6) (w 0x34b6321863d1a59 0x202c357851b016a 0x19140fb8ad10c86 0x20c6ae805b0d66)))) (q (q (q (w 0x357e368874a95a3 0x358629f80ff00bd 0x22fc676c29519d9 0x34444b88cb136e) (w 0x2b444638d611166 0x8ec1868d5d193a 0x18f432286431016 0x20403f80830d66)) (q (w 0x1eac06a423b8d5e 0x1eae3228b348d67 0x3fc29283ed1016 0x231c2c8809b025e) (w 0x8ec31088cf0a2e 0x4be357809d013e 0x1b1c45b8d5b11ad 0x232c278874b1582))) (q (q (w 0x1eac40580bb0ae6 0x1644040807f0106 0x18844678517118e 0x4bc459809d013e) (w 0x8ec29283ed0a4e 0x356c5d3412f8d5e 0x232c363857311ae 0x1fc04184f10e96)) (q (w 0x233c2c884fd0102 0x27404f823b0c42 0x30c284812f0d5e 0x18844678591025e) (w 0x1abc04e809f0476 0x202c05a852687db 0x194436388d70c8a 0xfa41f8812f0c56)))))) (q (q (q (w 0xfb446385130d5e 0x5541ab412f8476 0x4be091812e8477 0x15243ae829515c5) (w 0xc5405b85770d5a 0x20403f80e1193a 0x22cc29c88db0106 0x1914321880b01ba)) (q (w 0x48c28d851301e2 0x33c21f6c12f11be 0xe2c3b845498246 0x2fcc3aa87590d4e) (w 0x327418a80b51a5a 0x20c040807f01c2 0x374459853911b6 0x3c432286431016))) (q (w 0x237c091851b0a26 0x3c62a483ed025e 0x32221c5c6c50ea9 0x4bc46f81230c56) (w 0x3c607883f107db 0x273a29cc3290445 0x1d5436286d7043e 0xa93)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,1139522868595826832),(6,67103500542394934978904210),(7,855785096552530079),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,954869784503271508),(15,8264997132317521830040),(20,68725584134173),(21,4611938249145994944537),(22,69825095778335),(23,68726725124165),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,17716936713),(35,17717329929),(37,109961364504713),(41,3758301189),(43,15089778950057228369924),(47,8486502186286791016598),(48,15772475593),(49,2089119),(53,112161730035856),(62,14942214005766452543494),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,130857387704503),(94,819753549076562071),(100,16118613646840965749856204609550336004),(102,8818611144054810575008),(106,10182836931263069331474),(107,10182981046451145187346),(108,10182981059645553156114),(117,810733705035423890),(118,954848893111279762),(119,954862087519248530),(120,15235457169),(124,1252017190694215698),(125,1252030385236402194),(128,1062978720179380399),(134,819742003801809042),(145,1810577),(148,15168135351),(151,15234900093),(180,17114603703),(196,8523096095),(197,1270064574820999191),(217,1297054836638056472),(218,1297089471455674396),(226,1008894837821505688),(233,10994750414719189090347),(234,49515893021059882311932294552961187875),(246,1315079681447600162),(251,98967590576290),(255,1324087980348203042),(256,1324114368627269666),(264,127558852403363),(265,69822808711140571769716880),(267,1035927981531652258),(271,128657424261157),(285,8080520683831013228691),(306,1071985919098699949),(312,571987942693027871),(313,3252549),(314,104465886920854),(320,465521978620982868001753358418),(347,140200014823574),(360,30789882634260),(361,563000536661114930),(363,59380808982573),(366,15503679671),(375,14228611156),(402,2040024),(406,314465787518850522659967598598),(410,136904768684185),(412,28413151371725998458888243),(418,106664776065169),(420,28110661563311823107014692),(423,91816133935174),(430,963155738054457713162245505030),(431,418867204697006109),(445,270248416993779748),(446,139104060137645),(453,16980344941),(476,817073675336435017756311044138),(494,45084607799346),(502,15234900036),(506,1081701851094536381957766235719026983231864836),(513,11953868503918762827842),(516,990910679573176515),(518,8597178153177540239554),(519,112163609419970),(520,116561655931074),(521,116561924366530),(522,116561924391109),(526,1468216364308684866),(536,1035941177416278210),(538,3579091728801565548576),(539,279253966913970198),(543,8523489359),(548,122059818082454),(550,1071986468250525893),(553,1058473471284658342),(583,53332622811168),(600,1513262256791060551),(601,101553347943871697564270624),(622,1513254010252525640),(623,1513262256791076940),(631,1008921229322191048),(637,14757800629119163580434),(641,46734814511125),(642,445903097857089556),(654,307032101584110996091390001156),(655,66499000712086674053038227),(656,3187055),(668,99516943728776),(670,4685725226541284319257),(672,14832607357),(674,70729318513819818398670916),(676,1139531666567602279),(682,1013431976714674336),(684,38386826277023841251713074),(706,50033483989069),(734,139103993241744),(738,441403896477818930),(747,237713202851774099552966148102),(766,12617949344),(767,104466222588064),(768,8228103644170304241823),(771,725132872629583952),(774,15101264017),(803,1044962120432017571),(818,833245649347854358),(820,172884213834883293242057598706275743481860),(822,8781713157805590405295),(827,1724175668055445663579429754945540),(831,1139541010537422992),(834,1751954682080706564),(839,210474893807931212680870805508),(843,1139531116745236628),(844,3136198723250170396697),(845,90069069184355891866329122),(850,359028303870629451561504546837),(857,14646948997100780822546),(878,6510329873),(879,8486511134105437519910),(926,16711876809),(928,2039961),(929,727939572995865779693517332506),(930,436899197338927124),(937,139103993340048),(955,17114579119),(957,101165807689789),(958,7859159753297432559763),(959,14499438098204019703812),(960,1769969080590188548),(961,14647012050793696116740),(962,14942159955973048942596),(963,14794631044877875544068),(964,1582216129875072045039775274549252),(967,9777116656828877504516),(968,6936818045462571794589),(969,8744815157811736830106),(970,14610163604140780027908),(971,14794640053176776130566),(972,14942204997467551956996),(973,14647120164676906270738),(974,17114603710),(975,7969898764533436194964),(976,69826169856070),(977,15052948534298516406290),(978,14351972259497553444882),(979,15089787958356128956422),(980,3219733),(984,3252503),(986,3186971),(987,3219739),(990,193137688850243785514731831302),(994,3219749),(995,3252517),(997,3186983),(999,3252519),(1001,3186987),(1002,3219755),(1005,571987942693027887),(1010,3187007),(1012,1071985919501590726),(1014,106663500726277),(1015,170159130026328651384667212895127003594756),(1017,68725987065885),(1018,3285319),(1020,3187019),(1021,3219787),(1027,3219821),(1028,106663500726289),(1029,106663500726417),(1030,981891382267494490),(1033,12550856854),(1034,1013430876733210772),(1035,873800593164091450),(1037,1035934577795940454),(1041,128656686538949),(1043,873787398353469464),(1046,873797294629208116),(1047,900826588974825544),(1048,1053948976305422442),(1049,1144020968852832382),(1050,76773837021519759640215710),(1051,139100771770522),(1054,544968543952085028),(1055,1013431976445870173),(1057,2072757),(1059,4899495972),(1061,1787985130246430754),(1063,1008927823371681944),(1065,16980082861),(1067,837765199679496354),(1069,495452590437032015),(1071,139104060448981),(1073,8670825501388973662362),(1075,851282594758877330),(1077,981897982089142466),(1079,1135013769598091388),(1081,122058811130002),(1084,1116999371088609400),(1085,1008912980031717472),(1087,873798394140835894),(1089,8781690634857503539346),(1091,7951019024977553058324140567691270),(1093,923340188796805266),(1095,1071984270166769839),(1097,855785096552530067),(1099,68725584338964),(1101,66499000662538279307149458),(1103,1071984270166769859),(1105,15772180658),(1107,15772065955),(1109,1062978719844098255),(1111,7248633924),(1125,981897980142665818),(1216,1044962120432017587),(1217,1071986469458452675),(1218,14462598659850004201478),(1219,1582191371073917402547305542893572),(1220,2089281327771555914135819929124868),(1221,1008922878186094661),(1222,127008694321353),(1223,69826370822199),(1224,104466155479194),(1225,1148538865957069002),(1226,314466089824223028445259628550),(1227,130305551278274),(1228,1541626551262151142884897198227460),(1229,115708633757849303062952939926953771712516),(1230,14351918195407746891782),(1231,1058467972988494031),(1232,1062978719374139562),(1233,14351864145614343290884),(1234,8560329705424172949700),(1235,14499483139698522718212),(1236,8389484604),(1237,1062978720179642575),(1238,71939757254702510428618896),(1239,495452590436933699),(1240,1139532216457855120),(1241,15772475570),(1242,8781650092566125297735),(1243,999920078253678739),(1244,8264952076524132671509),(1245,17114579151),(1246,752135226389880882),(1247,16980222155),(1248,60480320782378),(1249,860270545714208818),(1250,1076469725167599760),(1251,68726859587658),(1252,129208120066218),(1253,15973810381),(1254,53882177364018),(1255,7248601124),(1256,53881774612516),(1257,562982392772861988),(1258,16980476085),(1259,14610172612439680614406),(1260,7181344845),(1261,117111478861974),(1262,6107602949),(1263,58830784970802),(1264,3252551),(1265,1044962122311213222),(1266,127007888842902),(1267,98959805005829),(1268,128651249950725),(1269,1148544912062988454),(1270,128657827389637),(1271,843781),(1272,495452590436900937),(1273,1884165),(1274,68725987041340),(1275,140202431004822),(1276,100617462005910),(1277,139101912670352),(1278,136904768274568),(1279,1013431976647631002),(1280,12752167072),(1281,120409812099222),(1282,140202833780886),(1283,104465887043734),(1284,14496292887),(1285,69825498669118),(1286,140200283381914),(1287,100063678734341),(1288,14966317118),(1289,59379332751380),(1290,16980287632),(1291,17114652862),(1292,16711950517),(1293,2040039),(1294,140202833805456),(1295,129207314800794),(1296,102816686727318),(1297,995399983804268701),(1298,122060086517910),(1299,855787295844245658),(1300,8523472958),(1301,571996609764136556332776349746),(1302,4464359781411080798216),(1303,16980082849),(1304,123709756465305),(1305,16040058974),(1306,14966317166),(1307,16711876789),(1308,127558852821199),(1309,69825498570784),(1310,572015982655692862),(1311,927846537807249552),(1312,127005875413142),(1313,69825901084719),(1314,1071984270166999241),(1315,102816686710948),(1316,17114652879),(1317,1071984270166999223),(1318,6912786470),(1319,7382818886),(1320,140200014946454),(1321,139104126992528),(1322,139103791874253),(1323,69825901346895),(1324,16980345013),(1325,1035941177416278213),(1326,46733808001044),(1327,999917878425231510),(1328,999919527357014163),(1329,71939794188723605458084010),(1330,1013428677307342998),(1331,4611965274043435073562),(1332,68725986992133),(1333,129208119943349),(1334,16040058942),(1335,828762948696826006),(1336,8560118008750942740616),(1337,1013428677710028996),(1338,127007083389081),(1339,7969898764533436194966),(1340,123709823844559),(1341,117111277166742),(1342,1139511872942653588),(1343,8302034746649273958553),(1344,17114579127),(1345,140203303493833),(1346,15570952395),(1347,12617769111),(1348,15705358435),(1349,16980336784),(1350,16980344989),(1351,122059079803039),(1352,1040455222471082038),(1353,121510263562434),(1354,8744810656961022754960),(1355,139102516641936),(1356,64079857656643871470452882),(1357,104465887019174),(1358,1044962119492493448),(1359,127558852468872),(1360,130307899752592),(1361,14228742341),(1362,274854729019061305799199555590),(1363,79723116863580),(1364,59380205264969),(1365,3136216739298148761625),(1366,123709957546134),(1367,1724210337328127398455371941068804),(1368,8389484636),(1369,87969453948989),(1370,1139534415615328400),(1371,127008492921033),(1372,68726725238869),(1373,563008783870763081),(1374,68726725288021),(1375,1008886039513497685),(1376,414377900465627161),(1377,900799647315673173),(1378,140200350539921),(1379,14832844945),(1380,14315015698961427202052),(1381,265743167897444377),(1382,17114316911),(1383,91816603738210),(1385,17114710199),(1386,359033744110604699735278428183),(1387,68726658138172),(1388,1062977070509531297),(1389,16980345019),(1390,68726054035529),(1391,103366375415968),(1392,69826169856038),(1394,1040432681274605713),(1395,136903963353236),(1396,124807321936022),(1397,102266795630643),(1398,8781690634857772146851),(1399,12818833502),(1400,131398552535110),(1401,11946729635),(1402,851211119455780900),(1403,50583239802953),(1404,140204713009297),(1405,76773837053045506921840798),(1406,12684599388),(1407,50583642480713),(1408,53881573138485),(1409,60480052191267),(1410,249),(1411,69826169856062),(1412,7969952786285869867061),(1413,15905603652),(1414,972878135564640392),(1415,118759537975441),(1416,1071971067100831817),(1417,2040009),(1418,129756331761758),(1419,65289853013548929068187684),(1420,117111277412505),(1421,7859159751647963676819),(1422,131404995027042),(1423,1139532216055201936),(1424,139100771778704),(1425,105013091672115),(1426,68725651234869),(1427,17114710191),(1428,1071984270166999203),(1429,15905824860),(1430,15973613677),(1431,114357598806108),(1432,2089135),(1433,140197464350829),(1435,68726658187300),(1436,14832083004),(1437,68725584339004),(1438,140203303501999),(1439,17114579131),(1440,15168086163),(1441,69825297080375),(1442,69826169856094),(1443,15168102581),(1444,12818833518),(1445,15839395951),(1446,193132549993065123368197554182),(1447,2089167),(1448,1044962116874772589),(1449,17114603665),(1450,12684599404),(1451,6912884786),(1452,1139490428841484391),(1453,46734613487686),(1454,17114652894),(1455,104466222416025),(1456,50583239729172),(1457,1062978719843696751),(1458,104465887019047),(1459,140203505017054),(1460,17114292399),(1461,50583642480708),(1462,59380540809289),(1463,837767947586076827),(1464,1067476271016558792),(1465,1022435873541767314),(1466,118760276246674),(1467,8781708649256549843088),(1468,1139532766281162896),(1469,13221330980),(1470,571990141984759834),(1471,1040435979876753586),(1472,1071983720075485350),(1473,855786745887105169),(1474,589330491430527478378198753424),(1475,7382818854),(1476,130857454805193),(1477,8670987641972017627331),(1478,123156108107928),(1479,981901275388715101),(1480,15839592655),(1481,8670825501939333480611),(1482,69826371133531),(1483,7248437316),(1484,572015983461146715),(1485,15571083471),(1486,98966449619093),(1487,16040845439),(1488,131404928303231),(1489,586854307718535750471763902618),(1490,68726725288027),(1492,16980476091),(1493,671069333585567794),(1494,851262246947823666),(1495,71939757254701410447229072),(1496,562980743304069149),(1497,123707810349213),(1498,1139534415280119956),(1499,4611938249146934468633),(1500,69825498406943),(1501,69825498374175),(1502,499930348655099951),(1503,103366442328217),(1504,68725651185693),(1505,68725986730013),(1506,7600842276523591581840),(1507,101167352111254),(1508,88517196349520),(1509,8117526763618786795673),(1510,16980467900),(1511,123707676098717),(1512,58829979689010),(1513,68726658187332),(1514,123707676074137),(1515,123707608965273),(1516,1053968765031374916),(1517,1144042956669296708),(1518,1004404981955256466),(1519,1144042956669296749),(1520,8634085152667758051421),(1521,7600842271575050961040),(1522,120960977592474),(1523,1071983720075436230),(1524,71939757146614470708412578),(1525,71939757254721204609564834),(1526,8302039231554921971856),(1527,851279295821291666),(1528,1008928922883293336),(1530,1053942376752324662),(1531,959367887847833757),(1532,927837191354384408),(1533,8560293671679284551816),(1534,9150593986731625611357),(1535,972894630587842708),(1536,8781713157803979694253),(1537,279255616248537126),(1538,50583239802957),(1539,53332018872397),(1540,1416267477408586064645015188729272055726391300),(1541,1139534964297613507),(1542,151098332143503642042877495923767377002502),(1543,1013431976714764441),(1544,53881573171253),(1545,123875410563966681466545386598760192196612),(1546,855785096552529943),(1547,7181320242),(1548,21103076649220553042591711637287256068),(1549,172881887604689214683500412041150859362308),(1550,1008921229187940551),(1551,571989592027619350),(1552,3579078224600491270169),(1553,855785096552530073),(1554,628943666177924526870420431049),(1555,50583239802947),(1556,563003286044123209),(1557,436900847008981065),(1558,120960574849177),(1559,15973843025),(1560,53882177216562),(1561,58829979541554),(1562,122060287697049),(1563,122060086370457),(1564,14955518880508028857597636092471934980),(1565,4665206772184756009858194104090628),(1566,307042076882410848209233641476),(1567,14647124667723489001476),(1568,436899197338927177),(1569,53332421550153),(1570,436900846606327881),(1571,14351949740946371952644),(1572,414381199201837081),(1573,436899197338689561),(1574,3136320322089578283044),(1575,118780540864369113610452996),(1576,129208187412678),(1577,900818887225417780),(1578,1071983720075387046),(1579,490946789235949621),(1580,122608298721439),(1581,382838407678042141),(1582,1071986469458256035),(1583,414377899861647385),(1584,53881774465043),(1585,490945692006219853),(1586,69825498677327),(1587,50583239565331),(1588,132043682994921191422674445203847115751428),(1589,68726724976693),(1590,46734747705364),(1591,1144020970262388862),(1592,837765199746654375),(1593,14499523693536048365572),(1594,99517749035156),(1595,8634085102639039438944),(1596,104465887019161),(1597,130857387704521),(1598,12212095882857438904326),(1599,56630553681956),(1600,46734143701000),(1601,128654940856372),(1602,1801489334609272867),(1603,14757800599428658323474),(1605,117110270533727),(1606,884741),(1607,436900846203641888),(1608,9150620958301275152491),(1609,680074332206211080),(1610,5608490272739909836808),(1611,614080526323379183558149144696),(1612,1947341606001797778061369811271684),(1613,283757564930498568),(1614,927840490963058740),(1615,1008921229322182856),(1616,8389042221),(1617,8389091373),(1618,21104029974474776713742284939205853188),(1619,572018180873592840),(1620,118479416146543790858043398),(1621,562984042241605677),(1622,6510313489),(1623,14832083052),(1624,855785096552505507),(1625,120960977551519),(1626,15772082339),(1627,128106796474565),(1628,102816686727321),(1629,436891499952128068),(1630,8781713157804047007941),(1631,13624737989),(1632,990910679573160136),(1633,960679252996409779283183140868),(1634,68725651234845),(1635,68725986779165),(1636,200569863221943472370722406404),(1637,1013430876934578336),(1638,38387416644891793995292722),(1639,1342130966160039973),(1640,8781708652003919814830),(1641,423388948615307290),(1642,1013430876934611104),(1643,13422329873),(1644,481941791085076530),(1645,120960776314949),(1646,1058473471284887718),(1647,69825901322319),(1648,12550856857),(1649,927841590474686518),(1650,270246767524782099),(1651,252231819058339862),(1652,118478235523397875182731270),(1653,819740354534367378),(1654,562982392772861972),(1655,17115392637104586048578121610167451652),(1656,123709823819972),(1657,1927017100693637863179502787624964),(1658,1468216364308684869),(1659,5503361059),(1660,8265069193209423577184),(1661,17114652847),(1662,486421748863377444),(1663,1022438076189417580),(1664,1342104577746755623),(1665,855786745484386458),(1666,990912328102273181),(1667,138554371817629),(1668,7859159753297432559769),(1669,123709823819924),(1670,1393928620086824383383787193400215114419847172),(1671,71335294344912241560248522),(1672,68725986992188),(1673,1724175665335251888982071854546948),(1674,123708347179161),(1675,140203505017022),(1676,1071984270166999215),(1677,122604069806135),(1678,50583642480660),(1679,4464494904794943995929),(1680,130857387704495),(1681,1044962122311262374),(1682,123707810316441),(1683,855786745685754026),(1684,17114603679),(1685,1148538865957027999),(1687,188185324230183448801647394820),(1688,1013431976714739913),(1689,53881573171235),(1690,1067474620406661264),(1691,12175256455500821782597),(1692,136903963353284),(1693,59928887050277),(1694,8523409186333073686726),(1695,918838240383246480),(1696,8707921672961711890595),(1697,954870333856481429),(1698,306275564543836180),(1699,990910679572979865),(1700,15168135349),(1701,130307363242181),(1702,124808261599429),(1703,990912328102273171),(1704,124808798503109),(1705,972891882211803272),(1706,1765455589385273416),(1707,1022435876897628305),(1708,8191345281055881461907),(1711,8389361741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456874,get4 s2456874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d12310c1af0c09 0x3c46ab46a789e2 0x2aac0688a5c8d5b 0x2d454c46af862a) (w 0xe2c554474585c6 0x18ac35688c30f57 0x231c09788df0246 0x48c2a44a5d81e2)) (q (w 0x152652e812f11be 0x4bc46f81230715 0x18f410f862b0ca6 0x4be356854911a6) (w 0x4bc46183ff07d9 0x2b1a078c0f1118e 0xfb63aa812f8b4a 0x284c0688a59116d))) (q (q (w 0x14dc45988c71186 0x4bc306853b0a5e 0x15c2097c3ed0d8a 0xd1439c43ed88fe) (w 0x166412d86a4868b 0x1d2c32c86310c66 0xffc5548a130e9a 0x27429b8cca8a93)) (q (w 0x2e7c39446a58246 0x230c2a486c50c4a 0x237c04f809d0d4a 0x2d4c4718123025e) (w 0xc845bf412f9166 0x1a961cd87668a93 0xfee2cc83fb0a0d 0x1832356c59b0e9d)))) (q (q (q (w 0x1832097c12f0a76 0x4be09788c70a5e 0x30c16580e7116d 0x22de1f584308c1b) (w 0x16c4058155049d 0x9340ab480b8102 0x1fc02c880b002e 0x8ac0eb81f69017)) (q (w 0x16045584a5d845a 0xd6c0f382de9533 0x18bc4d48aab8ca6 0x15f43024ac78d8e) (w 0x2b8e2e78c8e95a3 0x2cd624b84910c15 0x1cac36286891585 0x18b404f86e70e52))) (q (q (w 0x2745a483d08d13 0x234a344c6890666 0x141a344c6891436 0x640754ac3972e) (w 0x1d0451b840f16a7 0x17457385331a72 0x1a24463812300b2 0x18b4328405d9626)) (q (w 0x1fc15288348d13 0x79c32947418102 0x3c43a08738906b 0x2741c183cf0ec2) (w 0x233c2c88aa68e83 0x28de097874111be 0x2a9e3a08aa711bd 0x232c078847f0689))))) (q (q (q (q (w 0x2040418aa70b02 0x233c3a088df00fe 0x35240ab4345825e 0x1b0c2bb880b0032) (w 0x15ec0788059068a 0x237c55385811196 0x1fc04080830e82 0x2e0a1a2c12f119e)) (q (w 0x263c1c788bf0652 0xd161a286e70ece 0x194c328821f19b5 0x231c553857b1017) (w 0x235c363862f146e 0xd161a2874111be 0x3c41a28b471175 0x18343bd82f2868b))) (q (q (w 0x26c09a813701e6 0x22ec1498331013a 0x27404d8b0d1612 0xd1464e805d11b6) (w 0x4de041808100fe 0x30c1e489c30259 0x26c41e82cd06b6 0x4da306c293013a)) (q (w 0x31e445d41378a6a 0x1d061488b230526 0x234c3b38b5911bd 0x1434572838f0b22) (w 0x2e41ff81f7060a 0x30c07788c3002e 0x2c3c082812d0a7e 0x26c02d80590646)))) (q (q (q (w 0xd1409788cf013a 0x2eb409640ef918e 0xbd41c780f30792 0x79c11181f905e2) (w 0x1d0404e809b0c1a 0x1fc1a28c9d0622 0x17446d80830102 0x4dc07788bb0662)) (q (w 0xc841d183c881df 0x48c3ac412d813a 0x14f4443413786ea 0x269c45d860d8526) (w 0x1d2c1ad8595025a 0x21dc049883b0e9a 0x4bc4678bc3062a 0x21dc049860c8e83))) (q (q (w 0x9ec5c3460d862a 0x7fa3bdc6f50ece 0x10e432a866703d2 0x137421dcc9b0876) (w 0x6bc2e886090ed2 0x234c62b877b130a 0xab40968b7f06b6 0x183445d83210746)) (q (w 0x1e644d388050fa2 0x20ec3a086d100ae 0x32845e188770126 0x22cc18a813711be) (w 0x327409788cf01de 0x20c040807f068a 0x1992096c05d11b6 0x230c0fc8ca70226)))))) (q (q (q (q (q (w 0xd6c52283c90cea 0x1a0c1cf8b510e9a 0x234c37387990fd6 0x295c3b2838f0b2a) (w 0x173c5148a3b18ca 0x3284096807900f6 0x22fc09b88df1786 0x3c404e80931076)) (q (w 0x3bc459812f119e 0x20403f8345193a 0x1a0c54f407b8106 0x2d0c46988bb01e3) (w 0x233c04d85cf14ae 0x26c0784113825e 0x1f3c0c58742825b 0x2ef44c289d70f6e))) (q (q (w 0x263c1798c030b96 0x4b445d83951686 0xa5443b809311a6 0x327418a8acb1772) (w 0x20c040807f068a 0x1ec08980ef1166 0x4bc467805d11b6 0x62c6678340825b)) (q (w 0xf6c3db87d50caa 0x2ef43748ad5130a 0x263c1798c030b96 0x21dc04983951686) (w 0x22cc18a8acb1772 0x4bc467811301de 0xa54096862d0e6a 0x20403f8345193a)))) (q (q (q (w 0x17446d807b0106 0x8b422588b680bb 0x4240fb85270a5a 0x15cc2b88157002e) (w 0x20c2e485cb1196 0x20403f805b00b2 0x48c09788cf0136 0x16e1c783d080b3)) (q (w 0x196c04e80590ed2 0x4b402e88bb0642 0x1661a2807b066e 0x2a6a02ec3750eb9) (w 0x724329407b875e 0x1a0c39540938c66 0x1644718703013e 0x44e14982f481df))) (q (q (w 0x4b645f835b1589 0x238c599812f157d 0x4be46f88c700b2 0x3bc469862d0f55) (w 0x354a09bc8c7025e 0x273c328821f07e2 0x26c09b88c30716 0x234c3168af9013e)) (q (w 0x164471812f01de 0x1b14405409b8246 0x238c0918af90eaa 0x3bc469862d00b2) (w 0x4b43a6409b8136 0xea43b8409f98d6 0x17f2091c6fd01df 0x2743a6812d86b6))))) (q (q (q (q (w 0x237c02c88e31666 0x27c64e409d8136 0x1fc0418b33013a 0x237c02c88e30102) (w 0x81418140598136 0x20612686bc80ff 0x1434041c0c305cd 0x2761ff81e70137)) (q (w 0xb7a04fc3af0605 0x173c52b412f8652 0x34418782ca826f 0xd1600b80ea843f) (w 0xa94082831f060d 0x97c0c48d0c8717 0x1432306c74f0c0a 0xe5460146658186))) (q (q (w 0x27e18d809e8e83 0x28fa3a1c0131789 0x8344b747ab80b2 0x5400988829017) (w 0x206a41dc0590022 0x1640098011002a 0x220e05d8cea90ef 0x22da42bc1d910ad)) (q (w 0xa0c63848878992 0x74e12c81d29167 0x2f1a12cc52f1769 0x19146a048b78642) (w 0x22fe01c8ce89177 0x2faa461c7071a41 0x218461d48c789a6 0x234e04b8b4c919f)))) (q (q (q (w 0x1aa33bc0250ced 0x224a46bc05902e6 0x1b2c16b48938562 0x236e3488bd885af) (w 0x1d0a46fc29b1455 0x42c293474380b2 0x270e145874291c7 0x8b2515c0490455)) (q (w 0x6944e24a378092 0x116c2508412947f 0x444374a9f88b2 0x2a9e02c8013002a) (w 0x1dba55fc1c30c4d 0x2c9a389c5f30e26 0x82418147158e2a 0x5dc25385c6958b))) (q (q (w 0x2b5655185790ae2 0x266e27981e91335 0x2e3c4a5858712ad 0x1640088be295cb) (w 0x1dcc51f876e95cf 0x2ec0ab4af980b2 0x2c3e03285c69613 0x23f2591c49d0905)) (q (w 0x1cf2593c8ff0536 0x18bc5e9454b8a96 0x9fc25c8aa48e7b 0x2cce3b487650abe) (w 0x2d1e56487d3046d 0x271a5a6c5911561 0x81c1144b5188be 0x2d663628b6c8453))))))) (q (q (q (q (q (q (w 0x2a6a057c0af0281 0x2a843944b838412 0x2e3e02c86150382 0xbe25cbc1bd1939) (w 0x327a5cfc3950536 0x69406044c18982 0x41e0838084974f 0x1dcc307c60f079d)) (q (w 0x2f16346872c975b 0x23f25e3c1fb03d9 0x1a345154bd38626 0x2f66374890a9457) (w 0xd5a5f1c4230a49 0x17542ce4beb829a 0x269c40789850ba2 0x2b740b7825b0f0e))) (q (q (w 0x1b1c55886f10ca6 0x11022cec62f1352 0x139c69e480f808a 0x67c5844bf3885e) (w 0x15f427889949613 0xad4159882c932b 0x278e34389e29877 0x169c62bc1470ae5)) (q (w 0x31c602c847700d6 0x322626483eb0901 0x93a647c18105c1 0x1eba64dc645050a) (w 0x326c35f47a98f52 0xa1c1274c9b8d76 0x15da64fc6c10d76 0x16dc0354cdb8b52)))) (q (q (q (w 0x103a674c0590b66 0x33ae28b851b0a86 0x432300c1a90c01 0x5dc5844d21816a) (w 0x13342bc89f70ae2 0x19e451f86749a5b 0x43251fc059060e 0x436292852d0a7e)) (q (w 0x34e6135826905cd 0x149269ec0591a7d 0x1e743b783bd138a 0x146a69fc0590bc2) (w 0x325a6a0c4a90956 0x7da64bc059002a 0x18bc59b4d5384ce 0x355e29a8518966f))) (q (q (w 0x1642d685a900d5 0x4c020867a9ab7 0x1643a18011002a 0x1c14212867a9abb) (w 0x97c1644d618d02 0x26226b1c1eb139e 0x34ba6b2c4f309ea 0x1644d64d6784be)) (q (w 0x1ae02c806a935b 0x12a4e2c0591389 0x1644d8404b80b2 0x2a2e02c8a8a9363) (w 0x28524fdc05913f5 0x1645294a1580b2 0x2a5602c8a9494a7 0x19fa54bc059152d))))) (q (q (q (q (w 0x164550467f80b2 0x2ad602c8ab49543 0x2c8258fc059163d 0x16400a4b2180b2) (w 0x4602c8010802b 0x2dda009c0590025 0x1645c24b7780b2 0x2ebe02c8bae970b)) (q (w 0x2de2109c0590425 0x16450e4b7980b2 0x16f602c85bc943b 0x2a5f6c05917d9) (w 0x1643a9400b80b2 0x16602c8d348ea7 0x34d637f87010021 0x2a926b4c24106a1))) (q (q (w 0x1aa552c7671452 0x4a6b5c37306e2 0x16343c442498492 0xa542ac8b249adb) (w 0x7c416f4d6f86c2 0x35ce2db8aa09ae3 0x1aa6bac2651165 0x15c40a68d7788ee)) (q (w 0xdfc0354d798ae6 0x8341834d7b8702 0x35fe07182e09afb 0x1cb26c0c3b30ee1) (w 0x1bc41ae4d838d06 0x1aec0f1824e86bb 0xaa441941e38d7e 0x17746384d858556)))) (q (q (q (w 0x361e343867a98e3 0x3626320863f0079 0x12c622084b10889 0x7126c5c18101d9) (w 0x84c2964d8d8702 0x19ac2964d8f842a 0x102335cd5d1076 0x3576216842f0022)) (q (w 0x3646152831d16fd 0x1e526c9c47f193d 0x1c3c5734d958f8e 0x4c6ae4d978e22) (w 0xeac57383069b33 0xeb43d582a50636 0x4400a88329b37 0x367e0bc81c49b3b))) (q (q (w 0x27946d0c1091b11 0x36961d183529b47 0x36626d3c3211af9 0x366621783ad0756) (w 0x36a608583ad0615 0xc226d5c42d0081 0x8241854dad8412 0x36c638587709b5f)) (q (w 0x36ce08283230611 0x361a6dac2af0109 0x4ec6094d87884e 0x36de07f852c9827) (w 0xb9a6abc0e71aad 0x14d46a34db983ea 0xaac1548daa9b77 0x18f43868a449b7b)))))) (q (q (q (q (q (w 0x370639b82e29b7f 0x29fa6e1c2a30e69 0x7c41144a7f89da 0x1ac6bd8d7e8453) (w 0x115c24c83ee9aff 0x2eac28d4dc5880a 0x2f9441185769757 0xe261c488529b8f)) (q (w 0x319c286899b0a0d 0x1a0c115485393a2 0x37261d583d09337 0x177c6cec0131b39) (w 0xca41734dcb8bc6 0x19c034838c9b9b 0x2fae69e8bea9b9f 0x3746035847716ed))) (q (q (w 0x374e368825f0f11 0x1d3c5148bbb0ef6 0x1fb440480310e96 0x21dc0088aa719f2) (w 0x19526eacd9d19c6 0xcbc0764dd78c5e 0x15c26ecc2df05ca 0x190439c4ddb8bd2)) (q (w 0x377e22885249bbb 0x32444ba4de1881e 0x378e5ed897e9923 0x1ac1598af304d9) (w 0x5341a6857108de 0x3422579cbe50686 0x17245774de58656 0xfc41d48de79bc6)))) (q (q (q (w 0x1d7457984cb1176 0x378a579cbe50686 0x111c2924de98ed2 0xc6c16f4deb88a2) (w 0x37be31a86629bdb 0x2f92533c29514cd 0x5c207806702ae 0x2bce0468af30036)) (q (w 0x14926f8c17302ad 0x2bcc22884470bd2 0x6a40d0857495e7 0x2a240f386549be7) (w 0x19c00b889a9beb 0x6c2098aa31be6 0xa3414286bc9137 0x37e61d280129bef))) (q (q (w 0x25e26fdc57502a6 0x6a46fc4dfd9bae 0x226c5798aa31bf6 0x37ee3228df69137) (w 0x103c03381571b8d 0x37fe045801b002e 0x5c28b8df11b8d 0x37f63b48dfc9c03)) (q (w 0x22c6ff84511c01 0x15ca44dcdfb1136 0x4a6fdc1a90342 0x226e5798dfb1136) (w 0x37e20f9c1f304d9 0x226e44d8af31bf6 0x2bce22784a10829 0x37c26fcc28d0e52))))) (q (q (q (q (w 0x79c1114dff816e 0x380e2e48de89c03 0x54008888b0825 0x381655185769117) (w 0x37cc7028ddb1115 0xa9453e4ddb9546 0x376e6fc8dda9c0b 0x15144184df9874a)) (q (w 0x540088aa70a8b 0x2a8c6f983f11326 0xfc470185709c0f 0x37e47038aa3071e) (w 0xfc46f44df99136 0x37e2704c5c91c0f 0x37826edcddb00ba 0x208c24d83e70992))) (q (q (w 0x12842774de18ae2 0xcbc1704df9889e 0x383622885169c17 0x440ab8067081e) (w 0x37842f783b1002a 0x376c6e381a11bfe 0x25dc37489709bc3 0x38466ff8dc69c1f)) (q (w 0x102709c6110e51 0x149457381090852 0x32fc2b84e158a4e 0x37ec708851708a2) (w 0x540088b749c23 0xd844d44e178bd2 0xfc47018e109c33 0x376e6f08ddb071e)))) (q (q (q (w 0x24426f0c1e71bf9 0x24226fec9250622 0x14bc70a4bd997b2 0x376e3aa8dda9c07) (w 0x384641183e70111 0x3672703c38f1c0d 0xea42e485e90ed2 0x5547088571074a)) (q (w 0xe3c6fd8ddb1b8e 0x14c4204ddb9136 0x243414a833c80a7 0xaac58d4e159266) (w 0x353a70dcd7b1637 0x15c270ec0110996 0x20ca708c9b71c22 0x300464d4e1f9422))) (q (q (w 0x222c2bb4c01851a 0x1a464d488b9546 0x231c2698d511c43 0x37cc600888b0ae2) (w 0xa54165488b9546 0x145c05a89da918f 0x32f40438451088e 0x222c1468c011306)) (q (w 0x3832711c89b1bb6 0x15c42b98cbf1bfe 0x32f4710840e9c4b 0x1946a68c9e997b) (w 0x32fc2bb815700ce 0x38842288e169c43 0x388c44d8ddb1bf6 0x37fc7068cbc9c2f)))))))) (q (q (q (q (q (q (q (w 0x640088be509a6 0x222c6fd8e251c2e 0x222e711889b1bb6 0x387a4cfc99f0021) (w 0x260c0434cbd8022 0xd342bb4e0d851a 0x5470f4e178d7e 0x383470b876d09a6)) (q (w 0x2a8c6f98d4f0ae2 0x222c6ed889b071e 0x37ce1d4888a8edb 0x38362b8868d197d) (w 0x32f2710c3a51115 0x32fc70b84d3002a 0x387a65ecdfb071e 0x226c1c78cbd080e))) (q (q (w 0x38347108e1d1bb6 0x37cc3b68dfb1116 0x5dc0d081568edb 0x17bc1d880149117) (w 0x6444585790352 0x32f654486509137 0x646edc88b0af1 0x379c3b68aa31526)) (q (w 0x2a4c55183f11136 0x3784136489b8eda 0x1724142838f13f6 0x134c3944de19362) (w 0x6a46f080151be7 0x222c44d85790bd6 0x2a8c5798a930032 0x222e3b684a707e2)))) (q (q (q (w 0x2340d088230af1 0x208c0088dda9137 0x1c24394489b9136 0x113c1d8889b1bc3) (w 0x226e3b684a7081e 0x226c00c83e71bb5 0x442a2489b8eda 0x151655380150026)) (q (w 0x15e244dc5eb1135 0xf026fdc52b1612 0x143c2924e0d811e 0x1db444584a7196e) (w 0x387e106867c9c3b 0x381a710c28d0e51 0x226c3b6888b0b56 0xb82445ce1d0b92))) (q (q (w 0x143c6fd489b9af6 0x129c20a8cbf0b5a 0x1db42538cb71bbe 0x104c4ed840e9bbf) (w 0x17a4600801515ce 0x32dc6ef81a90ad2 0x222e445876d094e 0xb92600c08d1c19)) (q (w 0x25326efc1810306 0x381e4a78955160e 0x1aa706c5e90025 0x11fc6ed4e1d8b4e) (w 0x2c944864ddb8032 0x143c2064e239266 0x389e0d28ae6881b 0x1952714c5eb0a49))))) (q (q (q (q (w 0x1a342074e2b8c56 0x1db4717c4a71c5b 0x17bc38484d49c63 0xeee1dd83bd002a) (w 0x37dc4c186ff0029 0xfa41f881a91bce 0xf9c1f28af30776 0x9b21ddc88b1c62)) (q (w 0xd0c03589a11bea 0x2b542bc85a7069a 0x38c41f383f10776 0x129c20a86811116) (w 0x1b021a1ca8b0eda 0xd2c39c43bb848a 0xe3c1d48e090af2 0x16ac1f483e71116))) (q (q (w 0xeec71883430eda 0x222c3b683431ab6 0xd0e71883e907ce 0x441a5c70b0e51) (w 0x336c4c98d2b02ae 0x104403384a1094e 0x208a1ddccbf081e 0x1db62b88e25011a)) (q (w 0x1512445c01102ad 0xd2c2a2c5ef0be2 0x113c1a183f10ee6 0x16ac54943bb8776) (w 0xeee1dd8755089f 0x32fc20784a70ae1 0x247c5fa88ae8be3 0x34ae39e89309327)))) (q (q (q (w 0x25dc49186e9131d 0x17c26f3c93512e2 0xe546954df59bd6 0xe544914d2b9326) (w 0x37a46958e09926a 0x34ac3b44de99bc6 0x17a44458daf1bce 0x2c240d180bf0d06)) (q (w 0x378c0338cdb17ba 0xfc465f840f0822 0x2c2429440bf8b92 0xd0c34680be9a57) (w 0x2a8a05fcdf50776 0x10421ddc5710eda 0x37fa3b6c0bf142a 0x371c34b8daf8346))) (q (q (w 0x19c2238d2a8d2f 0x1a5c2098aa30aee 0x113c1dd876d08a2 0xe5448b40bf817e) (w 0xf41078ae68777 0x2c9a107c3050606 0x3174042444795d6 0x1bf41a18770889f)) (q (w 0x36bc2bb4697817e 0x113c035476d8ae2 0x1b02227c14702a2 0x1af2575c6450486) (w 0xcfa124c6450492 0x25fc4888b2786c2 0xd8447e4d2b926e 0x26726e3cb43067e)))))) (q (q (q (q (q (w 0x328452b8cc304e2 0x24b447f892f1226 0x38246e38889124e 0x111c66b8d2b0ed2) (w 0x94111830d0652 0x14d4025865503ce 0x8bc459824f04de 0x327c35f862b15d2)) (q (w 0x145c00b8d351c26 0x172409c8bdd0176 0x10442f885770eda 0x1a0c03380690936) (w 0xd0c1f88e2d0d1a 0x212208c697017e 0x3846bd806b03e6 0x6f4665469781d2))) (q (q (w 0x32cc23b8e2c97bb 0x2a2c71780bf0822 0x10462668822817f 0xb92695c2a91bb9) (w 0x241a6e3c2e10442 0x7d416f4de798d6 0x1de420885709beb 0x36d61588db48823)) (q (w 0x24720a8c1510109 0x239a709c92f1686 0x1b02712c311062a 0x258a717c6bb050e) (w 0x2d401e4e318b22 0x38ce14d8920816b 0x38d6285816d0a0d 0x2e326cacd9503d9)))) (q (q (q (w 0x38de1e583cf0662 0x142a71cc6dd1199 0x1bf43ba4e3b81a2 0xcf413b82389c7b) (w 0x6340a14e3f867e 0x15dc2f788229c83 0xa946f648238ae6 0xf401f82749c87)) (q (w 0x391e11f826c9c8b 0x2dba687c47d1a1d 0x1c7c3124e4982e2 0x17742b9844f032e) (w 0x24b42c889289c97 0x2ec01e4e4d926a 0x393e06182e48177 0x15c2728cd7b025d))) (q (q (w 0x32cc5b74e538bb2 0x38c44b84b6f8aee 0x395610a83029c63 0x1e2272bc6fd1ba1) (w 0x16444a74e598ef6 0x39763b288329cb7 0x397e153836f1bc9 0x35a2730c24d06b1)) (q (w 0x134c33e4d6986e2 0x5340354e63899e 0x39962b885730936 0x21c1f8805d0a89) (w 0x2fc70889ed1a9e 0x15145a288328a8b 0x27b46a7881b1062 0x1a0c05f8e110b92))))) (q (q (q (q (w 0x10461a184108a8b 0x10442f78db10025 0x208c0a985450686 0x35a47324411817e) (w 0xd441238e0c9047 0xc0c11081e4848f 0xd0c41141e5840a 0x208e05f85450566)) (q (w 0x25fa6b4ca33051d 0x35a26d8c97911b6 0x36c42f480130406 0x15141a183f1068e) (w 0x15dc65985c90d06 0x104405f882313da 0x15141598343048e 0x2fc41189ed1966))) (q (q (w 0x91c02e80be848f 0x15c424d8e2c848f 0x15161598e608823 0x3672411c2b31725) (w 0x27b672b8dd11466 0x1cdc1a886b50e51 0x32cc043808913da 0x1a424d84a11a9e)) (q (w 0xd0c4118e2d00ce 0x10442e48247017e 0x22ec2b785448d6b 0x1b9c37e8e5c8a8b) (w 0x353c2bb83470d7e 0x172435a8e2d0936 0x2fc12384110a8a 0x38bc00a42478686)))) (q (q (q (w 0x9b2208ccb31a1e 0x13146f9449b9ad6 0x17a46fc8b148a8b 0x10442e483f11bc6) (w 0x176412383e707d2 0x1ad63a4850c8adf 0x15ba4f6c209051d 0x2c5602e856f8bd6)) (q (w 0x15dc65988670eb9 0xf9c00c8b150ade 0x1b1c498456f848e 0x2c5619083c890cf) (w 0x15c25c9c62f12ed 0x91e12383e70ade 0x25922b7c8d51931 0x164448b4d0f9cb6))) (q (q (w 0x17b400a4d699236 0xad45ba4db18bd2 0xacc12083589be7 0x9046f98d028483) (w 0x104c2b5840d1ab6 0x91c1a180bf094e 0x15a47178db0817f 0x90605f83e9048e)) (q (w 0x8f4206cd6b06a9 0x356c25380bf1b62 0x8f61a182470ad6 0x2fc411182671629) (w 0x1ce417d82ff0096 0xfc46f48529020a 0xf941a18e290b92 0x2fc203824107d2))))))) (q (q (q (q (q (q (w 0x16ac6ad85ad0a1e 0x2fe11e82470b42 0x10520c3c1871a19 0x91c25380bf0d1a) (w 0x10401e852a817f 0x129c65b8524847b 0x906123850f017e 0x220a17dc61b079d)) (q (w 0x4a42958579157e 0x10542288af3196e 0x354455180bf15aa 0x37ec12384a70482) (w 0x2a8c20a8451196e 0x90405f8ad50b4e 0x26c217fc247094e 0x37ec12382ff06fa))) (q (q (w 0x16c420a8451196e 0x91c25380bf05fe 0x15e205fc2411546 0x303a120c01502a6) (w 0xa1412842478a76 0x2c3a17fca2706ae 0x11e400a434380d2 0x104e37a899c86fb)) (q (w 0x25942c8860d1579 0x21944bb8941129e 0x1d9413f8e391142 0xd9c3a744518ed2) (w 0x15a61d283ce8a1f 0x1d3c3028253030d 0x17a0c3c57b1ab6 0x14b202fc01515ce)))) (q (q (q (w 0x14ec55f456b910e 0x26c62d18e1c8c1b 0x325a336c7010cd9 0xcac6bf4aa38022) (w 0x60c24e85c695ab 0xd4c2bc8d5b1362 0x2bce0aa89b71a06 0x15c40a6847300d5)) (q (w 0x356c28d4b0f8ae6 0x8ee15a823a992f 0x24f22f7c5ef1375 0x25144ddc9390b22) (w 0x35fe6ad85729aa3 0xd5a6d2c2ad1b49 0x35ac6d247938f26 0xd8414a833a9bd3))) (q (q (w 0x1d9c1178b629be7 0x52c2b94b638676 0x325e0748c969bf3 0x37ee4818311122d) (w 0x383648083111229 0xd8463586c516c5 0x14b4225852696c7 0x384622f869c8897)) (q (w 0x24c270ec0e10a35 0xc12714c92f0dd2 0x366c1e54e2d9b36 0xc6c27584e71af6) (w 0x396e20f80409caf 0x2ac42bd8b510ae1 0xe7c6398b0096a3 0x316c06987eb05a2))))) (q (q (q (q (w 0x9ec679807d130a 0xb5c4ec8b07032a 0x39763d084bb15c2 0x398627685370c3d) (w 0xc0a53fc1c314fd 0x1072732c2a50636 0x33ca733c4bb07be 0x2c1c12d849302de)) (q (w 0x2ac44d487a10ef6 0xdaa734cb3711b6 0x1d943b486ef1832 0x1942735c7870fc6) (w 0x1d3a736c4010da2 0x16443f98ca51ace 0x2c2c05f4e6f957a 0x6243044b0b87e2))) (q (q (w 0x269c402898509ba 0x16546af4e7180ae 0x1ab61b486ac9abf 0x198401b84bb0bad) (w 0x1dec3b18195170e 0xdc3334e738c5a 0xbc3444e758072 0x168c256402f8da2)) (q (w 0x1aa73bc6d908ee 0x125c3284e79848a 0x366c449820e9cf7 0xc6c1528423083e) (w 0x39f60b3860a841f 0x182a73fc0f30231 0x2fc73b4e8189ba 0x53473c4e838db2)))) (q (q (q (w 0xa9c73cc35306a2 0x2e3c1e74e859a7a 0x1ca2743c701074a 0x166c6624e899542) (w 0x24b4745cc19198b 0x3a3e05b82e49d1b 0x3a4649683651831 0x3062749c80109b9)) (q (w 0x30643b44e95998e 0x12443284e9794ae 0x267440084dd0802 0x100630286030312) (w 0x387428d844f1be1 0x1cd2227c57307da 0xd6c53142ed85da 0x15ec6ad874f048a))) (q (q (w 0x3a665e187889be3 0x35e274dcc9700d5 0x26dc43c4e9d9ab6 0x57403585c718ba) (w 0x1b9c37a8985134e 0x2d2446c88a510d2 0x55443c4e9f9d0a 0x331c4d34ea19176)) (q (w 0xacc5c24ea3930a 0x92c0084b858c8a 0x2bcc50f83590bda 0x2ac250fc155056a) (w 0x26c46bc4ea58af6 0xa9c69e87929d4f 0x2e00587588f27 0xddc12281f504d9)))))) (q (q (q (q (q (w 0x39de2758e769d53 0x3aae03581c10bf9 0x2fc73b8ea91a7a 0x7bc4e8882e9a7b) (w 0x3ab6136823b03ce 0x12442224eaf95fa 0x3ab41774eb1808a 0x19b40094ead9ad6)) (q (w 0x26847564eb38c8a 0x3a9c3168e77048a 0x3ad605f85c90d1a 0x15ec283872f1d5d) (w 0x126a757c2451342 0x26dc40d8eb783de 0x39dc12289a11d5e 0x253449f897107fe))) (q (q (w 0x17243468eb51d4e 0x18b475649a1817e 0x140a756c24500d2 0x141c3a7850d058e) (w 0x25c4718890907fe 0xfb4756893f129a 0x1aa756c3431d52 0x1afa5f5c2a717d6)) (q (w 0xd4423b838f14da 0x1aa757c2a717d6 0x323e1b782a7191e 0xfc75ace0113a1) (w 0x11dc530882f0076 0xdbc757824d191e 0x2684756832905de 0x323e316868d0b92)))) (q (q (q (w 0x11fc455866d0481 0x323c6bc4eaf8c86 0x17244d08ead1d5e 0x2146ea4c8f8d1a) (w 0xacc15688ab0cda 0xd5c11d838f0e6e 0x5740a681831446 0x54c02f4dd58af6)) (q (w 0x1afc37f87010af2 0x3abc6ea85c708ee 0x2e9c0084dd58b92 0x14b2579c2b515e6) (w 0x11f44438af3007a 0x2bce0c0814d0af2 0x1dec65081e90191 0x21bc2e785d113a2))) (q (q (w 0x7443d882f1012 0x11dc2bc8155105a 0x9341258af30b8e 0x27bc2e48eaf1baa) (w 0x21ea064c62d1cea 0x35e2579c01d0b22 0x26847568c8f0192 0xb92064c68d0b92)) (q (w 0x79c1638909054e 0x14341ad80c30a06 0x38c41ff874f0a0e 0x32449f894d12e2) (w 0x33aa064c68d1342 0x8841e981c301d6 0x2fc73b83710936 0x5342d08ea9048a))))) (q (q (q (q (w 0x16844ff89b71af2 0x3962172c5c91d5e 0x174401789a19786 0x1fb4404886f0b9e) (w 0x2e9e43d882d0062 0x3abc5d383710475 0x3a74754824504a6 0x9140348eb70b92)) (q (w 0x206a5d3c5c91d3a 0xd6c24d823b03de 0x3aca647c0690e9e 0x15c440d815308fa) (w 0x323c2bd89b70ae6 0x3a741228ba712e2 0x172475780c905ca 0xb9623b88ba8193))) (q (q (w 0x25c44a28b6d12a5 0x1d2c2bd8d78974f 0x1b6c74e8ba70d8a 0x172434680c90d8a) (w 0xec01f85388193 0x35e61558e8e991f 0x446eac1bd0bf9 0x323c6bc857908fa)) (q (w 0x2bf41368243047e 0x175a6bcc1f50b92 0x12fc37a8341031e 0x7240e58b870ec6) (w 0x274428387330d1e 0x254c49a862d07fe 0x22a446e8971128a 0x375400a4e8f90da)))) (q (q (q (w 0x9b4321823f1156 0x3a3c0fa8afd1af2 0x32412985f90572 0x149a11fc5530d1a) (w 0x20b26bcc23d01fe 0xf4a756c817164a 0x3ade1988eb38386 0x6f430d8d350e51)) (q (w 0x1ca430b852a9a6b 0x30043738a870862 0xc843b38e470782 0xf3c1e9838f0442) (w 0x1d3c1ad85c90d1a 0x1c040094eb98af6 0x34d43948ead0dfe 0x15ec75c81bd0c36))) (q (q (w 0xf3c0de80149d5b 0x11fc6ed88ab1c5e 0x1d3c1ad8ead0c86 0x3ac2756c57b0b92) (w 0x1e2c28686d501a2 0x1e0c6238ac3103a 0x141c0f484f509e6 0x243c31683ff13a2)) (q (w 0x22a44b8894512a6 0x8fc756881d90da 0x324348868d0af6 0x267c076423f84a6) (w 0x375475b8e4705ce 0x19403483291af6 0x90c136499f83ea 0x2c242b54dd583de))))))))) (q (q (q (q (q (q (q (q (w 0x3ab62b985711c8f 0x3ab2006c0850019 0x32403285c90d1a 0x3754647423f847e) (w 0x3ab2647c1f515fa 0x1a3411f8ead8686 0x8fe03280c90b92 0xfb47258dff19d5)) (q (w 0x27fe03485a113fe 0x11fc6ed8e370af1 0x15ec4ff8afd191e 0x15ec0fa8afd1636) (w 0x22f44d0892e9637 0x241a4d0c8ff1112 0x2682647c92d164a 0x220472c49a1909a))) (q (q (w 0xd9448488b5108a 0x173c2e889a1164a 0x1d3c3a586d1191e 0x94c2bd8b1b191f) (w 0x1724064823f13fe 0x146c34b888a9637 0x1a422787010d6e 0x11f42b983ed00ca)) (q (w 0x2fbc28d46978ae2 0x65c6ea83d10662 0x2fc0ab800d0342 0x362b983ed00ca) (w 0x1a5c00680b70a35 0x8fc05f8b1b0ae6 0x2dda0abc5c90192 0x190c23f83ef163a)))) (q (q (q (w 0x229c70d886e8d2f 0x792445c06903ea 0x2a9c1c78e091b6a 0x22ac37387010ece) (w 0x796322824318ba 0xd041c78ae91c11 0x2c2435f8b77045e 0x90e49a81390ada)) (q (w 0x26141f98cbb134d 0x1bd4565865f1312 0x263c18882f1181a 0x22a443689231c12) (w 0x197e49a829511ba 0x147c28882430181 0x14b444384310dfe 0x197c08482b10a4e))) (q (q (w 0xa540f2886f0142 0x174434b888b121e 0x25a449a862d0b9e 0x27fc0ab8971128a) (w 0x3242e4868d047e 0x55e0328253017e 0x3adc1738d3501d9 0x9220f2c3290bfa)) (q (w 0x5c42fe423f8e02 0x1ac4d8857302ea 0x90e2e480bf1cee 0x1434124c16b1acd) (w 0x213445e851187fe 0x147e36889271252 0x2b240e38c470a0d 0x233444c887b07fe))))) (q (q (q (q (w 0x197e49e885d1296 0xc440487ed1cb1 0x7c46ec488b9036 0x6046e64ae98552) (w 0x174444581f115d2 0x97c1ad865f0b9e 0x1d2c28f83650da2 0x1a3415c81570486)) (q (w 0x197e064857b0e9e 0x2ba600d86431b25 0xb82041c1e70105 0x2dc6e34b1b8442) (w 0x377a58ec2ab0af2 0x11dc03581811636 0x1d3c155835b163a 0x2ba42e4857b0cbe))) (q (q (w 0x1d3a32fc0c902ae 0x39344978b6d0a3e 0x1e6228fc9271252 0x1a3c3e48b1b9c6a) (w 0x2aa44e886d303da 0x18b401783ff038e 0x252c466889910f6 0x1f264b1893d10ba)) (q (w 0x22ac11fc23f0025 0xaa4097487b8c8a 0x97c368888b03e2 0x331c3a7874b06b6) (w 0x1a3457482b90f92 0x22ae6bd85fe9117 0x15c40d0819708ee 0x222c579887b0ae6)))) (q (q (q (w 0x17243e485cf0ba2 0x1a3415c851f15d2 0x15c40a58d769117 0x197c4458b1d8ae6) (w 0x55c06485c90486 0x614514899c8487 0x1dec43d8ac91ce6 0x24bc40b8ca1005e)) (q (w 0x23fc4268889117a 0x1abc413465f8aa6 0x20bc1ff8361048e 0x209e2e4801d105a) (w 0x209c416cc5710f5 0x5742fc85c90cbe 0x39dc4d8806b1bf2 0x197e57480bf0b92))) (q (q (w 0x1d3c3a5825f191d 0xa547398b62904f 0x154c4b188cd0f92 0x222e6508ac88f93) (w 0x2154481877b133a 0x16544a68891118a 0x1f242e78cc70b22 0x2bcc322887b030a)) (q (w 0x209c2bd8e4d163a 0x172434682430cbe 0x90e064815715d2 0x52c43d808700bd) (w 0x11dc23e806b028e 0x2ba46ad8d7f0ae2 0x125c0ae8c3c8cbf 0x17e473b8e8f00d6)))))) (q (q (q (q (q (w 0x237443686910aa6 0x25c431689d104ba 0x321a3e4c953128a 0xd0419d879702c2) (w 0x72c5c387630dea 0x1ccc27a868f0392 0x301c71a8c3c904f 0x25a42e785d1104e)) (q (w 0x21b434885530f92 0xffc49a88dd1152 0x18b44e88ba704ba 0x1f264a9894512e2) (w 0x311c24b88190da9 0xa540f4881d0e6a 0x9743e482b9104f 0x24d431689d1174e))) (q (q (w 0x22a44b8894512a6 0x1a3432f824310da 0x2fc06486910b92 0x5c42b9415782ae) (w 0x39620b8c9b10c4a 0x16544a68891118a 0x90e2e785d10b22 0x90c4b18b6d1295)) (q (w 0x1d343a583631aa2 0x1f2664687c90a3e 0x2e9c3a58c6b1c99 0x172420a81710f92) (w 0x32fc28d47c982ba 0x356c6bf857102e6 0x3242e4868d0f92 0x2a8436d87210d8a)))) (q (q (q (w 0x1442064c1570db2 0x21944a0894f0da2 0x2ac43a5874f11aa 0x26dc6ec41578572) (w 0xddc0fa81570af6 0xcdc03285c9054e 0xffc163850c8a23 0x25044a7890b13a2)) (q (w 0x2c1a3e4cab10e9e 0x242c45a8b1d9ce6 0x1142584b639212 0x1abc4d3878d1006) (w 0x25044a783ff0b36 0x1b443a488d510ca 0x231464c4bef8d8e 0xafc249873509fe))) (q (q (w 0x194c646865102de 0x1f245b18bef0e9a 0x94c54485530a22 0x12ec0ca85d68a23) (w 0x2b843d08b0704f6 0x22a446e897112ee 0x3762288c5530a22 0x194153837703ea)) (q (w 0x21541214c07936e 0x1f242c885970487 0x321e6398e3498af 0x9ec0e48cf3117e) (w 0x27644e883ff191f 0x254c57087a1160e 0x23744b88977128a 0x301c62b886d1152))))) (q (q (q (q (w 0x172428885f90686 0x26a288c2531512 0x25044a7832907fe 0xcea04dcab115fa) (w 0x1f1c66781ed0542 0x39cc3bd89d10fa6 0x25044988ac90f2a 0x1d2446a886512da)) (q (w 0x301e2cd8e6d0d8e 0x230449f8e691281 0x301e6038c8d1552 0x253c46288551cd1) (w 0x26c6038cbb929a 0x7d469ac2b91512 0x35de2fc82530aa6 0x222445e8e5d125d))) (q (q (w 0x1d3416289311252 0x2fbc3298c8d18d6 0x17e46bb8b630f92 0x2d8e1298a890aa6) (w 0x26c66385910485 0xae40fa851f1a6a 0x233458e409b84a6 0x26c62b896312ca)) (q (w 0x94c544855316c6 0x33cc6438ca88137 0x90e13d81c90976 0x276457087a1160e) (w 0x254c49a89d107fe 0x23744b88977128a 0x144404d886d1152 0x20c204dca8904a6)))) (q (q (q (w 0x1f1c0f681c7161e 0x2744554825d0f2a 0x26dc46a88651282 0x71e73685c91362) (w 0x2aa44608e69127d 0x71c288c6c7191a 0xae419b81570b36 0x21744668e6882af)) (q (w 0x1ad20e3c96312ca 0x25043a783ff0492 0x164455e8a6911aa 0xae40ab81c7169a) (w 0x55e65d8e6d066e 0x242c5548ca117dd 0x1f2428885911282 0x55e65d81570493))) (q (q (w 0xffc4ec86cb191d 0x2b843d08b0713a2 0x25dc4a28953174e 0x21b445488dd12e2) (w 0x324544868d02ae 0x79c12e8d3482af 0x2a244a089d11552 0x301a288c5f91976)) (q (w 0x2cdc4d48ab104b6 0x32ec54485f90a22 0x1b4c72c45118572 0x29a446a88a112da) (w 0x17446638b4d157a 0x144428f81c70b9e 0x2a2465d8e6d0572 0x9265448cbb0492))))))) (q (q (q (q (q (q (w 0xffc4ec86cb0485 0x2b843d08b0713a2 0x25144a98935174e 0x22a446e897112ee) (w 0x26c0ab824910da 0x324544868d0aa6 0x7d41538e508137 0x3ac40a415780d2)) (q (w 0x16844db83711d6e 0x3a62075c0650b92 0x90e0e385cf0ba2 0x242c017877b01d6) (w 0x2354450886512da 0x167449f40eb84a6 0x1ba437788d1113a 0x17243638b51191a))) (q (q (w 0x55c075424989fa 0x12c29c40eb8492 0x14460f8851b01ce 0x90c2e4852f0c3d) (w 0x80c288890b1942 0x1ac24c846f0026 0x2c3c0a681531062 0x356c6bf89b70ae2)) (q (w 0x25b4017877b01d6 0x92446a88a110ca 0x168467840eb8b92 0x173c2e88ea28487) (w 0xbc3bd8243038e 0x2284432896d1262 0x9244988ca311aa 0x2c2c34680eb0d1a)))) (q (q (q (w 0x242c1b0893081d7 0x32454480ea838f 0x954329409b8136 0x7fc1ca8d010d96) (w 0x1fec3e783b9039e 0x10640ca89d70faa 0x2c1c13d84bb117e 0x25147078ae10f42)) (q (w 0x22a446e897112ee 0x2a2434685530136 0x2bf40f2409b8192 0x3a842bc40c98af6) (w 0x173c2e88e9f08ee 0x17247578d3d12ce 0xf8c25b846c81d7 0x1cd414c89a30832))) (q (q (w 0x7a45648c470ff2 0x7961ff862d0d5a 0x1ac4168df910f1 0x375443c44bb9cee) (w 0x1d9a288c2450476 0x331c74a8ac90826 0x3aa2209c5cf0ba2 0x1b4c075451f8db6)) (q (w 0x25bc3168e6d16da 0x26c4a1895112f6 0x250c4b78b590d1a 0x3ae04d89510d1a) (w 0x143428380d3155d 0x3abc1b885108a73 0x16761ff88528a23 0x39b42c8862d1942))))) (q (q (q (q (w 0x144475346b58c5a 0x1b6c0b88aa0902b 0x259c40a81718e42 0x1724075890d0d6a) (w 0x25bc46c88a510d2 0x25444bd868d1286 0x3244cf40eb8136 0x3ab42e481f500ca)) (q (w 0x25ec2e4868d00ca 0x12ea064c09b01d6 0x104a25dc0bf1362 0x18b47368b6d0da6) (w 0x32457484ba8d6b 0x24cc35a89670b92 0x250c4bd895101d6 0x229446c896f0d1a))) (q (q (w 0x259c0b8809b10d2 0x229443485c90d6a 0x1a344a1896f11b2 0x3ac499895112f6) (w 0x154c0f240c98136 0x23644348691114a 0x18b43a785990caa 0x3284499836107fe)) (q (w 0x254407580c9121a 0x25ec4b7868d1286 0x147c74e40c98136 0x2294434841281d7) (w 0x27fc4b38d5f11b2 0x25ec4b782530db6 0x172406480eb1266 0x11dc74d41718136)))) (q (q (q (w 0x356c1f685710be2 0x3242e4868d02e2 0x3a7436d851082e3 0x165420941e58b92) (w 0x236445288691c46 0x1b6c4ff89671266 0x104e4b785c904a6 0x21e443d86c518d5)) (q (w 0x11dc03581470296 0x356c6bf83ed0ae2 0x24340f289330826 0x25ec2e480c902e2) (w 0xffc46d40c98136 0x25d20a3c97512f6 0x3240a389510492 0x1a3404d894312f6))) (q (q (w 0x3544200893c8137 0xe3c7428e770193 0x2c2c3bd8a570ed2 0x24e4460888d0c5a) (w 0x4ba0a3c09b0d1a 0xa9c4e881e706de 0x4be0a382ef0c5a 0x37443218a1f1035)) (q (w 0xe3c5c28e8500ce 0x4bc3b287690dce 0xf2a097c51f0136 0x39ba0a3c32906fe) (w 0x2234428893d1cda 0x3a0a0b8c9391182 0x35ec1e541e589d6 0xe3c200c3290493)))))) (q (q (q (q (q (w 0x5c4209c1e50ed2 0x18b415c809b0d1a 0x104e04d841282e3 0x2aa43698e6f1d19) (w 0x12ee3b4802f0c5a 0x24a4288cca31d29 0x1da471c84bb1296 0x104c01789ef1cea)) (q (w 0x26c316817114ae 0x10020b8c12f0572 0x34343a7441383ca 0xe642098e3112c6) (w 0x1d943b4838f04fe 0x24fc4a6892f1946 0x5c4468889d10c2 0x5c6097809b0d1a))) (q (q (w 0x201c4b48c450da9 0x1da41c78ca90826 0x18b452b89d104ba 0x25144a98ba7126a) (w 0x5c445488dd12e2 0x1a4404d868d025e 0x39e41568914825f 0x2b244ce8d6b073a)) (q (w 0x21440178ca10d5a 0x24041c788c1111a 0xb0c28541719272 0x2b2462387350977) (w 0x2e5a2f8c6ad03d2 0x298c1e784e70496 0x1b142f88d6b0e52 0x27445548cd704ba)))) (q (q (q (w 0x27bc017862d07fe 0x39d437382ef071e 0x295c3b2876902e2 0x18b434681e50ef6) (w 0x326064893882e3 0x9742f88e6f120d 0x18b41ff89d11552 0x38e406482ef005e)) (q (w 0x27bc3bd8e7514ae 0x326316868d02e2 0x206440f8c471635 0x7a440e84970daa) (w 0x243c1ff89d103d6 0x23744a28953174e 0x18b4064886d1152 0xfea064c6910d1a))) (q (q (w 0x2d6a0b8cadd0e5e 0x1bdc1fdc4bd096a 0x9fc0b88ac90a42 0x328435687650ed2) (w 0x24fc4a689711212 0x3a5a290c8d110c2 0x24040178ca30d5a 0x223446089271272)) (q (w 0x3a2c47f46b590a2 0x39d43b486d30be2 0x940178aa919ae 0x18b452b83ff13a2) (w 0xb3c0f48e3e8be3 0x30643ea816d02c6 0x2c9465187691952 0x201e14a8361005e))))) (q (q (q (q (w 0x231442a89291206 0x1ad452b85f11122 0x97441345f18d22 0x2e9c49a890f13a2) (w 0x21b4454894512a6 0x1a44290862d0be2 0x1a3409785210192 0xf8a064c6910136)) (q (w 0x1cd414c87830832 0x1e543fc8c4708da 0x328435681e91592 0xffc31689d11cda) (w 0x325c3c980be825f 0x3a145f5806b069a 0x228c417434d9ab6 0x1b6423b88bb1a9e))) (q (q (w 0xa9c28f8d5b069a 0x704744446d8d1a 0x35ac1e7861d0a43 0x1da4373838f0a26) (w 0x2c2c2d085f18eca 0x1a3449f862d03ca 0x1d9437a8e708c3b 0x230449e888d14ae)) (q (w 0xbc6508bc310a2 0x11b4480861d127a 0x251449f80c90136 0x1654652446d8d1a) (w 0x104c49e8cc71d2a 0x328c52b8769071e 0x24fc460888d10a2 0x201a209c68d124e)))) (q (q (q (w 0x2234428869114ae 0x2404493893f1182 0x1a344a2846d0826 0x147c1a644138136) (w 0x32fc6828aa0869b 0x7942f8446d817e 0x26c34685a108da 0xd1c2ff45f18192)) (q (w 0x71438f86bf1c2e 0x11b465984ad1b76 0x19c36c847719b6 0x1a3428f834d1ab6) (w 0x1b6c6f8434d8192 0x1ac4394451f9ab6 0x2f942bb840d09de 0x38da30ec51b173a))) (q (q (w 0x11dc66d86bf068e 0x144c29a861d0db2 0x1d94373851f0d1a 0x147c2368769071e) (w 0x1d943b486e7071e 0xd34064809b0d1a 0x16b42bb434d8be2 0x11b623f8697029a)) (q (w 0xe3c5c28a1f10dd 0x11b43b287690dce 0xd344b8862d1616 0x90a1a6c0c90136) (w 0x90e2d08e53197e 0x1d3a28fc0c90d1a 0x38e401781871d22 0x17c66ad82530af6)))))))) (q (q (q (q (q (q (w 0x382443783211125 0x39d452b86970be2 0x9fc1c7862d13de 0x1b9c62e85ad0ed2) (w 0x17c66ad86db0eca 0x21844b8818712c5 0x1b6c05f85f1113a 0x1d943b4827f1ab6)) (q (w 0x2fc42ff41879c72 0x2a8423b844f1af6 0x36ec28d80e90eda 0x24b440389068be3) (w 0x23a418a843a8c3b 0x244c30483211796 0x26843e5839d0312 0x144447f8ca11986))) (q (q (w 0x9fc1c7802f0c3a 0x27bc71c87650ed2 0x10ee52b862d1cea 0xff426d8c630ca1) (w 0xc545658d631832 0xa541908bcb11f2 0x243c49a89691c12 0x295c58585f10876)) (q (w 0x1a4431689ef1cea 0x1da41c787650dce 0x231c484443b9c72 0xfc41e485f106b6) (w 0x10f40d68117022a 0x12d425e8a3b194e 0xc8461488cf1812 0x258c5dc8cc71946)))) (q (q (q (w 0x21844b8892f1c26 0x38e40c3843b113a 0xe3c37384130192 0x26c3b2876904fe) (w 0x1442064c51f069a 0xabc03f411595ba 0x21a408a876880ff 0x18b452b88d9114a)) (q (w 0x259c346894312de 0x24cc28f809b12f6 0x26c2064c0c9069a 0xe3c3e48451028e) (w 0x2a243b287690dd2 0x383c3b241158af6 0x454558896c822f 0x1ca208ac57b022e))) (q (q (w 0x394c36284010932 0x4bc2288aa91216 0x22844328941129e 0x1b9c374838f11aa) (w 0x154c3b2876914ae 0x2aec4a6412f9512 0x454097893f12da 0x1d3208ac1171512)) (q (w 0x4be369865304b6 0x1d0c1be8db11369 0x7e4104803f149a 0x224c26b8a9b00fe) (w 0x247c30482ad0642 0x26740c2839d0312 0x25044b2812f1986 0xe3c46a88a110ca))))) (q (q (q (q (w 0x295c37386e90dea 0x45c54487650ed2 0x11a435141478486 0x7a43e987f9046e) (w 0xfcc66186f10dde 0x4bc4d487651cd6 0x194c3f98add11b6 0x24fc4b689630d8e)) (q (w 0x51c468889d10c2 0x45c19b8a890aa6 0x26c34681150486 0x395c59641158192) (w 0x242c4b283650e9a 0x201c2888c19123e 0x1ba4714839511aa 0x39d43b287690dce))) (q (q (w 0x295c01789ef025e 0x26c06481151512 0x31ac1b28e6a828f 0x1b1c56e812f1352) (w 0x218449f896d125e 0x2a240a388d1113a 0x1a3404d80c9022a 0x26e04d80c9022e)) (q (w 0x32632a84950da9 0x27ec08ac3210795 0x24b414a8906822f 0x1fc4498e44828f) (w 0x26a121c321030f 0x45c490409b9516 0x88a08bc38f072a 0x14321a6c32903ea)))) (q (q (q (w 0x5c076437d81a2 0x10ee62687348827 0x33e2228cd6b0ad1 0xe143ad44b5802a) (w 0x151c60744db8dc6 0x17c63808b8e8a3f 0x316230ec28506a5 0x8ec41946b58352)) (q (w 0x1db61228eaf18ba 0x54c3c9c2b306ad 0x1c0411d8d9d1066 0x1db41228eaf0dfe) (w 0x1db62d389b11542 0x21ea3e4cbdf0e95 0xd5c0d0814d1542 0x20cc12682b31046))) (q (q (w 0x11a23e5c9b707da 0x8dc34f86a30dd6 0x1a345548946900f 0x235c0f98832902b) (w 0x113c35b851b1c3a 0x11dc2b983ed017e 0x298441940bf8ae2 0x554575883283e7)) (q (w 0x7e45c3444f8ada 0x25fc3b687c88adb 0xb940f9476d8af6 0x3abc0ae806b093a) (w 0x2384697815d1542 0x1b4c688833710e2 0xae4346894716da 0x25e44b9862d1cda)))))) (q (q (q (q (q (w 0x7ce04d857b1562 0x2764a3809d13a1 0x1db44b5834303e5 0x26c4aa836f12fe) (w 0x96c2cd8d2e83e7 0x39b43298ab11352 0x7cc3e58bdf12f2 0x18b443888e112aa)) (q (w 0xcdc04d897f12e6 0xd5a0f9c36f0572 0x11b45508245089e 0x356c5858ab112f2) (w 0x25cc316857b0b5a 0xca441a82de889f 0x1f2c5ef89730c5a 0xa9c1b781f3089e))) (q (q (w 0x251a0f9c09b12fe 0x2384650859d0d1a 0x39b448888ad10e2 0x7cc4bf89730c5a) (w 0x20ca227c57b0136 0x3abc11d849b03de 0x1f241b886db048a 0x113c4aa8d5b0b52)) (q (w 0x7be04d897f0af6 0x8ee4bf8bdf1029 0x35ac41986d905c9 0xb964db87cb07da) (w 0xda456e8c991561 0x23842a985f90e9a 0xb5c4b9862d10e2 0x1bb45a34371928e)))) (q (q (q (w 0x7a45a88bc30d46 0x25ac6f183fd0ca6 0xcdc316887111c2 0x25fc4bc82d717be) (w 0x15c422f8371128e 0x2f7c4bc823b0d1a 0x7cc48881ef05ca 0x26c4bf89730c5a)) (q (w 0x7ce20b8a4c83df 0x268a11dc5370c4d 0x272172cc471b86 0x2761ad868d0652) (w 0x25fc4b9862d0e9e 0xdc62bd809b12aa 0x15ec1b88b251221 0x26c0f7893712fe))) (q (q (w 0x267c6bd8eaa86e3 0x2aa46f186c503ca 0x2554346894707fe 0x26c1b889730c5a) (w 0x255468f88fa83cb 0x24dc488829506c2 0x25fc4be81e5048e 0x7961b8809b03de)) (q (w 0x2c943a7809d1221 0x25540f2896b0b22 0x24dc4bf89730c5a 0x2fa04ec09b03de) (w 0x1a5c6c240bf9542 0x2ac41bf8df512f2 0x18b42bd85ad1ab6 0x391c2b941e58652))))) (q (q (q (q (w 0xdfc32f424796de 0x2b1c4bc8aa1017e 0x79428d80e9048e 0x2740f7897f0652) (w 0x25cc316868d1616 0x356400640bf8136 0x1b145ef857b0cbe 0x2fc4888c6b164a)) (q (w 0x24dc04e868d1616 0x25cc316897f03de 0x6fc529400d8136 0x3204ec75b07a6) (w 0x21ec419400d9516 0x176400640bf8d2e 0x91e34b883283df 0x38742f680e9017d))) (q (q (w 0x2a406b40bf8a36 0xb1c6e6891086e3 0x14340f3835b0186 0x16441ff89d10e9e) (w 0x7c41238978889f 0x291c5638e1d17ee 0x18b419481e5054e 0x287c5c28832848f)) (q (w 0x201a236c46d0e02 0x330c0f487d30ff2 0x378c650865307e6 0xe942368bdf12f2) (w 0x17a42f68d9d04de 0x172443888e10aa6 0x25fc316896b15ba 0x91c4888337128e)))) (q (q (q (w 0x251c4b5844f12aa 0x91e4b9862d12fe 0x146c0748aa1017d 0x88c3d585fe817f) (w 0x194c3a681e706b6 0x3a45f880bf17be 0x146c2f485ed0096 0x18b419481e51aae)) (q (w 0x38fc7208df2817f 0xb2c0f48ccf0152 0x79614a836113a6 0xc541d58bcb11f5) (w 0x9bc0f2830d1bfa 0x154c2f485ed1b3a 0x330c3da87d31222 0x32844d487350af6))) (q (w 0x24441b08295164a 0x91c49b87f3017e 0x25ac585844f12aa 0x25fc346894703de) (w 0x18b44be887111c2 0x342e4809b12e6 0x1b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,139102986535093),(6,9372081032905629679835),(7,855785096552530079),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,954869784503271508),(15,8264997132317521830040),(20,68725584134173),(21,4611938249145994944537),(22,69825095778335),(23,8389451853),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,17716936713),(35,17717329929),(37,13423018121),(41,10201006085),(43,15089778950057228369924),(44,130306960498860),(45,12349341759),(46,139104060407995),(47,8486502186286790852766),(48,15772475593),(49,2089119),(53,13691617436),(61,140200014921894),(62,14942214005766452543494),(63,104465954168995),(64,8781713157805590405283),(65,846777897162416149),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,130857387704503),(73,7248076835),(78,1139531664621764761),(79,1148518522441580710),(87,10404224894390134603803),(90,106663500767381),(93,106663500800151),(94,819753549076562071),(100,110016824868412174943748132),(102,8818611144054810575008),(106,10182836931263069331474),(107,10182981046451145187346),(108,10182981059645553156114),(117,8670969634171584471221),(118,954848893111279762),(119,17114710203),(120,15503646856),(124,1252017190694215698),(125,1252030385236402194),(128,1062978720179380399),(131,106663500832919),(134,8191259701116008644754),(137,252231819259592726),(138,12752224439),(139,76473708594490006263291963),(145,17114685627),(148,15168135351),(150,12148015165),(151,8389410861),(155,69825901371471),(163,1008908583192756275),(168,986394981894971547),(171,12550840493),(180,17114603703),(184,68725181620297),(195,106665380085943),(196,8523096095),(197,1270064574820999191),(217,1297054836638056472),(218,1297089471455674396),(226,1008894837821505688),(227,8633913994991197044797),(233,1342132618984276011),(234,49515893021059882311932294552961187875),(241,71939794188730202393526444),(246,1315079681447600162),(249,13355507750),(251,98967590576290),(255,1324087980348203042),(256,1324114368627269666),(263,905332938790838430),(264,127558852403363),(265,8523292078996651827358),(267,1035927981531652258),(271,3136216738748392947737),(276,8560329682882372329608),(285,1013431975909335200),(286,999917877552496786),(287,1062978718501462174),(288,67103463590368790980288686),(289,13020676279),(292,112162938224821),(300,139103322153108),(306,1071985919098699949),(312,571987942693027871),(313,3252549),(314,104465886920854),(320,465521978620982868001753358418),(347,140200014823574),(360,30789882634260),(361,563000536661114930),(363,7181082669),(366,15503679671),(370,963146972382850174830203944964),(374,441397847687356455),(375,14228611156),(381,1013431426220540092),(383,579412764798977389192006615194),(402,2040024),(406,314465787518850522659967598598),(410,136904768684185),(412,28413151371725998458888243),(417,1135030266232471725),(418,810737553594581141),(420,28110661563311823107014692),(421,140203571937455),(422,99517413507208),(423,91816133935174),(430,117572721930475793989894150),(431,418867204697006109),(440,10182981076687983411221),(445,270248416993779748),(446,414377899526103065),(452,16980025517),(453,100617462005913),(476,817073675336435017756311044138),(477,7822239212209657339963),(494,45084607799346),(502,1058467972988494019),(506,1081701851094536381957766235719026983231864836),(509,61028600242249),(512,13691764917),(513,11953868503918762827842),(516,990910679573176515),(518,918838790138970266),(519,112163609419970),(520,71335294344912241560207555),(521,954852741670437013),(522,116561924391109),(526,1468216364308684866),(536,1035941177416278210),(538,3579091728801565548576),(539,279253966913970198),(541,3615944675205281366052),(543,8523489359),(547,102266796671027),(548,122059818082454),(549,128108004450454),(550,1071986468250525893),(552,112162736824480),(553,1058473471284658342),(583,53332622811168),(600,12396644404883387613192),(601,101553347943871697564270624),(602,1008919577906888800),(605,3136315825087020687397),(608,123159329726664),(621,16980345005),(622,1513254010252525640),(623,1513262256791076940),(631,1008921229322191048),(637,14757800629119163580434),(641,46734814511125),(642,445903097857089556),(647,68725651185709),(648,21104029974469940420186047504741089284),(654,307032101584110996091390001156),(655,1013431976714739865),(656,1071985919031640225),(668,15287846144530282596244116079808397316),(670,4685725226541284319257),(672,14832607357),(674,15839518927),(676,127006345191602),(677,16711950537),(682,1013431976714674336),(684,38386826277023841251713074),(692,103366643802272),(693,1035949973710635158),(694,11208081511),(695,38882069049839374748392625251593453572),(706,50033483989069),(734,16980467925),(738,441403896477818930),(747,237713202851774099552966148102),(759,17114554575),(760,1058469622456901793),(766,12617949344),(767,104466222588064),(768,1004406083547447455),(771,725132872629583952),(774,123709957996697),(775,1013432526537474236),(782,6936818042713390014618),(784,436900847075713049),(803,1044962120432017571),(818,81919790981188),(820,172884213834883293242057598706275743481860),(821,71939609662744868360011926),(822,1062978719843836079),(827,210470662604424519479910858758),(831,139104127262869),(834,1751954682080706564),(836,7248601156),(839,210474893807931212680870805508),(844,3136198723250170396697),(845,90069069184355891866329122),(850,69826370789423),(851,53332421550100),(854,68725181423645),(855,4464494909193460293657),(857,14646948997100780822546),(858,14966816927),(878,6510329873),(879,8486511134105437519910),(905,17114685647),(906,17114685615),(926,8389484612),(928,571989592027619366),(929,113261375971486),(930,64079857656643871470452887),(937,16980467937),(955,17114579119),(957,8523669551),(958,7859159753297432559763),(959,14499438098204019703812),(960,1769969080590188548),(961,14647012050793696116740),(962,14942159955973048942596),(963,14794631044877875544068),(964,1582216129875072045039775274549252),(967,9777116656828877504516),(968,6936818045462571794589),(969,846779545692692634),(970,14610163604140780027908),(971,14794640053176776130566),(972,14942204997467551956996),(973,14647120164676906270738),(974,17114603710),(975,7969898764533436194964),(976,69826169856070),(977,15052948534298516406290),(978,14351972259497553444882),(979,15089787958356128956422),(980,2285845),(981,113262516822174),(984,3252503),(986,3186971),(987,3219739),(990,193137688850243785514731831302),(994,3219749),(995,3252517),(999,3252519),(1001,3186987),(1002,3219755),(1005,571987942693027887),(1010,3187007),(1012,1071985919501590726),(1014,106663500726277),(1015,170159130026328651384667212895127003594756),(1017,68725987065885),(1018,3285319),(1020,3187019),(1021,3219787),(1028,106663500726289),(1029,1116993324109987942),(1030,981891382267494490),(1031,1188990438498402328),(1033,12550856854),(1035,873800593164091450),(1041,1058450378654703779),(1047,900826588974825544),(1048,1053948976305422442),(1051,139100771770522),(1053,8781690634858308944030),(1054,544968543952085028),(1055,1013431976445870173),(1057,2072757),(1059,4899495972),(1061,1787985130246430754),(1063,1008927823371681944),(1067,102266259726501),(1069,495452590437032015),(1071,139104060448981),(1073,8670825501388973662362),(1075,1053944575775580218),(1077,981897982089142466),(1079,1135013769598091388),(1081,122058811130002),(1083,1035941175671111782),(1085,1062978719373877406),(1087,873798394140835894),(1089,100065961246871),(1091,126457461932231),(1093,117270416530940167951876100),(1095,1071984270166769839),(1099,68725584338964),(1101,918835491201499284),(1103,1071984270166769859),(1105,15772180658),(1107,15772065955),(1109,112162938200224),(1111,7248633924),(1113,102266125508775),(1115,12282355862),(1119,14462675234789779685392),(1121,15503999151),(1125,981897980142665818),(1127,569483248557709473859642834972),(1129,23575750731575332442406918),(1131,112161730027669),(1133,126452226678852),(1135,69823804902848700724215863),(1137,122060287697055),(1216,1044962120432017587),(1217,1071986469458452675),(1218,14462598659850004201478),(1219,1582191371073917402547305542893572),(1220,2089281327771555914135819929124868),(1221,1008922878186094661),(1222,127008694321353),(1223,69826370822199),(1224,104466155479194),(1225,1053942376751988790),(1226,4685909893919564496902),(1227,130305551278274),(1228,1541626551262151142884897198227460),(1229,127005942399112),(1230,14351918195407746891782),(1233,14351864145614343290884),(1234,8560329705424172949700),(1235,14499483139698522718212),(1236,8389484604),(1237,1062978720179642575),(1238,8781708649255677542556),(1239,495452590436933699),(1240,123709890977964),(1241,15772475570),(1243,999920078253678739),(1244,8264952076524132671509),(1245,8265096218102433816648),(1246,752135226389880882),(1247,16980222155),(1248,60480320782378),(1249,131405465313438),(1250,131404995747998),(1251,68726859587658),(1252,129208120066218),(1253,15973810381),(1254,53882177364018),(1255,7248601124),(1256,53881774612516),(1258,16980476085),(1259,14610172612439680614406),(1260,7181344845),(1261,117111478861974),(1262,6107602949),(1263,58830784970802),(1264,3252551),(1265,127008761258150),(1266,127007888842902),(1267,98959805005829),(1268,128651249950725),(1269,1148544912062988454),(1270,1071961177201172650),(1271,843781),(1272,495452590436900937),(1273,1884165),(1274,68725987041340),(1275,140202431004822),(1276,100617462005910),(1277,16980213949),(1278,136904768274568),(1280,12752167072),(1281,120409812099222),(1282,140202833780886),(1283,104465887043734),(1284,14496292887),(1285,69825498669118),(1286,140200283381914),(1287,100063678734341),(1288,14966317118),(1289,59379332751380),(1290,2072789),(1291,17114652862),(1292,16711950517),(1293,2040039),(1294,17114603736),(1296,102816686727318),(1297,995399983804268701),(1298,122060086517910),(1299,855787295844245658),(1300,8523472958),(1301,110513267982489),(1302,4464359781411080798216),(1303,16980082849),(1304,123709756465305),(1305,16040058974),(1306,14966317166),(1307,1044945626817921177),(1308,127558852821199),(1309,69825498570784),(1310,572015982655692862),(1311,574474002033287802400930152614),(1312,127005875413142),(1313,69825901084719),(1314,1071984270166999241),(1315,102816686710948),(1316,17114652879),(1317,1071984270166999223),(1318,6912786470),(1319,7382818886),(1320,140200014946454),(1321,16980484252),(1322,139103791874253),(1323,69825901346895),(1324,16980345013),(1325,1035941177416278213),(1326,1044936280700715144),(1327,999917878425231510),(1329,71939794188723605458084010),(1330,1013428677307342998),(1331,562984042241630234),(1333,129208119943349),(1334,16040058942),(1335,828762948696826006),(1336,8560118008750942740616),(1337,1013428677710028996),(1338,127007083389081),(1339,7969898764533436194966),(1340,123709823844559),(1341,117111277166742),(1342,1139511872942653588),(1343,123709957939353),(1344,17114579127),(1345,140203303493833),(1346,15570952395),(1347,12617769111),(1348,15705358435),(1349,2072795),(1350,16980344989),(1351,122059079803039),(1352,1040455222471082038),(1353,121510263562434),(1354,1067481769648562348),(1355,16980287676),(1356,68726658179163),(1357,104465887019174),(1358,1044962119492493448),(1359,70125667485961969869537416),(1360,15906726044),(1361,1117005968963780728),(1362,314468810276121417001933602822),(1363,1135020367473262716),(1364,59380205264969),(1365,6789217068521452486717),(1366,123709957546134),(1368,8389484636),(1369,87969453948989),(1370,139103322218668),(1371,127008492921033),(1372,68726725238869),(1374,68726725288021),(1375,1013431976446263449),(1376,414377900465627161),(1377,59379802611780),(1378,855785096552530095),(1379,828761849184886891),(1380,14315015698961427202052),(1381,265743167897444377),(1382,17114316911),(1383,91816603738210),(1384,436900847009046560),(1385,17114710199),(1386,918833841732681881),(1387,68726658138172),(1388,1062977070509531297),(1389,16980345019),(1390,68726054035529),(1391,103366375415968),(1392,69826169856038),(1393,572010484292198432),(1394,1008926177526521949),(1395,113261375897751),(1398,8781690634857772146851),(1399,12818833502),(1400,131398552535110),(1401,67707668191693884584075357),(1402,851211119455780900),(1403,50583239802953),(1404,140202632339607),(1405,76773837053045506921840798),(1406,12684599388),(1407,50583642480713),(1408,53881573138485),(1409,60480052191267),(1410,249),(1411,69826169856062),(1412,102265051635863),(1414,972878135564640392),(1416,1071971067100831817),(1417,2040009),(1418,104466222604448),(1419,65289853013548929068187684),(1420,117111277412505),(1423,139103053717676),(1424,16980074680),(1425,1053963822665654466),(1426,68725651234869),(1427,4611951759945816686618),(1428,1071984270166999203),(1429,15905824860),(1430,15973613677),(1431,114357598806108),(1432,2089135),(1433,21103644621071707725002177566252072966),(1434,59929893904416),(1435,8389484580),(1436,14832083004),(1437,68725584339004),(1438,140203303501999),(1439,17114579131),(1440,15168086163),(1441,69825297080375),(1442,69826169856094),(1444,12818833518),(1445,15839395951),(1446,68726658179157),(1447,2089167),(1449,878300893853974677),(1450,12684599404),(1451,6912884786),(1452,130299040800841),(1453,46734613487686),(1454,17114652894),(1455,104466222416025),(1456,50583239729172),(1458,104465887019047),(1459,140203505017054),(1460,17114292399),(1461,50583642480708),(1462,59380540809289),(1464,1067476271016558792),(1465,1022435873541767314),(1466,118760276246674),(1467,1071985919098699932),(1468,139103120883931),(1469,13221330980),(1470,571990141984759834),(1471,1040435979876753586),(1472,1071983720075485350),(1473,104465887019183),(1474,1071985916682657955),(1475,7382818854),(1476,130857454805193),(1477,8670987641972017627331),(1478,123156108107928),(1479,1071985919031763105),(1480,15839592655),(1481,138554169589859),(1482,69826371133531),(1484,572015983461146715),(1485,15571083471),(1487,571989591960371222),(1488,131404928303231),(1489,586854307718535750471763902618),(1490,68726725288027),(1492,16980476091),(1493,66498779274518520949809202),(1494,1148541614870216892),(1495,8781708649255543267484),(1496,562980743304069149),(1497,123707810349213),(1498,1139534415280119956),(1499,4611938249146934468633),(1500,69825498406943),(1501,69825498374175),(1502,499930348655099951),(1503,103366442328217),(1504,68725651185693),(1505,68725986730013),(1506,15839396041),(1507,88255385108873683681992741),(1508,88517196349520),(1509,8117526763618786795673),(1510,16980467900),(1511,123707676098717),(1512,58829979689010),(1513,6715425557287482589209),(1514,123707676074137),(1515,123707608965273),(1516,8634112153374935605300),(1517,1144042956669296708),(1518,1013430876934578335),(1519,1144042956669296749),(1520,8634085152667758051421),(1521,122060287893705),(1522,120960977592474),(1523,1071983720075436230),(1524,71939757146614470708412578),(1526,1013432523383169186),(1529,127008694198474),(1530,1053942376752324662),(1531,959367887847833757),(1532,927837191354384408),(1533,8560293671679284551816),(1534,9150593986731625611357),(1535,972894630587842708),(1536,1144028117624897718),(1537,279255616248537126),(1538,50583239802957),(1540,1416267477408586064645015188729272055726391300),(1541,1139534964297613507),(1542,151098332143503642042877495923767377002502),(1544,53881573171253),(1545,15121510078609214046209153087049875460),(1546,855785096552529943),(1547,7181320242),(1548,21103076649220553042591711637287256068),(1549,172881887604689214683500412041150859362308),(1550,1008921229187940551),(1551,571989592027619350),(1552,3579078224600491270169),(1553,855785096552530073),(1554,628943666177924526870420431049),(1555,50583239802947),(1557,436900847008981065),(1558,120960574849177),(1559,15973843025),(1560,53882177216562),(1561,58829979541554),(1562,122060287697049),(1563,122060086370457),(1564,14955518880508028857597636092471934980),(1565,873801144128135220),(1566,307042076882410848209233641476),(1567,14647124667723489001476),(1568,436899197338927177),(1569,53332421550153),(1571,14351949740946371952644),(1572,414381199201837081),(1573,436899197338689561),(1575,118780540864369113610452996),(1576,129208187412678),(1577,900818887225417780),(1578,1071983720075387046),(1581,382838407678042141),(1583,414377899861647385),(1584,53881774465043),(1586,69825498677327),(1587,50583239565331),(1588,132043682994921191422674445203847115751428),(1589,68726724976693),(1590,46734747705364),(1591,1144020970262388862),(1592,8670983144969795371167),(1593,14499523693536048365572),(1594,99517749035156),(1595,8634085102639039438944),(1596,104465887019161),(1597,130857387704521),(1598,12212095882857438904326),(1599,56630553681956),(1600,46734143701000),(1601,128654940856372),(1602,1801489334609272867),(1604,119860459299015),(1605,117110270533727),(1606,884741),(1608,9150639029325103300719),(1609,680074332206211080),(1610,5608490272739909836808),(1611,8080633278769701159069),(1612,1947341606001797778061369811271684),(1613,71939794188730202729169068),(1614,927840490963058740),(1615,71335294344902343740719266),(1616,8389042221),(1617,8389091373),(1618,21104029974474776713742284939205853188),(1621,562984042241605677),(1622,6510313489),(1623,14832083052),(1624,855785096552505507),(1626,15772082339),(1627,128106796474565),(1628,102816686727321),(1630,128658296373316),(1631,13624737989),(1632,990910679573160136),(1634,68725181472797),(1635,68725986779165),(1636,200569863221943472370722406404),(1637,1013430876934578336),(1638,38387416644891793995292722),(1639,1342130966160039973),(1640,8781708652003919814830),(1641,423388948615307290),(1642,1013430876934611104),(1643,13422329873),(1644,481941791085076530),(1646,1058473471284887718),(1647,69825901322319),(1648,12550856857),(1649,927841590474686518),(1650,270246767524782099),(1651,252231819058339862),(1652,123709890928812),(1653,8302025742198999892116),(1654,562982392772861972),(1655,17115392637104586048578121610167451652),(1656,123709823819972),(1657,1927017100693637863179502787624964),(1658,1468216364308684869),(1659,5503361059),(1661,17114652847),(1662,486421748863377444),(1663,1022438076189417580),(1664,1342104577746755623),(1665,855786745484386458),(1667,138554371817629),(1668,7859159753297432559769),(1669,123709823819924),(1670,1393928620086824383383787193400215114419847172),(1671,8634085149369223168093),(1672,68725986992188),(1673,1724175665335251888982071854546948),(1674,123708347179161),(1675,140203505017022),(1676,1071984270166999215),(1677,122604069806135),(1678,50583642480660),(1679,4464494904794943995929),(1680,819742003801809045),(1681,1044962122311262374),(1682,123707810316441),(1683,855786745685754026),(1684,17114603679),(1685,15503630499),(1686,77077839544019370745839802),(1687,188185324230183448801647394820),(1688,1013431976714739913),(1689,53881573171235),(1691,12175256455500821782597),(1692,1067454278904684692),(1693,59928887050277),(1695,140202833805499),(1696,130306423758996),(1697,954870333856481429),(1698,306275564543836180),(1699,990910679572979865),(1700,15168135349),(1701,130307363242181),(1702,124808261599429),(1705,103915929772194),(1706,1765455589385273416),(1707,117111143178393),(1710,1040440927007817886),(1711,8389402701),(1712,127007486189734),(1713,463901551501918253),(1714,2089298664070889265111775794298884),(1715,269893900405549592242462785540),(1716,8265096208206829166646),(1717,13691756731),(1718,170156637581812646928428209682656945815556),(1719,4686035994707587719221),(1720,846777897163571363),(1721,1067482319404376277),(1722,71939757254709658328064167),(1724,999917877552496793),(1725,13691756725),(1726,1040432681274720406),(1728,17114710175),(1729,15839584464),(1731,130857387499686),(1732,127008827957394),(1733,995412076083191954),(1734,8264992624868060283032),(1735,8523395661787611512982),(1736,127006345191605),(1738,188182603630512922330168164356),(1739,1076489519061254295),(1740,127006949236919),(1741,113262516953269),(1742,1144027566728003710),(1743,1008894837821472917),(1744,127008828219543),(1745,1040456322788171959),(1746,103366643867802),(1747,127005875388566),(1748,100617260679327),(1749,127006948999314),(1750,855785096552505494),(1751,122608030015637),(1753,104465886920857),(1755,122059079491731),(1756,846777897163530388),(1757,120960574726297),(1758,127006949154995),(1759,1148547113166889161),(1760,1022418282630906004),(1762,70126036389318246668984456),(1764,101167352111264),(1765,1144038015376932990),(1766,103366241058964),(1767,1135019818724311220),(1769,20771398409923192490702219710784651268),(1771,7181205540),(1774,15503605923),(1776,140203571937487),(1778,959370086871089305),(1779,8264952061681531093051),(1780,112162736890010),(1781,128108004450501),(1782,846777347407757476),(1783,60480321019942),(1785,562984042241630250),(1786,846777897163571373),(1787,1062978719843868847),(1789,7822239241349198676025),(1790,9371765743541136859193),(1792,101166210940965),(1793,68010268667058955740266654),(1794,1139511873076895892),(1795,9371999958215321878590),(1796,9297996782744386895935),(1797,846776247694598292),(1798,7379517383580169338937),(1799,9298212981914779746415),(1800,914291204744372322),(1801,8486340043501166444638),(1802,74960263815616336570581018),(1804,68726657867829),(1806,990909029164687507),(1807,1071983720075411639),(1808,129756332286127),(1809,9150422829055064604764),(1810,819738703185780789),(1811,113262516879511),(1812,8634112156673470488634),(1813,15234269220),(1814,7600887321317233541270),(1815,1062978719843958959),(1817,1116992771199557683),(1819,123158054535323),(1820,15033155601),(1821,382851052867067929),(1822,140203504943294),(1823,737844302162181460226912567322),(1824,10404369016175146000402),(1825,103366375415972),(1826,873802793596764306),(1828,837767947787419803),(1830,9298167936026860560442),(1831,846776247694688277),(1834,8523251547150365376687),(1835,123709085376693),(1836,21103583714416332946942206356913963012),(1837,110514274582674),(1839,117110539198617),(1840,123709958095049),(1841,1040455773703495846),(1842,104465887043750),(1843,1468225710895726663),(1846,68726054101069),(1850,6913015815),(1853,53882311516228),(1854,436899746759024669),(1855,680074332206211092),(1856,101553347930353202100764704),(1859,8670983147167812116655),(1865,1747441190875791432),(1874,14832083051),(1881,123707676098713),(1882,6789149491436626550857),(1883,15101034649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456874 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3204dc67f0ea9 0x5ec170400d9516 0xc4421b40bf82f2 0x1d9c1758b8682f3) (w 0x15c408859e83cb 0x91e101822283df 0x10de3a682bf0fdd 0x85a227c7330a11)) (q (w 0x23a20efc28303be 0x1942236c8ff062a 0x126e31689cf0cee 0xdd41658295126d) (w 0x3fc01e459d86b6 0x197e2f5876e8b3f 0x104233fc065192d 0x1892208c64308fe))) (q (q (w 0x112c2b546978382 0x17ac0d281a10af2 0x1c2c1df87708ad7 0x1c2c2b5805e877f) (w 0x17ac32f85ef0ee6 0x1dcc3858e2680bf 0x112e32f844b0bde 0x17a2b5cd0f12ed)) (q (w 0x17e00685eb0896 0xb9a225c3291135 0x4d22f7c32903e2 0x1de209ac19b034a) (w 0x1344696476d875e 0x1f2631689088ef3 0x1aa3e5c4931cf5 0xecc551417582ea)))) (q (q (q (w 0x16ac5bc47ef8762 0x253c3748954900f 0x250437489469023 0x20665ec8910902b) (w 0x17a1ddc3bb1251 0xffc457481b8d16 0x25541ff8946903b 0x209e1448216903f)) (q (w 0x34e416f80b901d9 0x206c39f482d84d2 0x5cc076473f8666 0x9a456c40b7816e) (w 0x75c6a981f707a6 0xcd2076c22b045a 0x215c36043358a9e 0x79c173454f9c5e))) (q (q (w 0x1cb45c884ee8d83 0x20ce54487349037 0x37ba41ac0a51c7d 0x28da428c6ed03fa) (w 0x9ac02c48538662 0x215e1f3886a80b3 0x3922435c2a71875 0x121c69b4879832e)) (q (w 0x224e2f08dca890f 0x2eba44dc31b1c09 0x85410948bb8c8a 0x85615287908427) (w 0x2bb23c8c3211b91 0xa5459348c78c82 0x267e37187289273 0x19aa4d0c2a71745))))) (q (q (q (q (w 0xa9c17f466b95ce 0x26d61d283ca85ff 0x306a347c0250d1d 0x1b7468649d38dde) (w 0x287e36e8ca493ff 0x1b0c6fb849f1911 0x1eac33e883b050a 0xe2455a8a589077)) (q (w 0x1dbc2fa883a8713 0x197c31e8d171492 0xde410a465f8e1a 0xde63788668842b) (w 0x142221bc025086d 0x164c284466981a6 0x13a452a470d81a6 0x28de633849a9077))) (q (q (w 0x4400a8013105d 0x1cac5b88724905f 0xccc076832494ab 0xcce1938dac81db) (w 0x1d941c786e71709 0x6c43024a618ed2 0xc0e156830294d3 0x1cb2557cd0304a1)) (q (w 0xa7c3c14abb89d2 0x2b661d18c14853f 0xf441e5817b0389 0x1056254841495d3) (w 0x2b12537c10514dd 0x2a7a562c2ad076a 0x15ca1f4c45907d2 0x15aa575c5791646)))) (q (q (q (w 0x2bb63a7874d0d8e 0x242a585c10b15cd 0x18741ab4b0f8d8e 0x2c6e63f89708c3b) (w 0x1a6258ec2090455 0x248c47c8b23861e 0x243c4918293121e 0x228446a8788964f)) (q (w 0x20444a64b4790ca 0x2ba61d58ae89023 0x8b210fc293043d 0x9a40fb4b518096) (w 0x3b419a804a96c7 0x205449f40ed8d16 0x13342648672866b 0x19e44e18672902b))) (q (q (w 0x18fc320887296df 0x54009887296e3 0xfc020867896f3 0x1eac4e28674807f) (w 0x1b6c35e4b9796de 0xa1c33a4b9d848a 0x2abc1ac42838506 0x133c2698672850f)) (q (w 0x846108801286b3 0x22c04282b5050d 0x20541f58b6e955f 0x2e8e3888d18902b) (w 0x2e9e65f8d4b0d85 0x33fa5d7c3db0ca1 0x1b143444beb9d4a 0x2fc631f873897df)))))) (q (q (q (q (q (w 0x301e4ba86c712f5 0x24b25afc1bb16bd 0x8641364c0f9bce 0x39c17342198792) (w 0x30560fa822c84db 0xfba60dce41067d 0x12343014c298842 0xcc453b448d8926)) (q (w 0x13241f58aea8927 0x38945e988e494ef 0x1ee104807a95d7 0x19f25e9ca4f12e1) (w 0x30ee3d58b97196e 0x311619380491639 0x15e2626c5eb167d 0x213c1e74a7794ee))) (q (q (w 0x2b3e567822698af 0xe32447c687111d 0x35ac6bd826b02f6 0x32720bdc3cb07a2) (w 0x17ac3bb438d93f2 0x31761ff894298b3 0x318e32082071a45 0x94263fc2370d45)) (q (w 0x75c10b4c8784c2 0x445bc4c8f90a6 0x68453b89f696f3 0x31645bc8773034a) (w 0xecc71e49f78bd6 0x27dc2f58c5916f2 0x31343bc876e93ef 0x1dba2f5c5eb13ee)))) (q (q (q (w 0x4c41847798e32 0x38fa418c0150022 0x1d0c1c649f78286 0x1b6c392438d95ce) (w 0x313662e895094ef 0x243262cc48718fd 0x23f262ec93319da 0x241263fc91318d6)) (q (w 0x387a64bc92b18d6 0x38ac2a74ca58e6e 0x30fc64c4ca783ce 0xafc1b487350f2a) (w 0x18bc55889a90f96 0x32a659b81e905ae 0xc5414c80c50599 0x35ec6dc806a9967))) (q (q (w 0x11640df84a1196f 0xcc4024879f08b6 0x8ac3d583c88f3f 0x85a65dc08f0116) (w 0x32ec11583c90602 0x109427084569977 0x330e105822a88af 0x11642508d7b0791)) (q (w 0x6ec042842108b6 0x8a429f80fd034a 0x3f634383310092 0x39c26383e91489) (w 0x2b9c212879f08b6 0x1243438cc301fa 0x32ea07ec53f0662 0x8a605a84051af6))))) (q (q (q (q (w 0x29c40098423153d 0x11621f4c01b03e2 0xfa405a8229083e 0xcc402480e70242) (w 0x21ca07ec0fd0a7e 0x7c407f841f0a46 0x3f429f879f10a6 0xd3403540fd8206)) (q (w 0x3f634680fc8243 0x4a114c4ab0b81 0x14a2123c1f1048e 0x36c1238e5b01fa) (w 0x6ec02483310266 0x2fea1f4c0fd0926 0xfa602483e90d1a 0x10161f480fd14bd))) (q (q (w 0x91c295841f0479 0x36c0dd83e9080a 0xcc402481330926 0x323c11540fd81fa) (w 0xfba099c3310092 0x14fc07e423d8e6e 0x1c14254872681fb 0x7da123c4e908ae)) (q (w 0xcc44cd8853040e 0x4d21f4c04901fa 0x98413382190a7e 0x1d0c0dd83e904d2) (w 0xcc4661899b10a6 0x18ec39a41358092 0x98614989cc8433 0x257c4b4857d12a5)))) (q (q (q (w 0x160c53443e995ca 0x106420d8986880b 0x116610689e288af 0x2512263cdf500d5) (w 0x225c285863b87fe 0x257c363895a8f3f 0x297e5ef897e930f 0x1d32534cbf51245)) (q (w 0x35a44914a718d8a 0x29e05382d2953f 0x35416086850e69 0x2b243c387ad014e) (w 0x141c12f816b092a 0x29e2788b3b0e96 0xb0646485eb11c1 0x24644ad86fd15a5))) (q (q (w 0x13dc6774ad38bd6 0x1cd40bc82f109f2 0xc541654ae58526 0x33c2844bdf8e66) (w 0x148c0d38b6e97eb 0x19cc6db8b70991f 0x3fc108803c96e3 0x16444bf403d8206)) (q (w 0x31946e94cbb92aa 0xe6c3f98abd0e9e 0x7457987691776 0x5440487ed0062) (w 0x336e2fc80110026 0x1b9c676c6830cf5 0x1d0c43985c90eca 0x4400980150082))))))) (q (q (q (q (q (q (w 0xb1c6e68c9c99df 0xd6c061850303ce 0xffc3a785070a1a 0x4c00a801d15e6) (w 0x205a579c5f90022 0x331c4068c9d01d6 0x269c2e485cb1786 0x21dc3bd898513fe)) (q (w 0x20c412f86d119de 0x2ac43a5874f18ca 0x2bcc40487ed0062 0x2eec00980150022) (w 0x33be677887681d7 0x1dec6774cf98de6 0x273c59b86f699df 0x20a4369874d04b6))) (q (q (w 0x165c4c2807d134e 0xc45dd80eb0b2a 0x33bc67c88090fda 0x3ae00980150022) (w 0x1da4677c5c910e5 0x33e600a80130022 0x27f25b9cb730cf1 0x4c008803b0d16)) (q (w 0x2bda345c743002a 0x2dd24fec4f10b0e 0x2dd600a80110026 0x2e22229c68308a5) (w 0x1a3422d4b898d1a 0xec29b845b89da 0x4c00a80110082 0x4c008887299ff)))) (q (q (q (w 0x340e51a8b7890e7 0x2de413486110e59 0x2dcc113832903ee 0x2b9c3a186831336) (w 0x5400880410076 0x2bec50041f78026 0x38ec64e838d0bfa 0x2fe400e83ff09e2)) (q (w 0x2dd429d852f0c26 0x20bc00a80130022 0x1764465876119fe 0x20c21c6c01510e6) (w 0x1dbc14d86fd13be 0x338c00e881709e2 0xadc5028b3f1196 0xe346ce88930bd6))) (q (q (w 0x1d0c00881f710ee 0x7de57380150026 0x2e9430186c5185d 0x1bf42de8aa70b02) (w 0xe362f588cb096a 0x181412f81af13fd 0x2a9c2c08ba50e9e 0xe344188851142a)) (q (w 0x4c00887ed0062 0x1d0c15b8ce3002a 0x12d45bc85c915ce 0x6be2f588cb03ee) (w 0x6bc1c6cc430039 0x12d400a80130022 0x6be2f588cb03ee 0x6bc5fc8a7b0719))))) (q (q (q (q (w 0x54008804115ce 0x232c0fb84b50026 0x2b4400e41af8bd6 0x2b9c08689db0b92) (w 0x4c00a80110082 0x6b42f588cb096a 0x2b9c3a182b703ee 0x124a086c1af105e)) (q (w 0x2cea15bcae70a7e 0x32744218aa7025a 0x2fe44ed801d1896 0x540088041056e) (w 0x232c0fb84b50026 0x6bc4178ae70bd6 0x1c0c52a410d821a 0x43443b89eb0d06))) (q (q (w 0x4c00a80110082 0x143a086c74303ee 0x2854553812d8b02 0x337c615899d1592) (w 0x19ac2988877105e 0x312c202801d0a56 0x20243f6803115ce 0x4c00a80110082)) (q (w 0x172c3b2827f0dce 0x7614982711416 0x6be63288d30c09 0xade2e585811786) (w 0xadc43783750795 0x205c00e8bf90662 0x338c14982711686 0x1d941c7827f1c8a)))) (q (q (q (w 0x154c2e58a0b0bee 0x5400980110062 0x7dc25a810d1b3a 0xade1c78cf8803b) (w 0x2b443b865d0e69 0x1b9c2e48c0d0cd6 0xc43b387691452 0x5400980111012)) (q (w 0x367414982f105e6 0x36745dd810d071e 0xf2c0fb84b5021a 0xbce5fc8331193a) (w 0x4c00882b71c89 0xade0868d9d002a 0xcc41ad8e010591 0xec3a18bf905e6))) (q (q (w 0xa4c0088013002a 0xbce64e82b719c6 0xb241b3802f1591 0x89c5e1899d03ce) (w 0x21dc0068aa70de6 0xc43a184531516 0x104404803b0fda 0x4c00e880d0a7a)) (q (w 0xa4c5de80150022 0x4346ce82b719c6 0x760fb84b50d16 0x20c43748ced10ed) (w 0x1043a186e7003a 0x367400980150022 0x340c6ce401d821a 0x3274179801d021a)))))) (q (q (q (q (q (w 0xc637386be803b 0x7418882b710fd 0x540098011193a 0x2bca00ec68b1546) (w 0x2a9c0fb84b51cbe 0x7407e882f1086 0x205c075898e8083 0x338c07e882f0082)) (q (w 0x744218aa7056e 0x367400880150026 0x1060fb84b5021a 0x2034335800d0455) (w 0x2d0c3738a0b0b92 0xec3a1898f072a 0x7415b8ce30652 0x367400880150026))) (q (q (w 0x1a2c0fb84b5021a 0x2fdc0e285fe801b 0xca43b48cdb071e 0x210c55382b719c6) (w 0x7dc25a810d1b3a 0xae4435836f0082 0x4400e800d102e 0x4467780150026)) (q (w 0x141a006c0150026 0x97c28e4011891a 0x4e16682c902d6 0x166400ac6cd0e95) (w 0xee1b3874c803b 0x18c34540418d9e 0x3ae254851280c7 0x1da2086c33107a1)))) (q (q (q (w 0x22120fbc76504fe 0xade01a80370226 0xb262fa85f30019 0xbce2a6804908b5) (w 0x308a1c6ca09183d 0x223c006431f863e 0x116e31e8cdc88a7 0x2722212c42517cd)) (q (w 0x48c2658e631aea 0x48e31e870516ce 0x124e38387050019 0x12d6106868308b5) (w 0xf3a265cc711911 0x93c287cd6b074e 0x18f4461424f8116 0x6e4103824e8a3b))) (q (q (w 0x1b6c4e5863d0cea 0x1c94550851d001a 0x1a0c37d872b09ce 0x1b0c2658c508373) (w 0x6e436d86fb0c7a 0x1cac273851d001a 0x1a0c37d87251396 0x1c9c24c86ba8373)) (q (w 0x93e37d863d0db2 0x19cc2618c7b09dd 0x6e437d863d0e4e 0x132e3418499849e) (w 0x15da28ec74b12fd 0x2e944b0851d0af6 0x31ec260451d92fe 0x2e944b0814d0a3a))))) (q (q (q (q (w 0x2a84362896b0c7a 0x1bec39586d712fe 0x147626581b90d06 0x19fc0db8c011875) (w 0x32ec2fe83290796 0x1d2c4b0891106b6 0x24dc5d28c6b0e9a 0x1b64550897f0a3a)) (q (w 0x25ac26586c50dae 0x18f437d84b50372 0x112c37d8cd08373 0x18f43418ba31a82) (w 0x14762038b508997 0x108461486a90ce5 0xfc28e822d0096 0x39c070863d0652))) (q (q (w 0x132e26582d90552 0x17ce1e9819b02f5 0x21e04480870019 0x12c61485f31029) (w 0x32dc03580e7182a 0x1cdc01f83291af6 0x132c68382ab0552 0x2d42044ca150d06)) (q (w 0x30a428d80e705b2 0xca4044849f0956 0xaac1548737007e 0xb6428e40898d06) (w 0x12a46838cb701ce 0xfc2658a150112 0x1cdc15482ab0d06 0x35ec263403f8652)))) (q (q (q (w 0x2fc2044c32917ee 0x21404344c7807e 0x3642043c4c7010b 0x1a0c11244c79b36) (w 0x38746ee80868997 0xfc04484a90956 0x21e0d48a8e807f 0x14b429384270aa1)) (q (w 0x23ec18989248953 0x1ac2558a588a3b 0x29f416f80df04d2 0x37e1c183290556) (w 0x362c65b817d07a5 0xfc1948a590956 0x170206fc0df0706 0x5f404e42df9d6e))) (q (q (w 0xe0c1948a530bfa 0xe9c00640df81be 0x1846388800c8be7 0x257a309c3a706a1) (w 0x10b41f7466b8e9a 0xe9c0a78a268cff 0x36ac217800d06de 0x1aa61ac8b6e8d17)) (q (w 0x3a607485b70a2d 0x1b362948c8f0a49 0x18fc21685250bbe 0x101e20384548d9f) (w 0x1c461d983b10019 0x24b231bc6371861 0x1d9a3a1c91b1686 0x1e4a37ac6f5072e)))))))) (q (q (q (q (q (q (q (w 0x1b4c6b6424d849a 0xbc3a6874f0ef6 0x2fe05f81c48f27 0x2c8a0e2c9b70109) (w 0x35ac1a947ed8526 0x203667b87829013 0x145a40bc9811af9 0x218a417c0e50306)) (q (w 0x6a40064831876a 0x1c3e3878b8090a3 0x269a431c2a706ad 0x321fbc77f07ee) (w 0x362435c6ff0e02 0x36608e811f0146 0x132c0258d5316bd 0x1a0c190822b075a))) (q (q (w 0x19d4249801b041a 0x83431f86790842 0x28fc6c8486f8d06 0x18fc437831d054a) (w 0x28fa437c20d0d06 0x1a0c5bf8d7d1b42 0x21de1908873841a 0x212437c86f18de)) (q (w 0x179c00642b5856a 0x327c1f380848bcf 0x179a43fc2a70556 0xaac04245e58bca) (w 0x8a43ab42ab8552 0xe0c3af42298eb2 0xaa6154887e8bcf 0x1d5243fc5e51501)))) (q (q (q (w 0xe141e948d38dc2 0x26de53687289303 0xf424c0c9811569 0x2a8437249c98762) (w 0x2ba24edc4ab04d2 0xa2c39249df8116 0xd4c0f0825093d7 0xf3a0f0c1771446)) (q (w 0x30404249ff8766 0x205631f88148183 0x2826046808b0e35 0x2a5c2da809b1769) (w 0x289e1ff893e8137 0x136a1ddc3bb12a9 0x136e03480650b82 0x17064ac84f11299))) (q (q (w 0x2602536c5b913f5 0x18b460846198c32 0x29ee31a8c109303 0x3253ec5e10edd) (w 0x10b444f43bd877a 0x18fc3208084951f 0xf2c0cd884e952f 0x2cdc4bc484f87a6)) (q (w 0x19ee249867a9547 0x1df639b877d152d 0x2a5e4b18c7712d5 0x1b321c0c3810791) (w 0x3fc6c446cd885a 0x1dc03c86f681ff 0x1e2609e8788954f 0x1d5a071c0e31135))))) (q (q (q (q (w 0x194206fc38301be 0x2b46397874b09fe 0xad2573c53714c9 0x14dc21842b38566) (w 0x21215ac5270a5a 0x32ec4b5414b8296 0x2d04451808495d3 0xe06194838095e7)) (q (w 0x23b44778b3b11f1 0x5e00b815895f7 0x21200cc01902b1 0xac404240a18142) (w 0x2e605c808482b3 0x2120aac1550109 0x37404240db81b6 0x426084808481bb))) (q (q (w 0x2120a7c14f0109 0x38404241498292 0x3861578158810b 0x20c20acc2a5063d) (w 0x53c55742b1855a 0xabe1578a6e863f 0x2b3a08bcb05022d 0xc4457248318c5a)) (q (w 0x2abe29d8c3494df 0x3852567c1bd0c49 0x2d2572c18f032a 0xfda591c63f0c82) (w 0x1e04329865103d2 0x2d063e8820087ef 0x2d4639787330875 0x1882053c0a7112d)))) (q (q (q (w 0x62430246218ba2 0x6240d94b738ba2 0x2dd60178e588367 0x2fd25bcc0c30181) (w 0xa340064b7f8b36 0x70426986b5079e 0x294c54a8b818d2e 0x2e2439686d70dc6)) (q (w 0x188a54ac4ed0d1a 0xebc08a4bb58a5e 0x28040cc8d8c822b 0x4561d78a51022a) (w 0xe2c557820917d9 0x2fc6388877297db 0x2fe60e1832307a1 0x2d460f48b5119ed))) (q (q (w 0x1ce260ac1c11611 0x19341a44c298556 0x23fc07e88e88693 0x2c1449983110626) (w 0x30be0e1810c8c9b 0x27c2618c6830e49 0xa4c1384c3b8de6 0x6240da4c6f8622)) (q (w 0x11140688044836b 0x2b2424b84910a1a 0x7ac0f48c470f16 0xffc39786551552) (w 0x31de66f879298e3 0x216e52b86f310b5 0x179252bc4a7081d 0x27fa55fcabf0696)))))) (q (q (q (q (q (w 0x10bc29249ff837a 0x67c00c4c898a5e 0x67c00b40198176 0xe8c51089910032) (w 0x3ba00bc2150636 0x1b1c47a40198e06 0x3be1528e2c8177 0x8561d583ad0019)) (q (w 0x253a64ec6c71281 0x2dd44b64cd18d8e 0x336e36386d311aa 0x259266ec54d1995) (w 0x1b4c5a34ce38d8e 0x10b40704ced8d8e 0x33be08288171afa 0xf267cc4930e4d))) (q (q (w 0x13ba01ec42d085e 0x3fc3544cff8946 0x3fe29485250206 0x132a677c32719dd) (w 0xa7410c4d0383e2 0x42c10881088433 0x1c92682c42d085e 0x161c0534d0d8926)) (q (w 0x345e363896c814f 0x1c6e3928b910e35 0x34662f685e90019 0x22422581810b8d) (w 0x14bc4fe8cd09a47 0x1d1c4c38b9519c6 0x219428889309a5b 0x1b1c36888a111aa)))) (q (q (q (w 0x280c5ca898690cb 0x1b9c6d486711407 0x124c085870314be 0x10b45014d358e8e) (w 0x1b9c69a810b01c2 0x1d1c3818a5f0926 0x19c45a4830a9407 0x297c249810b0dce)) (q (w 0x10b407087470e06 0x280c67185e30a5a 0x369a338c4930216 0x33b2501c671194a) (w 0x18fc0484b4983ee 0x19c44638a030212 0x177c2f1800c8123 0xc0431f867c8ce3))) (q (q (w 0x242463c8c70212 0x42c6d34a039b32 0x3296048842d01c2 0x84c18586831a09) (w 0x24421680e1194a 0x13242b840919406 0x2eec5a444c9899e 0x228463e4a038da2)) (q (w 0xf8425c869308d6 0x1d3c0b085630ac2 0x26421f0c04d0b1a 0x1a0c686456182a6) (w 0x325a4c6c50d27 0x32963938c7d89ca 0x280a682c5cb1685 0x172c2c087f318ca))))) (q (q (q (q (w 0x34363628c309407 0x34d60de84eb0a1d 0x1b144c788670e5a 0x1a0c0488a690dce) (w 0x34343818a5f1692 0x2f0c5874d378e8e 0xe3c1cd856119da 0x1d943b388670b9e)) (q (w 0x1d1c5018987131e 0x24453481850da2 0x1c0c52f86e71692 0x34dc67187471a1a) (w 0x15862f2876e8123 0x2c14603476f96d2 0x2cc45a780629407 0x2d262738de080c7))) (q (q (w 0x1d1c686c9fd130d 0x14ec3114d37993a 0x26c669b89b11a73 0x219c5fc898f14d1) (w 0x1c9422886e7051a 0x17c4d880690e36 0x29fc69b85eb14be 0x1cec04886c50e8e)) (q (w 0x28cc39249b18386 0x1d1c2f5805f14be 0x172439d80910d8a 0x12e41f08cec94ff) (w 0x7dc669855f031a 0x161c36887650ed2 0x153455f8a5f09e2 0x29fc4c38d3709da)))) (q (q (q (w 0x26c42e486c50e8e 0x1724577810c87c3 0x26c63a38a5f0386 0x26c42f283b10219) (w 0x2bf475b49b18386 0x33444d8851f0af6 0x17f458743e187c2 0x29a463b8a6f06b6)) (q (w 0x25b44c382150baa 0x17c27388a111aa 0x1b9c39287290d8e 0x1b143b487671452) (w 0x1cec0488a8913d2 0x1d1c52f83e10176 0x5b42b749b1871e 0x20f41658ccd04ba))) (q (q (w 0x219c1ca8d6f0e9e 0x27a436884eb1ad6 0x347c3a38a5f0bf2 0xf8405d835b0526) (w 0x15bc59c86248adf 0xc341908b0f14d2 0xf3c1e88a0106b6 0x33b24d8c7471362)) (q (w 0x29a4587839b06d2 0xd6c1e583210652 0x34b430f857b0e9e 0x32742e985d50ece) (w 0x17c3468765130e 0x1b14394872d0dce 0x297c39d80910da2 0x24468b4a6f8e8e))))))) (q (q (q (q (q (q (w 0x2afe2c68bc094ff 0x29a443383211589 0x27a43c9839d0732 0x2bf63a38a5f14fe) (w 0x79c190883d14d1 0x1b144f582270456 0x1e4c57e802c8457 0x27a4115805f130e)) (q (w 0x29fc42d8e750e76 0x244544874714be 0xc846378a688457 0xd6c1b483cb19b6) (w 0x216c36388d50456 0x12c0068b0f1cea 0x13ac27684e70802 0x24454489e914de))) (q (q (w 0x1d1c52f83e114fe 0x31da115c9b1037a 0x17541d2834d038e 0x261c035800d0f56) (w 0x1ca402f84eb09ce 0x2c1c37388d50e4a 0x12c73a87670ed2 0x2a244f486c50866)) (q (w 0xf8439d8a7f0122 0xd361c7874714be 0x32721f0c4ed1789 0x70411583e1069a) (w 0x8ae36289b1037a 0x33421a6c05f0e45 0x1d3c59d857b176a 0x340de89ff06b6)))) (q (q (q (w 0x17ac3bb89871692 0x8ae36287470456 0xc34190856f14d1 0x10041e783d1161e) (w 0x1b1439484eb0c2a 0x1da41c787650dce 0x17243a385e114be 0xd2c164422b8456)) (q (w 0x181c1e7434b8d8a 0x1314388874f06b6 0x16042e4834b09ae 0x338c3a385eb130e) (w 0x2d3c5f8456f8456 0x18222b7c56f0c0f 0x3a023bbc7f31992 0x2dd44ce85971002))) (q (q (w 0x1dec09b87770ba2 0x165c0b3874e8eef 0x23543bb818916ea 0x27a436886c70da6) (w 0x297c53f81370866 0x8ac67187470ade 0x29fc0488a891cea 0x30d45fd800c8adf)) (q (w 0x1246228b0d0376 0x2f8430147778a7e 0x297c33085eb097e 0x1d1c61d841b09b2) (w 0x338c53f80911512 0x2cfc2fe81c689b3 0x180c0d684d70696 0x2f843a7835b0c0a))))) (q (q (q (q (w 0x71e1158ce30bd6 0x29a418981fd1805 0x1c243ba838f075e 0x219c6638bf1168e) (w 0x71c2e485cd167e 0x1b4c36885eb130e 0x338c3a386c709b2 0x8ac2b78c9d14fe)) (q (w 0x10e451687bc8697 0x173673a86610ece 0x135c2e686e70e4d 0x331c3a7860b02d6) (w 0x336c02f85970362 0x1b142e585d1130e 0x2a2473a873b13d2 0x1b1c26c88d50122))) (q (q (w 0x32741a58a5f0ef6 0x15bc3a3822b19c6 0x135c1a641b194fe 0x624310860917c2) (w 0x1d943f986e719b6 0x13641a58a5f0362 0x1cec4f486c50d8e 0x8ac6718c9d1cea)) (q (w 0x2a2453f856f0e8e 0xab463c41b18122 0x2eec1c7886514d2 0x1d1c1158ce30ed2) (w 0x27a466d81b10176 0x297c0488a891cea 0x1d1c1158ce30fe6 0x2a2452f8c3b14fe)))) (q (q (q (w 0x15bc3a38c9d0122 0x1b1c0e3434b94fe 0x14d429241c78696 0x2ec2f58d3719a2) (w 0x397c4e88cd08697 0x1ef458787c5178e 0x23545e18cc7117e 0x1b1c3698ced10ca)) (q (w 0x297c3bd85d10ece 0x198420b841b0696 0x327473a86d10cc6 0x15bc3a3822b19c6) (w 0x2ec0488a8914fe 0xd2e0e385c90362 0x5ac72f8b6119a1 0x331c3a78b0f10ce))) (q (q (w 0x174467685971786 0x32743688a5f0ef6 0x15bc3a3822b19c6 0x12fc0d880bb14fe) (w 0x1c4205dc1c70696 0x1b9c05d8775169e 0x2ee0e385c90696 0x1d1c05d8063180d)) (q (w 0x152c50c80ec80c7 0x1cfc4c385cb19c6 0x301c048806314be 0x3432031c7470176) (w 0x301c66880910e7e 0x301a076c7470176 0x6c63a380bb1626 0x3b60d880ed1939)))))) (q (q (q (q (q (w 0x1d1c05d8325180d 0x2ec60380ed0a66 0x2be429240ed8e8e 0x199c13e86608363) (w 0x8ae2f188e2838f 0x1dca13ec41f080d 0xe8c1814325877a 0xd2e31f81088607)) (q (w 0xd3647780d11291 0x321dec29317a1 0xa347134407837a 0x14ce1578bec89b3) (w 0xc9205cc0b90e71 0x1441a43258bca 0x6e44b9454b81ae 0x173667d82c88adf))) (q (q (w 0x1462310c1090a51 0x214170473f94ae 0x1dd634489728ee7 0x1ce2287c1bd0a1d) (w 0x132429647938566 0x22dc1828d19042a 0x5fc03544c98642 0x37428c417f84ce)) (q (w 0x59c0b5811e84cf 0x20f61068224906b 0x6aa432c6331a65 0x1a0c02f41ab8c02) (w 0x1146228800c8c03 0x3882433c8a30109 0x70c75983d100b2 0xf761ed83dc9147)))) (q (q (q (w 0x21d441c86311019 0x24e2406c2950e6a 0x1ee43eb814303a6 0x1bc036804d101a) (w 0x203614a873518d6 0x2034065864b059d 0xd842c38c6b0e6a 0xc4445c480d852a)) (q (w 0x203428082cb1462 0xd8414a8d1f1162 0x161c4648591119a 0x22fe58288d8901b) (w 0x2fe2406cb25101a 0xc5445c88b1075e 0x14c466b43af8622 0x15ec28b851b07e2))) (q (q (w 0x203446283610e9e 0x21ac38a856091b3 0x81411247159a52 0x376208860101ba) (w 0x156c61f87d71c7d 0x15ec39a80dd1192 0x26a436280ed0c96 0x21d441c8c6b0e9e)) (q (w 0xc3439d880d118a 0x13c16781e903ce 0xc5445883111172 0xa5446c80c30596) (w 0x50a06ec8bf06c2 0x1c4c388480d80ee 0x3b4389c6fd0ee2 0x72c49c48d998d6))))) (q (q (q (q (w 0x1e22471c55b187e 0x37cc53382330276 0x2c1443488a501ba 0xf2c6e7817a8277) (w 0x14bc0d88a048467 0x34a400641b18bc2 0x261e6678df28f13 0x31ac14a88e31a75)) (q (w 0x74a471c3610e9e 0x6346f98a67101a 0x140406587350286 0xd843a78c6b052a) (w 0x152c71f85870d5a 0x1e643dd87ad0fb2 0xa546508cf70f0e 0x31ac24b802301ba))) (q (q (w 0xb3c1b0874f02da 0x31ac076869106c2 0x1a1444541d3852a 0x74c18a80c5114a) (w 0xdec58280dd0e6a 0x5b463584970046 0xa541b082cf0e9e 0x1eb4650878683a7)) (q (w 0x1d3c635849701ba 0x42445b480d86c2 0x10445f2887b001a 0x156c0a1895d030a) (w 0x1e1c3dd857b0272 0x154c6858bfc90f7 0x21ec71f80071872 0x248465087990fb2)))) (q (q (q (w 0x35c18a830f12a2 0x74c28080a9101a 0x2c1406e80ed0d22 0x1b14061802306f6) (w 0x5b42bd8c6b092e 0xa541b082cf0e9e 0x246c6178e2481af 0x164066416d8622)) (q (w 0x139c5c8872b1736 0x340258b1c819b 0xf4411981bd07c2 0x33475941d3842a) (w 0x1bfc07642338386 0x139c63586c50e46 0x17c4d580ec859f 0x30642ac405f8d8a))) (q (q (w 0x347c5db88911292 0x1d1c14a8afb062a 0x1d3c24b802501ba 0x35c635825d06c2) (w 0x39d434188ce86f7 0xe6460c83970c96 0xc545db8c990ab2 0x125c01280dd052a)) (q (w 0x31ac12e83610e9e 0x238c3ca439781ae 0x21f447785598b1a 0x17c1bd84fd072e) (w 0x31ac3a7849704ba 0x9458280dd06c2 0x1ca21bdc4af01ae 0x4ec4ba880d90d6))))))))) (q (q (q (q (q (q (q (q (w 0x17c4ae858d1832 0x1d3c362849704ba 0x9406e836118d6 0x2294257808d01ae) (w 0xb3c2fc837b160a 0x163456b405f89ce 0x304c3eb87951c7e 0x18b439a8add187e)) (q (w 0x25bc0f581e90c6e 0x257434686831286 0xd8414a88a50c02 0x35c0128b0501ba) (w 0x1e5403a88e28277 0x347c5db83971932 0x9406e8295062a 0x9741b0874f092e))) (q (q (w 0x156203ac0d718d6 0x1d3c24b802501ba 0x35c635825d06c2 0xb3c30088ee859f) (w 0x4ec582807510fa 0x386471f40758bf2 0x3264167855b0006 0x1f642fc82cb0a02)) (q (w 0x192c39a825d0f32 0xd843a78c6b092e 0xa5406e80d7004a 0xc340e98e248277) (w 0xd7c09d437b8572 0x1d1c19b874f06f6 0x4ee03a805f06c2 0x1e0c39a84f70285)))) (q (q (q (w 0x1e1c3ca864b0f76 0x6141bdc6d1004a 0xf8402582271386 0x22940f386c50e4a) (w 0x1e0c1ea8cea872f 0x50a2acc8a5004a 0x162c2ac87b90a7a 0x1d442bd80c3090a)) (q (w 0x37cc0e58255072e 0x25444908b7d072a 0x2edc67282cb01a2 0x17c03a813b11ee) (w 0xa5406e8b0501ae 0x18c439a448586c2 0x1e5464c87830ab6 0x9541cb8751090a))) (q (q (w 0x2df41ca8df30396 0x35c01280dd1242 0x229403a805f0bf2 0xb2c0688ce5176e) (w 0x2c1447b8361052a 0xc840e943978276 0x2484187839683a7 0x1d1c15c833703a6)) (q (w 0x4ec47b807500be 0xc8441e405f960a 0x50c5728b4280eb 0xae419b8b7d0162) (w 0x3743c387bb160a 0xd843a7849704ba 0x4ee06b802518d6 0x104471f80a110f5))))) (q (q (q (q (w 0x81460381e91352 0x4ec4908321044a 0x1e643ec864b0e6a 0x259c2a986011786) (w 0x79c06e829517fa 0x35c12e86c5004a 0xd843a784970af6 0x2c143a3805f18d6)) (q (w 0x38fc5dc81428277 0x32643dd87d903d2 0xc545db87870f32 0x97401280dd052a) (w 0xd843a7849701ae 0x42426441d398d6 0xc840708225040a 0x104430080d703ce))) (q (q (w 0xd843a7857b01da 0x8165828c6b0d8a 0x1cd42a580a903a5 0x1e6432587ad0fb2) (w 0x3894165835f0f0e 0x37414a84fd040a 0x125c06b825d004a 0x154c09d83610e9e)) (q (w 0x81663580ed0d22 0x23b418a8ce503a5 0x1abc478439786c2 0x81432783970b22) (w 0x31ac06b80ed0d22 0x4ec1b0805f0e9e 0x26a40e942058aa6 0x13f4477831519ca)))) (q (q (q (w 0xd843a3874f07d2 0x27d444c82ce83a7 0x17c09d820503a6 0x1cc623405f86c2) (w 0x2c42ad8c990286 0xe3c6f98a670396 0x70c3258735021a 0x2b2402f82950bf2)) (q (w 0x97406e87870f76 0x31ac1b0874f092e 0x27da09dc0d7004a 0xc44c89f51352) (w 0x261a000c00100e6 0x2c40a18077031a 0x1eec14a89a91c7e 0x943cc87d90f0e))) (q (q (w 0xd843a7849701ba 0xe06b8c6b04ba 0xcec19f83990285 0xb3c00180050396) (w 0x4ec32587350002 0x1e1c3cc87bb0fb2 0x97401280dd052a 0xd843a7849701ae)) (q (w 0x2f2c4a5400198d6 0xc341c7816d17f2 0x1ab40b1835f067a 0x1d3c2bd80010b2e) (w 0x602f8361052a 0xcf418681c300b5 0x165c0b1835f12ce 0x16e5828361052a)))))) (q (q (q (q (q (w 0xb2c39a850106e1 0xa541ca864b0632 0x1e1c3ef87ad021e 0x37402f800100b6) (w 0xd843a7849704ba 0x1ce06b802518d6 0x192c47180030e69 0x1e5458288a5052a)) (q (w 0x35c12e802501ba 0x31ac1b0874f092e 0x16c0398df30396 0x17c06b83610e9e) (w 0x156c001405b8002 0x35c6f98a670396 0x23ea02fc3610e9e 0xc546fe838f17f2))) (q (q (w 0x58c1af896b067a 0xa5415c874f198e 0x16c582897d06c2 0x150c665407391b2) (w 0x16842ec8bb480ef 0xa2c5d38bda8277 0x145444983f113d6 0x3b20a1c52f0c46)) (q (w 0x1c9437388310ade 0x50c2bd80590ea2 0x332a0a1c04b044e 0x14bc0a183e100b2) (w 0xf8402c80768287 0x50e0f3814283a7 0x18b431b8add1331 0x50c341820592e6)))) (q (q (q (w 0x4ec4b081d3128e 0x30c4568025079e 0x23ec068895519ca 0x251a09dc2cb185e) (w 0x1a343418961040a 0x50e45680250c02 0x14a2102c4571499 0x25cc103820b1aba)) (q (w 0x22b408980f3040a 0xe4c297820583f2 0x8b41138321124a 0x940f389470096) (w 0xb3e0de838f185e 0x15ec34483f10a29 0x1b14249875112e6 0xb3c1f08b890a86))) (q (q (w 0x255409d81bd0286 0x30bc47d8ce501a2 0x8bc0e5827704aa 0x37419e8939071e) (w 0x236402d8b0501ae 0xa5416580c300e6 0x124c3ba413b86c2 0x150c28a8bdd07e2)) (q (w 0x23ec2bd80d112aa 0x2e2436288530ea2 0x8be06183e10d1a 0x1d440de85e3107d) (w 0xe441bd852f040a 0x249408982f101ee 0x8b4113832103f2 0x43c068804b12aa))))) (q (q (q (q (w 0x8bc4a388ad004a 0x2940f5814303ce 0x7a41b082cb0276 0x236406b805b00e6) (w 0x81614a80dd160a 0x8540fc82f11249 0x30bc1198225071e 0x50c10288fb0662)) (q (w 0x1cc06e81eb03d2 0xa54165813b014a 0xd8406b81e7160a 0x50a09dc8d900b6) (w 0x72c12a8961027e 0x8cc6f98a670c02 0x23ec5fc8215071e 0x4ec18683151bfa))) (q (q (w 0x35c06e82950572 0x16c0398b0512fa 0x72c60d413b91b2 0x1cd402f8003000a) (w 0x125c3c3864b0f76 0x27d4635874f04ba 0x3741b0829512d6 0x236402d80d7004a)) (q (w 0x222001c13b00e6 0xfb42b882ab08ee 0x11dc6b5835680b7 0x19140aa87370d72) (w 0xca4523405f8c86 0x35e122835680e7 0x11f402f866d0019 0x6f430d880c80bf)))) (q (q (q (w 0x4fe25986048277 0x36520a1c2ab0111 0x2b441b2836310ca 0x329a0e5c74d139e) (w 0x2f4a102c51b07e2 0x110a117c97f1c1e 0xc1a12ac0950132 0xb3e31e867d1b2e)) (q (w 0x335a18cc3ff0889 0x27ec5e6433f87fe 0x23241f68c2886af 0x32b42e4857b0b02) (w 0x22c21afc8cd1c72 0x25c06180db023e 0x3b43a5437b812a 0x23242e588e08723))) (q (q (w 0xe5e65688cc8727 0x27a1f6c5811959 0xe0c6f6409f854a 0x15743b44411854a) (w 0x23243168c11067a 0xa543418601119e 0xd6c47088bd0466 0xebc1c783a3042a)) (q (w 0x1340278c2f1d66 0x1c4037806d00a2 0xc3429988b50e76 0x70452985e6867b) (w 0xe0c0fa8adf156a 0x29cc04443af8822 0xfc41ff88c50a5e 0x2e2446082a519ae))))))) (q (q (q (q (q (q (w 0x29c439444858dce 0x9241e584eb06b6 0x23742428767071e 0x12ce0b488e1075e) (w 0xd6c43580630e99 0xe3c50083cb037a 0x12cc031c7670eca 0x5a41d788e111ba)) (q (w 0x22c418a88b5090a 0x378219ec30d067a 0x179400686250956 0xebe27589c90766) (w 0x1892242c4ab136d 0xebc47084851422 0x2f541c78d7b09d6 0x22d445881c3185e))) (q (q (w 0xcf445c83110626 0x2e54464433d861a 0x1ca439686e70c02 0xcfc46244858e76) (w 0xcfe07e88c11cbe 0xfc42c88d571189 0x25c04c8cd70c16 0x128c710800c8967)) (q (w 0xf4c04e8c010376 0x23741c186e10796 0xba407e830d0966 0x132619e88cd067e) (w 0x13bc0068a531c41 0xf4c60081bf0376 0x12cc46e45338796 0xba42648d7b0a66)))) (q (q (q (w 0x233419f80fd061a 0x3f425944c9867a 0x2b5427184848967 0xf2c0fa8a53042a) (w 0x2374208838301c6 0x132445c82a50966 0x238419e88cd061a 0xf4c1d68d9e81c7)) (q (w 0x104644d83830796 0x16a1cbc33d072d 0x2b1c46a86090b92 0x16042c888c9118a) (w 0x25c04c83970af6 0x104446e82a5119a 0x38c45883131172 0x237202dc30d067a))) (q (q (w 0x1d84160884307da 0x16e19e88cd00b6 0x14fc20b8b5b1181 0x23140828c350a5a) (w 0x38e04c85c91916 0x22c418888b90dba 0x233402d88b5062a 0x26418c405b867a)) (q (w 0x7b432a433d812a 0x293420e800707ae 0x7e43e287810fea 0x3ec4fc87af0f66) (w 0xae417488751072 0x1440798a41119e 0x1bc0278071009a 0x47c08e80a300da))))) (q (q (q (q (w 0x16c04a80970866 0x1ea407d43979162 0x47c08e80d90146 0x1341cb88c1067a) (w 0x16c04a806d012e 0x28e45882b905d2 0xe0c2bd874f11b9 0x3424073851b06b6)) (q (w 0x11141f8833d118a 0xa9405180fd1182 0x28e04a8099063a 0x32b464585911189) (w 0x36604b80990c12 0x37445e8ad90239 0x25404b80d91162 0xc8405188b500b6))) (q (q (w 0x2a04403839281b3 0x182406885c9118a 0x25404b8099023e 0x37605188b500b6) (w 0x37445880e30c11 0x85206ec0970132 0x37446e40e3899e 0x21fa06cc0d901bb)) (q (w 0x1ee06c88cd00f6 0x3ee362880d01d9 0x35ac0de874d09d6 0x22f41e583d106b6) (w 0x285446240018002 0x2fe4458811f01a2 0x22d402d8095012e 0x446e43938146)))) (q (q (q (w 0xc8405188b50726 0x149429788c48003 0x151446089c5067a 0x139c1d683e10e52) (w 0x27ec5e74393842a 0xc841c986e114a6 0xe8c45e800311ba 0x233400080a3116a)) (q (w 0x1ee03d88e101b2 0x105c20f82551181 0x22d400180dc81b3 0x1ec15688bd0146) (w 0x8542ef852c8147 0x364470800105fa 0x38405188cd02d2 0xcc4515400180f6))) (q (q (w 0x28e37089fa80f7 0x237206cc3e1152a 0x32b446485911516 0x2e2439a88cd09e2) (w 0x263c60186e70cba 0x22e41ca829b00b6 0x37650a88c50002 0x28bc5418711079d)) (q (w 0x37606e88e10d1a 0xe1c3468a531575 0x238206ec0dd13f6 0x1c9437386fd131e) (w 0x79c4e786c50176 0xc45a8329044a 0x237434680011172 0xdec17040dd81ba)))))) (q (q (q (q (q (w 0x2ec1f0835f0c86 0x79c0f889cf0d8a 0xdbc19482a7044a 0x1a3406e88bd00b6) (w 0x1d942e482b484ab 0x34fc46288e104fa 0x47c068853714ca 0x22c402d8095012e)) (q (w 0x1a345c484ed0dce 0x164451288c484fb 0x2334304860b0b92 0x1ec04b809904fa) (w 0x25c12a88b51926 0x22f432d805b012a 0x95603d88b101ba 0x3442bd8a591169))) (q (q (w 0x2314466811f0c16 0x23741ba8a15152a 0x26403d88b104aa 0x22f402d8095012e) (w 0x1c2419240dd81ba 0x189212ac76f16d2 0x340de89ff00b2 0x17945c483e10e12)) (q (w 0x9f634684ed167a 0xc7c2968d1b1179 0x1c0c043810711c2 0x18f4320863f0926) (w 0x23444f18d87084e 0x37600088b901ba 0x149429a8c950a59 0xcf422188c5082e)))) (q (q (q (w 0x16c04a80970132 0x172417ec0dd1182 0x30bc45843258dba 0x3cc3b4811d071e) (w 0x178429788e10a52 0xcf417e88c50b92 0x105c19288cd012e 0x26404a805b0886)) (q (w 0x30ba04cc0dd1182 0x16cc66a40dd871e 0xc96273800c85fb 0x22f2133c64104cd) (w 0x1b9c4e18d35131e 0x22e43928b910e5a 0x1d3219ec0990002 0x41c0d5435f9566))) (q (q (w 0xacc0a483a7036e 0x35ac0358a8f1aba 0x264103820b173a 0x93c62886fb0c7a) (w 0xe3c50b41498d06 0x22f43a08c0311c2 0x445c805b0292 0x23120a4c09903f2)) (q (w 0x235c5118ad10a36 0x1b6c361873507ce 0xacc36286d91542 0xd4453187370522) (w 0x431681df06aa 0x5244678b870dce 0x1c4026809903f2 0x13c028806d00de))))) (q (q (q (q (w 0x2eac59d88c48357 0x17c14988571192 0x1b6445a857b0d7e 0xd6c6b5836f0e9e) (w 0x23c0ef88b90356 0x45c282170116 0x5244678b870dce 0x13402d809903f2)) (q (w 0x144036806f00e2 0xdd45e6405f809e 0x6ac02f88dc8357 0x218c0b985ee80bf) (w 0x22ec1498373116a 0x17c1c7882705e2 0x1b9c00081df1172 0x7e40a488cf170e))) (q (q (w 0x1c4026805b0132 0x13c028806d00de 0x23841c7877080bf 0x17c45e87411806) (w 0x5244678b870dce 0x2640fc80011172 0x1b40378071009a 0x17e02d804f00a2)) (q (w 0x28544668a9911b9 0x3cc27888c5140a 0xbd439a88e10582 0x16c45e829b0e82) (w 0x2640fc80011172 0x1c40268b470c5e 0x13c028806d00de 0x233c5668b868293)))) (q (q (q (w 0x2640fc80190752 0x1b40378071009a 0x524470804f00a2 0xb1c08f417380be) (w 0xcf401f88b1116a 0x2ae446688c501ba 0x16c04a80971532 0xc9204ac9a90d06)) (q (w 0x25e1e7872b037a 0x23245478d190389 0x264103820b012a 0x256558857b0d06) (w 0x117c2ab82411191 0x1d944e3831f0b92 0x25437387050926 0x52459b80ed1562))) (q (q (w 0x2b8446882070416 0x13402f8b4702e6 0x144036806f00e2 0x25604c81f9009e) (w 0x23741ba8a2f079d 0x25602f8149012a 0x17fc04b833f1719 0x1b9c14388b506de)) (q (w 0xbc43b382910526 0x52400088b9012a 0x234434182070416 0x17c5a3817315c2) (w 0x1b40378071009a 0x7e402d804f00a2 0x1a2c29640958132 0xa4c07985c9116a)))))))) (q (q (q (q (q (q (w 0xe3c17882f70ed2 0x52400088b9012a 0x2b8446882070416 0x13402f8b4702e6) (w 0x144036806f00e2 0x2640fc805b009e 0x1e3c0234001917e 0x3012010c0010042)) (q (w 0x130c395404d8b32 0x2c144ae404f94aa 0x16e346872480a3 0x2754486898112dd) (w 0x16f44a884f10dae 0xdd44998a8b00a2 0x14636b8757160a 0x17e37d86d71861))) (q (q (w 0x2c8c170405180a2 0x364418e8a41147e 0xa7a036c2a5041a 0xe4526406f853a) (w 0xc9c1574071806e 0x2a041df82c8812b 0x1c450d889c8133 0x12940cd862481bb)) (q (w 0x1de4524800b001a 0x22a42f0879d0eaa 0x15ec2be85871132 0x17ac44a8071113a) (w 0x13c457b888c8017 0x224400585eb112a 0x109c29f80fe8017 0x2a64454411f8d0e)))) (q (q (q (w 0x22842f5889501be 0x227400586871b7e 0x17844c640df80e2 0x227400580df1132) (w 0x3204446400b80e2 0xcc01c85e1131a 0x37e4488071113a 0x52603886831139)) (q (w 0x33bc4428311056d 0x1c444e8ac110fa 0x2294005888109e2 0x17ac44a857d01ba) (w 0x37c44c81491122 0xcc01c8c808017 0x227408f888d01bf 0xd2a0b9c89100e2))) (q (q (w 0xc8422c88170c8e 0xb820d5c4270d0e 0x30c1b781c58652 0x46c44488810522) (w 0xc4c5cf82b705ea 0x37c44681ab110a 0x227401b8033006a 0x21f400588ad00e2)) (q (w 0x224406e88a502e6 0x2ac201aca150017 0x1bec3b288a10bf6 0x22a4038889d0dce) (w 0x5243914037806a 0xe422184d7006e 0x3b45d240338066 0x22b42f5865f112a))))) (q (q (q (q (w 0x22a4038889d0066 0x1a4c44e4033806a 0x177c644403780e2 0x35ec1a285188073) (w 0x10b41e7840f020e 0x14942db8103034a 0x178c31182fd0a4e 0x22742978037037a)) (q (w 0xcc44c800b00e2 0xb7415b4033911a 0x1c444e80031112 0x2d8a01bc0351152) (w 0x221403a887703b6 0xcc06e88a50622 0x1c444e86830572 0xfc4404037806e))) (q (q (w 0x2274019800b006e 0x1ad4313403380e2 0x2e2424981bd03a6 0x150c038889d09da) (w 0x223a01bc0330016 0x346445687650dce 0x22645d288950bd6 0x109c01a88a9006e)) (q (w 0x22740198ab70b92 0x2ea005c00b00e2 0x2294038889d00c2 0xcc01a88a901ba) (w 0x70c66e400b8016 0xd659b891e8067 0x15340e1857b1995 0xd040b0818a806f)))) (q (q (q (w 0x1fcc0d740718676 0x1a6a03ac00b03ee 0x1cd45be834104ae 0x1f405680ab0fb2) (w 0x1f6c13884bf181a 0x263c5a18395183e 0x2ae000800b0536 0x2ee0dd81030261)) (q (w 0x41a06ec4f116ad 0x184206fc63f0c82 0x1a3422a41318e1e 0x5ce70989728293) (w 0x19520c5ce331265 0x6be4a98b930c76 0x2460d780910e95 0x26220d7cb37035d))) (q (q (w 0x2c1bc41d38002 0x456441db8002 0x95e00089a68483 0x15a143c0010f29) (w 0x43cc40578002 0xabe0008786853f 0x1f6005800100f9 0xade00580010f2d)) (q (w 0xb0600580010f4d 0xb1e000800b1339 0xcf6005800113ad 0xcfe00580011309) (w 0x1e0a1a2c00b1345 0x2c3bf434b8016 0x26005800886f3 0x30321bdc00b0f09)))))) (q (q (q (q (q (w 0x287a1c9c00b0002 0x460443978016 0x464c43bf8016 0x40058c1887af) (w 0x40058c6887cf 0x2c00083f487db 0x400589d287eb 0x10460008c4e881f)) (q (w 0x31ca221c00b188d 0x467944558016 0x2c000867688bf 0x12960058c3e890b) (w 0x12ce000800b1329 0x12fe00580011665 0x359a264c0011ac9 0x41ae45338002))) (q (q (w 0x2c342435d8016 0x40058aa48a7f 0x400585388a97 0x400585d68a73) (w 0x1566005868e8aaf 0x34ba21bc001086d 0x2c24d455b8002 0x40f7449b8002)) (q (w 0x4005851083df 0xb9600582e48a23 0x36522aec0011879 0x4009456f8002) (w 0x40058ca88027 0x2c0008d128b7b 0x2c00084568baf 0x2c0008a3688af)))) (q (q (q (w 0x40058b748bc3 0x2c00087bc8bcf 0x400583f68bf7 0x2c000832c87ef) (w 0x2c00080a6865b 0x2c0008c70814f 0x600081ca8c03 0x902005c00b00dd)) (q (w 0x9742b7406f858e 0x72e1ff89d10ca2 0xcf2308c3450481 0x160c143461b8696) (w 0x159e2b38563094a 0x247a313cb8712e5 0x18de4ba890b0622 0x108639b842117cd))) (q (q (w 0x96c32ec16f07ad 0x19b60f880728cbf 0x382233bc52f12d1 0x149a342c2a7054a) (w 0x69c05e468b9cfe 0x1a3e3fd833e834f 0x145a34dc84f0eb5 0xcbc6dc46af810a)) (q (w 0x1ae63fc8240865f 0x85a347c68f08d5 0x23404584310036 0x1c264f0833c8dbb) (w 0x27943408705191d 0x1d7a391cc7b156e 0x1f3c0ff473b93f6 0xa9c6934751867a))))) (q (q (q (q (w 0x8f611e82b28ebf 0x139c275850f0019 0x1c0435e450f8e52 0x294a10bc21703be) (w 0x17b435445bf8b7e 0x2e2a354cab7084e 0xcac13646bd8852 0x1a0c027867284db)) (q (w 0xdee1bd8b40809f 0x32e06580d30c21 0x34e21f82c71d25 0x2bfa21fc35d0481) (w 0xd4a339c95307d2 0x1edc19f476f829e 0x2940af81408ee3 0x240406888ea82bf))) (q (q (w 0x1de6661800c8eeb 0x23d23bfc8c70a59 0x523c0c90b01a2 0x12cc4ad40158b2a) (w 0xc8c1e94783929e 0x782191cb43123a 0x38a43c2c56915de 0x5f402c86e30646)) (q (w 0x1e0c37489590b96 0x16ec54b85b10b7e 0x1e12191c76114a6 0x2b045ec417d82fa) (w 0x38a45a1891d1136 0x164371857b02fa 0x172c4a685c10302 0x16fc3c186e912b2)))) (q (q (w 0x294c2dd8a970b62 0xc8c479417d8ec2 0x2a5c3c186e902fa 0x294c2df85b10b76) (w 0x267c55a417d8ec2 0x27446989fa8303 0x14ec66a43238662 0x27ec25187288b7f)) (q (w 0x2f222e0c17d0dce 0xcc439483d309ae 0x15ec3738761152e 0x3adc19185c102fa) (w 0x2efa0bec3230b82 0xa4c67343238662 0x3402c8de08b83 0x1d9c3b10766))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309517654618886790650393952260),(1,8389091381),(4,1842008533760098308),(5,1787965339641208836),(6,13825851550),(7,855785096552530079),(8,3579091739247865643085),(9,2515288684753101992690611342573572),(10,68726658179149),(11,119859318284469),(12,17114652859),(14,68726658080845),(15,8264997132317521830040),(16,342313157051777033),(20,68725584134173),(21,4611938249145994944537),(22,69825095778335),(23,8389451853),(24,1062978718233084015),(25,123709823721625),(26,1053942376751874084),(27,123708548259933),(28,127008694247631),(29,68726724927533),(30,1044962120498880663),(31,130307631784117),(32,68726657818669),(34,17716936713),(35,17717329929),(37,13423018121),(38,68725181661261),(39,1071983720075624648),(40,16980467832),(41,10201006085),(43,1842014031989407748),(44,15906611389),(45,15973843145),(46,139104060407995),(47,16980467943),(48,15772475593),(49,72241619585569108249256046),(53,13691617436),(54,1044962119760928949),(55,23576857594774246886965252),(56,85232590976020240381853719),(57,12550840484),(58,38388006895683750760529944),(59,1013430876733251744),(61,13490241689),(62,222656339492894),(63,104465954168995),(64,8781713157805590405283),(65,846777897162416149),(66,959373385405841557),(67,13289119903),(68,117111680049330),(72,76170960752396209654300708),(73,7248076835),(74,12282257561),(75,8781695137907106873518),(76,2089143),(77,139103322177749),(78,1139531664621764761),(79,140200014946470),(80,13020446739),(81,16980484285),(83,562999986904825860),(85,4685738737890257813528),(87,10404224894390134603803),(90,106663500767381),(91,116558635663509),(92,124257834385557),(93,972878685253345428),(94,819753549076562071),(95,67706635115487758793293976),(96,7158138430403755819156),(100,110016824868412174943748132),(101,210472778704296257388619669508),(102,1044958822501163168),(105,4685837828078317191198),(106,10182836931263069331474),(107,8670816494189718904986),(108,16980385993),(109,873797844385079445),(110,56630956433458),(111,127008828022935),(112,13020618931),(113,122608902725815),(116,1013428677709832349),(117,1067474072463122637),(118,15704498285),(119,927842690590482582),(120,15503646856),(124,1252017190694215698),(125,114359813513325),(126,13490364569),(127,1044962121640099993),(128,1062978720179380399),(131,106663500832919),(132,106664910143639),(134,12751995033),(137,252231819259592726),(138,1148541062564192408),(139,9334971305448058642491),(143,15503794329),(144,918833840927244424),(145,140203505017039),(148,15168135351),(150,563003285842599981),(151,8389410861),(152,8818602140154358710430),(153,8560325188628660994201),(154,1044962120969035929),(155,69825901371471),(157,1062978719777005729),(159,12396648917279309365280),(161,117111680155829),(163,1008908583192756275),(164,972891882211819716),(165,986394981894955163),(167,873801142920011931),(168,986394981894971547),(170,986394983572717723),(171,12550840493),(172,104465887043737),(175,1270046982769172501),(180,17114603703),(182,7010582469668707442741),(184,68725181620297),(185,9371981919625543467102),(186,112162871017627),(188,544969643463712790),(189,1135037411917021368),(190,9335106470063943704687),(191,112162870960277),(192,1139541562709745872),(195,106665380085943),(196,8523096095),(197,1116994974384062515),(211,1004402784475480215),(213,15503794359),(215,9298212972024073904164),(216,17114603733),(217,1297106513885888536),(218,1297106518113787932),(220,139653749203070),(226,103366241173652),(227,56631426072623),(229,242661940177835235316424998916),(233,255039224581488759049782706180),(234,49515893021059882311932294552961187875),(237,314474553006008669839607185412),(239,126456052408487),(240,579422738547701204470283468957),(241,71939794188730202393526444),(242,572017632728260663),(246,1315079681447600162),(247,307038147393944822736010575876),(249,13355507750),(251,8523595823),(255,1324087980348203042),(256,1324114368627269666),(258,584378731052128619432391254164),(263,905332938790838430),(264,1044962120968724638),(265,1040440927611838622),(266,13825990839),(267,71335294362929936121258146),(268,58829375463459),(271,382838957366747161),(276,9335061427474560155804),(277,123709555138719),(279,9372081025208846090310),(281,1044958822501122201),(285,1013431975909335200),(286,909835989534859443),(287,1062978718501462174),(288,1747438439814627332),(289,13020676279),(291,8560329695528366973064),(292,112162938224821),(294,1058449279075770522),(295,129208187412685),(298,17114603707),(299,1769956437951479812),(300,139103322153108),(304,441402796966076469),(306,1071985919098699949),(307,69823841877448929631027353),(310,959370086870974617),(312,571987942693027871),(313,3252549),(314,104465886920854),(318,17114603721),(320,465521978620982868001753358418),(321,1044962122311000235),(323,1783467236833591300),(335,1823999633479925764),(340,71335294344899594626162860),(341,13020602547),(343,1805985234970443780),(344,1058448729051619482),(345,13020651699),(346,8486515705882168803478),(347,220457316237342),(352,224855362748446),(355,213860246470686),(356,17114587310),(359,581901641235950890175106957470),(360,30789882634260),(361,563000536661114930),(363,7181082669),(366,15503679671),(367,66801195268999683073343641),(370,117571651902203390482202628),(374,441397847687356455),(375,14228611156),(377,123708548628633),(381,1013431426220540092),(382,1013428677710028960),(383,70729097265500169176367258),(385,102816686727334),(396,46734613487624),(399,8633950029289935356063),(401,12617752729),(402,123709085302942),(406,4685905389768638054430),(407,846776247359053972),(409,855784546259640470),(410,9371999958214516793416),(412,28413151371725998458888243),(414,217708537167902),(415,215509513912350),(417,1135030266232471725),(418,1751936541212688388),(420,29924345512703687286759474),(421,1787965338231652356),(422,8043735262827290992661),(423,91816133935174),(427,16980467916),(428,1044962122311393487),(430,1751970081485447198),(431,720645767757152364),(440,10182981076687983411221),(444,1769950939722170372),(445,30830043577577799233454084),(446,414377899526103065),(448,104465752653981),(452,16980385973),(453,100617462005913),(454,7969565449225964552247),(456,15704498268),(457,2251540603391880423469506143387666),(459,314474552489441286232207491076),(471,9408852900220790833312),(473,1148539414974554301),(476,817073675336435017756311044138),(477,9371900854832250650687),(478,481935193612410933),(479,21104029974469334850386011432547450884),(491,237712598388891330329757057028),(494,4631060530),(496,15839535305),(499,314460346836157933512206548996),(500,1135030266031145053),(502,1967604204936641326884544569311236),(506,16118613646843081443872544701680943108),(507,118780946512572209063673860),(509,61028600242249),(512,13691764917),(513,11953868503918762827842),(514,436900847008587801),(515,123708883976353),(516,990910679573176515),(518,918838790138970266),(519,314470321617782305734646792196),(520,14499577742232557813764),(521,954852741670437013),(522,130306356609221),(526,1468216364308684866),(528,1071983718397665459),(530,1071983720075485385),(536,1035941177416278210),(538,3579091728801565548576),(539,2535568625127206018338608933863461),(541,3615944675205281366052),(543,314470321617926425320769159172),(545,1751946989861617668),(547,102266796671027),(548,122059818082454),(549,112162334195860),(550,1071986468250525893),(551,50583239548948),(552,927853685975023774),(553,8781690623862857318558),(554,1769961388371099652),(555,255037713608641146354984435716),(556,127008761258167),(557,129208187412646),(559,235231579674516340720154148868),(566,6862999526923884249145),(578,3136257270044453732370),(579,1486237360290619461),(582,53332622811205),(583,53332622811168),(585,16040911006),(588,129758144561383),(589,3984960637415683489810),(594,1787979085415464964),(596,74961924220797439194628246),(600,12396644404883387613192),(601,69825498669141),(602,15772475575),(605,3136315825087020687397),(607,314468810276265557482871078942),(608,123159329726664),(611,127007418933429),(612,255041340828965974745089818628),(613,127005942399140),(620,131405465510039),(621,1139533865658515629),(622,1513254010252525640),(623,1513262256791076940),(631,1008921229322191048),(637,14757800629119163580434),(641,46734814511125),(642,445903097857089556),(647,1071986468787282094),(648,314474552489369219842345230340),(654,9371765728147974070329),(655,1013431976714739865),(656,1071985919031640225),(665,32946032764349315459284996),(668,227806659706388154569925607428),(670,4685725226541284319257),(671,213861655527428),(672,14832607357),(674,15839518927),(676,127006345191602),(677,4685950432361981526046),(679,8707921672961711882405),(682,1013431976714674336),(683,3542202753600092225566),(684,3136320319889950941218),(685,22971841336692315527544836),(686,37480722275684917994291204),(688,140203706294446),(691,1967626491787464317237145949650948),(692,103366643802272),(693,9298212978621948969053),(694,11208081511),(695,22971509232240346964131844),(706,50033483989069),(718,76776124449279852191064084),(719,106663500783767),(734,4612167956369712259076),(735,1013430876196044953),(736,252231819259666454),(738,441403896477818930),(742,17114652895),(747,25692219515670119061798916),(752,3984960641266121875484),(754,140202833862830),(755,314474552710730131132458958852),(757,2089179),(759,103366241050772),(760,1058469622456901793),(761,113262516986030),(765,2877975834164675854366),(766,12617949344),(767,104466222588064),(768,3136320331435426938884),(771,2089182),(774,123709957996697),(775,1013432526537474236),(776,22972025741072761161400324),(777,846779546229620895),(780,1139534415615697080),(781,23576488659887275137712132),(782,846779546229661850),(784,972886384183795874),(787,1144040757645918246),(795,9150639002940380889145),(797,1135017065582338117),(803,1044962120432017571),(806,905325783575633975),(814,237712598388891330330898038788),(815,237712598388891330330897981444),(818,81919790981188),(820,414377900465627165),(821,1135026960113287228),(822,12550840483),(824,15101321390),(825,76170591758967935207170121),(827,1135026417404182624),(829,1044962120431878302),(831,1040455772294119619),(834,9297974263096982601791),(836,7248601156),(837,8191327177035026210836),(839,32039412254177979615526942),(841,15839584414),(843,1013431976714698909),(844,3136198723250170396697),(845,9335115473967012839576),(850,69826370789423),(851,53332421550100),(852,8560329705974667059401),(854,68725181423645),(855,8117540287062723698850),(857,14646948997100780822546),(858,14966816927),(860,1490733261054509060),(862,1058470171139145923),(864,846777897163325477),(870,8560329705974465675459),(871,1044962122244227267),(878,8486403103245489987743),(879,8486511134105437519910),(890,69825901060143),(900,179775386009630),(902,436895898602479645),(903,1058472921193373862),(904,17114448063),(905,2089195),(906,17114685665),(909,9372008967614943248558),(913,127008761356489),(925,139104060408012),(926,8389484612),(927,8154433775210545561748),(928,571989592027619366),(929,8264979114616651776094),(930,64079857656643871470452887),(936,2877935295169953021982),(937,16980467937),(943,104466155479210),(950,140203706269879),(951,58639912860837070832418975),(952,155586130198558),(953,64382458077957500022702242),(954,7379508360985335889941),(955,127556839202969),(956,8560329694977201520776),(957,8523669551),(958,8523418196279832281269),(959,8781690632658748956855),(960,8633886957998994792469),(964,140202833723566),(968,12282355872),(969,15168192699),(973,14647120164676906270738),(974,17114603710),(975,9298059783108572102676),(976,69826169856070),(977,15052948534298516406290),(978,14351972259497553444882),(981,113262516822174),(984,3252503),(986,3186971),(994,3219749),(995,3252517),(996,126455917600820),(997,6577430605),(999,3252519),(1001,3186987),(1002,3219755),(1005,571987942693027887),(1010,3187007),(1012,1071985919501590726),(1014,382836208453320729),(1015,1148554258247311480),(1017,68725987065885),(1020,3187019),(1021,3219787),(1028,918838790139035802),(1029,1116993324109987942),(1031,1188990438498402328),(1032,9371999958215322099796),(1033,12550856854),(1034,1044962120767660190),(1036,9371999958213174616116),(1037,1062977070442315976),(1038,59380809244745),(1039,1144030867007455301),(1041,1058450378654703779),(1043,1035932929870848162),(1046,586847658626514359212085313688),(1047,972894630185246873),(1049,128658296160306),(1050,274750365541539848),(1051,139100771770522),(1053,139103791849673),(1057,2072757),(1059,4899495972),(1061,1787985130246430754),(1064,122609372487854),(1065,127556839047321),(1069,69825901379663),(1071,139104060448981),(1073,846779546430947482),(1074,5503410211),(1075,8670929080881868193941),(1077,16040943774),(1079,139653480374398),(1081,127005942538418),(1084,102266595188891),(1089,100065961246871),(1091,126457461932231),(1095,1071983718397690031),(1099,68725584338964),(1103,1071984270166769859),(1105,8302030243048505860249),(1107,15772065955),(1109,112162938200224),(1111,7248633924),(1113,102266125508775),(1115,12282355862),(1117,1071985916481134748),(1121,15503999151),(1123,8781690619464139595927),(1125,981897980142665818),(1127,569483248557709473859642834972),(1133,126452226678852),(1135,69823804902848700724215863),(1217,1071986469458452675),(1221,1008922878186094661),(1222,127008694321353),(1223,69826370822199),(1224,104466155479194),(1225,1053942376751988790),(1227,130305551278274),(1229,127005942399112),(1232,71637488735172821102379162),(1234,8560329705424172949700),(1236,8389484604),(1238,8781708649255677542556),(1239,495452590436933699),(1241,15772475570),(1242,103366643876015),(1243,129756331761726),(1244,8264952076524132671509),(1245,8265096218102433816648),(1246,752135226389880882),(1247,16980222155),(1248,60480320782378),(1249,131405465313438),(1253,15973810381),(1254,53882177364018),(1255,7248601124),(1256,53881774612516),(1258,16980476085),(1260,7181344845),(1261,1135037413057667228),(1262,6107602949),(1263,1008907483883102360),(1264,3252551),(1265,127008761258150),(1266,127007888842902),(1267,98959805005829),(1270,1071961177201172650),(1271,843781),(1272,495452590436900937),(1273,1884165),(1277,16980213949),(1278,68725584339017),(1280,12752167072),(1281,138554169557101),(1283,104465887043734),(1284,1144045712696983711),(1285,69825498669118),(1286,140200283381914),(1287,100063678734341),(1288,14966317118),(1289,59379332751380),(1290,2072789),(1294,17114603736),(1296,102816686727318),(1299,1035937872303792197),(1300,8523472958),(1303,16980082849),(1305,16040058974),(1306,14966317166),(1308,127558852821199),(1309,69825498570784),(1310,572015982655692862),(1313,69825901084719),(1314,1071984270166999241),(1315,102816686710948),(1317,1071984270166999223),(1318,6912786470),(1319,7382818886),(1320,140200014946454),(1321,16980484252),(1322,1071984269697073352),(1325,1035941177416278213),(1326,1044936280700715144),(1327,1144052859521712237),(1328,1058448727709048926),(1329,71939794188723605458084010),(1332,1135035761172521014),(1333,129208119943349),(1334,139103322218685),(1338,127007083389081),(1339,130857656189101),(1340,123709823844559),(1341,481941790480883765),(1342,17114710241),(1346,15570952395),(1347,12617769111),(1348,15705358435),(1350,16980344989),(1351,130857454854339),(1352,1040455222471082038),(1353,121510263562434),(1355,9371999958216127406176),(1356,68726658179163),(1357,104465887019174),(1358,1044962119492493448),(1359,9298167936026592124982),(1360,15906726044),(1361,1144042956669296676),(1363,1648378493627318303),(1364,59380205264969),(1365,6789217068521452486717),(1366,123709957546134),(1367,123709957791897),(1368,8389484636),(1370,139103322218668),(1371,127008492921033),(1372,68726725238869),(1374,68726725288021),(1375,68725584076829),(1376,414377900465627161),(1377,59379802611780),(1378,102816686727343),(1379,828761849184886891),(1381,265743167897444377),(1383,1013431976714698911),(1384,68726725189715),(1385,140194846818358),(1389,16980345019),(1390,68726054035529),(1391,103366375415968),(1392,69826169856038),(1393,572010484292198432),(1395,123708951306390),(1396,9372081019710080008285),(1397,819754098429468729),(1398,9298212978621949124668),(1399,12818833502),(1400,131398552535110),(1401,1058470169394167970),(1402,851211119455780900),(1403,50583239802953),(1408,53881573138485),(1409,60480052191267),(1410,249),(1411,69826169856062),(1412,102265051635863),(1413,113261980008599),(1416,1071971067100831817),(1418,104466222604448),(1419,65289853013548929068187684),(1420,117111277412505),(1421,9298194909239335002148),(1423,139103053717676),(1424,16980074680),(1425,127008827957397),(1427,76169042061295972415873060),(1428,1071984270166999203),(1429,15905824860),(1430,15973613677),(1431,114357598806108),(1432,2089135),(1434,59929893904416),(1435,8389484580),(1436,14832083004),(1437,68725584339004),(1441,69825297080375),(1442,69826169856094),(1444,140203572076751),(1445,15839395951),(1446,68726658179157),(1448,46733002711075),(1449,878300893853974677),(1450,12684599404),(1451,6912884786),(1452,130299040800841),(1454,17114652894),(1455,104466222407833),(1456,50583239729172),(1457,130304208838818),(1458,104465887019047),(1459,140203505017054),(1461,50583642480708),(1462,59380540809289),(1463,8560329705973794521246),(1464,8781695141207789322393),(1465,69825498677279),(1467,1071985919098699932),(1468,7158138430403755819029),(1469,13221330980),(1470,571990141984759834),(1471,562996688168656921),(1472,8818557098109563273373),(1473,104465887019183),(1474,1071985916682657955),(1475,7382818854),(1476,15973753033),(1478,123156108107928),(1479,1071985919031763105),(1481,138554169589859),(1482,69826371133531),(1483,8560329705973794463902),(1484,572015983461146715),(1485,15571083471),(1486,1071985919098577069),(1487,571989591960371222),(1488,131404928303231),(1489,1058473471284887727),(1490,68726725288027),(1492,16980476091),(1494,1148541614870216892),(1495,59380205248579),(1496,562980743304069149),(1497,123707810349213),(1499,4611938249146934468633),(1500,69825498406943),(1501,69825498374175),(1502,499930348655099951),(1505,68725986730013),(1508,88517196349520),(1509,8117526763618786795673),(1510,16980467900),(1512,58829979689010),(1514,123707676074137),(1515,123707608965273),(1516,8634112153374935605300),(1517,1144042956669296708),(1519,4464485897595689050132),(1521,122060287893705),(1524,71939757146614470708412578),(1525,8375794704090026311787),(1527,15905644612),(1529,127008694198474),(1530,414377900465430553),(1531,959367887847833757),(1532,123707810308249),(1535,972894630587842708),(1536,1144028117624897718),(1541,1139534964297613507),(1543,8264979113517006028896),(1544,53881573171253),(1546,1013412181545541783),(1547,7181320242),(1550,1008921229187940551),(1551,571989592027619350),(1552,3579078224600491270169),(1553,855785096552530073),(1554,628943666177924526870420431049),(1555,50583239802947),(1557,436900847008981065),(1558,120960574849177),(1559,15101051033),(1560,15973843175),(1561,58829979541554),(1562,122060287697049),(1563,122060086370457),(1565,572013784102199369),(1568,436899197338927177),(1569,53332421550153),(1570,1044945626750902425),(1572,414381199201837081),(1573,436899197338689561),(1574,1117009269243183173),(1576,129208187412678),(1577,900818887225417780),(1578,1071983720075387046),(1579,8265136745005750403224),(1580,3680028592285670980589248279334514784429506594),(1581,382838407678042141),(1582,74960263815619089241931796),(1583,414377899861647385),(1584,53881774465043),(1585,127558852665507),(1586,69825498677327),(1587,50583239565331),(1589,68726724976693),(1590,46734747705364),(1591,572023676820955167),(1594,99517749035156),(1598,114912455409822),(1599,6863008549516570624054),(1601,128654940856372),(1602,1801489334609272867),(1603,1053937981793280162),(1606,884741),(1608,9150639029325103300719),(1611,8043618184632491409498),(1613,71939794188730202729169068),(1615,71335294344902343740719266),(1616,8389042221),(1617,8389091373),(1618,8781713156154645135518),(1621,562984042241605677),(1623,14832083052),(1624,855785096552505507),(1625,544964694386090003),(1626,15772082339),(1627,918835491201319060),(1628,102816686727321),(1629,9372081013107238641757),(1630,128658296373316),(1631,13624737989),(1632,990910679573160136),(1633,1044962119492427912),(1634,68725181472797),(1635,68725986779165),(1639,1342130966160039973),(1641,423388948615307290),(1642,1013430876934611104),(1644,481941791085076530),(1647,69825901322319),(1648,12550856857),(1650,270246767524782099),(1652,123709890928812),(1656,123709823819972),(1658,1468216364308684869),(1659,5503361059),(1660,1062977070912110750),(1661,17114652847),(1662,486421748863377444),(1663,1008927826593300680),(1664,1342104577746755623),(1665,1040432681140404387),(1666,572010485097390135),(1667,138554371817629),(1668,7859159753297432559769),(1671,8634085149369223168093),(1672,68725986992188),(1674,123708347179161),(1678,50583642480660),(1679,4464494904794943995929),(1680,819742003801809045),(1681,9298167940975871566002),(1682,123707810316441),(1685,15503630499),(1688,1013431976714739913),(1689,53881573171235),(1690,123709085409439),(1692,1013431976714305689),(1697,954870333856481429),(1698,306275564543836180),(1699,990910679572979865),(1700,15168135349),(1702,124808261599429),(1705,103915929772194),(1706,1765455589385273416),(1707,117111143178393),(1710,1040440927007817886),(1711,8389402701),(1712,127007486189734),(1713,463901551501918253),(1716,8265096208206829166646),(1717,13691756731),(1720,846777897163571363),(1721,1067482319404376277),(1724,999917877552496793),(1725,13691756725),(1726,1040432681274720406),(1728,17114710175),(1729,15839584464),(1735,8523395661787611512982),(1740,127006949236919),(1745,1040456322788171959),(1746,103366643867802),(1748,100617260679327),(1751,122608030015637),(1753,104465886920857),(1757,120960574726297),(1758,127006949154995),(1760,1022418282630906004),(1762,70126036389318246668984456),(1764,101167352111264),(1767,1135019818724311220),(1771,7181205540),(1778,959370086871089305),(1780,112162736890010),(1781,128108004450501),(1783,60480321019942),(1789,7822239241349198676025),(1790,9371765743541136859193),(1793,68010268667058955740266654),(1795,9371999958215321878590),(1796,9297996782744386895935),(1797,846776247694598292),(1798,7379517383580169338937),(1799,9298212981914779746415),(1800,914291204744372322),(1808,129756332286127),(1809,9150422829055064604764),(1819,123158054535323),(1821,382851052867067929),(1823,737844302162181460226912567322),(1825,103366375415972),(1830,9298167936026860560442),(1831,846776247694688277),(1834,8523251547150365376687),(1835,123709085376693),(1839,117110539198617),(1840,123709958095049),(1842,104465887043750),(1843,1468225710895726663),(1846,68726054101069),(1854,436899746759024669),(1859,8670983147167812116655),(1874,14832083051),(1881,123707676098713),(1882,6789149491436626550857),(1883,15101034649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456874 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5414d853d0659 0x1e0e477892b0626 0x1a0432386cf0c41 0x256a310c537084e) (w 0x191e36286d7103a 0x15ec49d8b611291 0x24ec27586470e76 0x191e1a6894909da)) (q (w 0x66c0e087ab0241 0x13ac2008d7b0bfa 0x33644a8412189ce 0xe5c24885328f0b) (w 0x1fcc301874b0e9e 0x14ce1f98650872f 0x18b452681c70ea1 0x1e1e1558af28ea3))) (q (q (w 0x29f438b87190f11 0x1c940cd84928e2f 0x50a0cdc3cb0bfa 0x1bec12780890842) (w 0x1c665b980748843 0x1e265b98c650bf5 0x9423c7c6fb0e4d 0x5ac2ad42518506)) (q (w 0x24c14e82f08507 0x1e56425833c8127 0x24aa12ac25512c1 0xc3465c87978006) (w 0xc5447783111232 0x1d323cccb0512ba 0x24123d3c653058a 0x216c2f347998f32)))) (q (q (q (w 0x12d44ac87a98c5a 0x331c651895b1772 0x255c1868859158e 0x2c523d9c799054a) (w 0xe8c1a987b7971a 0x25843d9892b06de 0xc4c48c82a5022a 0x2c144ae80fd11de)) (q (w 0x65c05f47bd8f32 0xdbc1d18b151322 0x4544b087b31256 0x65e1868799054a) (w 0x331c3a686d3055d 0xc5c495835b0fbe 0x21640878e5f1a12 0x18b456e82e90572))) (q (q (w 0x2b1c4ad84b512b2 0x24ec4ab830d054a 0x65e0cb87990f7a 0x9b40f38b7b0a35) (w 0x1d2c3a6857b06b6 0x15ec6dd47b381ce 0x1cdc1548d568f7b 0x1d3c1ad8e0b065e)) (q (w 0x1ecc36280ed0f7a 0x246418988ef01ce 0x2c143cc895d032e 0x30c3608502832f) (w 0x179a197c5070a1a 0x216c5b980d31cfa 0x4544ac89610ef6 0x23bc1898919096a))))) (q (q (q (q (w 0x19241ff893b01fa 0x21643a7835b065e 0x1d1c1f48799061a 0x25244ae8b4d12b6) (w 0x1b4c4ab8b05032e 0x1d1c1f4874b0da2 0x1e645eb8115832e 0xcbe1d183ca832f)) (q (w 0x23bc189891906de 0xc34582895d032e 0x1b9c03141978f32 0x5c4000895880c7) (w 0x1ca449d86830d8a 0x21640318b890e56 0x24ac3cc82b9061a 0x64b08115032e))) (q (q (w 0x4543cc8e5702d2 0x13ac1d78000832f 0x70c61785fd1af6 0x65c48c831311de) (w 0x1e641868b0512ba 0x151c50e4001822a 0x5a448c831311de 0x17f20cbcb0512ba)) (q (w 0x70c2a382fd1af6 0x85407585448c93 0x1b0615280890796 0x1aba16dc2db0a2d) (w 0xf1403f84098812 0x395c66a861f0d82 0x1b0615280890b66 0x2b1c39486d912b5)))) (q (q (q (w 0xa9472b808900c6 0x192447783131232 0x2c144ae819712c2 0x4540008949061a) (w 0xa6c3ed40018f32 0x24ac582895d0f06 0x65e1c4895e822b 0x17f428781c11541)) (q (w 0x24ac1b787670dce 0x23c0c98001183e 0x1e0e0cb839d0ed2 0x26a432fcaa90cbd) (w 0x3b41c88b370f96 0x2c1c4ac898d1276 0x17242fc885912b6 0x92c14747b38ed2))) (q (q (w 0x1ecc3c1800d074a 0xbdc398892b03f2 0x6140008271183e 0x1da40c987670dce) (w 0x95a147c197073a 0x13ac59642f78da2 0x1e0e1ad8d7b0e9a 0x1ece4e7868312b1)) (q (w 0x51407a8e4f0165 0x18cc31887b5068a 0x1f2c3f0872f0e62 0x79c12d855b06d6) (w 0x5bc15c88590f66 0x1ca4362874b0e9a 0xa9c19b88ef0e56 0x17e43c18bd5022a)))))) (q (q (q (q (q (w 0x482059c1970002 0x2f5405984ed0096 0x2ce14781970f06 0x65c031c32900c5) (w 0xca41e540b38166 0x2c1c550895a822b 0x17f44ac838f0382 0x1cac3c18683022a)) (q (w 0x246472b80630e52 0x2582031c1970166 0x2cda059c0630e2a 0x3b41c889a90cbe) (w 0x51656e885912b6 0x65c2fc862d0166 0x18c4b0827d1276 0x2cc38b89588167))) (q (q (w 0x512031c06312c2 0xec42b040b38c5e 0x65e1d285f2828b 0x18c4828eb70c8d) (w 0x13ac4fd427d942a 0x284434b427d84fa 0x9f4394818114a6 0x9f60a28961071e)) (q (w 0xa4c1388bbd0659 0x325c3b383a31232 0x24142fc87290d8a 0x9f44af838f00c6) (w 0x1e5a0a2c14512c2 0x257c0a284e7032e 0x516031890504fa 0x139c39480a31d6d)))) (q (q (q (w 0x16e41c282de8147 0x9f62da85bb156a 0x246447780a30429 0x1e64188831512be) (w 0x25740318905028a 0x27ec1e540a3960a 0x12dc35c8468828b 0x1a7c35086390912)) (q (w 0x1d6c34b8a52851f 0xbec39d42df8302 0x2ecc52942fb89d6 0xbee16f82fb065b) (w 0x27ec27586e10e51 0x1d6a17dc2fb0913 0x12240518181065a 0xcb430a83ce865b))) (q (q (w 0xcb605182fb0912 0xd6c39486c50cd6 0x13ac6b587968913 0x257c03189050912) (w 0x2ecc5504489865a 0x143a25bc0a30912 0x122425b8a630496 0x257c05180031256)) (q (w 0x28e0318905065a 0x28c059c0b312b5 0x257c2fc8b891276 0x9dc14740a3865a) (w 0x65413d855684ef 0x106c12a87650ece 0xc4958def0cc2 0x1b9c03189050bf2))))) (q (q (q (q (w 0x1f6a12ac6350146 0x3d40e9428f8526 0x256a196cc1f0a7a 0x1c0c37e895904aa) (w 0x216c2ab42558146 0x1d9c0ca862d0ef6 0x256437d80b28837 0x9544b087650836)) (q (w 0x2ce05186e70bf2 0x14e212ac5550e75 0x94c1ff8b5113b2 0x15ec2da8ab51292) (w 0x151412a441b90b2 0x2fe40e1827d042a 0xc4418a891911de 0x18c4828b0512ba))) (q (q (w 0x1d6c1e282548913 0x1bfc269895b0836 0x28c0318905042a 0x12de059895f0912) (w 0x21ac3ad841b12b5 0x18c48281bd078a 0x28c059895f0912 0x252462f88ee8837)) (q (w 0x24142bd85b504fa 0x6a41e0427d80c6 0x106c12a83c3075e 0x1cec051828d096e) (w 0x257c13e875b06ea 0x9641a643af8166 0xa5461782cb0186 0xd6c1ba892b075e)))) (q (q (q (w 0x18c482827d0eb6 0x2ce059895f0912 0x2ce05983e11275 0x134c00642599656) (w 0x2e0213ec28d0352 0x1b8452989fb0b76 0x28cc05143af8e3a 0x258438585e48787)) (q (w 0xf0e05185c90786 0x1a2432e82bf0b89 0x194c4ac802f05ae 0x124c4ad8a890e9a) (w 0x189434b81bd1542 0x257c12c857b0786 0x2cc362871d075e 0x18c48285f910b2))) (q (q (w 0x2d0c48c40638146 0x2ce3ed854a8147 0x18c4ab8b430ba2 0x96614d83950002) (w 0x179a15fcca30bcd 0x24ac6518bb9198e 0x106e66382be8787 0x21643b485d10b9e)) (q (w 0x257a244c06312ae 0x9fc13b44b7942a 0x256c1ae876484ef 0x9d61c7827489a7) (w 0x2f32167c42f059d 0x12244af45458706 0x36a416789590a8a 0xc0c4958215054a))))))) (q (q (q (q (q (q (w 0x2584732838f0636 0x231a167c919013e 0x256c5838959085e 0xc1c3b386e7059e) (w 0x399410a838f054a 0x246418d809f12c2 0xe3c5838960813f 0xb3e082815914a2)) (q (w 0x1b9c3b689df0591 0xb3c5708def12c2 0x27c0fc831b00c6 0x246410689591232) (w 0x28544a4409f813e 0x181c59882c8859f 0x12261ae898e8593 0x165c12d82410ab6))) (q (q (w 0x21641c889a9166e 0x255c5dd80150d22 0xae4164896100c6 0x27e421895f013e) (w 0x151604f854512b5 0x4dc42c80170785 0x257c4ac806312ae 0x2b4c4b040178a8a)) (q (w 0x5e174809f002e 0x5c04f84b512b5 0xf0e6a4892a802f 0x5c48c896104b2) (w 0x18f432d854512be 0x232a12cc09f12b6 0x96467d81231b02 0x48e04f895b0df6)))) (q (q (q (w 0x4fe28683ff027d 0xb1c0b581671002 0x18ac736877b0bce 0x2af412f88591a92) (w 0x106a12cc06312ae 0x257c031895710b2 0x106e09189590a8a 0x7161b782a70389)) (q (w 0x25241f482590e9d 0x190c32281c5010a 0x24ac04f895b0786 0x48c4ac81370836) (w 0x246403189571776 0x25842a2895f002e 0x59c09f40178592 0x20041b5805502d6))) (q (q (w 0x290a04fc25f0fc2 0x9ec2fd41238736 0x10e45b28a4c827f 0x137467088ef023a) (w 0xe3c0c882ad0c12 0x62440187691232 0x179c12b85d11776 0x2f0c09b8d5f1942)) (q (w 0x255c42c82c912c2 0x18c0008017120a 0x96600b89050f2e 0x2ee409b87091ccd) (w 0x1cd43308b450dea 0x258213dc6e90c6a 0x24ac14a827b0592 0x18c4ab8017120a))))) (q (q (q (q (w 0xdae12c84b684f7 0x1b5c20e8af100b5 0x4dc27982c10fee 0x258460886f51772) (w 0x257c00b89050e26 0x24ec316892b04b2 0xdac4a4827b12b6 0x142a13dc06312ae)) (q (w 0x14e406585930c02 0x111422084910832 0x7a40f58aa907fe 0x18021e1c62d13a2) (w 0x11418a8e3b1596 0x141a1e1c3ff0786 0x1e2c3c684430822 0x27440f581e90786))) (q (q (w 0x24ac00b890510b2 0x255c582895d0c5a 0xb3c13d83ff00c6 0x78213dc25912be) (w 0x2b6c5e68a2f0ad2 0x18c26d83750452 0x9644af836b04f6 0x1c346b183f48453)) (q (w 0x7f457785d10992 0xa4c18882f103f6 0x65c4b08919095e 0x8a41c783a90746) (w 0x216413d836b1292 0x5c482806312ae 0x1c3a114cb0512ba 0x18f41c78197137a)))) (q (q (q (w 0x53c12588ca84b3 0x208c159835306a2 0x2c7c6f58550829f 0x1aac35b805d047a) (w 0x40c1a98355048a 0x19f433c8131033e 0x14b4079811303f2 0x4c6188863d0a4a)) (q (w 0x4c4217842d029d 0x18c149831104b2 0x2c144ae8017120a 0x4c61ba822912b2) (w 0x2ca0cfc2ad1365 0x4c42e8892b072a 0x1724031895712c2 0x241414982290d22))) (q (q (w 0x12d448c423d802e 0x8a44ac8b67047a 0x1804608423d8b92 0x6ac495893b18b6) (w 0x256442c862f05ba 0x9ee00b89050452 0x27441a6811f1275 0xcfc22a81e905a2)) (q (w 0x246414987db0e6a 0x256442c862f04f6 0x252400b89050452 0x174411e895b04f7) (w 0x2d744ab89610b9e 0x8a44ac85c900c6 0x3c44ac423d942a 0x366429642cf8452)))))) (q (q (q (q (q (w 0x23bc10681051b66 0x257418883151232 0x256400b8905160a 0x172411e834d8452) (w 0x12c0938c34847b 0x8343b482cf04ea 0x8f411489590356 0x8a44ac8b5d12c2)) (q (w 0x1bbc50a827a824f 0x4c44ad876518de 0x49c48c8b431256 0x257400b8905069a) (w 0x2d744b0823d160a 0x13a093c22912b2 0x18c31e86fb00c2 0x2ea2027c22912b2))) (q (q (w 0x28c49541318d8a 0x1ad41e883750642 0x258411e81a9033a 0x8a44ac81270b9a) (w 0x17dc3418b9a8147 0x49c2e680630146 0x24aa051c22912b2 0xc11489590032)) (q (w 0x28c4af8017120a 0x49e16e89188033 0x95c19f823d9776 0x32846af8bc31256) (w 0x1da43b2827f0006 0x5c482895710b2 0x256403180a312be 0x25842fb84af0452)))) (q (q (q (w 0x662e480630032 0x93c5478d6b029d 0x90437384d30d06 0x357c6508bc30eca) (w 0x8a44ac895710b2 0x6a40c2808d0b92 0x18c001892b0032 0x5c48280a312be)) (q (w 0x53c2fa8960829f 0x76c3b240198032 0x17445538764829f 0x49e147812683b7) (w 0x53e0a785cf067d 0x95c001892b047a 0x21644ad80150082 0x5c482804f1786))) (q (q (w 0x28c4af822912b2 0x24ac093806312ae 0x411489590006 0x28c4af8017120a) (w 0x45ae89608003 0x611489590032 0x1a2200bc2990695 0x243d1401987e2)) (q (w 0x96c12f86568013 0x13d406a87ad055e 0x106283850d0e5e 0x1412027c23900e1) (w 0x141c940638e5e 0x28e514829b0156 0xc7c0848d8f0615 0x4a44d986410c7e))))) (q (q (q (q (w 0x1c1dc40d5855a 0x202003c1ff039e 0x1acc14340818c8a 0x73e12b8d54824f) (w 0x8a623384610c21 0x24ca11ecb0512f9 0x127435f4275960a 0x35ac531427b8956)) (q (w 0x3ae25580ea84ff 0x321a05fc12b017d 0x69c294412b83b2 0x15fc2b141a78a4a) (w 0xb6443341d98ace 0xb662f58000859f 0x8f216ec9b918d9 0x17345ae430b8592))) (q (q (w 0x142406785d6869b 0xed44f643518a0e 0xb04415436b8496 0xfa6159876e8727) (w 0xfd6250844d09dd 0x158a208c59f0a59 0x3945ff441b8282 0x12f437c44418a6a)) (q (w 0x11160fd8b03149a 0x1136042873f0d5d 0x241a230c46b0ac9 0x2ba255c90f0b02) (w 0x2be2af8565031e 0x89e11383310095 0x25ba00cc0190a25 0x2c1447b44b7960a)))) (q (q (q (w 0x134e582890c897b 0x154226dcb0512a1 0x2c144a144dd960a 0x1416582897a89df) (w 0x25d22a2cb051241 0x2c144344551960a 0x158658289668aab 0x388a2b2cb051015)) (q (w 0x2c143f74567960a 0x15fe5828c4c8ad3 0x12a22ddcb0518b9 0x2c140c544a9960a) (w 0x171658286368317 0x32422e6cb050f09 0xc9c18345eb960a 0x112421845f3820a))) (q (q (w 0x21ca224c52d0986 0x1a0c52584c38e6e 0x3841f586c28beb 0x17cc142828d0e6e) (w 0x345433882090666 0x2199c105155e 0x9f429643eb8af2 0x1cdc070842d18aa)) (q (w 0x8361068d7d0612 0x213ec5750001 0x41410643098ae2 0x15c624985f4841b) (w 0x136a2bacdfd0479 0x383427745799bf6 0x11b623682748be7 0x276a0dcc2c90371)))))))) (q (q (q (q (q (q (q (w 0x283c2aa45f594a6 0xc9e193820c8bf7 0x2e8a303c6211521 0x1a3462246158c7a) (w 0x18e61948cb68c6f 0xaa2212c7050849 0x1641e542a98e6e 0x3be18d80ee8c8f)) (q (w 0x2e0a32bc6430d79 0x19c4701465f8756 0x15be012856e8cd7 0x4d22ebc0270bad) (w 0x1a0412341358d0e 0x19e63468776848f 0x20b2065c0230195 0x60c0f0467d84d6))) (q (q (w 0x7863548c248307 0x19ca343c3290d81 0x1a3421046738aa6 0x14466af85108843) (w 0x2faa34bc74715d9 0x32341fb46a18d8e 0x66e194819a87ef 0x2147c311051d)) (q (w 0x11fc000447788ee 0x11be237800088ff 0x22f4c5e90001 0x1684000447d88fa) (w 0x168e2d180008b43 0x22d2c5a50001 0x176400045a78b4e 0x176e2ed80008bb3)))) (q (q (q (w 0x22eec5dd0001 0x16bc00045ed8bda 0x11ce23980008b5f 0x22d5c5ab0001) (w 0x534000415382a6 0x16c62d88000829b 0x22d6c5ad0001 0x11e400045a98b52)) (q (w 0x52e0a5800088f3 0x20aac1550001 0x15cc000415182a2 0x62bb80008ae7) (w 0x12020adc55302b5 0x154c2fb44818aa6 0x154e2a985c28aef 0x19f2133c63f04cd))) (q (q (w 0x1940c145c380ca 0x60e278879e80cb 0x66a1a4c7310691 0x1ccc057419b8d06) (w 0x6be34881ae815f 0x2aba2fbc5a10611 0xa240ac467d8ce2 0x2f8c00642898716)) (q (w 0x19ea354c5370ce2 0xc47c467b8416 0x1aae15c831508da 0x1abe1868d2515d5) (w 0x190c1f743b18762 0x18d437589f087df 0x1ade06385d68d67 0x235cca1509b5))))) (q (q (q (q (w 0x1cd235ec3091b5e 0x1ae450146c18316 0xa544ea84d28d73 0x1bf62c98bf48dd7) (w 0x1dac08b85af0ea9 0x17ac31789cd0d8a 0x8f435c86c50dd6 0x45e50185510592)) (q (w 0x30c22accb030ab1 0x15141ca876b0dce 0x13ba375c23d0d8a 0x27ea384caf714ea) (w 0x1c2e3ab87550b5e 0x15f43848c4b0979 0x1584362870b09e2 0xe0c0cd46eb8dd6))) (q (q (w 0x17b42f4800c8e13 0x1bac38484d28e1f 0x280c16486b9022e 0x172c38541178d8a) (w 0x1b1408b8561047a 0x33fa08bc2c91406 0x30c46c1875b0e0a 0xd743b346b986ea)) (q (w 0x1b145d482748dd7 0x184a08bca03022e 0x4aa309c08b0256 0x1aa095c8630c3a) (w 0x172c1cb47098b5e 0x1c262d887088e27 0x1c9a113c2270995 0x17b4301849309ae)))) (q (q (q (w 0xfc428344cb8b92 0x4e609c85728e3b 0xc2e1858695131d 0x1d6c5a485691759) (w 0x15a4244823c8ad3 0x58409e835b0482 0x1b1418583410676 0x4f636586c90aaa)) (q (w 0xe3c1ca879d0479 0x1544362870b027a 0x45c0c582750a8a 0x58618784bc827b) (w 0x62e6bd84eb0c19 0x141209ec13d1405 0x4c609e80ed0262 0x4f60a985dd0ae5))) (q (q (w 0xc2e27385db0c49 0x1d52187c4cd0611 0x1d6a244c9fb0b72 0x19c41d584890c1e) (w 0x45c09886c51406 0x13360de84928913 0x139c38281811405 0x29b45014569822e)) (q (w 0x88c18789c28c1f 0x1fc6368d5309e2 0x14dc06884ef0096 0xf1c30f84bd05f6) (w 0x13ac0de81c3078a 0xe0c4fd825509a6 0x122408b86c51406 0x1fe08b860f0262)))))) (q (q (q (q (q (w 0xc3e2d185a700d5 0x9d42b48a7b096d 0x2b7c1d1821509a6 0x4c403f8551079e) (w 0x45c50185a509e2 0x31241c484d28263 0x169409881c3097a 0x4c608b857b1406)) (q (w 0x1b14098875b1405 0x217c501407f80fe 0x45c03f84db0d8a 0x45e31f867e80ff) (w 0x15ca098cd3305c9 0x2c2c18242e582aa 0x34742d243059caa 0x172455b43838af6))) (q (q (w 0xf1e0a680008713 0x1b8452989fb0645 0x124a2b4c72d0913 0x16c413860f8376) (w 0x8b40eb83cb07a6 0x19fe03d80490d1a 0x23c2728cf90265 0xc48946e18d1a)) (q (w 0x4cc38281348e77 0xa2e03d868d0516 0x75c6a98b630cfd 0x1a3403d8049045a) (w 0x75e2a28aeb061a 0x2e5a18cc3190af1 0x1afa045c08b011e 0x40a9834710d6)))) (q (q (q (w 0x16043628d6b08ee 0x1d3c3a689130af6 0x23f44d485c50006 0x1cea1a3c92306b6) (w 0x5b40e180cd032e 0x2bac49183471236 0xc62066c54511fa 0x128c52e8043185a)) (q (w 0x27ec1c284d70942 0x2bac18680cd0ad2 0x10e0eb85f30a8a 0x1e2c1e18a15122d) (w 0x4dc5dc86f5058e 0x17cc48e884911fa 0x15e2066c54503ae 0x249416c8a151886))) (q (q (w 0x244c0eb85f3019a 0x1892066c34706ea 0x179438884e70766 0xc6657581c30762) (w 0x3004710885104a9 0xdd45298a6d09d6 0x34e212ac9fb070e 0x2ce40e18aef0b92)) (q (w 0xc642ba82551246 0x33448d816d0386 0x2bac1ad80430d06 0xf4c021c54511fa) (w 0x2cbc3b340cd861a 0x294c4db416d9246 0x6fc2bd838f02da 0x135c1e5854515d6))))) (q (q (q (q (w 0x15ec06681ad0c16 0xc340218eb31236 0x24720b6c54515d6 0x21242e885e71862) (w 0xd1e23b83088633 0x92c03583858e1e 0x2d142e28a63048a 0x135c3938683123a)) (q (w 0x6cc57183190c12 0x212465082570f7e 0x244c18a8bc31abe 0x5b404e89230006) (w 0x10c759891b11fa 0x75c2f98aeb061a 0x9dc1cf43878a8a 0x1d942e28a69032a))) (q (q (w 0xc373886b0ece 0x32845e182410fca 0x16046af884911fa 0x246c0b6809d1246) (w 0x2bac18680431d66 0xb1459b42778a8a 0x1b14550874d0b8a 0xc6457742c591fa)) (q (w 0x1efc0d98ae3070e 0x357c4248ca104ae 0x248c16283151786 0x246c47e816d013a) (w 0x2bac18680431d66 0x6ce2a281d70be6 0x75e2e585810e31 0x6cc43582770721)))) (q (q (q (w 0x248c0eb81bb037e 0x3acc48d816d013a 0xc54575830d0086 0x10e066854511fa) (w 0x10e02182c91249 0xc2204ec53b0d9d 0xc3c066c47d0bb6 0x6ce237830882db)) (q (w 0xe541e48d6b04e9 0x9ac75b4277871e 0xc660018274858b 0x19421c3c53509b5) (w 0x58426943b18afe 0x8b20b0c04315d6 0x1243468a5d04d2 0x99c51c8b9684d3))) (q (q (w 0x12da133c5350d06 0x2a842e28267160e 0xf2c19181bb071e 0x9a42bf83f107a6) (w 0x30b2133c30d02c2 0x9a42bf805907e2 0x15d4133830d02c2 0x3fc01e852684cf)) (q (w 0x99e16482668647 0x7740458689096d 0xf043d582251aa6 0x6a427387210e2a) (w 0x188c31486e51ad6 0x70c24486c519aa 0x3acc02c82c5185e 0x58418682670a76))))))) (q (q (q (q (q (q (w 0x1b1455e838680b3 0x15840b084890a0a 0x22bc2e2408b80b2 0x14520eec2670d8a) (w 0x172c2d68309197e 0x39413b87690b92 0x77436c8aa1037e 0x158418682690086)) (q (w 0x58402c85750116 0x22c55e85788117 0x58424485050d8a 0x16616480590ac2) (w 0x1964319825b0add 0x39428d408b8ca2 0x143cd821881cb 0x2cdc12d856f050e))) (q (q (w 0xfcc0728aa10b8a 0x165c2bc808b07e2 0x1d346af8abd0af6 0x1b1408781d70e96) (w 0x211418682690be6 0x24440b08489121e 0x16402183110592 0x241c5aa8eb281cb)) (q (w 0x164188890f01ca 0x10c18686c50912 0x9e4037405982c2 0x32ac3b38a29031e) (w 0x23fc3b48b7d0676 0x166c1858197088e 0x2cec3a7857b092e 0xe3c12a890f0e9a)))) (q (q (q (w 0x24440b086af0386 0x10c18888450592 0x344448340e58af2 0x15e4021831101ca) (w 0x16bc09c8b7c831f 0xe543b485c90b96 0x243c4fd837511fe 0x24440728907031e)) (q (w 0x39602183110592 0x2c843858d0511fd 0x3acc48382c91222 0x4e4688890e8273) (w 0xc340728eb3120e 0x10c188805902c2 0xa2c02d40e58af2 0xe6c36983be831f))) (q (q (w 0x1d9c5dd84970b2e 0x584087874d0e9e 0xb244888907108a 0x16aa0dfc0430622) (w 0x243c1ba875d172a 0x241c4c788ff037e 0xc44164891100b2 0x1aba0dfc0e50086)) (q (w 0xb244888767071e 0x6fe0df80430622 0x168424086431359 0x98c35f8cbf185a) (w 0xbf4273882f00d6 0xc340e187291d66 0x2f6434686e700b2 0xc4416489110d06))))) (q (q (q (q (w 0x58429a81bf0086 0x165c2f341dd81ca 0x1d343a78bbb0da6 0x9540ee890684ab) (w 0x24243798a15121e 0x211416489110d06 0x6fc07280430622 0x1640df86e70e4a)) (q (w 0x2e7423b806a81cb 0x190c6bc41bf8d76 0x14d447f88bb037e 0x9042e4815d06ca) (w 0x43c3a486d300ea 0xefa03ac907108a 0x1d2c4e7859704b6 0x7761758766837f))) (q (q (w 0x6fc03a86e703c9 0x1dec09b8bbb058e 0x285448781d7005e 0x241c4228059021e) (w 0xd6c18681611d66 0xc44164891101ca 0xd9404f40758086 0x1b4c1638241037f)) (q (w 0x2af43bd81371776 0x4e4487802f0b22 0x211402c80750af2 0xc340b08eb3120e) (w 0xb2448880e506b6 0x37ba03ac0430622 0x1d42e2881903ba 0xc4416489111212)))) (q (q (q (w 0xc3409c40758086 0x58402c80e506b6 0xc8a09cc0430622 0x24443b485c90a6a) (w 0x1a0c02183110592 0x24441ca816100ea 0x77602183110592 0x4d609a808d0dc1)) (q (w 0x2bdc3978e6d0081 0x164409a85f307fe 0x43c1868eb3120e 0xd6c422805902c2) (w 0x4e4487836500ea 0x15e407280430622 0x2d7c349404183ba 0x3941ad805902c2))) (q (q (w 0x13145b840e580ea 0x1a0c2498727026b 0x3941d38197085e 0x23fc03a805902c2) (w 0x10602183110082 0x202203acc6b04e9 0x35ac1f440e58566 0x11fc23b8197001a)) (q (w 0x18f404086bb08fa 0x2746bc41018202 0x19d4103853b0ce2 0x134a04ec63d0c2a) (w 0x115a09cc5050632 0x2c0c331866103fa 0xdb415787e283bb 0x5820f2c5930b1e)))))) (q (q (q (q (q (w 0x1e9a131c059031e 0x1fc2e284d30c6a 0x1412133c041096e 0x10418682671642) (w 0x1fc50a83b084cf 0x14142e284b70c6a 0x99c13a80030082 0x99e020826309a6)) (q (w 0x124c26c85e31559 0x1a0c61787250466 0x9f45e885788467 0x128c0d481a1185a) (w 0x43424984c10942 0xa4c618872d1036 0x1a0c2e2826309a6 0x58402c82670466))) (q (q (w 0x9de0218041061a 0x9da13cc0030a09 0x1641338c310c1e 0x10bc09a426782c2) (w 0x9de3208b28826b 0x31441278c1d0f1d 0xbae3418233058b 0xc4636981eb0ca5)) (q (w 0x4b45dd81f700dd 0x2afc2e58d5f026e 0xfba037c5050aaa 0xd14050847f1306) (w 0x293c58184170832 0x11fc32186ba825b 0xcfc65082568677 0x357c5e181231776)))) (q (q (q (w 0x15540218561026e 0x144282857509a6 0x98c13382eb096e 0x104186816100b2) (w 0x1b7438f82248087 0x14ac3068dcf02fe 0x13642f183a70176 0x30bc759886b0dfe)) (q (w 0x1ec407c417f8a76 0x74e0e9833d173e 0x1ca42758d6b0631 0xbac0218eb302fe) (w 0xc3413380510a0a 0x104269805902c2 0x9f2020c2c904c6 0x43425181a90342))) (q (q (w 0x10e0dd872d1036 0x53419d88bb02a9 0x1914321877280a3 0x35c404240598e6e) (w 0x1a34025410d8556 0x11a20b0c223044a 0x5fe351869f0dde 0x35ec36d813b07a5)) (q (w 0x15820ddc5a3061e 0xc22131c0ed157a 0x26fc0ba426788fa 0x1d6413583090ae6) (w 0x38c58c41758eaa 0x16fa071cc371796 0x3ada135c1c30b72 0x15fa135c26b13f6))))) (q (q (q (q (w 0x18d432883f119e2 0x136a18cc69100fe 0x13bc18c85b516da 0x12dc348807f01b2) (w 0xe1e40e84ee8633 0x136c1cdcb6d09dd 0x109c383888e874f 0xce639983388767)) (q (w 0xefe0e1854705f9 0xf4e0fc8ae10ac9 0x1aa1f7c4730109 0x7342b744578812) (w 0x26e297809a839b 0x11a62ec8cc10611 0x146028815310d5 0x1aea240c4770002))) (q (q (w 0x14b223ac64308ea 0xed41db81091aba 0x190409480d50c7e 0x73c30440d58252) (w 0x5e14b8016839f 0x31606280f50231 0x2de20980b71341 0xc221dac1950aad)) (q (w 0x1bda250c5d90b4a 0x1f2c0e543938726 0x13163988293053a 0x3226cc4f10b09) (w 0x13c471d452b8bba 0x1cd425d89d08a8f 0x7460e881fe8acb 0x4fa2bac5d90a49)))) (q (q (q (w 0x120c13e413f832a 0x195416189cc832b 0xffc31784f10a16 0x245448b891f11fa) (w 0x14ec441427d8c0e 0x398444385750a5a 0x16942ec84a10ae6 0x19440ae84848907)) (q (w 0x12863628a530ca6 0x141c12983f90195 0x15e62bd8ab50706 0x161627885890cd1) (w 0x13642d5c2d70481 0x34044e045af8b0a 0xa6457082290fa6 0x2d4416b85850b5e))) (q (q (w 0x8a637484f10e6a 0x23cc2d7c6370cf9 0x175c25d86548b6b 0x17ec42244bb8532) (w 0x946a288448b73 0x12a2011c0270046 0x307c05180f3021e 0x16ae4ec85aa804b)) (q (w 0x4140fc81f30a59 0x132417641f38716 0x25945a2896285db 0x142c1618dd68993) (w 0x110c39a82990bae 0x7cc144870e8587 0x18bc5a882c283e7 0x2e52144c5ab05ae))))))))) (q (q (q (q (q (q (q (q (w 0x42161c94b1022 0x309c00540118b1e 0x115419f400b8e66 0x18b409b8b510e6a) (w 0x337c1ec868e8b57 0x44283855f03ee 0x172c2788b73097e 0x1ada1ecc57d0023)) (q (w 0x57c23045bf8dfa 0xa6c00587b90ffa 0x14244ee84d90e6a 0x2e278850707f2) (w 0x57e06580630599 0xb362c289dd0511 0x17320eac1fb03a9 0x118625b85450526))) (q (q (w 0x1ebc19f80f90b81 0x2c8c28b450986f2 0x194462989028b0b 0x1d6a2e0c7310526) (w 0x1716362864f15ea 0x25020f7c16f03dd 0x5d22e6c78118da 0x2aa2eec5a50bb2)) (q (w 0x1d041bd8c1f01ea 0xad644182b48157 0x51439b85231815 0xeac32f88b7030e) (w 0x69a0a2c3210ce2 0x282a0d3c739085a 0xdee4a582ef0776 0x284a291c8870611)))) (q (q (q (w 0x23f4473891501a2 0xe542e480248bcb 0x245a012cb43131e 0x2aa449345f38bca) (w 0x1e0450945fb9252 0x54c00646079282 0x182e38782670ae6 0x2c5a306c57b0ae5)) (q (w 0x316c144460f83d2 0x318427981d28c6b 0xa6c31686f50e6a 0x23b418a890283a7) (w 0xe8c00f88368c6f 0x23d200fc32106ea 0x2e544b24641862a 0xcf425285568c9f))) (q (q (w 0x198e31682608cb3 0x258c4a68c2111e5 0x19fe1f88bee8cd3 0x1542347c14d0819) (w 0x1c540b481b108c2 0x5a626982d9069a 0xc84193804b1539 0x1a4e31785cc88c3)) (q (w 0x1a7e48f82611215 0x141c13085890395 0x9f410c89d913ba 0x245213ec4f107fe) (w 0x1a7c13e89011602 0xf3a13ec4f10d26 0xcc411943cf832e 0x9f42ee469f8912))))) (q (q (q (q (w 0x1a0c06c846100be 0x185c293427d8d3e 0x1b142e285c91b06 0x195420786530ed6) (w 0x3cc0fc822703ce 0x2b2c29e8c1f0e82 0xa4c494862f05ae 0x253c47683bb122e)) (q (w 0x255442a890305de 0x10402f834d04fa 0x1a7c34180d908c2 0x1c24546409b8136) (w 0x9f638586e314a6 0x98448d8c4b11cd 0x241c6208900881f 0x9f42788693081e))) (q (q (w 0x9f6341846100be 0x17762788c170c9d 0x24444bc83bd1249 0x1b9c24980430bba) (w 0x1ae461884c1088e 0xd3413e84890ad2 0x26c341846100be 0x2d0c2e880248087)) (q (w 0x255417789171252 0x118402080431296 0x10e04d8683069a 0x121401080f50235) (w 0x164c28587ed03d6 0x17e0688ac10b1e 0x3d654386b50951 0x124c395888f18f9)))) (q (q (q (w 0x109c41d89fb01ea 0x26c3418043023e 0xeb41e84043942a 0x151c47d409b837a) (w 0x3d64888955103e 0x1dd208dc3190aa1 0x15ec1c1850707fe 0x13c439a844700ba)) (q (w 0xbc451e832c84fb 0x23b449484471866 0x253c1dd8917129a 0xc66020876105de) (w 0x1cd436285c10be5 0x27cc18c84f104fa 0x3643a98a890906 0x1904485427d8086))) (q (q (w 0x79c0fc81608633 0x240448489d115c2 0xe0e2788832869b 0x15e4114805d125d) (w 0x13642788b511822 0x13c406c85cd069a 0x1761908a8913e6 0x2bda114c375065d)) (q (w 0x10641a282410b12 0x1b2436584f10f42 0x2114480890916da 0x11b414a82a30542) (w 0x46c1d7805d0632 0x176190822901b2 0x60416f83c50c49 0x17400682fb09ce)))))) (q (q (q (q (q (w 0x26c1c182910cbe 0x17144e7405d8642 0x88c30c81e70caa 0x2b8420b81f90a4a) (w 0x18dc49482950f42 0x240c177894f129a 0x46c544804b00ba 0xc8402180d90ea6)) (q (w 0x5d202ec27d028a 0x9f40a2805d0b4a 0x46e0b4823c80bb 0x516250859d0eb5) (w 0xc5406885a509ea 0x207c47d80f51c76 0x2a2408d891112aa 0x10c164875300ba))) (q (q (w 0x1761358a1501b2 0x3663e4862d0cd1 0x103c4838c431201 0x3661bd84f101b2) (w 0x13c425982dd1279 0x46e259890681eb 0x1b9c1c78475030d 0x252c2e58b950ed2)) (q (w 0xc8434d89fb01ea 0x1b5c02e82c901b2 0x36636b870b0086 0x10c16480f50585) (w 0x154207ac0d900ba 0x5a62bf807f115e 0x1b142508c610bc9 0x5d60218a890e16)))) (q (q (q (w 0x2f646308bbb03b9 0x241c48088fd1212 0x2a2402e89f302ea 0x16c458441758086) (w 0x1494443830907d6 0x7c4ef870f0a4e 0xeec58341818642 0x5d4177894f129a)) (q (w 0xb2406c80f50302 0x36602e84dd0086 0x18b427a857b0289 0x38ec1be831501a2) (w 0x255440f88fb12e6 0xb2406c823d1222 0x20ec1ab40d98086 0xa6425040f58d1a))) (q (q (w 0x111c5d4811b028b 0x46e2788a890e6a 0xe3c50581470e69 0x46c190801f0796) (w 0x10c544805d09e2 0x17402182c90586 0x3d4346883b13f6 0xa3462b401f81b2)) (q (w 0x16c38d875b1412 0x16e346883b13f6 0x27ec00f87090eb1 0x16c371868d1076) (w 0x10c02e80d901ea 0x30440f2401f8592 0x1a2416b82cb09fe 0xc5406885e1028a))))) (q (q (q (q (w 0x24444aa88fb12e6 0x25e44b5823d10e2 0x1b14529815d003e 0x36407a8a8900b6) (w 0x17402182c90e8e 0x258c331891a803f 0x3661ec805b920e 0x3764b1814701b9)) (q (w 0x36606c8ce107b2 0x27ea08dc4890e15 0xeec0c383cb08ea 0x2e543b486e7071e) (w 0x3644a582ef0b96 0x1a4419884890592 0x10c02e801f0236 0x251c621895481b3))) (q (q (w 0x46c06c896b028b 0x7c02e82c901ea 0x3d633c818e81b3 0x5f43858b9500b5) (w 0x1c2c5ca80dc80b7 0x3640be805b19c2 0x17400f84890086 0x252c5ca870a80b7)) (q (w 0x174021817d00b6 0x10e00f848901b2 0x251c4aa8c430e15 0x122407a804312d6) (w 0x285402e82c9003e 0x11543c6401f9086 0x119c30d40438786 0x157c5b98219014a)))) (q (q (q (w 0x13c4353878919a6 0x1bbc0fb8a0b0afa 0x1d9202dc5cb0eca 0xa2202ec5cf0dde) (w 0x123432840a58e1a 0x340de83cc81b3 0xa642eb40dd832e 0x3d639a8b7f052e)) (q (w 0x15c208dc2890c0d 0x3d20a3c3210136 0xb44221850b0692 0xbbc49440f581a2) (w 0x5f61b983ce82eb 0x243c0768c831551 0x240425a8181803e 0x3520c7c6211206))) (q (q (w 0x18d449a81830bb2 0x25dc47c831501a2 0x90206ac01f10da 0xe4402980f581ea) (w 0xd9c1b48607003a 0x14e07683150e9a 0x14c47a881d11d5 0x12d431080d501da)) (q (w 0x253c0cf892880a7 0x21544a985bd0006 0x7c2fc818f00a6 0x3562ec898c80a7) (w 0x3b40c08ab91202 0x23fa0c7c01f121e 0x116c0fc87930e82 0x18f437d8683151e))))))) (q (q (q (q (q (q (w 0x244448188fd031e 0x87a0c7c0530082 0x276416b8b6103de 0x13c42ec898d128a) (w 0x23e414980d10e6a 0x21b449189771726 0x46a0cfc01f0bf2 0xda455c85d9131a)) (q (w 0x67c07685b90e9a 0x46e0c780530082 0x14346ae81510c19 0x314454786710306) (w 0x344341861504ee 0x18437d88f90c76 0x1664286419f803e 0x13d422184850482))) (q (q (w 0xa4434c80630e6a 0x328435682d10e72 0x18f406880410b72 0x105423f811680c7) (w 0x29c47481010f26 0x67c03188410006 0x1bec31e818f00a6 0x5d2029c11b00c2)) (q (w 0x14c4a980638006 0x1c72029c01f031e 0x15d44d284f10b0e 0x1a04213853709da) (w 0xb442798610822f 0xa4c6308735003a 0x20541088154803b 0xc242b9813d150a)))) (q (q (q (w 0x16ec2ec8ea50d06 0x34402085510306 0x51c2698505022e 0x7c02984bd09b6) (w 0x2a3c3c985ba822f 0x1bec25a80410d06 0x12f406881170c7a 0x14c28284d309b6)) (q (w 0x2402029c2c9003e 0x243c0c08391006e 0x149a01bc053003e 0xf413081178bb2) (w 0x1a0c19380ff1246 0x46e00f853b1726 0xf408b85b9014d 0x43c341832701fe))) (q (q (w 0x14c01b811b0a76 0x1bec341809c806f 0x240a01bc053006e 0xdc029c95300c6) (w 0x32d40844037803e 0x166c12d845e80c7 0x1d343b387650cc2 0x3b45ec8391139e)) (q (w 0x1dec01787c9108a 0x27600f8909121e 0x1954344825d0399 0x45c20f806281ff) (w 0xd7a031c4f10aea 0x2a84373886b036e 0x46e1f08b890d8a 0x7c01b890f013a))))) (q (q (q (q (w 0xc9439441479222 0x26c0b0886b0412 0x6060f381758642 0x24041ff86890d8a) (w 0x1cd45bf84c4831f 0x33c5b0419f95ee 0x1ccc29e85e70b36 0x63c02088fd033e)) (q (w 0x97404e884511ca 0x30ec1ff868913a2 0x242448087c9121e 0x1504311409d803e) (w 0x29c2ec81c31d6e 0x51c04e810f0a76 0xdc48788451222 0x12ec39a409d803e))) (q (q (w 0x1ab473682410886 0x3d447940cf9942 0x1cc4316804d05a6 0x1ab45a880cf0e5e) (w 0x23ec18a80f59942 0x15d20a3c97f10e2 0x8bc4bb8417059a 0x71c0e8418f803e)) (q (w 0x1f343f88cf5149a 0x142c14c83f906f2 0x18b4068886d0e6a 0x6de00f831516a2) (w 0x10cc42d818f00c6 0xc5431682e90a6e 0x19c2031c01f12e2 0x13b473086290be2)))) (q (q (q (w 0x23e20e6c537031f 0x3d2031c01f00c6 0x18b43d340f593e6 0xc541f085b50d8a) (w 0x7c0a3806301ea 0x12143e5850c80c7 0x1e2c0238835050e 0x2f7c22181eb0696)) (q (w 0x10ec5a88c6109e6 0x34431682930e6a 0x21b447c89711246 0x10421980f5003e) (w 0x11e04e803700c6 0xca031cb51019d 0xbcc22e841f1526 0x1534276868d0092))) (q (q (w 0x347c0224033808e 0x200429c84b102de 0x180422180550f16 0x7a40f585650e66) (w 0x25c4316804593a2 0x17e443689450c76 0x32840654047803e 0x18cc3188c6d02e2)) (q (w 0x24fc1ff80450e5e 0xccc475404590c2 0x10418a860101da 0x145a88cf70936) (w 0x18b44f980cf0d5a 0x2740198047008a 0x142019c5f9006e 0xca022c14d1542)))))) (q (q (q (q (q (w 0x106421e40338592 0x20141a284df07e6 0x14a023c0570482 0x22dc33e4049803e) (w 0xcc0244051820a 0x328435684ba8067 0x175a04ecb510e6a 0x12f4068850b0d5a)) (q (w 0xa5c39985050b5e 0x7c14985450532 0x134c2828ca109a6 0x2d441a540f5803e) (w 0x13d42798e6d050e 0x18b4282855516ae 0x141426986ad003e 0x134c2828ca1003e))) (q (q (w 0x175c2864147803e 0x3d40a3417189ea 0xcc01b84db096e 0x51e198826881eb) (w 0x77600f86ad0a09 0x7742eb86d30935 0x18b426d85050caa 0x7c15d8299052e)) (q (w 0xe8c13a41dd896e 0x341d58cb083df 0x45c20f84230212 0x13c429b822b0aea) (w 0xc3402081dd16ae 0x12dc26d84d301ea 0x159207ac0370066 0x77631684db0e66)))) (q (q (q (w 0x32a104c62d0ac9 0x32e36986d116a2 0x141410484f316da 0x166c2864211803e) (w 0x5c42cc82868433 0x7a41a5821903d6 0x13d4279821113a2 0x18b428285550412)) (q (w 0x1122104c01f096e 0x1764394833b0212 0x5b410a817a8423 0x21ac10886db0db2) (w 0x13c40b4809b196a 0x82418680410e6a 0x3d4277857f03ba 0x12dc31684db09a6))) (q (q (w 0xce00f8033006e 0xde0e18dc90cf9 0x1dec2f382c7037d 0x2dcc42280611212) (w 0x31943a786d301da 0x243c2c882c91222 0x243c4838abd003e 0x2944bb40f5803e)) (q (w 0x1cc4011809d12d2 0x3d4030801f0e66 0x1340af40a58066 0x794632404d8c62) (w 0x7ac22a8025067e 0x347c147853d03d2 0x23e44918b270e6a 0x18408f81ab1726))))) (q (q (q (q (w 0x279c07a897f12d2 0x47e00f80a50066 0x1320afc6fb0201 0x72026c72f0c66) (w 0xe446b4856b0a02 0x13439a80610356 0x279c08f86ad1942 0x7c01980f5014a)) (q (w 0x6dc47c401d8592 0xa4c49a892319c2 0x25a409b8733052a 0x902052c01f12fe) (w 0x2dcc221848f0b26 0x1cd46b185d10312 0x2d443bd80a50b56 0x25fc4b889690c5a))) (q (q (w 0x272052c01f10da 0x18a04ec7310e66 0x328404e89e7009a 0x18e16480a5009b) (w 0xcc07a8433003a 0x130c22c401d8092 0x7c33c88f8813b 0x47e33c88f0814b)) (q (w 0x5a62c882bd089d 0x32843bd813707d9 0x33c39a81e90a06 0x21043168b730d5a) (w 0x16440b4867911e6 0x3d404e8315023e 0x7418680330082 0x27433c88fa813b)))) (q (q (q (w 0x10407a8315014a 0x14c1648033003a 0x12d447e401d803e 0x95c484833f0fb6) (w 0x1434632816b0bce 0x1b4c368874f0e66 0xffc57b8b7301da 0x24444808591157a)) (q (w 0xb244878845120e 0x1a0c2304053803e 0x7ac0f2850c813b 0x23e459380d11a3e) (w 0x7c491829310da 0x25dc30a860a814b 0x21b42bd85930512 0x13cc28440cf803e))) (q (q (w 0x33c57b8c6718ca 0x9449a80a5021e 0x1a0c04e89231776 0x18ec4b48c4316a2) (w 0x14c436897f128a 0x13400f8033003a 0x296019801d00a6 0x18042d5859316e5)) (q (w 0x18b43bd85650e66 0x1344bf897112d2 0x29403183ff0046 0x7c019801d00a6) (w 0x12d4484404d8592 0x1b4c632816b0bce 0x242c561850d0e9e 0x16441ff873d16e6)))))))) (q (q (q (q (q (q (w 0x211448389111202 0x14e00f82c9121e 0xaec49a80430e69 0x21b458d8ce103d2) (w 0x251418a88f912d2 0x83400f89710c5a 0x14c18a830d11f2 0x134019801d0082)) (q (w 0x8340254043803e 0x3384496406381e2 0x338447540a591e2 0x5a41698601124e) (w 0xc4f980a50b22 0x10c03183150d5a 0x104186801d00a6 0x760248033009a))) (q (q (w 0x15842c880610721 0x12600f85050087 0x13600f82630a09 0x4a41d18643030d) (w 0x1341b0805384ea 0x158419085910e9e 0x3692026c01f0a0a 0x13426940638f6e)) (q (w 0x1ab41688170809b 0x15842c8874f06ce 0x17c052c01f0a0a 0xf2202fc56101a2) (w 0x209c6a984d71792 0x4cc42987270406 0xa2c0a3807b0662 0x1342a2805f097a)))) (q (q (q (w 0x15842c884d30d1a 0x7c02484330a0a 0x12600e84db0066 0x15842c88c5f0979) (w 0x7c277850509b6 0x7c1c88504809b 0x17c59582ea80bf 0x1644269804d0662)) (q (w 0x158426d80490a0a 0x13600f8033003a 0x2bdc27980cb0149 0x134c02684b716da) (w 0x12427785050b22 0xcc00e856109b6 0x16441c84049803e 0x9e2026c01f0a0a))) (q (q (w 0x134029805f803e 0x136c020830d09a6 0x7401980490ac2 0x1f2c12d83d6803b) (w 0x272019c16f0ca6 0x172c3f940498356 0xe5413880b2809b 0x40447f844700a7)) (q (w 0x1b1407686c70df6 0x7c47e890f0cb6 0x1b1424c80ec80f7 0x7c341890f014b) (w 0x1f6c04982008167 0x1f3414d83950e82 0x5f2065c2570ab6 0x1cac03584e70382))))) (q (q (q (q (w 0x23fc48586fb049e 0x94c12d8ca3166e 0x162c2c6874d0196 0x243c32d874b0956) (w 0x2e22067c01f108a 0x33a03bc077099a 0x12447e89110166 0xe3c5d940b38d06)) (q (w 0x93c2a58a7700d6 0x18bc13887db0df6 0x17e401987311906 0x211432d801d09fa) (w 0x243c3a6835b0e96 0x1ac42064033803e 0x152c0a683c7071e 0x93c3ed810100d6))) (q (q (w 0x23fc48587310df6 0x96c6518b370ca6 0x16545dd80cb04a6 0x15ec0b78033120e) (w 0x196c03d874b0e9a 0x7c47e8845121e 0x12448880b30d06 0x282c0fb87888067)) (q (w 0x2ce743867080f7 0x124c69a898f1269 0x1a0c392872d0dce 0x14c42c240cf803e) (w 0x180c2bd872313ca 0x34600f8969003a 0x160c0f5843f0ab9 0x251461586030026)))) (q (q (q (w 0x31bc5a184d701a2 0x21b45ca86e70e4e 0x25a42e582930d06 0x1b140248923019e) (w 0x144a07ac033003e 0x1dc33b86cf132e 0x40600f85f90d06 0xcf411b84650d45)) (q (w 0x7a425280ab0fae 0x25dc32987351866 0x33a412986db1726 0x21b432d80cf0202) (w 0x7c1478c6f0526 0x34c31580d88157 0x7421980d103c2 0x7c4b485cb0d06))) (q (q (w 0x194c0f481d8819f 0x1eec29f84b90282 0xfdc1578241067e 0x34e1f4800c81a3) (w 0xe4c1ad8615095e 0x7ac16b8cfd12ee 0x1a0c37382770cb6 0x59416540d9803e)) (q (w 0x3442c1860502ce 0x33c4a28c2b01b2 0x1b9c54782770142 0x2e545a1838f1c12) (w 0x2ac4b485cb1416 0x3d4341886d003a 0xcc1478c6f0526 0x2ae00f80491246)))))) (q (q (q (q (w 0x89a052c6830149 0x9dc04b8b630416 0x1da4373838f0e4a 0x3204bc6830eca) (w 0x149c19f8a8704de 0x25c2e485d30baa 0x1dc12b80390a5e 0x1d342bd858b06b6)) (q (w 0x8c00e80a50e96 0x259203bcca1157e 0x14c407686a1174a 0x3b204bc0610e46) (w 0x34a052c6c5058a 0x18545c284af151e 0x259419f82590df6 0x95c149828f18de))) (q (q (w 0x162c1ad891b0b7a 0x1d2c3a68ba5181e 0x13f40118097014a 0x1dc6508abf003a) (w 0x145a011c0490d06 0xe4459180778af6 0x184391853113ca 0x2ac0118032812f)) (q (w 0x19c408385268047 0x314430a82771aba 0x2ae34186cf0df6 0x13942a98d070e4d) (w 0x14642498577094e 0x279406f8b230a2e 0x7c03081e1156e 0x3462fc85bc819f)))) (q (w 0x21c44bf801d09fa 0x34e01981b912f2 0x2e944b540d9803e 0x3b406c801f12fe) (w 0x7c011897f0372 0x47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120959836307546),(1,8389091381),(3,54836618126930404372812238834786222119),(4,27203930368168594872877060),(5,262472910405691960556521971742),(6,13825851550),(7,855785096552530079),(8,4685950429615216091221),(9,2515288684753101992690611342573572),(10,68726658179149),(11,1787965339506991108),(12,990910679572381799),(14,1736884),(15,253),(16,342313157051777033),(17,9371986419922542223416),(18,571996005817735583082056441886),(20,68725584134173),(21,4611938249145994944537),(22,69825095778335),(23,8389451853),(24,1062978718233084015),(25,1144041311025168436),(26,1053942376751874084),(27,123707407655065),(28,127008694247631),(29,68726724927533),(30,1044962120498880663),(31,130307631784117),(32,12215287865),(33,8523404678879652020309),(34,129205166891098),(35,17115757750194360836512027514591395844),(36,1892535),(37,13423018121),(38,572025878663094301),(39,405663438806768332667537969678156092948503),(40,15100993689),(41,38387305941907704065220658),(43,1842014031989407748),(44,8670992148869508694197),(45,38387342812895447479697412),(46,69826169806927),(47,8053547061),(48,15772475593),(49,8264997132317723386008),(50,8634071626479874457757),(53,13691617436),(54,1044962119760928949),(55,623960167622286924809788383285),(56,85232590976020240381853719),(57,12550840484),(58,837738258221596725),(59,118761551200349),(61,38386973864503724565020726),(62,222656339492894),(63,15704457325),(64,1071986469458370723),(65,846777897162416149),(66,959373385405841557),(67,13289119903),(68,117111680049330),(69,3984839030880432717852),(72,76170960752396209654300708),(73,486422848375021603),(74,12282257561),(75,127007888842877),(76,2089143),(77,123707407655071),(78,15503786167),(79,960674417293122320165440536628),(80,13020446739),(81,314470319957642904091991719960),(82,8560329704873879642221),(83,562999986904825860),(85,129208120254680),(87,85232664893609171287957532),(89,1058469622457008315),(90,106663500767381),(91,4807510496083836706063858986582165),(92,124257834385557),(93,972878685253345428),(94,819753549076562071),(95,554662728614781525312545210517),(96,7158138430403755819156),(98,2066283063374180982803),(100,110016824868412174943748132),(101,172881389042773800700305295200976478896132),(102,1058469622255837274),(103,628943666177915515272783536219),(104,8301597841952229203972),(105,76776087744997323269193784),(106,127008694149210),(107,8670816494189718904986),(109,873797844385079445),(110,8301962678059180425390),(111,127008828022935),(112,13020618931),(113,990909028359397529),(114,918840989363691674),(116,1013428677709832349),(117,130306625151181),(118,15704498285),(119,113261980065942),(120,15503646856),(124,1252017190694215698),(125,114359813513325),(126,13490364569),(127,31133455759226106886381596),(131,106663500832919),(132,106664910143639),(134,7859186777094421389461),(137,252231819259592726),(138,12752224437),(139,123709554868314),(141,1058469620980113533),(144,123709085360264),(145,69825901027375),(147,188182603630472384435493945348),(149,70729097265500169579045018),(150,529518912249085397642042568213570787926020),(151,8389410861),(152,117571651902212187045191684),(154,8781695141206916980889),(155,69825901371471),(156,138550948823160),(157,1062978719777005729),(158,1013430874988077146),(159,3505232689414258737191),(161,117111680155829),(162,9371900862525074055259),(164,972891882211819716),(165,873787398689087578),(167,7951019039184313195844386435612676),(168,873787398823305306),(169,102815008776282),(170,873801142919979098),(171,12550840493),(172,104465887043737),(173,837756402579759195),(175,1062978720179380314),(176,101166211170456),(185,9371981919625543467102),(186,8707921672410680819864),(188,544969643463712790),(189,1135037411917021368),(191,6693509638619974900721425469423658),(192,8707921672410680721445),(193,1135017063367745556),(195,106665380085943),(196,8523096095),(197,1013431974634102937),(199,1058469622255911113),(202,579423041886041826690633777242),(203,13825990843),(205,129757875765429),(207,309514631640241454975495118852),(211,8523413694329942098072),(213,15503794359),(215,1135023667752558628),(216,17114603733),(217,999920077448519770),(218,1297106518113787932),(220,15772475518),(221,8670983146068032004186),(226,12550840468),(227,56631426072623),(229,242661940177835235316424998916),(230,129207717560521),(231,1967626487858455394482401742913540),(232,1324087980683804711),(233,2576121061004406556806915383558148),(234,405634195730033641538934247168167706394659),(235,572025878663094296),(237,13503588677389030006815),(239,126456052408487),(240,76775349875234927596445897),(241,71939794188730202393526444),(246,1315079681447600162),(247,105015642357818),(249,824258247879614554),(251,8523595823),(255,1324087980348203042),(256,1324114368627269666),(258,584378731052128619432391254164),(263,905332938790838430),(265,1040440927611838622),(266,13825990839),(267,71335294362929936121258146),(275,1044962120566096036),(277,123709555138719),(279,9372081025208846090310),(281,1062976520753447065),(285,1013431975909335200),(286,17046683768),(287,1062978718501462174),(288,1747438439814627332),(289,13020676279),(291,1040445327135023240),(292,112162938224821),(294,1058449279075770522),(296,70730720777161778232909986),(298,314474552710815718219090157572),(299,1769956437951479812),(306,1071985919098699949),(307,1058467972988395610),(310,959370086870974617),(312,571987942693027871),(313,3252549),(314,12483231802),(315,130857454854307),(317,1071985918763180202),(319,71939794188731302173696170),(320,465521978620982868001753358418),(321,22971841336692315527487492),(323,1783467236833591300),(327,572023676820955183),(335,1823999633479925764),(340,8707921657017383936172),(341,13020602547),(343,1805985234970443780),(344,1058448729051619482),(345,13020651699),(346,569520428339910466259796582552),(347,220457316237342),(351,314474552710730139378796167172),(352,224855362748446),(355,213860246470686),(356,255),(359,8670929080880995778709),(363,7181082669),(364,2089050),(365,8117540287062388154533),(370,8191345267310241005658),(374,2089330851116373630843831474962436),(375,14228611156),(379,14499703851815465615364),(382,1013428677710028960),(383,70729097265500169176367258),(385,102816686727334),(386,8523323608043005337778),(388,122060556288090),(389,1013430876330262618),(391,123709890592858),(392,68726053838893),(399,8633950029289935356063),(401,1044962122042900633),(406,172880557788473845234996022732917355782148),(409,129207717257369),(410,9371999958214516793416),(412,3468402267055121195059),(413,1071986469458436186),(414,217708537167902),(415,215509513912350),(417,1135030266232471725),(418,1751936541212688388),(419,1058467972988379226),(421,1787965338231652356),(423,91816133935174),(424,227806659927640986616747671556),(428,1044962122311393487),(430,1751970081485447198),(437,1071985916481298607),(440,10182981076687983411221),(444,1769950939722170372),(448,104465752653981),(450,1058466872469864538),(451,900785903420399701),(452,127007888842847),(453,100617462005913),(454,7969565449225964552247),(456,15704498268),(459,38388006895683750760710148),(461,900785903420366933),(467,954873080219271271),(472,954873080219271266),(473,15503794351),(474,3542202753600092364846),(476,817073675336435017756311044138),(477,9371900854832250650687),(479,123709353992345),(483,990902981246558298),(489,824250549553528939),(491,237712598388891330329757057028),(492,572015433302630485),(494,4631060530),(496,15839535305),(499,314460346836157933512206548996),(501,122059347935322),(503,64382863973879465500647514),(506,71939794139198854373425349),(509,61028600242249),(512,13691764917),(513,11953868503918762827842),(514,436900847008587801),(515,123708883976353),(516,8117540287063461896354),(518,918838790138970266),(520,999907981947846809),(521,954852741670437013),(525,5719872268765808202900952330764306),(526,1468216364308684866),(528,1058472920320909493),(530,127008761307337),(536,1035941177416278210),(538,3579091728801565548576),(539,2535568625127206018338608933863461),(544,959373933550968982),(545,1751946989861617668),(546,110621361551683333334089763),(549,112162334195860),(550,7969952816527339593890),(552,927853685975023774),(553,8781690623862857318558),(555,66498890031610685111419036),(564,8302025743848871362650),(566,837768496938434617),(567,113813212455002),(569,112713566543962),(570,1071986469458518211),(571,129206375243866),(572,113813078171738),(574,129206509461594),(575,129206240960602),(576,8707921669663378333786),(579,1486237360290619461),(583,53332622811168),(585,16040911006),(594,1787979085415464964),(596,8523404690430362845334),(597,9298167918428433375284),(601,69825498669141),(603,15436021862),(607,314468810276265557482871078942),(611,127007418933429),(612,8634112177564191293534),(613,71335183686967438519009370),(617,12080578612),(620,6107603021),(621,14228062292),(622,1008925627771322520),(631,13422755912),(637,14757800629119163580434),(642,16912449656),(647,1071986468787282094),(648,38388006895674952721588228),(654,9371765728147974070329),(655,1013431976714739865),(656,1071985919031640225),(657,8486502193983372451930),(661,1013432525530710106),(665,59380205166659),(671,213861655527428),(674,12214796342),(676,127006345191602),(677,4685950432361981526046),(679,8707921672961711882405),(680,15704457322),(681,9298167940975871361115),(682,983045),(683,3542202753600092225566),(684,272377941618959058718811324453),(685,22971841336692315527544836),(688,15033368672),(691,837768495127003228),(693,9298212978621948969053),(694,11208081511),(695,2804139310576214229020),(697,122060555894874),(698,123709555261530),(699,9371954918370355429467),(703,116561655300165),(719,106663500783767),(720,123709890928730),(721,123709890863194),(723,123709890469978),(724,121510330736730),(726,121510330343514),(734,4612167956369712259076),(735,240186060320607384854585352213),(737,8744711555226547888280),(748,15101321306),(749,123710025097306),(755,314474552710730131132458958852),(756,14966972506),(757,1053968765165699183),(758,14966579290),(759,103366241050772),(760,1058469622456901793),(762,130306960302236),(763,1013431976244887642),(765,7822320309440153927738),(766,12617949344),(767,104466222588064),(773,1058466871261904986),(775,65289853013548929068187683),(777,8633923006042299736223),(782,846779546229661850),(787,1144040757645918246),(796,112162334015636),(797,1135017065582338117),(803,130306960507064),(804,123709353795737),(806,905325783575633975),(811,129206509404355),(812,237713202593519682521300975620),(814,237712598388891330330898038788),(815,12282380463),(818,81919790981188),(821,8301994200506920353950),(822,12550840483),(824,15101321390),(825,9298167936022699794505),(827,1135026417404182624),(828,13490380953),(829,1044962120431952030),(831,15906414695),(834,9297974263096982601791),(835,1013428677709848757),(836,7248601156),(837,8191327177035026210836),(839,7527127368818444443738),(843,1053965472335110204),(850,69826370789423),(851,53332421550100),(852,123708548432030),(853,9297996766251309277237),(857,58830784946249),(862,990902981179383898),(864,837769594302906450),(870,8560329705974465675459),(871,1044962122244227267),(879,8486511134105437519910),(885,1751970081216643102),(890,69825901060143),(903,14966702170),(905,38388006895682651181973508),(907,17114652897),(908,4686035998008270356504),(913,127008761356489),(928,571989592027619366),(929,8264979114616651776094),(930,64079857656643871470452887),(936,3800380598441633660958),(943,104466155479210),(952,155586130198558),(956,8560329694977201520776),(957,8523669551),(958,8523418196279832281269),(959,8781690632658748956855),(963,1058470170266607778),(968,12282355872),(970,3763487097099068391454),(978,14351972259497553444882),(979,563009333626347573),(980,38388006922677856573292548),(981,113262516822174),(986,3186971),(994,3219749),(995,3252517),(996,126455917600820),(997,6577430605),(999,3252519),(1001,3186987),(1002,3219755),(1005,571987942693027887),(1012,1071985919501590726),(1020,3187019),(1021,3219787),(1031,1188990438498402328),(1032,9371999958215322099796),(1033,12550856854),(1034,1044962120767660190),(1036,9371999958213174616116),(1038,59380809244745),(1039,1144030867007455301),(1043,1035932929870848162),(1059,4899495972),(1069,69825901379663),(1074,5503410211),(1077,16040943774),(1079,139653480374398),(1084,102266595188891),(1089,100065961246871),(1091,126457461932231),(1099,68725584338964),(1103,1071984270166769859),(1105,8302030243048505860249),(1107,15772065955),(1109,112162938200224),(1111,7248633924),(1113,102266125508775),(1115,12282355862),(1121,15503999151),(1127,569483248557709473859642834972),(1133,126452226678852),(1135,69823804902848700724215863),(1217,1071986469458452675),(1221,1008922878186094661),(1222,127008694321353),(1223,69826370822199),(1225,1053942376751988790),(1229,127005942399112),(1239,495452590436933699),(1242,103366643876015),(1245,8265096218102433816648),(1249,131405465313438),(1253,15973810381),(1255,7248601124),(1256,53881774612516),(1260,7181344845),(1262,6107602949),(1264,3252551),(1265,127008761258150),(1266,127007888842902),(1267,98959805005829),(1271,843781),(1273,1884165),(1278,68725584339017),(1280,12752167072),(1283,104465887043734),(1285,69825498669118),(1286,140200283381914),(1296,102816686727318),(1299,1035937872303792197),(1300,8523472958),(1306,14966317166),(1308,127558852821199),(1309,69825498570784),(1314,1071984270166999241),(1315,102816686710948),(1318,6912786470),(1319,7382818886),(1322,1071984269697073352),(1325,1035941177416278213),(1327,1144052859521712237),(1328,1058448727709048926),(1333,129208119943349),(1340,123709823844559),(1348,15705358435),(1351,130857454854339),(1355,9371999958216127406176),(1356,68726658179163),(1357,104465887019174),(1359,9298167936026592124982),(1360,15906726044),(1361,1144042956669296676),(1363,1648378493627318303),(1364,59380205264969),(1365,6789217068521452486717),(1368,8389484636),(1371,127008492921033),(1372,68726725238869),(1374,68726725288021),(1375,68725584076829),(1378,102816686727343),(1379,828761849184886891),(1381,265743167897444377),(1383,1013431976714698911),(1384,68726725189715),(1390,68726054035529),(1392,69826169856038),(1395,123708951306390),(1396,9372081019710080008285),(1409,60480052191267),(1411,69826169856062),(1413,113261980008599),(1416,1071971067100831817),(1418,104466222604448),(1420,117111277412505),(1421,9298194909239335002148),(1425,127008827957397),(1434,59929893904416),(1435,8389484580),(1437,68725584339004),(1441,69825297080375),(1442,69826169856094),(1445,15839395951),(1446,68726658179157),(1449,878300893853974677),(1452,130299040800841),(1455,104466222407833),(1461,50583642480708),(1462,59380540809289),(1463,8560329705973794521246),(1464,8781695141207789322393),(1465,69825498677279),(1467,1071985919098699932),(1468,7158138430403755819029),(1470,571990141984759834),(1474,1071985916682657955),(1475,7382818854),(1476,15973753033),(1478,123156108107928),(1479,1071985919031763105),(1481,138554169589859),(1482,69826371133531),(1484,572015983461146715),(1488,131404928303231),(1490,68726725288027),(1495,59380205248579),(1496,562980743304069149),(1499,4611938249146934468633),(1500,69825498406943),(1501,69825498374175),(1502,499930348655099951),(1505,68725986730013),(1517,1144042956669296708),(1524,71939757146614470708412578),(1527,15905644612),(1529,127008694198474),(1531,959367887847833757),(1536,1144028117624897718),(1543,8264979113517006028896),(1544,53881573171253),(1546,1013412181545541783),(1547,7181320242),(1551,571989592027619350),(1553,855785096552530073),(1559,15101051033),(1560,15973843175),(1563,122060086370457),(1576,129208187412678),(1580,3680028592285670980589248279334514784429506594),(1584,53881774465043),(1585,127558852665507),(1586,69825498677327),(1589,68726724976693),(1591,572023676820955167),(1594,99517749035156),(1599,6863008549516570624054),(1602,1801489334609272867),(1606,884741),(1613,71939794188730202729169068),(1615,71335294344902343740719266),(1616,8389042221),(1617,8389091373),(1618,8781713156154645135518),(1623,14832083052),(1625,544964694386090003),(1629,9372081013107238641757),(1630,128658296373316),(1631,13624737989),(1633,1044962119492427912),(1634,68725181472797),(1635,68725986779165),(1639,1342130966160039973),(1642,1013430876934611104),(1647,69825901322319),(1648,12550856857),(1650,270246767524782099),(1652,123709890928812),(1658,1468216364308684869),(1659,5503361059),(1665,1040432681140404387),(1667,138554371817629),(1671,8634085149369223168093),(1680,819742003801809045),(1681,9298167940975871566002),(1685,15503630499),(1688,1013431976714739913),(1697,954870333856481429),(1699,990910679572979865),(1702,124808261599429),(1707,117111143178393),(1710,1040440927007817886),(1711,8389402701),(1712,127007486189734),(1713,463901551501918253),(1716,8265096208206829166646),(1717,13691756731),(1721,1067482319404376277),(1725,13691756725),(1740,127006949236919),(1745,1040456322788171959),(1746,103366643867802),(1757,120960574726297),(1758,127006949154995),(1760,1022418282630906004),(1762,70126036389318246668984456),(1767,1135019818724311220),(1778,959370086871089305),(1780,112162736890010),(1795,9371999958215321878590),(1796,9297996782744386895935),(1797,846776247694598292),(1799,9298212981914779746415),(1800,914291204744372322),(1819,123158054535323),(1823,737844302162181460226912567322),(1825,103366375415972),(1830,9298167936026860560442),(1835,123709085376693),(1839,117110539198617),(1840,123709958095049),(1846,68726054101069),(1881,123707676098713),(1882,6789149491436626550857),(1883,15101034649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456874 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a067c531019d 0x2adc4f28b2300ee 0x1de340853103c2 0x2a841d2824b0d1d) (w 0x3660af860b0db2 0x187c44184eb0329 0x2ac36781170646 0x1242ec80390a5e)) (q (w 0xe600e85a10d06 0x7207ac47f0d85 0x1de00f896900ee 0xb5c3648acb0481) (w 0x28a42a580a3058e 0x406147898f072a 0x14b4216831f1ab9 0xbc438780f3071e))) (q (q (w 0x80410582070226 0x79c0f487d1044e 0x1b2402e801300fa 0x40449a815f12ee) (w 0xa4c341886d0cb6 0x7c1478bbb0d8a 0x124491896900ee 0x1b1401180330072)) (q (w 0x19ec3874013803e 0x2adc21389e501be 0x1e5203bc6830e46 0xe543a08a290126) (w 0x1fec11b817e8127 0xfcc1fe833f0faa 0x194416b805d03d2 0x7c5c989770ca6)))) (q (q (q (w 0x3642d68aa08203 0x24c49a810102be 0x7c1478bbb0cb6 0x248c0098077128a) (w 0xe400e89690092 0x4e00f80330046 0x16f460780d912c9 0x13f442e874b0af6)) (q (w 0x1bc411b4093803a 0x121c34e81e902fe 0x18bc59b805d07e6 0x1f4c3fc891f1326) (w 0x31fc48a824101b2 0x357c65080031092 0x3663a5857b1786 0x14fc39a8baf0f49))) (q (q (w 0x1b9c54782770142 0x90416385cf0eca 0xa4c5dd828f13ce 0x32846af8bc301b2) (w 0x1dc024868309fa 0x1dc0528093003a 0x4c01c801d0d06 0x2aa009c0230066)) (q (w 0x4c06940938a5e 0x1dc00e40ab803e 0x2b408940238046 0x7a4113834503f2) (w 0xa4c39a824103ce 0x18bc00a8b3707e6 0x21bc4bc8bdb124a 0x32845e186830372))))) (q (q (q (q (w 0x2ac4b58023128e 0xcc009897f10e2 0xe343b44013803e 0x19c42924015872a) (w 0x4e16480128047 0x11a2019c7031861 0x21ac39240ab8b42 0x172433b852481a7)) (q (w 0x383c1178765082e 0x63a06cc01f12fe 0x358c36a41018a86 0x7346b983e08227) (w 0x1cd42998016822f 0xcf441084a50daa 0x25c4316886d0582 0x47e00f81eb03d2))) (q (q (w 0xe3c094c6d902f5 0x1da4199832102ea 0x7c63785d51246 0x2bc24586508267) (w 0xff43e587351822 0x47c3dd84a500aa 0x7a409982b7067a 0x25c4316886d03ce)) (q (w 0x44a057c01f0d22 0xb0419e8821002e 0x24d2089c01f10da 0x88410e83990606) (w 0x4cc06989230ed2 0x44c0c28c6f0baa 0x195442386c5092a 0x216c3bd80af139e)))) (q (q (q (w 0x7c34889710c5a 0x14bc08b89450156 0x17e44bf80d9003e 0x4c487801d003e) (w 0x14bc2ba40ab803e 0xf8433f8148815f 0x3244e740d389da 0x1cd46b184a503d2)) (q (w 0xb0419e8821002e 0x32600f862d10da 0x149433885f10f21 0x148c05740d98a5e) (w 0x25b2089c5a10bb2 0x13f4430890901a2 0x3460558013003a 0x3443a5857b0031))) (q (q (w 0x2ac076801d0a5e 0x3adc1df8d6a8033 0xab432f802281a3 0x60442340238a5e) (w 0x21841498017123a 0x4ce30784a4823f 0x344430811f0e6a 0xdcc0598622823f)) (q (w 0x14bc55085b70382 0x2b7408f82868283 0x47e001892f10c2 0x192c1208cb30a7d) (w 0x5d448e41478da2 0x6d465980c503ce 0xabc12087c10a7e 0x47c0a3874b0b16)))))) (q (q (q (q (q (w 0x46c49f852f0282 0x2afc65088610bf2 0xc49780d111e6 0x25cc4848019003a) (w 0x1142062c0ab0026 0x45c785db08ee 0x4f4022886b0ae6 0x31449785a1023f)) (q (w 0x4c00e89090006 0xb2062c0190156 0x216c01785e707ce 0xa2016cca30c5a) (w 0x4f6016802986ca 0x143c1ce836b11f9 0x6142ea886b0ed2 0x59c059868a828f))) (q (q (w 0x16343a7835b02d6 0x51c2f340b38a5e 0x34447281410166 0x4f4316885b11fe) (w 0x61c1f285188167 0x46419080d90186 0x14bc61788e91226 0x13ac125827e8187)) (q (w 0x30c0a087290a1e 0x21ac3b4838f0322 0x6140c485d518de 0x4f40598abf0bce) (w 0x44c316812f10b6 0x4c00e811b13e6 0x2ce06280190156 0xf8a061c7330265)))) (q (q (q (w 0x11c1f9841908c6 0x33dc39a8299002e 0x18b42fc82870186 0x79c0ba8924808f) (w 0x23ec5db802b0526 0xac18880468057 0x45c0a0894715ba 0xc49b80d10a5e)) (q (w 0x2ac00e88710c5a 0x2cc48880c50032 0x168408081128057 0x4c00e80190056) (w 0x640d8801c8033 0xfc45f789828033 0x1b9c707802b8cae 0x7e40858b87001a))) (q (q (w 0x61c56283031442 0x248c023c3210746 0x304439a89350526 0x2ae00f89710c5a) (w 0x383c5cc800715c1 0x1f3c16087ff12ee 0x7c4b8885b067a 0x2ce27b80c8800f)) (q (w 0xd6c0d6838f1629 0x2b467281190682 0x13ec47c80a90162 0x8e420b83df1632) (w 0x1a440598c850ea2 0x358c27e82e9000e 0x1f6415b80ab0e66 0x1dec4b48bb900fa))))) (q (q (q (q (w 0x7c4b8862d10b6 0x282c0fd804e8187 0x38243a08c1f160e 0x1eec3ec80c31246) (w 0x24d45dc82b700fa 0x1dec316885b12d2 0x25c405587331ac6 0x10e4010404f803e)) (q (w 0x10142478609149a 0xc0c47c81f9023a 0x644491832119c2 0x282c05981891776) (w 0x216c4b48b990b96 0x1ccc6b1877b0c5a 0x11c4b84021803e 0xf7c1dc4047803e))) (q (q (w 0x25fc4bb8e0f045e 0x1d8c0bc40b3803e 0x2cd43018a4f0222 0x2a41b8800907be) (w 0x1f2c248836d0596 0x358c43686d500aa 0xadc64287e30f5a 0x1ccc13882c11042)) (q (w 0x7c316885b0ef6 0x11fc38783ea8013 0x9341aa80a10496 0xb2c0bc835b071e) (w 0xf6c27d80a9015a 0x1a4402280090d12 0x1ffc3ec82370166 0xadc160807d190a)))) (q (q (q (w 0x84023892304e2 0x1ccc6b1804f066e 0x18b442d877b0156 0x243c4b8896912fe) (w 0x64009801d09fa 0x76c25f4009803e 0x862e58a990b02 0xf5419083a3030d)) (q (w 0x21841498017123a 0xfac125870e808f 0x1b9c050847f0d86 0x2472027c76514c2) (w 0x233c23b828f1bd2 0x13c2e485cf07d6 0x18bc29f804503b6 0x11c39a862b1512))) (q (q (w 0x90414388250042 0x2f0c650892f04ae 0x258c43080031abe 0x8600980191212) (w 0x1bdc25c8aa70835 0x2a6427c858103ee 0xb2a023c5cb172a 0x28ec32881110e92)) (q (w 0x3e427d83dd18ca 0x233c1cf82f5015a 0x1ccc397814f0a96 0x1f3410087e70f5e) (w 0x9043da8047190a 0xabc0018257104a 0x32844308d5f1786 0x5fc299843680ab))))))) (q (q (q (q (q (q (w 0x76c36388db166e 0x1f4c397823700aa 0x1ed40238c850ff2 0xc12b88250482) (w 0x21846af8bc3055e 0x6b458a40559942 0x2a4672811906b6 0x204c1ea80f309f6)) (q (w 0xe8c670818711e6 0x154147891d0642 0xabc001892f008e 0x9043da8257104a) (w 0x21846af8ca11786 0x4c00c890912c6 0x25cc010801d09fa 0xac2010c0090026))) (q (q (w 0x15ec255860b008a 0x156c5dd874f11fa 0x7c01789070f52 0x2ee43b288ff1032) (w 0x18b409787a90ba2 0xfaa023c9071222 0x65c387805588fa 0x2a602283530c3a)) (q (w 0xe443a7835b0502 0x11c663859711fe 0x18b400487350522 0x2444010801313e6) (w 0xfaa055c019120e 0x2841cb847f0b92 0x7b432a83db09f6 0xcfc15b87c5190a)))) (q (q (q (w 0x369412688fd04e2 0x1d3c1ad804d008a 0x331c2cb88ff0722 0x1dec0558733008e) (w 0x13f4488890710b6 0x4bc00989f3003a 0x24010862d0032 0x2e140848812808f)) (q (w 0x61400b886b07aa 0xe8c01787a9050e 0xa4c48d8003125a 0x15ec158860a8157) (w 0xda455f874f008a 0x4bc149891b0156 0x2ae001892d0c5a 0xdac0c3802b0019))) (q (q (w 0x246c1d1802b8642 0x1ea40c28c6f10d6 0x24b44b280ab1762 0x18b409784fd0b7a) (w 0x1b6424040ab8006 0x10640e740b38b52 0x1cd400b81d1149a 0x6245dd82870f9e)) (q (w 0x2ac5e187a90ba2 0x4bc017885b0ef6 0x6400989f30c5a 0x4a419d40c3803a) (w 0x16042b140c5803e 0x61c1ea846b018a 0x31649889130642 0xf7c39b804f0f49))))) (q (q (q (q (w 0x7fc6b58a4d06a6 0x13f464280450166 0x158a027c769071e 0x32627b858108d6) (w 0x1a241ef84350839 0x13c0ff80ed149a 0x30c06280c9190a 0x2d14373838f031a)) (q (w 0x27843ff87650ed2 0x17440c48bbb0f9e 0xa1c02b82af0482 0x1dec0558bc30f52) (w 0x7427e802f10b6 0x4bc00989f30032 0x90a027c0030c5a 0x27cc143801707aa))) (q (q (w 0x5e14989250746 0x204c085886b0055 0x16b41e3402b8746 0x4b40508aa108fe) (w 0xf7c20e84a5068a 0x1be45c286611606 0x18b40c2807910d6 0x39203cc69113c2)) (q (w 0xd2c02280b307aa 0x5e40fd80ad094a 0x1e603c83a105e2 0x2b437c89af0695) (w 0xbc40bc84af03f6 0x249403c838f032e 0x1cd449b86910056 0x1acc62c40798c5a)))) (q (q (q (w 0x2e941ed840303d2 0x297c4bc8bdb0ca6 0x90400184fd00f2 0x1fac3ec828704e6) (w 0x15c3ff829f1052 0x1cd40978bc31abe 0x189a03cc01f0c5a 0x2e1a050cbbd03fa)) (q (w 0x2a6c4bc81f90dda 0x24941d182ad0056 0x27cc00b80790142 0xc49b862d025e) (w 0x13c4b58d5f1786 0x740048021008e 0x2616480190026 0x12943ec81e903a9))) (q (q (w 0xa4c3168287053e 0x11fc2d680008027 0xd4c12282b300d6 0x2cc0228d6b081a) (w 0x10c45a985148003 0x34c40e084e714b6 0x1764311861f0a3e 0x5e2d0852f015e)) (q (w 0x14bc115836b0cd5 0x14bc115886b0102 0x1b4c17b40198282 0xae00f81388043) (w 0x1140cb85e900a9 0x338403140018002 0x1bc2a280478746 0x160411e874f06b6)))))) (q (q (q (q (q (w 0x400f85050ac2 0xc22027c4d30056 0x15ec5a285c91c22 0x17ac5d2862d1562) (w 0x196c027807f0aa2 0x7c11e85610a0a 0x15600f8934809f 0x2512031c01f0b8d)) (q (w 0x7c4bf406b803e 0x1e600f896880df 0x254a040c01f12e1 0x7c47c40ab803e) (w 0x30e00f890e815b 0x248a062c01f0a09 0x7c4bb40c9803e 0x36600f886c81a3))) (q (q (w 0x373a072c01f1a0d 0x7c70440f3803e 0x40600f8e4c81f3 0xd0a088c01f1c1d) (w 0x7c2b54113803e 0x46600f8b1a822f 0x5ea08ec01f1725 0x7c52f4129803e)) (q (w 0x4ce00f8a9e825b 0x18ea09cc01f1975 0x7c0c14141803e 0x53600f8ae8828f) (w 0x2420a7c01f1a45 0x7c0d74091803e 0x59600f867682bf 0x19ca0b3c01f0d09)))) (q (q (q (w 0x7c2554169803e 0x5b600f86aa82d7 0x29200fc01f0aa5 0x2401541718d06) (w 0x31403081708057 0x3140158001174a 0x7402784b70ac2 0x1d4062402b8012)) (q (w 0x205203ac00909a6 0x15cc18482e502a6 0x89c10582070e1e 0x2cdc0f3868300ee) (w 0x745588ba50af6 0x154403a8009018a 0x13c25b802b00fe 0xae0048561003a))) (q (q (w 0xab4409865f1615 0x1d60678076809f 0x1de1ae86a5058d 0x149a015c2c90055) (w 0x43118573182a 0x33e29785a10bb2 0x48c009c0130e69 0x9d400c85450526)) (q (w 0x1a442aa858d0006 0x18b406286d10da6 0x159c0624179896e 0xa4c316801282f7) (w 0x155455f80138246 0xcdc25b8691018a 0x5e40bd80190a8a 0x33c36886d309a6))))) (q (q (q (q (w 0x740158009018a 0x5e600e802b0126 0x4a0bdcc6b0189 0x3142aa858b0b1a) (w 0x642a2874b0d22 0x9d4062803b096e 0x134c067809302f6 0x5e400e802b0012)) (q (w 0x1542009c009047a 0x7427e80130b7a 0x17e426980c50aaa 0x5a004c0090056) (w 0x143a009c01d0072 0x90a00bc08f0dfe 0x8c1d1804f0852 0x2616480088033))) (q (q (w 0x2c1c5a2813f15c1 0x172c2c0807a8047 0x19424e80628057 0x340a983eb0ae6) (w 0x230c3878a39032e 0x42c11f81088073 0xc24443847f0a5a 0x8ea01dc5d9019a)) (q (w 0x18e0de84ed0bc6 0x252a007c3b7001d 0x22dc02040658b02 0x7c0798b5e80f7) (w 0x110403d870f001a 0x133c10a8c2301c2 0x30dc67080e31632 0x24020830d020a)))) (q (q (q (w 0x5b400080ec803f 0x2b4479862d0f4e 0x7400f8009062a 0x331c5dc87a880f7) (w 0x8c000890a8127 0x4bc09b809311fe 0x30c3e489071212 0xba403d88451222)) (q (w 0x600e80090082 0x11ec5bb8373008d 0x23d403dc64310d6 0xc0c12181f915c2) (w 0xab400783a3009e 0xc5447d88f302da 0x7400f8041061a 0x5ac389401f8012))) (q (q (w 0x211448880c3120e 0x90a000c001003e 0x7e20f8423042a 0x11e46b585a90611) (w 0x13c02382430bd2 0x10400182750746 0x11e2698009018a 0x17e121805f03dd)) (q (w 0x38606285810acd 0x3c1e9807b0aa1 0x384156804f0606 0xc3400e804700be) (w 0x8f426980090082 0x5b2000c0010ac2 0xc3401b801d0032 0x3e00480010082)))))))) (q (q (q (q (q (q (q (w 0x4c00c813d08d9 0xc340208037003a 0x244406188450012 0x3e000800f1212) (w 0x7400c800308d9 0x241868041006e 0x400784d3018a 0x2404c80408003)) (q (w 0x12402040018002 0x24b2000c0090002 0x7c2ba40038056 0x161c4a540098a6e) (w 0x2007cba50e96 0x1c3c29240138572 0x14c4152865f003e 0xb44b540198002))) (q (q (w 0x16344b1885d003b 0x24c2020c74f0b02 0x2b1c2d4870f068e 0xc7415280890cbe) (w 0x4bc04940478002 0x2b1c4b6897912ca 0x17e544804f8002 0x197c2d4870f068e)) (q (w 0x27cc18e82a50112 0x24da03dc0470002 0x7c416740038006 0x390c170805f0002) (w 0x1ec001804106b6 0x27cc18e82a505d2 0x160438940038002 0x2662d4838480bf)))) (q (q (q (w 0xe3c55084750485 0x2645ca8a0b0dce 0xa940448bf70cbe 0x1c000831d00de) (w 0x1bc02a8bb905d2 0x7e41c78a9a8187 0x41528b870ece 0x18b43bd80c281c3)) (q (w 0xc040806f00f2 0x153c13681608007 0x229c155821708fe 0x419480590e72) (w 0xd6c550804d0187 0x5742cb874f0722 0x4bc42d8bbb0bce 0x244c49b892d0c5a))) (q (q (w 0x18e2026c92f109a 0x39c6dd85ad0b52 0x58c5be40e38002 0x263a079c91b07ae) (w 0x173c14d87db0dee 0xa7c0b9891d1052 0x125c0798cc70126 0x3ce651874f0e9a)) (q (w 0x24c3d482711235 0x1f6c467413f9946 0x357c5dc85cf02bb 0x4fc4b18173123a) (w 0xd9402c87390522 0x13f465180f306b6 0x1664f980010d22 0x1e941ad80b11c7d))))) (q (q (q (q (w 0x195436283dd0186 0x1f1c3ec81ed139e 0xa1c14f8241190a 0x331c0978735055e) (w 0x25ac316829b1abe 0x1a4402c8973124a 0x4c4f9832909fa 0x143d240598002)) (q (w 0xf742b782410e6a 0x194432987cb0522 0xd8c1b284fd009e 0x2a241c880130e9a) (w 0x164002c9f301da 0x13e00083290006 0x4f44b185cb02e5 0x1294414844480b3))) (q (q (w 0x28439a8287053e 0x18b414d8d5f1532 0x1644b9892512d6 0x27cc020836306ca) (w 0x106001804d009e 0xf740388ccf0ca9 0x28c19687d90f76 0x1d0460f807d056e)) (q (w 0x1d9c5148b071772 0x18b414d81231416 0x1bc03c80c901f2 0x13606c808100aa) (w 0x50a001c0030082 0x1062fb834708fe 0xfc406780ed1979 0xc29785a10a26)))) (q (q (q (w 0x77c0188b86809f 0xf840b08cbf03f2 0x195436280ed03ce 0xca431683f10d12) (w 0x4ec2fe40318002 0x1d2c1c8837f0d8a 0xc4289857b19d2 0x24bc32486870063)) (q (w 0x14bc343407d8002 0x2c600180a38002 0x4f429780151239 0xc297807d009e) (w 0xc2027c9f30162 0x13c4b980010c92 0xc605880030a5e 0x29e439489c302c1))) (q (q (w 0x16cc07582db037a 0x100408a8a0109d6 0x432483290a5e 0x7c46748456809f) (w 0x196203ec00103ea 0x1d04138873503f6 0x28c064829b1686 0x3642fc86f510b6)) (q (w 0x204037862d00aa 0xb1a001c0030062 0x4dc3a7809f16e6 0x24b4080877b157a) (w 0xc6009892f1252 0x12c49e81f91d69 0xc7420b801f0cce 0x1352058c0010c5a)))))) (q (q (q (q (q (w 0x3427280c388fa 0x149429684dd0216 0x7cc387894b0162 0x4f404986e7152e) (w 0x328c152865f01c2 0x44c64d40b18002 0x61c10a826708fa 0x1c3c3b386e70676)) (q (w 0x3b41ec8c6507ce 0x357c6638b4d0d8a 0x258c4a68abd0b22 0x197c18e8ca30162) (w 0xc01889f3054a 0xfec37c40b18002 0x7c33081c7128e 0x3292067c62d082e))) (q (q (w 0x1374085868d10d6 0x7cc38785250a5a 0x16fc28340eb8002 0x13c435380a710ca) (w 0x8441280cf01d6 0x1d2c1c8812f0d8a 0x5346638b4d0c5a 0x25cc4aa896b126e)) (q (w 0x197c00189f30162 0x462010c001054a 0x199c3a8806b0392 0x18b41748417003e) (w 0xd3c11240b18102 0x2aa434681e719ea 0x1b1426e86530d12 0x1c3c05880eb0a4a)))) (q (q (q (w 0x18b405582a50cbe 0x418d808103e6 0x12cc07081110163 0x4dc5dc833d13c2) (w 0x1bc03c80ab0dea 0xc01080550102 0x21ac58889268043 0x395c498809b0236)) (q (w 0xc6c17489290046 0x33e000862d10b6 0x3b401dc1bb0075 0x386000831b0d8a) (w 0xfe41208ad10261 0x1d3434483650cba 0x3ae316812f0e96 0x33c09e800901c2))) (q (q (w 0x27cc01085f90006 0x6ec0e640cf805e 0x4076831b01c2 0x1d2c2c380ea81c3) (w 0x3ea079c62d1cda 0x472b831b0136 0x1cd415183508237 0x13c42c388fb10ca)) (q (w 0x24dc07980e1006e 0x27cc09780cf12aa 0x842fc80030c5a 0x22a067c0010636) (w 0x16642cd8009144e 0x4c3a58ab90e9a 0x31c1a840e18236 0x13c42c3889710ca))))) (q (q (q (q (w 0x33c070894c818f 0x15b2067c0030042 0x2040ba81610222 0x79c36280010636) (w 0x18b403581191552 0x83c06940e18102 0xdc070853700c6 0x1bc000831b0102)) (q (w 0x33c00180ab0042 0x2418d803a8043 0x9c42ab40378002 0x246c3a1829b0077) (w 0x216c01880590126 0x18b44f7877b025e 0x572018c0210006 0x2eec6af8c650536))) (q (q (w 0x25346518591198e 0xc44978963123a 0x110a018c0210006 0x28439a882b088a) (w 0xa6c09780570482 0x18b45a68cc71abe 0x25ac4388937124a 0xc018897312aa)) (q (w 0x18c07d40318042 0x6ec311405789da 0x17640e1832b0a76 0x2d2c2ac40598002) (w 0x23a4025819f0242 0x15c49389d100b2 0x4c07686c50c5a 0xa0c44b40638002)))) (q (q (q (w 0x156a049c0131676 0x18c3a5874d0b36 0xc49489130126 0x4bc4f980310042) (w 0x3ea031c0130c5a 0xca409081bb159e 0x12c050c00101da 0x15e2ec805700b2)) (q (w 0xbc09e80eb01da 0xbc03185f913e6 0x28a401d40598062 0xa6c0b9803b8fb6) (w 0x18e497891d072a 0x18c65180c7014d 0x164430892f129a 0xc42fc80210006))) (q (q (w 0x1cd4278805680b3 0x18b4079829b01da 0x25544388937124a 0x84001805912e6) (w 0x2d0a018c0310bf2 0xee1ca829b0076 0x17e414d873509e2 0x13405580c90c5a)) (q (w 0xc040805500de 0xc3a001c0310042 0x3f473083e10b86 0x8600083290bb2) (w 0x8543b485c904cd 0x8141714031871e 0x42d484770d7a 0x42d08040809b))))))) (q (q (q (q (q (q (w 0x15e009805e8083 0x16625683ef0a35 0x169c124830b0429 0x418d80670382) (w 0x4c097855a80bf 0xe164800280c7 0x23b2033c9dd014d 0x368c39140cf814e)) (q (w 0x25e04b800281a7 0x3864788abd11d9 0x92036c06d0001 0x35a460f80e101ee) (w 0xe44076814d0202 0x6ac07e80610006 0xb2400080970006 0x401f83e0812f))) (q (q (w 0x26341d9867081c3 0x25e001809701d7 0x102c27085a90959 0xa94263808908de) (w 0x1c5c00740f38002 0x1a0c54740f781da 0x1bec31e88a70f0e 0x2e406040fb8002)) (q (w 0x3574155810702a2 0x230c13b8c51151e 0x437d863d0d06 0x14e14d80528173) (w 0x30c2098c0fb0005 0x4ee00086fb007e 0x24a2032c58700c9 0x24c209ec92713fa)))) (q (q (q (w 0x1d0401a413f966e 0x79c5518131027e 0x3c44cd822d03f2 0x4c400183290d06) (w 0xd600080970096 0x24c431787cb00c5 0x32341c8874d02de 0x237c5ed413f81da)) (q (w 0xaac1f883e51326 0x1df40738de50a36 0x1d341ad806d006a 0x3b43a5857b027e) (w 0xc34183290262 0xd642bb40358002 0x129c19180bb1a9a 0x36ec29a823301ce))) (q (q (w 0x1a0c01f83291aae 0xff4065415d8002 0x4cc0a689bb115e 0x1d34646874b022e) (w 0x1de2065c01301da 0x45402581bd1802 0xd8c0658eb30bfa 0x4fc3a6835b06ca)) (q (w 0x4c407680970cb6 0xc3418329006a 0x1d341ad806d0002 0xc341813101da) (w 0x1b66cc877e806b 0xc14124846f17e5 0x18940de849300da 0x1764152831b1cae))))) (q (q (q (q (w 0xeb4109406d8002 0xa941838a070a5a 0xca04bc0010636 0xc01a8001007e) (w 0x4c407b80028067 0xce019803505b2 0x3cc06483891685 0x2d0c064403580de)) (q (w 0x1e401a85cb01a6 0x1bc02a800307c2 0x4001803f0066 0x22dc3878096806b) (w 0x9041f386ea812f 0xd404e80028197 0x1a543b88070813b 0x14c60f8a290fb6))) (q (q (w 0x32407c829b131e 0x196c03c8bb9013a 0xcc03780550006 0xee01d80c880e3) (w 0x15403885f90146 0x1522038c03300de 0x41c780f902ce 0x28c00a80c8813b)) (q (w 0x56505807902ca 0x5fc118823503d9 0xfcc3e182c10ffe 0xd74378865307fa) (w 0x3ec068811d115e 0x28a43b380791772 0x144a069c01300de 0x34445783f102ca)))) (q (q (q (w 0x34c2fc85a10082 0x1da42e4801500e2 0xc01a806b013a 0x56019806f00aa) (w 0x6ac012c0250191 0x35403780791772 0x18bc19c8734806b 0x172c2be80111416)) (q (w 0xd407584f100f2 0x2ac03780550006 0x3c2008c033002a 0x25c08280358096) (w 0x1bc03c8bb9004a 0x14346bd8082804b 0x6ec2bd85a30122 0xec000831b00da))) (q (q (w 0x50403780250bf2 0x14401a40258156 0xa6c60b8052806b 0x5a427880350192) (w 0x2ac008806b004a 0x154001865b002a 0xe164803300de 0x44c0a786d903c5)) (q (w 0x3bc01886ff08fa 0x4240c3865f008e 0x4fc39c88a70c86 0x24b4001830d0056) (w 0x4600082a505d2 0x4042fd82c7013d 0x9540718bbb1252 0x18b409b812303ae)))))) (q (q (q (q (q (w 0x244c189864d11d2 0x213449b892d0022 0x460098003125e 0x16445b9877b058d) (w 0x23c418b88ed0fba 0x5600988f311f6 0x32a012c6ff0185 0x16541b18bb910aa)) (q (w 0x1d3409c85911a1e 0xae0768cc70722 0x11e431c84130169 0x1c9c26a80e5093e) (w 0x1d9a018c001004a 0x25ac264877b076a 0xc4373802b12c6 0x3425784e5004a))) (q (q (w 0x64387852d0216 0x7c34682a50cbe 0x52200cc0010cf2 0x14c404484e90816) (w 0x1b145d240318002 0x139437f87268067 0x458580ee806b 0xe4401980348077)) (q (w 0x217465180c6806b 0x19400a80351296 0x7c33c80190062 0xec25782e90d1a) (w 0x5600082a50cbe 0x1b7a00cc27b068d 0x22cc00c8a890056 0x3040a5863900d2)))) (q (q (q (w 0x105c21484d101b6 0x41404a81f90a5a 0x1c3c01d84af0716 0x6600082a50cbe) (w 0x42418081f102c1 0x14942938429030e 0x1c3c03d801909ba 0xa9432f803b061a)) (q (w 0x40018011002a 0x351c2538d568033 0xd600085350112 0x1bfc020c47103c5) (w 0xec2c083910066 0xa9404480690cbe 0x744b140338002 0x15c0198144803b))) (q (q (w 0x27cc00c8029003a 0x560088003002a 0x13200cca0b1295 0x45fb80891542) (w 0xa1436c8128803b 0x1cdc5f480f50d76 0xce00082ab08fe 0x263c48d85cf0a21)) (q (w 0xcc37387650ece 0x144f9801d114e 0xc18680e30a3a 0x1600080150022) (w 0x44c0bb8aa103c5 0x17a423e83eb04ce 0x2d0c0994047811e 0x5dc5bb40538e32))))) (q (q (q (q (w 0x1042032c3eb0612 0x382a036c47f110e 0x327c39b864301b6 0x5dc3a78aa106b6) (w 0xfac184857b0226 0x17ba036c00100da 0x14942968d7b024a 0x11c032843108ee)) (q (w 0x1c600086450036 0x1c437385110ecd 0x14c2e485cf00da 0x27cc08780050022) (w 0x1b6000801501fa 0x31842868e6d024d 0x207c4aa862d025e 0x27cc4b9814d124a))) (q (q (w 0x331c03680718026 0x54002810f01fa 0x173c01580010022 0x44663807100a6) (w 0x5407e810f000a 0x7ec17c402b8002 0x3fc0e583950326 0x216c0178cc503a6)) (q (w 0x24f448d87430c5a 0x258c4a5898b12d6 0x43c07e89f30056 0x4c00280150022) (w 0x4dc15f40058002 0x331c47988410057 0x2124015402f9772 0x2ee40178313123a)))) (q (q (q (w 0xc4c478402b998e 0xae28e802b1236 0x21ac13286c50551 0x2ec65f83910e96) (w 0x39c6ab87370af6 0xc3401a85351a8e 0x62017c0010006 0x29c01780710776)) (q (w 0x3f400289f30052 0x44001802b021e 0xcd2002c001002a 0xe3c3b38e071552) (w 0xd6c06681151512 0x243a5874d0af6 0x197c01d80a30236 0x2532008c001054a))) (q (q (w 0x2ae42c68929005a 0x46c00889f30e96 0x332008c0050146 0x1a2200ac0010376) (w 0x1aa40088973103e 0x28c08d809b0cbe 0x14001830d054a 0x62c75940118002)) (q (w 0x296c28940198002 0x16840578e6114f2 0xcd2015c5d90a5e 0x79c544881113a2) (w 0x1eac14681610a42 0xe3c60083c10ece 0xd6c3128115037a 0xc343a5874d0af6))))))))) (q (q (q (q (q (q (q (w 0x1402581210006 0x12c050851d0002 0x176400c802b0042 0x440028003061a) (w 0x13ac4518cd48043 0x640d483c11af6 0x14ec0e18c2f1d66 0xbf40a140198002)) (q (w 0x209c3d5801b037a 0x1f402781611802 0x400c852f01d2 0x245c18988ec8037) (w 0xe3c3238e60805f 0x1b9c3b287670b92 0x247201acb8907c2 0x33c1898029005a))) (q (q (w 0xd409e8507004e 0x6c01784f10b0e 0x4401080190a3a 0x160028003061a) (w 0x17f4600828d080d 0x460008d7b0802 0x7ca010c5db0a55 0x1bc0ac838f1416)) (q (w 0x1400080790102 0x74c055402980a2 0x282c3b485d101c6 0x1bc06c8079026e) (w 0x32407c8019021e 0x204001830d0052 0xa6002806f00aa 0x324152801f0061)))) (q (q (q (w 0xc01480ad0626 0x2c2016c001000a 0x1fdc01680ab0966 0x4dc5dc82c1000e) (w 0x1bc02a80790ef6 0x2b431683130192 0x1404080030052 0xa9432f86a8805b)) (q (w 0xc34016809b0002 0xa405683130192 0x102016c0050006 0x197c5ca803b0dce) (w 0x22403486d9009a 0x2ee400382a5061a 0x18b4037877b00aa 0xc4c064808100f2))) (q (q (w 0x140018029015a 0x5a405840318002 0xb0400387f70062 0x1e409b877b1772) (w 0xc4c064806f00aa 0xc01480ad0c5a 0x14016806b0102 0x21ac5ac8728800f)) (q (w 0x5840f381188063 0xc40688ae103f2 0x28c055809b1cae 0x4040806f00d6) (w 0xc4c064802d000e 0xc340028029015a 0x1e02480058006 0x407e815d01c5))))) (q (q (q (q (w 0x17a4072815a8053 0x1c9c2cf80db0182 0x2a3c3f48b710e6e 0x10bc51c813518c6) (w 0x4341808d0e0a 0x3040078150805b 0x2a3a007c00101b6 0x3c018c42d1742)) (q (w 0x3c2498a54801f 0x3f434180a5005a 0x81c681400f8002 0x1e2c407402d8002) (w 0x14b44c7835d082e 0x2e42e485d101a2 0x1ac0a08a0b0ed2 0x1e406480f90156))) (q (q (w 0xc34016800f00aa 0x407e810f0006 0x167c249889e801f 0xaaa01ac103007a) (w 0xb401a800f0062 0x43418003061a 0x25e440f88ae801f 0xa400781b9025a)) (q (w 0xc18680fd0032 0x3e0008005000e 0x1840768ab90bd1 0xc624984528053) (w 0xa40188ab90bd9 0xa6030842701da 0xd606483130159 0x91a014c0290951)))) (q (q (q (w 0x34846e0844b0436 0x404684251ac2 0x371410d8c74807b 0xe044f188ab1a86) (w 0x694083819901be 0x1a0c014803d0062 0x109c01a830d005a 0xa60008003005e)) (q (w 0x6642ff835b0d2d 0x1b9c0438a350952 0x1cdc5228a3916de 0x109c03080750052) (w 0xd4002851d0d06 0x40018007001e 0x1c1427187268053 0x128c1fa851a8063))) (q (q (w 0x2a3c3938085089a 0x1ce2018c0010062 0x1a0c04480310cde 0x17fa018c001007e) (w 0x342968087033a 0xaac16a8a39085a 0x434180310e6e 0x6940cc85fe807b)) (q (w 0xf401882d5017a 0x68c5bc40318002 0x1c3c2168d5d028e 0xf626e84a90a52) (w 0x10bc2928ab90e1d 0x41c06f86cc8083 0x14a46de803c809b 0xbc020800d009a)))))) (q (q (q (q (q (w 0x330c116803109ba 0xa402580a51336 0x14186802d0d06 0xc003800f006a) (w 0x17d456740078002 0x19c437d849301ca 0x330c116872b0e5a 0x1c075804b0242)) (q (w 0xc1868683001e 0x162001c001000a 0x13a42058ba50b52 0x35ec0cd40058002) (w 0xfc21080ed000a 0xa002c001005a 0x2aac3a640038592 0x338400140078002))) (q (q (w 0xdbc15380a8801b 0xa6001800f8002 0x166c2cc898b0115 0x1a5c0768391157a) (w 0x19c014402f8026 0xbe00182ef005e 0xdbc50683a91c6d 0x164c33240358002)) (q (w 0x1dc0f3824105ce 0x22bc4ec815f0d96 0x2eec00780d100ba 0x1ac03c814102d2) (w 0xbc06c806f0192 0x3acc177800d006a 0xcac1b7810f01fa 0x3600080031cbe)))) (q (q (q (w 0x47a017c5d90611 0xca40004035861e 0x1061b78000807b 0x2026c3770001) (w 0xb84000404f854e 0x14e152800080a3 0x202ac5fd0001 0x291c00040598bfe)) (q (w 0x186453800080bb 0x2033cbf70001 0x35ec00040698e8a 0x1b617f800080d7) (w 0x2038c0130ab5 0x18e400040758b86 0x1ee0ab800080ef 0x2041c0890001))) (q (q (w 0xaac000403f807e 0x2160428000810f 0x2039c0730001 0x34ac00040898ebe) (w 0x23633680008117 0x2047c6490001 0x71400040918336 0x25e08a8000812b)) (q (w 0x204ec4090001 0xb3c000409f817e 0x29653580008143 0x2053c44d0001) (w 0x6ec00040a9821a 0x2be0958000815b 0x3fa000c0b70001 0xe743b440138026))))) (q (q (q (q (w 0x28404a40b18baa 0x256001808d00e6 0x17a40cb40a181da 0x2e3418480b580b2) (w 0xac2d4847300da 0x20c0468041001a 0x1ee001807b009e 0x2a24001804f000d)) (q (w 0x1e04a803d0142 0x97c01384950125 0xc19b874f0a0e 0xa4013c4f10b0e) (w 0x24e001800705de 0x2861d2824b0111 0xc0508caf0c15 0x1c17780931572))) (q (q (w 0x2a8400b40938006 0x5e02a80dd0382 0x16644f980630e99 0xc19b874b0b36) (w 0xbbc0498a8901da 0x1d2a003c003000e 0x1a013c587004e 0x242031c003014a)) (q (w 0xfe0018041007e 0x1eac0444093800e 0x227c12886750856 0x54c0aa84930c7e) (w 0x1664038825300da 0xf4177802d004e 0xc02083370d06 0x1d341c8816f191a)))) (q (q (q (w 0x24c031800701da 0x1dc38289ca800f 0x39400089b501ba 0x343418091007a) (w 0x212000c0030082 0xf4046805100f6 0xc0208095009e 0x1c5ca8078804f)) (q (w 0x19c0b2807c80c7 0xc027803d00e6 0x1bc08880630bf2 0xb240138007012a) (w 0x16cc04e4027807e 0xfe027808d0106 0x2ac03c83d90051 0x1a44003806f004e))) (q (q (w 0x11406b80348053 0xe8c04b4045809e 0x4a031c0030082 0x2c1bc858907f2) (w 0x337c09180b1067e 0x1364630869101b2 0x13c43168735053a 0x3240558041008a)) (q (w 0x1c013800300c6 0x10401e80168017 0x2c01440138142 0xbb2005c00700de) (w 0x2d1458380230ba2 0xcdc03c885b170e 0x9c05580d90006 0x5e003862d00de))))))) (q (q (q (q (q (w 0x57c4e786c507c1 0x7e401e816103ce 0x5c013800d170e 0x2c068806f0222) (w 0xa2005c0070102 0x2ba006c0030026 0xb431f805d02aa 0x13c341803d0072)) (q (w 0x3400580030082 0xcdc03c805b004e 0x9c05580d90006 0x1c00680d100de) (w 0xc01380008007 0x112000c00d0016 0x2001c035009a 0x11cc18440018592))) (q (q (w 0x406240078b52 0x3600085548017 0x197c38781b30075 0x5e02980830b52) (w 0xec27280250721 0x14c00f865f0e1e 0x158426d85910016 0x11a00fc0010016)) (q (w 0x14c32f803b0dfe 0x7c2778b6d00fe 0x400b84db096e 0x7601e801c802f) (w 0x1ac43c81a100b1 0x1c042f6809907d6 0x18423f803310d6 0x7601e801d010e)))) (q (q (q (w 0x12dc00e8b070aa1 0x8f413a8545072a 0x90200ec0170002 0x2c0068cc51946) (w 0x48c5dc8137058e 0x136c005862d1cda 0x9d400b8545003a 0x42b084b7047a)) (q (w 0x27c05a8006802f 0x2cc04e80a90c26 0x1cc04180510b52 0x104027803d011a) (w 0xe440054007802e 0x1c26d8591001e 0x40058561002e 0xda007c02b000f))) (q (q (w 0xe1a00bc05f1542 0x1fc00084db0012 0x3c00380170aa2 0x11fc15a40098002) (w 0x176401780150ae6 0x1c01e80ad0032 0x168c00840158012 0xec42ec8b891cc2)) (q (w 0x3c00384b70c5a 0x400a807f0012 0x398403a830e8013 0x236a008c03d07c2) (w 0x400580110afe 0xf475b89b50042 0x400185510082 0xe003800f0012))))) (q (q (q (q (w 0x2c11e80570ac1 0x1e0008003001a 0x1c051803d0035 0x197c354839a8013) (w 0x136c029811b0136 0x360058001007a 0x4278862d0d81 0x12dc00084db001a)) (q (w 0x40018009000e 0x26297803e8007 0x2b9c73085f500d1 0x362ef803d07c2) (w 0x240068001074d 0x25c03f81c1032e 0x12dc00980551d6e 0xc0008041009e))) (q (q (w 0x38a001c2c9000e 0x158409d807f174a 0x4005808f0006 0x266c018822c800f) (w 0xb4002804b1986 0x1a0c2b0803d0092 0x1c000800b0006 0x260248002800b)) (q (w 0x22c053863f034d 0xc07080070a5e 0x136a002c009000a 0x400180050086) (w 0x5c455e40078016 0x1426d80070006 0x1e00580010ac2 0x19423f80870e71)))) (q (q (w 0xc2ec863d0df6 0x154403f881c8013 0x13bc00284db0012 0x4003800301d6) (w 0x3ac2bf8b6a8013 0x242c38003000e 0x2c000800509b6 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h84 h96 h105 h107 h114 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u88 := (R u120 (R u96 (R u84 Z1207 84) 96) 120)
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456874 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z921 u20 20),(R u50 Z1710 50),Z2450⟩,⟨⟨(R u71 Z302 71),Z3947,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1132 u151 151),(R Z1900 u69 69),(R u120 Z2679 120)⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,Z1365,Z2124,(R u120 Z2836 120)⟩,⟨(R u70 Z677 70),(R u96 Z1519 96),Z2332,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u84 Z992 84),Z1775,Z2483⟩,⟨⟨Z368,Z3969,Z368,Z368⟩,(R u57 Z1234 57),(R u70 Z1944 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z554,Z4074,Z554,Z554⟩,(R u96 (R u84 Z1406 84) 96),(R u107 Z2203 107),(R u120 Z2897 120)⟩,⟨(R u71 Z726 71),(R Z1558 u32 32),Z2356,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2529 121)⟩,⟨⟨(R Z417 u105 105),Z3991,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1275,(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨(R Z601 u5 5),Z4108,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2259 107),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u96 Z781 96),Z1586,Z2377,Z3472⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3927,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z1860,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z457,Z4013,Z457,Z457⟩,(R Z1318 u122 122),Z2038,(R u120 Z2793 120)⟩,⟨⟨(R u6 Z641 6),Z4139,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1488,(R (R Z2299 u61 61) u173 173),Z3211⟩,⟨(R u65 Z835 65),(R u1 Z1658 1),(R u107 Z2414 107),Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3701,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z929 84),Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3951,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R u120 Z2690 120)⟩,⟨⟨(R u107 Z516 107),Z4057,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1373 u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2840 120)⟩,⟨(R u7 Z695 7),Z1525,Z2336,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u84 Z1001 84),(R u107 Z1783 107),(R Z2487 u128 128)⟩,⟨⟨(R u1 Z377 1),Z3975,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2729⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,(R u96 (R u84 Z1412 84) 96),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨(R u71 Z732 71),(R u96 Z1564 96),Z2360,Z3413⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3909,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1043,Z1830,(R u50 Z2547 50)⟩,⟨⟨Z428,Z3997,Z428,Z428⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1997 71),(R u50 Z2759 50)⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,Z1465,Z2263,Z3178⟩,⟨(R u1 Z795 1),(R u96 (R Z1634 u88 88) 96),Z2382,Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3933,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R Z1874 u5 5),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z466,Z4018,Z466,Z466⟩,Z1322,(R u120 Z2049 120),Z2817⟩,⟨⟨(R u6 Z648 6),Z4145,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,Z2304,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z854 50),(R u65 Z1676 65),(R u107 Z2419 107),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R Z1743 u114 114),Z2466⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3957,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1216,(R u6 Z1921 6),Z2700⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,Z1379,Z2156,Z2845⟩,⟨(R u7 Z703 7),Z1545,Z2341,Z3372⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1013,Z1795,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u1 Z386 1),Z3979,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1258 121),(R u7 Z1965 7),Z2736⟩,⟨⟨Z576,Z4085,Z576,Z576⟩,(R u96 (R u84 Z1418 84) 96),(R u107 Z2251 107),(R u57 Z2927 57)⟩,⟨Z752,(R u96 Z1569 96),Z2365,Z3425⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3915,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1053 u69 69),Z1839,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z437,Z4003,Z437,Z437⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2003 71),(R u50 Z2770 50)⟩,⟨⟨Z619,Z4120,Z619,Z619⟩,(R Z1476 u125 125),Z2275,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u1 Z806 1),(R (R u96 (R Z1638 u88 88) 96) u128 128),Z2392,Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3937,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),Z1881,Z2639⟩,⟨⟨Z473,Z4024,Z473,Z473⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u70 Z661 70),Z4156,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1509 96),(R (R Z2323 u105 105) u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u84 Z873 84),Z1693,Z2424,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z979 84),Z1749,Z2474⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3963,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2712⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4068,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1400 u20 20) u32 32),(R (R Z2167 u105 105) u122 122),Z2850⟩,⟨(R u71 Z717 71),Z1550,Z2346,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),Z1806,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z402 65),Z3985,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1269,(R u7 Z1974 7),Z2745⟩,⟨⟨Z580,Z4102,Z580,Z580⟩,Z1440,(R u107 Z2255 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z769,Z1573,Z2369,Z3445⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3921,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),Z1849,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z446,Z4009,Z446,Z446⟩,Z1303,Z2016,(R u120 Z2782 120)⟩,⟨⟨(R Z628 u69 69),Z4134,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1480 u125 125),Z2280,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),(R u107 Z2409 107),Z3524⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3941,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),Z1889,(R Z2644 u123 123)⟩,⟨⟨(R Z496 u43 43),Z4030,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2083 57),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,(R (R Z2328 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z898,(R u50 Z1701 50),Z2435,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z925 84),Z1715,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z303 71),Z3948,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u107 Z507 107),Z4052,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1370 u123 123),Z2126,(R u120 Z2837 120)⟩,⟨(R u70 Z679 70),(R u96 Z1520 96),Z2333,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3818,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R u84 Z998 84) u88 88),(R u107 Z1777 107),(R Z2484 u128 128)⟩,⟨⟨(R u1 Z370 1),Z3970,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),(R u70 Z1946 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,(R u96 Z1407 96),(R u107 Z2214 107),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u71 Z727 71),(R u96 Z1561 96),Z2357,Z3386⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,Z1037,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2531 121)⟩,⟨⟨Z421,Z3992,Z421,Z421⟩,Z1277,(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4110,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1457,Z2260,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u96 Z784 96),(R u96 Z1614 96),Z2379,Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3928,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),Z1863,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,(R Z1319 u122 122),(R u120 Z2040 120),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z642 6),Z4141,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1490,(R (R Z2300 u61 61) u173 173),Z3231⟩,⟨(R u65 Z837 65),(R Z1661 u161 161),(R u107 Z2415 107),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z931 84),Z1730,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3952,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u6 Z1915 6),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u107 Z519 107),Z4058,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1374 u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2841 120)⟩,⟨(R u7 Z697 7),Z1526,Z2337,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R u84 Z1002 84) u88 88),Z1784,Z2488⟩,⟨⟨(R u1 Z379 1),Z3976,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2730⟩,⟨⟨Z566,Z4081,Z566,Z566⟩,(R u96 Z1413 96),(R (R u107 Z2221 107) u123 123),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨Z735,(R u96 Z1565 96),Z2361,Z3415⟩⟩,⟨⟨⟨Z189,Z3910,Z189,Z189⟩,Z1045,Z1833,(R u50 Z2548 50)⟩,⟨⟨Z431,Z3998,Z431,Z431⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1999 71),(R u50 Z2760 50)⟩,⟨⟨Z613,Z4115,Z613,Z613⟩,Z1466,Z2266,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z798 1),(R (R u96 (R Z1635 u88 88) 96) u128 128),Z2385,Z3498⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),(R Z1875 u5 5),Z2623⟩,⟨⟨Z468,Z4020,Z468,Z468⟩,Z1327,(R u120 Z2051 120),Z2818⟩,⟨⟨(R u6 Z650 6),Z4146,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1502 u32 32),Z2306,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u50 Z863 50),(R u65 Z1679 65),(R u107 Z2420 107),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,Z939,(R Z1744 u114 114),Z2468⟩,⟨⟨Z315,Z3958,Z315,Z315⟩,(R u57 Z1220 57),(R u6 Z1923 6),Z2703⟩,⟨⟨Z532,Z4063,Z532,Z532⟩,Z1385,(R (R Z2164 u105 105) u122 122),Z2846⟩,⟨(R u7 Z704 7),Z1546,Z2342,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z1799,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z391 u137 137),Z3980,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2738⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,(R u96 (R u84 Z1419 84) 96),(R u107 Z2252 107),(R u57 Z2928 57)⟩,⟨(R Z760 u32 32),(R u96 Z1570 96),Z2366,Z3427⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3916,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1057,Z1842,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z440,Z4004,Z440,Z440⟩,Z1296,(R u71 Z2004 71),(R u50 Z2771 50)⟩,⟨⟨Z622,Z4121,Z622,Z622⟩,(R Z1477 u125 125),Z2276,Z3204⟩,⟨(R u1 Z811 1),(R (R u96 (R Z1639 u88 88) 96) u128 128),Z2396,Z3517⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3938,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1118 7),Z1883,(R Z2641 u123 123)⟩,⟨⟨Z474,Z4026,Z474,Z474⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2072 57),Z2823⟩,⟨⟨(R u70 Z664 70),Z4157,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1510 96),(R (R Z2325 u105 105) u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z876,(R u50 Z1696 50),(R u107 Z2425 107),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z980 84),Z1752,Z2476⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3964,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),(R u70 Z1938 70),Z2713⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4069,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u96 Z1402 96),(R (R Z2168 u105 105) u122 122),Z2858⟩,⟨(R u71 Z720 71),Z1552,Z2348,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1028 u5 5),Z1812,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3986,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1271,(R u7 Z1976 7),(R Z2747 u125 125)⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2256 107),Z3052⟩,⟨(R u96 Z771 96),Z1575,Z2371,Z3446⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3922,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),Z1850,Z2594⟩,⟨⟨Z450,Z4010,Z450,Z450⟩,Z1312,Z2022,(R u120 Z2783 120)⟩,⟨⟨(R Z630 u69 69),Z4135,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,Z2283,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u65 Z826 65),(R u1 Z1649 1),Z2410,Z3525⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3942,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),Z1890,(R Z2645 u123 123)⟩,⟨⟨(R Z500 u43 43),Z4031,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1351,(R Z2086 u43 43),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z673 70),Z4165,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,Z2329,Z3317⟩,⟨Z913,Z1704,Z2437,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z926 84),Z1720,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z308 71),Z3949,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z1905,(R u84 Z2682 84)⟩,⟨⟨(R u107 Z510 107),Z4054,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1371 u123 123),Z2135,(R u120 Z2838 120)⟩,⟨Z686,(R u96 Z1522 96),Z2334,Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R u84 Z999 84) u88 88),Z1778,(R Z2485 u128 128)⟩,⟨⟨(R u1 Z373 1),Z3973,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1246 121),(R u70 Z1947 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z557,Z4076,Z557,Z557⟩,(R u96 Z1408 96),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨(R u71 Z729 71),(R u96 Z1562 96),Z2358,Z3388⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3907,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1039,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2532 121)⟩,⟨⟨Z424,Z3993,Z424,Z424⟩,Z1280,(R u71 Z1993 71),Z2753⟩,⟨⟨(R Z604 u5 5),Z4111,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1460,Z2261,(R (R Z3104 u122 122) u128 128)⟩,⟨Z787,(R u96 Z1616 96),Z2380,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3929,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1866,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,(R Z1320 u122 122),(R u120 Z2043 120),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z644 6),Z4142,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1491,(R (R Z2301 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z840,(R u65 Z1670 65),Z2416,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z933 84),Z1741,Z2462⟩,⟨⟨(R u71 Z312 71),Z3955,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z521,Z4060,Z521,Z521⟩,Z1375,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2843⟩,⟨(R u7 Z700 7),Z1532,Z2339,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R u84 Z1003 84) u88 88),(R u107 Z1786 107),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z383 1),Z3977,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1255 121),Z1952,Z2732⟩,⟨⟨Z574,Z4082,Z574,Z574⟩,(R u96 Z1414 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨Z739,(R u96 Z1566 96),Z2362,Z3417⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3911,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1048,Z1836,(R u50 Z2551 50)⟩,⟨⟨Z433,Z3999,Z433,Z433⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2000 71),Z2761⟩,⟨⟨Z616,Z4117,Z616,Z616⟩,Z1468,Z2267,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z800 1),(R (R u96 Z1636 96) u128 128),Z2386,Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3935,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1105 u88 88),(R Z1876 u5 5),Z2632⟩,⟨⟨Z469,Z4021,Z469,Z469⟩,Z1333,(R u120 Z2054 120),Z2819⟩,⟨⟨(R u6 Z651 6),Z4153,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1505 u32 32),Z2311,Z3257⟩,⟨(R Z866 u20 20),(R u65 Z1682 65),(R u107 Z2421 107),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,Z942,(R Z1745 u114 114),Z2470⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3961,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1223 57),(R u6 Z1924 6),Z2704⟩,⟨⟨Z538,Z4065,Z538,Z538⟩,Z1391,(R Z2165 u105 105),Z2847⟩,⟨(R u7 Z706 7),Z1547,Z2343,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,Z1800,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3983,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2739⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,(R u96 Z1420 96),(R u107 Z2253 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z763 u32 32),Z1571,Z2367,Z3441⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3917,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),Z1846,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z442,Z4005,Z442,Z442⟩,Z1300,Z2005,(R Z2777 u56 56)⟩,⟨⟨Z625,Z4122,Z625,Z625⟩,(R Z1478 u125 125),Z2277,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z814 u145 145),Z1640,Z2398,Z3519⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3939,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1122 7),Z1884,(R Z2642 u123 123)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u70 Z667 70),Z4159,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1511 96),(R Z2326 u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u84 Z882 84),Z1698,(R u107 Z2427 107),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z981 84),(R Z1768 u43 43),Z2479⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3967,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R u70 Z1940 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4071,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u84 Z1403 84),(R Z2169 u122 122),(R u120 Z2888 120)⟩,⟨(R u71 Z721 71),Z1553,Z2351,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z408 65),Z3987,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1272,(R u7 Z1977 7),(R Z2748 u125 125)⟩,⟨⟨Z596,Z4105,Z596,Z596⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2257 107),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u96 Z775 96),Z1576,Z2372,Z3469⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3923,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),Z1851,Z2607⟩,⟨⟨Z451,Z4011,Z451,Z451⟩,Z1316,(R Z2034 u56 56),Z2787⟩,⟨⟨Z633,Z4137,Z633,Z633⟩,Z1486,Z2289,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z828 65),(R u1 Z1650 1),Z2412,Z3581⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3943,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),Z1892,(R Z2646 u123 123)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,Z1360,Z2117,(R u120 Z2834 120)⟩,⟨⟨(R u70 Z674 70),Z4166,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2330,Z3318⟩,⟨Z916,(R u50 Z1705 50),Z2439,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3697,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z928 84),Z1721,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),Z3950,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R u6 Z1912 6),(R u84 Z2683 84)⟩,⟨⟨(R u107 Z513 107),Z4055,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1372 u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2839 120)⟩,⟨(R u7 Z694 7),(R u96 Z1523 96),Z2335,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R u84 Z1000 84) u88 88),(R u107 Z1780 107),(R Z2486 u128 128)⟩,⟨⟨(R u1 Z376 1),Z3974,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2727⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,(R u84 Z1409 84),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u120 (R Z2908 u88 88) 120)⟩,⟨(R u71 Z730 71),(R u96 Z1563 96),Z2359,Z3390⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3908,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1041,Z1828,(R Z2537 u114 114)⟩,⟨⟨Z425,Z3994,Z425,Z425⟩,Z1286,(R u71 Z1994 71),(R u50 Z2758 50)⟩,⟨⟨Z610,Z4112,Z610,Z610⟩,Z1462,Z2262,Z3158⟩,⟨Z792,(R u96 Z1625 96),Z2381,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3930,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1869,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z463,Z4017,Z463,Z463⟩,(R Z1321 u122 122),(R u120 Z2045 120),Z2806⟩,⟨⟨(R u6 Z647 6),Z4144,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z845,(R u65 Z1673 65),Z2418,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R Z1742 u114 114),Z2465⟩,⟨⟨(R u71 Z313 71),Z3956,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1158 u88 88),(R u6 Z1920 6),(R u84 Z2693 84)⟩,⟨⟨Z527,Z4061,Z527,Z527⟩,Z1378,Z2154,Z2844⟩,⟨(R u7 Z701 7),Z1534,Z2340,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,(R u107 Z1789 107),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z385 1),Z3978,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1257 121),Z1958,Z2733⟩,⟨⟨Z575,Z4084,Z575,Z575⟩,(R u84 Z1415 84),(R u107 Z2250 107),(R u57 Z2926 57)⟩,⟨Z746,(R u96 Z1567 96),Z2363,Z3424⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3912,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1051 u69 69),Z1837,(R u50 Z2560 50)⟩,⟨⟨Z434,Z4000,Z434,Z434⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2002 71),Z2762⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,Z1471,Z2268,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),(R (R u96 (R Z1637 u88 88) 96) u128 128),Z2390,Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3936,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,Z1880,Z2633⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,Z1339,Z2059,Z2820⟩,⟨⟨(R u6 Z653 6),Z4155,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1508 96),Z2317,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u84 Z872 84),(R Z1687 u105 105),Z2422,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z1746,Z2472⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3962,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),(R u6 Z1925 6),Z2707⟩,⟨⟨Z544,Z4066,Z544,Z544⟩,(R (R Z1396 u20 20) u32 32),(R (R Z2166 u105 105) u122 122),Z2849⟩,⟨(R u71 Z714 71),Z1549,Z2345,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),Z1803,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3984,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1263,(R u7 Z1973 7),Z2742⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,Z1428,(R u107 Z2254 107),(R u121 Z2943 121)⟩,⟨(R u96 Z768 96),Z1572,Z2368,Z3443⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1065 6),Z1848,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z443,Z4006,Z443,Z443⟩,Z1301,Z2011,(R u120 Z2781 120)⟩,⟨⟨(R Z627 u69 69),Z4132,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1479 u125 125),Z2278,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),(R Z2404 u43 43),Z3521⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3940,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),Z1886,Z2643⟩,⟨⟨Z480,Z4029,Z480,Z480⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2081 57),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,(R (R Z2327 u105 105) u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z896 u114 114),(R u50 Z1699 50),Z2432,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,(R u84 Z986 84),(R u107 Z1774 107),(R Z2482 u128 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3968,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1232 57),(R u70 Z1941 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4072,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1404,(R u107 Z2201 107),(R u120 Z2891 120)⟩,⟨(R u71 Z723 71),(R Z1555 u32 32),Z2353,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R (R Z1821 u44 44) u164 164),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3988,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1274,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2258 107),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u96 Z777 96),Z1578,Z2374,Z3470⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3924,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1077 6),Z1852,Z2613⟩,⟨⟨Z453,Z4012,Z453,Z453⟩,(R Z1317 u122 122),(R Z2035 u56 56),Z2788⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1487,(R (R Z2297 u61 61) u173 173),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u65 Z830 65),(R u1 Z1655 1),(R u107 Z2413 107),Z3585⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3944,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),Z1895,(R u120 Z2678 120)⟩,⟨⟨(R u107 Z504 107),Z4049,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1362,Z2122,(R u120 Z2835 120)⟩,⟨⟨(R u70 Z676 70),Z4167,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1518 96),Z2331,Z3319⟩,⟨(R Z919 u20 20),(R u50 Z1707 50),Z2444,Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
