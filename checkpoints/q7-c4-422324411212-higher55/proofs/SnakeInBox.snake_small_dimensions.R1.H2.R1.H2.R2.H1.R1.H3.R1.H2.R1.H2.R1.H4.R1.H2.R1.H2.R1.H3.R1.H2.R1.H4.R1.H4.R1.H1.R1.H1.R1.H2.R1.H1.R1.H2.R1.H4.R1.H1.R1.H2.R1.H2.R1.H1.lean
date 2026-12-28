import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2443936 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422960712) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 3227907)) (node (node (lf 9961593105864873607174) (lf 123158724870216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538661720085) (lf 53332555816989) (lf 3178801)) (node (lf 13745439023113) (lf 4094074925) (lf 6913024035) (lf 3490139)) (node (lf 14966841503) (lf 6912860231) (lf 131957436268750) (lf 11274616837))) (node (node (node (lf 73733) (lf 98966247473176) (lf 73733) (lf 73733)) (lf 7315234853) (lf 1531274456545771540) (lf 3195149)) (node (node (lf 1187977) (lf 15033221216) (lf 1187977) (lf 1187977)) (lf 1396149973036711974) (lf 123709890977949) (lf 3506487)) (node (lf 7969822186296669536392) (lf 4228341791) (lf 136905372803273) (lf 3359079)) (node (lf 3422904355) (lf 8560226109437932765320) (lf 8892402629997261095088) (lf 835589))) (node (node (node (lf 1630343) (lf 11275124776) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 188022797254726) (lf 3408153)) (node (lf 29138736029715) (lf 136901614297257) (lf 6376087631) (lf 3227973)) (node (lf 4093911069) (lf 175926021586976) (lf 1071986469458493610) (lf 3359091)) (node (lf 774711505958748292) (lf 6241755205) (lf 141303956185273) (lf 12080021511))) (node (node (node (lf 630829) (lf 119858981978166) (lf 630829) (lf 630829)) (lf 797232803100295312) (lf 1117012018828214424) (lf 3227941)) (node (lf 117110136348821) (lf 11584834534455804051482) (lf 1585320401457348640) (lf 3260753)) (node (lf 6375612447) (lf 5704851525) (lf 130307833036972) (lf 3391869)) (node (lf 819750800901554310) (lf 6375989319) (lf 208914457788476) (lf 15704580202)))) (node (node (node (node (lf 9518817198302440767492) (lf 14630920282) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 696403) (lf 3326211)) (node (node (lf 1302663) (lf 136352864600136) (lf 1302663) (lf 1302663)) (lf 1387137825643986964) (lf 6241869901) (lf 3195187)) (node (lf 1261025489527685140) (lf 103916332548252) (lf 195720318304324) (lf 3375457)) (node (lf 6509830175) (lf 44535120453701) (lf 62129856946225) (lf 12214255621))) (node (node (node (lf 1122437) (lf 116558433779736) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 121510599237829) (lf 3326221)) (node (node (lf 1204243) (lf 15704342630) (lf 1204243) (lf 1204243)) (lf 105015777091735) (lf 123709890928797) (lf 3440955)) (node (lf 10404224882845128286226) (lf 105015844192430) (lf 136355549880520) (lf 3506535)) (node (lf 1351717) (lf 12175256455500821782594) (lf 811091) (lf 16107044869))) (node (node (node (lf 79791760605864921497911300) (lf 102266661453876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 1540282755110715414) (lf 3522841)) (node (lf 29139004497941) (lf 136901614280857) (lf 6376087583) (lf 3375433)) (node (lf 6241624093) (lf 5033730115) (lf 62129722712141) (lf 3506547)) (node (lf 30239724216359) (lf 15906480331) (lf 140754200363192) (lf 12482723847))) (node (node (node (lf 1679505) (lf 131953610063926) (lf 1679505) (lf 1679505)) (lf 3959857203) (lf 52233044189211) (lf 3309863)) (node (lf 1677910035) (lf 1548349) (lf 141302345474265) (lf 3424597)) (node (lf 4228112407) (lf 117111747289283) (lf 7584211051) (lf 3506557)) (node (lf 26940786663433) (lf 14966989007) (lf 901182) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 1187942) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 745555) (lf 3482023)) (node (node (lf 1695903) (lf 128657088397396) (lf 1695903) (lf 1695903)) (lf 103366442524836) (lf 53332555767837) (lf 3424565)) (node (lf 88520954929301) (lf 516155) (lf 195720318058532) (lf 3514795)) (node (lf 6509830169) (lf 1477220814650114056) (lf 1657386792527724592) (lf 13422362629))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 990910679573102740) (lf 3260687)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 104465954168982) (lf 1826911) (lf 3408193)) (node (lf 120407060603027) (lf 4228358193) (lf 1925227) (lf 3457387)) (node (lf 3557072931) (lf 981897982156300482) (lf 2039929) (lf 139271))) (node (node (node (lf 7379454313395251101828) (lf 123157382692916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8781505959783715651750) (lf 136903762026697) (lf 3277083)) (node (lf 83417800140907063963435012) (lf 1116994424494424216) (lf 123710025195679) (lf 3490121)) (node (lf 10805813397) (lf 1613893) (lf 925805) (lf 3424633)) (node (lf 56628540203047) (lf 1695823) (lf 1925339) (lf 14228185172))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 3691405347) (lf 12765561280206010400794) (lf 3457321)) (node (lf 3691175955) (lf 4094124085) (lf 9445746397716005126304) (lf 3359063)) (node (lf 10805829787) (lf 954875284611965060) (lf 7449960551) (lf 1105925)) (node (lf 1333088032240467976) (lf 1712209) (lf 141303956250849) (lf 11275477032)))) (node (node (node (node (lf 1597587) (lf 16107315312) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 6107586579) (lf 3178761)) (node (node (lf 139273) (lf 14630568026) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 6241820701) (lf 3359031)) (node (lf 101715631349909) (lf 516143) (lf 1612349146651181094) (lf 3424613)) (node (lf 2617548835) (lf 128107132035269) (lf 132507057856689) (lf 14630469637))) (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 7449485359) (lf 990910679573102740) (lf 3211543)) (node (lf 10134659219) (lf 101717107974313) (lf 794719) (lf 3359043)) (node (lf 1946378261) (lf 1441185969645944864) (lf 13355938164705535475786) (lf 3408241)) (node (lf 3557138469) (lf 7315497035) (lf 3080313) (lf 10200743943))) (node (node (node (lf 237573) (lf 136351522422836) (lf 237573) (lf 237573)) (lf 7583703081) (lf 123709622395033) (lf 3244321)) (node (lf 117108525670547) (lf 33539064422427) (lf 53332690051153) (lf 3293515)) (node (lf 14832607389) (lf 5167947843) (lf 892973) (lf 3539321)) (node (lf 100617059377319) (lf 7449747535) (lf 25502253148) (lf 15033491552))) (node (node (node (lf 385041) (lf 131953878499386) (lf 385041) (lf 385041)) (lf 92484965266054652776169490) (lf 999920078253801626) (lf 3244331)) (node (lf 100615985488019) (lf 4094074909) (lf 876643) (lf 3490135)) (node (lf 10671579287) (lf 5302198343) (lf 7449960495) (lf 1089553)) (node (lf 128105521160359) (lf 62127843418185) (lf 3162371) (lf 12215001142))))) (node (node (node (node (node (lf 286725) (lf 14227767313) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 132506252353737) (lf 3252619)) (node (node (lf 1302673) (lf 13422608456) (lf 1302673) (lf 1302673)) (lf 11363464594523139899412) (lf 51133398294605) (lf 3211569)) (node (lf 18143619768329) (lf 4094074909) (lf 7181459523) (lf 3178845)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 131957436268718) (lf 11275378728))) (node (node (node (lf 172037) (lf 100065759117336) (lf 172037) (lf 172037)) (lf 7315365933) (lf 1531270608053633044) (lf 3244301)) (node (node (lf 1319057) (lf 128657893703776) (lf 1319057) (lf 1319057)) (lf 1396149973036711958) (lf 121510733455565) (lf 3522871)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 136905372803241) (lf 3408231)) (node (lf 6644129827) (lf 8560262138234951729288) (lf 9445818464107209818288) (lf 1089638))) (node (node (node (lf 40134926082057) (lf 128654135607336) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 188022797254678) (lf 3424537)) (node (lf 46730922074131) (lf 136901614297241) (lf 778331) (lf 3293509)) (node (lf 6241394717) (lf 175925887369248) (lf 1941613) (lf 3391859)) (node (lf 1368103) (lf 7315497029) (lf 141303956054201) (lf 12080701492))) (node (node (node (lf 9887797121271134814212) (lf 123157516910646) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080961229026328720) (lf 1117015867454455960) (lf 3309861)) (node (lf 7822122132367603810436) (lf 11584834534455803985946) (lf 12986944728738600452128) (lf 3342673)) (node (lf 2080595991) (lf 5704884293) (lf 131957301805228) (lf 3416479)) (node (lf 1384489) (lf 7449731143) (lf 208914457788476) (lf 16107044871)))) (node (node (node (node (lf 1204357) (lf 15033171985) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 6107603027) (lf 3350935)) (node (node (lf 1433735) (lf 119860995244116) (lf 1433735) (lf 1433735)) (lf 11363464594523139899412) (lf 6241869853) (lf 3309875)) (node (lf 1261021641035644936) (lf 103916332482716) (lf 195720318304292) (lf 3408225)) (node (lf 2214830105) (lf 40136939708425) (lf 1657386792662171728) (lf 12214902838))) (node (node (node (lf 1220741) (lf 119856968712216) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 119311307415701) (lf 3162383)) (node (node (lf 1812111379) (lf 16107044966) (lf 1812111379) (lf 1812111379)) (lf 101717107859607) (lf 1008927827197264028) (lf 3522875)) (node (lf 10404368998033204142098) (lf 105015844192414) (lf 136355549880488) (lf 3539303)) (node (lf 29139809902627) (lf 12175328513094859710530) (lf 811059) (lf 16107217008))) (node (node (node (lf 110512261243017) (lf 109963242962996) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 123709622493385) (lf 3162395)) (node (lf 46731190542357) (lf 136901614182553) (lf 778319) (lf 3408201)) (node (lf 10805813403) (lf 97322144410151951708749891) (lf 893035) (lf 3252619)) (node (lf 56628003282983) (lf 14027432133) (lf 140754200232120) (lf 12483354682))) (node (node (node (lf 1286277) (lf 136351656640566) (lf 1286277) (lf 1286277)) (lf 3557187619) (lf 51133398278171) (lf 3375401)) (node (lf 30238650343447) (lf 499771) (lf 9445746397716005191888) (lf 3473749)) (node (lf 6375596055) (lf 918844288368394372) (lf 7584211047) (lf 3539325)) (node (lf 26940786647049) (lf 16040714443) (lf 770110) (lf 10200743953)))) (node (node (node (node (lf 1335431) (lf 15704342545) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 680003) (lf 3514795)) (node (node (lf 1695919) (lf 131955623329876) (lf 1695919) (lf 1695919)) (lf 103366442524820) (lf 6510321741) (lf 3473717)) (node (lf 101715631349911) (lf 4228309039) (lf 61029808365607) (lf 3539297)) (node (lf 87046200935750735069642768) (lf 1477224663142154248) (lf 141303419363561) (lf 13422862408))) (node (node (node (lf 73735) (lf 98967321215016) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 120960776315028) (lf 3293455)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 6510338139) (lf 3440961)) (node (lf 837756402579759250) (lf 4228358177) (lf 61030211084363) (lf 3285391)) (node (lf 29140078370853) (lf 1053955576194228418) (lf 3080313) (lf 1187847))) (node (node (node (lf 237585) (lf 12080431156) (lf 237585) (lf 237585)) (lf 1450033) (lf 119311307448473) (lf 3522847)) (node (lf 83418980732527781374738436) (lf 1531963) (lf 123160269275294) (lf 3539273)) (node (lf 12684894365) (lf 46734143692867) (lf 7584194637) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 5436465227) (lf 1925307) (lf 14630469639))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 3691405331) (lf 12765570287405265141786) (lf 3522857)) (node (lf 3691241495) (lf 4094124077) (lf 9445746397715736690848) (lf 3408215)) (node (lf 10805829783) (lf 1630279) (lf 61030076833871) (lf 1089543)) (node (lf 1333091880732508168) (lf 53331750412361) (lf 17249009904) (lf 12080021521)))) (node (node (node (node (lf 1597603) (lf 16643981329) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 1744981) (lf 3211529)) (node (node (lf 270353) (lf 128657491050586) (lf 270353) (lf 270353)) (lf 1499191) (lf 105180088500219139439820828) (lf 3408183)) (node (lf 101715631349897) (lf 516127) (lf 13208364209366475784230) (lf 3457381)) (node (lf 2885984291) (lf 128107668906181) (lf 141303419314385) (lf 14630821978))) (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 6376022087) (lf 3227927)) (node (lf 10403094675) (lf 101717107974297) (lf 6510338079) (lf 3490115)) (node (lf 4093878299) (lf 175926021685296) (lf 13355938164705535475754) (lf 3441009)) (node (lf 88253503491431971867082756) (lf 5436448837) (lf 3080313) (lf 10201653272))) (node (node (node (lf 368645) (lf 102266795671606) (lf 368645) (lf 368645)) (lf 91882494582086001678942224) (lf 136904298930329) (lf 3277089)) (node (lf 117110136283283) (lf 34638576050203) (lf 53332690051105) (lf 3342667)) (node (lf 2214846491) (lf 5704818755) (lf 132507057873069) (lf 3187075)) (node (lf 100617059360931) (lf 5302214727) (lf 25502253116) (lf 835591))) (node (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (lf 1482805) (lf 1810525) (lf 3260715)) (node (lf 711652314142883974) (lf 499765) (lf 811075) (lf 3539287)) (node (lf 12819095707) (lf 56630151028807) (lf 7449927759) (lf 1187973)) (node (lf 128104447385737) (lf 62128917192777) (lf 3187075) (lf 12482723857))))) (node (node (node (node (node (lf 548883) (lf 14228267092) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 3285391)) (node (node (lf 1433745) (lf 128656283091016) (lf 1433745) (lf 1433745)) (lf 1387141674136125476) (lf 6241869909) (lf 3309873)) (node (lf 18143619751945) (lf 851282596235411612) (lf 7315677221) (lf 3277149)) (node (lf 2214846489) (lf 113263053914246) (lf 131407344681134) (lf 12080021509))) (node (node (node (lf 303109) (lf 102264782405656) (lf 303109) (lf 303109)) (lf 11611234469) (lf 12544200348022960848916) (lf 3260685)) (node (node (lf 1450129) (lf 131956428636256) (lf 1450129) (lf 1450129)) (lf 1396146124410372118) (lf 121510733455517) (lf 3359035)) (node (lf 7969822190145161560200) (lf 105015911309487) (lf 132506789159081) (lf 3424615)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 9445818464106941382832) (lf 15704342533))) (node (node (node (lf 79790579942186610048679940) (lf 131952670539816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 188021991850006) (lf 3473689)) (node (lf 46731190509587) (lf 101716973658265) (lf 6376087583) (lf 3227975)) (node (lf 4093878293) (lf 1597507) (lf 7584194667) (lf 3424627)) (node (lf 30239321546787) (lf 7315628109) (lf 136904835801273) (lf 12214255623))) (node (node (node (lf 1286289) (lf 12214648886) (lf 1286289) (lf 1286289)) (lf 1080961228892078224) (lf 1794139) (lf 3211559)) (node (lf 1237015) (lf 11584825526706189451290) (lf 1585320401457250336) (lf 3375445)) (node (lf 4228112411) (lf 97926090784102505085681668) (lf 1957999) (lf 3441021)) (node (lf 26940786663461) (lf 7449862223) (lf 7449862207) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 15033573472) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 5704933443) (lf 3416479)) (node (node (lf 1695879) (lf 123159530176596) (lf 1695879) (lf 1695879)) (lf 1387141674136010772) (lf 53332555767885) (lf 3375413)) (node (lf 1261025489527685128) (lf 1564735) (lf 195719646969892) (lf 3440993)) (node (lf 53328528777241) (lf 1477224663142154308) (lf 1657386792662171696) (lf 12482723845))) (node (node (node (lf 1351813) (lf 10201382936) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 121510330671253) (lf 3211535)) (node (node (lf 3422724115) (lf 16643981414) (lf 3422724115) (lf 3422724115)) (lf 105015642742935) (lf 995415378645057692) (lf 3350935)) (node (lf 10404369013426366930962) (lf 105015844126878) (lf 131957033337000) (lf 3359083)) (node (lf 2751766563) (lf 12175328519692063703115) (lf 679987) (lf 16643981317))) (node (node (node (lf 6198790635083801870468) (lf 116560312827956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 136904298930389) (lf 3195163)) (node (lf 46732801155093) (lf 833265998702641304) (lf 778271) (lf 3424585)) (node (lf 10537361557) (lf 13356277955) (lf 7315742797) (lf 3375481)) (node (lf 56628540153895) (lf 14832738501) (lf 136904768684216) (lf 13422878792))) (node (node (node (lf 1417349) (lf 109963645616186) (lf 1417349) (lf 1417349)) (lf 3557187603) (lf 12765570287955625001034) (lf 3408169)) (node (lf 2080579607) (lf 33539064504365) (lf 8302034753247350751392) (lf 3490133)) (node (lf 6375858207) (lf 954873085387358340) (lf 7584211023) (lf 3383707)) (node (lf 10920688686960707141640) (lf 14966972615) (lf 7382745150) (lf 10201735192)))) (node (node (node (node (lf 1597575) (lf 15704662122) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 679955) (lf 3547567)) (node (node (lf 927837191354318982) (lf 136353669906516) (lf 927837191354318982) (lf 927837191354318982)) (lf 101167217803412) (lf 6510321693) (lf 3506485)) (node (lf 119307817394327) (lf 4228309023) (lf 61029808136231) (lf 3375461)) (node (lf 725166411895472272) (lf 1477224663142137864) (lf 141303419347177) (lf 14227767301))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 3288719399) (lf 118761551593620) (lf 3326223)) (node (lf 3422773267) (lf 855785096552431766) (lf 6510338139) (lf 3522881)) (node (lf 981871590655615122) (lf 4228259873) (lf 61030211084331) (lf 3309935)) (node (lf 3020234789) (lf 1679437) (lf 3080313) (lf 1105937))) (node (node (node (lf 368657) (lf 128654940913716) (lf 368657) (lf 368657)) (lf 3288719401) (lf 136903762026649) (lf 3178785)) (node (lf 99516071190675) (lf 34638710399027) (lf 122610177917086) (lf 3162443)) (node (lf 14832378013) (lf 4899512387) (lf 7584194605) (lf 3473785)) (node (lf 88859811120685952352403462) (lf 5436465223) (lf 1794235) (lf 14630838362))) (node (node (node (lf 918828892453732484) (lf 12483084346) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959840803) (lf 14967087323) (lf 3162411)) (node (lf 84022336846697872777953286) (lf 4094124061) (lf 9445746396616225063072) (lf 3424599)) (node (lf 12819112095) (lf 4899528771) (lf 61030076833839) (lf 139269)) (node (lf 1333091880732491784) (lf 62127843434569) (lf 17249009888) (lf 12080783412)))) (node (node (node (node (lf 873787397950718084) (lf 16644186232) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 46734814781461) (lf 3227913)) (node (node (lf 401425) (lf 131956025983066) (lf 401425) (lf 401425)) (lf 34638307680295) (lf 123709890978005) (lf 3424567)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 1612345298024710182) (lf 3506533)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 141303419314353) (lf 15033171973))) (node (node (node (lf 1237127) (lf 119858042454056) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 6376022039) (lf 3277079)) (node (lf 10403111059) (lf 136901614297269) (lf 6510338127) (lf 3178821)) (node (lf 6241361947) (lf 175926021685280) (lf 13355929156955920744490) (lf 3457393)) (node (lf 99517145063587) (lf 6241787981) (lf 3080313) (lf 11274616839))) (node (node (node (lf 630789) (lf 109963377180726) (lf 630789) (lf 630789)) (lf 132503030849705) (lf 136903761928345) (lf 3178789)) (node (lf 117108525703317) (lf 32439015923739) (lf 53332555735073) (lf 3178833)) (node (lf 2214846487) (lf 46734412161093) (lf 131957302051020) (lf 3219847)) (node (lf 783718705347707014) (lf 6375989323) (lf 25502122044) (lf 1106022))) (node (node (node (lf 385055) (lf 116561655005256) (lf 385055) (lf 385055)) (lf 33538661834789) (lf 53332555817045) (lf 3309867)) (node (lf 819742003734659206) (lf 499757) (lf 811043) (lf 3359067)) (node (lf 12819095703) (lf 6912811079) (lf 7449927727) (lf 10200743941)) (node (lf 101716705222793) (lf 101553310987325458780586000) (lf 3195139) (lf 12483436602))))) (node (node (node (node (node (lf 548899) (lf 14630469649) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 8855378520966094717072) (lf 3318163)) (node (node (lf 1695889) (lf 131954818023496) (lf 1695889) (lf 1695889)) (lf 1387141674136125460) (lf 51133398294557) (lf 3162419)) (node (lf 10330320810210796666888) (lf 103916332548268) (lf 7315431461) (lf 3318163)) (node (lf 53328528793625) (lf 1646665) (lf 1974385) (lf 12080685108))) (node (node (node (lf 565253) (lf 109961363914776) (lf 565253) (lf 565253)) (lf 11879686309) (lf 1531274456545656852) (lf 3293453)) (node (node (lf 1712273) (lf 136354475212896) (lf 1712273) (lf 1712273)) (lf 1396149973036613654) (lf 123709890928845) (lf 3391803)) (node (lf 1269787) (lf 105015911309471) (lf 136904835670185) (lf 3457383)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 9445818463007429755056) (lf 15704563818))) (node (node (node (lf 79791760533807327459983364) (lf 100067638165556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 188022797156374) (lf 3490073)) (node (lf 46732801122323) (lf 136901614280873) (lf 6376087631) (lf 3342663)) (node (lf 6241361941) (lf 4765294659) (lf 7584194667) (lf 3473779)) (node (lf 56627600613411) (lf 13758980293) (lf 140754200363224) (lf 12214919222))) (node (node (node (lf 1417361) (lf 128655075131446) (lf 1417361) (lf 1417361)) (lf 3691421747) (lf 52233044189267) (lf 3227943)) (node (lf 30238247673875) (lf 855787295844155546) (lf 1585320401323032608) (lf 3391829)) (node (lf 6375596059) (lf 117111478853827) (lf 62129856929895) (lf 3473789)) (node (lf 22542605918217) (lf 14027448523) (lf 901214) (lf 16643981319)))) (node (node (node (node (lf 1597573) (lf 835601) (lf 1597573) (lf 1597573)) (lf 1053944578930204834) (lf 5704933395) (lf 3449251)) (node (node (lf 1433759) (lf 14227914836) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 6510321749) (lf 3391797)) (node (lf 1261025489527668744) (lf 4228341815) (lf 1603340847549022244) (lf 3490145)) (node (lf 6509830173) (lf 12101424440460528091144) (lf 1657386792661942320) (lf 12483338298))) (node (node (node (lf 1613957) (lf 128653061865496) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 120960776315076) (lf 3244303)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 104465954168998) (lf 1008927826794610844) (lf 3375425)) (node (lf 120407194837147) (lf 105015575691422) (lf 136355079848104) (lf 3391851)) (node (lf 29140078338083) (lf 120410282221763) (lf 203416228479026) (lf 16644087928))) (node (node (node (lf 7379382255801213173892) (lf 119858847760436) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 123709622493337) (lf 3244315)) (node (lf 46732801187861) (lf 1116994424628641944) (lf 123710025195727) (lf 3457353)) (node (lf 12684861595) (lf 13624713411) (lf 7315742765) (lf 3408249)) (node (lf 56628540137507) (lf 15906480325) (lf 1153058409375531192) (lf 14227767303))) (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 3959873587) (lf 12765570287955625000986) (lf 3424553)) (node (lf 3691192343) (lf 33539064504349) (lf 9445746397716005191840) (lf 3539285)) (node (lf 86441664369572614550798358) (lf 954875284410613892) (lf 7584210991) (lf 57349)) (node (lf 1333091880732508196) (lf 8781650092566125297862) (lf 7382745150) (lf 11274616849)))) (node (node (node (node (lf 1335443) (lf 16107044881) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 6107586627) (lf 3383707)) (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 103366241058964) (lf 6241820749) (lf 3522869)) (node (lf 119309428007063) (lf 516151) (lf 1612349146651181126) (lf 3391845)) (node (lf 1008894837821505680) (lf 128106595147973) (lf 132507057856721) (lf 14228168788))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 4228259887) (lf 120960574849172) (lf 3227925)) (node (lf 5570256915) (lf 104465886920854) (lf 6510338127) (lf 3547567)) (node (lf 2214830107) (lf 4094042145) (lf 59930565173291) (lf 3375473)) (node (lf 3557105701) (lf 5167996997) (lf 3080313) (lf 1187975))) (node (node (node (lf 630801) (lf 131953475846196) (lf 630801) (lf 630801)) (lf 3288703017) (lf 136904298930377) (lf 3211553)) (node (lf 117108257235091) (lf 34638710399019) (lf 1843297) (lf 3195211)) (node (lf 12684861589) (lf 46734412128323) (lf 893005) (lf 3506553)) (node (lf 100616656707747) (lf 6376005711) (lf 7315628093) (lf 15033171975))) (node (node (node (lf 253969) (lf 128655343566906) (lf 253969) (lf 253969)) (lf 3959840787) (lf 14967070923) (lf 3195179)) (node (lf 100615582834835) (lf 4094074925) (lf 843875) (lf 3473751)) (node (lf 14966595743) (lf 56629748359235) (lf 7449960527) (lf 1187845)) (node (lf 128104447402149) (lf 53331750395977) (lf 17248944352) (lf 12214255633)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 1531274456545771588) (lf 3178765)) (node (node (lf 663569) (lf 136354072559706) (lf 663569) (lf 663569)) (lf 34638307680279) (lf 123709890977997) (lf 3473719)) (node (lf 7969714099905612644488) (lf 4228341807) (lf 13208364209366475784230) (lf 3539301)) (node (lf 3422871587) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 15033475168))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 6375923735) (lf 3375385)) (node (lf 1220629) (lf 101717107875993) (lf 6510338079) (lf 3195205)) (node (lf 2214830101) (lf 1441185969645944864) (lf 13355938164155175485482) (lf 3482023)) (node (lf 99517413531813) (lf 7315529805) (lf 141303956185305) (lf 11275395112))) (node (node (node (lf 630813) (lf 116560447045686) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 1117015867454554264) (lf 3195173)) (node (lf 117110136316053) (lf 11584834534455804051498) (lf 1585320401457348688) (lf 3211601)) (node (lf 4228128799) (lf 5167980613) (lf 131957302050988) (lf 3375485)) (node (lf 819747502366670982) (lf 7449731147) (lf 208914457788476) (lf 15704342535))) (node (node (node (lf 647199) (lf 119860189937736) (lf 647199) (lf 647199)) (lf 29140480991253) (lf 6510321755) (lf 3326251)) (node (lf 1253401) (lf 499741) (lf 7181492323) (lf 3391835)) (node (lf 14966579351) (lf 6912794691) (lf 110620845065368920025317422) (lf 10201636888)) (node (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 3219847) (lf 13422362641))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5245ac0df0869 0x36c21a48b7837a 0x1d043b6874c9173 0x1d9245dc5af0b6a) (w 0x22fe2ec88bd8c1e 0x18b2460c62d0101 0x2404085fd0eba 0x73e0e781d11187)) (q (w 0x15440e8c2fb0bb5 0x231e18e85e8918b 0x16ca464c7210a2d 0x233630b88cb8e9a) (w 0x1d34467c76d0d31 0x187a468c5b90542 0x234e03185f90eb6 0x17e400448d58012))) (q (q (w 0x23662fd80c711af 0x188246dc5670a31 0x18b446ec0630bfe 0x240dc88d291bf) (w 0x232630b88c891a7 0x1082470c6170dc9 0xa1a471c60d0dce 0x1bc2472c60d0d1e)) (q (w 0x3bc15148e191c2 0x23a6308871a91cf 0x2fc21048eb8a12 0x23be39f872691db) (w 0x1d8c3a748f18d3e 0x19aa47ac71711e7 0x2282335c7210eda 0x1db439648f78ace)))) (q (q (q (w 0x74429c872d8ebe 0x14e247cc4f90a96 0x14ea47dc4f90a96 0x2247ec4f90a8a) (w 0x23fe2ff85fd09f6 0x18a480c40b0b5d 0x142a481c5530aaa 0xd84286490589ee)) (q (w 0x24263b68720920f 0x242e13482f10509 0x82c32887330cf5 0x16400180010252) (w 0x15cc28b490d80b6 0x1dbc0ea838109fe 0xf541ca45738006 0x3bc2b9490f8722))) (q (q (w 0xa0c34686170e42 0x171a488c0250046 0xaf415949138be2 0x24542de87ac922b) (w 0x1c8430b874d122f 0x1e1407787890ae6 0x19ec040820d1222 0x17fc302862d0cca)) (q (w 0xc3b7864d0ca2 0x70c072805b0eea 0x8448745738476 0x23cc3474605804e) (w 0x20426085ea8cf7 0x75433386030c5e 0x8ec3ba80030ede 0xa0c48b878491e7))))) (q (q (q (q (w 0x94011868d0e9a 0x13041c084408507 0x13fc2d7490f8822 0x18b42ff8677041a) (w 0x1bc43a0890f0102 0x104447982830c2e 0x15cc09580ef0f12 0x1dd400180010ede)) (q (w 0x70c072805b00b2 0x243416c82dd05b6 0x1b1202dc1630476 0xf9428b42d98e96) (w 0x16f216dc3810882 0x1b4216ec6110eaa 0xcdc16f45738c26 0x1c5c28646c58d4a))) (q (q (w 0xb7c2d5850c8da3 0xcd40138025066e 0x185c30686a50e2e 0x23ce2de874d0e9e) (w 0x7d4486c2dd0ce1 0x185c19a86c49223 0x1e1413483370506 0x8c14446c5922a)) (q (w 0x24661348917804a 0x246e22083e30bcd 0x252479c05b11e5 0x1ddc3b88327064a) (w 0x243c2ea8798864b 0x7543a686170de2 0x18b433285bd0102 0x1e34094864d0bfe)))) (q (q (q (w 0x43b7823511e6 0x58c02c87750006 0x94010891101de 0xc9619282b691e7) (w 0xf4419286c50f19 0x243e30b86a48d8b 0xcdc141891185be 0x17fc326812904d2)) (q (w 0x1dbc36280810c5a 0x1e1402c87750002 0x1e2419a8235122a 0x24643c242838386) (w 0x90c2f446c5922a 0x17fc186862d0102 0xc9432682b707a2 0x1a3c362878d0252))) (q (q (w 0xa0c0fa866d0c1a 0x3bc3c488f30f5a 0x9401080010ede 0x58c07280590eea) (w 0x199a02dc05b0386 0x75431782838e96 0x1dd4001876f0102 0x75627b850c8007)) (q (w 0x1cea192c37b0a2d 0x1b163a883d18ea6 0x1434479c8f50b71 0x247601380251233) (w 0x17c43d4856b0bd1 0x24864748692923f 0x1b9a491c2c70b99 0x1c4434a49258ec6)))))) (q (q (q (q (q (w 0x1baa494c6ed124f 0x108c495c71b0e7e 0x1b4630686d0925b 0xaca497c6130dd9) (w 0x1a3c14449318572 0x24ce2dc874f0ec6 0x183449ac74f0b6d 0x1a5e30a8696926f)) (q (w 0x8c49889330f09 0x16ac48e4933804a 0x1e243c081c31266 0x1eb416082b2923b) (w 0x1e243c081c3123a 0x16e072805b01de 0x7c248ec4b10bd5 0x1e040128021121a))) (q (q (w 0x24e625a85ea9267 0x1c5c28c860d0e45 0x840f8493b8ad6 0x1b44336493d804a) (w 0x24fe15c82b08da3 0x1d3c4a0c7630ec1 0x25162de85dd1287 0x1e024a3c1f10f01)) (q (w 0xae4499493f927e 0x252630886709267 0x126c4a5c2eb0bb9 0x17ec2ea87030f1a) (w 0x108c3cc812b0c96 0x1d842f5843d0986 0x16dc3a7860d0dce 0x16401380230002)))) (q (q (q (w 0x1760c8816300ba 0x24f221ec2bd0561 0x1c0e347860d0cda 0x1e5449ec4090845) (w 0x1e0416085cb089a 0x1a5430986ed0e06 0x1e82381c0270046 0x1b2c4a6c39106fa)) (q (w 0x102421186e70c1a 0x113422b87950f22 0x8c01082bd0b96 0x16242ed494f804e) (w 0x1ac43b285e90676 0x24f22c4c60d0c1e 0x1e824a8c0270046 0x1624348491f923e))) (q (q (w 0x8c17d828d0d1e 0x130c2f54589804a 0x255648f879c92a7 0x1c0c4abc2fb0519) (w 0x1eb44aa894f0f0a 0x16c012802300ba 0x6443ce80ef0f12 0x7b449f878480bb)) (q (w 0x18443478671051a 0x843a787550c1a 0x1c0e18680250046 0x7b43c082c10561) (w 0xa34347860d0cda 0x16dc3d6843d0f0a 0x9401180210e06 0x7b43c04703861a))))) (q (q (q (q (w 0xcd4199870283db 0x1e2402d80e500ba 0x12e42f5405b81de 0x1c0e3ae864c80bb) (w 0x24fe040812b0c5a 0x25562f583e50bd1 0x16d2491c5271245 0x1acc30789598ea2)) (q (w 0x1d443a986b292b7 0x192e3ad864a92bb 0x1aba4afc60f0ea1 0x147a357c6990eda) (w 0x14842e3451f8ae2 0x258e388864692c3 0x16dc4b2c10f0eae 0x25a63b1871692cf))) (q (q (w 0x1a3a4b5c4b10bcd 0x149c4a3496d8ec6 0x179a4a3c0250042 0x12f427283d987b2) (w 0x25c615e85ca92df 0x19024b9c60f0e19 0x84087828d12da 0x259a4bac0250046)) (q (w 0x7d24b3c0230042 0x1e8412c84f70da2 0xb0429087810f52 0x9401085cb0b8e) (w 0x25343c846d1804e 0xaf40e185c9128e 0x251e0138021122a 0x18b4040857d0f41)))) (q (q (q (w 0x130c095864d0bfe 0x1dbc2f585e90996 0x602c87750002 0x16627b856b0a31) (w 0x193622689510f29 0x145a3b7c4f70a39 0x25de2b5894d89ee 0x1ba2000c1630001)) (q (w 0xbec4ba4979917a 0x25ee45e869092eb 0x10f44bec9750f09 0x1e240728001061a) (w 0x752000c05b01de 0x1eb24bfc027004a 0x602d800112ce 0x177202dc92d120d))) (q (q (w 0x1d4c337496792f6 0x26062bd85e68cdf 0x1dba339c6150ce5 0x232e46586170e42) (w 0x17624c1c2bd0b99 0x16b421149858aa2 0x1b9c3b1870a930f 0x262e4bf87a09313)) (q (w 0x7c414881f70f01 0x70c2e6833d05d2 0x10f448a82bd061a 0x25f44c6c0250042) (w 0x190c30786b30f12 0x43c32286110ce2 0x263e0c880210046 0xac44c8c30d00b9))))))) (q (q (q (q (q (q (w 0x263e3c4898f0b86 0x25d43c2864d1319 0x184437386b30ce2 0x190c322860d0c1e) (w 0x8c010810f0c82 0x10f4186891e8c9b 0xb040e181ec92eb 0x183433682b1056e)) (q (w 0x1624347830d066a 0x8c01082fb051a 0x25d43c241ed804a 0x17c43d4864d03da) (w 0x7b63c4898f0f3a 0x7d412a837d0005 0x1e04302839103e2 0x172c36882c10f22))) (q (q (w 0x19c43c48027004a 0x43c32286110d9e 0x25fa001c0210046 0x1a4c30887a10e36) (w 0x8c19b8589851a 0x1a3c4ab4605804a 0x18140fa866d0c1a 0x842e582c10f02)) (q (w 0x25c43c280250046 0x25f2001c7890006 0x184433886cf128e 0x8c010810f0c8a) (w 0x184c34a89568c0b 0x253c3c289510dda 0x6443ce844d0f2a 0xc01280230c0a)))) (q (q (q (w 0x3bc3c480ed03da 0xbc4170400381ca 0x204305863483db 0xac40e189328c0b) (w 0xf5c1ec4635856e 0x176c29a82e287b3 0x17443c687a505d6 0x17a426187990baa)) (q (w 0x1e1431a830d0bd6 0x3bc3c4800101ca 0x1d843a686170d4a 0x1eb42db874f0c1a) (w 0x183434789570006 0x9401185b70e9e 0x176a000c0030f5a 0x18d617580038aa2))) (q (q (w 0x13fc322c37d0a2d 0x19c648487148c9b 0xc3418b843d0f11 0x1b4602e879c8d4b) (w 0x247c368493388b6 0x172a368c0e50d4a 0x39435282c91266 0x636880010efa)) (q (w 0x1102352c76d0de1 0x19ac0f846d191c2 0x1d4c37a466b8a3a 0x247e18b85ea8deb) (w 0x9401182fb0b11 0x24ce25c891e8b13 0x1eb400085890f09 0x1626338851c8003))))) (q (q (q (q (w 0x14324a3c1c30565 0x253e37586110e36 0x17a24a8c2c90b95 0xba42ee4975862e) (w 0x2636492874e92fb 0x17aa4c7c54b0f49 0xb743674993861a 0x26562b285e885bb)) (q (w 0xac24cbc73f0d9d 0x16a4483499982ea 0x267622c84f29337 0x169a4cfc043021d) (w 0x19c03480a70ac2 0x268e1e6836e9343 0xaae0d282ab0529 0xc1e184806f060d))) (q (q (w 0xc261a783c706dd 0x142a36ac75b0da9 0x24ac20f49a59242 0x1d824d3c3610a12) (w 0x22fc38c49a9926e 0xd844d6c5091357 0x26c617d85dc935f 0x20624d9c92f0841)) (q (w 0x26cc3ab49b58b4e 0x26de2a585d89367 0x235a4dcc37d0881 0xd441d048d78bf6) (w 0xd8428449bb86e6 0x26fe0668420937b 0x22fc3a849c18812 0x27162d9881c9387)))) (q (q (q (w 0x18a4e3c4b109e1 0x6c1c249c98c3e 0x20740f0c2c103c2 0x1c8430b874d0b72) (w 0x15940e183730a36 0x169410083a1040e 0x21c04287b70a4a 0x272e05380a50142)) (q (w 0x3bc308869f0549 0x1fe43fa872704ce 0x70c16082c70a36 0x804103837d0aca) (w 0x115429187ed0b4a 0x146e05380a50142 0x25c07380eb039d 0x1912073c7b30eee))) (q (q (w 0x185c39080eb8ae2 0x146c40e85b90e9a 0x272c4008361100a 0x205427c81a906a2) (w 0x272e2b885188a37 0x205427c851b0a11 0x33449e451b8e2e 0x27360648286927b)) (q (w 0x146c2a185850b45 0x29c0528087010a 0x185c39089ca8a37 0x16fc40e85b30e9a) (w 0x2840ff82070386 0x25d24e7c4f9014a 0xae43fc89d18ae2 0x7424e9c815139e)))))) (q (q (q (q (q (w 0xee41d449d58a96 0x82c20c853f0a76 0x74c136831d0b5e 0x19dc36b86670012) (w 0x18bc2ff86030bfa 0x9040b680810c5a 0xddc1bd85e70bd2 0x70c10085251002)) (q (w 0x28404b85190a2e 0x1cbc3d98777014a 0x6e42b881e30e86 0x1c844e987f50362) (w 0x20742d9874d0c2e 0x13e428d89cf0b86 0xa8a1bdc1a9102a 0x3ce18a80f304ce))) (q (q (w 0x18b4332808103a6 0x146e11a87b3012e 0x103c14381490841 0x18c1b2826d018a) (w 0x17f431086bf0012 0xe241ea851b0bfe 0x162c2c683470776 0x1c8439d85190a2e)) (q (w 0x1d4430b860f0d32 0x1ddc04b85b30e9a 0x78c373868f0f66 0x81c0f083a0818b) (w 0x2143db85270402 0x29c05280a1010e 0x162c464873683c3 0x1134406837d07f6)))) (q (q (q (w 0x7844008361100a 0x30c08541e186a2 0x1b0c004804906ca 0x181c07385f90c36) (w 0x1fb43fc85fb0bfe 0xae432e865f0cc6 0x3143fa81bb058a 0xe241ea821903fe)) (q (w 0x70c0cc83470776 0x146428b858b0b1a 0x184c390873b0c8e 0x1d443ab86170c1e) (w 0x78440e85b30e9a 0x29405080970a12 0x1c5c0d487b30eee 0x20642a2856703c6))) (q (q (w 0x31640a84f906f6 0x1b6a073c5610b41 0x19fc0f0c3a90c16 0xdee07784448433) (w 0x2021c4c3730889 0xc5c150451b91be 0xfec2b4858a8bff 0x17f63ae85fc8c07)) (q (w 0x42a303c30d056d 0x14221c5c4450716 0x39a305c4f90a8a 0x31440840e78aca) (w 0x16441e88642818b 0x1fe40778259021a 0xba42ed43d1857a 0x6441e8465d8522))))) (q (q (q (q (w 0x1d840d483fb0cba 0x203428381b70fea 0x11543f68043089a 0x3143f88361100a) (w 0x197e18b82a287a3 0xf7425981e10c11 0x9cc29c84430012 0x1a64378865f0b5a)) (q (w 0x644086863f0c2e 0x16943fc856501de 0x19742e185c5057a 0x1fb402183d11032) (w 0x20142268455101a 0x2941b0835f06aa 0x13e43d98777014e 0x1d8439781a9102a))) (q (q (w 0x1fc40db87f5035a 0x23520f0c507018a 0x1ddc04b80c30196 0xe241d043d18f66) (w 0x102405380a10b8a 0x16ba1c4c451100a 0xa5415e87f904e6 0x17e400480a901c6)) (q (w 0x1244031861f0bf6 0xd6c20483d10842 0x201440687ed06c6 0x2004228845708ba) (w 0x25c032877b03c2 0x205427c87b30eee 0x6d43a186e70352 0x1fc40db87f5035a)))) (q (q (q (w 0x152c2ed41e1818a 0x150c2a289b48c13 0x142232ec0a7014a 0x13e40f086638a96) (w 0x43a0f0c717102a 0x1acc323834303d6 0x1d443ab860f0c26 0x1422333c1910b7a)) (q (w 0x19fe27c854d06c6 0x1762347c1cd0a39 0xc5c19e4699891e 0xa5c17485de8d7f) (w 0x107c2108507017e 0x201420481a9091e 0x1b0e17486088bbf 0x2405480e3052e))) (q (q (w 0x18c30f85fb0bf2 0x1fb41e884210932 0x26f41ad880108b2 0x1943bd854b0a12) (w 0x13e43d98777012e 0x2034402867f0812 0x1fd438b85df0352 0x1fc40da81ad036e)) (q (w 0x20543738761018a 0x112c0c8880c8153 0x42c08480431002 0x17641e0806287a3) (w 0x13e42a582ff0a12 0x1a1c2fd861f0bbf 0x1ddc04b82d504f2 0x104c46b467f902a)))))))) (q (q (q (q (q (q (q (w 0x19fc2ef85af0c3e 0x112c40686670682 0x10c0f581031002 0x13e43d98777012e) (w 0x6d43b087430e2e 0x1d4430786b3035a 0x2fc1e880ef01d2 0x16e43ab86130c8e)) (q (w 0x20540f0881d0152 0x177e06287f1036e 0x199e1aa83750721 0x153433fc35f0a11) (w 0x17e42fd861f00c6 0x112c40086670012 0x43c0c8818b101a 0x2fc1e880e90bbe))) (q (q (w 0x13e43d98777012e 0x6b40da8717102a 0x1d5430886cf0152 0x16e43ab86130c8e) (w 0x78440e80c50fe2 0x6dc3fa81a9052e 0xa5a0f0c0c50fe2 0x6a40f087ed01be)) (q (w 0x1fc405481b70fea 0x20543b086c3018a 0x81a062c9370153 0x78605280a10582) (w 0xa421e8c3fb0b21 0x22f438c45df857a 0x206446d88108bf3 0x7fc10381c30a46)))) (q (q (q (w 0x17a22fdc0a50142 0x12e42f34613861a 0x17fa323c5690c3f 0x8043fc81c304ce) (w 0x2840db87f10582 0x1a1e2e281a9014a 0x1424367c5f90c11 0x205432e84f905d2)) (q (w 0x200422b880c917b 0x42c08480430322 0x203422688049193 0x96440083d106c2) (w 0x26841a888190712 0x232405f8297117a 0x19040d480a501de 0x170c32e87390de6))) (q (q (w 0x1fe416387f10b8a 0x1fd416487ed057a 0x2a4306869b0d0e 0xe26062881d102a) (w 0xf46187826f11cd 0xce608781eb0671 0x123c21189790bc1 0x2034400840906c2)) (q (w 0x115422d845d100a 0x20642f885a28bc3 0x17a440685650ad2 0xac418683390322) (w 0x232407280ef0ff2 0x15842a585e10fda 0xa5414880bf05d2 0x17ec3f881b70fea))))) (q (q (q (q (w 0x1c8c062881d0712 0x2a430686410d62 0x29403480670352 0x2a640a84f9014e) (w 0x10241b0892d0a1d 0x115c2268801100a 0xce62b2861e818b 0x145a1c4c6471031)) (q (w 0x185435a45e18ae2 0x26f41b0892c8bf7 0x197618889388c2b 0x142a343c54b1029) (w 0x1c5c28546b589f2 0x22f62db874f0c1a 0x17a2464c5690bcd 0x3ac40848db8622))) (q (q (w 0x205427c88bc81d7 0x1594322881091bf 0x13e405380a50b46 0x1a40338561102a) (w 0x24dc3018818926f 0xce42d049a1902a 0x26842df86031032 0x123c40284511002)) (q (w 0x1c8439c87650bb2 0x1c6430b860d0c1e 0x29428587150e2e 0x1a40338561014e) (w 0x13e405480c5101a 0x102421040c5902a 0x180e16385c88673 0x1a1c46f80c51039)))) (q (q (q (w 0x241a062c0bf0152 0x39c2f3471791e6 0x185c39080ea81cf 0x13e4343850b0e2a) (w 0x1a1e40088150152 0x115c406848f0671 0x143a46fc451100a 0x1bc438d84411376)) (q (w 0x1b9437586170c22 0x29c050854b11be 0x1024054881509f2 0x203425c8451100a) (w 0xe22287c68708ae 0x115c406850f0a42 0x137a287c8150d0e 0x102420f46878966))) (q (q (w 0x148449b880091bf 0x12c423d84f091e7 0x20342b485e70bb2 0x1d9447983891032) (w 0x1c6430b860f0e42 0x28c2a5850b0e2a 0x16fc05484f9014e 0x19c0734389902a)) (q (w 0x206405380a500d2 0x20541c484b91192 0x39e21e87f880cf 0x110c186829f01ca) (w 0x13c42b284b10bde 0x29405185f10b4a 0xc34073429f814e 0x110c2f780e501de)))))) (q (q (q (q (q (w 0x170c361829281cf 0x15a407384b109e2 0x107c23d829f1032 0x1d043b286eb0b5e) (w 0x185c30786110de2 0x1fd438a87190e36 0x3342048361120e 0x11343f68801100a)) (q (w 0x19c406845b08ae 0x205427c80a70146 0xe2428780c50152 0x2a61b0841e80cf) (w 0x110a062c2590b19 0x1a943a640e781de 0xe260c884e0853f 0x1bc430b870909c1))) (q (q (w 0x17be0db828c8a1f 0x1d42307c6d10671 0x16dc270861192e6 0x11d426a46c38322) (w 0xe8223ac0870106 0x1a43bd838506de 0x29c05080870f6e 0x1104470841e8da3)) (q (w 0x1d46204837d06c2 0x1dee37987630e85 0x1d0630b87410b5d 0x1ff4470c3110bd5) (w 0x24de4d985b891e7 0x6dc1428921120d 0x1c963a987249243 0x179a34ec7530d39)))) (q (q (q (w 0xfec26f49738ad6 0x184630885b29343 0x24124d9c5430a11 0xd4421a49b5836e) (w 0x273e16782949377 0x26124ddc0bf1375 0x1c2a4e9c60d0ec2 0x13842ee89d79282)) (q (w 0x20524edc2fb13b3 0x277e46489dd8ba6 0x17ac4ef83110ff9 0x27864e185b493bf) (w 0x1cda4f1c0df0249 0x15444e147378eda 0x150c2d149c38b6a 0x1d842f385d90aca))) (q (q (w 0x2942da874f0c1a 0x13dc40849e5814e 0x18343b085d893cf 0x185c3af85d88c1b) (w 0x1a9438446178e42 0x27ae072844293d3 0xa124f6c2f10bb9 0x39422349ef92ce)) (q (w 0xb2422a89e293e3 0x26c24f1c0a30142 0x1cb429d49f39352 0x27d61cf88008e5b) (w 0x179a387c7110e1d 0x15942d149f78ae2 0x1c3425a838893f3 0x145a4acc9590ea6))))) (q (q (q (q (w 0x110437b873f0e4e 0x1a425549fb86fa 0x4ec48149fd80ca 0x27942ec85dd1032) (w 0x204316875d0c42 0x110c12283e302d2 0x11bc2f385eb0882 0x1db43b086ff0de2)) (q (w 0x16dc3a7874d0ec6 0x1ecc04b877708f6 0x27f4404841109d2 0x18861be84448277) (w 0x4ea316c62f0101 0x1ad209dc8090986 0xdf44a6462f8a8a 0x207422684ac8de3))) (q (q (w 0x27f403280690276 0x1bb449382868277 0x16cc4c6841e895b 0x1cf639f873c8ddb) (w 0x2062481c3730881 0xc3415749278ad6 0x152c4ee87fc931b 0x1d8c3b085d91296)) (q (w 0x277a4eec5b50e9e 0x277e2f888190986 0x11ec4ef89dd1039 0x1a425584f31012) (w 0x29c09d80a300ca 0x2334390413b88ea 0xe9c1b383848957 0x2843db8087074a)))) (q (q (q (w 0x23bc37b47b7814e 0x27761b0838c919b 0x26f24e9c9d30e45 0x162a4efc4f70aa2) (w 0x1adc35149e58aa2 0x1d9434e82a28d47 0x27fe2e8881493fb 0x1382500c5d50ff9)) (q (w 0x252c5004a038282 0x1d3c3b187610276 0x1d4c3664a0588f6 0x154430b89768d9b) (w 0x28262ea832c940f 0x1c62321c7530c85 0x22fc3744a0b8ea6 0x1ba245fc361083e))) (q (q (w 0x154445f46e98ea6 0x281a506c819117f 0x204440c847b06fa 0xd4438c8508941f) (w 0xdcc3b2839f0ea6 0x13dc2a88a070bb2 0x17c440c8a0f1002 0x29c050847b09d2)) (q (w 0x148c2d244e99022 0x159402188190fe2 0x1c6c28b839113be 0x1d8c39f87210d96) (w 0x1b9437386eb0eda 0x29427b8361083e 0x159c4ff46e7814e 0x20041be86e68acf))))))) (q (q (q (q (q (q (w 0x13cc22d84570fda 0x2014257840909d2 0x28c032806908f6 0x1964088475014e) (w 0xe4c222810309cd 0x1cfc38486c90dee 0x1a639087270eda 0x1a41be85671299)) (q (w 0xfec22a87ed08f6 0xdf409d849d101a 0x204403284511002 0x159c4e9851680d3) (w 0x20041be80690b52 0x194408847b08a2 0x11ec4c240698276 0xdcc1be89f48207))) (q (q (w 0x40a257c0a70142 0x145c39187630ec2 0x26b2081c81109ee 0x154408184af06a2) (w 0x11ec408806909ee 0x1a609d88110ace 0x3aa081c5210f6d 0x174440a854b0c2e)) (q (w 0x40c400881109ee 0x206409d806508f6 0x1744033406580d2 0x107a032c13b00ca) (w 0x1ccc31e4067929e 0x1a604080f50c62 0x3ae015802f086d 0x13a62d7877b0881)))) (q (q (q (w 0x159e28b86710a11 0x185e44f845110fd 0x1d1a1d9c34f0765 0x1d6c315467191d6) (w 0x13dc27c88a88c57 0xd8433889008dcf 0x9a4133885a8ce3 0x6dc1b080668e13)) (q (w 0x2a620580a880cf 0x1c66015802f0869 0x180a38dc7430b5d 0xc3c15047278a46) (w 0x13dc4d3474384de 0x1ede17588768ef7 0xa54148815701c5 0x24060c0832c91d7))) (q (q (w 0xc8c4a6c4cd0bd5 0x125450185dc929f 0x111a4d3c7650e1a 0xa7e1be85b3053e) (w 0xca6195808f0651 0xcae137831d05c1 0x15762ae80730abd 0x16342ed89410e71)) (q (w 0x274e27b85188abf 0x1c824efc4111115 0x15442af47218e6e 0xdcc1f8839e8e6f) (w 0x280e29385cc93eb 0x176a503c4b50bcd 0x17623b0c7630ec2 0x8d41504a0f88fe))))) (q (q (q (q (w 0x1d2c3604a11846e 0x17f62fe80088d83 0x1bca509c4930bb1 0x11fc4454a159282) (w 0x28662a385da942f 0x286e26184110881 0x189e03187070c4d 0x28760648303050d)) (q (w 0x177250fc4bf0bd5 0x288e24a8a218606 0x1d3a315c62b0101 0x1d8c39747618ec2) (w 0x2896261888a8e5f 0xa14348c7530d21 0x1d863b085b6944f 0xe92398c73f0e61))) (q (q (w 0x64419e473f8096 0xc2601783089453 0x7021d9c3c70765 0xbc1b841c1805a) (w 0xdae017836a86e3 0x7721b7c02f06dd 0xfc0ef41dd807e 0x65e051819683bf)) (q (w 0x3f2131c0a504c5 0xf407d40fd807a 0x13e01d804e81f7 0x652026c03b0099) (w 0x29413241958146 0x986052826084cb 0x101a071c02b01c5 0x29c2024407814e)))) (q (q (q (w 0x14601d8050880b 0xe121b6c02f06d9 0xbc4d143858082 0x34601180d09347) (w 0xffa024c0210091 0x27c20043ff813e 0x11601080448803 0xff2023c021008d)) (q (w 0x9c1b243fd813e 0xe0e01c838286cb 0x3d20e9c03703a5 0x940dd40f5806a) (w 0x34e01180d28377 0x96a0c9c09b0325 0x13fc28f425b813a 0x40e22881028a3f))) (q (q (w 0x159a0e7c037039d 0x1804004456789ee 0x180631280628013 0x18a311c62300c5) (w 0x18c404040638c52 0x20631980808c4b 0x9e20b7c65302dd 0x1a2413c46298d16)) (q (w 0x18c635c834a84f3 0x16ba1a5c6bb0695 0x1d142d746338e8e 0x16be3a485ae8ca7) (w 0x1c02344c7110df1 0x1c441a5468b8e22 0x192635b86488697 0x5ba355c6b70d55)))))) (q (q (q (q (q (w 0x1db437e416f8d6e 0x18c63b686308d6f 0x1bfa353c7630d4d 0x1d8c38d46b98ec6) (w 0x194e3a986528d77 0x19da33ac75b0ce9 0x1d7436b46778eba 0x9e63ae82788daf)) (q (w 0x18da30ec74b0c39 0x1d2c31d46378e96 0x19863a586608c77 0x1b82004c74b0011) (w 0x1ccc30046e18e66 0x189639986248c03 0x20236cc7070db1 0x1ab403140818e0e))) (q (q (w 0xf601e801c80c7 0x72046c08d0039 0xc400e46ad8ee2 0xee01d801c8063) (w 0x7201fc03f0039 0x22400e40418082 0x22e045801c8113 0x7237cc7b50039)) (q (w 0x1f2c00e46fd8faa 0x1c063df801c8dff 0x72383c7dd0039 0x1f0c00e47118f76) (w 0x1cce3e6801c8e37 0x723a2c7e10039 0x1f6400e47478fd2 0x1d2e3e3801c8e93)))) (q (q (q (w 0x723a9c7d10039 0x4404a401d8fca 0x4e00980948023 0x12200ac0150129) (w 0xcc02240498066 0x11e0198046808b 0x112024c0990091 0x26402340458132)) (q (w 0x13e014804e808f 0x142026c0290099 0x7c35640518052 0xc63b98030812b) (w 0x1be201dc0290075 0x1e6c37e46ad8ef2 0x1bf63c786fe8df3 0x1c1a37fc7830e01))) (q (q (w 0x1dfc38847018f46 0x1c463c3871a8e0f 0x1d1238dc7930e65 0x1ebc3a347338f4e) (w 0x1d1e3cf87488e8b 0x1d4a3a4c78b0e95 0x1eac00e474b8f2e 0x1d4e0da8904803b)) (q (w 0x73415086af0675 0xcea357c26f061e 0x8b40e0475b861e 0x36c3aec2950526) (w 0x1db60db890a8ec7 0x1dc641082c3108d 0x176a3c7c0710265 0x15443b6879b92f6))))) (q (q (q (q (w 0x5c3b147a785e2 0x20ac07788608ec7 0x14605080508f6b 0x3ea3ddc8f71145) (w 0xac14a47bf82fe 0x23c26947c3805a 0x1f1e18e85ea89a7 0x1f2e2a8854b115d)) (q (w 0x216a3e6c4f90a11 0x1b9c33147d1923e 0x21a446488668cc7 0x23843e847d58f8e) (w 0x1f6627f89ca8fa3 0x219a3eec3ed0709 0x3bc22347e18a96 0xfa41f683a48fcb))) (q (q (w 0x1fa613782a087db 0x23de25c84c3112d 0x272e2468363083d 0x1be2357c2590d5d) (w 0x202400a80110026 0x27c04d84e49013 0x28b61e289c89457 0x172517c6370c45)) (q (w 0xb0c2e54a318622 0x146a51ac4551467 0x108251bc321063e 0x163a51cc0cd08fa) (w 0x7343ec4a3b84b2 0x28fe0d98284947b 0xfdc26f42ed85da 0x72c0e388c287ef)))) (q (q (q (w 0x203c3ed851a9483 0x291619085ea9487 0x207a20cc4190011 0x197441e4a47819a) (w 0x103420788d68cbb 0x16a420e850c9493 0x9a4176441d8512 0x292e0db851085db)) (q (w 0x153627c854d0a75 0xb82526c0430729 0xfa527c2870272 0xa1a528c0150022) (w 0x9a41778a53819e 0x295e204844294ab 0x140e20685030ca5 0xf6426f4a59841a))) (q (q (w 0x10341ab841e94b7 0x8e412181ee86af 0xd844cd841e94bb 0x26404e81f49337) (w 0x29861b0842294bf 0x18740e3804703e1 0x31c4e4862311ae 0x12e44b94a63819e)) (q (w 0x103420785fc94cb 0x29a62b888a294cf 0x23fa535c4b914ad 0xd5c2fe48ff89fa) (w 0x32c0618a6d9392 0x29c61b0839094df 0x146a539c0cb021d 0x29b44604a7586c6))))))))) (q (q (q (q (q (q (q (q (w 0x12f452d4a6d8c56 0x29de348876c94b7 0x132c4c04a798eca 0x246e265891a94f7) (w 0x4aa53ec8ef0c65 0x9a452a8287018e 0x1d7c348890f05c2 0x1a3252ac2690eca)) (q (w 0x244617682171222 0x176c24b84991392 0x18ac3288a5513da 0x255413482f10c4a) (w 0x29fe063828a94ab 0x1e743eb846514a9 0x1aa252ac83f1016 0x8fc16f8a7794ee))) (q (q (w 0x17a4540c26905e2 0x295641f8a551507 0xbc40b38a7705c1 0x20fc52a85eb04d2) (w 0x138252ac31100ba 0x156446e4a7782be 0x10540578442950b 0x2a1e0d588d4815f)) (q (w 0x2a2634a89630215 0x139229bc5370419 0x15c44564a8b87e6 0x110405980f4951b) (w 0x124c1fb4a8f888e 0x34e51780d287ef 0x2302488c2691221 0x124c48888dd1506)))) (q (q (q (w 0x12fc17889ed0bb6 0x243c5274a2f897a 0x288c3b2875f0d22 0x1d12527c26905e2) (w 0x4c37f4a838026 0x126c30087049523 0xa1c34886a88937 0x126c09e814705c2)) (q (w 0x27b42ed83c51222 0x24fa382c26905e2 0x4e40558a8102ce 0xb842f485eb12aa) (w 0x1d7c348890f050e 0x9a417887050eca 0xc44405879d0fae 0x29542328a31107e))) (q (q (w 0x5b425b88c0927f 0xfcc1bc839294ab 0x1dac51785ea87e7 0x1f4c403876d0d2e) (w 0xc4452789390f32 0x11a44f64939927e 0x243c3b582e10bd6 0xc443b6868d0d2e)) (q (w 0x9a41788939112e 0x197441f4469927e 0x285a234c93f08d2 0x4c388465d891e) (w 0x1fd63fa8011002a 0x28a249cc35d0729 0x28c4428493f85d6 0x23460e688d0942f))))) (q (q (q (q (w 0xbcc517c5590bb5 0xb8c13b812a9463 0x11a450b4a4f85be 0x24fe188893e88d3) (w 0xb7a50bc5590ea5 0x2a0617985db042e 0xbbe13482ef1399 0x23524e6c3c511b9)) (q (w 0x2a4e27e84fb078a 0x7c20edc1db055d 0xcc01b8a95836e 0x13941de84e08067) (w 0x2a66312865a952f 0x162a54dc0430721 0x11021fcc3f90a92 0x70c02c45498812))) (q (q (w 0x2a7e1788002953b 0x1102550c6a50d91 0x25ec4f64aa38826 0x2a9e4a0869a954b) (w 0x29fe0db8a7f11fd 0x14da554c691050d 0x2a640c941a38346 0x2a6605f84368a6f)) (q (w 0x2aae0c7814709c1 0xe32551c3751545 0x275c2714aad86fa 0xd3c1e3836a955f) (w 0x2ace0c883409563 0x176a4ebc9d70bb1 0xfdc4e44ab58aaa 0x177255bc70d134e)))) (q (q (q (w 0x110255cc49505ea 0x272255dc5170b52 0x18c37148d991b2 0x17a255fc3fd157b) (w 0x29c2794ac18ad2 0x1ce42c54ac38146 0x29c23a84f4958b 0x297a23acac30146)) (q (w 0xd843054ac3836e 0xc7c2b785e8958f 0x27c04e858e863f 0x23242b588a89593) (w 0x24a42114acb8bce 0x18be0db862e9253 0x10ca530c0cd14c1 0x10c5384acd893a))) (q (q (w 0x24be49785ae94e3 0x11b2355c6ab0ed5 0x28da567c75f0d6e 0x17a2568c499092e) (w 0x1df229ac2df0a6a 0x8400089171512 0x130c38240018046 0x135c53c88170f52)) (q (w 0x14d635485348043 0x25540b3823f1181 0x243c16f82e10bd2 0x244446e876d0d1a) (w 0x27b42ed84970932 0x2962354c2f104d2 0x18b404080090cfa 0x6ac0638167047e)))))) (q (q (q (q (q (w 0xb7c17085e912aa 0x243c485828705da 0x1aa43b2875f0d22 0x1f8c01082f104d2) (w 0x238418888170f52 0x8fe09e849a8043 0x82176ca7f1181 0x832010c4690f4e)) (q (w 0x242c10ac19b042a 0xb840b380810cfa 0x1d7c348890f05be 0x25542b48a9f0eca) (w 0x9a42f5831f0bd2 0xc7e3de87ef05e2 0x3342db867b050d 0x2114188831e8cf7))) (q (q (w 0x102c23740218042 0x1aa61a88a98863f 0x1ffa382c4c70bcd 0x1df604f8099072a) (w 0x10e23d3c351085d 0x26023dec02b005e 0x5401e490f898e 0xd5446a49118026)) (q (w 0x142c28685570ab2 0x32406085ab04d6 0x1a44505828d050a 0x9b4143491785f6) (w 0xdd422240c18182 0x9041524a598826 0x5b44604a798546 0x1c842c64a7f87c2)))) (q (q (q (w 0x1544120823700b2 0x237453f47218ad6 0xeec25c83fc9513 0x13641fe4a9987c2) (w 0x23a43b385d9077a 0x18ac36e8a990a12 0x13dc2a88ac90b16 0xe42f4872102da)) (q (w 0x15ac2f383e106fa 0x2a2601c8a8887fb 0x1fcc54cc2bd055d 0x206c14e827d0fee) (w 0x2a2421d85b30ca6 0x70c1e08149043e 0x25fc02c85d90bb6 0x257c4a089050a12))) (q (q (w 0x1cec39c8a0b0e4a 0x179c27b855107fa 0x15ac2f48721061a 0x176c198858c80b3) (w 0x1c8c39289410e76 0x15ac2f480590a2e 0x1aea02cc55109ee 0x28ba14ec4fd04d6)) (q (w 0x70c4c643fd8602 0x3040d888d28e43 0x1d1a39dc2fb051a 0x1d1e40680130022) (w 0xabc05c832701f5 0x652193c2bd122a 0x16ac142417782ee 0x282c348850b11a7))))) (q (q (q (q (w 0xbf41de8abe931b 0x2a7e2ed85d905fe 0x31606289690e71 0xc5c13389fd03a1) (w 0xbec0db898c93fb 0x8ec0ce820a957f 0x26d40e6893a833b 0x239434d423b89ee)) (q (w 0x24ee35d869a91cb 0xe12564ca0b0a11 0x100c1d24ad3869a 0x334256842295ab) (w 0x102c51c4ad78812 0xdfc1c088c29473 0x2b6629083a69187 0x7cc0868335054d))) (q (q (w 0x1bec4a486490d46 0xdf4021837b0dee 0x147219ac1cd01de 0x233622286fb919a) (w 0x2b6e038806f0ac1 0x1ad256ec0df0525 0xbf42f146b58372 0x12e43e84adf8ab2)) (q (w 0x2b8e3a0875e95c3 0x2b961b1835b11a9 0x1474573c0ed1481 0x2bae0db86fe95d3) (w 0x2704576c98909c1 0x5cc0cb4aef8322 0x1dfa578c1250242 0x130c48f4af38592)))) (q (q (q (w 0x2bde1b08ad695eb 0x1c6257cc0590e01 0x1d942ed4afb889a 0x1e6e3cd828695fb) (w 0x2bfe27885bf09d9 0x1e8a57ccaf90039 0x2c062f8801d00b2 0x2c0e007800d0016)) (q (w 0x24a2582c2cb0b95 0xd8448382890b52 0x91c1314929836e 0xa40168203040e) (w 0xfc44fc424780da 0xe5428c854304a6 0x265c477850903e6 0x1a6c34f89691292))) (q (q (w 0x27e627b81cd0fd2 0x394583c1830239 0x2c2e0db88bc9613 0x1d2a586c5b70e89) (w 0x2c23d848f01d6 0x179a587c00f001a 0xce2588c56d097a 0xce20a2c149028a)) (q (w 0x51419e8143027e 0xeec1de88de827f 0xd040a0833a8777 0xc861908a1e8283) (w 0x3aa50fc2e90ec1 0x12ec53b4b1388f6 0x29de35182a48977 0x1d8258ac3490751))))))) (q (q (q (q (q (q (w 0x10d43a54b178a96 0x1c1c57b87929633 0x34005845b08ae 0x2c3c3cf4af7801e) (w 0xd7c1de838c9637 0x2ad61808ab4963b 0x292c58fc3c10bb1 0x5ac2f54b218aae)) (q (w 0xd92191c3230546 0x1af430c8047019a 0x2c8e2bb862a8d7b 0x2be2592c1b311b9) (w 0x3c006800b0a42 0x1a34467865e95f3 0x10e43cb80cd050e 0x3bc133802f0056))) (q (q (w 0x270221cc2fb0f16 0xb32256c0cd095a 0x12b458c42cd8a46 0xbc015843908f6) (w 0x3c17d878b04ce 0xe2a21cc00b001a 0x1a3434a86a512c6 0x3342048ad7050e)) (q (w 0x113422b87970f26 0x3bc13382fb0872 0x1a74473438b8f16 0x1e2c133833d0d66) (w 0xbec1c5879f0322 0x23041bc87e48873 0x29640cc85fd14aa 0x1bd40608285054a)))) (q (q (q (w 0x1dcc00f86910d3a 0x12b607782670ef2 0x26c234ac4b71515 0x1e4c25687651636) (w 0xe2c3cf871908a2 0x10e418a831305f6 0x1d944d844398f16 0x29561438691095b)) (q (w 0x2a2e17d80cd091e 0x1e7c54584390e95 0x3c006800b0716 0x28a21c5c78b04ce) (w 0x1d642fd82fb062e 0xe2c3a2878b0b6e 0x10e6007800d0016 0x130c545c91f0f15))) (q (q (w 0x155c0cc88d49633 0x30450e82a514b2 0x1a942f18adf050a 0x3bc4a0896d119e) (w 0x16dc3c9874f0e9a 0x127421882fb0896 0xac00f8b190df2 0x99c3bc8773005e)) (q (w 0x2c1c587450f16 0x10e43cf800f001a 0x2c6617d867a8bc7 0xe2c3a285e30f2e) (w 0x34007878b04ce 0x17f453f45e38016 0x2ca61ad8008964f 0x230431183791639))))) (q (q (q (q (w 0x6e452c85fd0012 0x7c218844b0f26 0x1de43b9802f0056 0xa9418a819908f6) (w 0xa1450e82a314f2 0x265c46786a50182 0x1d3c3aa874d12da 0x1d2c07782fb0b6e)) (q (w 0x99c1c587451632 0x178c005800f001a 0xa963c584390f3e 0x49407ec17301f9) (w 0xac014800b0242 0xa141658aea82e7 0x2c4f987af12ce 0x1e2c133800f001a))) (q (q (w 0x5cc3de847b05f6 0x1dfc22782a50efe 0x2a4c2864315854a 0x1dcc00f88df0a22) (w 0x39432f438b8ef2 0x1afa218c78b04ce 0xbec218811f0306 0xa943bf802b0052)) (q (w 0x1d642fd874d119e 0x2c3a2878b0b6e 0x24e221cc00f001a 0x11021ddc8dd0776) (w 0xcf22f1c4cb06f2 0x11232fc5b712ba 0xe341c883bd164a 0x7c1a9837511be)))) (q (q (q (w 0x1141dd43bd8ef2 0xef42fe81ab035e 0x31c3bc8773003e 0x25b44cb8287050a) (w 0x6ae2dc874f0eaa 0x108c06382810715 0x6ac17b88dd06ba 0x25a42048779003e)) (q (w 0x6ae2dc874f124a 0xa121ddc2f914a5 0x188c2fe82f7035e 0x3c41c6835d06a6) (w 0xde4220844507ae 0x6ac30c861d0c56 0x10243bc8773003e 0x1a943aa89970f26))) (q (q (w 0x1d3c4b683bb0e9a 0x1dfc21c84590b72 0x340058745054a 0x99c18a8797001e) (w 0x6cc54341af8f16 0x11041eb89dc8367 0x1dcc0d788c106f2 0x265c3c984090ef2)) (q (w 0x16e43a686a50eaa 0xa943bf843908b2 0x3c006800b0e8a 0x6aa0d7c3150f2e) (w 0x64c32b86590c3a 0x6bc1898a110682 0x233c2fd83bb01e6 0x1d3c3a6875912da)))))) (q (q (q (q (q (w 0x10e422c87930b72 0x3c006800b0e8a 0x135c152877f04ce 0x3ce18a87970f16) (w 0x1acc0d5c2fb0675 0x9540e482a10d3a 0x1bfc3c582670626 0x3cc22d81730596)) (q (w 0x3400582a50efe 0x7940d541af801e 0x1a742fd82850542 0x23142bf41e58d22) (w 0x1acc35885031282 0x47c2fe8183067a 0x7c151843101e2 0xbec133802b0052))) (q (q (w 0x20439a88c10bd2 0x1dcc18b8955129e 0x1e2c0e681c50ef2 0x1dfc0b982cb0dfe) (w 0x3c006800b054a 0x25b417686ba8627 0x1dcc17d801f0d36 0xc4c15042ed8ef2)) (q (w 0xc5c4aa894f05da 0x1e5c204878b04ce 0x5cc16586ff062a 0xa943bf80f308b6) (w 0x6bc007800d0016 0x5ce24789ec81e7 0x28fa0d7c7190e95 0x24cc3c542a585ee)))) (q (q (q (w 0x1bf2079c0f30f3e 0xba414b42ed8baa 0x1bfc0e687a28627 0x2c0168295058e) (w 0x1e2c015800f001a 0x108218ac0f30f0e 0x1c1a1a9c40b090a 0x60c08f837981de)) (q (w 0xb414b82e9067a 0xa4007800d0016 0x39407987870056 0x17721dec78b0546) (w 0xb241bc4431890a 0x34005802d052a 0x3cc3c3802b001e 0x257c586878b0546))) (q (q (w 0x3400583bd0d66 0x299c20f4379801e 0x75428481ad078a 0xf8c46088dd06c6) (w 0x1dcc00f851d0a32 0x13dc0d783bd8ef2 0x6140c583150e02 0xcf419d825504ae)) (q (w 0xb2417486ff0e0e 0x1ebc14a8297058e 0x23bc35987590b6a 0x1a743518969124a) (w 0xb41bc869b0d3e 0xac007800d0016 0x1e2a0d7c0f30f0e 0x6be0d78379862e))))) (q (q (q (q (w 0xf8e38380ef054d 0x343c5826f05d9 0x121437c800f0016 0x6bc23d87bd0f2e) (w 0xbb6005800d001e 0x100c28e83770f25 0x230427987010bfa 0x5840c185f1062a)) (q (w 0xcec3d782390962 0x25542f485eb067a 0x1c944af85fb0b6a 0xbb42ee87650ed6) (w 0x16ac3bc8773003e 0x3c0d7827104e6 0x1e2c18b800b001a 0xac016829705d2))) (q (q (w 0x1e0a0d7c0f30f0e 0xcec3d78259058e 0x1dac4af85fb0b6a 0xc5c07987870eca) (w 0x6bc00e80030f16 0xb414a829705d2 0x3c07987870056 0x2bca001c00b001a)) (q (w 0x16d419e87af0322 0x1d943b5895f0bf6 0xa5c58d82e90bba 0xc5c001879f052a) (w 0x1e1c3c5802b005a 0x60c4e3400381e6 0x43452b847b07e2 0x258c34488df149a)))) (q (q (q (w 0x1a7c3508925132e 0x29620c1c0430d36 0x18b400486671542 0xa8c0e281c904e6) (w 0x10c1b08183054e 0x113422b87970f26 0x12e426584cd0f3e 0x1de43b9801f01de)) (q (w 0xb1c37f80030b86 0xb414a82c90e0e 0x3407987870056 0x1e2c18b800f0016) (w 0xdf41ff41839516 0x154450f8296835f 0x3cc3c3802b005a 0x3400581830e8a))) (q (q (w 0xb418941c9801e 0xbb607987870056 0xb3c07f83f30325 0x1a0c12d81e303d2) (w 0x272446e862b0cae 0x60c3bc8773003e 0x3cc3c382950392 0x1dfa189c02b005a)) (q (w 0x63c0c5879f089e 0x6243cf43158006 0x78c167844f0626 0x60c001823504b6) (w 0x3cc3c382950392 0x2374341802b005a 0xb3e3bc801f062a 0x2c0c189450e89)))))))) (q (q (q (q (q (q (q (w 0xc4e176800f001a 0x137418ac3d50801 0x7a41b083950722 0x8d4167825b0f2e) (w 0x1a0c3aa89970392 0xcf40a188dd0dbe 0x17ec176833b043a 0x60c3a285b70eb2)) (q (w 0xde4007800d0016 0x1de418983c5003e 0xe441ea862a859f 0x6ec0f58255072a) (w 0x9c400483550a1a 0xa840ae85ab04e6 0x272433082cf054e 0xc4c0a183c50c46))) (q (q (w 0x1de43b9801f043a 0x265c3a7896901e6 0xcec3a688cf0eaa 0x1d642fd82ed067a) (w 0x1d141bc878b0b6e 0x3c006800b0306 0x60c3b0874482bb 0xb3e007800d0016)) (q (w 0x8020aec2ed02ba 0x806014802d0a4a 0xac0168453139d 0x60c00180f30f0e) (w 0xb3e17682ce8627 0x1d3c4928379027d 0x1d142db87590bf6 0x3c006800b0306)))) (q (q (q (w 0x9cc07882a287ab 0x29b2078c3790f16 0xf840e2862b145a 0x61407382a7088a) (w 0x1de43b9801f01de 0xa8e20483790f16 0xd6c0f881c50011 0x11c06884230a0e)) (q (w 0x1dcc00f861d0c6e 0x10243aa894901e6 0xc4c3cb83d50546 0x1c6c07886ff04aa) (w 0xb3c19d821d02ba 0x1d642fd82ed067a 0x1d3446786a506f2 0x1e2c2db874f124a))) (q (q (w 0x3400581830e8a 0xf1426f4047801e 0x18b431184b7077e 0x11643cf8189008e) (w 0x1e5c1ea82a30efe 0x7c37f831304aa 0x1d3c49287790ee6 0x8743ab870f0d4a)) (q (w 0x233c078833b059e 0xcf40ae871b0e9a 0x16dc3ac85fb05da 0x2c0c187450006) (w 0xe1bc800f001a 0x81c0e182c507c5 0x1c6c00185250402 0xbb419d825302ba))))) (q (q (q (q (w 0x1d343ac88cf0bf6 0x1e1c014802d0b6e 0x1eac1bc878b01e6 0x2c0c187450392) (w 0xcea001c00f001a 0x6641424047846a 0x90402340f1833e 0x3ce4a086b0808f)) (q (w 0x7720aec33b0bb6 0x6542794183849a 0x7261248262838b 0x57e0af81610bd5) (w 0x1112100c2950f0d 0x2c1c19f42358812 0xac014830d055a 0x174437c42638006))) (q (q (w 0xab624788de8547 0x70c204837d1199 0xc15882af01ca 0x115438c42cf89ee) (w 0x4544cc819685db 0x1cca08ac00300d6 0xc4e17d86090ba2 0x26c219fc31b0a35)) (q (w 0x3c3e187111626 0x1d3c4a0800d0016 0x3400587450b6e 0x26e43d14379801e) (w 0x2cc57343d58dea 0x4340f8866707e6 0x190c33786cd07aa 0x10c58984e10e1a)))) (q (q (q (w 0x148c37f8701036e 0x3c006801f0016 0x12e40c887790ee6 0x250446243d58f3e) (w 0x741fd84e50e16 0x1e4c0c884b907aa 0x172422684510f3e 0x1c1c3e187110b96)) (q (w 0x3c005800d05da 0x12e458d89da87ab 0xf54581879f0322 0x1c441bc82ed0e0e) (w 0x3c006800b0f86 0x1384584877e85db 0xa425c89c114d6 0x1ba437a870f0056))) (q (q (w 0x123c4d887650ed2 0x1f0c38882ed0f2e 0xde6006800b001e 0x1b8c1ba84010719) (w 0x125c24c80630e76 0x178c4d888c507fa 0x1a944cb86970eca 0x1b9437586ef0dd2)) (q (w 0x16b438380cd0846 0xd842e58af708b6 0xbec3bc8773003e 0x2c00787c30e22) (w 0x1e5c1bc879f001a 0x2be42e7437585da 0x2c1ba871b08ae 0xde43cf800f001a)))))) (q (q (q (q (q (w 0x34005800f1602 0x7fa1bac3790f3e 0xa401681c9153a 0x1c043aa88ef00da) (w 0x3c005800d0b0e 0x1b454e82ae80db 0x1d5447780030e02 0x2c1ba87450b7a)) (q (w 0x161c295800f001a 0xa9446c406d86ea 0x13ec1e284230776 0x292c2d485ab09fa) (w 0x7c1b089071336 0x7260db87790ee6 0xa2415280cd14c5 0x6dc3bc8773003e))) (q (q (w 0x298c10e81f4854b 0x1dcc00f80cd0d7a 0xd6c1b181b70ef2 0xbdc17c862286f3) (w 0x235c0048379051a 0xd6c152826d04d6 0x1c044da81d506c6 0x7c00581b70392)) (q (w 0x1de43b9800f001a 0xf141dd89c887ab 0x108c21385ad1492 0x24943bc8773003e) (w 0xddc1c843bb92da 0x272430d88d7008a 0x1de43b9801f11ba 0x235c30c804487c7)))) (q (q (q (w 0xefc1e28357072a 0x31c06680cf07c6 0x241c11081b10776 0x1c041b084f70a12) (w 0xf543c185250f26 0x1dcc00f806d0f56 0x24944b482ed0f2e 0x265c4a4874f12da)) (q (w 0xdd43a285bd0eaa 0x804007800d0016 0x110a036c02b005a 0xd8455643578986) (w 0xf561f884030f26 0x251a1f1c1c30405 0xc22288cb01ca 0x4740728a6a87e7))) (q (q (w 0x100c22f81150f3e 0xac01483a10746 0x1e8a08ac797005e 0x1b408a837307e6) (w 0x16dc3a686a50812 0x3400583750e8a 0x4561768797001e 0x1e4c380837d07e5)) (q (w 0x16dc3a686a5022a 0x1d1417687970812 0x34005800f06ea 0x1dfc13182ce822b) (w 0x6e41dd80cd0502 0x13dc4de89070362 0x80c103870104a6 0x25b42fd81c90f06))))) (q (q (q (q (w 0x1d3c3ac8969124a 0xa401683610b7a 0xdd43a282ed0f2e 0x1b4007800d0016) (w 0xdcc4bb87a2823b 0x742de875511de 0x2c1ba8745022a 0x1e8a0e4c00f001a)) (q (w 0xe841f88a3b0ad6 0x1cf40e4802f0052 0x91c37f85bd0eaa 0x1d140368115003a) (w 0x3c006800b06ea 0x1e4c08e820080db 0x1b6015802d00da 0x7c136826b11ad))) (q (q (w 0x13ec28641158ee6 0x94c2d0411d86aa 0x8062b885e88393 0x6dc49485ab120d) (w 0x91e2088356840f 0xa32131c0590039 0x230a064c3030192 0x2722167c0ed01d2)) (q (w 0x7c1e1835b022a 0x122c2ee42ed8ef2 0x3344ab435785fe 0x88c17c82ec86eb) (w 0x26d40ea828d0512 0xbb60db896912da 0xa9217cc969120d 0xf0c1ad8379022a)))) (q (q (q (w 0x3aa1bcc2ed054b 0x100c56c40eb893a 0xa41ea8ad88777 0x2440e243d5805e) (w 0xe7c2e083850fba 0xbc014800f074e 0x15ac2c7406b80d6 0x7412c806b07e2)) (q (w 0x1b2c03682d107aa 0x1c1c06682ed0e72 0x3400586ff0e22 0xdf453841c5801e) (w 0x1c6c22b81c4870b 0x33417686cb070a 0x1bfc036871105a2 0x3c005800d0e0e))) (q (q (w 0x6d412a83bc838b 0x62c52081f103e6 0x42c08780ed01d2 0x13dc3bc8773003e) (w 0x42e204842306b6 0x14241dc85330759 0x23041ad834b0dae 0x3b407481cb1482)) (q (w 0x7c22288cb0a2e 0x25a43ab87790ee6 0x1d3435282db0e9e 0x13dc2d9875511de) (w 0x3c006800b0dfe 0x7c167434b8812 0x2412167c7790ee6 0xd8c0f3818b150a))))))) (q (q (q (q (w 0x30c211810b0212 0x1dcc00f88c11186 0x71c16784090ef2 0x7a41a043d58396) (w 0xf540c2816d021a 0x72c0e382cf14ae 0x25243a7892512d2 0x1d642fd875712c6)) (q (w 0x23bc3a686a505b6 0x1bfc27b85b30eaa 0x1024007800d0016 0x29d41c541858696) (w 0x7c12b825503d6 0x230a1c5c7790ee6 0xd040f78245035a 0x43406580c30716))) (q (q (w 0x1de43b9801f0212 0x3c006800b0dfe 0x95c0da81ee821b 0x62c2be83bc84af) (w 0x25a452b84cd021a 0x1d5c4b1874f124a 0x1a9416d87590bf6 0x14641a584090e9a)) (q (w 0x61412b84f711de 0x1d544a484650e0e 0x71415e87450b66 0x2c37f806d0006) (w 0xce2086c00f001a 0x7bc080838b0932 0x15f416781ad03e2 0x146408680ed01d2)))) (q (q (q (w 0x1a9416d834b030a 0x25a4492894911de 0x16cc3a787550e9a 0x1c1c0e282bd0e8a) (w 0x1bfc27b806d0006 0x1194007800d0016 0x241c152410d8812 0x25b4176894903aa)) (q (w 0x6dc3a7875512d2 0x1d1438885b31616 0x1e5c08682c30576 0x13dc036800301d6) (w 0x3c006800b0dfe 0x241c4b6837881d7 0x2c2c0db874f03aa 0xaec3a287110b66))) (q (w 0x13dc03680030586 0x3c006800b0dfe 0x6162628a56821b 0x7c40f781010716) (w 0x80c0c30196 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,684613117615161349),(1,1491077),(4,14647012050793696116740),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(16,1080962877890191413),(24,106663500726279),(25,162731278016519),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,145138219417609),(35,175925887361063),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,13423149193),(44,925799),(45,29621818896386251586568212),(46,794686),(49,15089778950057228369924),(50,16711917713),(51,29622077164319030540410921),(52,1582161660512826952449269436645382),(53,616562149611402998869195423877),(54,1507461),(64,14942214005766452543494),(68,873787398823231620),(69,873794545850138756),(70,932351786366419076),(74,106663500726277),(84,1531274456948449353),(87,188022796804115),(96,1387141674135920659),(98,1607847196761096233),(100,1387137824704405529),(104,10182836931263069331474),(105,1703910586891928834940339568640004),(113,954848893111279762),(115,1540282755110592537),(117,1013430323956981863),(120,1387141674136035363),(121,3121473),(122,10256632915856673923090),(125,86871620378770),(126,100066363891858),(128,32522225320874741812695350398622476175459735511061),(129,1121528812662235281),(133,32705069130757497373451005893260053672482696232968),(134,107605319174882491567497301),(138,1751973376999989299),(142,195717969240100),(157,14832844945),(159,1531399800871174173),(160,175926021586973),(162,186922681475101),(174,59377789141040),(175,270367),(183,130869688240410236721250326),(185,1711421190419472437),(187,122606352302232),(193,105014636109986),(194,1540281106044280854),(201,10625756950164884652056),(202,88521290514584),(203,123156108132508),(206,1342104577746755623),(209,10994750414719189090347),(213,175926021627952),(215,101553901382216658690080839),(217,12629004730224578821920678820347691012),(221,10773132750418941878306),(224,94569275629730),(228,8892402629997261094961),(231,2089281327771555914135819929124868),(232,25502253109),(233,10846928735012546469922),(234,195719982514212),(237,855785096552505507),(238,95668787273890),(239,100066833784994),(240,9187523484437563342993),(242,1072183315751320269141032976425),(246,11584834533905645584410),(256,7181492286),(259,13134464626585258762260),(266,1342130966160039973),(268,11031558322930829582402),(282,188022193176598),(285,4169450606046654930985),(287,1947341606001797778061369744162820),(291,22951976982),(299,162730741145638),(301,11216124826914795126824),(304,97318457409704),(305,1080970574069645415),(306,131953275011240),(316,118779101842672837326028818),(321,3252519),(334,229253677752355),(335,544992186069491734),(337,1058452575932792922),(341,6752323574330410852500),(342,186923486978116),(358,75264524651094624347521176),(364,3252551),(365,13209409044480025837647),(366,2695289),(374,126035423992666192624295956),(375,1387141124380139545),(380,1878054926388109348),(387,12685099188),(388,14228742341),(393,14020511891001154093109),(394,12396716473473078755399),(399,12765570287955625025562),(400,6510043167),(401,170427993702431),(402,13208364209366475857993),(403,75262532177552482250195093),(404,12819316918),(405,1414163272303042586),(410,3800398614489477750809),(412,186923151433748),(415,1582216135013080628428638888443908),(425,186923084324884),(427,25502113821),(434,11953868503918762827842),(437,112163609419970),(438,116561655931074),(439,116561924366530),(440,116561924391109),(442,1387155418031357977),(445,1540276157235519513),(449,12027736546106405347394),(450,12101528029849228484633),(452,1585320401457348633),(473,128656686538949),(477,75264524615082871033987208),(488,170428262178841),(492,663631),(497,8560118005452407636007),(502,8560293671679284551816),(507,1585320401457225801),(508,13577312605488443662409),(510,25501802541),(511,12396716465226540220488),(514,1008921229322191048),(515,1080978823360118984),(524,119989245278008415965200388),(526,107605761522903003248869412),(536,208913316880444),(542,1121500773102297238),(564,123157383282747),(570,140752589619345),(589,1947341606001797778061369811271684),(597,2941049),(598,28186476597),(599,972885281383178311),(605,1585320401322893343),(617,123160269275311),(628,441404446032314418),(647,1544788004811014176),(653,1582216129875072045039775274549252),(655,1612347497383510054),(666,126941232931663381042520114),(667,1947304454500553425822304321011718),(676,188022797279302),(678,1630363545428926506),(686,16108069098),(687,508967238280642608),(691,495455339551440964),(697,3514697),(708,1607841698397339686),(727,235302065684530),(751,1121499673590669476),(752,1612347497383739462),(759,1387141674136051732),(764,3121509),(765,3547457),(766,14499438098204019703812),(767,170427993702438),(768,14794631044877875544068),(769,1153058409375244457),(770,15089787958356128956422),(771,100616455241791),(772,25502244924),(773,195720653922372),(774,27985281116),(775,3468402263757861470228),(776,2891897),(777,1564782),(778,3984938119419493163028),(779,8043757814362546061384),(783,901217),(784,1540287702913064982),(785,14610163604140780027908),(786,14794640053176776130566),(787,14942204997467551956996),(788,122103647846613067556470802),(789,14351918195407746891782),(790,14610172612439680614406),(791,1603343596931948585),(792,124825206806384765433315395),(793,233103042428978),(794,25502294075),(795,3252501),(797,3252503),(801,3449113),(802,1612349146651181129),(803,7584178273),(804,3547417),(805,3186971),(806,1612349146919657545),(809,231453774987314),(814,119860995301469),(815,66524614721568),(816,3252517),(817,195728774094916),(819,180324806451208),(821,31133455732189664775536648),(823,3449129),(824,3984938122718229372978),(825,3547433),(826,3186987),(827,3219755),(829,4464494904794943995929),(831,1603340847549096009),(835,1585320401323122768),(836,3514711),(837,3514715),(839,13208332681418425950249),(840,3449141),(842,1585320400450560032),(843,3547445),(844,208914457829461),(846,3449143),(850,3383639),(851,3416379),(852,120960573808661),(853,3121467),(854,106663500726289),(855,4169428064409286533161),(858,1603340848152879149),(859,3383643),(860,3416411),(861,229254751731762),(864,3252549),(865,544988887534764057),(866,3088753),(870,3449161),(871,23958741052),(872,1044951675272970385),(874,3187019),(875,3219787),(876,3318091),(880,3285329),(883,1917027),(884,3449173),(886,544986138151632964),(888,196819964190793),(890,3449175),(892,981891382267494490),(893,1544791303614152742),(894,873800593164091450),(895,873790697559441448),(896,106663500726374),(897,3219739),(898,7382720591),(899,873787398353469464),(900,102266795630643),(903,3514721),(904,873797294629208116),(907,544989436686442532),(908,14497259653),(909,900826588974825544),(912,101167351193639),(914,3449191),(915,1153058409979224233),(918,14056914439506498437162),(919,3416427),(920,3481963),(921,1053948976305422442),(923,62129789435952),(926,3481969),(927,70125667467947571359850649),(928,227055728476210),(929,170428262178854),(930,1116999371088609400),(931,8265069193209423577184),(932,873798394140835894),(933,954869784503271508),(936,463922444840378441),(937,1603340847884378153),(941,1441184870067265584),(942,828761848514101396),(944,8121057340),(945,959367887847751827),(950,169328750534697),(951,196819494158374),(952,9187311813598091051032),(957,3984960641266122113097),(958,180333329285137),(967,923340188796805266),(973,486421748662026260),(979,120960776314949),(986,981884784526180375),(987,128655343566909),(989,1053965465691218016),(990,120960776315013),(991,122605748281490),(995,6308716599),(997,16108044397),(998,195720318378052),(1000,12483739742),(1002,1080992565643952187),(1004,196819762864166),(1008,128655075156022),(1010,1540282754305286169),(1012,1396149973305188390),(1018,927840490963058740),(1028,981897980142665818),(1114,972894630655205529),(1115,828761848581218452),(1116,972894630655205523),(1117,66527030820914),(1118,66527702040612),(1119,508957341132669001),(1120,14462598659850004201478),(1121,2089263990565602016948735816286212),(1122,25502294069),(1123,7382458423),(1124,7584178270),(1125,66527366266918),(1126,3800470677032324612118),(1127,3383607),(1128,4464575970687882510377),(1129,1387163115082653732),(1130,1541626551262151142884897198227460),(1131,14351864145614343290884),(1133,901179),(1134,14499483139698522718212),(1135,186923151433796),(1136,770107),(1137,1878051627853299732),(1138,1400652473018236948),(1139,1396149973036711961),(1140,3481957),(1141,64079857656636174083702916),(1142,1531305793096949842),(1143,3481959),(1144,2941239),(1145,12483436638),(1146,3088741),(1147,15034171487),(1148,60480320782389),(1149,199018987479114),(1150,1630365194897940522),(1151,1769969080590188548),(1152,122608365813934),(1153,188029843783762),(1154,195720318345252),(1155,1603335349118509092),(1156,3383655),(1157,169328750534692),(1158,2433145),(1159,6912958543),(1160,62266099888742817472839812),(1161,1121528813937500376),(1162,1121496924677259414),(1163,1042367577930015173592267931652),(1164,66527030706212),(1165,22951903311),(1166,1826878),(1167,770103),(1168,29621818855846707108134953),(1169,1121515067961417897),(1170,3416405),(1171,131951127027815),(1173,2924885),(1174,1607831801718931476),(1175,187473309876274),(1176,824258248953872534),(1177,794679),(1178,3407993),(1179,544986138151632916),(1181,170980635459634),(1182,1531270607113986073),(1183,175928370487321),(1184,3416445),(1185,3121529),(1186,8120926268),(1188,3481897),(1189,25502122043),(1190,507935),(1191,450591),(1192,1153058408301502617),(1193,745534),(1194,647230),(1196,544988887400538137),(1197,2629753),(1198,3088705),(1199,3449209),(1200,1153058409979510985),(1201,3514649),(1202,1697874653382606856),(1204,3416421),(1205,1826926),(1206,3416373),(1207,193520556695584),(1208,1153058408301519029),(1209,7584145502),(1210,901175),(1212,3121493),(1213,3121461),(1214,25502916700),(1215,23891599365),(1216,6912983119),(1217,1121523865061089461),(1218,25502294108),(1219,1531270607113969684),(1220,2892117),(1221,2916357),(1222,1896074820777844772),(1223,15704367109),(1224,1564769),(1225,1564766),(1226,1957950),(1227,3481929),(1229,13135613054937746448420),(1230,77379554490082916455153817),(1231,10330505466592283009044),(1232,12987016787982040137801),(1233,121510263562434),(1234,169881795051556),(1235,230903952162845),(1236,3121273),(1237,23958749276),(1238,59380205322308),(1239,486442642000486473),(1240,25502122037),(1241,195728975347780),(1242,1603340847884443689),(1243,25502244956),(1244,1540287703718445129),(1245,118761550553109),(1246,1603340847549161545),(1247,12544200348022960726041),(1248,1531274456545533977),(1249,8121098332),(1250,25234964625),(1252,14315015698961427202052),(1253,1531277205324841037),(1254,118780983586204341577580548),(1256,7181492279),(1257,196819964190758),(1258,25502244917),(1259,23690313820),(1260,436900847075950624),(1263,119860995194963),(1264,8121057372),(1265,1121513417351569553),(1266,202317723713616),(1267,1187939),(1268,2892119),(1269,188026622558290),(1270,208913383776309),(1271,414364154624098340),(1272,188026622558278),(1273,8120926261),(1274,7969898771128894758983),(1275,7181492318),(1276,42540184180869501483526750468869267464),(1277,4058747620860099182665),(1278,59377319321622),(1279,14698029162),(1280,14698029114),(1281,1121515067961442473),(1282,25301852305),(1283,7382769755),(1284,120409342460062),(1285,3449189),(1286,8855090227909793300553),(1287,208914457829467),(1289,208914457829453),(1290,3121495),(1291,195719982325801),(1292,208914793455676),(1293,22951977030),(1296,208913383727133),(1297,208913719271453),(1298,119860995285076),(1299,1896048432028991524),(1300,1441205211233746969),(1301,193520556818449),(1303,25501859885),(1304,25501851693),(1305,1153058408301519001),(1306,1153058408100192409),(1307,1582216135013560243774555336785924),(1308,12544222869319833788441),(1310,1612347497383387177),(1312,17115392637100354808231985657279463428),(1313,252563344871812350326308306948),(1314,6308716575),(1315,6198790602642570936341),(1318,12101424440460393652249),(1319,6369374840931900075437192479227932),(1320,62266099929281262238433412),(1322,414364154624098324),(1323,188022797279254),(1324,188021387845654),(1325,193520556802127),(1326,1333126515751460900),(1327,162730472669201),(1328,12544168821175697711129),(1330,7584145505),(1332,1053965465556934752),(1333,188022998605846),(1335,4382624606238784756812630467078546551874830340),(1337,10330559504839807803400),(1339,1950088878576943126),(1341,843855),(1342,197368914526258),(1343,118478235523397875182731270),(1344,14020939660391073857581),(1345,614080526323379183558149144696),(1348,1927017100693637863179502787624964),(1350,136347495817323),(1351,103373414390132628451999768),(1352,510089935508051612032952303656),(1354,1333094629511577608),(1355,1585320401457225760),(1356,1121500773102297254),(1357,12101392913613734617113),(1359,940867074396158300518887849988),(1361,188022797180995),(1362,169880720990261),(1363,3121463),(1364,1896048432028991508),(1365,1585320401456832533),(1367,14056855885013754445856),(1368,13624737989),(1369,1441205211233648665),(1370,208914793013293),(1371,1039986902383313778744964022276),(1372,208913719320605),(1373,13209409048328652177478),(1374,12433447803443052937220),(1375,231454445838377),(1376,7584178238),(1377,162731278016529),(1378,1873559574775955536),(1379,1603343596932210761),(1380,231454446207044),(1381,15704399966),(1382,1013430327178862740),(1383,14056842373115293614154),(1384,1886474566522661902048951875452932),(1385,13826056389),(1386,72846340934460285912662152),(1387,3136252770294190981145),(1388,75264524574546076341141640),(1389,15906717853),(1390,959370087072440473),(1391,25502122029),(1392,12483739745),(1393,209463542431794),(1394,1724175665335251888982071854546948),(1396,32702247757060326347798110562136223906426821591044),(1398,1535780805556273184),(1399,3579091739247865405465),(1400,67707815720607179921850504),(1402,745527),(1405,136904298897541),(1406,28186607676),(1407,75264229467180991491211424),(1410,1153058408301404313),(1413,544994935116832809),(1415,8926273629),(1416,7584096335),(1417,14295277661),(1418,12175256455500821782597),(1419,8121049148),(1420,544982287713189913),(1423,208914457665605),(1424,1711563576638349353),(1425,117572131616617501670113286),(1427,15786022664454862723915522857144205316),(1428,119989023854011543407607812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443936,get4 s2443936 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443936 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91a0c2c0ed0309 0x1dcc00f8a4101d2 0x1d5447782db0ef2 0x3400586ff09ee) (w 0x1a940c28411001e 0x23720e2c5b30e9a 0x297419c88c1090e 0x71428c82570202)) (q (w 0x23bc35282db030a 0x1d3c3aa874d124a 0x1de43b9801f0b66 0x13dc08687070822) (w 0x1bfc0ea835b06c6 0x406007800d0016 0x290428a80e90889 0xb6c0c281ef0b1e))) (q (q (w 0x1bcc391873904b2 0xfc420182ed003a 0x115c388806b019a 0x1c6c08087af057a) (w 0x7c0ea890706b6 0x1b400187790ee6 0x1c1c20886ff09ee 0x3c005800d021a)) (q (w 0x29bc24188dc80d7 0x2304315810b0196 0x1dcc00f81cb03ce 0x4060d681b50ef2) (w 0x9140f981050681 0x7c06188c304aa 0x14641a987790ee6 0xb6c0c281011196)))) (q (q (q (w 0x23bc35289630bf6 0x1d343ab8759124a 0x1d142d9874f0eaa 0x6dc0d68787057a) (w 0xc086870700d6 0x2c37f84f700da 0x1ae208800f001a 0x1c4438380cd05d9)) (q (w 0x16f43d782bd0586 0x2c33689490eaa 0x1b4001800f001a 0x1c1c0db83748203) (w 0x1ebc15e82c30e22 0x23a434b87550b7a 0xc080806b0e3e 0x3400586ff00da))) (q (q (w 0x11ec2ee406b801e 0xb414b843705d2 0x26c2016c02f0056 0x113c3de810588f6) (w 0x2504016871105a2 0x2bec3a285b30e9e 0x3ac37c806b0e96 0x1b4007800d0016)) (q (w 0x2c3c25c86c2805b 0x3400587450e0e 0x9b4069406b801e 0x156414682851446) (w 0x6dc4da82fb0aae 0x1ac07f82bb0e22 0x1d3c4b4894112da 0x1de400f87450b66))))) (q (q (q (q (w 0x1e7c37f806d0006 0x2c007800d005a 0x7c48b84ac80d7 0xaf438887790ee6) (w 0xc03682c30e0e 0x1e4c007800b001a 0x1c640db847b08a2 0x1ac15e8711086e)) (q (w 0xc017802b0e96 0x3400586ff00da 0x17141d0402b801e 0x13941b983f1073e) (w 0x1b401780290882 0x1c2c4cf871b0972 0x64417686410de6 0xb0c3888707019a))) (q (q (w 0x1bfc0368003057a 0x1e7c007800d0016 0x1ae0158409005a 0x34e01684b90f3d) (w 0x34c22089f509c9 0x117c0c883850e36 0x1a94387810d0e0e 0x1d343ab8969132e)) (q (w 0x1d142d9874f0eaa 0x106c204810100d6 0xa4016879f0056 0x3400586ff005e) (w 0x130c4dc4029801e 0x5ac040402b8822 0x104c52c82db1372 0x74c33286690bfa)))) (q (q (q (w 0x90c17d80c101e2 0x1e4c1be88cb0a2e 0x7c08287bd0896 0x13dc14d87790ee6) (w 0x1c4415f870703c6 0x1d3c4b689410572 0x1d34352875511de 0xa416087450b66)) (q (w 0x34005800300da 0xc4c388402d801e 0x16cc3a789410572 0x1b401482c10e8a) (w 0x3c006800b0006 0x1d145898958805f 0x1c1c016879f0582 0x1b40018029057e))) (q (q (w 0x3c006802f0df2 0x12cc220402d8016 0x1ae1be802f8822 0x34e17b81b90519) (w 0x2724024818b021d 0xd841ad81150c32 0x7c2d6842306c6 0x34c58c80cd0ef2)) (q (w 0x1d5c4b1896d019a 0x78c2d9874f124a 0xafc383802d0f2e 0xae438882c10e8a) (w 0x34001806d0052 0x171a001c00b001e 0x24b4103400b88ae 0xc3d1400d86c2)))))) (q (q (q (q (q (w 0x156417e85da8007 0x7e26188e0801f 0xa627c854b1615 0x173a016caa51215) (w 0x32024c2c10a46 0x1b6204800d819a 0x2352069c5210015 0x3c60da80eb835a)) (q (w 0x1462080c1610211 0x2372082c1cb14ba 0x290446081ef043a 0x3b426684428213) (w 0x24143a980ea8217 0x3ac082810881d7 0x2c9a075c4f701e2 0x14641a3819f0482))) (q (q (w 0x2b42f385e90a2e 0xb1c0e040ad8b56 0x1c02078c293052e 0x70414b41058ad6) (w 0x43626185e68213 0x1d208ac14f0265 0xc47540758006 0x1060018040829f)) (q (w 0x23201fc003007d 0xc01e408d8006 0x2260018088807b 0x2942045c0030115) (w 0xc48841858006 0x7160be80fa8007 0x7560c7849109c1 0x1c1a0f3c2670541)))) (q (q (q (w 0x1fb400980150022 0x16d447a860a83df 0x9c012851083e3 0x57c11c88c0840f) (w 0x197a150c5e912aa 0x26a42ee82a589b6 0x4400a8748857f 0x19fa167c7f90026)) (q (w 0x112c27542db8aae 0x234c28642ed8806 0xc4e505869105ef 0x23fc09482750d75) (w 0x18b446086510012 0x2ac09c82450c4a 0xc7c2f583df02ca 0x4ca1a5c6b908da))) (q (q (w 0x11e42ea81710296 0xde620b84188297 0xe2e48486a51575 0x16a4209841515d1) (w 0xe2c22084470af6 0xac21c5c9090d4a 0x21da1cfc2b30306 0x17221d0c85b147a)) (q (w 0x1db21dec5230582 0x216a1eac1b7134a 0x16440c43f385d6 0xe9456983a68803) (w 0x17ac1888a00882f 0x21c27684b109aa 0x281405380a30106 0x16ac14444198b66))))) (q (q (q (q (w 0x37c21942898a1a 0x15f425d851a8873 0x29ec02e85590aae 0x1c3c4d385d90c3e) (w 0x1d3c3ab895f1282 0x1ecc04b87770b66 0x123c20f445f8972 0x102422084af06a2)) (q (w 0xffc2724483900a 0x23040b4815f053e 0x15f403188dd0dc6 0x269c2ab8a7b00ba) (w 0x1434110861f00b2 0x1ecc04b87770a12 0x1d3c4b4895f09ee 0x1e9c2d987570e1e))) (q (q (w 0x1d3c492880d0906 0x10642d9874d0d4a 0xa7e20c880d0972 0x106423d845f1019) (w 0x1fc214fc811053e 0x9bc53e425784ae 0x117e079833c8833 0x198a241c4850bb1)) (q (w 0x26b2248c54b1356 0x2af41ff44ad8aa2 0x12de2ab85d8895f 0xac225dc54b0a15) (w 0x1382265c2b703f2 0x3344c34187830e 0x2e40a744db8cf6 0xc6c59144dd852a)))) (q (q (q (w 0xc5c47344fd8632 0xf5c1f2858a8a07 0x141e17585da87af 0x107c2f3835b0695) (w 0x16e449b874f124a 0x14ce3d980970eee 0x115c2f88a0d1001 0x130c2048533103a)) (q (w 0x21c04184d509da 0x28c232813b014e 0x15fe20488be8a67 0x5ba2c7c0591021) (w 0x3b4266815f0636 0x170e2be85e882df 0x29ec46085e38632 0x2044305c7b3012e))) (q (q (w 0x2374328812d02de 0x252c1e182230c02 0x250420f85dd0bb2 0x1d6406180cb124a) (w 0x20742dc89370e9e 0x1ddc2c788190be2 0x14cc20487ed012e 0xc6418d88c08187)) (q (w 0x246a096c7b3012e 0x15643b0416f8d4a 0x25c3bb88dd05fa 0x14ce06184970932) (w 0x23042f4857913fd 0x25c0858533025a 0x121440484090f66 0x20c04280870186))))))) (q (q (q (q (q (q (w 0x1fb42db874d0d4a 0xbf42aa87608187 0x10240b780c28a67 0x1002061c5b70e9a) (w 0x2044061881d0be2 0x74455f87648187 0x99c47285028803 0x13522aac0cd05f6)) (q (w 0x21c04184d58baa 0x163e27884b111e6 0x30c05380a300ca 0x12c42b785e68c33) (w 0x125c46e84f11182 0x270455a847b0932 0x29c05180970eee 0x250449280c30f66))) (q (q (w 0x1a94085816f0e9e 0x186440e85b30e9a 0x1aea30ec7ed0812 0xe0c00384fb0c52) (w 0x3a4316808105b2 0x110418883190ad6 0x17ac2f380e70886 0x42c1c387b3012e)) (q (w 0xbfc46e860a800f 0x17642ee88110aa6 0x1c25884f108f6 0x5bc085861d0a66) (w 0x1d3c3a689410d4a 0x186440e84610b66 0x29c05180970eee 0x11d420487ed0836)))) (q (q (q (w 0x2b435d40078186 0x20442d189e70aca 0x108420f85d90a86 0x1d54492894111de) (w 0x29404b87770e9e 0x271423d87b3014e 0x19400388190812 0xe2c36440ad8186)) (q (w 0x14ce1c282d986fa 0x148c40087f11022 0x1ecc04b877708ae 0x3a431445538fda) (w 0x110c0d68ad10102 0x26d42ec810b01ce 0x1a940b788bd142e 0x1fc44b489410d76))) (q (q (w 0x14943a7874d1022 0x207423089c513ce 0x168c2d285430aa6 0x17ac2f38565048a) (w 0x206405684f10962 0x28c04b8777000e 0x106c3d980a7014a 0x30c23a84090fda)) (q (w 0x2b620486ec800f 0x13b2061c2c30b99 0x19405380e9923a 0x42e051800708b6) (w 0x1ff2230c31b1299 0x13b4085831109aa 0x20c043806508b6 0x42e00380a70146))))) (q (q (q (q (w 0x11d6085829f1039 0xd7624b835d083d 0x1d6410e85fb0685 0x64c17e85b70ec2) (w 0x25c3bb86551392 0x207423080ff09ae 0x28ba26ac0070216 0x154e17e874f1282)) (q (w 0xd02085c10b1389 0x4b40c985e90472 0x180446e862b0cb6 0x25c3bb84d50aa6) (w 0x118407f84d70f66 0x1c204874d02de 0x135608587590bf6 0xbfc2a9c4990bb9))) (q (q (w 0x24941ae84d48c17 0x42c3a789410c16 0x11d422c88010812 0x5a42214007800e) (w 0x127409d410b8bd6 0x163c09dc007100a 0x4b21aec0a70146 0x17642f5848911ba)) (q (w 0x1d3c17f82fd1282 0x152c26185b70ec2 0x15dc40c85f1103a 0x174c40488150ad2) (w 0x20c3bb80870baa 0x4b61ae8097010a 0x179c26185d51011 0xd760428083010e)))) (q (q (q (w 0x87424d412d825a 0x252c4a9833b078a 0x1d3c3ac89410bf6 0x1d842db87ed0316) (w 0x11d614f844f0cbe 0x1c402844d01d1 0xc44051813b014e 0xcf2074c12d0ffa)) (q (w 0xc4423a413b8286 0x201426b80970eee 0x4b43fe82eb000e 0x1692003c0e9103a) (w 0x1c05380a50bea 0x4b625a891e81d3 0x21c09685d11011 0x1c4068083010a))) (q (q (w 0x15c440844758ff2 0xc5c23a88150bd2 0x6940e044758ff2 0xba40d4829089ab) (w 0x152c27c86090a16 0xc441ae87fc8b1f 0xc6c2f5435d8bd2 0x96a30ec4bf0c33)) (q (w 0xefc273421b8436 0x88c1a144e7878a 0xd8c3764629843a 0x114c4028409091a) (w 0x18ec547837d1002 0x6440c487ed0c5a 0x20343d98097152e 0x1c3c3a686a5000e)))))) (q (q (q (q (q (w 0x95a246c5b30eae 0x14541be88010a4a 0x18ac31d89c9151e 0x63c0c881890c5a) (w 0x20343d980970eee 0x6bc5474257800e 0x18b4302863b0dc6 0x139430e87b3012e)) (q (w 0x1a9414f848d04ae 0x3a43aa89490e9a 0x15f42b588190aca 0x11d414d835d0af6) (w 0x20442d987570e1e 0x1c40684b9103a 0x1b7430e862a835f 0x3fc231838707fe))) (q (q (w 0x123412b84e5035e 0x1ecc04b84b9053e 0x15f42bd84750536 0x15942b5881901d2) (w 0x1a943aa894906ba 0x16cc3ab870f0e9a 0x1c406881d1022 0x2044081892681d3)) (q (w 0x1bcc4b6828c835f 0xdf43f88447036e 0x148c05f80e505f6 0x49409187f51002) (w 0x11544f181030b9a 0x2840428083010e 0x2b4c1d240a38146 0x1174290810395b2)))) (q (q (q (w 0x201424787511002 0x21c2b588190146 0x12e41ae80a70142 0x3a41618007101a) (w 0x17dc51a40a388ea 0x28e051881084af 0x6c14fc0fb073d 0x206429086d10032)) (q (w 0x3a404188110ad6 0x118e051847506ba 0x123c2a189d709c1 0x20442b588190b42) (w 0x203405380a50a4e 0x2bba246c565000e 0x118c15e87f5091e 0x20c0438805091a))) (q (q (w 0x11d41ae80e9010a 0x28c3f681910972 0xd740d78007101a 0x1aa41c8408381d2) (w 0xe2c31f86c9021e 0x1fc4021881106fa 0x1943d980970eee 0x28c3f681910972)) (q (w 0x20c4008007101a 0x1624285406581d2 0x8140d485430386 0x206429181e10b42) (w 0x20442b584f706fa 0x29c05280a10582 0x3a41ae856508ea 0x14ca042c0831002))))) (q (q (q (q (w 0x12e43d980970eee 0x20144088007101a 0x200404287f100ca 0x1e05187ed0106) (w 0x274a032c26711cd 0x20e2be85e90482 0xcf41a1823704b5 0x21e2a8823a810b)) (q (w 0x1caa04bc1a70381 0xbc42ed40a194ee 0x37c16282948147 0x29e25e8980814b) (w 0xe7a074c2f10f35 0x53e0a784dd002e 0x25120d3c92511bd 0x4c0c241af891e))) (q (q (w 0x4400a8700830b 0x68a0f0c0070026 0xe453f41a3842e 0x8ee27f85e0842f) (w 0x2902120c7a11485 0x9ec01042c5806e 0xd7601c88c28043 0x160a231c4f7135d)) (q (w 0x1ad223ac5810126 0x14c4331448d8a9e 0x145655f884089bb 0xe8a0c2c0070309) (w 0x2bb44df43a386a2 0x121444b45338322 0x14222c0c65d111a 0x44001458389ee)))) (q (q (q (w 0x2f40994003800e 0x16862a888788b13 0x216a2f0c1b7106d 0x21e441b8875010e) (w 0x18ee57185d8810f 0x18fe424826f108d 0xe7629084570739 0x8ea32ac37d0acd)) (q (w 0x15c42b3465986fa 0x112232dc37d0acf 0x197626685eb02d2 0x26b20d0c1a10419) (w 0x215a32fc4f9091e 0x16a445f466380b2 0x7f40264665895a 0x40e08181fd800e))) (q (q (w 0x19a62a183f10b3d 0x65233dc57110a9 0x5e42c4467f82a2 0x1a8600c80fa8b13) (w 0x1c25384a900e9 0x10dc225836a894f 0x5454844a98866 0x2aac25746a3800e)) (q (w 0x8bc14c46a989be 0x54541422f8462 0x13e425d4231800e 0x12ee0a98adc8533) (w 0x1c25284a300e9 0x1d600380748947 0x132027c007009d 0x1c00a404d800e)))))))) (q (q (q (q (q (q (q (w 0x460038010802b 0x27ea003c0070025 0x152c39640138986 0x13ba35ac4f90c12) (w 0x5dc27544ef8b36 0xb042e6417789ea 0x1322cdc52708a2 0x273235ec2c30582)) (q (w 0x26c410e82a10286 0x1d940d5833d03a2 0x17a210ec2fb0d66 0x11c2289c3170a26) (w 0x15e45914471890a 0x1b464a1894a8d7f 0x129e22784a70865 0xe5237fc941141d))) (q (q (w 0x157a18ac391062a 0x8ac130439184b2 0x29ca115c5a50b3e 0xbec19e42618316) (w 0x157e3428084872b 0x31631785450189 0x23122a2c4031339 0x15d428c459f9352)) (q (w 0x12ae25589d28a33 0x10241c685730b5d 0x19fc276457586fa 0x112c2018acd0b5f) (w 0x99c468462f893a 0x14463e585108cff 0x1d542d98ac11161 0x12e4453470191d2)))) (q (q (q (w 0x22ac1be88868e0f 0x22ac4fb88ae8e23 0x1c7e25c88a48e33 0x164396c4b91141) (w 0x22bc38885668e6b 0x2b2c2b3c7cb1156 0x1d1654688b08e77 0x1d4e37385e91232)) (q (w 0x1dce4518ab3105d 0x1dcc100872d0bd5 0x22b23b9c7590bf6 0x21523bbc8b10402) (w 0x137440987df043a 0x257c4b48753004a 0x6dc42147538e9e 0x1de628684dd10aa))) (q (q (w 0x1e0e505877f8dce 0xcb23c3c91d08f1 0x1e4e049878b8122 0x102443747978baa) (w 0x7b613481ec8f3f 0x214c4288a6510ad 0x1e9e0a681328f47 0x21d43d5c05910f1)) (q (w 0x11e23d9c4690f5f 0x264a3dec18102f6 0x4cc23c87c38962 0x1ef403880170fbb) (w 0x1ef600d836f0612 0x17a438f856b0e59 0x15a44ba47ed8bd6 0x1fc6448885f1126))))) (q (q (q (q (w 0x1f723dec5d50f79 0x6c00b836b00e2 0x1f763cb83b3011e 0x1f0c23c87a70865) (w 0xe6c00b87970766 0x17443de808f0fba 0x11e42e883b28f7b 0x1a0c0c18102f6)) (q (w 0x17543cb81810f7a 0xe5c1a6836c8f2f 0x1c4039830a8f7b 0x24740a584ec8617) (w 0xe6c1cc85a30bea 0xc241b783710032 0x2ec49881088fbb 0x1e1c084c1330b12))) (q (q (w 0x1f7403880730616 0x23c1848797061a 0x1f76126824f0492 0x1fe61cc83cb06e1) (w 0x1e3a3eec7dd0651 0x1e3e1b683710032 0x16d43a789690efd 0x1e3c3c347fd8eee)) (q (w 0xc243fe85250f0f 0xc343ee880186a2 0x13ac3f647dd811e 0x2016186891d0be6) (w 0x2012406c0591165 0x1fe43ee85290736 0xc3429087868fbb 0x20163ee808f0612)))) (q (q (q (w 0x23c184830d0f0d 0x17dc4b887b28f0f 0x52c05e82b29023 0x204427584ed0b82) (w 0xe6c293891d08f2 0x1fe4184830d0f0e 0x1c7a3c3c329049a 0x20143c348118e6a)) (q (w 0x2ec3d347878fba 0xc2448084788177 0x5ec19647a78f0e 0x1e1e2ea87870f4e) (w 0x10161cc83cb0809 0x21dc43d81f110f1 0x168c2df85f483e3 0xc2c08447a7880a))) (q (q (w 0x22c254813100e6 0x14ba084c08f0176 0x42400c80fb1262 0x10cc227844d0736) (w 0x16ca084c08f0176 0x113408487770ea6 0xc341a883290f4e 0x93412780930f2e)) (q (w 0x23c05d84330492 0xa442441098f0e 0x11a443b887b106e 0x4c63b385068053) (w 0x171415980bd01f5 0xe6c194852908aa 0x11e405d84330212 0x24c047824d0766)))))) (q (q (q (q (q (w 0x2440c040bd8f0e 0xcb43e180bc8213 0xb042e540bd8212 0x60605d84328213) (w 0x22b4126c54b0cb5 0x214a254c8b11112 0x60423c465b8cf6 0x21cc32388788303)) (q (w 0x1784424464790ee 0x17d42d185288bc3 0x2f62ea80bc8cf7 0x47e08f82a90249) (w 0x1122154c37d1535 0x15ac43c44498e22 0xe8441b471190ea 0x14d405143a190ea))) (q (q (w 0x80443a826905e2 0x22a4154882e8a6b 0x22b2154c8851086 0x174405e4753901a) (w 0x1e1e3e589ac817b 0x1f2c3cbc6e71359 0x152c3db47a78a42 0x16d43a789410bba)) (q (w 0x11ec18687770f2e 0xf341b8847b0f4e 0x22ca3cbc351017a 0x1f2c30647a7895a) (w 0x183637387a7126a 0x92412785f50b46 0x148418687ec8f4f 0x11ec1a8836b0f4e)))) (q (q (q (w 0x12740498405079a 0xa7a3d3c0bd0f2e 0x168c02885c1023e 0x17dc084411f8a46) (w 0x65c08f81098a5a 0x6c1b3867b0652 0x92420287a70032 0x1274049808f049e)) (q (w 0x1e5c2528429085a 0xa5c014411f817a 0x168c113822904be 0x17d42948227932a) (w 0x1e2c2024229861a 0x47c251842d0452 0x8a605e8797093a 0x10b418685f5044d))) (q (q (w 0xe6405e849d0946 0xc343f687970452 0x89e05e8797093a 0x8a6234849110ed) (w 0xcb4194817d122a 0xca20c1c5230306 0xdac00d81830212 0x10a424e847b06a2)) (q (w 0x47c05e83cd0f2e 0x17dc4b84109844e 0x148429382290652 0x11ec1a882270212) (w 0x2f43cb8429093a 0x1e7c37640bd8ba2 0xae414a410990de 0x60e2508074823f))))) (q (q (q (q (w 0x219a113c17d0005 0x92645488430cfe 0xdaa14fc4b91145 0x26dc45743298a4a) (w 0x25a43b387390b1a 0xdaa196c50911d2 0x175405e44058a42 0x22ac2b888ae817b)) (q (w 0x15ac2b488a88853 0x26dc3db44298852 0x16cc43d44918bba 0x137447487550262) (w 0x6bc45141318a96 0x4c445887b71122 0x16d4051887a8263 0x152c47487550ece))) (q (q (w 0x2441d941af8efe 0x12962da88b08943 0x1dda2c6c49d1345 0x19ee43d886b063a) (w 0x21da098c3510261 0x1bb626e867f8622 0x1dce3a7877312d2 0x1dde43d83110eed)) (q (w 0x1dce2d182530ee5 0x604048808f0b0a 0xecc1f587728eff 0x10e42d983510efe) (w 0x4c63bb85f50262 0x1d3c1f5c9410921 0xa4098847b0b66 0x14bc1cd83990eee)))) (q (q (q (w 0x11e42c484ca8053 0xca403883c7079a 0x21da014c0bd0052 0x124426e85d70656) (w 0x1a9c37385090fc2 0x16cc3a789691282 0x11e4093867b0263 0x2ac41b583cd0653)) (q (w 0x228a195c02906a2 0xc44396805d0402 0x1d5447783a10fa2 0xcac292867b0b6a) (w 0x7e429740298052 0x1c42c482b70562 0x7e6558836b08f2 0x1f64195c31110e9))) (q (q (w 0x20043aa867f11de 0x6540e182bb0b6a 0x16240b882b70562 0xdbc184807108f2) (w 0x52c250862e8743 0xf1e21980db0872 0x25a428683110bc1 0xf1c3fe85b50e9e)) (q (w 0x13b437387770742 0x7e41cd83990a4a 0x5c40c043a186a2 0xca2250c47909da) (w 0xca62c683511562 0x440ef820f04a1 0x52c1f78171002e 0xdbc184807308f2))))))) (q (q (q (q (q (q (w 0x19fc0d7884883bf 0x77c1e387fd0622 0x13b427585930b3a 0xe6c1cb83990a4a) (w 0x16341a883a10652 0x1f32014c0bd0052 0x21da0d7c8670fc2 0xe64275420f89ba)) (q (w 0x3f409042518736 0x83a07ec1250ec6 0x28da0d7c1af063a 0x22a44518a7b134e) (w 0x88426e87df10ee 0x17ac48c8509004a 0x257c4b489970efa 0x1b9c2d9874f0eaa))) (q (q (w 0x1bb42f543298952 0x1ddc2d9874f12d2 0xa41cbc4b106a2 0xe8618e885e8053) (w 0xfbe451867f00b9 0x18fa2c9c4b913ed 0xbc4172459d8e12 0x18fe18b885a8c5f)) (q (w 0x942014c5d10051 0x11ec306467b8be6 0x1fb418886468c1b 0x1bb656587188c8f) (w 0x191c33dc67b0962 0x164434470986da 0x7c647081f08e33 0x7e61a881f90962)))) (q (q (q (w 0x524012821f0935 0x1df42ec85db0a22 0x1d544b48941132e 0xed43e585b30e9e) (w 0x1f3418e8700876b 0x21ec45888b310d6 0x11941b581f9076a 0x135c20d87cb06a2)) (q (w 0x183438486470cf6 0xa601480bd06a2 0x440f0800704c5 0x98e24788a083f3) (w 0xf2014c5d10051 0x28ac40540b98172 0xe6c1cc84ec876b 0x21744dc88648a23))) (q (q (w 0xb8411e820c8c1b 0x39c41642e585ca 0x1c0615c82908cf7 0x21ca0b8c17109e1) (w 0x21e2278c8db0c3e 0x5c423c47099192 0x15a4278417189a2 0x5e423c476387de)) (q (w 0x123c437417982fe 0x164c43a417f90e6 0x21523b9c87710e6 0x215a3bfc8770042) (w 0x21da3c5c8790042 0x214a384c7d50e12 0xcaa3cbc8750146 0x1e9e2f5867f0ae2))))) (q (q (q (q (w 0x10e23e1c1430685 0xbec424444f889e 0x26c442447d585d6 0x1d0a3eec5dd05d6) (w 0x1b442d94743839a 0xa4416480e28da3 0x123c45240e3852e 0xbac12c87368ffb)) (q (w 0x1ff4247883f0f76 0x21043b688528e6f 0x21e04388488f77 0x1ff62e082c302ed) (w 0x602400c9f70655 0x606203809107d2 0x11dc04883e70b5d 0x15ac06243b38766))) (q (q (w 0x21d443c884910ee 0x1abc42340c5906e 0xbac42b88531066 0x31606283e78042) (w 0x2a6426a830b0521 0x13b21f4c073057a 0x1c220efc9a303be 0x174423a81df0962)) (q (w 0xdbc1f4807304ca 0xe6c3de87f9017a 0xa41b685270a42 0x1e1c39b817e83bf) (w 0x25c42e886e70fe2 0xe6c0ef83510bee 0xa41b685270a42 0x1dfc40085ea82ff)))) (q (q (q (w 0xac42c484790962 0x77e06287fd0ba2 0x1fe44d180bd0ba2 0xe6c1b780710612) (w 0xa41b685270a42 0xf9c043426582fe 0x5fc13287b2810f 0xa41b685210a4e)) (q (w 0xecc4b584a082ff 0x10e41cc85d10852 0x5fc2268acd0b1a 0xac406242658052) (w 0x94427685c10222 0x17440ef84770766 0x1134566858d017a 0x149c132839902fe))) (q (q (w 0x76c04340c58052 0x133c26881f90116 0x54427a84ed0b82 0x163405e80c501b2) (w 0xe640bf844d159a 0x21e13280290a4e 0x17ac19580590acd 0xf2c25084b10ba2)) (q (w 0xd440438ab106d6 0xa40bf844d0b1a 0x172c08c8176810f 0x17c403883cb09ea) (w 0x2b342c68087080a 0x1c6014817f089a 0x21e03885d10c8d 0x3162b387350e75)))))) (q (q (q (q (q (w 0xfbc3e885710e59 0x135454c80d989e2 0x4462e885c10522 0x1744088897101b1) (w 0x10ac2e282928223 0x148c039830b0222 0x24c2694111880a 0x174423487728127)) (q (w 0x21cc499885a8233 0x44408c41db88d2 0x5fc05e80870a46 0x3ea038c0710052) (w 0x20c28d408782f2 0x5fe36784dc8223 0xaa20efc48f1121 0x1e94417884305b2))) (q (q (w 0x204c3ef88851152 0x9962ea807083f3 0x219216cc1911059 0xc5c4344309862e) (w 0xdbe18b886686db 0x22ba1d9c17f1161 0xf2e45488a314ca 0xc221f3c2fb1241)) (q (w 0xfa62f385eb0ae2 0x101e42681b71075 0xe5a215c7a70bcd 0x4c21cbc5d50ba2) (w 0x4c629787770996 0x1e3c03784a7010e 0x17541a880bb0266 0x21da043c479024e)))) (q (q (q (w 0x13bc27644758a96 0x49c1a8813088ef 0x2f4043817908f2 0x641a785d10baa) (w 0x11dc1cd839704ca 0x641a783970296 0x13741f7408784ca 0x49e2d9874f12d2)) (q (w 0x49c43d870711c1 0x21c2e885d506a2 0x52c2888528810f 0x1c7a093c019069e) (w 0x17541a881f10ec6 0xe5c04381270ba2 0x12c4215408784ca 0x20ba093c5d10baa))) (q (q (w 0x210c42a889100da 0x77c451406d910a 0x77e3738ac88263 0x4620f8c44d08ed) (w 0x2ec08a806f01e2 0x1be29184790266 0x362078c4550871 0x23c0bc81dd056e)) (q (w 0x640a581f100de 0x148c1a7801b0baa 0x4562f8817080df 0x45418580e303b5) (w 0x1cc0ee81c1056e 0x1fe4047812f02f2 0x148c037878f06e2 0x175423c80190a42))))) (q (q (q (q (w 0x13b2037c34f0036 0xda4062844d0302 0x640a5835106ce 0x1ce037834f0baa) (w 0x38e0a587f915fd 0x38c08ac8110dd9 0x1744093806f00e6 0x99400c834f010e)) (q (w 0xb64270406f817a 0x220c3a1885c80e7 0xdc2043c86d1072 0xa7c19440bd8a42) (w 0x25042ec85570a96 0xd9c25485b30e9e 0xd442e885d50052 0xa6037849d08f6))) (q (q (w 0x8a43ae82bd01b1 0x101400d85d10baa 0xf3423d83510a46 0xa4037849d085a) (w 0x1c41b380c48053 0xd4401485d10baa 0x2152014c06f093a 0x1b4408440719362)) (q (w 0x21d44e8885a818b 0xbec42c40d990ee 0x1dda084c3b301c7 0x11ec2ea85d1018a) (w 0x3161a8802900de 0x19fc196833102fd 0x1f2c37384290bd2 0xd442ea85d108f6)))) (q (q (q (w 0x1bc1e680c5017a 0x1e9410e40298052 0x872037c8130fbe 0x80440787db0f42) (w 0x1be2f4865b00de 0xb4408b811308ed 0x1ba05ec2af056e 0x10ba037c5b512be)) (q (w 0x127c0c140c5893a 0x45e00882308227 0x215208cc4a3086d 0x49e1f4836f0492) (w 0x113a097ca151361 0x62c28d4133893a 0xbc413482de8297 0x466070811882e3))) (q (q (w 0x22d207bc0f70079 0xbac1c8417988a6 0x21e446388688307 0x70606d84368317) (w 0x76e43a857110ed 0x14ec1f082190415 0xf0410f819911f6 0x8ec4db8609068e)) (q (w 0xa642f2854b0fb2 0xdbc18487790106 0x1bc37381270622 0x1d3c397894112d2) (w 0x49e2da875511de 0x2f20ccc9d510a5 0x175424884f108f6 0x1f642f381c30962))))))))) (q (q (q (q (q (q (q (q (w 0x1bc18681990ae2 0x1d54477874f1282 0x2f623281270b6a 0x51c46e8a7b1181) (w 0x2c8417d81b7051a 0x1c4041831b07fa 0x1e9445488551086 0x1bc05e88130fbe)) (q (w 0x1d3c4b6894112d2 0x1be2da875511de 0x672038c49d05d9 0xea429c853f0a9e) (w 0x10ba05ec279000a 0x19dc05e4127878e 0xb5430440bd8dae 0x236c2ea87fa8333))) (q (q (w 0x184105854c833b 0x10ec35d8199017a 0x1cbc4a082170cee 0x9ec232819d07c2) (w 0x71c0e681cb0bce 0x8ec3a785710956 0x16d4100875511de 0x25a44a0858e80c3)) (q (w 0x1863738060817b 0x87c1e081491511 0x182411d80830402 0x23bc14c84dd136e) (w 0x1d3c3aa89691282 0x1fbc3c085b30333 0x1bc2b880610bce 0x6761ee8b1480c3)))) (q (q (q (w 0x14f42bc82eb0415 0x19f436d819d11f6 0xf040a4862700c6 0x26dc304821f035a) (w 0x2504397829909ba 0x152c3d0880f12d2 0x1b9c23285b30e9e 0x179c27e85ea83e3)) (q (w 0x6d41e081491392 0xa6426e89b70c12 0x1f6c40789691282 0x21040f889350f42) (w 0x155c284406180c2 0x5142ee41b586c6 0x230446e81458932 0x85e1f081f1899a))) (q (q (w 0x1f7c40985e50a2e 0x25540f842198f4a 0x204c44881b50432 0x250449287a50fbe) (w 0x23bc0418969142e 0x49c23b42198eaa 0x86414f844b093a 0x16cc3a784b11086)) (q (w 0x22a403786e70a5e 0x182c19f406f80c2 0x250450b81b5024f 0x1f7c409874f12d2) (w 0x179c2be89810f4a 0x8662d988910bd6 0x86204bc225012d 0x86642188a90dce))))) (q (q (q (q (w 0x8961a889b30051 0x1392062c44b0189 0x1b8c46083ff02be 0x12da031c06311ba) (w 0x269c03182298926 0x285c11280c51146 0x257c4b489410e1e 0x204c1c3874f0eae)) (q (w 0x15f44c087a50fbe 0x86425288a90bce 0x1b9c030884300de 0x154a030c52f0b0e) (w 0xdc10b406f8606 0x24942f289d30a2e 0x23bc041897f1282 0x1d3c4b481b50eaa))) (q (q (w 0xdc28e421789ee 0x2c7c2c142198072 0x8c64a089690aae 0x250417f813b0bb9) (w 0x4ee3ac85fb0e9e 0x274a124c3c50a11 0x182132c1cb0afa 0xbfc2ee40618ba2)) (q (w 0x230446e8279892a 0x502168c4bd097e 0x18ac46e868104b6 0x5062f4857d1182) (w 0xb564a08231024d 0x28da16cc6dd07fd 0x4435142ed9572 0x26c04e83408653)))) (q (q (q (w 0x3c04182d0865b 0x1d544a0823111de 0x3c03143478e9e 0x2504387857b0afa) (w 0x1d5c2f384950926 0x18e2d986c30e9e 0xb821a7ca230a35 0x23040b382e30342)) (q (w 0x285c31388dd0cfa 0x3a0b3c9690d4e 0x1a620d0ca170bf2 0xb8e2ab81b50bf2) (w 0xd9e2bd83810a2d 0x49a1b8c6910439 0x1d9410e81278632 0x236c2ea887a8703))) (q (q (w 0x174445888ad0ae2 0x1912030c0610723 0x1d5409d88ef0bca 0x26c42ab85b50936) (w 0x109a1cbc4f703a2 0x215448383610502 0x26dc2ee88851122 0xa064b489251282)) (q (w 0x186c36f80450629 0xd8424c84db11ba 0x204c3d288851122 0x1162a585570bae) (w 0x8540dd827505bd 0x20c48386750cc2 0x21dc4e48623042e 0x204c3d288a9110a)))))) (q (q (q (q (q (w 0x23bc353854b0bae 0x1d3c4b481b50eaa 0x66444241bb8932 0x81c4de87ff1106) (w 0x6ee3a789690376 0x224440187950331 0xfac0dd8217911e 0x9ec37381e30e9e)) (q (w 0x1ffc0cc888285bf 0xe6e2a58207137a 0x228c3ce880b0331 0xff402243a99142) (w 0x123c4428855137a 0xb7a022c2810736 0x221438b89bd0442 0x1d3c4b482170dce))) (q (q (w 0x26dc10f81ba8503 0x78c14082990c12 0x25044b482170dce 0x265c022827b0e9e) (w 0x85c4b489251282 0x78c2c3874f0eaa 0x14942ea85b30dce 0x402022c5d100c2)) (q (w 0x8c44aa814102d6 0x1e94454836f105e 0x258c3a788130fbe 0x4063ac85fb0eae) (w 0xea425e84bf069d 0x106c26b83968283 0x1e94409874f1282 0x7fc15c810082d7)))) (q (q (q (w 0x2fc1be876f0386 0x4cc24e804f086e 0x22a43aa88ef03c6 0x2ae428d41bb910a) (w 0x6ec1d484bd097e 0x22a443b82310106 0x250440987df0f4a 0x6ee3aa88ef0e9e)) (q (w 0x1c0406cc50701b1 0x152c30481ff85d2 0x1d3c4a081bf0376 0x5ac0a042178422) (w 0x221442a82310106 0x204c3ef87a51152 0x1d54477874f1282 0x196c2f285348283))) (q (q (w 0xba411982090a76 0x152c14c86090352 0x84412f82170282 0x25044af858708ca) (w 0x25a411285d50e5e 0x4020b5c5250e9e 0xebc23c85891262 0x6ec0de81f70e66)) (q (w 0x12c429281e30b0e 0x10dc06f80bf0382 0x19fc3db833a8203 0x21dc518810104a6) (w 0x1d642fd874f1282 0x18240d481fe8203 0x1d4080854b0532 0x1d3c4a089690232))))) (q (q (q (q (w 0x28c40a041018946 0x1d3c4a0852510ee 0x14ec16b87fa8233 0x1cbc2b881990402) (w 0x152c10389410c12 0x5063cb874f12d2 0x5ac08081190a96 0x8944a084650baa)) (q (w 0x85a080c74f12d2 0xbc443b41198baa 0x5020b5c5d510aa 0x161c08c816b0baa) (w 0x1d3c4a085430bb6 0x5ec26580d88233 0x17542c484370176 0x4642b083c908f2))) (q (q (w 0x166456d85d908f6 0x250411281010a86 0x12c4292874f12d2 0x174403085b30dce) (w 0x17e41fe4045808a 0x1141c84061891a 0x2ee51882ec808b 0x157a06cc27f0845)) (q (w 0x126c080c0810286 0x46617d89b10636 0x27c04c837d0725 0x5ae47088488283) (w 0x2ea0bdc30d0569 0x6664b4894105b6 0x1384547818d146d 0x1bcc385863d07ee)))) (q (q (q (w 0xc842be81990c4a 0x26042f385eb0f8e 0x128c108837d09ee 0x87c2ed419988f6) (w 0x7062ac88bd0377 0x10aa0ffc1430109 0x11602285d10baa 0x1aea103c4b91101)) (q (w 0x8264b4896d083a 0x1d02108c0150e8d 0x8bc014421784d2 0x97e22984388467) (w 0xa4a140c0591125 0x7c20a8c15102a6 0x238451888db0af6 0x8c4041881710f2))) (q (q (w 0x23bc4bf821900b2 0x1d544b489251282 0xa042d984f70e9e 0x54e2ea80450ea6) (w 0x15bc19881f10bd5 0x176c54f858b0b22 0x250439e816f001e 0x1d543a68409124a)) (q (w 0x1f6c40785b30e9e 0x125c2a8888f0f42 0x54c455888f1386 0x1143a98529070e) (w 0x167c429415389ae 0x70416a41f19156 0x17ac2b5857d102e 0x25fc4a084f70bce))))))) (q (q (q (q (q (q (w 0x94406241c192d2 0xe640bb4251893a 0x4cc566842f01c2 0x462099c44b093a) (w 0x8c42fd821d001e 0x257c2bd857d1282 0x16d42f3874f0eb2 0x205c3d487e310ae)) (q (w 0x135c0f1846500b2 0x12c409981f10836 0x14a4295815304a2 0x46602285f30ea6) (w 0x1d3c1a389810381 0x1ea43f188a50b66 0x270a099c059102e 0x54e455888f04c6))) (q (q (w 0x4640a981330501 0x20c2099c0450ea6 0x25a4031822502f2 0x13dc1c3874f068e) (w 0x1643f187a9102e 0x20c19f40638b66 0x8744c0800f1446 0xd1c4a0823111de)) (q (w 0x16d43a7875512be 0x1f8c452806310ae 0x18e02c88170f52 0x124c2c5856f05a1) (w 0x1cf400785d909b2 0x15443a787551282 0x1e843ed880f0b66 0xc6c12041539142)))) (q (q (q (w 0x17ac24984950ade 0x3c2ec85e71622 0x16cc2a8874f1282 0x18c45588a102a6) (w 0x1d4c29481190266 0x17442144045808a 0x46602c88a480c7 0x37c0bc82330945)) (q (w 0x8bc251413384be 0x236c4ba885a82a7 0x5e627b88bc82ef 0x21f44258409042d) (w 0x7c60a087fe8383 0x23c43474217901e 0xbac2d0422f8e86 0x48a119c5d90bba))) (q (q (w 0x214a091c17502fa 0xf04124417589ee 0x228c0c8882e8493 0x21a43a1884484a3) (w 0x29f4347425f9156 0x15c4448426384de 0xb5e2b8888485ab 0xdf4421826310cd)) (q (w 0xb5c0ed85710812 0x106451e41db85aa 0x21f4436885d0812 0x17a2131c839110a) (w 0x21ba16fc6e703b6 0x25a40d783610742 0x76c13186450e46 0x236a0d7c6e705be))))) (q (q (q (q (w 0x6ba0edc86d05ae 0x6be02285230a42 0x98e43782d511b5 0x2bf216fc3610499) (w 0xe0432d41df83be 0xbe436542ed8f06 0x116c0a782a90352 0x155c17682bd12e2)) (q (w 0x6842f48a7b03be 0x204c42187b70cfe 0xd8416f87a50fbe 0x76e0ed82630dce) (w 0x1142918521035e 0xd84175817e835f 0x21d4454888f1106 0x6be0228521035e))) (q (q (w 0x13ac21785970051 0x1140d7849d089a 0x223416a861e835f 0x4c425c875083bf) (w 0x4c61b0824d1146 0x81e16b82070bcd 0x27e2098c1df0262 0x4c20efc043063a)) (q (w 0x4c60d780450a42 0x220c2a583610cbd 0x4c445088a9111e 0x4c60d780450a42) (w 0x8040e1830d1531 0x93605e87230fb2 0x6bc131c57109e1 0x1d7c05d805c8553)))) (q (q (q (w 0x20bc0fc838b06be 0x210c40987df0f4a 0x11a407884b906fa 0x228c25c89810332) (w 0x21dc3d287df1026 0x6bc09882070552 0x2ee02285210a46 0x2ec43a872d11c1)) (q (w 0x98c1f740bb835e 0x2ec02285f101e3 0x24fc45a882c8263 0x1dac1b085fb111e) (w 0xf54283817f10a6 0x22a4441854b05d6 0x4c443a88411142 0x16fc2ca85f10052))) (q (q (w 0x148c29086e70176 0x15ec28d40bb808a 0x86434785170fee 0x4c627b826506fa) (w 0x17a44dc857d02cd 0x250434482db0c16 0x13dc391872912d2 0x66653d831105d6)) (q (w 0x16a0d7c1a5007d 0xa4c14880bf0352 0xd840ef405b86c2 0x81e117882283f3) (w 0xb6c09f865d0261 0x242435285fb0342 0x1b4c3c48969124a 0xe140ef86cb0d92)))))) (q (q (q (q (q (w 0xdf418884f7040e 0xc441b8413186c2 0x1f3c41d884d0eda 0x28ca09fc7951006) (w 0x115407e41df88b6 0x1eea07ec0df0592 0x1e8443a832b06e2 0x81e429880f0fb6)) (q (w 0x22ba05dc5d10175 0x8be15e8059049a 0xa0444383610acd 0x1134217426380b2) (w 0x174411742a9893a 0xb7e0ee8a98845f 0x8be02280bb045d 0x174421480590315))) (q (q (w 0x1e2a0c5c0bb045e 0x8be05d818b00b2 0x149c05d85d104c5 0x1932117c045045e) (w 0x1c9402c88870852 0xf2c3d180a30eca 0x15743e580290552 0x62c05d87ab0ba2)) (q (w 0x192131c045045e 0x17442ae406591e2 0x316062802905db 0x2ec13185270f66) (w 0x62e022822f0316 0x10a42a381831081 0x2ec45585d11152 0x17a2117c18b10ea)))) (q (q (q (w 0x52417983f5146e 0x5fc25683f90b16 0x220c05e83610e72 0x1b9c1178527058e) (w 0x223c40787db0f42 0x174445484290a8e 0x62c43a80bb1156 0x149c441417f808a)) (q (w 0x1d945058ac70042 0x22a445582f11432 0x1140bf88530ba2 0x62c44788750176) (w 0xfec05e8ac482ff 0x174444188a90852 0x1141178527058e 0x62c05d88ab0aa2))) (q (q (w 0xf3c0c084a0845f 0xaa40628ab10052 0x162a062c49d089a 0x220c39e83fb00c6) (w 0x8405185270ece 0x314450822f10a6 0x22ac43a80450aa2 0x31605d818b02fe)) (q (w 0x13dc1b0892f083d 0x16b4476829282ff 0x62e16585cc8303 0x15d428485650cd1) (w 0x18cc47483610de2 0x3c2117c40909ee 0xcac02e40f18ba2 0x9dc594426381e2))))) (q (q (q (q (w 0x194c316841f04ea 0x15ec2be84cd0dd2 0x252c46d88e10eca 0x228213ac40909ee) (w 0x872078c26301e2 0x9de06682639552 0x2282179c6530439 0x8fc17041198232)) (q (w 0x1a9c16d894b1502 0x239c34d89691282 0x21f427b82eb04de 0x200c41483a110be) (w 0x8ba11fc88f0f2a 0x172217cc21d0e4a 0xc7607880c50be2 0x245c3b781a907c5))) (q (q (w 0xc4417c43218e4a 0x9a43dc87eb104e 0x23bc11781c085f3 0x33414386930d1a) (w 0x427b826905f2 0x8ba000c26905d6 0x209c20481c194fa 0x253c0e742f989ee)) (q (w 0x104c20a83670ede 0x1a6c34f86bb11de 0x9bc17c41cf89ee 0x119411f42f99046) (w 0xaf4160813e847f 0x135c22b845b047e 0x17c406285c6827f 0x217209fc86f027e)))) (q (q (q (w 0x1a6c39188e7045e 0x8fe20484f70d76 0xb1c42e81311069 0xc4411f859d04de) (w 0x116c17c84090263 0x4fc06285f108ae 0x161211fc0f1063a 0x40c2d385a50ab6)) (q (w 0x44c0ca8091011e 0x100c27984eb02aa 0x4c417c41038be2 0x10242f880c50206) (w 0xe941a6858c8227 0x1514275811b15b2 0x21a08dc5f10806 0x1a6c391811b045e))) (q (q (w 0xb24165859d0d76 0x17c406284090226 0xc7411f84f7027e 0x1744373408781e2) (w 0x81a089c69b0d76 0x239c41682c90596 0xc3c13784090226 0xc7409f808710ca)) (q (w 0x24f4424408781e2 0x20dc37982c7124a 0xd841be833506f6 0x21b422b81028227) (w 0x21d406288250226 0x20dc1f3886c8207 0xb2c08d88490b3a 0x13dc081845b0592)))))))) (q (q (q (q (q (q (w 0x21c43a879f10b6 0x3c418e813f018a 0x125c0b3838a810f 0x1b2c36482650932) (w 0x29ec1c2819904ea 0x20cc298837d0622 0x1f043f988211096 0x102400081db0f0a)) (q (w 0x4fc2f885b1018a 0x115c15e82eb0586 0xc7404382c101e2 0x3c42f880c50b8e) (w 0xd4422b83ba8003 0x9a40068ad71106 0x214c420882d0812 0x3c409f82eb0002))) (q (q (w 0x1af416182c1057a 0x21b2000c31d010e 0x20dc412800d0016 0xb0c000879f1092) (w 0x31404382bd0582 0x3c418e813f0be2 0x2e140888e8003 0x36000806311b5)) (q (w 0x1eba031c2bd0b91 0x1732000c001001a 0x13dc0e0400d8592 0xb2c2e740878812) (w 0x116c16485ce81e3 0x44e22d80f08207 0x3ce4a580f3127d 0x219208dc36110d9)))) (q (q (q (w 0x15f42f641318cf6 0x624270413f8632 0x26c04e834282cf 0x6761db819c8333) (w 0x18ba0e0c4030739 0xb4c57041db84d2 0x3a613480e8840f 0xa82117c47d0d0d)) (q (w 0x28ac354423f813a 0x9d6011834a84cb 0x9da140c40b08e1 0x8c132427785f6) (w 0x9d6205827484cb 0xa8622c84030e7d 0x4400a80070e35 0xbe64da884485a7))) (q (q (w 0x17fa078c52301e1 0x25f40c0431d8a26 0x60649289410d76 0x10aa198c6e90841) (w 0x14842e6433f8ba2 0xd2e161834788ba 0xbce133831705e5 0x62a1a7c37f06c9)) (q (w 0x23321afc45d0a4e 0xd9601c8035006e 0xbca0c6c18d09c1 0x183a18ec267063a) (w 0x1ba44e043718812 0x16e27b805a870b 0xf601e803f0565 0x211a01fc25f10f1))))) (q (q (q (q (w 0x99c13b425f9362 0xace2a5885484ef 0x21721c5c9170439 0xe4644182d712ea) (w 0x175400084b1067d 0x9740ec82048003 0x1f7c409851a83b3 0x1c8c11d42058f4a)) (q (w 0xb5616a888e84bb 0x295219fc66310a5 0x1c64432439784ce 0xe6e0af833c8733) (w 0xe7641680591061 0x14ea1b7c54b06dd 0x148c08943a189fe 0xb5c44141138be2))) (q (q (w 0xea630f88a285af 0x1a3a0a8c151032d 0xdf40e680ef0142 0x114429385c68143) (w 0x2842d68334832f 0xebe22a8b04866b 0x17321d9c4511245 0x115416488b50052)) (q (w 0x10e406f82c902a6 0x35c21a415388aa 0xcd627b833481af 0x22c21cbc2fb072d) (w 0x2b0c3f743bb8a96 0x2c5c44843c18fe6 0x24c419443c7912a 0x82c29e43c98fea)))) (q (q (q (w 0xe401a82348797 0x440038732846b 0x4dc29b43cf802a 0x6141e4415b82b6) (w 0x1a7410e43c98006 0xf8618b850307ab 0x26c410e81e50ed5 0x4920f2c2fb062e)) (q (w 0x38416484550976 0x188c1bc849a81c3 0x92413e83030d76 0x250427c89b70c12) (w 0x25a414c81b1091a 0x6f40eb820284fb 0x10242c08420837b 0x80e02c889c83af))) (q (q (w 0xe0a1f1c8f709c1 0x295c2208069000a 0x1a630286c70812 0xcec19e82550295) (w 0x48e09181508297 0x17ac18689eb0879 0x54637984110966 0x163a12ac2ab0eb9)) (q (w 0x5444a082c312d2 0x224c06f825482a3 0x10f454c80e514d6 0x6d41d542558586) (w 0x3d431c86d711fe 0x295c05783db02c6 0x23a437286a506e2 0x11b423783390dd6)))))) (q (q (q (q (q (w 0xce41a286e50d6e 0x37c06a8893007a 0x1ea43f1875d017e 0xa6c07f84110966) (w 0x2be23f81510586 0x1b9418686a504a9 0xaba07ac33900ba 0x2fc14a81af1326)) (q (w 0xb0c259889301ea 0x95c00d801708fe 0x492057c4d7015e 0x7dc0fd82af0246) (w 0x37c22a80a50b9a 0x1d4445540f58586 0xd7c44380f51126 0x12cc26b847f015e))) (q (q (w 0x48e1b983a2815f 0x632092c2fb04c5 0x15444c641518902 0x115406b4163836e) (w 0x63629185cc81af 0x6be43184b510c1 0x277a0fbc2fb0f35 0xc5c43041fb8812)) (q (w 0x17a42f384c304ab 0x98e2a5889a84af 0x2232155c3110c7d 0x9542f443398812) (w 0xe0e4998860868b 0x2b820bbc5d502ed 0xccc2f543a38baa 0x69c37943db8bba)))) (q (q (q (w 0xf9e2e9886e834f 0x2b32128c25109c1 0x263457e43e9889a 0xc7c1ee83aa87d7) (w 0x1600280ab0502 0x13ac27981550329 0x24620b809107da 0x222c1b085810cc9)) (q (w 0x6562e9887082ab 0xd6c13ac2750bcd 0xc7e0218a948503 0x172c2e685230bed) (w 0xfbe15b874887db 0x4921fac52115a9 0x1d42092c31704ce 0xf21fbc47d0966))) (q (q (w 0x5400380110586 0xfd622b83f4807b 0xc0c28991056d 0xc341c543f98422) (w 0xb4c19481b7056e 0xfe42f883f5077a 0x254018803d03de 0x4402086ad0076)) (q (w 0x24543fa8007002a 0x8aa01ec003030a 0x274c526856507e2 0x40c0f081ef039a) (w 0x1d2c1b0803d059e 0x5400380110652 0x1bac4cb86e51212 0x6dc17d82f68207))))) (q (q (q (q (w 0x23a434b81030fea 0x121420f86eb0dde 0x1d2c205832906c2 0x40e00380150022) (w 0xb3c081812d0421 0x437c4103807a 0x1c00881030457 0x99c0434103802a)) (q (w 0x1d2c0f0803d059e 0x21e00a80070022 0x40c04387270fe9 0x844096822a810f) (w 0xf416780870be2 0x21e00380150022 0x182c264837701d5 0x25243b2891f0d1e))) (q (q (w 0x1ba4139890911d2 0x15ec2ab86e50dd6 0x25d43bd841f02fe 0x1ab404a8031090a) (w 0xd8400a80070022 0x148c194840b09ee 0x20240f0803d059e 0x443a580870002)) (q (w 0x79a043c007002a 0x1fd40e6868f11e2 0xc5c1d789510652 0x7841be803d059e) (w 0x78427b808708aa 0x17c4499821081d7 0x3ae01e82cf01d6 0x1fd4081c26707c1)))) (q (w 0x17c422685cf058e 0x25401889330422 0x5400380110d5a 0x148c043803d059e) (w 0xca419a81e0810f 0xb3c07581ef010e 0x87807a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711901396),(1,113261375897751),(2,7018530795329335148238718489501715),(3,113261375938718),(4,14647012050793696116740),(5,16107864148),(6,1121523865061073049),(7,3113005),(8,113261375897747),(9,4058747620859897856073),(10,113262785314974),(14,1080970574069645424),(15,745531),(16,131952670105653),(20,129758010237125),(21,188023401308233),(22,50581494734884),(23,188022998655046),(24,106663500726279),(25,162731278016519),(29,106663500726409),(30,9187564029479533002910),(31,11438062291877287493744),(32,109414427410578),(34,16644907227),(35,175925887361063),(36,9445854494552153841833),(38,11275534473),(39,13423018121),(40,13423149193),(44,925799),(45,56826302738914859434000457),(46,794686),(48,7181082669),(49,1153058409375260853),(50,1616826354777890841),(51,29622077164319030540410921),(52,3813566279774593448525181565796398700790153222),(53,1540287703919845449),(54,70729982767761952366329962),(55,208912913965085),(56,77380144799411771832705225),(57,12987192431116487999580),(58,13691617436),(64,14942214005766452543494),(65,24025817135),(66,96725281694003295951323168),(67,9187564029478928891977),(68,106663500832914),(69,106664373272722),(70,113812473921682),(72,633895426113660074291994230920),(73,15034212527),(74,106663500726277),(75,11476992165),(80,31133455745708161044389913),(81,208914457518133),(82,959366237774971033),(83,6913007695),(84,1531274456948449353),(86,66526628192324),(87,616566681865619821280652697691),(92,106663500767381),(93,1085495618200887482),(94,229260523905131),(96,1387141674135920659),(97,1121523865061089433),(98,128108004597946),(100,1387137824704405529),(104,10182836931263069331474),(105,1153058409979584713),(107,1121513418358202515),(108,102761830983068566870712357),(112,9187437914944326279304),(113,136351522422845),(115,1540282755110592537),(116,59377587757076),(120,9445854494552153727129),(121,53332488445977),(122,75263897371723026096529561),(123,873798943896707223),(125,86871620378770),(126,75263491403740715653734536),(128,3568271693719137910592787352912532424035008518),(129,2029380552633270452228),(130,873787397950546031),(132,1117021362528911428),(133,188022797254687),(134,901211),(136,59485042092705778777039635222508912644),(137,1121528813467279513),(138,16108044512),(139,1117005968963780728),(140,16107962464),(141,900822185760301114),(142,195717969240100),(143,824258248953856148),(145,8560262138230789955653),(146,2029380549884491382788),(147,7707526122771170947082127952363524),(150,6510305335),(151,23019094069),(152,12618392685119244320850),(153,70428009625833668108263577),(157,25300549661),(159,6912983087),(160,180326819766289),(162,208930026987549),(165,3568225412492302653364547103683238041672007684),(167,64079857665652720261169304),(168,12986944728738532925465),(169,1121516718034165913),(170,8265123246296462475337),(173,237708063293524586463538315270),(174,59377789141040),(175,270367),(177,1896077569556914217),(179,1585320401457348639),(181,102266661748788),(183,27716632655),(184,1414164371814653994),(185,1711421190419472437),(186,12080406580),(187,14698332270),(188,66527702081572),(189,828762947891413055),(192,126037305911849631376646226),(193,508967238280634409),(194,113261375971486),(195,12986944728738600050713),(197,1121523865060974745),(198,1121528812863422633),(201,10625756950164884652056),(202,129207246733370),(203,1153058408100339881),(204,21475328017),(206,1486240109874995269),(208,6912581673),(209,1342132618984276011),(211,188572418875460),(213,175926021627952),(215,1008926175513010230),(217,12629004730224578821920678820347691012),(218,195719647109197),(221,208914457403429),(222,70124486763725866201800840),(224,9187564039926101622980),(226,105013562237074),(228,8892402629997261094961),(231,93997782819598816342310916),(232,25502253109),(233,10846928735012546469922),(234,1585320401457291293),(235,12544794896300021293076),(236,72846340749794557503545480),(237,1414162722144469018),(238,95668787273890),(239,1153058408905498777),(240,113261375897702),(242,227797591914109746068234223620),(243,1396149973036736550),(246,1414164371814653978),(248,180333329571857),(251,59377185079316),(252,5192893576766739312187441661943833),(253,14631469139),(254,101716705083529),(255,792373507637423628017304141853),(256,7181492286),(257,131956025909338),(258,579387977797812130688010534940),(259,12214607931),(260,15385025956970049716260),(263,1603410122687152186),(264,1008919577906888800),(266,1342130966160039973),(267,22013345809),(268,196819494387719),(269,11216124833512066236456),(270,15495544274231052255236),(274,1603409575146987618),(275,113262516879511),(276,25502163021),(279,1585320401255964752),(280,27985240141),(281,208923316928604),(282,22951927815),(285,196819762864198),(287,1765445142078300166),(288,30830486434547406045691932),(291,22951976982),(292,195719647174733),(294,9187307311656254398567),(296,871580518082181119781569806428),(298,119858981978175),(299,14631223406),(301,11216124826914795126824),(302,228705600069702),(303,1711467926039265334),(304,1261054626854281224),(305,128657491075162),(306,58488303684600688167531941980281339925),(314,8457997565258783759677824597884934),(315,210468547058099226118329516036),(316,25502162973),(318,1032474335071835034255357952004),(320,8457997565258783759679473865326598),(321,3252519),(324,13135468926553383272468),(332,23891632164),(334,229253677752355),(335,128657893703775),(336,72846340934452039373889689),(337,1058452575932792922),(338,4464548967234610380860),(340,1121520016971964612),(341,12483739711),(342,186923486978116),(345,128654940938292),(351,544988887601627196),(354,2089281327771039405301756061679620),(358,75264524651094624347521176),(359,927841590474686518),(360,7707555838470048453009705858547716),(361,927851486079336520),(362,128657088438356),(363,128656283131976),(364,14315177848892333588552),(365,195719647043657),(366,2695289),(367,75262642858016925044506786),(369,53882580017229),(370,6369414459848786694579663816376346),(374,16108069083),(375,1387141124380139545),(377,29621708094313620784070660),(380,107603253139523694431625269),(387,12685099188),(388,12214648895),(389,13758865594),(393,1896052830545289252),(394,831994842449487004186045874184),(398,767553957222304602344709472260),(399,10920801283548662513689),(400,38458348969188317341403284571224584993843634552836),(401,170427993702431),(402,13208364209366475857993),(403,75262532177552482250195093),(404,927837192025522216),(405,12483084351),(406,21475344401),(408,1896066026362781716),(412,123159530176595),(415,16107601972),(418,119858982142042),(419,1121528811856789657),(421,1121528811856781465),(423,97926791796408302292230213),(425,186923084324884),(427,25502113821),(430,255037108223340089959562477572),(431,136902687924377),(434,56631426170887),(435,196819494387791),(437,112163609419970),(438,131953610063935),(439,128655075156031),(440,423388948212531220),(442,1387155418031357977),(444,14647124667723489001476),(445,1540276157235519513),(448,8518822506917237719004021730099204),(449,119858982035546),(450,1896066026362544153),(452,1585320401457348633),(456,128656283713608),(458,175926021627936),(459,50581226299412),(460,16107618358),(461,175926021685279),(462,16107372568),(463,828762948025729174),(464,13355938164705535516714),(465,14698332257),(468,128657893736554),(471,1153058408100077721),(473,1121513418693976233),(474,193529079644177),(477,136355146301549),(478,1153058409979240617),(480,162739801882641),(483,1117021364676100156),(484,7600882812768259309608),(485,60153611234756722313895573175625154594),(487,1053955574180593770),(488,170428262178841),(490,11474154066162370002948),(491,1657386792527847503),(492,663631),(493,208913518264353),(497,12987516754061333069856),(499,129206844031034),(500,1121520016971964564),(501,59377654865956),(502,1121519467014586537),(503,58639912761744133255741494),(505,102266795696182),(506,9187564039926101622920),(507,463924094040711241),(510,25501802541),(511,12396716465226540220488),(512,7248191529),(515,954862088324022309),(532,16108044399),(536,208913316880444),(540,990910679572979865),(542,1121500773102297238),(548,103372012914987679456313366),(551,1013430876733087897),(559,209461126332448),(560,31),(561,486445390779555913),(564,123157383282747),(570,128655343591482),(577,208914457780309),(589,1947341606001797778061369811271684),(595,1013427025690697876),(598,62128984391748),(599,2271830445472209030954462866440196),(618,94569275646117),(627,1585326998728319008),(628,441404446032314418),(641,170427993702425),(643,25502253115),(647,1544788004811014176),(650,1896107809348304949),(652,13208350698567593484326),(653,1582216129875072045039775274549252),(655,1612347497383510054),(665,29319919527918515347955737),(676,188022797279302),(682,46732935602201),(686,16108069098),(697,3514697),(703,62128581681225),(704,123159933780061),(711,1711563583820046443),(713,7181492321),(717,1121513418693992617),(719,8121098293),(737,6912720943),(751,1121499673590669476),(752,837768498012176421),(753,843823),(759,1387141674136051732),(765,3547457),(766,14499438098204019703812),(767,170427993702438),(768,14794631044877875544068),(769,1153058409375244457),(770,15089787958356128956422),(771,100616455241791),(772,25502244924),(773,25502064669),(774,12618473766404674437174),(776,2891897),(777,1564782),(778,3984938119419493163028),(779,8043757814362546061384),(780,770079),(782,794655),(783,901217),(784,1540287702913064982),(785,14610163604140780027908),(787,14942204997467551956996),(788,175929175679008),(789,14351918195407746891782),(790,14610172612439680614406),(792,124825206806384765433315395),(794,25502294075),(795,3252501),(797,486442642000461874),(801,3449113),(802,1612349146651181129),(804,3547417),(805,3186971),(806,1612349146919657545),(809,231453774987314),(810,495455339551465540),(812,196819762864201),(813,128654940954676),(819,180324806451208),(821,31133455732189664775536648),(823,3449129),(824,3984938122718229372978),(825,3547433),(826,3186987),(827,3219755),(836,3514711),(837,3514715),(839,13208332681418425950249),(840,3449141),(842,1585320400450560032),(846,3449143),(848,107212988154007),(850,3383639),(851,3416379),(853,3121467),(854,106663500726289),(858,60480320667690),(859,3383643),(860,3416411),(861,229254751731762),(863,14352066847730554765318),(864,3252549),(866,3088753),(870,3449161),(872,8120926267),(874,3187019),(875,3219787),(876,3318091),(880,3285329),(883,1917027),(884,3449173),(886,16108044382),(888,196819964190793),(890,3449175),(893,1544791303614152742),(894,873800593164091450),(895,229255422943323),(897,3219739),(898,7382720591),(899,136354475212895),(903,3514721),(904,131953878491194),(908,131953609990198),(912,101167351193639),(914,3449191),(915,1153058409979224233),(918,15033221215),(919,3416427),(920,3481963),(926,3481969),(928,227055728476210),(930,136355146301551),(932,873798394140835894),(936,463922444840378441),(941,1441184870067265584),(942,828761848514101396),(944,8121057340),(950,169328750534697),(951,196819494158374),(952,9187311813598091051032),(956,13135135721761327038532),(957,3984960641266122113097),(958,180333329285137),(965,1080966177231274096),(969,13893099706),(975,116560715472954),(981,131953878425658),(983,16107651130),(986,981884784526180375),(991,122605748281490),(993,1441203012076175389),(997,16108044397),(998,195720318378052),(1000,12483739742),(1002,12483723325),(1006,208919693000796),(1008,128655075156022),(1010,1540282754305286169),(1012,1396149973305188390),(1014,16107962430),(1018,927840490963058740),(1115,828761848581218452),(1116,972894630655205523),(1117,66527030820914),(1118,66527702040612),(1120,14462598659850004201478),(1122,25502294069),(1124,7584178270),(1125,66527366266918),(1126,3800470677032324612118),(1127,3383607),(1130,1541626551262151142884897198227460),(1131,14351864145614343290884),(1133,901179),(1134,14499483139698522718212),(1135,186923151433796),(1136,770107),(1137,1878051627853299732),(1139,1396149973036711961),(1143,3481959),(1147,15034171487),(1148,60480320782389),(1150,1630365194897940522),(1151,1769969080590188548),(1152,122608365813934),(1153,188029843783762),(1155,1603335349118509092),(1156,3383655),(1157,169328750534692),(1158,2433145),(1159,6912958543),(1161,1121528813937500376),(1162,1121496924677259414),(1163,1042367577930015173592267931652),(1167,770103),(1169,1121515067961417897),(1170,3416405),(1173,2924885),(1177,794679),(1181,170980635459634),(1182,1531270607113986073),(1184,3416445),(1185,3121529),(1186,8120926268),(1189,25502122043),(1192,1153058408301502617),(1193,745534),(1194,647230),(1197,2629753),(1198,3088705),(1199,3449209),(1200,1153058409979510985),(1201,3514649),(1202,1697874653382606856),(1204,3416421),(1206,3416373),(1207,193520556695584),(1208,1153058408301519029),(1209,7584145502),(1210,901175),(1212,3121493),(1213,3121461),(1216,6912983119),(1217,1121523865061089461),(1218,25502294108),(1220,2892117),(1221,2916357),(1222,1896074820777844772),(1223,15704367109),(1227,3481929),(1229,13135613054937746448420),(1231,10330505466592283009044),(1232,12987016787982040137801),(1235,230903952162845),(1237,23958749276),(1240,25502122037),(1242,1603340847884443689),(1243,25502244956),(1244,1540287703718445129),(1245,118761550553109),(1252,14315015698961427202052),(1253,1531277205324841037),(1260,436900847075950624),(1264,8121057372),(1266,202317723713616),(1268,2892119),(1270,208913383776309),(1271,414364154624098340),(1272,188026622558278),(1273,8120926261),(1275,7181492318),(1277,4058747620860099182665),(1278,59377319321622),(1281,1121515067961442473),(1283,7382769755),(1284,120409342460062),(1285,3449189),(1287,208914457829467),(1289,208914457829453),(1291,195719982325801),(1293,22951977030),(1296,208913383727133),(1297,208913719271453),(1298,119860995285076),(1299,1896048432028991524),(1300,1441205211233746969),(1304,25501851693),(1306,1153058408100192409),(1308,12544222869319833788441),(1314,6308716575),(1315,6198790602642570936341),(1318,12101424440460393652249),(1319,6369374840931900075437192479227932),(1322,414364154624098324),(1325,193520556802127),(1327,162730472669201),(1328,12544168821175697711129),(1330,7584145505),(1332,1053965465556934752),(1333,188022998605846),(1341,843855),(1355,1585320401457225760),(1356,1121500773102297254),(1361,188022797180995),(1363,3121463),(1367,14056855885013754445856),(1371,1039986902383313778744964022276),(1376,7584178238),(1382,1013430327178862740),(1383,14056842373115293614154),(1390,959370087072440473),(1391,25502122029),(1394,1724175665335251888982071854546948),(1400,67707815720607179921850504),(1402,745527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443936 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84401e8933059d 0xec04382d307ea 0x1c00a80110082 0xf626189728077) (w 0xada020c10512e9 0x1043a481050c26 0xec00e8003030a 0x760038011002a)) (q (w 0xee00e85b3022d 0x247c2f586070e91 0x1c0088003030a 0xfba020c4b9002a) (w 0x614043c30d062e 0x5400380110006 0x3ac10081e081d7 0xae410e87f481d7))) (q (q (w 0xc40018185056a 0x1c00886ad012a 0x41601d895f002a 0x9cc138835d0889) (w 0x233c47380ef0b5a 0x174c1e7417f8d4a 0x5fc0ad40eb81d6 0xbac191833d05c2)) (q (w 0xb3c07586fd04de 0x1ab404a8031020a 0x10400a80070022 0x17ec467874f0d4e) (w 0xec3a689550eb2 0x1062f481e10afa 0x78c02083c9065d 0x1ab401d895f043a)))) (q (q (q (w 0x1c0088031012a 0xc0c28087002a 0xc600a80070022 0x16ac48f843f0a39) (w 0x73418b82a70bfe 0x1d34467875511de 0x45c01883290b7a 0x254c151401d803a)) (q (w 0x440038201079e 0x743a48607002a 0x1c0088003030a 0x2a2001c1e1002a) (w 0xa4a003c9a11312 0xb044334011857a 0x9142f540159086 0x22c001401d8bce))) (q (q (w 0x22e4001c089011a 0x5f416f403186d6 0xee15e839f011e 0x120c020c97906a5) (w 0x2262e986ec810f 0xa74004408b8be2 0x22ac0038882811b 0x241c13f8424800f)) (q (w 0x23e50586e90ca6 0x220a04ac3891041 0x10ca075c88700b2 0x1fa206ec0dd02b2) (w 0x2372082c26f1276 0x218208bc5fd06b2 0x17620acc7b513fa 0x14842fb417f959e))))) (q (q (q (q (w 0x244a0c2c5cd0b96 0x7c44e41e1889a 0x71448a41ef90f2 0x67c28e41c59532) (w 0x210a108c5010d76 0x13240ce422b8a96 0x82c33e86d90102 0x130c44c419d87ba)) (q (w 0x210c32c8838848b 0x9ce188887084e3 0x9fe427840b1099 0x222c43081f91131) (w 0x21fc41e882b10e2 0xa8e208886083f3 0x20ac43080a11131 0x16a4208887f107a))) (q (q (w 0x3b416240a18b5a 0xad622d8950854f 0x41215bc05d112d 0x5c0ee4105861e) (w 0xb3e15882af0f7e 0x26e2169ca61103d 0x172a16fc37d0df6 0x1902166c5c7059a)) (q (w 0x986130848711c6 0x26c217bc0cd0081 0x1d92020c5810082 0x58e46282fb02c6) (w 0x39a0f2c26703c9 0xc12073c4e513d2 0x55e0ab822d051e 0x218a147c2c7116d)))) (q (q (q (w 0x11342e643058972 0x7da187c1150002 0x99c08a83e9017e 0xb1c160833f0732) (w 0x7de00087cb061e 0x7dc01482a90229 0x5ea08ac0010aba 0x39443380150386)) (q (w 0x111c3f2851d00ba 0x12e43b286f50e4a 0x111c0b4820482f7 0x5a650586f505b6) (w 0x5a455b831b0c55 0x204c3ef84b900ba 0x288c1fe81698f4a 0x7de1be81e302f6))) (q (q (w 0x12e439289a702d1 0x2a6407c8a0882d3 0x14740e181c5122a 0x3c43381d902d2) (w 0x13c417817b1266 0x40f182c702a6 0x15c408a85230dce 0xb5c1be857d0af6)) (q (w 0x5a622a818a81f3 0x3e432d81f7105e 0x42b8857b0afa 0xb5c08a85230dce) (w 0x5ee291891281f3 0x62e000844d022a 0x4520e2ca691141 0x24cc00a4115831a)))))) (q (q (q (q (q (w 0x560f181150ae2 0x400a845101f1 0x4562288184802b 0x61610e82fb144d) (w 0x174c3e5418d836e 0xcf20ecc2fb07d6 0x1a9c35982e102b6 0x1a6c34e857b0afa)) (q (w 0x21a401f826f0bd2 0xc4445588170fc6 0x7c43c403f90f2 0x4ce099800082b7) (w 0x11744c1815b113a 0x21e401088570592 0x84103803e8043 0x8643c82eb01fe))) (q (q (w 0x254401fc4c30115 0x11744c18133113a 0x22920adc0210586 0x4cc44e815b015e) (w 0x2be161845d1306 0x11b409c834911a9 0x6dc0ec413388de 0x8442280af10ae)) (q (w 0x56e133818c815f 0x25d40c6c5d30851 0x8605788690042 0x82057c3d503cd) (w 0x174444e402186be 0x79e22a85cc83b3 0x21e4188895303b1 0x10a432a41d98ba6)))) (q (q (q (w 0x221c45581d90f96 0x7ba0ecc02106a2 0xaa444e84c30116 0x22e0ec8a350bee) (w 0xc207ec05101f9 0x6406b8439079a 0x1d2018c455002e 0x6fc001836901ba)) (q (w 0x11540528add051e 0x3f401880df0592 0x37c21a80210116 0xdb44a9403188aa) (w 0x22c1cb886880eb 0x2fc23d803110ae 0x35e22a842f086a 0x49203ac08b00e9))) (q (q (w 0x1f8c3d48acd017e 0xb2c42240dd902e 0x17dc05785cf039a 0xdb440b87e30f52) (w 0x215c03a889d01ba 0x22c43488ab0062 0x282c10e40af88aa 0xdb405784f7044a)) (q (w 0x215c06b8075113a 0x1f8c3d4808b0062 0x2272018c8ab102e 0x1d6018800112a6) (w 0xac407284c30891 0x21a41618075061a 0x1d9434e86f5063a 0x205c3f187a91362))))) (q (q (q (q (w 0x121420580211156 0xc4000889d1126 0x25c401f85f680eb 0x2274188836d10f2) (w 0x1d442b80310002 0xc4000889d12a6 0x116c1fb88a4807f 0x224c000889d007e)) (q (w 0x22ac01088870062 0xc6204816e8043 0x110c4dc80ef104d 0x224a01fc1310c1a) (w 0x20c4434831704ee 0x1f8c40b802110ae 0x8441840758f52 0x179c47087108117))) (q (q (w 0x22745328898815f 0x37623e816681af 0x4d200bc01701f5 0x35400140198032) (w 0xe06d800281ab 0x98206dc41b03ad 0x8c09940ef8196 0x49627b82de81f7)) (q (w 0x4c605186ab02e1 0x142c28481b1022d 0x16b4104411791fe 0x12fc0c341338b52) (w 0x15bc18c85e8826b 0x446118811082cf 0x12c403841018202 0xf0c2ec407190e2)))) (q (q (q (w 0x1d3c4a08497015a 0x240c0e040ad8b6e 0xffc3708650830f 0x37426f812907a6) (w 0x2ac09c818710e6 0x21b4261846f08da 0x107c1a8836106c6 0x1bd435b870f06a6)) (q (w 0x1d943af87690dd2 0x21bc242840b0b0e 0x4a403f83aa81bb 0x102c237846d000a) (w 0x1c2c4878264800b 0x192c36a80050d72 0x26dc3058adf1392 0x1fec4e5835b01ba))) (q (q (w 0x106c1c385870f1a 0x21cc23f841f06a6 0x88c25740058816 0x17742ec83b907a6) (w 0x1d944d3846d09be 0x249437486b70e16 0x1fec43a80050dca 0x21cc23f85870f1a)) (q (w 0x46c26b840b070e 0x16205847d083e 0x1fe1f282390c55 0x3760d881330539) (w 0x130c08dc4850ea1 0x457a88708267 0xb0c1a380ae830f 0x4cc436818710b6))))))) (q (q (q (q (q (q (w 0x443788710986 0xbdc42441c190ea 0x17c44b884850fba 0x75e41284570f56) (w 0x21bc0eb813310d9 0x704000887510e2 0x2ba099c18710b6 0x138438686e9000a)) (q (w 0x21cc23e84b50322 0x21c40e088250266 0xa32002c86f0002 0x1a4418986b701f6) (w 0x155c2d6826d04d6 0x10044f787650ebe 0x21242f087d50fba 0x21cc23f87fb0f92))) (q (q (w 0xb041f640af83c6 0x17444384133906e 0xc6446088dd0916 0x8744d88a7b08c2) (w 0x152c48b88770eca 0x10040d0886d0aae 0x178441288370a42 0x28d41de85c71092)) (q (w 0x1e343fd87c912e2 0x118400e851a830f 0x12e43b28a2314f6 0xc4c4dd828c8383) (w 0x10042ab81c10d22 0x1f2442485e10faa 0x6840f1878d0ff6 0x24c48082ce83af)))) (q (q (q (w 0x54c15e89830176 0x61c2f8887303ae 0x78c3d78875000a 0x17439081248127) (w 0x2bc15e811510da 0x68404988710822 0x61c2f888730972 0x4cc3d78875000a)) (q (w 0x1443a81870be2 0x118431540938f5e 0x3c057c4b9156e 0xb0419040bb8eca) (w 0x245441b88490a46 0x39407681c3058a 0x111c551876f0166 0x2ec37a87250882))) (q (q (w 0xdf430f89810afa 0x2094436804f0972 0x113422a845110e6 0x1e343fd87c90126) (w 0x24e3d78875000a 0x111c3b780b3054d 0x2ce37a87250882 0x3b625c80930fa1)) (q (w 0xaac3e8895300e1 0x21cc2f880050126 0x83a038c7af01da 0x21c415483510ba2) (w 0x1ca44b486890056 0x21b41be868f0e46 0x14049885b09ee 0x21cc41b807110ea))))) (q (q (q (q (w 0x40c424407181da 0x44c2e78825058e 0x11342f880710a46 0x1fec3e480ed10e6) (w 0x216c3d780050f1a 0x30446a40058126 0x25a44b68a170192 0x13dc4b482db023a)) (q (w 0x12cc287806a80e3 0x146a049c47f00d7 0x7441ca86290632 0x5e0be801681db) (w 0xabc48a817d0d41 0x3340204115857a 0x47617d84308083 0xc92099c4c90c31))) (q (q (w 0x4043a7417d8af6 0x23bc04187590bf6 0x12d445341018eaa 0x257c2db85eb113e) (w 0x152c41741878eca 0x3842f88af083af 0x38606f8455146a 0x22420ecc54b1109)) (q (w 0x121403341ef8a96 0x19e000826303f6 0x22a2085c4cd0215 0x152c2ac88130222) (w 0x81e2a588a283ef 0x156410242098972 0x11a400242058a96 0x88e2a588a8841f)))) (q (q (q (w 0x104423f812f0881 0x4bc2ea8262825f 0x9962ea847484c3 0x2882137c13b0b75) (w 0x263c0fb42778916 0x7de37382230432 0xa1c0d981471361 0x2a8c2d68415050a)) (q (w 0xbec4c7855705be 0x1a24391896d1282 0xcc13d83c10e52 0x1b9c28e872b0ce6) (w 0xce115822306fa 0x6ce3e585f10411 0x14743958673063d 0x8ac111837d0dce))) (q (q (w 0x7bc1b08778851f 0x6cc14781d7146a 0x147439189690066 0x9ec111837d0dce) (w 0x1b9c03381ee8067 0x16b44dc40678456 0x2ec34886f5050a 0x17c40d982071302)) (q (w 0x6dc4098067146a 0xbec4c787cb0a96 0x88c01981cb006e 0x70410340678456) (w 0xfc42b285a30be2 0x7d41c9864504a6 0x1c433686cb0e46 0x15640db8813122e)))))) (q (q (q (q (q (w 0x155c3e585430a96 0x88c1be86e7131e 0x19c0eb804305f6 0x8ac0198037038e) (w 0x17c41de40338446 0x98a033c0330f96 0xea410480f9025e 0xe1c2a58067040e)) (q (w 0xce019822306fa 0x19e24287510445 0x131410281cb0cd5 0x6a407780670982) (w 0x40fd814f04c6 0x8ac226804303de 0xad41de897103ae 0x1b9c2ab87cb0be2))) (q (q (w 0xacc15e822306fa 0x10c33340678066 0x2bc11586cd0166 0x187c4c0857d002a) (w 0x27dc3ef88130ab2 0x263c000815303ae 0xcc159822306fa 0x5603382070972)) (q (w 0x7bc07080f500a1 0x1bcc0c8818103ae 0x1044017847f0126 0x19c103801504c6) (w 0x1f2c01982b3057a 0x88c1be83870dce 0x541b78952802b 0x113401485c6805f)))) (q (q (q (w 0x17ac10381b30552 0xdbc00085431266 0x543f0802f04c6 0xa601482a8802b) (w 0x1772017c45f0bb9 0xb1408882ff0202 0x14740be84610ab2 0x265c47781410432)) (q (w 0x10543a787551282 0x161c2d9837d0826 0x88c373898f0f96 0xe6a019c0150776) (w 0x90c28b40678636 0xd5431840718a3a 0x2c436b85fd075a 0x11843108a1b1182))) (q (q (w 0x50410880710476 0x29ec4cb88ef0d4a 0x1d3c3aa874d1176 0x155c2d9837d06ca) (w 0xeec11186e7131e 0x48200ac033002a 0xe9c1a680d501ee 0x6f420184590542)) (q (w 0x9e410240338096 0x25042ab80a70c3a 0x88c2d985e30e9e 0x9bc18882648127) (w 0xbfc2ee848b04c6 0x2be2d9874f1282 0x17a41a085650391 0xd9c0fb831b02be))))) (q (q (q (q (w 0x88c3738543015e 0x17ec3aa88ef0e9e 0x81c20185b30eb2 0x540ec87cb0126) (w 0x4cc1ab81f68127 0x24c022836704c6 0x1d3c3aa894111de 0x16c411186e70b66)) (q (w 0xd0c12985a28127 0x173c0fe8090815f 0x148420184570b4e 0xacc03187e08123) (w 0x24410380411266 0x7643e585210a86 0x413180ff002a 0x18e04983bb0836))) (q (q (w 0x1f8438582bd0301 0x64449982b309c2 0x18c2f882070082 0x121437387cb0986) (w 0x106c00082630816 0x2582020c0930776 0x1f2c00a81d908a2 0x982031c0930776)) (q (w 0x1340d983a506e6 0x11a400282b301fe 0x166c29084511306 0x17c410389330fc2) (w 0x76402081ef00c6 0x24c1dd87cb002a 0x32423080ec8163 0x1c944a085fb06ce)))) (q (q (q (w 0x1c2c38981b70d22 0x13943ef88130e1a 0xacc05883f113ee 0x1f842cd89830456) (w 0x263c2ab81b31266 0x88c22885210dce 0x81c0c8801503b2 0x1040f780630be2)) (q (w 0x10604983bb0f96 0x11743e585210019 0x1040eb801503b2 0x8aa006c0930776) (w 0x34159815b06be 0x540ec898f062e 0x75c2a588130fbe 0x3604983bb0082))) (q (q (w 0x75c006834b0fc1 0x76404983bb0082 0x2102006c7cb002a 0x1d94392840104e2) (w 0x214200ac00d03a2 0x38400a865b0c3e 0xd1c2f8852300a2 0x11541618a350b9a)) (q (w 0x20d42008846802b 0x115400680f101fa 0x164c4314041802a 0x219c43280410be2) (w 0x10043b84041802a 0x3fc16582c9106a 0x3400a8041068e 0x148422885cc802b)))))))) (q (q (q (q (q (q (q (w 0x21942c988668083 0xdf405e825c80a3 0x211c432885d10ce 0x10641a80410802) (w 0x18e2f8844d0b9d 0x148c031805110c5 0xf2a020c00d0082 0x235c08b834905de)) (q (w 0x1a0434182370cea 0x6c451480850686 0x1cc42fd85090182 0x1dac5058691131a) (w 0x1840e887650ece 0x14617d84f90322 0x211c02881e110c5 0x340f18523058e))) (q (q (w 0x1e243fb88670b0e 0x10400a88230f8a 0xdcc1fa885c8083 0x1462b8823b0c9a) (w 0x8040d6823d0339 0x142429c83a113ee 0x1c8c4b4872f0532 0x15c40d088db00a2)) (q (w 0x219427c87c50fee 0x2192026c835009a 0x10402688630b26 0x1064338015001a) (w 0x1f32026c1cd0209 0xd842a588df1256 0x186127822680a3 0x215a058c5d31135)))) (q (q (q (w 0x22e44e808b1472 0x1c12059c3d110d1 0x2f6099862b0d7e 0x32605f82e90021) (w 0x56a06ac3610f99 0x203c3d088650612 0xaf412640e18fb6 0x113401485cc81db)) (q (w 0x1d942d6833081df 0x33417d89b114aa 0x3de0d3854881eb 0x1207cc5f101a5) (w 0x2fc00841018ba6 0x10c40648352820b 0x2ce05988308193 0x45e44e84b51149))) (q (q (w 0x12d4090c0591131 0x23fa08bc119022e 0x4be25684250156 0x4bc1db835b0755) (w 0x15b40b288c10dae 0x1ba42f385eb003a 0x11bc2a885d90eca 0x402c8244825f)) (q (w 0x155c4d581b48283 0x504261889c82a7 0x70c19341418002 0x2384044800482b7) (w 0x5dc12b40898282 0x16cc362859082ef 0x1dd427d808c82fb 0x23613486bb0f62))))) (q (q (q (q (w 0x19e409581a303b5 0x14c353808d0c9e 0x2504051807900ee 0xa2a046c2690d76) (w 0x1aec04680c70a0a 0x12144a080a312da 0x27b4204826905e2 0x1744049408d9282)) (q (w 0x28a049c9410146 0x104435d41a38a0a 0x25b4134890b0346 0x24e4a08093100e) (w 0x201a0bec55102f9 0x1744a9880b07d2 0x68c05f82868347 0x25b417882690622))) (q (q (w 0x23440180931036 0x1db45238406811b 0x9a4143890b04f6 0x8540b8409385e2) (w 0x69e4b6890a8347 0x4ac03e81650345 0x9a430482e5016e 0x19f430086510d4e)) (q (w 0xf1404680250c4e 0x28c11082f10bba 0x1aec23581a71282 0x7b40cd813d0a0a) (w 0x1a9c134831102e2 0x28c17885dd034e 0x17440c5407d9282 0x16d44ae8198811b)))) (q (q (q (w 0xb743be40a385d2 0x5f205bc7ff06c2 0x1faa095c09d013e 0x1fda09ec5b712ca) (w 0x19bc1e04171862e 0x9ec17d81990d66 0xd1c0f8417d83c6 0x39405f81070fd6)) (q (w 0x1fdc15e8915052a 0x7cc0d481c3039a 0x27404c809b14be 0x1ec02980570482) (w 0x1fcc03b807900aa 0x1acc366866f0c86 0x53400c410782fa 0x2e412582e70baa))) (q (q (w 0x10f40d281dd0076 0x5c42ef80111532 0xba4175830d0ff6 0x78c0838199065a) (w 0x66200cc17d0fe6 0x164120403b85f6 0x15403d805300ae 0x205c05cc07700f2)) (q (w 0x2fc09e40198032 0x26c14882970576 0x7343fb8a5f0352 0x26400c881b03e6) (w 0x14c02b8241013a 0x1dc03c805500f6 0x206c0be87f30146 0x6440d890d0032)))))) (q (q (q (q (q (w 0x12e430884e48033 0x2940df84a6813b 0x2dc40140a581be 0x41e0958816816f) (w 0xce00c87ef0066 0x1fbc0198525020d 0x1fbc05280b70032 0x27c04e40338032)) (q (w 0xa4a04ec80b0136 0x258c08780bf0146 0x26404d85bd0eae 0x1fac00c87ef0572) (w 0x28c019809c8147 0xce00c87ef0572 0x16dc3ac85fb0075 0xcb2019c0330fe6))) (q (q (w 0xcc3fb831712b6 0xee02c88168067 0x14c02b803d0481 0x1dc03c805500f6) (w 0x148c0f3409d902e 0x1fbc16580b9102e 0x28e019881b0032 0x12c15681230a91)) (q (w 0x1ba437a852708ba 0x8bc035870d0ffe 0x643f7809b013e 0x1ec02980570482) (w 0x121403b807900aa 0x440384c31006 0xcc40d87eb0146 0x202c089803a8097)))) (q (q (q (w 0x643f787eb0096 0x15c12080331036 0x1e402a807b00a6 0x148c04e404b80ee) (w 0xcc40d80190fde 0x2e44898816813b 0x276019881b013a 0xec01989131035)) (q (w 0x200c08d87fe8077 0x130c04e844d08ae 0x15c12080331036 0x1e402a807b00a6) (w 0x4143f9409d80ee 0x177451c80db05d2 0x25043ff859b1006 0x1c34385806b0dd2))) (q (q (w 0x39c23f84e30fee 0x104404e880b0972 0x1fbc04d809f08ca 0x904019881b0032) (w 0x15403d805300ae 0x1ae025807700f2 0x24cc3fb859b042d 0x12e41da870d0d9a)) (q (w 0x400c87ef1016 0xcc40d806b100e 0x1b4c324810e813b 0x26c04f837d071e) (w 0x14c02b82410132 0x1dc03c805500f6 0xd441f480bf0096 0x206c000809d0552))))) (q (q (q (q (w 0x12e03588070066 0x12c3ff85270075 0x201c000809d089a 0xcc40d824100d6) (w 0x1e403d80190fde 0x154029805700ee 0xe427b88cc8033 0xce2088037006a)) (q (w 0x16c4022803b8fa6 0x1f5c25c8446808b 0xcc3e982250552 0x25a434482350f9e) (w 0x13dc3b787230e52 0xd401c80450fce 0xe42234033806e 0xd63eb84b9006a))) (q (q (w 0x23bc28f85d10fbd 0xdc01c80350dee 0x1160f08000806b 0xd402280590fc5) (w 0xe446540338066 0xec01987e7006e 0xd6392876e8067 0x3ba019c0330fb5)) (q (w 0x634086403785da 0x1adc464812e8073 0x15440bf85d90ebe 0x6401984850816) (w 0x2a640ef80168077 0x3844204017922a 0x79442e404590a6 0xcc42587911072)))) (q (q (q (w 0x1da4093404b8032 0x5fc23685590d16 0x12141bf81530756 0x6401984f70986) (w 0x3dc14086f280a7 0x1b6c02983710a92 0x27dc00e81330c0a 0x29ec26184850bd6)) (q (w 0x2722029c0190066 0x6446e40558032 0x1ae00c862280af 0x20203bc0190c4d) (w 0x18aa03cc0330032 0x18b203dc0190066 0x2302040c0330032 0x235a04cc0330032))) (q (q (w 0xcc004409b8066 0x27600c849a8013 0x8fa04fc01906b9 0xcc1bc40a38066) (w 0x64019821c814b 0x6401982d0816f 0xcc00c81268173 0xcc00c838081b7)) (q (w 0x6401982f281c3 0x3de00c81ce81cf 0x40e00c80330205 0x41600c803304f9) (w 0x41e01980190295 0x46e019801915c9 0x1a6019801900d1 0x48e019801904e9))))))) (q (q (q (q (q (q (w 0x49e01980190339 0x4ae00c80330309 0x3ee019801901f5 0x44600c80330221) (w 0x2ee00c80330175 0x1fe00c803300fd 0x6601980190179 0x1a241bd8af51055)) (q (w 0x2841be868f0e52 0xb1c031403389ee 0x1ec02a40638a46 0x15544a9884e8143) (w 0x26c02a40bd862e 0x4be208884e8137 0x15209ec933112d 0x17620a5c00f0c16))) (q (q (w 0x52404e414d801a 0x17c44b84171843e 0x1fc02a417d889a 0x20414181d282ff) (w 0x2e406d85c2830b 0x1ea0ccc6e90eca 0x109c06580550bc6 0x4d41c486950332)) (q (w 0x13dc171819106c2 0x1ea065c4630ab2 0x36c30e85e90afa 0x1c944a083670296) (w 0x1564065870d0e16 0x225c27b846305c6 0x227439385f11132 0x3d442787990afe)))) (q (q (q (w 0x60438583888197 0x7ec44b82c709ee 0x248c22b88f70836 0x3d442780cb10fe) (w 0x48444e40cb9132 0x32c415811301eb 0x48420d81548243 0x4d41af887e826b)) (q (w 0xd1a09ac0cb1056 0x2274065882b0596 0x23dc3a840cb826a 0x226409080cb10fe) (w 0x486532889c8197 0x1c94008815b0edd 0x2184002870d05d2 0xdf447084e113b2))) (q (q (w 0x226441581911266 0x18c0f3889711ee 0x21fc16380f50a46 0x46065888b0766) (w 0x16c443f86171405 0x20ac0c883e280c7 0x26c43b4870f02d2 0x3d429185f1112e)) (q (w 0x4442780cb1116 0x2184226813c826b 0x4d429183bd0b8e 0x48409ec0cb1116) (w 0x95403241219132 0x15ac16086f110c2 0x48444b844d0b96 0x20ac09e889d1132))))) (q (q (q (q (w 0x4d40cb83af10fe 0x32c4458011109e 0x140c1be80f68023 0x2184427889904ce) (w 0x172c43f82c1058e 0x1962268799032e 0x225c03285f101e9 0x70c01a80ba80cb)) (q (w 0xabc1be8981006b 0xb04186831900c6 0x23dc081886100ba 0x2ee03284d70f32) (w 0x2262065c38300c9 0x35c03240bb8176 0x4542be803481af 0x23dc001861f1302))) (q (q (w 0x1e6406b8523037a 0x18c065837d09ae 0x3fc1d9804f058e 0x226403280bb109e) (w 0x13644f889148007 0x15cc3b7838d0386 0x1c5438e89090d4a 0x6a421b83510a1a)) (q (w 0x13dc1be8003023e 0x18c008847b1132 0x19405d884f058e 0x148c10140038196) (w 0xc41581691132 0x156437480e08007 0xd8430a893d14f6 0x33427b84970f32)))) (q (q (q (w 0x17c42918603109e 0x16444e81131056 0x222c20480110b02 0xb040ac40358006) (w 0x115c04885cf0a86 0x213c089803510fe 0x22742f885230c06 0xc008858100b2)) (q (w 0x174c13940039132 0x164c02e889b0023 0x106c04440359132 0x1762b68098809f) (w 0x2c42b880ed0689 0x98c20040639132 0x20f4031884f0ba6 0x125405040638006))) (q (q (w 0x3cc25e84bf0926 0x2264019887e80cb 0x225c001883d01f2 0x572019c861006a) (w 0x53a044c55104b2 0xaf42f8817d056a 0x244044889c8123 0xd444b8003107a)) (q (w 0x60a048c06304e6 0x158c2a885410852 0x2ee001883d113a 0x18405d85f1002d) (w 0x135400d89150762 0x25c0ab822d0eba 0xc1c18582bd0122 0x1401a88970006)))))) (q (q (q (q (q (w 0x5e031879305d2 0x24454c822d09a9 0x18c0018307002e 0xad4019401785d2) (w 0xc1c044889d0be2 0x9cc1748035112e 0xc41e801700c6 0x9cc1758088802f)) (q (w 0x18c0028003107a 0xaf40fd805a8037 0x5c031841b03f2 0xad400180f910fe) (w 0xd444b88990be2 0xca00bc01b113a 0xad400b888b02fa 0x225c00d889d0be2))) (q (q (w 0x9a40954017806a 0x9cc00b884f036e 0x14001883d0f32 0x18a43b0400380c6) (w 0x1dc342401785fa 0xc44100872c8037 0xa7a019c5d5000a 0x26a019c0330ba2)) (q (w 0x23da02dc0c7019e 0x19dc04c40338066 0x18e22e80c280c3 0x2461ec807b05b1) (w 0x25e099801d0131 0x237c210835b0245 0x20e204dc6f3124a 0x1e7402940bb85a6)))) (q (q (q (w 0x106c00080030672 0x174c10740539142 0x31e2e9814c8187 0x123c06340cb9282) (w 0x24427140c780a6 0x2d4094805f026e 0x13dc04c86530e06 0x11bc18483df02ca)) (q (w 0x179c2f5801d08da 0x1d7c3b486b70e1e 0x123c00280c70eca 0xc25a840b070e) (w 0x13c2c3841b0002 0xc25a88e100a6 0x13e029841b0002 0x138202fc12d10b9))) (q (q (w 0x1ba4385876507b6 0x12d402f80a9124a 0xe8c01a405f891e 0xd6027805300be) (w 0x4a2027c0a905ad 0x1a02fc0ab0272 0x1e24780eb0ea2 0x10f4072809b14d5)) (q (w 0xd424787ed061a 0x40fd80030066 0x402048c0530836 0xf4034409b82e6) (w 0x5bc0458a390216 0x1d943af86e90dea 0x1bb41c3801d0136 0xc14d833f000e))))) (q (q (q (q (w 0x24420d800103f6 0x1e01a80530066 0x20ba01ec41b0001 0x1484031882d13ee) (w 0x179c2e986e9009e 0x1c4d885330eca 0x12d447080050816 0x14c247803d0006)) (q (w 0xd2c410404f806a 0x1c3c05483891096 0x18e3b287690dd2 0x12d4503857b012d) (w 0x182c114800f00ae 0x13c3c2885300c6 0x12d40038035091e 0x1e029803d0006))) (q (q (w 0xe240ea80ab01a1 0x1adc387842108de 0x1d943af87690dd2 0x123c06540358816) (w 0x10c431b8034809f 0x138452d83330102 0x74099804f0e16 0x9ec25a848f0bd6)) (q (w 0x12d44708005000e 0x1e029803d0006 0x109201ac2671069 0xea027c0270046) (w 0x1d94374804f0986 0xee242840b130a 0x3e42ea80390005 0x4001404f800e)))) (q (q (q (w 0x1447084c300a7 0x13e20d804f00c7 0x121408e83850ec9 0x1a457a882280d3) (w 0x208405e884680d3 0xb32034c46500d2 0x1a4029408b8be2 0xd433840538836)) (q (w 0x1b9c1c880030802 0x106c2f880f10002 0x14c22d800d009e 0x10a40bb4035800e) (w 0x196c4ba4035806a 0xa01ac035108e 0x402034c0690ba2 0x5d4419827f009a))) (q (q (w 0x116c078800110a6 0xd420d85f100a6 0x13619f8007108e 0x14e20d81410fa1) (w 0x14c2ea803b0005 0x23a01dc41b00ea 0x1774025876506c2 0x13dc205848505f6)) (q (w 0x3c400080450006 0x134027841b08b6 0x1a4003803b0be2 0x12142bf4035806a) (w 0x84000800301d6 0x106c00381df0be2 0x40201dc035009e 0x1ba43b2804593da))))))))) (q (q (q (q (q (q (q (w 0x3340438353001a 0xc1ce833f090a 0x12e01d841b0002 0x212a026c41b0125) (w 0x282c348804d01aa 0x3403685070eca 0x106c2ea80050ba2 0x17c41de803b009e)) (q (w 0x1360258035000e 0x1b7c02b82f50201 0x10c41df8559062a 0x1d94526814d0906) (w 0x107c37586e9132e 0x208441983610086 0x13c26b87851096 0x17c41de85870076))) (q (q (w 0x102c0258035000e 0x10e0268003090a 0xc24280450299 0x14e0db899a808b) (w 0x6dc0298375104d 0x282c37486910176 0xec02780450eca 0xd400385f1077a)) (q (w 0xc242840b0096 0x22a2003c043009a 0x341c8877b00a2 0xee00f8004806b) (w 0x102c02780350ba6 0x106c0008003090a 0x24944a080c8806b 0xf40014043800e)))) (q (q (q (w 0x1bca022c953007b 0x39401e82470086 0xaf4022830d0562 0x21f2003c007006a) (w 0x1bd400580f90056 0x444589b10eca 0x1ea015c007111e 0x68402a8133121e)) (q (w 0x223c3ca883b0bc6 0x222c01584890916 0x61201ac0070002 0x27ec2748243033e) (w 0x118453d837d024a 0x115c43e81fb144a 0x17c427b829b0092 0x119c48f403d83c6))) (q (q (w 0xd401e885f01ce 0x222c3ca800b09ee 0xac003888f0002 0xc214810c8003) (w 0xef4045400b8316 0x9ec00585f10226 0x1d9428a8001089a 0x9c2015c00d03a2)) (q (w 0x16417c4035936a 0x1c94505803501f2 0xac00681d10eca 0xac0bd800a8057) (w 0xa000c001089a 0x42e88101003e 0x295413681288003 0x1c0c052846f00be))))) (q (q (q (q (w 0x7417d80970102 0x1d7c35b85eb0636 0xbfc3e1400b9362 0xd629181688057) (w 0x217c01ec5d10081 0x3ec1464043800e 0x9b434883130d6e 0x1d943af85ad04d6)) (q (w 0x6bc23f825f13de 0x15642ab804310c2 0xd441a81b707d6 0xbec2e385f110c6) (w 0x11540f382c9108e 0x2a01ac00710be 0x11b42f3813907be 0xa342d6826b08de))) (q (q (w 0xb617d89ef005a 0x23842f385770015 0x26c44bd802c8017 0x171c01a85f6805b) (w 0x58c434403588aa 0x171c01a85f10087 0x20d4164884708aa 0x1c42f40358596)) (q (w 0x25440008846808b 0x54061804508aa 0x25441d783870a5a 0x12602284550b8e) (w 0x12442e85210085 0x25442e38835108e 0x10e0228455075e 0x11422a80350b99)))) (q (q (q (w 0x21a42f880c2806b 0x10c20081630fc2 0x218a021c83504f6 0x21a4432800114ca) (w 0x10e01a80430a46 0x10d423d83510959 0x21a443284f70872 0x37c01a84550a46)) (q (w 0x14841cc4049808a 0xd4022804901fa 0xd40218846806b 0x27642ea83f2806b) (w 0xd441181910546 0x97a021c4d70066 0x1bd44a0803f0766 0xc14270870d0e16))) (q (q (w 0x64402184d7008a 0x21a201fc0351046 0x11fc0018a65007a 0xf6432803f008a) (w 0x218c226817b0731 0x238201ec045007a 0x6842f1810100ca 0xd4411878910c6)) (q (w 0x1c64020803d106a 0x41a01fc04510ca 0x58450585fb05b6 0xbc2bd87650ed6) (w 0x238446d83f31296 0x6842e9885b0556 0x13dc01a88230f12 0x114020803d106a)))))) (q (q (q (q (q (w 0x1c642f880d310ba 0x282017c03f10ca 0x12242458a7b08c2 0x178c0d0878910c2) (w 0x2194017803d106a 0x219438c80410ba2 0x1c40c2402f808a 0x225201ac4f70ede)) (q (w 0x2b4050403d93e6 0xfe2db874d02de 0x227a020c68104b5 0x442021c0030b6e) (w 0x10a022c4f706ce 0x9240b840439286 0x226c0a682990c12 0x1d3c4a089690f32))) (q (q (w 0x126001889f0b6a 0x13dc02482eb0329 0x4ea025c4d71132 0x15642ab809d0022) (w 0x12402585db128a 0x13dc2da874f1282 0x227c44c84d70f32 0x118408840118006)) (q (w 0x182c00780311132 0x1d543a6894111de 0x443cc85b70e9e 0xadc008c003113e) (w 0xbec02186088093 0x12e13680088087 0x13618882a511c1 0x293a027c3110091)))) (q (q (q (w 0xcdc38180570426 0x2c2028c3110146 0xaec02788710b1e 0x16d43a7894112d2) (w 0x122029c003113e 0x284a024c05304aa 0x8e4029c0b909ce 0xbf438785fb0682)) (q (w 0xafc0c387570eb2 0xc44f87990b6e 0x17a400888970322 0x166024882b0bd6) (w 0x14c4d38a9700a9 0x17ec4b7801700f6 0x1d644af89410e1e 0xc642db874f0eae))) (q (q (w 0x227c3cc861d00b2 0x12441581910006 0x213a001c011112e 0x652001c0030086) (w 0xe001889b009e 0xa32008c00510f5 0x179a00bc023004a 0x17540038a2505aa)) (q (w 0x4bc00940078ba6 0x3e4429865b1096 0x1b9c000803902fa 0x62e980070006) (w 0x283c2ed82fb10a1 0x207c0a8800a8027 0x11fc0db81b11086 0x11fc17d8017005a))))) (q (q (q (q (w 0x2e35b847f012a 0x71200bc6f5048d 0x1a4438785e70016 0x4c3b2875f0ed2) (w 0x3421e82b10582 0x39400b400b8066 0x11fc2ec800b0eca 0x179c2f581c5061a)) (q (w 0x2e019800d0006 0x1da438789f700e5 0x944001847f136e 0x3437f870b08fe) (w 0x5400540138006 0x4003829b0ba6 0x28d42e980128017 0x2c08b81190bee))) (q (q (w 0x62ea80070002 0x82a003c5d50005 0x2bd4017400b80c2 0x62ea80030002) (w 0x4e41983110111 0x207c1e88aa70c69 0x50c02840158112 0xcf42308953078a)) (q (w 0x1acc28382330eb6 0x1a6c34e89410d4e 0x1ea401782ab0166 0x5e000800505d6) (w 0xea016c5d10005 0xdc00140398002 0x5c3c582bd0072 0xba00bc0010042)))) (q (q (q (w 0x4c4c182c9002a 0x1574074802901de 0x2b3405f85d1001a 0x5c1758311089a) (w 0xa009c001000a 0x140098015803e 0x5400240138002 0x4e009808d0002)) (q (w 0x12c406284c30005 0x4c2f885c711c2 0xe0008005089a 0xe001800100c5) (w 0x1418880330bd5 0x22c2000c0030002 0x422001c0010d6a 0x7403d40058002))) (q (q (w 0x232c43a40138c3a 0x5e00088ac802b 0x225200fc00110b1 0x42fa40218002) (w 0xbe00088b28053 0x1eb2019c0011161 0x445340378002 0xee00080e28073)) (q (w 0xf1a021c0010775 0x438340498002 0xf6000803c809f 0x46a000c0010e89) (w 0x8c02d4051804e 0x5600a801080a7 0x11e27f80470a31 0x1660c781890141))))))) (q (q (q (q (q (q (w 0x62005c23d0015 0x12545574019803a 0x15bc02e405b9446 0x18623f802c80bb) (w 0x5aa005c00b11f9 0x9ac02540638986 0xf5c0b6800a8097 0x2e4648ac10ad2)) (q (w 0xcf200cc4c30031 0x1432032c3410436 0x1a6136805101b2 0x8c01282890f09) (w 0x10244264023804e 0x12617d8048804f 0x41403e83e71121 0xbec3b0406d8e9e))) (q (q (w 0x1a94085803e80e3 0x5e201fc5b70e9a 0x42c08885590376 0x250447786a5028a) (w 0x1d3c3aa874d124a 0x1e1401385b314f6 0xc4070402790a6 0x25044c583fd015a)) (q (w 0x1d3c3a6895f12d2 0x16ca013c0270b6a 0x21343ca84d700da 0x1bc0344031804e) (w 0x250406e86bb07fa 0x12034c969124a 0x7c13480110ba6 0x38424c833080db)))) (q (q (q (w 0xd6c1b1805100a6 0x9b4135803700da 0x16b4034872306ce 0x14600b84f7003e) (w 0x14e18081b907d5 0x7c02880698ab2 0x12640678a5480a3 0x6d406d406d8606)) (q (w 0x1c543af80b706ce 0x1aec3a086530e46 0x125c0a9406f89ee 0xd9c34880e080e7) (w 0x3740d88723050a 0x103c206806b0012 0x1b401b803b00de 0x1a427b8073003e))) (q (q (w 0x8400b8051003e 0xf2010c0310013 0x2234426804900c2 0x2600480270042) (w 0x26402e83d913c9 0x18a010c16700ce 0x9e006802d0ba6 0x1044261816f012d)) (q (w 0x3c3c2848900ae 0x176c3ea80070292 0x25043a6802713c2 0x32007c5b50e9e) (w 0x16b42394027805a 0x6dc2f7828500be 0x4a420884728063 0xc404281930182))))) (q (q (q (q (w 0x26426385e707be 0x26c4099831908fe 0x195c32582fb016e 0x1dc02b80550d0a) (w 0x1f42fd82770046 0x25a44a0896d0d72 0x16d43a7875912be 0x1c400785570ab2)) (q (w 0x9c0384023801e 0x3a011c023001e 0x142a007c0230b3e 0x8e2ac85db043e) (w 0xbfc34281ff1289 0xd9c041804500f2 0x6c032402789ee 0x9c0af831b0276))) (q (q (w 0x250401187590bf6 0x1d3c11884f712d2 0x16d43aa88ef0106 0x8a451180568037) (w 0x17ec057402787fa 0x9c02d876b07e2 0x16404c856500aa 0x29c09f85e70026)) (q (w 0x155c2ac85430c3a 0xc609389f6804f 0x18ea01ec5d30065 0x16402584150926) (w 0xd41a1837f013e 0x6c412d87250bf6 0x1a043b2876b0372 0x20420081d107d6)))) (q (q (q (w 0x247c00e80270026 0x13dc2c380a70c3a 0x7c01b804f002e 0xa4007803b0072) (w 0x179c0c680108027 0x3c009804f11c2 0x6dc0dc80408027 0x4ac033807f0472)) (q (w 0x1ac42f581ab0bd2 0x76134807d0622 0x1ac439180470061 0x41447c80030362) (w 0x4002805307d6 0x2420d80430066 0x4c26b801f006e 0x174c00780170076))) (q (q (w 0xec2c3801d0022 0xe007801f006e 0xc440988ac10419 0x2c01e400582ce) (w 0x19dc00280110e62 0x17ec3b3873d0042 0xfac0d888c50ed6 0xbc2a880530076)) (q (w 0xe001800f003e 0x6a002c4cd1489 0x1ebc43a878d0b0e 0x19c0bf833a8013) (w 0x17ec51888e111b6 0x1d6409d84971282 0xbac2da86d10e9e 0x14341a780148017)))))) (q (q (q (q (w 0x43c4cf81eb03d2 0x50c439844f104a 0x11ec24a81470056 0x11436082ff128a) (w 0x8c400484610102 0x1d642fd875712c6 0x25a44a080231316 0x23bc1b380830e9e)) (q (w 0x106c2da84f70eaa 0xc4409d40038006 0x1600280450013 0x2504011898b0006) (w 0x1d54477874f12d2 0xfa001c5b509ee 0x143cf886f0c16 0x262c01180830006))) (q (q (w 0x1d544b4894111de 0xe27b85b50e9e 0x141c4a985570139 0x2402689411462) (w 0x16d4368800b0e9e 0x1e8443a832b05d6 0x1600380038006 0x112001c5d30005)) (q (w 0x6445440098266 0x9447780550012 0x1d54244848b05fa 0x27843b088bd0e9e) (w 0xc373800d0b72 0x446d4003800a 0xc008802d0006 0xc008831112a6)))) (q (w 0xca002c0070003 0x400b85d313ee 0x180050986 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h32 h43 h44 h50 h52 h58 h59 h61 h62 h63 h64 h107 h114 h115 h125 h126 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443936 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1000,Z2035,Z3321⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4105,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1286,Z2333,Z3545⟩,⟨Z529,(R u62 Z1499 62),(R u57 Z2503 57),Z3739⟩,⟨(R u71 Z732 71),(R u43 Z1763 43),(R (R Z2853 u115 115) u127 127),Z3905⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4016,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),(R (R Z2140 u44 44) u58 58),Z3373⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4141 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1344 u28 28) u59 59),Z2359,Z3578⟩,⟨Z577,(R u63 Z1550 63),Z2690,Z3784⟩,⟨(R u1 Z809 1),Z1848,Z2908,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1127 7),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3433⟩,⟨Z424,Z1410,(R u43 Z2393 43),Z3635⟩,⟨(R u6 Z647 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2749 u113 113),Z3833⟩,⟨(R Z894 u114 114),(R u6 Z1923 6),Z3096,Z3947⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4068,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1210 u96 96),(R Z2273 u107 107),Z3491⟩,⟨Z466,(R Z1451 u61 61),(R (R Z2458 u44 44) u64 64),Z3692⟩,⟨(R u7 Z695 7),(R u50 Z1707 50),(R (R Z2804 u114 114) u126 126),Z3874⟩,⟨(R Z950 u115 115),(R u7 Z1976 7),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u57 (R u43 Z2067 43) 57),Z3327⟩,⟨⟨(R u71 Z308 71),Z4110,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1293 u28 28) u58 58),(R u62 Z2337 62),Z3555⟩,⟨(R (R Z550 u28 28) u44 44),(R (R Z1530 u96 96) u126 126),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3758⟩,⟨(R u32 Z749 32),Z1800,Z2863,Z3909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4021,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),Z2154,Z3380⟩,⟨⟨Z368,(R Z4153 u115 115),Z368,Z368⟩,Z1354,Z2368,Z3593⟩,⟨(R Z601 u5 5),(R (R Z1582 u96 96) u127 127),(R (R Z2694 u114 114) u115 115),Z3791⟩,⟨Z845,(R Z1874 u5 5),(R u57 Z2926 57),Z3931⟩⟩,⟨⟨⟨Z164,Z4049,Z164,Z164⟩,(R u71 Z1144 71),(R (R u43 Z2196 43) u59 59),Z3439⟩,⟨Z433,Z1417,(R u63 Z2398 63),Z3652⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),Z2756,Z3840⟩,⟨Z903,(R u70 Z1941 70),(R (R Z3100 u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4073,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1223 57),Z2280,Z3505⟩,⟨(R u43 Z478 43),Z1481,Z2473,Z3710⟩,⟨(R u7 Z703 7),Z1724,(R u63 Z2808 63),Z3878⟩,⟨Z957,(R u71 Z1993 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u57 (R u43 Z2076 43) 57),Z3335⟩,⟨⟨(R u71 Z312 71),Z4118,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1317 u89 89) u122 122),Z2342,Z3566⟩,⟨Z554,(R u63 (R u32 Z1538 32) 63),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3763⟩,⟨(R u32 Z758 32),(R (R Z1823 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3915⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u70 Z1103 70),(R Z2165 u105 105),Z3386⟩,⟨⟨(R u1 Z382 1),Z4159,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1371 u89 89) u123 123),Z2382,Z3615⟩,⟨Z613,(R u32 Z1589 32),Z2700,Z3806⟩,⟨(R u50 Z854 50),(R Z1900 u69 69),Z3052,Z3939⟩⟩,⟨⟨⟨Z190,Z4055,Z190,Z190⟩,Z1158,Z2263,Z3446⟩,⟨Z442,(R Z1427 u96 96),Z2412,Z3658⟩,⟨(R u70 Z670 70),Z1693,(R u62 (R u50 Z2764 50) 62),Z3860⟩,⟨Z916,Z1958,(R u125 (R u121 Z3148 121) 125),Z3958⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1231 57),(R Z2301 u61 61),Z3512⟩,⟨(R u43 Z490 43),(R u62 Z1488 62),Z2485,Z3716⟩,⟨(R u71 Z714 71),(R Z1745 u114 114),(R u63 Z2817 63),Z3896⟩,⟨(R (R Z975 u28 28) u52 52),Z2011,Z3307,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),(R u57 Z2083 57),Z3351⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4134 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1321 u122 122),(R u62 Z2348 62),Z3572⟩,⟨Z565,(R u63 (R u32 Z1543 32) 63),(R (R Z2616 u52 52) u59 59),Z3778⟩,⟨(R u1 Z795 1),Z1837,Z2898,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R Z2169 u122 122),Z3424⟩,⟨(R u65 Z396 65),Z1403,(R u63 (R u43 Z2388 43) 63),Z3621⟩,⟨(R u6 Z638 6),(R u32 (R Z1608 u28 28) 32),(R Z2721 u61 61),Z3827⟩,⟨(R u50 Z863 50),(R u6 Z1915 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3943⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4060,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u32 Z1181 32),Z2267,Z3471⟩,⟨Z454,Z1436,Z2437,Z3668⟩,⟨(R u70 Z679 70),(R u50 Z1699 50),(R u62 (R u50 Z2771 50) 62),Z3864⟩,⟨Z929,(R u7 Z1968 7),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z3964⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4086,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1237,(R Z2324 u105 105),Z3521⟩,⟨Z512,(R u32 Z1493 32),(R u57 (R u50 Z2493 50) 57),Z3722⟩,⟨(R u71 Z723 71),(R u43 Z1751 43),(R u63 Z2821 63),Z3901⟩,⟨Z986,Z2023,Z3317,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3993,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1001,Z2054,Z3322⟩,⟨⟨(R u71 Z301 71),(R Z4107 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1290 u28 28),Z2334,Z3546⟩,⟨Z532,(R u62 Z1500 62),(R u57 Z2505 57),Z3742⟩,⟨Z739,Z1769,(R (R Z2854 u115 115) u127 127),Z3906⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4017,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R (R Z2141 u44 44) u58 58),Z3375⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4142,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1345 u28 28) u59 59),Z2360,Z3579⟩,⟨Z578,(R u63 Z1553 63),Z2691,Z3786⟩,⟨(R u1 Z811 1),Z1849,Z2909,(R Z3928 u115 115)⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,(R u7 Z1129 7),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3434⟩,⟨Z425,Z1411,(R u63 (R u43 Z2394 43) 63),Z3639⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2753,Z3835⟩,⟨Z898,(R u6 Z1924 6),Z3097,Z3948⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4069,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1213 u96 96),(R Z2274 u107 107),Z3495⟩,⟨Z469,(R Z1452 u61 61),(R Z2459 u64 64),Z3696⟩,⟨(R u7 Z697 7),(R u50 Z1710 50),(R (R Z2805 u114 114) u126 126),Z3875⟩,⟨Z951,(R u7 Z1977 7),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),(R u57 Z2070 57),Z3328⟩,⟨⟨(R u71 Z309 71),Z4114,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1294 u58 58),(R u62 Z2339 62),Z3560⟩,⟨(R (R Z551 u28 28) u44 44),(R (R Z1531 u96 96) u126 126),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3759⟩,⟨(R u32 Z751 32),Z1803,(R (R Z2880 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4023,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),Z2158,Z3382⟩,⟨⟨(R u1 Z373 1),(R Z4154 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1356,(R Z2379 u126 126),Z3596⟩,⟨(R Z602 u5 5),(R (R Z1583 u96 96) u127 127),(R (R Z2695 u114 114) u115 115),Z3792⟩,⟨Z847,(R Z1875 u5 5),(R u57 Z2927 57),Z3932⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,(R u71 Z1148 71),Z2260,Z3441⟩,⟨Z434,Z1421,(R u63 (R u43 Z2399 43) 63),Z3653⟩,⟨(R u70 Z661 70),Z1661,(R u62 (R u50 Z2758 50) 62),Z3854⟩,⟨Z905,(R u70 Z1944 70),(R (R Z3101 u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4074,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1225 57),Z2283,Z3508⟩,⟨Z480,(R u62 (R u32 Z1485 32) 62),Z2482,Z3712⟩,⟨(R u7 Z704 7),(R Z1742 u114 114),(R u63 Z2811 63),Z3879⟩,⟨Z963,(R u71 Z2000 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R u57 (R u43 Z2078 43) 57),Z3337⟩,⟨⟨(R u71 Z313 71),Z4119,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1318 u89 89) u122 122),(R u62 Z2343 62),Z3568⟩,⟨Z559,(R u32 Z1539 32),Z2607,Z3764⟩,⟨Z761,(R (R Z1824 u44 44) u52 52),Z2890,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4032,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R (R Z2166 u105 105) u122 122),Z3388⟩,⟨⟨(R u1 Z383 1),Z4162,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1372 u89 89) u123 123),(R u43 Z2383 43),Z3616⟩,⟨(R Z627 u69 69),(R u32 Z1590 32),Z2703,Z3823⟩,⟨Z856,(R Z1901 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3940⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4057 u115 115),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,Z2264,Z3467⟩,⟨Z443,Z1428,(R (R Z2433 u107 107) u127 127),Z3660⟩,⟨(R u70 Z673 70),Z1695,(R u62 Z2767 62),Z3861⟩,⟨Z919,(R u7 Z1962 7),(R u125 (R u121 Z3149 121) 125),Z3961⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1232 57),(R Z2302 u61 61),Z3515⟩,⟨(R u43 Z493 43),(R u62 Z1490 62),Z2486,Z3718⟩,⟨(R u71 Z717 71),Z1746,Z2818,Z3897⟩,⟨(R (R Z976 u28 28) u52 52),Z2016,(R (R (R Z3312 u96 96) u126 126) u127 127),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4009,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z2117,Z3352⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4135,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,Z2351,Z3574⟩,⟨Z570,(R u63 (R u32 Z1544 32) 63),(R Z2617 u52 52),Z3780⟩,⟨(R u1 Z798 1),Z1839,Z2902,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R u43 Z2181 43),Z3425⟩,⟨(R u65 Z399 65),Z1404,(R u43 Z2389 43),Z3629⟩,⟨(R u6 Z641 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2722 u61 61),Z3828⟩,⟨Z866,(R u6 Z1918 6),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3944⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4063,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1186,Z2268,Z3472⟩,⟨Z457,Z1442,Z2439,Z3670⟩,⟨(R u7 Z688 7),(R u50 Z1701 50),Z2783,Z3866⟩,⟨Z935,(R u7 Z1971 7),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4087,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,Z2329,Z3522⟩,⟨(R Z522 u107 107),(R u62 (R u32 Z1494 32) 62),(R u57 (R u50 Z2496 50) 57),Z3724⟩,⟨(R u71 Z726 71),Z1752,(R u63 Z2823 63),Z3902⟩,⟨Z993,Z2028,Z3318,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3994,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1002,Z2059,Z3324⟩,⟨⟨(R u71 Z302 71),Z4108,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1291 u28 28) u58 58),(R u62 Z2335 62),Z3550⟩,⟨Z538,(R Z1528 u96 96),(R u50 Z2548 50),Z3746⟩,⟨(R u32 Z745 32),(R (R Z1798 u107 107) u115 115),(R (R Z2858 u115 115) u127 127),Z3907⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4018,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R Z2142 u58 58),Z3376⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4143,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1346 u28 28) u59 59),Z2362,Z3589⟩,⟨Z579,Z1571,Z2692,Z3787⟩,⟨(R u65 Z821 65),Z1850,Z2910,Z3929⟩⟩,⟨⟨⟨Z162,Z4044,Z162,Z162⟩,(R u7 Z1130 7),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3436⟩,⟨Z428,Z1415,(R u43 Z2395 43),Z3645⟩,⟨(R u6 Z650 6),Z1640,(R u50 Z2754 50),Z3837⟩,⟨Z900,(R u6 Z1925 6),Z3098,Z3949⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4071 u115 115),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1215 u96 96),Z2276,Z3500⟩,⟨Z474,(R Z1453 u61 61),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u7 Z700 7),Z1715,Z2806,Z3876⟩,⟨Z952,(R u7 Z1978 7),(R u63 Z3231 63),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1027 u5 5),(R u57 Z2072 57),Z3331⟩,⟨⟨(R u71 Z310 71),Z4115,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1295 u28 28) u58 58),Z2340,Z3563⟩,⟨(R (R Z552 u28 28) u44 44),Z1534,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3760⟩,⟨Z752,(R (R Z1820 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4026 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),Z2161,Z3384⟩,⟨⟨(R u1 Z376 1),(R Z4155 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1365,(R Z2380 u126 126),Z3613⟩,⟨(R Z605 u5 5),(R (R Z1584 u96 96) u127 127),(R (R Z2696 u114 114) u115 115),Z3801⟩,⟨(R u50 Z849 50),(R Z1876 u5 5),(R u57 Z2928 57),Z3933⟩⟩,⟨⟨⟨Z188,Z4052,Z188,Z188⟩,(R u71 Z1153 71),Z2261,Z3443⟩,⟨Z437,(R Z1422 u96 96),(R u63 (R u43 Z2401 43) 63),Z3654⟩,⟨(R u70 Z664 70),(R u65 Z1670 65),(R u50 Z2759 50),Z3858⟩,⟨Z907,(R u70 Z1949 70),(R (R Z3102 u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4078,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1226 57),(R Z2297 u61 61),Z3509⟩,⟨(R u43 Z481 43),Z1486,Z2483,Z3713⟩,⟨(R u7 Z706 7),(R Z1743 u114 114),(R u63 Z2814 63),Z3881⟩,⟨(R Z972 u28 28),(R u71 Z2002 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u57 (R u43 Z2080 43) 57),Z3339⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4120,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1319 u89 89) u122 122),(R u62 Z2345 62),Z3569⟩,⟨Z560,(R u32 Z1540 32),Z2613,Z3775⟩,⟨(R Z786 u96 96),(R (R Z1825 u44 44) u52 52),Z2896,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4033,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),(R (R Z2167 u105 105) u122 122),Z3390⟩,⟨(R u1 Z385 1),(R Z1373 u123 123),(R u63 Z2385 63),Z3619⟩,⟨(R Z628 u69 69),(R u32 Z1595 32),Z2704,Z3824⟩,⟨(R u50 Z858 50),Z1905,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3941⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4058,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1168 32),Z2265,Z3469⟩,⟨Z450,Z1429,(R (R Z2434 u107 107) u127 127),Z3661⟩,⟨(R u70 Z674 70),(R u50 Z1696 50),(R u62 Z2768 62),Z3862⟩,⟨Z924,(R u7 Z1965 7),(R u125 (R u121 Z3150 121) 125),Z3962⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4084 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1234 57),(R u125 Z2305 125),Z3517⟩,⟨Z495,(R u62 Z1491 62),Z2487,Z3719⟩,⟨(R u71 Z720 71),(R u43 Z1748 43),Z2819,Z3899⟩,⟨(R (R Z977 u28 28) u52 52),Z2017,(R (R (R Z3313 u96 96) u126 126) u127 127),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1073 6),Z2126,Z3353⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4136,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1333,Z2356,Z3575⟩,⟨Z574,(R u63 Z1547 63),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨(R u1 Z804 1),Z1846,Z2903,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4039,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u43 Z2183 43),Z3427⟩,⟨(R u65 Z405 65),Z1405,(R u63 Z2390 63),Z3632⟩,⟨(R u6 Z642 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2725 u61 61),Z3829⟩,⟨Z873,(R u6 Z1920 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3945⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4065,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1196,Z2269,Z3488⟩,⟨Z460,Z1445,Z2450,Z3689⟩,⟨(R u7 Z691 7),Z1704,(R (R Z2800 u114 114) u126 126),Z3868⟩,⟨(R Z947 u115 115),(R u7 Z1973 7),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4102,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1274,Z2330,Z3524⟩,⟨(R Z526 u107 107),(R u62 (R u32 Z1496 32) 62),(R u57 (R u50 Z2497 50) 57),Z3733⟩,⟨(R u71 Z729 71),(R u43 Z1754 43),(R u63 Z2824 63),Z3903⟩,⟨Z994,Z2033,Z3319,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3997,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,Z2060,Z3326⟩,⟨⟨(R u71 Z303 71),Z4109,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1292 u28 28) u58 58),Z2336,Z3553⟩,⟨(R Z548 u28 28),(R (R Z1529 u96 96) u126 126),(R u50 Z2560 50),Z3756⟩,⟨Z746,Z1799,Z2859,Z3908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4020,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),(R (R Z2143 u44 44) u58 58),Z3378⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4144,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1347 u28 28) u59 59),Z2366,Z3591⟩,⟨Z580,Z1572,Z2693,Z3789⟩,⟨(R u65 Z824 65),Z1851,Z2911,Z3930⟩⟩,⟨⟨⟨Z163,Z4048,Z163,Z163⟩,(R u71 Z1142 71),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3437⟩,⟨Z431,Z1416,(R u63 Z2396 63),Z3651⟩,⟨(R u6 Z651 6),(R u1 Z1644 1),(R u62 Z2755 62),Z3839⟩,⟨Z902,(R u70 Z1938 70),(R (R Z3099 u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4072,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1220 57),Z2277,Z3501⟩,⟨Z477,(R Z1475 u89 89),(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u7 Z701 7),Z1721,Z2807,Z3877⟩,⟨Z954,(R u71 Z1988 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4003 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1055 u69 69),(R u57 Z2074 57),Z3333⟩,⟨⟨(R u71 Z311 71),(R Z4117 u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,(R u62 Z2341 62),Z3564⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1535 32),(R (R u50 Z2566 50) u58 58),Z3762⟩,⟨(R u32 Z755 32),(R Z1821 u44 44),(R (R Z2884 u52 52) u64 64),Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4027,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),(R (R Z2164 u105 105) u122 122),Z3385⟩,⟨⟨(R u1 Z379 1),Z4158,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1370 u89 89) u123 123),(R Z2381 u126 126),Z3614⟩,⟨Z610,(R (R Z1585 u96 96) u127 127),(R (R Z2697 u114 114) u115 115),Z3803⟩,⟨Z850,Z1883,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,(R u71 Z1156 71),Z2262,Z3445⟩,⟨Z440,(R Z1426 u96 96),Z2410,Z3656⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),(R u50 Z2760 50),Z3859⟩,⟨Z913,(R u70 Z1950 70),(R Z3103 u123 123),Z3957⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1229 57),(R Z2299 u61 61),Z3510⟩,⟨(R u43 Z484 43),Z1487,Z2484,Z3715⟩,⟨Z709,(R Z1744 u114 114),(R u63 Z2815 63),Z3895⟩,⟨(R (R Z973 u28 28) u52 52),Z2005,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),(R u57 Z2081 57),Z3341⟩,⟨⟨Z315,Z4132,Z315,Z315⟩,(R (R Z1320 u89 89) u122 122),(R u62 Z2346 62),Z3570⟩,⟨Z563,(R u63 (R u32 Z1541 32) 63),(R (R Z2615 u52 52) u59 59),Z3776⟩,⟨(R Z789 u96 96),Z1828,Z2897,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),(R (R Z2168 u105 105) u122 122),Z3415⟩,⟨(R u1 Z386 1),(R (R Z1374 u89 89) u123 123),(R u43 Z2387 43),Z3620⟩,⟨(R u6 Z635 6),(R u32 Z1601 32),Z2707,Z3826⟩,⟨(R u50 Z860 50),(R u6 Z1912 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3942⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4059,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1174 32),Z2266,Z3470⟩,⟨Z451,Z1430,Z2435,Z3663⟩,⟨(R u70 Z676 70),Z1698,(R u62 (R u50 Z2770 50) 62),Z3863⟩,⟨Z926,(R u7 Z1967 7),(R u62 Z3178 62),Z3963⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4085,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1235 57),(R u125 Z2316 125),Z3519⟩,⟨Z503,(R u32 Z1492 32),(R u57 (R u50 Z2490 50) 57),Z3721⟩,⟨(R u71 Z721 71),Z1749,(R u63 Z2820 63),Z3900⟩,⟨Z981,Z2022,(R (R (R Z3314 u96 96) u126 126) u127 127),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,(R u6 Z1074 6),(R (R Z2138 u44 44) u58 58),Z3372⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4137,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1334,Z2357,Z3577⟩,⟨Z575,(R u63 Z1549 63),(R Z2620 u59 59),Z3783⟩,⟨(R u1 Z806 1),Z1847,Z2906,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1126 7),(R u43 Z2188 43),Z3432⟩,⟨Z421,Z1409,(R u63 Z2392 63),Z3633⟩,⟨(R u6 Z644 6),(R (R u32 Z1611 32) u64 64),(R Z2726 u61 61),Z3830⟩,⟨Z882,(R u6 Z1921 6),Z3095,Z3946⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4066,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,(R Z2272 u107 107),Z3489⟩,⟨Z463,(R Z1450 u61 61),(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨(R u7 Z694 7),(R u50 Z1705 50),(R (R Z2801 u114 114) u126 126),Z3873⟩,⟨(R Z948 u115 115),(R u7 Z1974 7),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z3969⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4104,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1277,(R u62 Z2332 62),Z3525⟩,⟨Z527,(R u62 (R u32 Z1497 32) 62),(R u57 Z2499 57),Z3735⟩,⟨(R u71 Z730 71),(R u43 Z1760 43),Z2829,Z3904⟩,⟨Z998,Z2034,Z3320,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
