import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2476097 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (lf 3288703013) (lf 15906513101) (lf 139104127639757)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 12617949332) (lf 990910679573217476) (lf 203416228479026)) (node (node (lf 6715326495144419672198) (lf 102266795671606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1135011022429847708) (lf 14832853149) (lf 3195149)) (node (node (lf 3422904355) (lf 139654620758136) (lf 3422904355) (lf 3422904355)) (lf 47834058006599) (lf 1603340847549022244) (lf 3178833))) (node (node (node (lf 303109) (lf 1187973) (lf 303109) (lf 303109)) (lf 3288719403) (lf 1695943) (lf 62129856897071)) (node (node (lf 3422740499) (lf 12215001142) (lf 3422740499) (lf 3422740499)) (lf 450613) (lf 972895731106496662) (lf 1711436585126035516)) (node (node (lf 10404224882845128286226) (lf 128655343566906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551866527) (lf 1794207) (lf 3227927)) (node (lf 810742502000967812) (lf 1646665) (lf 132506789404873) (lf 3490139))) (node (node (node (lf 7379382255801213173892) (lf 15435874309) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 5704933443) (lf 132507192058063)) (node (node (lf 46732801155093) (lf 16107315312) (lf 46732801155093) (lf 46732801155093)) (lf 11584834533905444192282) (lf 16711885001) (lf 17114718399)) (node (node (lf 10805813403) (lf 126458065109076) (lf 10805813403) (lf 10805813403)) (lf 5570650179) (lf 2105565) (lf 3195179)) (node (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 13355929156955920744490) (lf 3391851))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405331) (lf 8043744303020015894674) (lf 62129856946257)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 14698569883) (lf 3219847)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 46734412161093) (lf 6913024035) (lf 3522881)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 8389501035) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 8707854109071898132676) (lf 1135039063399416012)) (node (node (lf 401425) (lf 16107233392) (lf 401425) (lf 401425)) (lf 1499191) (lf 990910679573102740) (lf 3080313)) (node (node (lf 1677910025) (lf 119858981978166) (lf 1677910025) (lf 1677910025)) (lf 4228341791) (lf 139103053766861) (lf 3326221)) (node (lf 15235063971) (lf 56630687948871) (lf 1612349146651181094) (lf 3375445))) (node (node (node (lf 1351813) (lf 12214255621) (lf 1351813) (lf 1351813)) (lf 7449468971) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 10134659219) (lf 13422960712) (lf 10134659219) (lf 10134659219)) (lf 991287) (lf 14564384969) (lf 140754468831420)) (node (node (lf 102815008776339) (lf 139650460008506) (lf 102815008776339) (lf 102815008776339)) (lf 1144019321196298414) (lf 2089167) (lf 3277083)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 15638257865) (lf 3514795))) (node (node (node (lf 368645) (lf 16107044869) (lf 368645) (lf 368645)) (lf 7583703087) (lf 5839151123) (lf 131407411994831)) (node (node (lf 99516071190675) (lf 16912621692) (lf 99516071190675) (lf 99516071190675)) (lf 105015911211163) (lf 9150562459341049888920) (lf 17249067261)) (node (node (lf 12684894365) (lf 138552693194836) (lf 12684894365) (lf 12684894365)) (lf 14161584323) (lf 2105505) (lf 3375413)) (node (lf 15637717129) (lf 58829979639883) (lf 130307900137643) (lf 3244397))) (node (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (lf 1482805) (lf 51132995510293) (lf 1657386792527724592)) (node (node (lf 47830836371475) (lf 100067638165556) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810925) (lf 51133398294605) (lf 3326211)) (node (node (lf 1564831) (lf 131956831289446) (lf 1564831) (lf 1564831)) (lf 97926090784102505085681668) (lf 15504007363) (lf 3457347)) (node (lf 129205167038635) (lf 5167996997) (lf 68726792478765) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 5302214727) (lf 1135039063399170220)) (node (node (lf 1450129) (lf 16912539772) (lf 1450129) (lf 1450129)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 17181909208)) (node (node (lf 7969714099905612644488) (lf 136351656640566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341855) (lf 14832803997) (lf 3260687)) (node (lf 1017906985415508131) (lf 127007486189767) (lf 128108608643239) (lf 3490133))) (node (node (node (lf 319495) (lf 13422362629) (lf 319495) (lf 319495)) (lf 11879702699) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 14161207443) (lf 14362484822) (lf 14161207443) (lf 14161207443)) (lf 8120606745) (lf 119311441666201) (lf 2089087)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358193) (lf 14698602655) (lf 3227941)) (node (lf 15503515811) (lf 114912455614601) (lf 16712016073) (lf 3457381))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16174686381) (lf 14698586323) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (lf 103366643761306) (lf 50033349713947) (lf 141304224751857)) (node (node (lf 1302559) (lf 128657222615126) (lf 1302559) (lf 1302559)) (lf 15235342531) (lf 1153042465383121056) (lf 3178809)) (node (lf 127554490237064) (lf 12175328519692063703115) (lf 1071986469458690218) (lf 3285391))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 33538661834789) (lf 12544200348022960848916) (lf 9445818464107210014896)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 139100906021045) (lf 68725718605853) (lf 3482023)) (node (node (lf 10805829785) (lf 131957099724906) (lf 10805829785) (lf 10805829785)) (lf 117111747322053) (lf 1053968771877191842) (lf 3342663)) (node (lf 129205167022243) (lf 7315529805) (lf 68727060930637) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 1105925) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 1712335) (lf 62129856929871)) (node (node (lf 1812111379) (lf 10201735192) (lf 1812111379) (lf 1812111379)) (lf 12752183446) (lf 119311441748167) (lf 208915598770268)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 105015911309487) (lf 139103053717661) (lf 3195157)) (node (lf 10773132750418740527108) (lf 127008023109831) (lf 1044962122311188646) (lf 3473751))) (node (node (node (lf 1368199) (lf 14362001413) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 29138736029715) (lf 15436226662) (lf 29138736029715) (lf 29138736029715)) (lf 33539064487979) (lf 14564368537) (lf 210015244632126)) (node (node (lf 6241361947) (lf 138551887888456) (lf 6241361947) (lf 6241361947)) (lf 1597507) (lf 17114521759) (lf 3211559)) (node (lf 100617059360931) (lf 8560262142083443769540) (lf 59930565173323) (lf 3424615))) (node (node (node (lf 1417349) (lf 139271) (lf 1417349) (lf 1417349)) (lf 3557187619) (lf 14430134467) (lf 8855513644349823500462)) (node (node (lf 6641530511650192507012) (lf 117657945423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124061) (lf 1558295504352788506) (lf 1157564759124410608)) (node (node (lf 10805829787) (lf 139652339056726) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 811075) (lf 3506491)) (node (lf 32438747504683) (lf 129207314784459) (lf 1941613) (lf 3408241))) (node (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (lf 3557072917) (lf 117112149942421) (lf 9445818463007429755056)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 139100905971869) (lf 12839492372788972978204) (lf 3178761)) (node (node (lf 2885984291) (lf 136355548954736) (lf 2885984291) (lf 2885984291)) (lf 954875284611965060) (lf 7315431461) (lf 3162443)) (node (lf 1417261) (lf 13758980293) (lf 110016824881924623630434348) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (lf 4094042157) (lf 14832738501) (lf 139104127639725)) (node (node (lf 1187857) (lf 15704342535) (lf 1187857) (lf 1187857)) (lf 12148048020) (lf 990910679573217428) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1135011022027194524) (lf 121510733455565) (lf 3244301)) (node (node (lf 6644129827) (lf 139654889193596) (lf 6644129827) (lf 6644129827)) (lf 56630151028807) (lf 195720318058532) (lf 3211601))) (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 3288719399) (lf 16040714439) (lf 69826572574799)) (node (node (lf 5570224147) (lf 12482723857) (lf 5570224147) (lf 5570224147)) (lf 3691421721) (lf 14564384981) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833775) (lf 1761487) (lf 3277079)) (node (lf 1368103) (lf 44535120453701) (lf 16175145191) (lf 3277149))) (node (node (node (lf 237585) (lf 15436128358) (lf 237585) (lf 237585)) (lf 16040583343) (lf 5704933395) (lf 132507192058031)) (node (node (lf 46732801187861) (lf 16643981329) (lf 46732801187861) (lf 46732801187861)) (lf 105016045559979) (lf 14564270233) (lf 140754603065534)) (node (node (lf 10537361557) (lf 128657088397396) (lf 10537361557) (lf 10537361557)) (lf 97322144410151951708749891) (lf 1777873) (lf 3244331)) (node (lf 15637733541) (lf 8560262142083443753096) (lf 131407546245347) (lf 3441003))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 3959840803) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 47830433718291) (lf 136349643374616) (lf 47830433718291) (lf 47830433718291)) (lf 8389107765) (lf 14698504347) (lf 3227907)) (node (node (lf 1302683) (lf 138553095848026) (lf 1302683) (lf 1302683)) (lf 5167980613) (lf 7181459523) (lf 3547567)) (node (lf 10994736874783114616866) (lf 1053962173398221003) (lf 7315742797) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 5436465227) (lf 1135039063399415980)) (node (node (lf 663569) (lf 16643981319) (lf 663569) (lf 663569)) (lf 3691405351) (lf 1761367) (lf 141303956185305)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 8523341883) (lf 139103053766813) (lf 3162383)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 1612345298024710182) (lf 3391829))) (node (node (node (lf 1613957) (lf 12214902838) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 12396576851988690042896) (lf 69826438324303)) (node (node (lf 10403094675) (lf 14227767313) (lf 10403094675) (lf 10403094675)) (lf 8120623129) (lf 16711885015) (lf 140754468700348)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 1144019321196298398) (lf 2089119) (lf 3522847)) (node (lf 10846928735012479320070) (lf 1477224663142137864) (lf 136905372803273) (lf 3375461))) (node (node (node (lf 368669) (lf 16107217008) (lf 368669) (lf 368669)) (lf 7583703085) (lf 6107586627) (lf 131407411994799)) (node (node (lf 117108257235091) (lf 17046683665) (lf 117108257235091) (lf 117108257235091)) (lf 104466222637226) (lf 1794139) (lf 141304358969585)) (node (node (lf 12684861589) (lf 139652204838996) (lf 12684861589) (lf 12684861589)) (lf 15235326147) (lf 17248788697) (lf 3391797)) (node (lf 96768164659336) (lf 58829979607107) (lf 131407411962027) (lf 3309933))) (node (node (node (lf 647199) (lf 12482723847) (lf 647199) (lf 647199)) (lf 4094074931) (lf 1531274456545771588) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810909) (lf 68725718605909) (lf 3350935)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 112713432342723) (lf 15504007331) (lf 3293509)) (node (lf 102816082649251) (lf 6241755211) (lf 8389533805) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 7449731147) (lf 1957999)) (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 105015642742935) (lf 188022327394326) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 138550679928886) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705591) (lf 16980353229) (lf 3293455)) (node (lf 1351717) (lf 127008023060679) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 581639) (lf 13422862408) (lf 581639) (lf 581639)) (lf 11879702695) (lf 14027432137) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 14630469649) (lf 14161240211) (lf 14161240211)) (lf 991257) (lf 136903762043033) (lf 25636626542)) (node (node (lf 981886983952629915) (lf 128656283091016) (lf 981886983952629915) (lf 981886983952629915)) (lf 516145) (lf 17114554575) (lf 3309861)) (node (lf 12282355879) (lf 128107132035269) (lf 1117024664621465800) (lf 3506533))) (node (node (node (lf 1286289) (lf 16912523388) (lf 1286289) (lf 1286289)) (lf 1080961229026328720) (lf 14295916739) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 104466155389082) (lf 1558296054712647754) (lf 17249050873)) (node (node (lf 4228112411) (lf 131955757547606) (lf 4228112411) (lf 4228112411)) (lf 14161633475) (lf 1859683) (lf 3359035)) (node (lf 127555161342088) (lf 129206509478091) (lf 1071986469458493610) (lf 3309935))) (node (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 33538661834773) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 119858847760436) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021037) (lf 68725718556749) (lf 3514795)) (node (node (lf 10805813401) (lf 136355146301546) (lf 10805813401) (lf 10805813401)) (lf 918844288368394372) (lf 7315677253) (lf 3375433)) (node (lf 837765199746654370) (lf 6241755205) (lf 68727060930605) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 139269) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 13893198023) (lf 62129856929839)) (node (node (lf 3422724115) (lf 12080021521) (lf 3422724115) (lf 3422724115)) (lf 12282282134) (lf 14430134471) (lf 208915598770236)) (node (node (lf 50031738724379) (lf 117660227125306) (lf 50031738724379) (lf 50031738724379)) (lf 105015911309471) (lf 1794263) (lf 3227925)) (node (lf 11611185315) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 1728595) (lf 132507192090831)) (node (node (lf 46730922074131) (lf 15704342545) (lf 46730922074131) (lf 46730922074131)) (lf 11584834534455804051498) (lf 136903762026697) (lf 210015244632126)) (node (node (lf 4093878293) (lf 139651399532616) (lf 4093878293) (lf 4093878293)) (lf 4765294659) (lf 1144034166482518174) (lf 3227943)) (node (lf 127005338427555) (lf 7969930299079227113608) (lf 59930565173291) (lf 3457383))) (node (node (node (lf 1417373) (lf 1187847) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 7822122132367603810436) (lf 119856968712216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8389107771) (lf 14832853195) (lf 3162371)) (node (node (lf 12819112095) (lf 126458467762266) (lf 12819112095) (lf 12819112095)) (lf 46734143692867) (lf 811043) (lf 3522875)) (node (lf 58827831877675) (lf 129207314800843) (lf 7584194667) (lf 3441009))) (node (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (lf 11363464594523139899412) (lf 121510599237781) (lf 811091)) (node (node (lf 118209782161559) (lf 136351522422836) (lf 118209782161559) (lf 118209782161559)) (lf 851282596235411612) (lf 14832853205) (lf 3211529)) (node (node (lf 3422855203) (lf 138554572243056) (lf 3422855203) (lf 3422855203)) (lf 1630279) (lf 195720318304324) (lf 3195211)) (node (lf 3288703019) (lf 14832738507) (lf 139104396091627) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 15906480325) (lf 139104396091597)) (node (node (lf 139273) (lf 15704580202) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 972894631594852500) (lf 1851602)) (node (node (lf 7896026205551422750854) (lf 116560447045686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564735) (lf 139103053766869) (lf 3260685)) (node (lf 11208532131) (lf 56630687899719) (lf 1892455) (lf 3244369))) (node (node (node (lf 1122437) (lf 12080021509) (lf 1122437) (lf 1122437)) (lf 3154468903) (lf 1958095) (lf 69826572574767)) (node (node (lf 3422773267) (lf 12483436602) (lf 3422773267) (lf 3422773267)) (lf 8120623157) (lf 136903762043093) (lf 141304224653501)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833759) (lf 2089175) (lf 3195163)) (node (lf 56628003266595) (lf 1477224663142154308) (lf 136904835915977) (lf 3342685))) (node (node (node (lf 368657) (lf 15704342533) (lf 368657) (lf 368657)) (lf 8781505959783715651750) (lf 6107619411) (lf 140203907735727)) (node (node (lf 83417800140907063963435012) (lf 16644186232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105016045559963) (lf 16711884953) (lf 141304359002361)) (node (node (lf 12684861595) (lf 131955623329876) (lf 12684861595) (lf 12684861595)) (lf 13356277955) (lf 2105561) (lf 3309867)) (node (lf 15637733513) (lf 1663051) (lf 130307900334283) (lf 3457387))) (node (node (node (lf 385041) (lf 12080021511) (lf 385041) (lf 385041)) (lf 3959840787) (lf 51132995625029) (lf 1657386792662171696)) (node (node (lf 47830836387863) (lf 138548666662936) (lf 47830836387863) (lf 47830836387863)) (lf 8389107757) (lf 990912328639266970) (lf 3260675)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (lf 5704851525) (lf 7181459491) (lf 3359043)) (node (lf 129204361732267) (lf 1053962173398212802) (lf 7315742765) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 5436465223) (lf 1080994218401956012)) (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (lf 3691307031) (lf 188022327492678) (lf 140754200363224)) (node (node (lf 119307280507017) (lf 128655075131446) (lf 119307280507017) (lf 119307280507017)) (lf 8523341879) (lf 14832804045) (lf 3211535)) (node (lf 15235080355) (lf 98531217785703672605851654) (lf 131407277777123) (lf 3424597))) (node (node (node (lf 73735) (lf 12482723845) (lf 73735) (lf 73735)) (lf 7449468967) (lf 12396716465226540220432) (lf 69826438324271)) (node (node (lf 14161191059) (lf 14228267092) (lf 14161191059) (lf 14161191059)) (lf 434201) (lf 14564384921) (lf 1153060608667254972)) (node (node (lf 120409073868947) (lf 117661166649416) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196232862) (lf 14698602703) (lf 3178785)) (node (lf 11745419427) (lf 128106595147973) (lf 16712081641) (lf 3391845))) (node (node (node (lf 630813) (lf 16643981317) (lf 630813) (lf 630813)) (lf 132503030849709) (lf 6107586579) (lf 140203773485263)) (node (node (lf 117108525670547) (lf 17046839422) (lf 117108525670547) (lf 117108525670547)) (lf 104466222637210) (lf 51133398278219) (lf 17249067257)) (node (node (lf 14832345237) (lf 119861129461846) (lf 14832345237) (lf 14832345237)) (lf 13624729795) (lf 17248788641) (lf 3424565)) (node (lf 127555161342116) (lf 12175256455500821782594) (lf 129207851638955) (lf 3162479))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187621) (lf 1531274456545771540) (lf 132507057660081)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665325) (lf 51133398294557) (lf 3416479)) (node (node (lf 2214846489) (lf 138553901154406) (lf 2214846489) (lf 2214846489)) (lf 117111478853827) (lf 15772442819) (lf 3211591)) (node (lf 129204361715875) (lf 5436448837) (lf 7584194637) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 7449731143) (lf 62129856929895)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 104465886920854) (lf 1540278906820018198) (lf 140754200363224)) (node (node (lf 972865490711134344) (lf 139650191573046) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705583) (lf 16980353181) (lf 3326223)) (node (lf 3557072931) (lf 127007486173379) (lf 1071984270166999238) (lf 3408215))) (node (node (node (lf 1122439) (lf 14227767301) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 16174948557) (lf 110621361574202983892762670)) (node (node (lf 945840594210685075) (lf 14630920282) (lf 945840594210685075) (lf 945840594210685075)) (lf 1405189058061565976) (lf 14564368585) (lf 210015244632126)) (node (node (lf 1286173) (lf 131954818023496) (lf 1286173) (lf 1286173)) (lf 499761) (lf 17114554527) (lf 3326245)) (node (lf 15503581351) (lf 128107668906181) (lf 1925227) (lf 3359079))) (node (node (node (lf 1417361) (lf 17046683653) (lf 1417361) (lf 1417361)) (lf 3691421747) (lf 14295916691) (lf 9372026984762366017742)) (node (node (lf 117110136316053) (lf 109961363914776) (lf 117110136316053) (lf 117110136316053)) (lf 1548349) (lf 1558296054712647706) (lf 17249050865)) (node (node (lf 4228112407) (lf 136353804124246) (lf 4228112407) (lf 4228112407)) (lf 15235375299) (lf 843875) (lf 3391803)) (node (lf 127555161325704) (lf 120410282221763) (lf 1062978719843958954) (lf 3342703))) (node (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 29140480991253) (lf 119311307530437) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021021) (lf 68725718556701) (lf 3547567)) (node (node (lf 725166411895472272) (lf 138554169589866) (lf 725166411895472272) (lf 725166411895472272)) (lf 954873085387358340) (lf 7315677221) (lf 3457353)) (node (lf 1053937981860438178) (lf 7315497029) (lf 8389501005) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 1187845) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 1695947) (lf 69826572574823)) (node (node (lf 5570207763) (lf 12080783412) (lf 5570207763) (lf 5570207763)) (lf 104465886920854) (lf 14430134423) (lf 208915598639164)) (node (node (lf 50031738740763) (lf 119859250413626) (lf 50031738740763) (lf 50031738740763)) (lf 140200551866551) (lf 1794255) (lf 3277077)) (node (lf 12148056227) (lf 8486430125394151096454) (lf 1071983720075411622) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 14630469637) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452267) (lf 5839167571) (lf 132507192090799)) (node (node (lf 46732801122323) (lf 15704662122) (lf 46732801122323) (lf 46732801122323)) (lf 11584834534455804051482) (lf 119311307448473) (lf 17249067247)) (node (node (lf 6241361941) (lf 117661971955796) (lf 6241361941) (lf 6241361941)) (lf 5033730115) (lf 1810649) (lf 3309863)) (node (lf 127005875298467) (lf 8560226109437932765320) (lf 13355938164705535475786) (lf 3506535))) (node (node (node (lf 1679517) (lf 1105937) (lf 1679517) (lf 1679517)) (lf 3959873587) (lf 14698569923) (lf 9372026984762097385646)) (node (node (lf 7822230220957683957892) (lf 126454038577176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570860085) (lf 14832853147) (lf 3187075)) (node (node (lf 1319071) (lf 128657491050586) (lf 1319071) (lf 1319071)) (lf 4899512387) (lf 7181492323) (lf 3350935)) (node (lf 58827831894059) (lf 129207314768067) (lf 68727060930667) (lf 3457393))) (node (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (lf 103915996881045) (lf 119311307415701) (lf 811059)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (lf 1135011022429913260) (lf 14832853197) (lf 3227913)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 47833655337027) (lf 195720318304292) (lf 3244363)) (node (lf 3020251173) (lf 15906480331) (lf 132507057873101) (lf 3375485))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 15906611405) (lf 139104396091565)) (node (node (lf 270353) (lf 16107044871) (lf 270353) (lf 270353)) (lf 103366241058964) (lf 990909030104334484) (lf 2039929)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 4228341815) (lf 121510733455517) (lf 3293453)) (node (lf 11476967587) (lf 56630687883331) (lf 1612349146651181126) (lf 3342673))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 4228243499) (lf 1712209) (lf 69826438324327)) (node (node (lf 5570256915) (lf 13422362641) (lf 5570256915) (lf 5570256915)) (lf 450585) (lf 119311441764505) (lf 140754468831452)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 860289795624386718) (lf 1761439) (lf 3244315)) (node (lf 56628540137507) (lf 1477220814650114056) (lf 16712016103) (lf 3318163))) (node (node (node (lf 630801) (lf 15704563818) (lf 630801) (lf 630801)) (lf 1450033) (lf 5839151171) (lf 140203773485287)) (node (node (lf 83418980732527781374738436) (lf 16912449553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916399583387) (lf 136903761928345) (lf 141304359002353)) (node (node (lf 14832345243) (lf 136353669906516) (lf 14832345243) (lf 14832345243)) (lf 13624713411) (lf 2105553) (lf 3277107)) (node (lf 15637815461) (lf 58829979623499) (lf 130307900334251) (lf 3178861))) (node (node (node (lf 647185) (lf 12080701492) (lf 647185) (lf 647185)) (lf 92484965266054652776169490) (lf 51132995624981) (lf 1657386792661942320)) (node (node (lf 47832447000599) (lf 139648178307096) (lf 47832447000599) (lf 47832447000599)) (lf 8389107741) (lf 1810525) (lf 3293443)) (node (node (lf 1302679) (lf 128658296356966) (lf 1302679) (lf 1302679)) (lf 5704884293) (lf 15772475619) (lf 3391811)) (node (lf 102815948431523) (lf 1679437) (lf 68726792478797) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 7449747535) (lf 1135037413930401964)) (node (node (lf 1319057) (lf 16912449543) (lf 1319057) (lf 1319057)) (lf 34638307680279) (lf 188022327492630) (lf 17181909224)) (node (node (lf 720660063086346376) (lf 131953610063926) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341871) (lf 16980353237) (lf 3244303)) (node (lf 15235113123) (lf 127007083520195) (lf 128108608643271) (lf 3473749))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 7449600047) (lf 14027448521) (lf 69826438291535)) (node (node (lf 10403111059) (lf 14362001425) (lf 10403111059) (lf 10403111059)) (lf 991285) (lf 136903762043081) (lf 139104060407996)) (node (node (lf 837756402579759250) (lf 119860189937736) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019320927797406) (lf 17114554583) (lf 3178789)) (node (lf 12282290339) (lf 110514274869385) (lf 16175145161) (lf 3424613))) (node (node (node (lf 630829) (lf 16644087928) (lf 630829) (lf 630829)) (lf 16174686383) (lf 14430150867) (lf 140203773485231)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 855787295844155546) (lf 51133398278171) (lf 17249067249)) (node (node (lf 14832607389) (lf 126458199326806) (lf 14832607389) (lf 14832607389)) (lf 14161600707) (lf 17248755921) (lf 3424567)) (node (lf 1044931881714614408) (lf 12175328513094859710530) (lf 1071986469458690250) (lf 3211631))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 3557187605) (lf 1531270608053633044) (lf 9445818464107210014928)) (node (node (lf 84022336846697872777953286) (lf 116560312827956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916399665309) (lf 68725718605901) (lf 3449251)) (node (node (lf 10625473221738958618640) (lf 139653412798566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 117111747289283) (lf 15772442787) (lf 3227975)) (node (lf 129205167055019) (lf 6241787981) (lf 7584194605) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 14027448519) (lf 69826572574827)) (node (node (lf 1543675923) (lf 10200743953) (lf 1543675923) (lf 1543675923)) (lf 12752183462) (lf 14564384979) (lf 2072701)) (node (node (lf 972865490711117960) (lf 109963645616186) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705567) (lf 139103053717709) (lf 3178773)) (node (lf 3557138469) (lf 127008023044291) (lf 1071984270166999206) (lf 3424599))) (node (node (node (lf 1237127) (lf 14228168788) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 16174948553) (lf 132507192090855)) (node (node (lf 1220629) (lf 15435874321) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 16711885013) (lf 25636626494)) (node (node (lf 1946378261) (lf 136352864600136) (lf 1946378261) (lf 1946378261)) (lf 1441185969645944864) (lf 17114521807) (lf 3162407)) (node (lf 15503646887) (lf 128106595131529) (lf 61030211084331) (lf 3408231))) (node (node (node (lf 1679505) (lf 17046741118) (lf 1679505) (lf 1679505)) (lf 3959857203) (lf 14698602707) (lf 9372026984762366017710)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 4094124085) (lf 12765561280206010400794) (lf 17249018097)) (node (node (lf 10551816850933027127318) (lf 138552827412566) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 8338874188302428700867) (lf 876643) (lf 3440955)) (node (lf 1400875) (lf 129206375243971) (lf 1071985919098699946) (lf 3375473))) (node (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 4094074917) (lf 119311307530389) (lf 9445818464106941382832)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (lf 139100905971885) (lf 12839352759550854397980) (lf 3383707)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (lf 954875284410613892) (lf 6644342821) (lf 3490121)) (node (lf 1053944578930204834) (lf 7315628109) (lf 8389500973) (lf 3473785)))) (node (node (node (node (lf 172037) (lf 1089553) (lf 172037) (lf 172037)) (lf 1433647) (lf 16040714443) (lf 62129856897103)) (node (node (lf 1812127763) (lf 12214255633) (lf 1812127763) (lf 1812127763)) (lf 104465886920854) (lf 14430036119) (lf 1711436585126035516)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 140200551866543) (lf 2089179) (lf 3162391)) (node (lf 12148121765) (lf 8486466157489704943750) (lf 136905372803303) (lf 3391835))) (node (node (node (lf 13490135177) (lf 14630821978) (lf 13490135177) (lf 13490135177)) (lf 12819226791) (lf 6107603027) (lf 140203907735783)) (node (node (lf 46731190542357) (lf 16107044881) (lf 46731190542357) (lf 46731190542357)) (lf 11584825526706189451290) (lf 136903762026649) (lf 17249067199)) (node (node (lf 6241624093) (lf 119860995244116) (lf 6241624093) (lf 6241624093)) (lf 5033746499) (lf 1810641) (lf 3162411)) (node (lf 127005875364007) (lf 8560262138234951729288) (lf 13355938164705535475754) (lf 3359083))) (node (node (node (lf 1679533) (lf 1187975) (lf 1679533) (lf 1679533)) (lf 3691405347) (lf 14698569875) (lf 1974385)) (node (node (lf 7822230220957885309060) (lf 128653061865496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723570860077) (lf 14698569931) (lf 3195139)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 5704818755) (lf 6913024067) (lf 3440961)) (node (lf 58827831861283) (lf 981897982156300482) (lf 62129722712109) (lf 3482023))) (node (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 12617949348) (lf 121510330671253) (lf 679987)) (node (node (lf 118209782210711) (lf 139650057355316) (lf 118209782210711) (lf 118209782210711)) (lf 1135011022429913244) (lf 16980353243) (lf 3178765)) (node (node (lf 3422871587) (lf 138555109113976) (lf 3422871587) (lf 3422871587)) (lf 56629748359235) (lf 195719646969892) (lf 3342667)) (node (lf 7315234859) (lf 14027432133) (lf 132507057873069) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x50c097806f00c1 0x23a24c2c0270156 0x261e13f82a9055e 0xa0a4c4c2a71141) (w 0x674141498b81aa 0x263e0678484931b 0x16624c8c0fb0941 0xd1c2e749938362)) (q (w 0x1bbc40149958696 0x1b24ccc699132f 0x1fec386499b8e1a 0x2676002806d0dbe) (w 0x1a6a4cfc1a70352 0x268e2f589a185c6 0x1824d2c3130d69 0x1a224d3c6030c02))) (q (q (w 0x15f24d4c6f70fde 0x1fe437f49ab8326 0x144d6c0510db6 0x26c605e80c3135f) (w 0x26ce2b6856f0031 0x162236dc6db0009 0x1b8438049b58c2a 0x1c36386870180a2)) (q (w 0x175c10d83fd00c1 0xbd44d349b78ba2 0x26ee28480609373 0x26b600281971359) (w 0x1a124dec6f70f11 0x26f43c949bf8ace 0x270e247846d1383 0x15ec4e2c6f10f61)))) (q (q (q (w 0x27260b482cc938f 0x1eea4e5c0b708d9 0x3ac4cf49cd8fbe 0x20043f8499f81da) (w 0xff435349cf8f5a 0x274e2b5801893a3 0x1efa4eac2430101 0x275e3fe87bf901a)) (q (w 0x27662ab85e10b79 0x276e0d885a70b31 0x27762ab85db0b7d 0x7824eac42313a9) (w 0x156400242218442 0x2742370c6e10dbe 0x10fc34049d187f6 0x2786262869093bf))) (q (q (w 0x15542be49e38d9a 0x279e1b2857e93cb 0x1a324f4c80d0f69 0x18fc33b49eb8dae) (w 0x27be21f846e93db 0x11144f8c3890919 0x1dbe3f6876e93e7 0x20424fac3930b31)) (q (w 0x27e63cb89f78fea 0x15fa3bbc6f30eed 0x1bdc3a949fb8f5a 0x1cee3f6873a8ea7) (w 0x161a4fec5550afd 0x1fd43ed49ff8706 0x27a43f74a018fe6 0x202a502c5871407))))) (q (q (q (q (w 0x28263f78a07901a 0x1e3a505c8010f15 0x11bc506c7b10fbe 0x1a42508c57f141f) (w 0x1bb44fd4a138da6 0x1bce379879093f7 0x1bb43db479188de 0x285e2558692942b)) (q (w 0x27ba50cc4af0d19 0x1a424f7c023003e 0x20043ff4a1b894a 0x287e1b78480943b) (w 0x11ba510c2db0d39 0x8c00f8a23887a 0x1bdc3eb8664944b 0xbc41664a279016))) (q (q (w 0x28ae31186b29453 0x28b624684150d65 0x2792517ca090d6d 0x1fec3924a318bd6) (w 0x28ce2d886928e4b 0x120251ac6ef0fe5 0x16ac3464a3786e2 0x28ee30380609473)) (q (w 0x1d2a51ec8010f59 0x103c359474b9002 0x29061bd8586947f 0x202521c4ab0d21) (w 0x6dc14d4a45847e 0x29264d4880a948f 0xb32525c4230ced 0x6dc2cb4a4d863a)))) (q (q (q (w 0x155430e8588949f 0x294e2aa858a94a3 0x187452ac5550b0d 0x1e3252cc38514af) (w 0x181451d4a5b932e 0x8c01089fc9477 0x297650789e693fb 0x1aca52fca070f55)) (q (w 0x4b41694a618c5e 0x29961a2839c94c7 0xaf2533c9fd1081 0x1bac38a4a6985ba) (w 0x17ac34d46eb80da 0x161a535c2db0e2b 0x29be2ae8a6d870a 0x1ec435a86f11025))) (q (q (w 0x29ce4f487aa94e3 0x1e4a53ac4c50d25 0x1fd43cb4a77901a 0x29ee4fc848c94f3) (w 0x268a53ec30d0d6d 0x281c3fe4a7f9006 0xa6a541c6991503 0x289441c4a858346)) (q (w 0x2a2630e8a6c950f 0x1fc2545c30d0d69 0x17844224a8d9416 0x2a462a48114951f) (w 0x1a22549c1bd0535 0x2a563ba86f10fee 0x1a223bac7df0ee9 0x292435b4a97946a)))))) (q (q (q (q (q (w 0x2a6e3f886889533 0x2a7e3c58a9d8dda 0x2a7c5124aa188de 0x2a7e0d7829a944b) (w 0x19ba512ca251069 0x19da551c679046e 0x273c3444aa5849e 0x26ee28589ba954f)) (q (w 0x15c049860f0cf1 0x100c1bb4aa980aa 0x1304255892c9557 0x190c0dd8596955b) (w 0x2ac60db81d2955f 0x1aac35485191475 0xbfc02d82fc9567 0xd1c1fc837685fb))) (q (q (w 0x1de63fc877885ff 0x47c1e583c7135d 0x77c26a84d30236 0x1e9c3e94ab583b6) (w 0x1f4e03686330e26 0xd942bd8a0d08d5 0x2ae654e87fe956f 0x26643d74abb8d32)) (q (w 0xd9455fc57b157b 0x2b0e171869c9583 0x201e40386f308d9 0x1a62562c6791181) (w 0xe142464ac78bc2 0x1b6e36e86da9593 0x1b6a36eca0f0af5 0x2a9c2bd4acb84b6)))) (q (q (q (w 0x2b3e1b2857a959b 0x2b4621e80c108d9 0x2b4e0e981b71141 0x23123f9c9990fe5) (w 0x1bfc0284ad58d12 0x2b5e2d485948dff 0x2b661b285a91151 0x24c04886c713d9)) (q (w 0x2b6e2ec89e493db 0x95c4524add8326 0x2342d781d495bf 0x16b40ea4ae18122) (w 0x2262571c091011a 0xabc159889d1316 0x2b9e15488a095cb 0x16244d4c9a90f69))) (q (q (w 0x2b8c57288c495d3 0x2b844548365115a 0x64c45e85570af6 0x3045114ae18f5a) (w 0x2b8e21e88b09447 0x23140e581a315d1 0x19e430985ad15cb 0x23457085d90cea)) (q (w 0x22f42ab80930122 0x1b3c4664ae18326 0x1bdc3da85890c4e 0x1a2c46286890fde) (w 0x2340e581d50346 0x22f457085570122 0x16c40ea4ae18326 0x22b2574c091011a))))) (q (q (q (q (w 0x22a41b28aeb896e 0x68c0e54ae995d2 0x15ec5748ae495db 0x1eb40c98091011a) (w 0x2b8446085db0c2a 0x19ca570c8bd0aae 0x15431f89ed0c1e 0x27b6049809100ae)) (q (w 0x752572c0e70921 0x64c574c091011a 0x12e4155889895df 0x16a44548acf115a) (w 0x22e43d6855715de 0x1c340364aef8af2 0x1b7e3fd86de8e1b 0x72a39cc0050e72))) (q (q (w 0x23457788a1036e 0x22e40c988bd0122 0x176c4604aef95c2 0x2bc62ab85a30af6) (w 0x155c579c5db0af5 0x2bbc57881d495eb 0x64c45e8091011a 0x1eb657088b90f5a)) (q (w 0x129445483651159 0x169c0ea4aef895e 0x22e43d688c515e3 0x64c048808d15c2) (w 0x2b8636286a68f5b 0x1a9a57bc25d0d01 0x13044544af98da2 0x2bf62f0869a95f7)))) (q (q (q (w 0x2442ec85db1589 0x2dc1414ac58126 0x178c1b3857a95ff 0x17643574b018aae) (w 0x2c1636a86a69607 0x15ea583c4e51169 0x189c2c4436386c6 0x2c2e1c2858a9613)) (q (w 0x1eba54eca9d0f59 0x26d445c4997932e 0x68c2d685a71182 0x24404681cb03aa) (w 0x11bc4de87e2961b 0x2bf24dec43f13be 0x12ac4584b0f932e 0x2a7458688c49623))) (q (q (w 0x64c3d686ed0f6e 0x16023d6c8bd0aae 0x22b421e8365141e 0x2c3626084b71152) (w 0x200c37787af0af9 0x155c46485e115fa 0x161a589c7ad117a 0x2c5e1c28b158c4e)) (q (w 0x1bdc58cc7ab0af9 0x1bd43b04b1b9016 0x22f42ab8b0c8deb 0x1a123b0c0b70f5a) (w 0x540568b1d8ae2 0x167c23d80db0026 0x2304368867915f2 0x2c4c3b085d90bb6))))))) (q (q (q (q (q (q (w 0x24c04880531042 0x11ee16a8107117a 0x19e43b0c59f1639 0x176c46488c10da2) (w 0x24c04885d90bc2 0x139c5834af9917a 0x1e3c2378473087e 0x2be42c087b10de2)) (q (w 0x5405680ab07c2 0x2bbc45680db0026 0x208423d88b1094a 0x155c039805700a6) (w 0x41c05b87ad117a 0x2b3c1b28a0e88f7 0x283e15988c48b03 0x1b5433a447b88f6))) (q (q (w 0x178435488c895f3 0x1b5423d85d9117a 0x17842ed88c91182 0x155c2be447b917a) (w 0x12ac58688b0960f 0x2c4e27f86aa961b 0x22e258fc1bd0b39 0x15f258bc59f162e)) (q (w 0x22f42ab8b21954e 0x2341558ad29647 0x29b445c4ad38122 0x2aa433a859f0c26) (w 0x22f42ab80930122 0x2aa602b80550c1e 0x22f42ab87ad1619 0x2c9621e846c961b)))) (q (q (q (w 0x11ec5918b0d1189 0x279a23dc0b70f5a 0xd9452e4b0d954e 0x130c45888a9087a) (w 0x22b405b8557095a 0x1eb423d88990972 0x1b44464447b917a 0x1232562c5e1158a)) (q (w 0x19e2591c3850f26 0x2c9e04980910b5a 0xdcc594c34b0d09 0x2c9c3078505090e) (w 0x15c02a88210d96 0x185c3594b2788f6 0x2440468ab09657 0x2cbe21e846a965b))) (q (q (w 0x12dc45488ad06ca 0x183435384e70982 0x1e3c345805700aa 0x22d2598c7b10de2) (w 0x10f422288ad164e 0x22a445c8b230876 0x1bdc59885ab0b3e 0x279c5754b238f56)) (q (w 0x176c46085ab1152 0x22f42ab8b230afa 0x2aa44544b238f5a 0x147c45a4aa98b56) (w 0xd942358b2789d6 0x1e3c25b88ad087a 0x17842be87b10de2 0x155c3d68b231192))))) (q (q (q (q (w 0x2302591cafb117a 0x1ed44058aa91656 0x17842be87ab0dee 0x1a2c3d685571192) (w 0x2aa659188cd117a 0x11ac30684e70d4d 0x1bc43da878f162e 0x279c3d587b10dee)) (q (w 0x22a4456843d06ca 0x15c02a84c1096e 0x1a2c3d688bd0aae 0x1bc65548b23119a) (w 0x3843d8c2991141 0x123c182828f1553 0x1b5c33b86130d76 0x1ec2147c0930122))) (q (q (w 0x1aec07080e7060a 0xa3c4608617091e 0x1e4c3f1880b0d02 0x10f44f387ab0dee) (w 0x12dc44c88a9115a 0x155c46684c50982 0xa3e37887ad117a 0x23023d8c36508d5)) (q (w 0x2ca2562c5db158a 0x12ec1de83770692 0x161c1bd83851152 0x27b433b88b90c26) (w 0x23402b88210d96 0x1ed414780930122 0x2b142be87ab0dee 0x22f42ab87ad0de2)))) (q (q (q (w 0x217c05881028de3 0x39c24747b580de 0x1fdc4e28ace93db 0x1fba562c5570bb6) (w 0x10f44e14b1794ee 0x270e07088b1016e 0x1bc42f81170205 0xe7a591c08f011a)) (q (w 0x217c1e183bb0b52 0x2cc6049808d00e6 0x2cc4599c3651151 0x11ac1ac8b23002a) (w 0x123c3c986f70f12 0x1e4e07088b1087a 0x1e4a598c6911189 0x1e4e45684e71386))) (q (q (w 0x22624e1c5410d21 0x23c04682b3022a 0x1e4c4e188c5166b 0x15a44e947938a7a) (w 0xef24e9c85f1042 0x15c410839f06ee 0x24c046807310be 0x12344e0846a966f)) (q (w 0x270621e838506ca 0x2ce63ca88010fc9 0x542b84b3b95ee 0x1f8c3404b3d8026) (w 0xb5c15e47e38dee 0x15540d38588967f 0x2d0607d8114834f 0x23c04682b31132)))))) (q (q (q (q (q (w 0x1bdc4058a7c9687 0x14f45a18ae68def 0x22723c9c7931687 0x1fd43dc4b45855e) (w 0x1d3a5a4c811168f 0x28543f2474f8fea 0x15043c98b30942b 0x12bc1e047938a7a)) (q (w 0x24c04683930b4a 0x2d2e2ec857a9663 0x1e2e376878b0f61 0x1ee437788110d65) (w 0x1b442cf86768ddf 0x1aca3dcc0930122 0x172c1694b4d9492 0x2d3e1ac83ba8b97))) (q (q (w 0x45259ecb3d0d09 0x228444c80fb094e 0x23c04682a90566 0x18542ae858696a3) (w 0x23c0468b4096a7 0x1e4c25289c29683 0x2d5630e8b4c9387 0x270e4e18b431189)) (q (w 0x1a725a1ca810d65 0x35408b4b579502 0x202c40687d696b3 0x1fca5adc6631017) (w 0x1ffc34c4b5d8bd6 0x12dc34646ed8dda 0x3cc06a8b228fff 0xacc59a88a11132)))) (q (q (q (w 0x1e4c29e8b238552 0x123a4e1cb451386 0xb7434e4b4581c2 0x1a862f586a096bf) (w 0x1e4c5b0c4b70d21 0x2d623c9c9c3118a 0x270e047808d097e 0x15ea3c9c5410f25)) (q (w 0x275c2df4b638bd6 0x2d962ed857c93af 0x15fa5b3c3bb1151 0x161a5b4c3590326) (w 0x1e643ddc7df0f76 0x2db61c28b6b891a 0x130c5994b6f9172 0x2dc615988989667))) (q (q (w 0x28143444b738972 0x2dd61c28490940b 0x1b25aecb5d0d11 0x2a74583470f8e1e) (w 0x1fc254ec8bd0bb6 0x11825bbc6890f16 0x1aca5bcc013002e 0x18741c28b7b94f6)) (q (w 0x2dfe1c28a5496fb 0x22725c0c30b0d69 0x2a342354b239646 0x1f7c3ee4a8d8d12) (w 0x2e0e30985ce8fbb 0x2c8a5c2c1b10b2d 0x1b5c46282af16a2 0x2e1e3778a569647))))) (q (q (q (q (w 0x2e2652b8b490d6d 0x1a0435989f70fcd 0x2e2e2aa861d13ef 0x1aca5c6c2f1064d) (w 0xdb41cf4b8f9412 0x217c03983c10786 0x1e625c8c093011a 0xc1435a4b93939a)) (q (w 0x2e5e1b283a4972b 0x2e662aa85eb159d 0x26ce0c789b303e9 0x185c45c85671179) (w 0x17341694b9b8c3a 0x226407d88a0973b 0x2e860678280973f 0x154410885f1365))) (q (q (w 0x1eec40949b380e2 0x1ea440a86b28f77 0x1fd43d74ba38f36 0x198c37687d88f5f) (w 0x11ac4cc878c8ddb 0x1b5c33b499986ca 0x1e363fa878c974b 0x2d8a4ccc5eb1331)) (q (w 0xe145b34ba78aaa 0x2d9e049808d06f6 0x1c8a5d4c0e10921 0x1b407787110fa2) (w 0x1f363fc87cc8e47 0x2eae013802b090d 0x2eb63408b390919 0x2ebe013814b1475)))) (q (q (q (w 0x29ce2c38a730af5 0x1fa21f0c34707c1 0x1fe438549c7938e 0x1a0450a85868e17) (w 0x2ce44f64a15870a 0x5142724af795ee 0x15542ab89669673 0xd944e389de9763)) (q (w 0x93c3228676938f 0x191418f86c293bf 0x291601c8a449767 0x1a3a3f2c7e50d01) (w 0x155455b4bb58b5a 0x2ede16d8920956f 0xa0c13f814b01b5 0x17402f82fa9773))) (q (q (w 0x144c28a80609777 0x146428b8060977b 0x2d6e5ad89a4977f 0xe143448b170925) (w 0xcac03d83289783 0x17402d860c8653 0x2f0e0de829e8657 0x2f1612e83130579)) (q (w 0x2cf25e3c1b7052d 0x17c3054bc98166 0x5144db46098c12 0x1f62305c2d30596) (w 0x2f2e332869b143a 0x24fa5e6c5550b11 0x17ac4a24bcf888a 0x2f4e2f58bca97a3)))))))) (q (q (q (q (q (q (q (w 0xd641bd84270775 0x2f5e22b868497ab 0x16240c9824715d9 0xb2a5ecc57d0cca) (w 0x189c3594bdb83e2 0x28662d88a1897bb 0x1a6a5efc20d0595 0xfc1e14be19502)) (q (w 0x2f9607388d697c7 0x6825f3c18b0595 0x50c06e4be9830e 0x131c34a4beb8156) (w 0x64c57646958b62 0x1fd43cb848e97db 0x2fbe0f782ca8f2f 0x123b5c7a70ed5))) (q (q (w 0x177434d46df8dbe 0x199454b87da97e3 0x2fd633d857a97e7 0x1c1a5fbc4450919) (w 0x7d2383c0510f4e 0xf4c2e74bf98422 0x1c2e385806c97f7 0x1825fec1e90595)) (q (w 0x1f025ffc5fd0bfe 0x1fd43a647c19002 0x300601f81168e9b 0x300e1c984a90771) (w 0xf023e2c7df0f89 0x19242e74c05807e 0x1672603c3db0ace 0x17c1814c098732)))) (q (q (q (w 0x82e10582529817 0xf8217fc02b05fd 0x9c5f543e187f2 0x68601481a097d7) (w 0xdca1bcc02b06f1 0xac1bb43738056 0x70601c81c086ef 0x37a129c09104a5)) (q (w 0xdc08240df804e 0x40e01b8102820b 0x2752080c0370201 0x7ec11049d58076) (w 0x10601a804083f7 0x3720bac08f02e9 0x9c06d40dd804e 0x36601380d881b7))) (q (q (w 0xdd2110c0930871 0xec1ce43758056 0xe6e01d839a873b 0x2aaa1cfc03b073d) (w 0x169c59644398056 0x299601d8a649557 0x82a5a0c4b31681 0x8345f4420b8122)) (q (w 0x31600f80c497d3 0xf2216c08b0859 0x15ac4ed401d803a 0x10ae045842a807b) (w 0xe321b4c02306d1 0xcc1c5438d8066 0x6ae01881aa8717 0x662077c02f01dd))))) (q (q (q (q (w 0x7c06341998042 0x21e043816e818f 0x29ba0b7c56b155d 0xbc4cf49db8c2a) (w 0x29ce2aa8a72933f 0x12371c6e30009 0x1b9c00246e58dca 0x1637480048dcf)) (q (w 0x142374c70500a1 0x1c2402847038e06 0x1c16388806c80a3 0x55a036c71300d9) (w 0x1d1c13341578e56 0x1c263b2834284cf 0xd0a388c7670685 0x1fa434043438ed2))) (q (q (w 0x1cae3f386808e27 0xd0a340c7eb0d01 0x1ea43cd43438fbe 0x1d963d487a08e8f) (w 0x55a3adc7630eb5 0x20343ce41578ec6 0x1c2640687088ec7 0x1e7a3aac8010ea9)) (q (w 0x200438847679002 0x1da640087e48e23 0x1c7a395c7f50e55 0x1fe439b471f8ff2) (w 0x1cfe3fc873e8e6f 0x1d0238cc7fb0e31 0x1fec3bd47418ff6 0x1bf63f686fc8ef7)))) (q (q (q (w 0x1c8238dc7ed0e35 0x1fb439847218fda 0x1b8e3f686e28e63 0x1ba2372c7d10dc9) (w 0x1f4438246e98fa2 0x1b9e3d386e68e0b 0x1cd2036c7a700d9 0x1d7400247358eba)) (q (w 0x1463ae8050800b 0x6201bc0370031 0x206400c407980f2 0xd601a80188ebb) (w 0x6201cc0390031 0x1d400c403b8076 0x1de03b801880eb 0x623cdc85d0031))) (q (q (w 0x21f400c479d90be 0x1e8643680188f3f 0x623d3c8810031 0x219c00c47a990c6) (w 0x1f7e43880188fa3 0x623f2c8850031 0x223400c47e7912a 0x1fae44880188fd3)) (q (w 0x623f6c8690031 0x21e400c47f590ea 0x6644480188ff3 0x202006c00d0101) (w 0x44040400f801e 0x214016801c8023 0x1060128040803b 0x2fa2040c2310415)))))) (q (q (q (q (q (w 0x6c3ae420b8052 0xd601280348037 0x1e72118c81f0f35 0x20fc3cf475d9042) (w 0x1e7641787a08f37 0x1ea23cfc8430f4d 0x209c3e847a19046 0x1ea641987de8f4f)) (q (w 0x1f9a3e8c8470fc9 0x213c3f447df90ae 0x1f9e42987ea8fcb 0x1fd23f4c82b0fd9) (w 0x20ec3fc47eb906e 0x6642580188fdb 0x1fd62e782110bad 0x16723fcc5cf0c22))) (q (q (w 0x4ba3fdc03b0072 0x3f414c480180ba 0x206622a8684901b 0x207e2b6856f0031) (w 0x2086342818904fd 0x1a12417c1670205 0x1a1241bc4530ada 0x9c141483f8ade)) (q (w 0xc4c35b48438052 0x17ac2f08970908f 0x214e2ab857a9097 0x29f448048578fa2) (w 0x217e2f0857a90bb 0x214c4bb48639762 0x21a60b1812e90cf 0x25bc436c6150b79)))) (q (q (q (w 0x25da438c97712fa 0x219e43388758bc2 0x217443cc30b0d6d 0x21f62ae8b0890bb) (w 0x220601d80370941 0x10742eb87f503e5 0x2ffc2e847f580fe 0x6ec2ce488583e2)) (q (w 0x22262f0890c8377 0x1282446c1f10c15 0xf02448c88106a2 0x4244ac4190842) (w 0x174a557c5370a72 0x111424741e583ca 0x2fa6392899a9613 0x25023bec6e30ef9))) (q (q (w 0xd9c2354c0d8aaa 0xe340028770981f 0x203a608c0330822 0x30564238c138ed2) (w 0x48260bc80f10f1 0x2ad42df4be997d2 0x1da255ac7630f7e 0x191c4a14c1984ae)) (q (w 0x306e2aa85571282 0x44006800f0f35 0xc1c48a479b916a 0x307608f89ae916b) (w 0x1a3a60fc4bf0d21 0xc543864c218b3e 0x108c1cd4c23862e 0x309e40786b2984b))))) (q (q (q (q (w 0x27de2ae862713ed 0x2672614c7790dfd 0x30ae226844b023a 0x1c32616c0fb0531) (w 0x1ada617c8b710fe 0x11343714317862e 0x110422186da9863 0xd943c6846a9867)) (q (w 0x30de3ad8816986b 0x303a61cc6171349 0x15641e74c3b89d2 0x1841a38b38987b) (w 0x121c25d840506e6 0x11442828bab0906 0x2ac4344b398436 0x52c03089d109ca))) (q (q (w 0x86c2288bab1672 0x2ce628286ab0d4e 0x1aa25d5c41d07c1 0x3401c4c3f934e) (w 0x10f43954c418022 0x311621e848e9887 0x158e22085630e55 0x160a623c55712a1)) (q (w 0x155c4b94c4986ca 0x31361b2846e9897 0x313e25883930941 0x256258cc7e31631) (w 0x62c0f94c51887a 0x1b862ad86e098a7 0xe9a62ac55513cd 0x187447a4c5786ca)))) (q (q (q (w 0xd9c3864c5991f2 0x317653d8a6098b7 0x1c4a62fc4150919 0x27c2474c61939a) (w 0x16ec0f1409f8892 0x3196313896a98c7 0x112604b8449091d 0x3ba633c9970d35)) (q (w 0x28e249848d0146 0x1e8a634c00f0fc9 0x1ada27bc4f70dd2 0x3c3d347a39502) (w 0x31ae44e800d0022 0xb7c636c5f70d35 0x1a6c0ff82ba98df 0x75c2e84c7185be))) (q (q (w 0x50c05580d898e7 0x31de0df859c98eb 0x136263cc16309c9 0x1a1263dc4d507d6) (w 0x21a42724c7d88be 0x32062aa872a98ff 0x3112641c43d0919 0x29dc3b94c8581c2)) (q (w 0x322653c8494990f 0x2982223c4470919 0x1eee31783830f76 0x318a645c3f909c9) (w 0x14142414c638306 0x15544b74c8d88a2 0x32461be8446991f 0xe92649c43f08d5))))))) (q (q (q (q (q (q (w 0x31d42434c87990e 0x325e1fc8372992b 0x99415e4c99868e 0xb7c2f9869a9937) (w 0x327e170869c993b 0x32862c3867b0919 0x328e21580510f0d 0x1ad2652c55d0ed1)) (q (w 0x113c2414ca78c2e 0x1542655c50f1953 0x32b604780930f26 0x1ad2657c36515e9) (w 0x199a658c3150c4a 0x198a659c08b0112 0x27143894cb58fba 0x32e652f8b2a996f))) (q (q (w 0x148c6204cbb95ea 0x1e042154cbd8a4e 0x2cac30e8966997f 0x106c1cd4cc18d66) (w 0x13ec2414cc3869a 0x86c17d4cc588a2 0x1a341d98220998f 0x12242a8841907fe)) (q (w 0x1a0220cc6d30a1e 0x332e2378cc98de6 0x333608f811b018d 0x134a3adc75b1011) (w 0x13da667c7fd0ec6 0xe045bd4cd18272 0x7f40f143818c46 0xab40634b7b82f2)))) (q (q (q (w 0x335605480d899a7 0x229a66bc43f09a9 0x336604580850756 0x128466dc42114c9) (w 0x9c015848899bb 0x337e31b85968057 0x33860078011006d 0x7424dac55d1369)) (q (w 0x15ac3e84ce3836e 0x128c2404ce58ad2 0x1ccc4d0819899cf 0x5dc1f9813f0e0e) (w 0x1a6434d8cb3040a 0x27942bd89fd14a2 0x1ebc5a38a1d0fba 0x17ac408880f1026))) (q (q (w 0x1874359861d0aaa 0x156c12c876899d3 0xba61748c6c99d7 0x1caa4d6c1951359) (w 0x15ea676c55b04b2 0xfa41b44cb7996e 0x33be18e82ca86d3 0x10660a4814b0831)) (q (w 0x5762a8815d02e9 0x86c20c80610802 0x106628786a70d56 0xb9c17283ef1945) (w 0x2fe2678c69b0d32 0x33ce16682d10476 0x5f6112817d03c1 0x896166820f05a5))))) (q (q (q (q (w 0x1caa67ac21105a1 0x1ebc2bd4cf7888a 0x10dc2a84cf99006 0x33f61a2839e99f7) (w 0x18267fc12709c9 0x1a9c17982f5080a 0x340659c85050d56 0x2efc03084050d4d)) (q (w 0x182681c2f305ea 0x2672682c2f705f2 0x162a683c3870712 0xa02684c4911726) (w 0x65c5834d0b81aa 0x32a62518ca89a1b 0x2daa687c41d09c9 0x1f8c3fe4d118aba))) (q (q (w 0xd9c1af89ae9a27 0x16742d2839a9a2b 0x191c3614d178b2e 0x346e33d846e9a33) (w 0x20aa68ec2ad0f41 0x8cc129482b8542 0x9401481d103aa 0x156c36d4d1f80b2)) (q (w 0x1cbc0cc4d218ab2 0x12ac5094d239866 0x349e15787a69a4b 0x282c3b4857308d5) (w 0x34ae23287689a53 0x34a650e8d290d31 0x1a6a696cab90d35 0x4ec5924d2f85b6)))) (q (q (q (w 0xfbc5974d31827e 0x188c35c43ef87da 0x34d621f846c9a67 0x1a7269bc7e30fdd) (w 0xcf41e64d399572 0x34f627986989a77 0x124269fc451090d 0xfcc34c4d41962e)) (q (w 0x3516315870a9a87 0x2b226a3c5a70d25 0x7d41684b17962e 0x13ac3d18ac29a93) (w 0x7bc18f82d28f47 0x3536121832e9a97 0x166a6a7c1ef05a5 0x13ac2364d51836a))) (q (q (w 0x13ac34e4d53887e 0x20ac42188269aab 0x355e17882849057 0x35661b28d1b159d) (w 0x10b24d7c35b135d 0x356e1d583a7081a 0x357613084430ed1 0x357e13283090579)) (q (w 0x94a6b0c4df07bd 0x10942e74d63846a 0xabc14188269acb 0x72a413c0270052) (w 0x359e0db8bc71ac6 0x12826b4c43d0921 0x338a6b5c0fb095a 0x940148ce38b4e)))))) (q (q (q (q (q (w 0x1b4c3534d6d9056 0x9e423984e71adf 0x15ec2ec88430f4e 0x2e641b289e70fce) (w 0x16b42d880191066 0x1e7c2aa8a0b147a 0x2c00380091ada 0x35b636b868e9067)) (q (w 0x210c3d380fb1a39 0xa6400480070016 0x311441d4d719056 0x20ac14c80e11ae2) (w 0x20cc6b68d1e9077 0x44a419c827109e 0x342268fc293098a 0x16b46b14d71870a))) (q (q (w 0x9401481cb03a2 0x9c0128d1f00b2 0xab4411883b1056 0x209c42788430f4e) (w 0x1e5400480070016 0x153401540299066 0x9460f84bf022e 0x210c3d38d1d004e)) (q (w 0x960058009000e 0x943f288431a4d 0x2400380290fd6 0xc4438640078016) (w 0x2e36686908013 0x28fc2164025896e 0xa60d181d0804f 0x1ad2015c0e11509)))) (q (q (q (w 0x33a400c40598c4e 0x208e07f829e8a9b 0x209e17384f10d39 0x55e08e830902ad) (w 0xaea415c0e51889 0x168c527483384ca 0x210e0af81029077 0x17dc427c2e50d35)) (q (w 0x2a1636386c2947f 0x26b268ec0ff0531 0x1a9a4d6c36706be 0xc4435c4d1f8d92) (w 0x1b4c5de86aa9ae7 0x180c3ae89a705f2 0x1fec3cf4d75800e 0x1aaa6bbc6130c3a))) (q (q (w 0x3443d04d798d92 0x35d43f282b30502 0x1c3ae89a705f2 0x159c323859c9aeb) (w 0x35f60a381309af7 0x4ba6bbc0071aed 0x8541294d7f828a 0x360e1fc83de9b03)) (q (w 0x155c69bcd370d11 0x32d665a87f69b0b 0x276a6c3c40506e5 0x51c16749a99352) (w 0x1c4dc4147829e 0x269e00389a6859f 0x1824dbc007136d 0x1c4dd4061800e))))) (q (q (q (q (w 0x26ee0038a3a9373 0x2ee251dc0071565 0x1c5ff4ab3800e 0x182e003860a9773) (w 0x2efa5dec0071779 0x1c4484bbf800e 0x1fee00387fa9123 0x220201dc0070075)) (q (w 0x1c01c4881800e 0x1e600380788073 0x1d201bc007006d 0x1c03b4075800e) (w 0x2236003888c80ef 0x3102442c0071109 0x1c20c4bff800e 0x30fe0038c3e8833))) (q (q (w 0x32f2620c00719c1 0x1c6824cbd800e 0x340e0038d0299c3 0x111a003c0071a01) (w 0x92c38644478676 0x24404681ca9a03 0xd9401288ac9a0b 0x16243db8a3d0af6)) (q (w 0x36262ec85550c26 0x11dc26f849708c1 0x175c3428353015a 0x22b421f858088c3) (w 0x13943ae879b019e 0x1184341856d0b8a 0x7cc14180b7130a 0x15c1788b8d035e)))) (q (q (q (w 0x1c4037805500e6 0xc7417d44618bb2 0x1a1223bc05500a6 0x15bc0c585d71ac2) (w 0x118423b81c1002e 0x22a403880730d86 0x169c45c85550b62 0x183430886ab0386)) (q (w 0x1a2c2d6805500ae 0x16c44548d890f26 0x11860d185a71172 0x36223bc61511ed) (w 0x59408144978296 0x1e8226fc2970536 0x22640078011001a 0x2c6058882e930b))) (q (q (w 0x1b8a687c4511a1d 0x160a6b0cd5d04be 0x1fa26c4c0230042 0x2284007800d0022) (w 0xd8e2fa83629b17 0x1aaa0dac1b50b2d 0x26ea6c6c9a705f2 0x363e35586a705ea)) (q (w 0x134c0a9813917d1 0xbcc3544be989b2 0x363c28a8bbd1376 0x363e0a081309377) (w 0x182618c44b1861 0x20526c8c407029e 0x46435d8cd70eca 0x205616582d1060a))))))))) (q (q (q (q (q (q (q (q (w 0x32864f48a771941 0x1a742f882e10dfd 0x1bac3ea4d938d32 0xbb417780609b2b) (w 0x17526ccc27f1b2f 0x265464b4d9b83e2 0x36762ed85bc992f 0x24026cfc2f10595)) (q (w 0x1cf40d54da185b6 0xe24187806d1b47 0x294452b86b91ae6 0x20c36a88c10c3a) (w 0x281c3fb89cd10b6 0xd642bf81770fde 0x295c35c8b67061a 0x1b54460861d14a2))) (q (q (w 0x27343f88a3d0aaa 0x1b63f78a070fee 0x33f61e08cfd0785 0x24c04680730b5e) (w 0xa526d2c5850916 0x2f042c580e10346 0xc146d288a9070a 0x1fdc4e685550d6e)) (q (w 0x1a1c03686b10db2 0x29f445087ef140e 0x1b634487ef140e 0x32b214ac0d50905) (w 0x6f40e9406d80da 0x45c05481050eba 0x1bc5698899022a 0x2b4e048808f011a)))) (q (q (q (w 0x2341e083c3068a 0x1b445c848b0126 0x1b603688b90b52 0x120402b8b2906e5) (w 0x311421d88ad0f26 0x1a243f78a77091e 0x2a4082406d80da 0x99a6d2c117022a)) (q (w 0x38414c42678dca 0x1b435b83050dcb 0x228434487ef140e 0x1a243f78a0714fa) (w 0x369e5038a2a80db 0x20dc34284550eb9 0x36ae27588ac9b53 0x36b62228c130d6d))) (q (q (w 0x32b26d7c5251161 0x18fc3dc4db18956 0x361e1a58d868f73 0x15ec6d9ca3d0f29) (w 0x10f41c28365091a 0x13046d788ad1152 0x20144d04db5896e 0xd2c1b94db7938a)) (q (w 0x36ee09684e49b73 0x32b42f586d31191 0x36fe5cd86b29b7b 0x163c1bd8a571171) (w 0x24c04683c30776 0x370e1a583769b83 0x37044e688131b7d 0x370436688cc9b83))))) (q (q (q (q (w 0x15c2318dc3195a 0x232467488cc9b83 0x23326e2c6d30d9a 0x281c3668dc79b7e) (w 0x154c1b2857b0f56 0x32b46de8dc11152 0x36f436b88c09b7b 0x28cc1b94dbd995a)) (q (w 0x36f445684810696 0x36f602b86830f26 0x37064e288051345 0x37a6e4c2ad18d5) (w 0x11ba6e5c4c70976 0x37c1b284b315c6 0x372c45480b7115a 0x36f425b805304d2))) (q (q (w 0x121a06fc7b30de6 0x2b8e34184bb1b72 0x304237843d1621 0x22b41b287b30de6) (w 0x1e4c6de80df15c6 0x131444c40df80ae 0x36f457d8dbd01be 0x12ec2d88b3681bf)) (q (w 0x1adc4664ae39b7a 0x273423083051026 0x2a42c58ae90532 0x341424381a30382) (w 0x17642bd8365115a 0x1e4c341855300e2 0x15413481a11b7a 0xe142b7856d0eba)))) (q (q (q (w 0x371435341c19172 0x2e6457544618f26 0x36e40e084611192 0x15c2b68ae31152) (w 0x22c445c80df1b7a 0x22f43d68b648383 0x1a9c34581d488c3 0x15ec5cc85d91192)) (q (w 0x129457788a9115a 0x70445c81a1095e 0x37c23085670ade 0x244046805504d2) (w 0x37e6de87930aa6 0x36f20e0cae11191 0x2bf40e04ae18956 0xa3c23089c5100a))) (q (q (w 0x183423d828105aa 0x15402b8567117a 0x197c6de87930aa6 0x2b8445880df113a) (w 0x7046e288b88383 0x22a42d881d2851f 0x295c52883850346 0x2e6c5c08811168e)) (q (w 0x70445c8091011a 0xbc44528ae11162 0x22743c9828f0d56 0x36d4466446181be) (w 0xa3c35385d908c2 0x22e46de87930aa6 0x13046de428f8382 0x13ac28f879a88c3)))))) (q (q (q (q (q (w 0x1c403780731582 0x233423088a90aa6 0x23242f588b919d2 0x1d720e0c1c1051e) (w 0x11ec067856f0ada 0x36e40e088ad090e 0x15c06f889d08c2 0x37e6de87930d06)) (q (w 0x70604980911749 0x7042e186d70cf1 0x24457088b10de2 0x37c4608dbd0126) (w 0xa3e21e8b6c8383 0x37c46085ad0381 0x706275869881bf 0x24433986bd0cf1))) (q (q (w 0x17ac56644618126 0x37c46283590aa6 0x19e63678cac8b87 0x170c46085af08c1) (w 0x170e1a5805706e6 0x36e2378c5eb157d 0x36ac3cd4abf80ae 0x287434c851f096a)) (q (w 0x1cc2f586890fe2 0x37c462807100de 0x37c5ae88c49583 0x121c2b3847a959b) (w 0x13ac56488ad1172 0x29dc28f879b088a 0x149445886890fde 0x1cc56088a9159a)))) (q (q (q (w 0x2314341807100de 0x2c9c5ae4ac181be 0x1a0c5608481115a 0x22a2560c0df118a) (w 0x2b0446084610b5e 0x18fc5b744618b86 0x1e6c33a84450c26 0x149428f86cf1162)) (q (w 0x244038806f00e6 0x230423085530126 0x1a22230c5c31582 0x1e6c22285c3962e) (w 0x1bc039851f1b5e 0x2b0606f88c500e2 0x15402b85670c1d 0x15402b8610959b))) (q (q (w 0x2c9c25a88ac95c3 0x1a243f88a1d0d32 0x22a406f88c50bb2 0x1a5c56688b91582) (w 0x1184570867908c2 0x2c8c65644618d2e 0xeec24f8b348cf3 0x33a446086791b86)) (q (w 0x23402b85671172 0x233403688b10126 0x19e606f88c508c2 0x22e41688adf13ed) (w 0x313c5f58c6b0606 0x7d407a81110192 0x15402980730026 0x23c046807100de))))) (q (q (q (q (w 0x1b445886970d06 0x2b0645e80df118a 0x288416a88151149 0x1acc4078a1d0d3a) (w 0x274c4d988b90c4e 0x13ac15988991582 0x231445e88ad087e 0x2c8c460481581be)) (q (w 0x205424083591976 0x1cc28d8cad0f36 0x22c4341807100de 0x231423088cd00da) (w 0x19e633c88bd01be 0x2b5240aca491b7d 0x29f445049b381be 0x1d7425080fd13a7))) (q (q (w 0x159c2b7856d073a 0x22b456785e1117a 0x28f45038abf0902 0x1cc4d987f10fde) (w 0x1b445886830aa6 0x37c4628461119a 0x229233cc6791152 0x8141f982cb1846)) (q (w 0x15ec2be82d5027e 0x17642e386990d36 0x154c42d8083103a 0x151433a49b3860a) (w 0x189c45e89b3157f 0x1acc35b8a610c26 0x1fbc51e8a1d140e 0x33a434488c10fe2)))) (q (q (q (w 0x19e404980911172 0x37c4628461119a 0x1eb42f08b2088c3 0x19e42308567117a) (w 0x118606f88c50aa6 0x1a6233cc4b51b71 0x17842be49b389de 0x11863c984609583)) (q (w 0x1a9a566cdc71181 0x13942e28adf8a8a 0x15bc2b6875d0156 0x1a0c243848108f6) (w 0x171623088c90f26 0x2282570c5fb1609 0x162c57281a30536 0x22a44588385088a))) (q (q (w 0x2a42a984b50946 0x15b43ae80cb1132 0x29dc3fb89cd0ade 0x159c45c86890fde) (w 0x1e4c240848708f6 0x1e6c06f88c50d06 0x1bc03880730b8a 0x171602b867908f7)) (q (w 0x19e634489cf0afd 0x36e41a58ad31721 0x1714245805708f6 0x2bd2569c0df118a) (w 0x16843f888c1147a 0x11ec6dc83590d12 0x2b4c06f88c500ae 0x6240c68d0495a7))))))) (q (q (q (q (q (q (w 0x11ec1a58ad30ae2 0x2d444624189917a 0x6260c488b101be 0x33c44c82b118d5) (w 0x6242b7875d0196 0x11ec1a585c50906 0x1a0c038806f00e6 0x62606f88c50f26)) (q (w 0x231223dc0c9021d 0x22722b8c0df15ce 0xacc157889908f6 0x230454e856d0eba) (w 0x15c414d818d0b5e 0x1fc451e808f011a 0x11ee06f88c50d12 0x11ea2b8c351073d))) (q (q (w 0x2341de83bb168a 0x10f402b8dc30126 0x22c434487ef14ee 0x37c4628189115a) (w 0x11ee03985850ae2 0x29dc23d8ac91151 0x22c421e86890fde 0x37c4628189115a)) (q (w 0x15c61a8839c88f7 0x171614180a91565 0x1b5446688151181 0x11844648cad0a4a) (w 0x205623d80df118a 0x1a9c68f86d51599 0x12a44548acf0bb2 0x118446487930aa6)))) (q (q (q (w 0x281c3f88a3d08f6 0x22b440a86890fde 0x11ee06f88c50312 0x230240ac5db1641) (w 0x1e4c2ec85db160a 0x159c45e84611192 0x154c590847b1172 0x159c3d680df118a)) (q (w 0xeea06fc47b1172 0x24c04683c30b1e 0x22e402b81891b86 0x3512049c0df08f6) (w 0x1acc37f830f0622 0x32ec46647ad8d6e 0x32b436a86c91182 0x37c04988a906ca))) (q (q (w 0x11ec45c8567117a 0x11844648189115a 0xacc5cf88b08127 0x37e03682a9166a) (w 0x2cac40887af153a 0x17bc56741898b6a 0x13a44cd86e10e02 0x2a3431180bf0176)) (q (w 0x207421f86b308de 0x282c51e885b0106 0x1a243f78a070fe2 0x2f5c3cd446186ca) (w 0x1cc187831108c2 0x1adc049807100de 0x128c44c88a9115a 0x1fbc50384ad0952))))) (q (q (q (q (w 0x2c0a230c0df0d12 0x1b94622447b85e2 0x1fbc53b84b5115a 0x2f0a54ec3050d12) (w 0x24c3428da90f6a 0x2b3452c88b8959b 0x1a1c54e88a90992 0x1fdc4e68189117a)) (q (w 0x62618288b10d12 0x11bc390844901dd 0x10f462283650e1e 0x12e445488ad1b4e) (w 0xc440c481070986 0x118445886b7061e 0x282c42d80830512 0x1fbc53b8a070fe2))) (q (q (w 0x274c46080df0d12 0x233434487ef140e 0x11863c986a68313 0x2274178832d0531) (w 0x11bc07088a10182 0x29dc379848f13da 0x1c403787ab0f66 0x2bc445c44c9887a)) (q (w 0x15ec2c185550326 0x14ec58983650992 0x244046806f00e6 0x130445484610bb2) (w 0x12ac45884c51132 0x24665684b7115a 0x22845c682a318d5 0x1c403780731556)))) (q (q (q (w 0x169c34744c99132 0x22e42648d1893a7 0x13262ab8555117a 0x31ac45ec0c10b01) (w 0x1764038806f00e6 0x22b4458843d1152 0x34645558b8c94b3 0x1bc02a80570c1a)) (q (w 0x15652c87b900e2 0x132402a8db51171 0x131444c80910d56 0x32b425584b70982) (w 0x15623085d90f26 0x38408780b71ab1 0x28f45058a77188a 0x23c04687f10fde))) (q (q (w 0x22a445686890bb2 0x12b426184b91162 0x15446282b31132 0x1a1202accad08c2) (w 0x1b240c4405788a2 0x15436a86d3118a 0x2cc44cc88a880ab 0x1b5c4608dc51172)) (q (w 0x10fc02a88c91b62 0x231428d879b09d6 0x1bc03988b116e2 0x24602a88c900e2) (w 0x43e18786310d69 0x216c0418a611336 0xc3c188899a8313 0x28b2230c85b0106)))))) (q (q (q (q (q (w 0x123a264ca77140e 0x33a445c479381ca 0x1b3446687b99556 0x2304516c0551192) (w 0x29665b888c50dae 0x262254ec45d0d09 0xcba52cc89914b2 0x61c0c282d30536)) (q (w 0xb4a555c07100de 0xa0a566c32f0316 0x138406d875d1556 0x1a1422f845d0f6a) (w 0x1bc29d809300a6 0x2aa424747b580e6 0x1adc4088a7913da 0x1ed4452832d0616))) (q (q (w 0x122c44c807100de 0x118c0388dc90d62 0x226421e807300de 0x10f43c547b58122) (w 0x2aa618e82988f17 0x200a555ca21114a 0x22840708aab186a 0x1e2c3ca89ed091e)) (q (w 0x232426088a9164e 0x24421e889900aa 0x1ed44668a59195a 0x2322048c899141e) (w 0x2dda3c5c055164e 0x231426188a9087a 0x36bc0488cad098a 0x17642e7478b8f16)))) (q (q (q (w 0x1ed62698699078a 0x124405b80e10221 0x23c0468b67164a 0x1fbc53b87f11416) (w 0x10f45464a0f8d12 0x1e2c36688c514b3 0x2446d78b331557 0x228456c8b2c95a7)) (q (w 0x283c45c4ad98552 0x2aac1ac8ad315b2 0x36bc21e86cd118a 0x34023c5c78b0122) (w 0xb9419b4a0f8492 0x207439686ff010e 0x21e02a88c90106 0x1544648b270f15))) (q (q (w 0x229408c82cc8e5b 0x35545108cd705aa 0x146c197879b09d6 0x1c403780731682) (w 0x24439680551192 0x2345a281148f17 0x372555c43d011e 0x14c08b81150152)) (q (w 0x1e2a029c08f011a 0x22c23c5c767143a 0x203c53c878b1556 0x1cb446686b71022) (w 0x23123c5c091098a 0x2334188878b1532 0x62c3ae4aab8e5a 0x1a14270845d05a6))))) (q (q (q (q (w 0x22945a082970a76 0xc14186830b1142 0x14c08b80c90f16 0x2340378073098a) (w 0x2442318093011e 0x2312029c72d119a 0x1cb4466805301be 0x13cc1b0846a8127)) (q (w 0xea42f9802681bf 0x28743ba8a070d36 0x1a243f887f70fde 0x1d7c0434027870a) (w 0xc142d188c10496 0x1a245e38b2d146a 0x7445080271172 0x1e0437f82e50552))) (q (q (w 0x41c041881d0df2 0x231455580551192 0x22c439688cd00a6 0x24c26188a9095a) (w 0x287463640278122 0x2b52043c2e50fe2 0x168c596475d80a6 0x189446082a91142)) (q (w 0x11840c486b51172 0x9c04387010e16 0x2aac42d8083103a 0x23143f784c9140e) (w 0x233402a88c900a6 0x12b4458843d0e5a 0x9e3ae80910126 0xb9c029c4f50d39)))) (q (q (q (w 0x282c06f80268107 0x1d743f88a1d0106 0x130c45888a9087a 0x23240488093095a) (w 0x554247402780aa 0x2dcc46240878d6e 0x9c4568cad096e 0x24e2228ac88123)) (q (w 0x1b20c4cb511161 0x62401388ad16e6 0x2622036c027115a 0x28b445041898f72) (w 0x22644e18c6b0542 0x231436b88c10312 0x1c4037807300da 0x9c45680551192))) (q (q (w 0x12e45ac40558122 0xacc1578899113a 0x9c456808f011a 0x15446686cd118a) (w 0x17ec35340278122 0x1b61a6839c80ab 0x9fa037c5ef0dfd 0x1ce16a80718326)) (q (w 0x17842ab8afd0afa 0x23e18886b6811b 0x1ad2048c3671519 0x2fd4235418996ae) (w 0x11865a486b8873b 0x1fc42aa8a3d0af5 0x1cb60c98b20895b 0x2f323aec5570bb6)))))))) (q (q (q (q (q (q (q (w 0x1d7e31886b50456 0x1e523c5c5571029 0x1ce40d547b98ed2 0x20566ca86348e73) (w 0x20762ad81770af9 0xe7242dc1af052d 0xa121ceca0b147a 0xb54696489981aa)) (q (w 0x22860f885d0913b 0xeea452c4bd0905 0xbc435748a99482 0x22c621e8998915b) (w 0x36245cc2dd0d35 0x3ec14d40d98026 0x231618e82969183 0xa5a464ca0b165d))) (q (q (w 0x3c5ff48cd972a 0x270e0138a449313 0x1fea516c1b712d5 0x9c0068011001e) (w 0x210e05788429483 0x1e7a522c9991205 0x9c007800d0022 0x2b4e2b38ce49557)) (q (w 0x314a036c41b00d9 0x7fc6314ad58472 0xda619e836883ff 0x366a56cc4a31955) (w 0x15ac0dd4ae38ade 0x224634188908377 0x1fd2573c55d1629 0xcfc60847f5884a)))) (q (q (q (w 0x2bae2ab8d9c95d3 0x341a577c841185d 0x844d64af18066 0x2bee33e8d60935b) (w 0x195632a807f0cad 0x195e013814300c1 0x218a581c5e51a19 0x9c4c448638b6a)) (q (w 0x2752588c2411313 0x8d40e94b1582ca 0x17642e7884a962f 0xf041ff83769647) (w 0x343f34b27877e 0x2cb6013800f0022 0xee626085b10771 0x2cc6191864f0d85))) (q (q (w 0xa5a599c14b0605 0x31845a94b358366 0x2d060f582ca966f 0x2d162aa83650de1) (w 0xebe1d783b10811 0x11de47c847711e9 0x31025a8c5550af5 0x23b25a9c027001a)) (q (w 0x23e447788f51732 0x2d76057812e96b3 0x1a625b2c5eb1245 0x10f455b4b679a26) (w 0x2dc61c28a7296df 0x155c42f4b7386ca 0x2e3643c88ea90bf 0x134c11784130fa5))))) (q (q (q (q (w 0x281c3b186b70d66 0x1f4e50e8d2e8827 0x34bc5c8ca8110f1 0x2e6e3138a72972b) (w 0x1aea5cfcb43158d 0x7425d2c769101e 0x1e346494bd78362 0x2e045408d2e97eb)) (q (w 0x1bde37b87fc97ff 0x1a62608cce911f1 0x3c403a46f78dee 0xc4c12e829081e3) (w 0x200c3c68b2e8523 0x30d601f83ba985f 0xb42627c62711ed 0x15545674c53824e))) (q (q (w 0x2d760af8b5c98c3 0xe6c631c0150205 0x32ae07e829e98db 0x124a4fac5a913e9) (w 0x2e4e1c289db1726 0x32b60138d8d0d4d 0x174c2b7823b03e5 0x443ce4ce58b9e)) (q (w 0x1e76013800f001a 0x17542e7823d03e5 0x340088d749a03 0x140c2724d05804e) (w 0x18742308a509a0f 0x1ae45a48bcc88c3 0x143428880608d73 0x12d41b94d0d804e)))) (q (q (q (w 0x12426acc483090e 0x2a40804c87990e 0x166458a85968203 0x174258ac0270536) (w 0xa1a6b0c027134e 0x365610d8d758432 0x366e10b814f0601 0x365a6cecd0b0506)) (q (w 0xc344be4d97804e 0x101420384869b4f 0x2c4414f4da98d06 0x2abc3f24dab8d86) (w 0x9c29c8537001e 0x14e429b800c955f 0x31a2557c027155e 0x1aa2634c0270022))) (q (q (w 0x36be0138ce11aea 0x3672560c5571581 0x67401b4d9d81aa 0x36c622984550506) (w 0x36d622784a70909 0x9c283850300c1 0x3c01d859a8a0f 0x9c4c4800d0022)) (q (w 0x36fe1c8859a9b7b 0x35f26e2c5a10c82 0x35f616882cb02c2 0x269a167c027059d) (w 0x9c4db49a7804e 0x1860138060936f 0x1024eac02713a9 0x9c4dc4041804e)))))) (q (q (q (q (q (w 0x28ee0138a3a9373 0x2ee25d7c027175d 0x9c3054bb9804e 0x2ef60138bbc8c17) (w 0x425dfc027177d 0x9c0064011804e 0x3e013800e801b 0x2212446c0271119)) (q (w 0x9c59c4885804e 0x106601384189673 0x310261fc027187d 0x9c65e4c41804e) (w 0x33860138ce0997b 0x1a681c0271a05 0x9c4dd4007804e 0x36360138d8c9377))) (q (q (w 0x36426ccc0271b31 0x32c4524027804e 0x18ec31e800c914b 0x28265048b809b23) (w 0xb2a6e3c61714e1 0x3546d84dc983ce 0x1fb40d7829b09be 0x36c6227845508a6)) (q (w 0x36c46e5c2af11e1 0xaa44834db1889e 0x36c62278db11b9b 0x155c57e85e113ad) (w 0x26ee36a89ba93af 0x1c326e7c3590911 0xbcc0304dd1878e 0xa126eac2f51ba7)))) (q (q (q (w 0x5840984dd781ae 0x194c3614dd985a2 0x37762878d1e9bb7 0x16fa0f6c1ed001d) (w 0x203c3e0872b0572 0x30942cc42b99022 0x18146704c258b2e 0x378635586a71bbf)) (q (w 0x21f26f1c19d04fd 0x3382377c6270dde 0x377c35486a70a2e 0xacc46f4ddf9476) (w 0xacc15488d09bcb 0x16c425d86929bcf 0x35e62878d789bd3 0xa025fec2f317f9))) (q (q (w 0x35043444deb81a2 0x18b46a24d41887a 0x351621e8bac8c5b 0x18f46f6c24f0ce5) (w 0x19443298b529bdf 0x37ce19182969be3 0x37d625c8d0d0905 0xda20bc4170735)) (q (w 0x94a6fbc56b0ad2 0x94e0e981d10426 0x1fb26fcc339079d 0x37ee008800d001e) (w 0x1c0a6fec14902e9 0x190c5a94dff8e62 0x19245a94e018c82 0x90c0074e038c96))))) (q (q (q (q (w 0x1f7a702c42502d2 0x90c703c00d0022 0x37da704c169084a 0x8842a84e0b81fa) (w 0x383e1cb859c9c1b 0x208a704ce051c11 0x383c01b4823864a 0xa7c6558df11bee)) (q (w 0xe5c01d48239046 0x37c61ee85ce9957 0x36fa708c0f70539 0x150424046518ca2) (w 0x42c2404dbf8a8a 0x6cc14e410b890e 0x385616e8bf09c27 0xaf2542c6451509))) (q (q (w 0x127c0dd475b8eb6 0x208e0df829f1046 0x30726efc6c71bbd 0x3546da4c1d8236) (w 0x385e0cf82869b6b 0x120c2018bbf19c2 0x129e2538db501aa 0x2f5a70cc2650fc5)) (q (w 0x10fc4a64bd7833a 0x139270dcb2f08d6 0x38762288d0f07c2 0x181e17b86070d51) (w 0x381a59bc55d166d 0x13ac4ad4e07801e 0x365c6294e1f92da 0x4fc10184f698a7)))) (q (q (q (w 0x198c34d86990852 0x1f742f582038cca 0x1a243f887f7143a 0x118c118801b0996) (w 0x1d403c8c690c26 0xa6c6c5442980ee 0x2b4c3cf4e21854a 0x35de6bb861d0c2e)) (q (w 0x23a2711c2f500c1 0x238a712c8fb0552 0x1fc434489110546 0x38a66ea86ae9c4f) (w 0x38ae4a98af512a1 0x252c4a18cbb1289 0x260c65d89749c5b 0x297c2bd4e2f92f6))) (q (q (w 0x1a12719c6b71c63 0xe1449a4e358ad6 0x189c6884e3792d2 0x25a44b88e371a23) (w 0x2e6a71cc95312fa 0x25a44b889531c6e 0x25ca5cdc84b12fa 0x1ebc51a868910c6)) (q (w 0x389a71dc6b71022 0x31944b949fb93f6 0x1a244e7886698cb 0x218a4e7c9811306) (w 0x25ac4bf805914be 0x16bc1b94e2792e6 0x246c21e89189c7b 0x251421e89529c7f))))))) (q (q (q (q (q (q (w 0x390e2ae85889c83 0x23c447b89db11d9 0x2bd44ba4e4591ea 0x392612b8a689c8f) (w 0x25ea725c84b0af5 0x391e51e8e4b1c8e 0x19e2725c3b50905 0x2c2c49d4e4d8326)) (q (w 0x4ba585c95912de 0x33a44914e4f8286 0x1f403f832c9ca3 0x270c11d81909ca7) (w 0xdd272ac169001e 0x389c4c04e57802e 0xc145d886791c4f 0x6745dd4e598326))) (q (q (w 0x6ec2d88e590d5e 0x3c12185cf0a3e 0xddc17f81691caa 0x395c1d6801706b2) (w 0x8ec2e84e558a3a 0xac44694e578486 0x17463f4e59924a 0x3954341837705fe)) (q (w 0x245263fc0170026 0x39340e54e558552 0x2b8c5d883051c4e 0x396e72a89809c9b) (w 0x379c48882a711c5 0x146c08281131cbb 0x4c72688ad01ba 0xc6411a831f1386)))) (q (q (q (w 0x25ea06ec169001e 0x41642589750bb6 0xedc2d485b101b9 0xbfc1ba805d076a) (w 0x147400b835906ee 0xc8400740dd98fe 0x7ac0c84c7f863e 0x17472583729c9b)) (q (w 0x4c70e812f1c9e 0x1ec06e8451002e 0x397e2b78e569c97 0x32ec4bd4e4b9c96) (w 0x2e4e0738b929cc3 0x255c4bd88e51226 0x398e49c897512da 0x14740b48e4b001d))) (q (q (w 0x3742288e349c97 0x23fc15089149ccb 0x244a71dc3591c76 0xd647138e3b0552) (w 0x39947138de71a16 0xc6418f830506b2 0x1abc28e8169001e 0x392c06e8e1d058a)) (q (w 0x25f46e088669c77 0x37064258e3311fe 0x25ec35b85db1c61 0x16b46e0898312ea) (w 0x38ec71a88211762 0x1abc228830506b2 0x3c18f8e1d058a 0x392c28e80dd02d2))))) (q (q (q (q (w 0x14740b4800f1cbe 0x17402f830081bb 0xecc1ff83789c77 0xde400a88009c97) (w 0x219c4c14e5f86ea 0x3996674897890cf 0x1a6a733c9971a5d 0x2bcc4bd4e699096)) (q (w 0x117c03b4e6b92ea 0x393c08b4e6d88ba 0x152414d80af0206 0x19d435f83290a36) (w 0x8d411f82431c96 0x1ec72f83b7076a 0x1a2472387f09cdf 0x2d7405581129c8f))) (q (q (w 0x15440a08175025e 0xedc1da8e4b0db2 0x16c417f84e51cbe 0x139428f807b1cbe) (w 0x393a0a0c2ff1cda 0x39bc0a041758156 0xbfc06e8e6d09ca 0x393e35f86a68283)) (q (w 0x39be4bb8af512f9 0x25e2738c981154e 0x28d4344897315e6 0x39c435b88110f5e) (w 0x2be42d48bb115e7 0x90c725830506b2 0x5047278e5f046a 0xbfc06e8e6d09ca)))) (q (q (q (w 0x35fc3574af980f6 0x397c57c85a51792 0x39b4272814100f6 0xdda0a0c2ff01ba) (w 0x2006008800d1002 0x2be622e845f00f1 0x392e0b4851f0659 0x1a2462541418282)) (q (w 0x2bcc35b8811146a 0x27a44ed4a359cb6 0x25644b7893b0f56 0x393e4bb897d10ce) (w 0xabc72dc2a11221 0x4b459480769cbf 0xbfc06e8e6d09ca 0x16c463441418282))) (q (q (w 0x215c4e287f70d12 0x2cb41ba87d10bc2 0xd642998011001a 0x16bc1ba4e6d82d2) (w 0x39d628e80111ce7 0x39de01b80390535 0x343e88cbb0031 0x14747038e798022)) (q (w 0x39b40b483591cea 0x2ca622e8b289cdb 0x39b606e81411cd9 0x39e47384e75960a) (w 0x1a9c35f81690a3a 0x50406e83591cea 0x39b435386d31cda 0x25d4313896c8283)))))) (q (q (q (q (q (w 0x39d61a2839a9cdb 0x2afa73cc1751c39 0x5d46624abf8a86 0x90c11a8abf1c3a) (w 0x5040b4851f065a 0x39e673c84829cf7 0x291a73ec3ad1ce9 0x15a470e8077015e)) (q (w 0x33c03b4e7f8b3a 0x37041da836d0906 0x38bc73f8bb10b66 0x1fc73e845106b2) (w 0x370425b8e789b83 0x90c11f8e7b0a36 0x374182832d0652 0x147c0a0816908a2))) (q (q (w 0x39e65b8896e9b83 0x260c4ac893b10ea 0x155c2f08e329cf7 0x23d2719cb2d0fa2) (w 0x15146464c4f989e 0x370470e86a702ea 0x22026e0c14102d2 0x447194e7f894a)) (q (w 0xc6418e851d1c0e 0x15a719c30506b2 0x147c19780770696 0xb1435781691c66) (w 0x370406e8e1d025a 0x1fc19340578282 0x157460980588283 0x2cfe12b8b3e9b83)))) (q (q (q (w 0x38fc48d89ed11a5 0x235c5c989449c67 0x24f4482892b1282 0x17744be4b939286) (w 0x2d245734e8192ee 0x3a1602c83851d07 0x2daa743c5c50535 0xe1421e855d0c2a)) (q (w 0x24ec4be895912de 0x38dc24a4b6b92ee 0x8740304e8992a6 0xbf606780cd05fa) (w 0x249447d82570579 0x25f470a88fe9d17 0x18744914e1592ee 0x38544c14e8d923e))) (q (q (w 0x287450386b71252 0x36ea70ac7f10fde 0x3420e8dbb88be 0x1f9454c87de9d1f) (w 0x3a4e5a480589d23 0x3a5612181e519c9 0xddc341805f1a01 0xbfc400801109ca)) (q (w 0x370c02f8ce49003 0x3a5440087f5084a 0x23ea3fac2ff02d2 0x64c2d8867913f6) (w 0xc8c35f86a705fa 0x114445282350476 0x8fc14d42fd819e 0x39944b548018152))))) (q (q (q (q (w 0xca24fdc98112fe 0xbf422884831002 0xf6403b83b50906 0x3a544ca8c970aa6) (w 0x11441ac82431cae 0xbf606e80570fea 0x392a194ca9918d1 0x3474842fd85fa)) (q (w 0x90c4ca80768feb 0x1a0c16484e49003 0x19724cac5cf0ba6 0x1e474885ab0b4a) (w 0x1b04212801106ea 0x5a46dd8801132a 0x15c06e830505fe 0x396c47d4c9785fa))) (q (q (w 0x23e26e1cde719cb 0x16c46e14e4b8542 0x326416888a51b2e 0x20044ca812d07b2) (w 0x374121823b0632 0x325c22882fd00ae 0x29b473f8dfa9003 0x2aac35d8811168e)) (q (w 0x1ea43fa85530ace 0x382416480110baa 0x26542728613084a 0x3a3c22883051932) (w 0x1e419447f582d2 0x33a455543298fbe 0xca42d585a50032 0xdb403c87df0fce)))) (q (q (q (w 0x15c06e83050fea 0x5a417e88011d1e 0x18202bc51f192e 0xbcc17a82c51916) (w 0x325c22880570d5e 0x365c142405785fa 0x287434c8e6a81bb 0x29644bf42fd947a)) (q (w 0x32da3fac94912ae 0x2cbc4aa480184ba 0x1bcc3fb8689128e 0x25e24cac7b3138a) (w 0xbf2645c97f0de2 0x322c54d82fd820a 0x370e5538852992f 0x5940b080b500e9))) (q (q (w 0x25b44ed897a9c13 0x396e4ba893912ae 0x2502732ce4511f1 0x39ae4a1894b00b2) (w 0x39fe4a4843d12ad 0x23ea74bc50100c1 0x2d4a74cc92516be 0x10e402b4e9b82ca)) (q (w 0x325e5d88c969d3b 0x15e02b84fb1d39 0x2d8e4be8b631305 0x322e4b985571915) (w 0x25e202bcb2900ad 0x38ac52c897315ea 0x2bd44a14e2b932a 0x26564ca8e2b128a)))))))))) (q (q (q (q (q (w 0xdda6a4c3191a91 0x25c2715c40309f6 0x259a74ec9690c4e 0x3a7674e861d0c2e) (w 0x3a7e34e8ac7176d 0x10e2097c00d025d 0xc4c7134ea18a0a 0x2482751c9251222)) (q (w 0xc2c7134ea58616 0xc2c4934e27924a 0x243444488529d4f 0x217e42f89209d53) (w 0x25d448986271349 0x239a4d2c92712da 0xaae4c089150556 0x260c4338997158d))) (q (q (w 0xc4c42f486792ee 0x269435b885f9d52 0x1fc43f78a3d140e 0x265e4e78ea30d12) (w 0x346208989053d 0x4bc0df829e934b 0x389a620c4e516ba 0x184c73d86b31492)) (q (w 0x93c0d981f7048a 0x1394434812f0026 0xf8429083591882 0x217a097c51b0a3a) (w 0x297c42941f7947a 0x25fc48885e1108e 0x265a1f0c92512e6 0x17402f812f0b46)))) (q (q (q (w 0x38ac02b835906e6 0xa7a097c5af0a3e 0xa722c8c6850b22 0x2f2242fc2830386) (w 0x139402e88690b46 0x4bc7508c9906e6 0x13945e48868932f 0x5d60b1817494bf)) (q (w 0x2cf2620ce1d191a 0x139402e88690b42 0xed4620837705fe 0x4be0978ea1132e) (w 0xa5c01b81b916a5 0x114473949978532 0x24e2097c12f167b 0x32364ab896d1592))) (q (q (w 0xda713c17509c9 0x39ce34280fd0ade 0x2afa73dcb491701 0x174c0f98483049e) (w 0x31e443480131b22 0xfe41ba84e51c4e 0x38f42d7805d00be 0x1742434ce2b025e)) (q (w 0x3a8e2b78d9183da 0x7b2754c2dd057d 0x1754680863b0a42 0xddc17f805f0b9e) (w 0x4bc434868308a2 0x21a61868900825f 0x3aae70e81750905 0x100c1b985a9192d))))) (q (q (w 0x10f465b4c9789ce 0x3a7471886b29d5b 0x16a452f4e319ce2 0xddc1ba82ff00ba) (w 0x3abe71d828094bf 0x7de3f881f71c29 0x1a2270ace5f1c49 0x38bc1f08eaf03ee)) (w 0xf86674890e83ef 0x712c19f04fd 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872513348911407301),(4,21103076649220552562976365720838914052),(5,17114800344),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(14,17716936713),(18,17114800341),(19,130306960498860),(20,127554355789863),(21,12281241623),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,136904701427875),(32,13423018121),(40,15089778950057228369924),(41,1711436583582269469),(42,1153060609002922204),(43,1062977619862528191),(44,1720444883825385534),(48,13691617436),(54,126457461932231),(55,117269973957713831009583108),(56,12617949221),(57,12147204133),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,16107577515),(65,208915598581789),(67,14094852773211485650975),(70,1711563583618261099),(71,25636626463),(72,544986138151632973),(73,1540287703517159497),(79,188022327042067),(81,103373414358607431060406296),(88,117661905387671),(98,10182836931263069331474),(99,10182981046451145187346),(108,810737553594581141),(109,954848893111279762),(110,918837140468826260),(111,12544348966810664149065),(119,10256632915856673923090),(120,873787398823288983),(128,819742003801809045),(129,963857191877664914),(130,138554573144173),(133,8117526774614708134039),(135,210015244574767),(151,614091105974093059671572627642),(160,932350138709885086),(163,995399983804268701),(171,15975290227836303171606),(174,9445723876418527658136),(183,1085495069048692899),(186,12483518613),(190,1342104577746755623),(196,4686036005154961473596),(204,1315079681447600162),(208,98967590576290),(211,1612349146650828835),(213,1324087980348203042),(218,1071984270166999215),(221,1071983718196175011),(224,1711436585126027349),(242,8781713157803979694253),(246,1058459173606678686),(251,345768760504172567382980769039569050918980),(253,1342104578082299938),(255,1342132618984276011),(257,517290344743213578749265218848968608448516),(261,12080996517),(272,1080978823360118984),(274,104466155413658),(280,106663500726289),(297,1080991465596043400),(307,1338782651207984607975840436764676),(327,4058747620859629445193),(328,11437553315291882373142),(330,8117540287063797440665),(341,1144050657009008766),(348,948295319537619351837998555195),(359,1139541013624758459),(372,208915598319661),(382,126039814934830801083924548),(383,14228742341),(395,210015244214303),(404,628948500515909702663101628478),(405,131957302050973),(417,128451984265228652957433923),(433,1603350193397932105),(436,1459212463790161989),(441,112163609419970),(442,116561655931074),(443,116561924366530),(444,116561924391109),(448,4685981949314378358857),(453,12027664488512367419458),(454,12027736546106405347394),(461,963883583378350274),(462,1878060424416108612),(463,1035945575865442498),(471,71334740848004541286244489),(476,1121510669915046084),(496,8855256880340144021558),(503,1531271707766693965),(521,562167573919715776909295798469988387520518),(523,963885232645791938),(524,77380587629365827322159256),(532,41210915907509784474206745682795962441),(533,1513254010252525640),(534,1513271052884099148),(540,121510263562434),(547,188022327386179),(548,188022326992915),(560,572019281995743270),(571,8855491124149307170868),(573,1139531664554631277),(587,851279295821291666),(595,9335020892329000476825),(598,207265190436932),(612,1860056470931521615),(623,963870936712544402),(635,230284051237417362433687814148),(643,121510733455532),(678,72542707243241762295095399),(689,1896074272699867186),(696,1035952722691031239),(704,3984938119419493163028),(712,8597223185324046737558),(737,544992185599803465),(738,954862637811957911),(741,8818602137952919707802),(771,1153060609002479789),(772,138554573168874),(773,8781708649255744790698),(790,117572721930475793989894150),(808,9408884439712907468966),(810,1144046262788374758),(811,112161730027669),(828,66527030706212),(832,235302065684530),(842,140754200109209),(848,1711436585461579836),(860,572017632728301606),(877,14351864145614343290884),(878,3984938119419493122068),(879,14499438098204019703812),(880,1769969080590188548),(881,14647012050793696116740),(882,12752183319),(883,14942159955973048942596),(884,14794631044877875544068),(885,15089787958356128956422),(886,4612194985665668808784),(887,69826169856038),(888,563012082405703748),(889,3514709),(890,3547457),(891,572025879401300023),(894,3252489),(895,14315015698961427202052),(896,14499483139698522718212),(897,14610163604140780027908),(898,14794640053176776130566),(899,14942204997467551956996),(900,124825206806384765433315395),(901,14351918195407746891782),(902,1582216129875072045039775274549252),(903,14610172612439680614406),(904,126034132625999394608021571),(905,233103042428978),(906,208915598811196),(908,3219733),(909,3252501),(911,3186967),(912,3252503),(913,1582161660512826952449269436645382),(914,3219739),(917,231453774987314),(918,90717830348898),(920,3252517),(922,3350821),(923,3186983),(924,163424407381511107640194809860),(925,3252519),(927,3186987),(928,3219755),(931,3514711),(933,3416373),(934,3449141),(935,3449143),(937,3383611),(938,3416379),(941,14056698240332883968026),(942,90717830389867),(943,1720571878760570927),(944,75264524655624614133121186),(945,3383643),(946,3514715),(947,3416411),(948,229254751731762),(949,3318085),(951,3252551),(954,3481929),(955,3514697),(956,3187019),(957,3219787),(958,12212041833064035303428),(965,66528037658660),(966,3449173),(968,1932090974889607188),(969,1540278906819698713),(971,231453036789782),(973,981897980142665818),(974,927843789497942074),(975,1035934577795940454),(976,873787398353469464),(977,4686035994709131247669),(979,873797294629208116),(980,900826588974825544),(982,7748194937706486366501986484928516),(983,3449189),(984,1531274456545771593),(986,7708172375834577498917506504155218),(988,188572821504050),(989,572013784102199369),(991,3383659),(992,3416427),(994,3481963),(998,3187055),(1000,1053948976305422442),(1001,229256563884091),(1006,3481969),(1007,1144020968852832382),(1009,227055728476210),(1010,1116999371088609400),(1011,1135013769598091388),(1012,873798394140835894),(1013,954869784503271508),(1014,963876983758012502),(1017,207266331328604),(1018,76171477184669074756173892),(1020,76171182144862937689981130),(1021,8781690634857503539346),(1023,140754200363221),(1024,3984938117769286082615),(1027,1715922041267961876),(1029,3137905),(1030,118210252169363),(1034,2555858464789129534723152861593606),(1036,15168348307),(1038,195720317820963),(1039,1080993118420090992),(1040,115461338865827),(1041,77077802691061419808841903),(1043,208915598630941),(1045,1540278907021025305),(1047,117657945956498),(1049,11584834534455803985939),(1051,15772328131),(1053,1085498367583994039),(1055,15772303523),(1057,117658147291287),(1059,210015244214327),(1061,131957099831405),(1063,208915598770221),(1065,195720318378052),(1067,107603031895715890569510980),(1069,12752183459),(1070,210019204644991),(1071,8597038522895313322132),(1073,1603407919570575428),(1075,9372081025201866506308),(1076,837769594772381754),(1078,109411956125732189210689610),(1080,7342861222606044955649991049494602),(1082,1144042956669296749),(1084,25636626491),(1086,1612358492768493606),(1088,7969961829224152318098),(1090,72846562340430663319314588),(1092,1053942376752324662),(1094,8781708649255744790691),(1096,8375794705192021311634),(1098,1044953874698936456),(1100,959370086870974617),(1102,103912238424172),(1104,8781713157805590405283),(1106,8117526774615043678355),(1108,7261637491075828389910521844654178),(1110,1139540462862295221),(1112,4612194975768654815305),(1114,1144014369366466619),(1116,1711436585125765173),(1118,32644613074284487991795737),(1120,118209782268057),(1122,140200283398310),(1124,1878051627987542084),(1126,1720475674110582894),(1218,927837191354384408),(1219,103366308167801),(1220,113261375971486),(1221,117110136406169),(1222,12148039828),(1223,7969952822025031950483),(1224,7969961829224420925593),(1225,1044962122311188643),(1226,74962256307222364193259588),(1227,7600932361161931997330),(1228,4612194975768520573001),(1229,14462598659850004201478),(1230,1582191371073917402547305542893572),(1231,2089303614319446410256819423412228),(1232,208915598770229),(1233,208915598811189),(1234,927845989125308574),(1235,139104127639708),(1236,4464621031426389368905),(1237,195724143591522),(1238,210470662604424519479910858758),(1239,115708633899865784369771796588578694283268),(1240,14124589081768713752801872549542674436),(1241,1711436585126027341),(1242,1612350796187099174),(1243,8781708649255677542556),(1244,139103053766828),(1245,16980517051),(1246,3615971712746970824724),(1247,15772475602),(1248,463921344993206345),(1249,113262516822174),(1250,3481957),(1251,3984938122718229372978),(1252,103366643671194),(1253,1531305793096949842),(1254,3481959),(1255,9372081032905695936580),(1256,140754468577483),(1257,17181909223),(1258,131404995747998),(1259,563010433741979690),(1260,1630371791967707210),(1261,13208377722364716834889),(1262,1630365194897940522),(1263,9445881516150992011439),(1264,17181909145),(1265,17114800281),(1266,195720318345252),(1267,1603335349118509092),(1268,3383655),(1269,136905372795096),(1270,1540278906819895321),(1271,186923084324869),(1272,1540287703248683087),(1273,1540287703517159503),(1274,1040455773166575782),(1275,572015983461023794),(1276,3137879),(1277,9372081032906099441784),(1278,23891599365),(1279,13208364209366475857993),(1280,3088753),(1281,3088743),(1282,544996034964373574),(1283,3383679),(1284,207266465562683),(1285,3416405),(1286,2924885),(1287,2292105426830165765949484571869188),(1288,3615944689499939045396),(1289,16980582616),(1290,33249260510082084213694514),(1291,16712007895),(1292,140754200223945),(1293,140754200223957),(1294,3416445),(1295,8117540287063797637315),(1296,208915598639163),(1297,12544177830023884349465),(1298,116556353429509),(1299,1724940787072729136),(1300,1139515171880214682),(1301,210015244656719),(1302,1116993324109987942),(1303,25301082174),(1304,1603350194404778020),(1305,16711876809),(1306,76775940211582078175182910),(1307,8117540287063797637321),(1308,1153058409979510985),(1309,1153060609002741948),(1310,3416421),(1311,25502392365),(1312,8781690634858308944030),(1313,17181909207),(1314,495231026451139551355619393590),(1315,15503646870),(1316,3137657),(1317,77380144830929271837483184),(1318,1148521271623344282),(1319,1071984270166999223),(1320,1612358493171146790),(1321,196819494158374),(1322,196819964190790),(1323,1612358493171146822),(1324,544986138285875268),(1325,3121493),(1326,29621818896386251586568212),(1327,4746660793811798573999232130760890),(1328,210015244574799),(1329,986392784549527699),(1330,1035941177416278213),(1331,23892639749),(1332,94905288805022433649508378),(1333,208915598811195),(1334,13208364209366475923529),(1335,13208364211565834723401),(1336,196271349284926),(1337,495455339551440964),(1338,16712007833),(1339,3383639),(1340,3449175),(1341,210562315862086),(1342,25636626487),(1343,230905831366709),(1344,3137917),(1345,210564866211932),(1346,1148557009375183023),(1347,186931338715141),(1348,108203546837467422681391177),(1349,210015244632119),(1350,544986138151632964),(1351,128651249950725),(1352,1157543861758902408),(1353,127005875265686),(1354,2695289),(1355,3448953),(1356,8523817022),(1357,3407993),(1358,15168397507),(1359,12282257558),(1360,544982289659494420),(1361,9445818463007429755055),(1362,9445818464106941382831),(1363,2924665),(1364,140200283398294),(1365,1035941175671111782),(1366,136903760986184),(1367,1148554258851151992),(1368,1044962119425327240),(1369,954862637811957906),(1370,4605253625684767295239061072528333671166427140),(1371,3984960641266122113097),(1372,3121273),(1373,68727597793372),(1374,196271215050844),(1375,1085498367919464624),(1376,195721459228708),(1377,208915598639157),(1378,1697919189106991177),(1379,208915598762076),(1380,1540287703248683081),(1381,117570471166459236979884036),(1382,628930063954438724548272832666),(1383,1603340847549161545),(1384,12544200349122673680409),(1385,127008827916394),(1386,102266125508775),(1387,1071983720075436230),(1388,139102651064468),(1389,195728975388708),(1390,195728975896679),(1391,139104060408025),(1392,139104396075228),(1393,1062978718233223331),(1394,12617964804669589348377),(1395,1612358492768493638),(1396,30830375736082308503060484),(1397,1630365194897940554),(1398,96768030212135),(1399,569483248557709473859642834972),(1400,2089303612203088261587729672962052),(1401,76775940211582072538038334),(1402,195720653922372),(1403,3615953696698589962265),(1404,120410684907682),(1405,1032561981787847661557481783300),(1406,208915598762044),(1407,12148047893),(1408,195720251088973),(1409,195720250826797),(1410,139104396083420),(1411,195720318378020),(1412,188022595969046),(1413,886441843404343959966637113382),(1414,544989436686442532),(1415,196271215042620),(1416,131405465313438),(1417,140754468692156),(1418,8560329705972787765414),(1419,1044940128655818888),(1420,486442641329111076),(1421,210563725279268),(1422,1053968770736341154),(1423,8781690634857772146851),(1424,66527702040612),(1425,8855509136350269907053),(1426,1531274456680013844),(1427,70125667485961969869537416),(1428,14698455235),(1429,210015244656747),(1430,1135020367473262716),(1431,1531274456680013892),(1432,1153061708111470767),(1433,1135011022027194517),(1434,12752183471),(1435,4169446102448839639090),(1436,9445872513348911407290),(1437,1544788553761251383),(1438,8892380102651866030274),(1439,1414164371814653978),(1440,855787295844196515),(1441,25569517678),(1442,4612194981816304312393),(1443,3449191),(1444,3137895),(1445,195728975347780),(1446,8523817070),(1447,7969930299079226622021),(1448,195720318345284),(1449,113261375897751),(1450,69827109462119),(1451,210564866080828),(1452,881485852006824780469298503732),(1453,38387564232380472663433271),(1454,102265051635863),(1455,1711436584052023349),(1456,17181909205),(1457,107603770026730496950288452),(1458,1080966173539803194),(1459,4612172461069388365874),(1460,195726291542114),(1461,628946084140262229470769823829),(1462,4058747620859629420617),(1463,3984960641266256355401),(1464,4058770141606545268804),(1465,4058770141606545367113),(1466,12618036865013211799574),(1467,544986138151632969),(1468,981902380739748003),(1469,1342130966160039973),(1470,4685981958110806949961),(1471,1612349146651091017),(1472,210015244632123),(1473,1062978719843958895),(1474,1071984270166999203),(1475,572019282465841222),(1476,572019281995808830),(1477,572019281995907122),(1478,1720477324317548596),(1479,25301082222),(1480,25569517627),(1481,4868357730335917248893802712858708),(1482,69827377856571),(1483,1477227412391010374),(1484,13134644792563941941321),(1485,5152326321277028183824546329919556),(1486,8670992143372084797594),(1487,572025879535640668),(1488,117110606307475),(1489,23019380846),(1490,4685968444562810060850),(1491,1603350194404778052),(1492,1540314091527749702),(1493,15705137349),(1494,441400597741617202),(1495,1139543212782231701),(1496,15705358435),(1497,1153061708514156719),(1498,17181909233),(1499,1053944575775555645),(1500,132507057873052),(1501,112712626946228),(1502,16980353196),(1503,139103053717676),(1504,544992185599729686),(1505,1040435979809480854),(1506,11585127268431583174682),(1507,15503704247),(1508,128658296758419),(1509,4612194985665668546608),(1510,196819964190758),(1511,981901272838471763),(1512,1080980467190964308),(1513,563012083210747952),(1514,7969898738139854856261),(1515,1044962119291003016),(1516,7464813206811359017346700074082402),(1517,1058450378654703779),(1518,210015244607591),(1519,855787295844180133),(1520,210564866211900),(1521,8560262142083443753113),(1522,7822104082230603603991),(1523,855787295844130979),(1524,470965917450381615364382445435432260993030),(1525,116560313409685),(1526,96766150369317),(1527,1058450378654703791),(1528,1711436585461702716),(1529,544997684701659184),(1530,1896066026765459524),(1531,188022595969094),(1532,1067481766225600674),(1533,8781713157805590569165),(1534,1139539911093215405),(1535,572025879535648827),(1536,972888031169290388),(1537,8560329699926614810820),(1538,8560262142083443769497),(1539,1062978720179642575),(1540,8781690634858913194150),(1541,1135019818724262044),(1542,126458065084500),(1543,1531274456545771597),(1544,8855247873140889280564),(1545,210563054059570),(1546,4685914392569645031474),(1547,27918327867),(1548,1878054926186668085),(1549,1148549310846885972),(1550,15121510078609214046209153087049875460),(1551,140754200207513),(1552,140754200436967),(1553,21103076649220553042591711637287256068),(1554,70126220951341722899071142),(1555,27918327918),(1556,12212086874558538317828),(1557,15121652085187000624538223610226065412),(1558,118210252169369),(1559,1715922041402204228),(1560,14647124667723489001476),(1561,14351949740946371952644),(1562,7969930299079227113625),(1563,3137851),(1564,14093884491596361588791),(1565,1531273906789957709),(1566,12175328524639866028107),(1567,1153060608599883932),(1568,626468390156403674417825620154),(1569,1896069325031907378),(1570,188022327517206),(1571,128657222557782),(1572,1603340846676647972),(1573,136355146301539),(1574,1531270608053674004),(1575,8634112153374935605300),(1576,1144031961552691283),(1577,8080592741425252483229),(1578,1603338097897578532),(1579,1477227411921223688),(1580,8855473082259450224692),(1581,14124629654013445671652665942165471236),(1582,4685936913318104653894),(1583,1540292101295194191),(1584,1603340847884705865),(1585,963877533245440151),(1586,9150639029325103300719),(1587,196271215050812),(1588,9150512897751291936888),(1589,927840490963058740),(1590,64685132308770366667554967),(1591,208915598368813),(1592,114859537981652103437107245),(1593,1071986469458690091),(1594,98966449619093),(1595,8781690634857772146863),(1596,990912328639266975),(1597,1558295504352813082),(1598,15168397459),(1599,1148531167496462499),(1600,231454110531634),(1601,188022327517254),(1602,188026622500949),(1603,26297162202974379978555414),(1604,1896063277382287382),(1605,76171477301774759427276868),(1606,103372455772009519513567314),(1607,139653412798563),(1608,188022327418947),(1609,1531274456948449348),(1610,66498779337643690846019736),(1611,5111781310923889798015526276448324),(1612,13624737989),(1613,11584834534455803854867),(1614,1711436585461309485),(1615,1711436584052023325),(1616,1860047126156468294),(1617,200569863221943472370722406404),(1618,1878059875398467634),(1619,1720444884228071486),(1620,120960709206164),(1621,1040449724778561682),(1622,1153060608600146101),(1623,1603343596932210761),(1624,1720444884227678255),(1625,202317723713553),(1626,1697919189308506192),(1627,486442641329258546),(1628,196271349309547),(1629,69826572542020),(1630,118209178296482),(1631,1747441190875791432),(1632,1720503715952058481),(1633,117661368910023),(1634,120411020501140),(1635,1067457028019355804),(1636,187473309876274),(1637,3615944689499939160084),(1638,83419239239165634297397269),(1639,1715922041670615114),(1640,230284051237417362433620705284),(1641,10182981060195308970002),(1642,810733705035440277),(1643,1558296054712672282),(1644,180333329285137),(1645,126457260597445),(1646,69521204589670402100863126),(1647,8892389116999288766630),(1648,139101912670389),(1649,1121523313090527368),(1650,136351657132152),(1651,990910129817403588),(1652,69827377897575),(1653,229253677752355),(1654,231452701007907),(1655,1148521271623344298),(1656,940872212773613520461909590020),(1657,8744810636617775857818),(1658,1067456478330593434),(1659,1896069325300359218),(1660,209464213651524),(1661,9445818454210262933664),(1662,574473699433001613256558190728),(1663,8117553796212875288733),(1664,71335294344902343740719266),(1665,9445872493556225515707),(1666,626469297404112141561766363294),(1667,8080633286467893411994),(1668,31133455808773400576704534),(1669,117110606307481),(1670,14832804012),(1671,990912328840634522),(1672,4685954936513042726982),(1673,209463542431794),(1674,1724175665335251888982071854546948),(1675,616566079173800140566827647142),(1676,1153061708111863998),(1677,1531278304836354068),(1678,118210252169375),(1679,140204713017564),(1680,1751954682080706564),(1681,210474893807931212680870805508),(1682,16980582615),(1683,873797294629208185),(1684,15385147558010427162674),(1685,15385025961370243866674),(1686,68727597793340),(1687,208915598770235),(1688,1531271707766530077),(1689,1720444884227842110),(1690,1531274456948449300),(1691,66527030820914),(1692,68727597662268),(1693,12175256455500821782597),(1694,1711436585125978189),(1695,990912328840544404),(1696,544983389372465174),(1697,1711436585125912645),(1698,441400597942943794),(1699,16711999704),(1700,579413671530262612657850040474),(1701,1148547110146531482),(1702,1144045709810909342),(1703,1058450378587496602),(1704,1071984270166769839),(1705,1531292598890307604),(1706,1711436583985127484),(1707,1139513522209980564),(1708,8117526774615245340820),(1709,101561870416186148748034056),(1710,1878054926387961875),(1711,11584825526704914251795),(1712,9335124487216131555484),(1713,131954214576300),(1714,1062978719843999946),(1715,8855477587511365369992),(1716,1540278907021344790),(1717,968389381894627481),(1718,16712081640),(1719,139104932954332),(1720,31133455808773400778031126),(1721,210015244632095),(1722,1067456477927940244),(1723,7158066364011812626543),(1724,140204712829116),(1725,1148547113099509926),(1726,8154442768665032343698),(1727,851282594758877330),(1728,131954080358574),(1729,981897982089142466),(1730,66527634800690),(1731,130307363242181),(1732,23891640325),(1733,927841590474686518),(1734,9445872506752915439797),(1735,981873240057274514),(1736,71939794188743397875146910),(1737,7870515798429806254981881165643780),(1738,130304276013204),(1739,112162871140533),(1740,112162736873636),(1741,1135028614817333413),(1742,9298154425777734983833),(1743,1139515171880214698),(1744,837769594638147638),(1745,1819483939358957602),(1746,65289890285396626838331528),(1747,1144046254264148023),(1748,1067477920552427668),(1749,77380661222659848177696918),(1750,4685914397519326462002),(1751,9445872488607349317780),(1752,117112149319766),(1753,2924887),(1754,968391031027835033),(1755,196271215050805),(1756,124808261599429),(1757,990912328102273171),(1758,8781695141206715383966),(1759,141301540077764),(1760,4685954936512707018802),(1761,66527702114372),(1762,1085494517682479270),(1763,1607854893543809086),(1764,855787295844180131),(1765,117659824758870),(1766,117659958976598),(1767,990910679572709445),(1768,145655974592827369775372087065332959723524),(1769,1139522868595875996),(1770,139101912670395),(1771,959370086870974621),(1772,65893504672012992762839186),(1773,1153061707843092655),(1774,140204713017557),(1775,1148557009375371445),(1776,1153060609002799285),(1777,12617949347),(1778,128653061988458),(1779,12215058553),(1780,16711852233),(1781,103366241001625),(1782,8892402629997261095087),(1783,8892393622248250540207),(1784,8781713157805590667459),(1785,140200014897318),(1786,959382180894810260),(1787,127008827957394),(1788,12175729348854992699467),(1789,963883581633183830),(1790,103914654646424),(1791,10810134324956612395012),(1792,1085498917339250839),(1793,1076489519061254295),(1794,16040583331),(1795,1144027566728003710),(1796,7748506314299954946196),(1797,1040456322922242199),(1798,633897843780831861713938219168),(1799,8781690634858913095846),(1800,855784545655709849),(1801,104465886994582),(1802,16644489396),(1803,103366241132692),(1804,1860040527677186067),(1805,12544767872495180750916),(1806,8634067138824910708890),(1807,9298194960917522522197),(1808,62266099924775463050747957),(1809,1139522868595876012),(1810,12617949357),(1811,8117553796212875280533),(1812,1139540462862434491),(1813,121510733324482),(1814,9372026982012109357124),(1815,9372081028507649409092),(1816,628948502213280410802062114884),(1817,103371053738379727910420535),(1818,15503868067),(1819,8855473093253559672903),(1820,628946084140262229470769709138),(1821,138552223965370),(1822,1085495616992747714),(1823,963886880972759098),(1824,1080981572541087827),(1825,1612349146919657510),(1826,886435798775245886824387584052),(1827,9298240005711164358724),(1828,11585118262331840045082),(1829,131953475846199),(1830,8338770590665444458659),(1831,5152356033651507408390972999974980),(1832,8855274894738653503546),(1833,139651869827258),(1834,139650191573113),(1835,1062978719843868847),(1836,1116994972370288693),(1837,886441239310459122617369034876),(1838,16644489368),(1839,16644489269),(1840,9298239946887493673028),(1841,5111761502069724842976655652880508),(1842,886437612311621326649788104756),(1843,196271215050811),(1844,1711499815500619836),(1845,115461787773155301506318398),(1846,9298212981914779746415),(1847,13135225826743652696132),(1848,9372063014109139943492),(1849,8670938104025115451543),(1850,963883583378350277),(1851,106664910143634),(1852,628943057840675982739585441860),(1853,197370860912699),(1854,1049456374747553989),(1855,1135024768069632083),(1856,9372026982006338330733),(1857,1724948483452756038),(1858,4685954936513042653246),(1859,7822243745501602414744),(1860,846823530906843139966814011414),(1861,777501304935034428973220593690),(1862,8855473085557985108026),(1863,8117553783566612283539),(1864,9372062988815540830270),(1865,1616862092395864126),(1866,8707921659766834151599),(1867,121510733381804),(1868,114857103286218826661691484),(1869,113262516879511),(1870,1080992568865448047),(1871,1711496513744511068),(1872,1139532216458059970),(1873,8781713157804248031390),(1874,1053944575909773375),(1875,1135009369202589759),(1876,94905288791508336031121434),(1877,579422437386283572173777445050),(1878,3984938120519206076466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476097,get4 s2476097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d742c881f7139d 0x11f41b985b300ba 0x297c70e8eab076a 0xd6464b851f06b2) (w 0x26920fbc12f00ae 0x147c7184a5f966a 0x11441ba85a91762 0x4bc1ac810503ee)) (q (w 0x174411c8a4083ef 0x346429a86bd1af6 0x197264bc567180e 0x2e9c00c4d1980f6) (w 0x345968aab001e 0x15347034ba7954e 0x15365968aab001e 0x1532596cc8f16c5))) (q (q (w 0x1acc596454d801a 0x1fc43f78a3d140e 0x247c423890a96c7 0x243c4238922991f) (w 0x281c5968c8f0c3a 0x1fc43f78b63147a 0xac446848478d12 0x8e42ce4b63854a)) (q (w 0x323e2b3864b0ba2 0xca418985910fd1 0x2d4c007879d1c0e 0x39f402b8c8f001a) (w 0x7dc28f851b0a3a 0x173c11e85d48653 0xd6459a8846991f 0x147419489fb0a9a)))) (q (q (q (w 0x1484097851f00ae 0x211e21281ec8653 0x173c2ea8d010a42 0x11441bb82ff00be) (w 0x7de0fb83290d06 0xca64868cbb121d 0x3102718c5a906e9 0x32ec4914c4195be)) (q (w 0x2bcc19483131242 0x38c45d88a5f1ce2 0xd6428f851d1882 0x7dc750812f00ae) (w 0x2a60548036825f 0x3972579ce331201 0x1a9c52f85490222 0x13947138b5d0a3a))) (q (q (w 0xbfc02e83b5076e 0x3a8402b837706ea 0x2c440e54b5d83ee 0x349c4528de69883) (w 0x3a8c054829919ca 0xedc10a82171882 0xf6464c806119c2 0x14746628e270296)) (q (w 0x2d7435786a70a8a 0x7dc7508057025e 0x6ec3fd41f78a42 0x9743b443b79482) (w 0x229612e89108ff7 0x173c2ea88471a01 0x17c17f8683025e 0x4be0fb845106ee))))) (q (q (q (q (w 0x7de550813d1519 0x4ba1bbcdff0331 0x304550412f8a42 0x29060dc829e908f) (w 0x2d764818ac91215 0xafc15e822703c5 0x89e22480c483c7 0x23844878e3715c9)) (q (w 0x26245208038857f 0x27b446e4c41853e 0x21e47034ce5929e 0xabc47f4dff8f3a) (w 0x35961ed8d649c67 0x252a750c0d30905 0x3a046974c5198a2 0x247a740c9291306))) (q (q (w 0x22d44944eab8616 0x1f863bb87e0916b 0x3102757c0af006d 0x17743324eb188be) (w 0x3a943138eaa9d67 0x12e414a4eb58d6e 0x3ae618589169d6f 0x3aee3138a0314d9)) (q (w 0x3af616d82e311d5 0x389a510cb911441 0x2dac4a54b9188be 0x3afe2d8837496d7) (w 0x16c40974ec1825e 0x3b1664c8e269d87 0x331471584511d86 0x4be0978ec1096e)))) (q (q (q (w 0x1532760c7af10a5 0x3b0e03b807900ea 0x3b1e2288e270905 0x19762e78c8f0cb9) (w 0x3a764cae300f2 0x2f2c6d34e4d9c9a 0x28d474e83291c5e 0x265c16a8247139e)) (q (w 0x7ac0d682cb048a 0x41432a851d0a9a 0xd6428f8ec315c6 0xbfc29088ad1b76) (w 0x2442194c12f00ae 0x1d7c3864997861a 0xdd42d78328939f 0x28d603a8ba68653))) (q (q (w 0x2e9e3f2807700f2 0xca2587cb0f10c5 0xdd42d883750b52 0x3c0d68e4c8653) (w 0x1a242ae8eba9c5f 0x25b44ab89751272 0xca275dc97f1306 0x147c76143298872)) (q (w 0x365c03082cb03ce 0x33c06b85b306e2 0x114424185af0873 0x6b412781ca9d97) (w 0x1fa2766c19d001e 0x1fb45e080e7134a 0x1ea403b87a10f3e 0x146c28e8ecd0fca)))))) (q (q (q (q (q (w 0x3b2c64c804118f2 0x120c06782950872 0x32ec155443988a2 0xdc00c85910a3e) (w 0xb2c0f481e70fa2 0xd641b88d9700c2 0x120c06780d7052a 0x3932155c43908a2)) (q (w 0x16462b5819d0362 0x32ec3e88ad30b9d 0x1f9c00c87df0852 0x147c28e85910f52) (w 0xd641558c9918f2 0x10e42288483019e 0x15c0978329115a 0x22b402b84390b46))) (q (q (w 0x2f02155c329025e 0x1e7c3f487ed01ce 0x26343f287a90f42 0x32646dd882f10be) (w 0xed423e84a31d6e 0xca4228812f0556 0x2b4c5c1442980ae 0x1a2465d8b8f0fa2)) (q (w 0x16443f280190fbe 0x1474214851f0b46 0x326463c8dbb06b2 0x114415583b5025e) (w 0x372476142ab8652 0xdc42d58d9700c2 0x393c74e8bca876b 0x6340e58b9b048e)))) (q (q (q (w 0x1b5c3428e63020a 0xb2c16a827d02ba 0x22b4571800f03d6 0x1b5c0ae418d8082) (w 0x20bc14c818d1d86 0x31e428d83ff0a3a 0xd641da8c9906e6 0x114475b812f115a)) (q (w 0x33c06b80570a3e 0xca415584b7198a 0x3720c6c2ab0b4e 0x141c06ecd9717be) (w 0xca40c6840308fe 0xb4a0c6c12f00ae 0x2d7448342ab83e2 0xed63418e2e8653))) (q (q (w 0x16fa1ffc2e317e1 0xc3448544298f82 0x11fe6d3890e8873 0x2c3a2c8c4511c61) (w 0x25fc47d897305c6 0x1e861ac8bb11c8e 0x323c2998a350fc9 0x1a0c1ac87a115c6)) (q (w 0x1e8622882ff08be 0x7ac0d681c70489 0x148428e854d076a 0x1e847618ec90caa) (w 0x1a0c0c6812f00ae 0x164422882ff08be 0x349c3f247a1967a 0x269668f87a090bf))))) (q (q (q (q (w 0x82c0e381c30489 0x148428e83b5001e 0x15c42f89a50caa 0x1644097845f031a) (w 0x173c35e8ec8838f 0xbfc22f8683038e 0x1e84353859108a2 0x4bc3d089bb025e)) (q (w 0xed62d28374838f 0x71e2288ebf038d 0x38822c8c1e70321 0x1e9c01c803700ee) (w 0x32ec3ef46558fca 0x19523d0c0190fa2 0x194c1db46558a66 0x39f432a856b001e))) (q (q (w 0x1e821dbc52f0a66 0x10942ce465586b2 0x185c51347a18842 0x38d432a485f9656) (w 0x3874095812d076e 0x71c097818d1c62 0xa846c543b78b46 0x14bc1cd465598d6)) (q (w 0x301c02b8c97075a 0x159c0e38684875b 0xa743f443b7876e 0xa9601b8039054a) (w 0x1e9a4d2c30d1219 0x36ec152c7e5054a 0x28d674e86b2944f 0xb2c0f5851d001d)))) (q (q (q (w 0x147452f8e1495a7 0x15c0c68bab18f2 0x352c7474b0f838e 0x2d229ac535025a) (w 0xb1c2ea4b3d82ce 0x2cf474742c789ca 0x7bc030814b054a 0x138c15582d303d2)) (q (w 0x138c16642a5858e 0x38f41fc8a26967b 0x2e3e2718b9c9707 0x138c1554a27944e) (w 0x6345c144e395c6 0x15c0978b0f09c6 0x15c59e812e9707 0x1af43568ba69737))) (q (q (w 0x2e6c6dd865d0b9e 0x2c3c27183591aca 0xedc5c18057025e 0x1abc6dd8ba68cbb) (w 0x138c1ac865d171e 0x2e0c02b812f161e 0xfe415243b7876e 0x138c1db8a27058e)) (q (w 0x71c097818d00ae 0xa7c32a42a5961e 0xe40e38c7900ae 0x63403c8077006e) (w 0x4bc2d58c991b76 0x4bc5ed83b7854a 0x26fc761465580ae 0x2f6c0e38b3d1b76))))))) (q (q (q (q (q (q (w 0x147c32a8057025e 0x2e3c34246558d5e 0x197602b812f038e 0x36ec16385671d85) (w 0x4bc27181c70cba 0x319c2bd42c780ae 0x643f385550bd6 0xb1c1d685350f3e)) (q (w 0xedc32a82d506b2 0x35bc02b812f09c6 0x63c34242c7854a 0x80a0c7c7610596) (w 0x1ea423188050fb2 0x16941da89c5147a 0x185c2ee8ec310ae 0x8c43f380190fbe))) (q (q (w 0xd6426587d10036 0x63c5698bab1b76 0x29ca00dcbab18f2 0x1b0c2f083850c26) (w 0x167c36587a90f3e 0x36dc42b418f8b56 0x1fb40c780190bba 0x63e3e887a70fce)) (q (w 0x14bc0c78b41001d 0x36ec63c801b0a66 0x15c35783591756 0xa940e3812f031a) (w 0xa8c46f401b858e 0x1b2c5d9418f921a 0x16c460583728407 0x139409382a5031a)))) (q (q (q (w 0x6c0e382c71756 0x6e1528d6f025e 0x31e46b28c8f0021 0x29f4486412f88ba) (w 0x6e594801a831b 0x9120e3c43d1591 0xdbc6e942318366 0x3ad435942458d5e)) (q (w 0x25d2163ca49054b 0x189c0c643ad8aae 0xa8c470418d8d66 0x148400843b5921e) (w 0x109432d43b78a3a 0x14be715801a89c7 0x6c26d8c8f076d 0x6a299c52f0696))) (q (q (w 0x15c112453589f6 0x100c280806109ba 0x287474f40578036 0x1fd443386b3101e) (w 0x184c02b851f0a36 0x139c1ac824d0cea 0x14bc1db85350a66 0x1404030853f0a82)) (q (w 0x254a02bc01b0806 0x219c52c89511976 0x146c02b8e2d1916 0x6c27383590a3e) (w 0x6c27f85350a66 0x16ac27d837880af 0x93602b801b0806 0x2ec451a82fd101d))))) (q (q (q (q (w 0xde464785a510ce 0x38ac27d834b076e 0x136c20184e706b2 0x13fc12680570036) (w 0x22d200dc51f0036 0xb8c47d40578616 0xbf67608802849b 0xde64b58ae712e5)) (q (w 0xb34168823b03e9 0x14be27d8480876f 0x2fba299c4fd1d2d 0x3463445359cae) (w 0x195650e8bf08a7f 0x1ad232ec507090d 0xc6400746759506 0xe144ab46ad8636))) (q (q (w 0x265c4c046bd9272 0x1e9e74e86b48ec3 0x1acc23f861d0871 0xc1474847d98d6e) (w 0x117416882cd03e2 0xb442e48dbb09ca 0x114427d8eb68b93 0xea41f6842c8feb)) (q (w 0x95c15d442d874e 0x1e1c216485785ba 0x35c32e442d8dd6 0x157c2c3465d88a2) (w 0x219e07980368abf 0x265e27a84f30dfd 0x23aa513c7c51025 0x2e0448c4a839702)))) (q (q (q (w 0x247c313892095a7 0x203c15c8654961f 0x28f450e808c8573 0x10446148d3a8cab) (w 0x27641f98205027e 0x2e7c560886315fa 0x1f0450e88110f5e 0x3782431c6b3101e)) (q (w 0x15ea4ecc4ff0daa 0x1a72594c3670bea 0x2259ec4f51a62 0x2d2c00d40098106) (w 0x12d42974b4186b2 0xbac029452f88a2 0x2d2e1ec840880a7 0x162a570c4ff15c1))) (q (q (w 0x2d425c1c0330062 0x287451e85f51a86 0xf6427e84089737 0x7a40304b9d8bfa) (w 0x2f2e1fb857a974f 0x2f7e50e8b9b0011 0xb341658127174d 0x327a5f7cd97174f)) (q (w 0x33843574c0789ea 0x2e9c5fe8e229853 0x31a62068586974f 0x322e18d83190a7d) (w 0x325e31783890b0d 0x223264fc30f0011 0x7bc006488d8ade 0x4b429682d30a62)))))) (q (q (q (q (q (w 0x1f942b68df09a4f 0xdec1bc47e5911a 0x1acc5a483789a87 0x189c461884d10c6) (w 0x17221bcc96b12e6 0x67c10e45c99b2e 0x876176825103d2 0x23ba5cec4351739)) (q (w 0xfc41d54d4b855e 0xabc47e43ab803a 0x314e62980609acb 0x25b449c8c611291) (w 0x17e406083aa98c3 0x1dd43e486f908e6 0x1b8c6198a0b073a 0x1fc43fb84430882))) (q (q (w 0x2c343448a8d032a 0x252447e855506ca 0x2144447896d1272 0xeae0fb8706873b) (w 0x3892239c2e90dfd 0x746ad46f985da 0x318237dc6fb0f06 0xabc47b4783954e)) (q (w 0x8762ff821c8f93 0x2a9e2fe801b1739 0x281c35b830517de 0x21e25cec6890fde) (w 0x16bc48b8c619492 0x1fc26b7cb9d1ab7 0x21ac451868917be 0x21e46d3c919105a)))) (q (q (q (w 0x1eec35986b70c62 0x36de52481f90aaa 0x2e0c2fb8c231b4d 0x1dd44e68acf19b2) (w 0x1fc43fb8a3d1736 0xd9458686890042 0x21e448c4c238aaa 0x1acc35b86311846)) (q (w 0x4d452485550f76 0x16bc5538db700c2 0x1ada611cd6f173a 0x1fbc5038d6f9d56) (w 0x308e5ce8c230d12 0x1fbc5038ea70d6d 0x2e765ce8c230d12 0x20c450e82e917bd))) (q (q (w 0x24ac47688a710de 0x369e13a846e9847 0x2b3c66c820717bd 0x27f42aa8365161a) (w 0x308c5c18d4b147a 0x281c3af8a610d6e 0x1fdc3f78775139a 0x15542d786890fe2)) (q (w 0x1f2c61983aa8ebf 0xe741fb85f90f8e 0xd945868197032a 0x24e44a4878311fa) (w 0x1d7c428888f118e 0x16d42d7865f0aaa 0xd8c33d80de873b 0x10542078b968757))))) (q (q (q (q (w 0x1bfc3e68633081f 0x1acc35b822f0756 0x1dd450382e900a6 0x1fbc51e8a0b143a) (w 0x23d434487f10fee 0x2104498894112da 0x197c5ce839d116e 0x221cec5b50b5e)) (q (w 0x213435986b70c62 0x2552004c8c31116 0x17e60e384158a36 0x243afc81114f2) (w 0x279c594857b040e 0x1eec1b28a3d143a 0x262d789370aaa 0x1f940e38d2712a9))) (q (q (w 0x184c1828bef0bfa 0x1e5440786b30d6e 0x25fc2d789370012 0x24dc3af88788013) (w 0x244a389250b5e 0xdfc3884009928e 0xf443b4825b0dc6 0x1bfc38187791866)) (q (w 0x2ca41748053032a 0x155451e8a1d13ce 0x17e449b475f86ca 0x23ec3af8795128e) (w 0x251c2aa87bb0012 0x230c4b5893712fe 0x132c1ce884d1116 0x6a004c5b50b5e)))) (q (q (q (w 0x184164865d0b92 0xe762838bef18a6 0x1202283c21d154e 0xabc47645c988a2) (w 0x356c00485070b5e 0xe7610e839c8a0f 0x6c64c8cff1771 0x554084842c8bf3)) (q (w 0x23c446783851782 0x4262aa8b831136 0x14745b1852114bd 0xe141d4465d860a) (w 0x2160458085115e 0x197c530865d0211 0x42635986b7045e 0xea647a82b111b9))) (q (q (w 0x1fdc3ba89cd0212 0x172425184b90d12 0x16bc22884fb0bf2 0x24553839d1492) (w 0x94455f41098a0e 0x34fc06b8bb900c2 0x141e27d84510902 0x2d0428382af1719)) (q (w 0x2a9c35986130aaa 0x1a2475587f1147a 0x292408486b70012 0x197615688e28213) (w 0x23ec27d85c90972 0x114455385f9073a 0x16bc084800909f6 0x29a4182829c873b)))))))) (q (q (q (q (q (q (q (w 0x267c27b89110272 0x23ec74c867f01c2 0x141c5648c910926 0x29b40d1861318de) (w 0x1d545a0836314a6 0x1ebc53c8b47143a 0x249443c8811101e 0x146c4aa8385073a)) (q (w 0x2423184cb154e 0x15543dd88c3109a 0x42449b897f12d6 0x81434d40098b5e) (w 0xe762fb8b210213 0x189c35988631d05 0x20c445389330927 0x20e445784928a0f))) (q (q (w 0xa74486449392a2 0x32444cf81a3060a 0x2145738a530d6e 0x27345038a7713fa) (w 0x1fdc3f78a3d0eea 0x2f0434480e10fe2 0x141c3dd8493070a 0x4fc3d644939762)) (q (w 0xd8c1ce8ac715fa 0x1fbc51e8a1d140e 0x24c44b386890fe2 0x124c45b887f1082) (w 0x2428d8ebb1762 0x25fa1b1c4cb0b5e 0x132c004836306f2 0x33621b1cae10013)))) (q (q (q (w 0xb1a1bcc8ab06ca 0x261b180091376 0x20445a38a6d0829 0x24dc4b9862717ba) (w 0xd8c5d8800912d6 0x4c06d40098b5e 0x2ee431e81e4858f 0xd8e21e890483cb)) (q (w 0xb32249c2570fc5 0x21d455d45078476 0x26022fcc9831302 0xacc473475f952e) (w 0x30cc70c86da8ef3 0x2c2a3d6c6ff0f07 0x28f44e6857d17da 0x25bc2aa87f10fee))) (q (q (w 0x1f2e25e82948f8f 0x140429981e50bf1 0x148470384e709b6 0x17643e341e58a3a) (w 0x3adc2408041157e 0x184c21d8c511c66 0x29dc6508b411592 0x1a243f887ef147a)) (q (w 0xe144c0855503ca 0x24ec4b7851b12b2 0x1484703824f0b5e 0x1a9a0f2c0090a3a) (w 0x276471944db975e 0x2600481e51302 0x7964a98ce912ad 0x17e64a28ce91291))))) (q (q (q (q (w 0x1ada3e3c0711641 0x1a6c67886690662 0x28743ee8a070992 0x1fc43fb87ef087a) (w 0x210445b8689129e 0x233a198c5eb1282 0xabc47c47e5855e 0x23d2431cce91063)) (q (w 0xe745ef499f855e 0x187431888bf12f6 0x28742aa86b30d6e 0x2e0c64b8a3d13fa) (w 0x1fdc3f789cd140e 0x17e40f286890fe2 0xcc44b6439d8aaa 0xe8428d839d12d2))) (q (q (w 0xcc600489fb0b66 0x120406b83b302b9 0x13ec22887f5198a 0x218c6b2439d896a) (w 0x16cc198839d133e 0xcc600486d913f6 0x6421d9c56f0321 0x1e9427c47f583e2)) (q (w 0x2d544b644f980a2 0xfcc69584f68f4b 0x1a6c34c82eb04e2 0x218e47f8197143a) (w 0x1c0c0bd87310331 0x1a6c041876905ca 0x252c6288b29143a 0x232c2d986d9073a)))) (q (q (q (w 0x28c42aa85eb10aa 0x244be87f1147a 0xcc428d898312de 0x2cb4518886304d2) (w 0x232c26587f1147a 0x17ac4b7855510aa 0x24198897d1306 0xcc600489fb0d12)) (q (w 0x24321cec2a9121d 0xacc47046d98552 0x14b429889c28e63 0x269a431c8c1185a) (w 0x2766357828101a2 0x1a9452fc4331695 0x29a627f8cad19c2 0x130c06881731801))) (q (q (w 0x6c53486ae952f 0x1f1a534c4ff134e 0x2a9e35787c78bb2 0x7c428e85211a09) (w 0x16c5d38c530476 0x2afe27f805d1852 0x35ba570c2f904fd 0x2afc570819313ca)) (q (w 0x29a402e8c290bb2 0x281c3f88a3d09fe 0x16cc19886890fde 0x2ec45534b2d8012) (w 0x2a9c17882a4954f 0x1a243f78a07165a 0x29a2152c33109fe 0x13fc1984aa7952e)))))) (q (q (q (q (q (w 0x2d8e712860c965b 0x10144f48d430775 0x15f403087ab0866 0x25ac2aa8193033e) (w 0xcac261827f173b 0x25cc2ed803f0d5e 0x1f745ec4ba792f2 0x204440987af168e)) (q (w 0x2e9c17889251702 0x2a9c4b985db165a 0x25e430e85550662 0x16cc01f82a512d6) (w 0x64c5704ba78012 0x2e0440887af0afa 0x2afc61489250bb2 0x16cc27f8a6900ba))) (q (q (w 0x25e430e85550662 0x29a6152896b0012 0x14244dc8ce11c49 0x7242a28b9c957f) (w 0x25e44b985db0b66 0xcc4357832b0d56 0x2aca570c27f0012 0x64c1e282831722)) (q (w 0x2d042be85bd0a5e 0x204440787af0f82 0x2b8417889251702 0x25ac30e85550b66) (w 0xcc455f89730bb6 0xa944bc8ba714d2 0x269c35742a58012 0x2e04545890094d3)))) (q (q (q (w 0x18745a088a8957f 0x22a633184270aaa 0x1fdc51e87dd139a 0xfc344861d0fe2) (w 0x2b8600485b30986 0x1abc5c8c5d9133e 0xa9419880091062 0x15545904b9d965a)) (q (w 0x2f6643c8922974f 0x37525efca5f1baa 0x244184bed87b2 0x2bb45284bef854a) (w 0x85410b87f7139a 0x52c08b42158d12 0x85417d817382e6 0x6c52f8dd5133e))) (q (q (w 0x2cb401f82a50662 0x16cc2618bef173a 0x2fbc1528b910012 0xcc427f86ae842b) (w 0x2e460f782d095db 0x49c28e85210a7e 0x2d1c3ee88a8973b 0x22a640888130f5e)) (q (w 0x269c5ce89251702 0xcc42618aed0bb2 0x25ac30e85b3007e 0x2bb610a800912f2) (w 0x2044395843d0829 0x251c49282571702 0x6c52f852f1baa 0x105627f861d0aaa))))) (q (q (q (q (w 0x130c20a8173134d 0x25e447d8aed007e 0x242d9821512d6 0x1f220b9c2a50662) (w 0x5cc4188ae10bb6 0xa944cf8009054a 0x130c4548bdc842b 0x25ac74e85b3007e)) (q (w 0x25e40b989730bb6 0x2caa0b9c009042a 0x309a10ac7ef140e 0x375435444159832) (w 0x2e0472c45098a12 0x37545ef861d1506 0x1a243f78a070d5e 0x5cc00d8b2d14be))) (q (q (w 0x242d98331054a 0x14be0b982a50752 0x23dc10ac2150d11 0x14bc15788a991f2) (w 0x328a297c2a50012 0xacc4674a5f881a 0x2b8615888e09507 0x295c0cb83ed14bd)) (q (w 0x27945a88cb30cc6 0x28f43ee89cd13fa 0x27f630e87f10fee 0x2a0c1d08ae10d12) (w 0x14bc2ec89a7026a 0x16cc19882a502e6 0xaa40d54a5f8012 0x103421587810e6e)))) (q (q (q (w 0x295c52881950446 0x1344f286650cc6 0x27f451e87dd139a 0x1cc434487f10fee) (w 0x297c74e88a90bb2 0xa940b983a10a5e 0xa941d480090b66 0x5cc32e404d82e6)) (q (w 0x13602682a511f6 0x5ce4f289ad0af5 0x269c28582cf0d55 0x5ce2aa8172854b) (w 0x10141fe8e271a7d 0x1aac35382f119c2 0x1de21d4c50508a2 0x16cc0268981154e))) (q (q (w 0x260471983310012 0x1d7413f440d809a 0xbc4285c97712fa 0x27c43be83cc8a5f) (w 0x29dc438817b04ca 0x1fbc3c587c10ed2 0x1a241b3835f0fe2 0x21544ac8c511ce2)) (q (w 0x25bc2aa89811126 0x252c4be89770bb6 0x132c29789290a36 0x1f2c3bc465d9302) (w 0x13fc4c0865d08a2 0xcc42d9840d1c66 0x2602680091302 0x1992026c0bd1359))))))) (q (q (q (q (q (q (w 0x1f743108bcd0446 0xf740974223939a 0xc8c361412f8ada 0x24aa206c6450663) (w 0x19164a0893d16fe 0x246c48b8e3f1591 0x1764639465d923e 0x28743aa8d2f0576)) (q (w 0x1fec487473785b6 0xb6c5b2475d9c82 0x4523bec6990d3a 0xa620adc15b02ca) (w 0x157443647cb81ee 0x1f403d865890db 0x22a62aa88f490e3 0xda1f9c3f31795))) (q (q (w 0x5024d6c29910b6 0x18544a9414180fa 0xbdc71249fd929e 0x9243108bd294bf) (w 0x2a9e62189549507 0xb6c69783070eb5 0x30c026475b84ba 0x2b8612b8b36809b)) (q (w 0x13e2576c385166d 0x189c4a544f9827a 0x313c47f4b2d9286 0x13e627c846e966f) (w 0x252c59685e117fd 0x2cb64a489191286 0x13e650584f9165d 0x1640d18305052d)))) (q (q (q (w 0x6160c28038973b 0x9fc05b819314b9 0x2bfa52ec3650502 0x399c5cc4aff8326) (w 0x2f4e12e89029797 0x20025efce511251 0x2f2c49d480186ca 0x2f2e2f58ce91296)) (q (w 0x13e25f7c4c10d21 0x2dc43db85ef0bda 0x13e621e836516fe 0x30064a583651275) (w 0x68c1828e931369 0x1202611c29b0532 0x309e22884fb096e 0x313e3048c438036))) (q (q (w 0x314e74e861512ed 0x260a651c07d1a31 0x13e4678c97b0c3a 0x231c4bd893912ae) (w 0x2dbc49a4cff90a2 0x24d2682c953128a 0x34662bd894506ca 0x3782693c2a11215)) (q (w 0x1b4636886071372 0x9fa4dcc6d317dd 0x33242354d2b8432 0x34fe2ed88f69993) (w 0x3322682cd0512d1 0x1a4a664c55506ca 0x50c06d4d438966 0x61455940db8156))))) (q (q (q (q (w 0x61622f845d09be 0x21e426fcc19101d 0xaf26adc43d1567 0xa2668cc7119a2) (w 0x15e413d40298326 0x2384153890e8af3 0x35be26086929acb 0x1a3a6dbc5f91295)) (q (w 0x39ec52b4dc98d9a 0x374e4c1897b19e2 0xa846f8c2a7119d 0x2f965f2893c9c33) (w 0x241270ec2a71229 0x242a710c8d7054e 0x1d744074ce599ca 0x389e5d887689c47))) (q (q (w 0xc2c5c08c37167d 0x38ae04c81e2986f 0x6a631481a91c85 0x69631081a50b11) (w 0x216c0d7832304a5 0x9e10d80268b13 0x2c21a3c3471b05 0x5646c740b1893a)) (q (w 0xfa61f48d3a82b3 0x15a24ec5050b91 0x15bc4424057856e 0x18862288d068b93) (w 0x3aa2314c56b163d 0x1614629488584ae 0x129e22784a6963f 0x372629c45d1d61)))) (q (q (q (w 0x15840d240dd80be 0x341e02f8dae834b 0x1532411c6531045 0x84691454d8022) (w 0xe261c48c5c9a47 0x378220cc4b70831 0x181e36a8607177a 0x208a58fc65f163d)) (q (w 0x115c0c248238646 0x10663698418830b 0xae262ecc9d1b25 0x65c4f242b98bba) (w 0x30c2364d3b8bde 0x105630e84149b07 0x3012184c309167d 0x1c4a59fc4c3086e))) (q (q (w 0x16b433847138f8a 0x255c6ad8982980b 0x364e00787ea9b1f 0x1ea26d7c2ad11a1) (w 0x37860068011001e 0x364e00680111b25 0x2f262728bc91afd 0x33426bfcbdf124d)) (q (w 0xfdc4078a1d0eaa 0x28841858b9510f2 0x20d44a5894905ae 0x3012668c2571156) (w 0x21e449d4c05849e 0x16ac21b8aa29c5b 0x17ac4be4aa38dae 0x17647168aa31566)))))) (q (q (q (q (q (w 0x203c0e38d2f1bfe 0x1f8c3b487470ffa 0x10f412b8d8f0d02 0x37fe15688e69b1f) (w 0x9ec38181790dc5 0x11042338c710576 0x1cac50e87550886 0x21e4408880f0e9a)) (q (w 0xc2c16b84f309ea 0x20e443b89571442 0x33446c788af12b2 0x24ea220c2570996) (w 0x2eb41c28e37082a 0x110220ac257087a 0x110628f851d0a42 0x2ed2221c4c119f5))) (q (q (w 0x29b44954cfb8da6 0x1aec4088b4717de 0x252c4a2830b0c3a 0xab446c4d8f927a) (w 0x154426284151c5b 0x33ec6c789b90442 0x9a45dd82fb0292 0x13fc35386ab0436)) (q (w 0x147c28e84410da6 0x130436b8a388443 0x11064938e51082b 0x1b7c1e8835b0e21) (w 0xc44375899b0efe 0x204406f86b717ba 0x29e412c825b1416 0x71c6a283890f2a)))) (q (q (q (w 0x249c2208917070a 0x87c451882d10d6 0x325c6b98c5a86b7 0x2d1c503857b1a76) (w 0x198c3ed87d70f5e 0x154449184270c3a 0x20b443584c10886 0x176436989291146)) (q (w 0x17ec5878b72884f 0x248a220c5d91232 0x1e644e684411512 0x5242138917038e) (w 0x1aac10d82fb026a 0xd6c27f86d30d4e 0x24a448c82690996 0x246c71f879d043e))) (q (q (w 0x147c28e85210442 0x247c6ad896e8443 0x147c1108941129e 0xd6e4fc81c68443) (w 0x7fa213c1c71271 0x31c442b87070e8a 0x13d44078a1d0eaa 0x28845ca86b709e6)) (q (w 0x25bc4b6821f1d56 0x155442088b71556 0x147429084cb19a2 0x2ec2220c67d0a3e) (w 0x1a54706444380aa 0x155415688dd098a 0x2eec17d81490886 0x1b4c58986a70436))))) (q (q (q (q (w 0x1474134844109fe 0x5242aa891e8293 0xc8c59a41498442 0x25f471187d88443) (w 0x110e12e8c148883 0x20444768a79038d 0x176447c8b8d1546 0x316233ecb9519d2)) (q (w 0x1a5647f8b3700aa 0x1a545b98bef11d9 0x13fc36986a70bb2 0x31ac47a867d11fa) (w 0x23fc47785210a3a 0x301233ec8f10a3e 0x2e5436b863d0bb2 0x252c4a48b2d0bf2))) (q (q (w 0x148428e8d930a3e 0xe145f7892a8bf3 0x1b4436989451712 0x24f44a5830b0bf2) (w 0x1b5c5da45f98a3e 0x974689869a8d2b 0x260c48a82db0bd6 0x110c67489128faf)) (q (w 0x28ca220c4410fae 0x25f45e587d78982 0xa6a3edc51f1306 0x153459a823f190a) (w 0x22de43c881114f2 0x28e633385ed0855 0x1a5422088b70fb5 0x10f428f851d0a42)))) (q (q (q (w 0x3012220c5550bf2 0x1b5c4a887db8c7a 0x2e540f285d90bc2 0x11044ac89571bf6) (w 0x110628f851d0a42 0x57245bc9b916d5 0x2e24260837b186a 0x2044395825d1206)) (q (w 0x1d740e380570d76 0x1aec408880f14f2 0x2f223aec43d00ae 0x32b429089e1030a) (w 0x13fc3558ce113a2 0x92c69141858da6 0x27dc42f89e5034e 0x204412e87af168e))) (q (q (w 0x21dc4a98951120e 0x61402b875d0d76 0x101420088b71d3a 0x17641958ce11762) (w 0x1b4c35386ab195a 0x17e422086d109fe 0x1f6a220c67d0a3e 0x17844b489670dae)) (q (w 0x2aac5ca85d90bd6 0x147c4b785210a3a 0x242c5d884428bf3 0x13fc3698185195a) (w 0x25bc21e85f912da 0x147c2208941129e 0x327c35b44418cfa 0x1eec50e8811147e))))))))) (q (q (q (q (q (q (q (q (w 0x27043ca8a7909e6 0x2f7c20a8917038e 0x20b448d886b124e 0x247c2aa89291146) (w 0x245c1bd83b8882b 0x2dcc20284011712 0x176430e8ce1061a 0x1a9c49186ab1202)) (q (w 0x1b4427f86d3030a 0x246448f891b082a 0x1104475851f1252 0xee62aa8442830b) (w 0x2a721f0c3e11225 0x184c44644158ada 0x110635b86b3060a 0x1a9a221c4c71465))) (q (q (w 0xc468444c78a12 0x1992284c033005e 0xe1c2af45f98492 0x19f611281f48abf) (w 0x2502368cdbb0fbd 0x984371475d9b6e 0x21ae3658bb48fb7 0x1ae2451c78d15a1)) (q (w 0x155452e46b9860a 0x27de4e1829a916f 0x2a7a152c2a5098d 0x86c18144c781f6) (w 0x2a2611b81d28607 0x153254ecb570fb1 0x2692551c3190636 0x1e9c21c87a717ba)))) (q (q (q (w 0x2c3e69f88f8934b 0x2cd2589ce9315cd 0xc345894b2d8632 0x2e364c482529713) (w 0x2ed614d89c30531 0x6360c684390d6d 0xb425e4c5e111ed 0x16b46a145078a0e)) (q (w 0x301662a896c9797 0x305612781b303a5 0x27de07d89f71859 0x1c32257c4af1465) (w 0x30d642288831176 0x184602e805b0c21 0x23d447f8c1111f9 0x315667f896c9823))) (q (q (w 0x316e48a83e11215 0x3102635ce9d1515 0x39da01bc2ab006e 0x2e2201bc0370d5a) (w 0x3a143ef4b89870a 0x1f443d4879f0fda 0x1ea64d08e648f3f 0x24e44ba8b891225)) (q (w 0x1f464ab896d1306 0x1f7e46e8ce911c1 0x241a0f2c1e5129d 0x138401b436386c6) (w 0x14743428c7d082a 0x1ab43cf40378a42 0x117c0588c53060a 0x28743d4479f88ba))))) (q (q (q (q (w 0x28d4408880f168e 0x2524213896c8f53 0x29e450e869b12ae 0x109e3ec8811101e) (w 0x250c4b381c71265 0xa9636982a48fdb 0x2e3c2b78dbb1d85 0x10541528aa3006e)) (q (w 0xb1414c40378a3a 0x148428e879f09ca 0x37541fe8dbb105e 0x1b4c35586a713c2) (w 0x2343f6479f806e 0x203c3d78a79143a 0x28d4046c7a91022 0x1d7408281e518aa))) (q (q (w 0x132c01b8b6b0f3e 0x15544d18968806f 0x28745ac82550e56 0x2044407843d0f5e) (w 0x316c3ae87d903ca 0x2b246d98b988f3f 0x2564628893b12fa 0x176421347a992de)) (q (w 0x9fc6cc82d51696 0x15243498da50392 0x10541ba86910a8e 0x27b43ef84c50a42) (w 0x316c3ec881114f2 0x1ea43cf81e5087a 0xa94265875d18aa 0xa8c46a42a5806e)))) (q (q (q (w 0x63c1da8caf1206 0x2e4c3d78b471cca 0x63c40889a4831f 0x1b4c35582f113c2) (w 0x63e1528b6b006e 0x1f440f2808d1349 0xa945b5818f020a 0x2a8c1124037806e)) (q (w 0x2a7416a8506811b 0x1d7462a87a9011a 0x137427f85330a9a 0x1474265803709ce) (w 0x35fc48f40378a42 0xdc0a48184811b 0x16b44f540378d2a 0x61610c81a08293))) (q (q (w 0x63e33b85430d19 0x63a152cbe10d6d 0x39b4147418f8dae 0xde3eb803686eb) (w 0x23921dac55d0b7d 0xa8462d44278fbe 0xde28d803689bb 0x2cb4299cb531769)) (q (w 0x152670c8dae8a87 0x166201bc51f006d 0x1652211c5970846 0x250a2a6c5991622) (w 0x312449946778c2e 0xe401d85988f3f 0x16f451386b48073 0x185c2ed85570f53)))))) (q (q (q (q (q (w 0x1fb6121865a8fa3 0x15344e189d50b2d 0x117422f8038905f 0x27ae0f382d0934b) (w 0x106e20f841b0c51 0x1a12513c05d1815 0xdc2d38037134a 0x23dc65788ec934b)) (q (w 0x1e7a551c8f911de 0x17fc2e8479f9582 0x167c6b64b4b83d2 0x19de33b894496b3) (w 0x2b32211c1b10845 0x1f457c84e1037a 0xdc3d0868500fe 0x14f42a0868c959b))) (q (q (w 0x1a3c2a2869295f3 0x8e411e859696d7 0x2e66657893a9713 0x2f864a5897d12ee) (w 0x8ce11b82330b2d 0x6ea11bc67d05a5 0x20bc12185a50736 0x6ee00781eb05a6)) (q (w 0xaac0c5865b1a2d 0x6ec03d816905a6 0x117422b84e1134a 0x6ee56680370d0a) (w 0x108621084250b29 0x443218233031d 0x298a0c7c59f0842 0x63c01c800d1712)))) (q (q (q (w 0x14842cf8421105e 0x244a01cc0370376 0x1484007418f861a 0x167c210803902de) (w 0x1aca01cc0370376 0x5bc00741bb96ae 0x8ce03d823682df 0x138c11e8a6300ed)) (q (w 0x1dc11c8a6289c3 0x13862708dbd0b36 0x13844e187ed0b35 0x146c28e8d6f0736) (w 0xe42b3856b0ad2 0x27446dd44e1806e 0xdc2d384e089c7 0x13845ac803689c3))) (q (q (w 0x4ac0b4823289c3 0xe42b5856709c2 0x169c6e48039806e 0xc7c6ed4233806e) (w 0x165632585d689c3 0x24ca2cbc5a716d5 0x167e30b89511162 0x1a322d2c2a711a5)) (q (w 0x2c545e3465b8da6 0x192c0da467d836e 0x1c24b8486836b 0x114428283a90d56) (w 0x1e003849c8753 0x175a00dcd870035 0x32642e98c991b0e 0x12760658484892f))))) (q (q (q (q (w 0x50419389c3162d 0x2e345888a88864f 0x1fb60db82528d1b 0x20be4b985e112fd) (w 0x26962ed8cb50d11 0x331a531cd030d55 0xc8c7094a898656 0x23d416e896c959b)) (q (w 0x7ac63f82ca9623 0x86433941eb801e 0x1a2258bc25103aa 0x67c0ea44ad895a) (w 0xacc46e4b5784a2 0x2e2615988d496d7 0x73215ec67f0579 0x2fc447e4c0b8b52))) (q (q (w 0x35d25f8c8f711f2 0xed2620cc2919c2 0x2c4448f4c538f82 0x315652a896c9623) (w 0x33f2638c0271ae9 0x93c1184c7d807e 0x31fe01f8c148463 0x1942520c3231481)) (q (w 0x276c4a04651836e 0x321649e89451256 0x2a263558a890d4d 0x246265ac5a91aa1) (w 0xbc3914cc79a5e 0x2eb62ab8bac99a3 0x245a67fc2a91209 0xd9449b4d17995e)))) (q (q (q (w 0x34fe1b28aa09a47 0x355a211c56b0845 0x2c345508193016e 0x351649a855706ca) (w 0x21da6a8cd171241 0x356e019802f1ad2 0x177e12585df0cc9 0x31726b4c20d03e9)) (q (w 0x12424cbcc9d132e 0xd341cd4c5d8e8e 0x2b165628688993b 0x198a2f8c5f11a79) (w 0xacc4694d3d8856 0x179c2f487029adb 0x234c15188ea9aeb 0x2f8e2178be28547))) (q (q (w 0x251a6bfc9d3006d 0x1cd43c34d879a46 0x16f239ac42b0332 0x185c5754d8f8816) (w 0x36666a380369b27 0x1a9c6d7c51319c1 0x25926d9c6d30d52 0x10042a84db7887e)) (q (w 0x300436e45518d4e 0x13da6ddcc511296 0xbac3b487031862 0x2b1c57e83f304e2) (w 0x6545818a1d0aae 0x7420caca3d1582 0x2562175c19d035e 0x10f44a64b0383ca))))))) (q (q (q (q (q (q (w 0x147c0044c31887e 0x25ac4da89728013 0x280c52949b592f2 0x31442374a038d12) (w 0xc1c64dbd9296 0x10f4622848d0e46 0x11ba001c6eb0ee2 0x169c33e472395fe)) (q (w 0x1da2706c5671b93 0xbcc5de4e138aca 0x1b4c711c6a90d4e 0x207410083769c5f) (w 0xe2a100c9e50cca 0xe0c4ce433b8676 0x180c5de438386fe 0x1b4c4f0481d8d56))) (q (q (w 0x11ba6ffcdff1c63 0x156c2ac81971362 0x17ac2bd85830cf6 0x25f46ff89830756) (w 0x1ebc465889310aa 0xe84600894b0f1a 0x17b403749b18d2a 0x1d7e4d8875e80df)) (q (w 0x12724d8ccf712c9 0x337224ec4bf08aa 0x18266ec4a5089e 0x1b4c50d4cf79c4a) (w 0x298e2878a629bff 0x8961128b330599 0x2cce4c18cf10d65 0x11d623a847d1c11)))) (q (q (q (w 0x24e25e7cc31179d 0x354c2378e0986ca 0x258c2f0895c9c7b 0x21d643a89829c87) (w 0x21a2444c8891225 0x24f202bc8b500ae 0x244a434cbcf1862 0x147c43448b59b42)) (q (w 0x37145a94bcf98a2 0x2326464879498a3 0x21726d0c23312c9 0x331242ec7fd140e) (w 0x100c2414e47896e 0x393e04c8cd69c9b 0x1da2694c09b1a51 0x34a406282731a42))) (q (q (w 0xfd437f86e90e3a 0x1a6423582090276 0x2874505843f1aaa 0x82609786d08277) (w 0x169c5238e0b0cf9 0x127c0b3854c84e7 0x1b4652d8ac282cf 0x296e7048c9312c5)) (q (w 0x82e10580810395 0x324e02d81e91ac1 0x347a694c50f0905 0x86e6bc850f0436) (w 0x152705c44f1101 0x12947054e518a1e 0x1ffe36b87fe9c17 0x382c01a85b1164d))))) (q (q (q (q (w 0x3c00680110076 0x13ac50987e68077 0x382c3f5836508d6 0x220422b879b0876) (w 0x1e34008800d001e 0x646bb8a8b1022 0x3400780110d2a 0xee01d8de11c0e)) (q (w 0x262401d829b0fd1 0x44006800f16a6 0x2aaa01dc4ab0a4a 0x378434a801916fa) (w 0x12dc3f5843d0982 0x37ec0078011001a 0x11145be48818076 0x2a2e5d18b089313))) (q (q (w 0x27345a8866114d9 0x321c3ca8799147a 0x15541c2836515ca 0x1a5400c89d31556) (w 0x39c007800d0022 0x37ec5a98bb51b16 0x1e6c22286cd0076 0x1fac01d8dfb0a3e)) (q (w 0x3c008800d096e 0x13046f084c5130a 0x169c761403b8016 0x3c0068035171a) (w 0x1a5c01d86950022 0x381c4408690806b 0xd43f386d30076 0x274c008800f001a)))) (q (q (q (w 0x4401a87e70da6 0x207201ac00f001a 0x16bc1e0403b859e 0xaa429f479b886e) (w 0xcfc1e7453f806a 0x1f9e2228be9091a 0x1fa201dc03b1c45 0x3c006853f0a66)) (q (w 0x36bc354400d8022 0x1a62007c6c91a3e 0x24ca008c4f30bce 0xbdc35445338bb6) (w 0x235415389028a7f 0x234440088d28fd3 0xd3c2cc47eb91ae 0x37646cf4801984a))) (q (q (w 0x22060ad832e903b 0xeda40ec2f11039 0x22442b680f90262 0xa021dbc4590d0a) (w 0x8440308891829a 0x1aa435584071afa 0x2ac683498585e2 0x224461f806119e6)) (q (w 0x1aa435584070026 0x141401c489185e2 0x22444c2851f0073 0x195a448c2f10d56) (w 0x26162408483080a 0x2352448c6d31121 0x1fc1974aab86ca 0x144c2b683de95cb)))))) (q (q (q (q (q (w 0x14a468f85d10ba6 0x1aa410784ff0c72 0x2c9e02a8bbd0bf6 0x2d4e3558515187d) (w 0x2db25bec3250019 0x14a40064b8d887e 0x28562228a149747 0x8be359822f0d6d)) (q (w 0xc8c19286510019 0x1be45df88ac8ca3 0x32066408810984b 0x2c2253dca7b0d6d) (w 0x2d9a643c6b713f2 0x12e46944d07887e 0x1e6a6bec0d51aef 0x241a6c5c4c3007e))) (q (q (w 0x1026ecc91b04ba 0x6ec4c0410d821a 0xa9c46e4de192fe 0x337a703c90b1bf7) (w 0x19040064cdf8ace 0x168c66f46438c86 0x13ac70d4cdf836e 0x388e34c89829c17)) (q (w 0x1d403c80770019 0x1de2228a7a80eb 0x2a6203cc61712f1 0x117403a4a7b860a) (w 0x10842a6445d88be 0x35c28884828843 0x59e0b384a088bf 0x14461b9898f00e9)))) (q (q (q (w 0x15a41cb852302cd 0x94c03d868c82cf 0x18c418a86b48a9b 0x1a360f882d0862b) (w 0x37c05f80bb135d 0x37e21f8d5308d6 0xa62112cbeb0449 0x11041828e7701e6)) (q (w 0xb324c7c8370d6e 0x89408b8a2702b2 0x566599896c822f 0x56434d87971005) (w 0x1fe408b827f05aa 0x17640e281c303ca 0x15b434283530b9e 0x384079886900ea))) (q (q (w 0x184c14b8299185a 0x1adc3598441060a 0x131436b898f006e 0x45e36b8a3514ea) (w 0x32066c0cd00e9 0xc7c00641598a72 0x33ac37142258642 0x263e19586a88f2f)) (q (w 0x24a4d7c61d0d65 0x5841974b3393f2 0x2f1a5f5c2d10596 0x35241664e57860a) (w 0x279c13a84709a93 0x39663d7878d0e56 0x24d449c8ce91261 0x399e57f84709cc7))))) (q (q (q (q (w 0x39c63d7878d0afe 0xc141868c2d07c1 0x39c460843e18d6a 0xdda72cc3651cb2) (w 0x3964276806f1596 0x5ec2f785ed06fe 0x1cac2bd857f18aa 0xf8440887af168e)) (q (w 0x23944b6861d0aaa 0x2c0c42888c7111e 0x197c36686d31306 0xf866a3843f06ca) (w 0x14a429582210069 0x11840158a8a9597 0x240c49d861d1d72 0x224449a8931125e))) (q (q (w 0x14ea230c5a70b5a 0xa6c0b2832d00fe 0x169c01b8891052e 0x176c6dd4e598916) (w 0x11826ddc97d12ee 0x1e345a38645189a 0x36ec74e86bb1022 0x2dc2898cad1762)) (q (w 0x70c13f828319c2 0x16b414c829b060a 0x2b2c144803710d2 0x169c24584b70d16) (w 0x17140e18e5888c3 0x12dc2628acb08c2 0x97458f8a1488c3 0x1916494896f12fa)))) (q (q (q (w 0x191474e8b8d1bf5 0x2c7c27c46459762 0x20f4459895f12b6 0x2e4a322c6970c8a) (w 0x3a745c64a158916 0x191448a89091216 0xca2322cbb1142a 0x15ec3d58a7713da)) (q (w 0x17643f58b9306ca 0x22443f486451a3e 0x12dc01b8869098a 0x14fa194cbb10916) (w 0xca45de82f71a56 0x36bc5a942f78d16 0x118417b8329995a 0xbde2d385ad0d16))) (q (q (w 0x11860bf826d06ed 0x80669d85ef0401 0x80468a84610afd 0x5fc2aa84e909da) (w 0x34c0a7848288c3 0x14fe18c8d4e829f 0x1d2322c1690019 0xf7a22dc45b08b2)) (q (w 0xff62e885d707fa 0x1a2e341845908ae 0x30223f5c0db0501 0x107c2ea4a158c92) (w 0x31363418c098ba2 0x1912695c75f1275 0x1bda69dc63d0c76 0x23fc47488ef09d6)))))))) (q (q (q (q (q (q (q (w 0x1f45724d4f91e6 0x287438a895e95cb 0x1ad40c4880f09d6 0x36be0738c868e2b) (w 0x187e30f8c690cc5 0x1a62634c5a91add 0x18f40064ccf999e 0xabc4c0463d8c76)) (q (w 0xec40c286729adf 0x341278c151816 0x6dc2d1859b1b8a 0x2c5c0d081d0830b) (w 0x3cc0c284170082 0x37dc2b5859b01fa 0x291c0b28b151c02 0x3ce0db85a3178e))) (q (q (w 0x292a0c2cc5d0d01 0x1d6220bc39b082e 0x14ac00647598eca 0x5c1a98d008a57) (w 0x292e2d38d4286a7 0x290a58bc9891279 0x14a42954c0b8d9a 0x2d4c0138db28a57)) (q (w 0x3846114c5d995a 0x263e17c898e9847 0xb06160875909ad 0x24d44998eb9194d) (w 0x2f665ec897c8eb3 0x162a555caab11ad 0x15862b0876902fe 0x36ee4768caf11dd)))) (q (q (q (w 0x37ee46782a711d1 0x23fa6dbcdb71295 0x2462700c92904ae 0x396648f8917156e) (w 0x2402738c1690d85 0x2a1429542a38546 0x190c552800c950b 0x2d605a8074954b)) (q (w 0x14a4542840d16f9 0x143c26d8d28950b 0x11144b244db9476 0x10fc4954a3b92b2) (w 0x95c3404e77925e 0x106667d84189cf7 0x8ec63b8c9d0b29 0xf246e84c9d8ace))) (q (q (w 0x27d60d889f49ba3 0x326ddcdbb11f1 0x1a2a73ec64d0c9e 0x23a20f6c45b03da) (w 0x271a2a4ce190a92 0x109c473468b8aaa 0x271e60882ad084f 0x351a6e4c6831b91)) (q (w 0x13746084e198956 0x6b414d8a131816 0x12ac22d85a70b5a 0x148c293800d0162) (w 0x351a058c4ab0d26 0xf622d803d0932 0x292c47a84c71a4d 0x1ad20d6c0b108b6))))) (q (q (q (q (w 0x95430e830d1902 0x24ec3af8a7e8933 0x1b3460884991306 0x12cc32f85850d22) (w 0x6b421d844f0162 0x126471880b08933 0x1b4c3668c5a8933 0x12cc22d8691098e)) (q (w 0x1614058865f0932 0x131c22d41ad835a 0x2f2c48744998162 0x1d7e0d684990162) (w 0x6b47258bcb0161 0x2bc09840b18ebe 0x8f467782d305ea 0x109443886591b56))) (q (q (w 0x2532057c31d0d86 0x138c1d441ad8956 0x1c35584bf1baa 0xe628f80390466) (w 0x1b4c59c43a98da6 0x9f417d43a98752 0x30a213ec14b042e 0x1d2271c05d0656)) (q (w 0x35fa32cc5690ad6 0x1021d4c6d30752 0x165c01b475f8982 0x2394153891294ff) (w 0x2f2e15688d69673 0x338c55882130341 0x32062628d468343 0x166a0d0c5a70341)))) (q (q (q (w 0x2e8432c4cef8c86 0x2e8663385828cb3 0x1a4a6bfc4b71a8d 0x310c53f8dab896e) (w 0x29fc1d486091887 0x16b43ff8a7e9c97 0x127c5e14e839c96 0x5a44fb4cab9956)) (q (w 0x3a1625989910732 0x2644742880d1955 0x2a4c22d4cab8966 0x37da549c0fb1956) (w 0xa8448740f581ea 0x37de0708b089957 0x14663558519187d 0xbcc1678bbf0d4d))) (q (q (w 0x2b740c84c3f8a32 0x3a162278dbe95bb 0x1adc0708c891021 0x216c0d783050536) (w 0x111434284530032 0x207c7428953070a 0x25a4613849d12be 0x2784366897d126a)) (q (w 0x1a32644c4431902 0x3dc5ef89710262 0xc1414d8ab31626 0x289c42d81af11f2) (w 0x644c6838500ba 0x114c23c895306e6 0x10ec227845508a2 0x25a42aa8443126a)))))) (q (q (q (q (q (w 0x11e64be897b1902 0x207c6dc80cb1c99 0x2ace07d8cdc903f 0x12fc23c881f0d09) (w 0x3a745b844798886 0x25a44be8479020a 0x2acc4a98359126a 0x38c44f18c810886)) (q (w 0x320408b8bd888f3 0x25c240fce3112fa 0x20445a38ae71912 0xe1423c8c1f103e) (w 0x110c49a8c8112d2 0x254a40fc9e312fa 0x11e460f881f1d0a 0xa54201851088f3))) (q (q (w 0x4c00a8455093a 0x53c030449d897e 0x67c03a834906de 0x12fc4c58d0b131a) (w 0x1446221849d01aa 0x1214229898d0031 0x110c06a849d0a22 0x11146884019897e)) (q (w 0x11e4655449d870a 0x257a00cc01911f2 0x251464080370f46 0x11e64bd897d0032) (w 0xa6461680e11d11 0xa844878479060a 0x110c561880314f2 0x25144bd84eb087e)))) (q (q (q (w 0x320400c803712be 0x12544fc811688f3 0x38407d8953070a 0x11fc14c89230d22) (w 0x24d44b483050616 0xdc4af843f0886 0x25f400c89451902 0xd6e1ad86b6822f)) (q (w 0x248c18d852313ed 0x254c61684eb1442 0xdc4af897d06b6 0x110c49a8019128a) (w 0x45c4bd8c8112d2 0xb9c57d8d7488ff 0x62433a880f06fe 0x3a743d38b131b82))) (q (q (w 0x22fc443884912e2 0x1d20c4c97d12d2 0xb4434681e9076e 0xa046f581190192) (w 0xb54491876719ae 0x1f6454e8a21101e 0x254c23f890f0312 0x11e447c811706b6)) (q (w 0x10fc221893512d2 0x257c4a2897b09d6 0x25f46408019006e 0x662628a1313c6) (w 0x19ec34c84650af5 0x33c106881c822f 0x5360a68bbf0a0a 0x26b20c4c43d0991))))) (q (q (q (q (w 0x387c4a0420d901a 0x206441b8074876f 0x1b0c327852a8887 0xc7c5d144658d9a) (w 0xc945d144798642 0x39c46a43259662 0x33945ae848f1592 0x23e415688e088ff)) (q (w 0x63c4c144bf8032 0x144600c88e0831f 0x193e35988791d19 0x258c49c898912ad) (w 0x20364bd898312da 0x10fc27483611519 0x33c40c786b486c3 0x4c08148199306))) (q (q (w 0x4e00981308207 0x1d200ac0150261 0x2ac03a4095812a 0x4c622a80748157) (w 0x1d2056c0ad00e9 0x4b403a40b38166 0x3260648074825b 0x1d2065c0cb00e9)) (q (w 0x4a403a40fd81fa 0x49609280748253 0x4c203ac0cf00e9 0x11640b340cf88a6) (w 0x59e28f82088263 0x11fa104c5550c3d 0x147c05744558916 0x11663588a9c815f)))) (q (q (q (w 0x1a12027c04f0401 0x1b143614201819e 0x11b434f894888ff 0x15c230fc7890ffa) (w 0x15ac054458f8b1e 0x33ec491481d8ad2 0x26b615688ea903f 0x1b244fbcb310a55)) (q (w 0x282c09d8d52953b 0x189418786b48277 0x2acc047870c9567 0x273e5cd89ce8e1b) (w 0x1bfc64f862d0d69 0x1e72008c0830022 0xf3a29cc5370a72 0x134c727812100d6))) (q (q (w 0x32f2035c43f09aa 0x2bee460879d8366 0x242598c1b7053d 0x1f5c6a8409187e6) (w 0x246c568878f138a 0x2b464f08c0b11a6 0x139c28788eb1232 0x248c36486a71b66)) (q (w 0x1b245684b5d99f6 0x24642738cfb1246 0x1bcc5974ad18a1e 0x2b445b188ea96e3) (w 0x2d7467d8407004e 0x1b046ed891e804f 0x245c48d8b730a56 0x57448c84c10956))))))) (q (q (q (q (q (w 0x33844f184010832 0xcac0138a890d56 0x176c364861316ba 0x9e67d89231242) (w 0x1e542608a3d1a2d 0x106457985511232 0x1aac67089e31bfa 0x33ec49189211512)) (q (w 0xc8c29286c91ce2 0x9e013847f0a56 0xd940aecb710f65 0x16c4200c9171a2e) (w 0x139c2878af91232 0x2484292891b004e 0x2402013ccfb1246 0x143c54445518552))) (q (q (w 0xaa459a89008d83 0xc8c2a84a89924a 0x14ac01389251512 0x187440f8926804f) (w 0x15544e0828f09d6 0xf1474a85388aa3 0x18e436184d30cba 0x1e244908a770ec6)) (q (w 0x2adc23585d90bc2 0x245c1b2843f123e 0x33ec49384eb0d96 0x14e601b891d1232) (w 0x10fc5b284eb1cb1 0x36cc151465d9232 0x17642ed8921153a 0xa8e48c843f156e)))) (q (q (q (w 0x1a9c0138d8d1359 0x278c46982a309ce 0x248c32e89270d8a 0x247448f89170a72) (w 0x130400542a3806e 0x26e449342a38546 0x14e6260814917be 0x5245ef8a13124d)) (q (w 0x245c2a8891b0956 0x247c48e89190a72 0xa8e01b82a31252 0xa8c29cce310831) (w 0x154648f8bdf124e 0x154232ec5ad1b55 0x154615184b70292 0x331461384fb1d89))) (q (q (w 0x942a846cb88a2 0xab446940258546 0x942d388eb14ea 0x204c51f870c8547) (w 0x11744df4551900a 0x2f5c275891d1c96 0x13143698041124e 0x2d646a385a713a6)) (q (w 0x9463480250546 0xcde16a83368547 0x941518d7f1231 0x1c3641f80748547) (w 0x9240fc44f137d 0x40a4d6c4b71a8e 0x40e14b829b02ca 0x38d4342856900e9))))) (q (q (q (q (w 0x2a265ac802493c7 0x942d38a750b49 0x100470689208b4b 0x2a2449182a3004a) (w 0x246448d85a51202 0x31a40128e19135a 0x2b6c7514025804a 0x10061718d548547)) (q (w 0x1da451882710d35 0x9c62aa8a3d143a 0x39422d2c62f13fd 0xc9436149ad8daa) (w 0x100e2018372864b 0x1bfc03781970b05 0x3abc0af801493ff 0x2a240af80129513))) (q (q (w 0x2a262f088de82bf 0x250a568c5e11265 0x17844a84af38bc2 0x22ec4e7896695f3) (w 0x30d25aec5e10bee 0x116a5b1c5e10bee 0x10824c9c6831326 0x264c25080f901ea)) (q (w 0x3e64c984a081eb 0x4ea210c25f1c25 0x17844b3413b89d6 0x13ac21f8b769327) (w 0x32d41d8867296cb 0x343218235182a 0x16845e38a4702ca 0x212c1d8c1b71b8a)))) (w 0xb718bb2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3813566278611518952213380177005567523044851718),(2,15089733908562725355524),(3,9445872513348911431893),(4,136355080093915),(5,17114800344),(6,13825851550),(7,140204713017525),(8,4259959583221098845728643419258503898102546436),(9,981874339568910491),(10,981891931754954907),(12,136905305038960),(13,1049463522445557957),(14,17716936713),(18,16711630906),(19,1148557008905388090),(20,127552475947045),(21,12281241623),(26,136903023509662),(27,136904634491092),(28,1153060609539662011),(29,140754468823227),(30,136904701567187),(32,13423018121),(38,25692219556204164505796614),(39,61151708623732728287013357033615392772),(40,15089778950057228369924),(41,1711436583582212125),(42,1153060609002922204),(43,139650460467263),(44,1720444883825385534),(48,13691617436),(53,3858478138927570456902195939769119543335813141),(54,126457461932231),(55,14315182367881767813124),(56,12617949221),(57,12147204133),(58,959373385405841557),(59,572007186294161470),(60,9150665994297548857451),(64,16107577515),(65,208915598581789),(66,1477298332434505745),(67,14094852773211485650975),(70,9372081028507381481530),(71,25636626463),(72,13134626769917887266893),(73,1540287703517159497),(74,13020446739),(79,188022327042067),(81,103373414358607431060406296),(84,106663500767381),(85,106663500800149),(86,116011497177237),(87,633902378470248627224138178743),(88,1121514518876848308),(89,116011497177243),(90,7748506298356499398804),(98,10182836931263069331474),(99,10182981046451145187346),(100,873797844385079445),(101,959373384130699413),(102,959373384130732181),(103,14295916706),(108,810737553594581141),(109,116558635663509),(110,855786745685713044),(111,3791296840221634264565139832245526067243171844),(119,10256632915856673923090),(120,873787398823288983),(121,1085494516809916596),(122,8560329700476840362137),(124,8560329700476840362134),(126,968380584794800279),(128,819742003801809045),(129,963870936712634520),(130,138554573144173),(132,1711436585125650469),(133,8117526774614708134039),(134,119310434623625),(135,210015244574767),(139,14021128846213328314451),(146,873801142919995547),(148,873801142920011931),(150,986394983572717723),(151,1062978719441445059),(152,1044962121640239299),(157,1032479775053560347006257381380),(160,113812272791734),(163,995399983804268701),(164,16712081624),(166,76472712510875412037148821),(167,7969952822024561991833),(171,15975290227836303171606),(172,140202162634926),(173,972882533544042632),(174,1607835650345312324),(175,119857237680279),(179,584378731052155641030222561406),(183,8892375605648972603550),(185,7220805245081456353340006162628614),(186,12483518613),(190,1342104577746755623),(194,3615953696699328118806),(196,1860056470931546191),(198,1720503715952509055),(199,1144052856032034879),(202,1032479775643851669708254265348),(204,1315079681447600162),(208,9187518980838674153608),(210,1612350795918204963),(211,1612349146650828835),(212,1612347497383387183),(213,1324087980348203042),(214,1121516168546041942),(218,1058473471284887727),(221,572025879535517756),(224,1711436585126027349),(227,1540287703248707657),(241,6369414459848786694579663816376346),(242,9298240003518382465110),(245,9408767322481753350302),(246,8781708643209840279710),(251,544982289659494429),(253,1342104578082299938),(255,1342132618984276011),(256,15168348322),(257,1148554810351902895),(260,13578415989046484197455),(261,1080962878092394632),(262,118210520662199),(266,69827109462123),(269,140204712829101),(270,1085496715363393709),(272,17114259631),(273,1914091971288031279),(274,140201558532283),(275,103373340571621238872670229),(279,25636626479),(280,8892402604705205051562),(281,136903896236219),(283,8633932013241286017178),(290,626468994619286449688080244892),(294,1116991672023973949),(297,1080991465596043400),(307,1338782651207984607975840436764676),(312,126035128889809657284673589),(313,136904701567159),(318,103916332425365),(327,4058747620859629445193),(328,11437553315291882373142),(330,8117540287063797440665),(337,881485247728355371951600754724),(338,572025879401054268),(341,1058450378587398298),(348,948299853193923863182257569851),(350,11584929111147557642266),(351,6937178365188342412731275467743314),(352,1866207013408813317691601699815450),(355,954852741670437013),(359,1139541013624758459),(372,208915598319661),(373,1044935731011936392),(379,76473745618632026269065303),(382,209464213725252),(383,14228742341),(385,1135037410910306460),(388,1414162722144378906),(394,1720444883556589615),(395,210015244214303),(402,1153061708313223351),(403,8560149539996856205448),(404,140754468823221),(405,131957302050973),(408,1153061708312797359),(411,1441255788768526368),(413,12027664488512367419461),(417,128451984265228652957433923),(419,119860593516741),(425,71335294344907292147138732),(429,4685936913318305931326),(432,544985588395778121),(433,963886880704323638),(436,1459212463790161989),(441,112163609419970),(442,41875428520562910528653271909022736457),(443,188182603630512922330168164356),(444,1477297239432437777),(448,4685981949314378358857),(449,17115291237433247915540746219387142148),(452,572013783364026447),(453,12027664488512367419458),(454,12027736546106405347394),(461,963883583378350274),(462,131953610137712),(463,1035945575865442498),(468,16980582619),(469,13135613073079688339529),(470,138554169589859),(471,71334740848004541286244489),(472,1085497268072161463),(473,1058439382061842595),(474,13355938164705535516714),(475,9298194960924904570973),(476,572013783028293687),(496,42706500219409309524036732447068069912),(500,1486237360290619461),(503,1531271707766693965),(505,195719647174733),(510,71939757254718455763452074),(511,1711436585461702709),(512,1711436583985127477),(513,121509458256066),(518,1153061708514123951),(519,1477241706377764937),(521,562167573919715776909295798469988387520518),(522,15772377283),(523,633898146454999612642135916720),(524,139104932765848),(525,1040445327000658083),(528,1878059873988960291),(529,127558852665507),(531,9372081028507381202968),(532,15385080012813586153514),(533,1513254010252525640),(534,54500619650197871383622213826284421126),(540,1035927978377003071),(544,1720504262822486143),(545,129207784612002),(547,188022327386179),(548,188022326992915),(554,103371643980144692064608338),(556,72544035498876616435269692),(557,14430134434),(558,14698569890),(559,972894631594729629),(560,275402812170911861900317869004001260296091631219687428),(562,140204444573886),(569,960756323050346804231322861572),(570,65592084914384825035800735),(571,8855491124149307170868),(572,17114325179),(573,1139531664554631277),(575,1148557009912447166),(585,1860040527677186101),(587,1071985917353828522),(588,1121514518876709044),(590,4685954936513311203401),(595,1139528917520392345),(598,66527702081604),(599,16711868617),(607,136905305260144),(611,118209782243481),(612,1860056470931521615),(621,9445872508950663569618),(622,9372081028507381448757),(623,1724932538856071221),(624,1153061707843068079),(625,9335133493865227919517),(635,230284051237417362433687814148),(636,20605326119329350472211445822240456708),(643,103366643802266),(644,463924643528065031),(645,76775645036630012224061561),(648,136905304703000),(652,1153060608600088764),(661,2089134),(663,628950013370554905453929676921),(665,1053952271551668296),(666,8707921672960772366511),(668,16980582613),(671,1058448729051619482),(673,113262248517790),(676,12215287960),(678,8855513643248700932232),(680,70451659952139369879829161959344881668),(687,1612349146651091011),(688,15386196902770717016099),(689,1896074272699867186),(696,1035952722691031239),(700,93091309811315878329204756),(704,3984938119419493163028),(708,9408920469058071322760),(711,1049463521573142727),(712,8338770589565932830883),(714,8671010170415783207082),(715,2040039),(719,4746613746042282038699577865633877),(722,13208440770560141156425),(737,544992185599803465),(738,954862637811957911),(740,8892402629444485013660),(741,8818602137952919707802),(751,1657386792662163501),(760,1711436585461522509),(764,1657386792662171695),(771,16980517045),(772,138554573168874),(773,8781708649255744790698),(776,138554573168797),(783,1020138762519694994750529044500),(784,986405430141468826),(788,1071983718196240547),(790,117572721930475793989894150),(798,132507192090782),(801,132507192058014),(802,13825990830),(807,1720507014487425151),(808,9408884439712504733879),(810,229260322119787),(811,112161730027669),(812,1040456322788065461),(813,139104932921560),(814,16712081621),(826,4686036005156035461182),(827,8855491114250145751124),(828,66527030706212),(830,127558852821175),(832,235302065684530),(837,3984960640716366225458),(838,1058449279075770522),(842,2040049),(848,1711436585461579836),(854,927846539149631651),(860,860257355198947366),(862,9298122893429356421191),(864,77380587588830131939393716),(869,9187464955787302469818),(872,187475121897525),(876,128655075254378),(877,14351864145614343290884),(878,3984938119419493122068),(879,14499438098204019703812),(880,1769969080590188548),(881,14647012050793696116740),(882,12752183319),(883,14942159955973048942596),(884,14794631044877875544068),(885,15089787958356128956422),(886,4612194985665668808784),(887,69826169856038),(888,563012082405703748),(889,3514709),(890,3547457),(891,572025879401300023),(892,12550840493),(893,118486831890790957193920536),(894,3252489),(895,14315015698961427202052),(896,14499483139698522718212),(897,14610163604140780027908),(898,14794640053176776130566),(899,14942204997467551956996),(900,124825206806384765433315395),(901,14351918195407746891782),(902,8670929096825860694165),(903,14610172612439680614406),(904,126034132625999394608021571),(905,199567937781810),(906,594277110000187534396092825660),(908,3219733),(909,3252501),(911,3186967),(912,3252503),(913,12544601168389796823077),(914,3219739),(917,231453774987314),(918,90717830348898),(920,131951596871792),(922,200569863221943476769842831394),(923,1032513932521261816584677580850),(924,163424407381511107640194809860),(925,3252519),(927,3186987),(928,3219755),(931,3514711),(933,3416373),(934,3449141),(935,3449143),(937,3383611),(938,3416379),(940,115461271264304743219978312),(941,563009331009085466),(942,9372081028507381694548),(943,136903761526921),(944,1144050657008746559),(945,3383643),(946,3514715),(947,3416411),(948,229254751731762),(949,3318085),(951,3252551),(954,3481929),(955,3514697),(956,139648178307193),(957,3219787),(958,1711499812279394396),(961,8377598313280522735265044985069572),(965,66528037658660),(966,3449173),(968,1932090974889607188),(969,1540278906819698713),(971,1032561981677167196013498253316),(973,1085486270942593160),(974,118209782276258),(975,107603031922717144818294820),(976,127008761307302),(977,4686035994709131247669),(978,9298194910891220082801),(979,14094393464882962882622),(980,38387453542908282603651134),(982,4605237288308995768375330607679298245719277572),(983,3449189),(984,1531274456545771593),(986,7708172375834577498917506504155218),(988,188572821504050),(989,572013784102199369),(991,3383659),(992,3416427),(994,3481963),(995,1067456477927514210),(996,128654941036650),(997,104465886863513),(998,3187055),(1000,572019282264277054),(1001,229256563884091),(1003,2040009),(1004,14094456518576281403519),(1005,119988322814695694584037380),(1006,3481969),(1007,8855473066866287550488),(1008,3023177),(1009,227055728476210),(1010,98966248038424),(1011,258939181333709314418356290341110059118840541519937542),(1012,109963377836104),(1013,954866487243530392),(1014,8855482117500010086536),(1017,207266331328604),(1018,8670987630974753603747),(1020,76171182144862937689981130),(1021,1878054926186668087),(1023,136905372795093),(1024,70126220951341723637317798),(1027,1715922041267961876),(1029,3137905),(1030,628949711139082004442771947644),(1034,2555858464789129534723152861593606),(1036,115461787854225590344188007),(1038,127008827957397),(1039,129208120172757),(1040,115461338865827),(1041,1148544913002389679),(1043,208915598630941),(1045,1540278907021025305),(1047,1135043461243666541),(1048,131953475919984),(1049,11584834534455803985939),(1051,15772328131),(1053,1085498367583994039),(1055,15772303523),(1057,117658147291287),(1059,4464494916890578559001),(1061,131957099831405),(1063,208915598770221),(1065,195720318378052),(1067,11585118262331840045098),(1069,12752183459),(1070,209469448831103),(1071,572019282331656240),(1073,120410953146521),(1075,873798943896707223),(1076,119861130461267),(1077,17114800369),(1078,13355951675504417628234),(1080,1080995317913796767),(1082,1144052859521712237),(1084,25636626491),(1086,1612358492768493606),(1088,76774759399256391184228488),(1090,11585118260682169860122),(1092,1135035761172521014),(1094,1071985916682657955),(1096,139104932552885),(1098,1044953874698936456),(1100,959370086870974617),(1102,103912238424172),(1104,8781713157805590405283),(1105,15532572889063621042201),(1106,1116992771199557683),(1108,126455917600820),(1110,1139540462862295221),(1112,4612194975768654815305),(1114,1135009372893061174),(1115,6936790979877899223113),(1116,1711436585125765173),(1118,32644613074284487991795737),(1120,118209782268057),(1122,140200283398310),(1124,1544785255562125380),(1126,1720475674110582894),(1218,71636972352453842398707867),(1219,103366308167801),(1220,4685981958111075426377),(1221,117110136406169),(1222,12148039828),(1223,9445872508402115453085),(1224,7969961829224420925593),(1225,1053968765031391334),(1226,74962256307222364193259588),(1227,960756323050513455011801989124),(1228,4612194975768520573001),(1229,14462598659850004201478),(1230,1582191371073917402547305542893572),(1231,126455917781094),(1232,208915598770229),(1233,208915598811189),(1234,544997684701651024),(1235,139104127639708),(1236,4464621031426389368905),(1237,195724143591522),(1238,139104396075221),(1239,210015244656743),(1240,127248814442283159666745394),(1241,1711436585126027341),(1242,108208011521562439939194918),(1243,8781708649255677542556),(1244,16980582601),(1245,16980517051),(1246,3615971712746970824724),(1247,15772475602),(1248,463921344993206345),(1249,113262516822174),(1250,3481957),(1251,9372081028507381432472),(1252,103366643671194),(1253,1531305793096949842),(1254,3481959),(1255,38094646352575030115476774174121510233378448785412),(1256,140754468577483),(1257,17181909223),(1258,131404995747998),(1259,563010433741979690),(1260,9335110968168362188953),(1261,13208377722364716834889),(1262,1630365194897940522),(1263,9445881516150992011439),(1264,17181909145),(1265,1040448626005287061),(1266,195720318345252),(1267,1603335349118509092),(1268,3383655),(1269,846779545894019226),(1270,1540278906819895321),(1271,186923084324869),(1272,1540287703248683087),(1273,1540287703517159503),(1274,1040455773166575779),(1275,140754603040951),(1276,3137879),(1277,9372081032906099441784),(1278,8855473100950074122326),(1279,7870456373679777930733653311225860),(1280,3088753),(1281,66527366266918),(1282,544996034964373574),(1283,3383679),(1284,207266465562683),(1285,3416405),(1286,2924885),(1287,2292105426830165765949484571869188),(1288,3615944689499939045396),(1289,16980582616),(1290,8671010170416655884454),(1291,16712007895),(1292,140754200223945),(1293,140754200223957),(1294,3416445),(1295,8117540287063797637315),(1296,69827377725499),(1297,12544177830023884349465),(1298,116556353429509),(1299,138552223965364),(1300,1139515171880214682),(1301,210015244656719),(1302,1116993324109987942),(1303,25301082174),(1304,1603350194404778020),(1305,16711876809),(1306,1720507014756221055),(1307,8117540287063797637321),(1308,911225422852347127722418962480),(1309,1144034166481862739),(1310,3416421),(1311,25502392365),(1312,1148518522038804630),(1313,17181909207),(1314,495231026451139551355619393590),(1315,15503646870),(1316,3137657),(1317,136904701567129),(1318,1148521271623344282),(1319,1071984270166999223),(1320,1612358493171146790),(1321,196819494158374),(1322,196819964190790),(1323,1612358493171146822),(1324,544986138285875268),(1325,102767992808151307715838037),(1326,6936790977129120153673),(1327,16980025517),(1328,210015244574799),(1329,1153060607123562683),(1330,1035941177416278213),(1331,23892639749),(1332,1139539913106489500),(1333,208915598811195),(1334,13208364209366475923529),(1335,13208364211565834723401),(1336,196271349284926),(1337,495455339551440964),(1338,16712007833),(1339,3383639),(1340,3449175),(1341,12818833529),(1342,25636626487),(1343,16711901396),(1344,3137917),(1345,563012082740985903),(1346,1153061709319905463),(1347,186931338715141),(1348,1053925884077907992),(1349,572017631923200022),(1350,544986138151632964),(1351,128651249950725),(1352,1157543861758902408),(1353,1121523315238166681),(1354,2695289),(1355,110513066582169),(1356,8523817022),(1357,3407993),(1358,140204713009335),(1359,12282257558),(1360,544982289659494420),(1361,107603253436816251594113076),(1362,77380144830941916288368798),(1363,127248593063336578107744306),(1364,140200283398294),(1365,954873082366435352),(1366,136903760986184),(1367,1148554258851151992),(1368,1044962119425327240),(1369,210015244656687),(1370,4605253625684767295239061072528333671166427140),(1371,3984960641266122113097),(1372,3121273),(1373,68727597793372),(1374,196271215050844),(1375,1720477324451766382),(1376,195721459228708),(1377,208915598639157),(1378,544997684500144201),(1379,208915598762076),(1380,1540287703248683081),(1381,17114800311),(1382,140200014897302),(1383,1603340847549161545),(1384,1053952272356974664),(1385,14094267337698205089876),(1386,102266125508775),(1387,1071983720075436230),(1388,139102651064468),(1389,195728975388708),(1390,107603142720299920291815527),(1391,139104060408025),(1392,34156102471260894323499061),(1393,1062978718233223331),(1394,139651869827254),(1395,1612358492768493638),(1396,30830375736082308503060484),(1397,1630365194897940554),(1398,34156102471263643907989554),(1399,569483248557709473859642834972),(1400,2089303612203088261587729672962052),(1401,1053958869426741332),(1402,195720653922372),(1403,3615953696698589962265),(1404,1053959968938369110),(1405,118209782235289),(1406,208915598762044),(1407,12147007509),(1408,195720251088973),(1409,9372081028507381710934),(1410,139104396083420),(1411,195720318378020),(1412,188022595969046),(1413,886441843404343959966637113382),(1414,544989436686442532),(1415,1080992565509857332),(1416,9298194943330571042877),(1417,572015983460925502),(1418,8560329705972787765414),(1419,529902414568564291114159997001),(1420,486442641329111076),(1421,210563725279268),(1422,1053968770736341154),(1423,1144042955796766823),(1424,66527702040612),(1425,8855509136350269907053),(1426,1531274456680013844),(1427,1153061709319905515),(1428,1603350193397997645),(1429,210015244656747),(1430,12550856879),(1431,1531274456680013892),(1432,127006345191574),(1433,1724935288239349833),(1434,12752183471),(1435,9371999958213174616116),(1436,138550680158332),(1437,1544788553761251383),(1438,14021056788617881100317),(1439,1085495067035615385),(1440,1603409575146987618),(1441,25569517678),(1442,4612194981816304312393),(1443,3449191),(1444,3137895),(1445,8892402629447102455981),(1446,8523817070),(1447,7969930299079226622021),(1448,195720318345284),(1449,140754468823228),(1450,69827109462119),(1451,1085495065693233288),(1452,16712081639),(1453,38387564232380472663433271),(1454,38094646352592810669632841136509364795823716614148),(1455,1711436584052023349),(1456,17181909205),(1457,579393721339162456438645964828),(1458,563016479982395465),(1459,4612172461069388365874),(1460,195726291542114),(1461,126454038732902),(1462,4058747620859629420617),(1463,3984960641266256355401),(1464,8634116668523193278573),(1465,4058770141606545367113),(1466,12618036865013211799574),(1467,544986138151632969),(1468,981902380739748003),(1469,1342130966160039973),(1470,1148531167496429742),(1471,1612349146651091017),(1472,210015244632123),(1473,196819494387719),(1474,1071984270166999203),(1475,572019282465841222),(1476,109961364316232),(1477,572019281995907122),(1478,33249260510084283572592713),(1479,8670992152169050259643),(1480,1058449279075868826),(1481,4868357730335917248893802712858708),(1482,69827377856571),(1483,1477227412391010374),(1484,107603769792480643291897941),(1486,14094136700872076091431),(1487,572025879535640668),(1488,563009331613106212),(1490,4685968444562810060850),(1491,66527702081572),(1492,1540314091527749702),(1493,15705137349),(1494,481932994387951666),(1495,1139543212782231701),(1496,15705358435),(1497,1153061708514156719),(1498,113261979877526),(1499,1053944575775555645),(1500,132507057873052),(1501,112712626946228),(1502,16980353196),(1503,139103053717676),(1504,544992185599729686),(1505,1040435979809480854),(1506,11585127268431583174682),(1507,15503704247),(1508,1053941277240696884),(1509,116558433779765),(1510,196819964190758),(1511,117661972283475),(1512,1080980467190964308),(1513,900819985864548403),(1514,7969898738139854856261),(1515,1044962119291003016),(1517,1058450378654703779),(1518,210015244607591),(1520,107603769972684008659157118),(1521,8560262141533687939225),(1522,7896161310237211942935),(1523,855787295844130979),(1524,470965917450381615364382445435432260993030),(1525,9371792768990950310058),(1526,9335110967619613073595),(1527,17181909193),(1528,114857251103395486720557108),(1529,544997684701659184),(1530,1896066026765459524),(1531,188022595969094),(1532,1067481766225600674),(1533,8781713157805590569165),(1534,1139539911093215405),(1535,572025879535648827),(1536,1144030867007455301),(1537,8560329699926614810820),(1538,107603696140611235883851812),(1539,1711436583582261277),(1540,1062978719843999914),(1542,126458065084500),(1543,1531274456545771597),(1544,9372081028507381432372),(1545,210563054059570),(1546,1085495065827467400),(1547,27918327867),(1548,1878054926186668085),(1549,1148549310846885972),(1550,15121510078609214046209153087049875460),(1552,140754200436967),(1553,6752080350259960406039),(1554,1139540462392533173),(1555,136903896244420),(1556,1139540462862434485),(1557,15121652085187000624538223610226065412),(1558,118210252169369),(1559,1715922041402204228),(1560,119861129420883),(1561,14351949740946371952644),(1563,572017629775437850),(1564,14093884491596361588791),(1565,1531273906789957709),(1566,12175328524639866028107),(1567,1153060608600088763),(1568,9335043405377388781716),(1569,136905037144277),(1570,188022327517206),(1571,128657222557782),(1572,1603340846676647972),(1573,136355146301539),(1574,1062978718837366954),(1575,76171514195262914430722261),(1576,72846303932862655343345815),(1577,15385080012813586194474),(1578,13209003790334295916614),(1579,1477227411921223688),(1580,8855473082259450224692),(1581,9372081028507381448758),(1582,1153060609539793077),(1583,1540292101295194191),(1584,8523817019),(1585,963877533245440151),(1586,9150639029325103300719),(1587,196271215050812),(1588,16711999689),(1589,14094393464882962882615),(1590,64685132308770366667554967),(1591,208915598368813),(1592,1067474619869798548),(1593,1071986469458690091),(1594,98966449619093),(1595,8781690634857772146863),(1596,990912328639266975),(1597,1558295504352813082),(1598,574473699433001613256558190745),(1599,8892375589154754781337),(1600,16711999641),(1601,188022327517254),(1602,886437612163975315366561538132),(1603,572007186294095894),(1605,9150512907099087233144),(1606,103372455772009519513567314),(1607,1062978719843958959),(1608,188022327418947),(1609,9335124487216131694765),(1610,66498779337643690846019736),(1611,13208440770560141221967),(1612,13624737989),(1613,11584834534455803854867),(1614,4827795387310923906688518142222511),(1615,517250301749771223843806740208948506312708),(1616,1860047126156468294),(1617,1144046262788341919),(1618,1878059875398467634),(1619,1720444884228071486),(1620,120960709206164),(1622,1153060608600146101),(1623,1603343596932210761),(1624,1720444884227678255),(1625,202317723713553),(1626,1071983718397690031),(1627,486442641329258546),(1628,196271349309547),(1629,69826572542020),(1630,118209178296482),(1631,1747441190875791432),(1632,1720503715952058481),(1633,117661368910023),(1635,14020480361403232649300),(1636,3800443657084633423922),(1637,3615944689499939160084),(1638,83419239239165634297397269),(1639,4612172457770786373706),(1640,193134968324319696343904960528),(1641,10182981060195308970002),(1642,810733705035440277),(1643,1558296054712672282),(1644,180333329285137),(1645,126457260597445),(1647,132506923622583),(1648,139101912670389),(1649,1121523313090527368),(1651,990910129817403588),(1652,69827377897575),(1653,229253677752355),(1654,231452701007907),(1655,8892375605648435757214),(1656,9372081028500267327591),(1657,8744810636617775857818),(1658,1067456478330593434),(1659,112162803982492),(1660,209464213651524),(1661,16980582641),(1662,574473699433001613256558190728),(1663,116560447348820),(1664,71335294344902343740719266),(1665,9445872493556225515707),(1666,594280739987771709756495724636),(1667,37782916801080430097506354),(1668,31133455808773400576704534),(1669,117110606307481),(1670,14832804012),(1671,990912328840634522),(1673,209463542431794),(1674,1724175665335251888982071854546948),(1676,107603253337730456816025698),(1677,1531278304836354068),(1678,118210252169375),(1679,140204713017564),(1680,1751954682080706564),(1681,1117002666804420677),(1682,16980582615),(1683,126456051843125),(1684,1139529467276443796),(1685,15533302540930449915957),(1686,68727597793340),(1687,208915598770235),(1688,1531271707766530077),(1689,1720444884227842110),(1690,1531274456948449300),(1691,66527030820914),(1692,68727597662268),(1693,132507192090815),(1694,911225422852347127172663181384),(1695,544982289659535380),(1696,544983389372465174),(1697,136904768675993),(1698,42041703640235380555970091312843759698),(1699,16711999704),(1700,70729097265501268687995034),(1701,116560313131092),(1702,1144045709810909342),(1703,628939434236381418288243900468),(1705,1531292598890307604),(1706,1711436583985127484),(1707,1139513522209980564),(1708,8117526774615245340820),(1709,188030850342919),(1710,1878054926387961875),(1711,11584825526704914251795),(1712,9335124487216131555484),(1713,131954214576300),(1714,131953610391664),(1715,8855477587511365369992),(1716,1053937981793280162),(1717,968389381894627481),(1718,102264782921786),(1719,139654620758069),(1720,31133455808773400778031126),(1721,210015244632095),(1723,1139527817807208596),(1724,140204712829116),(1725,1148547113099509926),(1726,1139527817807437977),(1727,16711999701),(1728,131954080358574),(1729,12544200348022960726045),(1730,66527634800690),(1731,1117009269243183173),(1732,23891640325),(1733,132504641650841),(1735,109411845445267746617696335),(1736,71939794188743397875146910),(1737,1630372891680661578),(1738,130304276013204),(1739,112162871140533),(1740,136903896269012),(1741,1135028614817333413),(1742,9298154425777734983833),(1743,1139515171880214698),(1744,9372067502312450408538),(1745,1819483939358957602),(1746,65289890285396626838331528),(1747,102761830983068566870712357),(1748,1067477920552427668),(1749,16712007893),(1750,4685914397519326462002),(1751,4685882870121233834009),(1752,117112149319766),(1753,139104932954293),(1754,968391031027835033),(1755,1144034166347645011),(1756,124808261599429),(1757,107603253337730461379420212),(1758,102768066577119801248350228),(1759,141301540077764),(1761,66527702114372),(1762,1085494517682479270),(1763,1607854893543809086),(1764,136904701534391),(1765,117659824758870),(1766,117659958976598),(1767,990910679572709445),(1768,17780270328602092265278209970992627716),(1769,76776087785474189410484283),(1770,139101912670395),(1771,959370086870974621),(1772,963872587053187123),(1773,1153061707843092655),(1774,140204713017557),(1775,1148557009375371445),(1776,76776087821500787876134972),(1777,12617949347),(1778,128653061988458),(1779,12215058553),(1780,16711852233),(1781,103366241001625),(1782,8892402629997261095087),(1783,8892393622248250540207),(1784,98966247497780),(1785,140200014897318),(1786,959382180894810260),(1787,188026622533719),(1788,12175729348854992699467),(1789,100067638968372),(1791,139104932782293),(1792,1144016572014116915),(1793,1076489519061254295),(1794,16040583331),(1795,126456052252774),(1796,1135017065582338117),(1797,102766738411498663056154692),(1798,136904970133687),(1799,8781690634858913095846),(1800,855784545655709849),(1802,16644489396),(1803,103366241132692),(1805,12544767872495180750916),(1806,139650191573017),(1808,116560447602772),(1809,14020669548871533035612),(1810,12617949357),(1811,1878129702909657138),(1812,1139540462862434491),(1813,52178243255081260601996605983754985491),(1814,117657945423925),(1815,139104932954299),(1816,16980582553),(1817,139650057355385),(1818,15503868067),(1819,8855473093253559672903),(1820,628946084140262229470769709138),(1821,138552223965370),(1822,102767992727026588422127636),(1823,963886880972759098),(1824,1080981572541087827),(1825,1135035763588440154),(1826,886435798775245886824387584052),(1827,136903896244372),(1828,11585118262331840045082),(1829,136905305702619),(1833,139651869827258),(1834,139650191573113),(1835,15503646783),(1837,886441239310459122617369034876),(1838,16644489368),(1839,16644489269),(1840,9298239946887493673028),(1841,9298240003517442941000),(1842,886437612311621326649788104756),(1843,102765372802976063173460005),(1844,1711499815500619836),(1845,115461787773155301506318398),(1846,9298212981914779746415),(1847,13135225826743652696132),(1848,140754603065503),(1849,8670938104025115451543),(1850,963883583378350277),(1851,981901280421765192),(1852,628943057840675982739585441860),(1853,1927594522087743541),(1854,140203773485214),(1855,1135024768069632083),(1856,114857324944418279247003774),(1857,16712024283),(1859,7822243745501602414744),(1861,777501304935034428973220593690),(1869,113262516879511),(1870,1080992568865448047),(1872,8117540287063797244057),(1874,1053944575909773375),(1877,1035930177400258623),(1878,3984938120519206076466),(1879,106663500800151),(1881,13577366650333441122352),(1883,990909030104211609),(1884,900822188578897983),(1886,102266662002749),(1890,66499000698574775524999317),(1891,8117553799512148492474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e6e32189c30b35 0x291a5b8cb7115a1 0x2a245d1c56910ce 0x190415984231076) (w 0x190634b882f1096 0x21d43098b4d105d 0x2d6434b884b0c7e 0x2d644254bd99096)) (q (w 0x302e0db859a97bf 0x212c5ec8c1f8b46 0x148c293800c986b 0xa4c2b4859c9913) (w 0xa6a655c62901fa 0x127e61a81bf093e 0x127c00680ff0535 0x127e0db8c350732))) (q (q (w 0x15a41cd8b590c81 0x212c2d1883b183e 0x127c5ec8b710742 0x127c1548888893f) (w 0x2ecc295449f8d2e 0x2f7c41746418d9e 0x264c24fc697093e 0x2e0c5478b5c9327)) (q (w 0x2d7624f8bb11326 0x212a0acc53702b1 0x336c4c84b718d2a 0x2dc4154882e9767) (w 0x218c5444bd98d2e 0x1a5c5b8882f0566 0x2f245d98db490c7 0x127c15982af1512)))) (q (q (q (w 0x1a5c5b8882f0742 0x390c21f8af31767 0x1a5c5ec888910c6 0xc445b148638876) (w 0x13c41178bd98d6e 0xacc00e4bdf8bea 0x23c387842d0dfa 0x162c43a822d0b4a)) (q (w 0x147c0428b8314da 0x390c3ba89cd140e 0xe1422287f70fde 0x212c32f8af90d12) (w 0x2dc441789931762 0x390a00ec49f0d2e 0x1fbc5038bdf0a36 0x1a243fb89cd0b4a))) (q (q (w 0x264c24f8bb1003a 0x10b634b8b71105e 0x10b434e82e717b1 0x28742fa85a5021e) (w 0x27343f78a070fe2 0x2dc441786890fee 0x127c5d889930d2e 0x162c1168586885b)) (q (w 0x10fc2518af2845b 0x10b443a851f1c86 0x7634b801d10c6 0x264c29285c315f1) (w 0x7434b8b71105e 0xf441ae8708885b 0x266c050877b0dbe 0x2b9c0478b7517ee))))) (q (q (q (q (w 0x29dc0428561045a 0xe243ba89cd140e 0x1fc43fb87ef1a6e 0x2be434483850a12) (w 0x264c5d88a8f0bea 0x7424f8b71105e 0x76216869710ea 0x113c2518bb30319)) (q (w 0x17d45b1808315e6 0x16943f88a1d003a 0x127c5d887f7139a 0x21d43f78a07021e) (w 0x23c4c98697085a 0x20bc34487ef140e 0x10b434b887516e2 0x3244338112803b))) (q (q (w 0x130c59f83c3068a 0x21601f82eb086e 0xaa415788891792 0x74568884b0d2e) (w 0x2d72087c2b31512 0x2984721808f104e 0x2734503810f0012 0x1fc43fb87ef143a)) (q (w 0x264c24f86970d12 0x277c295410f8d0e 0x6362d786cf086e 0x21d4425801d15a2) (w 0x1e4a00ec697021e 0x2dc4417410f888a 0x1aca216c697003a 0x169c527449f9016)))) (q (q (q (w 0x169657484948a13 0x138636684e10a55 0x2f3c2ee84eb156d 0x24f428f894d0d62) (w 0x24b42328951096e 0x1f8a37ec4ab0982 0x32bc14b87ab1bb2 0x255c448847f0482)) (q (w 0x2f3c4a7855d0dfa 0x24f4260892d0d62 0x11942558951096e 0x32bc55a87aa8dfb) (w 0x255c2ee84eb188e 0x1384329802508fe 0x22bc3588bcf0dfa 0x130449688771072))) (q (q (w 0x12dc49e851f129a 0x1bf623284ab12a2 0x1c262758b71156d 0x33ec5ac8957129e) (w 0x1ac45e786fd12a6 0x147c4a684c1125a 0x119425584b7127a 0x202e6ed852a8dfb)) (q (w 0x176445e48278d9a 0x14f437e86a711e2 0x255c67d89fd0a56 0x24b43588bcf0d9a) (w 0x236425b893d0982 0x209c4a7855d098a 0x1bf623284ab12a2 0x1bf2101c2030a55)))))) (q (q (q (q (q (w 0x24f4413894f0e12 0x130428f892d129a 0x1ac425584b7179e 0x13ac5b746fd88ca) (w 0xab446e4709885a 0xd94617869e9097 0x17a434f48639326 0x329413180df05be)) (q (w 0x21d62758a0b143a 0xa3e23f8613051d 0x25ec08284eb1a09 0x12ac2c2855d051e) (w 0x251423289710dfa 0x24d428f895f096e 0x2834429428f8982 0x22261b285e11c36))) (q (q (w 0x21ac147880b12d1 0x2ec457b428f8d9a 0x21ac14b890a90d7 0x237423f852b0482) (w 0x12dc5e784c512da 0x1bf423286b10956 0x1fa2435c827004a 0x176414b8b9316e6)) (q (w 0x14ac29e82410d4e 0x1314366847f0c26 0x119425584b70982 0x21ac413828f0cbe) (w 0x1b9448942418dfa 0xe143a3825d0922 0x24e43db87bd194a 0x21ac1208e5b12ea)))) (q (q (q (w 0x12dc5e784c1104e 0x1bf423286b10956 0x906147865f004a 0x1a3c14c81c30b89) (w 0x1314366847f852e 0x17cc34f453d896e 0xe142b080df05be 0x24cc4a188df09d6)) (q (w 0x220c45d884512ba 0x27343ca8a1d1416 0x2f4c65240df8f32 0x1e644e680df13b6) (w 0x161429e84550f2a 0x2f3c26084c50a3e 0x119435884ab096e 0x90414780250dfa))) (q (q (w 0x1b344e9893081bf 0x222206fc0df0982 0x97448442df89d6 0xd944448cb709d6) (w 0x147c2ee8e210aae 0x11fc120828f004a 0x131435884ab179e 0x14f606f86cd096e)) (q (w 0x119429e82a71219 0x1b3425b84c508fe 0x236c16f88d688ff 0x147c06f847f11be) (w 0x1314255824108ca 0x2bb44ae40df896e 0x21d43db42df92b6 0x250c57088ee88ff))))) (q (q (q (q (w 0x24bc12b82de8a7b 0x1c2429e42df91e6 0x187a29ec2df070a 0x177427580c10fc6) (w 0x24cc49588d50aba 0x1a5c12b82dd0a7a 0x11fc476453d85be 0x209444d88ef119e)) (q (w 0x14f443288f71c8a 0x2c4443142df85be 0xb7c4988941076e 0x90434b80df104e) (w 0x131428f8025051e 0x12ac25b8bcf0982 0x37e37e84650d62 0x4c059c0b31639))) (q (q (w 0xb4c1658145002a 0x80c438852b047a 0x119406f84e10d86 0x250a06fc6cd0a3e) (w 0xafc4a94203990a 0xa3e23c80de8483 0x243c12085551675 0x2f3c3fd424192d2)) (q (w 0x9435884ab096e 0x15ea15fc795051e 0xe145bf83a50cc2 0x241448182df86ca) (w 0x28f43ba89cd057e 0x12dc26087950f32 0x2f3c12084550aaa 0x12dc26284c10d62)))) (q (q (q (w 0x90614780250956 0x139c1db8cad11e9 0x282c7138e1b1446 0x90470343a59282) (w 0x1e5422a4241898a 0xd9412e83a508cb 0x24c44a088dd1216 0x943588bcf0a3e)) (q (w 0x1ac45e78464874b 0x11fe3fd890288cb 0x1ac45e782bf08a9 0xa3c36683a50aaa) (w 0x12ac25b84c50982 0x244c1b28e0a857f 0x11fc15f89051212 0xe942aa84651416))) (q (q (w 0x1b3428f824119f6 0x12dc5e784c1098a 0x12ac14780250d62 0xafe191852a8483) (w 0x332206fc0df0482 0x9066ec894f09d6 0x255c6d985d90d15 0x24b43588bcf0482)) (q (w 0x24f428f894d0982 0x2b2c6ec894f096e 0x90625580df051e 0x15541b287911cf5) (w 0x90447883a58182 0x24b449e88d9129e 0x2f3c26084c501be 0x9435884ab096e))))))) (q (q (q (q (q (q (w 0x1b344e940df851e 0x32005c00b01be 0x37e2948e710662 0x3a6a120c4790d85) (w 0x1e9c695428f8486 0x34bc3e98803101e 0x275411d8b230bae 0x3414e8dbf060a)) (q (w 0x148c0e28a650b1e 0x3ec6b58a9100da 0x2c41508c5b0a4e 0x169c60884ab0d22) (w 0x1b6012800b142e 0x374c1bd8d6b09b9 0x2c4012806d12da 0x2c50b85a71822))) (q (q (w 0x149c291854280db 0x304403684dd0163 0x284c0058a170b4e 0xf844b1406d8956) (w 0x71636984ab0916 0x116214ec4c715f5 0xb6c38a861d076e 0x41c731830b038a)) (q (w 0xa743ae80370032 0x292c25586910da6 0x1a2a1f0c0250016 0x24ec4b789650bd6) (w 0x316c12e83e11306 0x292c01b875d053a 0x1b4c00c800b004a 0x1bc21f0c4ab0d22)))) (q (q (q (w 0x25942aa845589d6 0x11664c1896f1802 0x33a42f583b70ded 0x398c0e282330032) (w 0x1d7414e8c5b08b2 0x1b4c00c81070016 0xf8411984ab0d22 0xa520e2cd430b4e)) (q (w 0x1a440e2844f0a82 0x1a12036c4ab00da 0x1a4c22785230b1e 0xdbc07e41c58956) (w 0x72c0cf819d00c2 0x4040d98b35046a 0x15046df800d1952 0x71425085230a4e))) (q (q (w 0x113c22f806d0082 0x40625586910956 0x2c34985a7138d 0x40452186d30956) (w 0x16a452741c580da 0x26bc5a48a50852b 0x31c0008e2a876f 0x23c31686b2818f)) (q (w 0x11962d48ab087c3 0x3223cc12b1391 0x11e428384e5083a 0x2dc16a828088f3) (w 0x13861b2885289bb 0x2e3a29ec6d30075 0x1394687800d02d2 0x1a1441f812d0a7e))))) (q (q (q (q (w 0x34c244454188a2 0x1586678896c8a87 0x25ba20ac4150a81 0x2c4be45418016) (w 0x2c7a2e2ce9d0b1f 0x3a742a045f38016 0x169c2a0c5c50be6 0x39607281568b8b)) (q (w 0x28f450587230afd 0x257c30b895c82af 0x3841828c868be7 0x1b4c2e2868e8c3f) (w 0x15a42b580748d17 0x1b362e28daa8d63 0x1bf604789f90f25 0x392c2cf84eb0be5))) (q (q (w 0x19dc6a384c10956 0x1a2c4ba8e9d0d9a 0xab4288459f8c2e 0x184c2b485088be7) (w 0x1fc3f645099d3a 0x1a4c26080410736 0x6474e85090b8a 0x3a743098c0b0b3e)) (q (w 0x171434984ab0b8a 0x19de00c8d648a13 0x1a3a284c59f0a12 0x14242c7459f8da6) (w 0x100e20184848b1f 0x24f2345c0750501 0x1c2649689571332 0x260a38ac8c91905)))) (q (q (q (w 0x2f1a391c51f0752 0x167c4c146518ca2 0x1716284800b0b8a 0x1e4674084eb1b41) (w 0x1ebc6a384c11731 0x163c2a089771006 0x2c28486cd1296 0x1e463c88e228a83)) (q (w 0x1774366894b0a82 0x2c4bb85c50d2e 0x1e422a0c5090b1e 0x25f42ee869708c6) (w 0x13b43d6458f92ee 0x76c0ef83eb0796 0x1bcc4ee8aeb08d6 0xd943d587b30f7e))) (q (q (w 0x232c42a8893195e 0x171644880250aae 0x25dc2e289b91275 0x22f471888e68b8b) (w 0x171447f85b11276 0x25f42a085db0aae 0x25946db859f12ee 0x118c2c787231306)) (q (w 0x163c5b0894a8b1f 0xffc47f45c58da6 0x17144c1897712fa 0x25643db8a6c87ff) (w 0x24ec080865512de 0x12dc2a08de91a8e 0x25dc2ab858f1296 0x4061ff85c51306)))))) (q (q (q (q (q (w 0x25bc4ed87d71275 0x12dc4a543ff92b2 0x25f4634893b195e 0x2d1c3d783ff1a8e) (w 0x25dc080897d1006 0x32bc0e2894a87ff 0x25f41ff84af1276 0x40440187af12ee)) (q (w 0xffe283800c8203 0xb2c18d83190019 0x1e0038036895f 0x6ea24fc49f0ccd) (w 0x26dc34641bb89d6 0x25ba221c44303e2 0x192c73c458f96fe 0x24ec0f784970c26))) (q (q (w 0x13746a945c586b2 0x269c12244dd9aaa 0x114c241848101a6 0x2c2c015849088a7) (w 0x25bc1c289e914ee 0x702015c93b12b2 0x33a44b144919502 0x17d455e8b288d9b)) (q (w 0x1c8e42e877c8de7 0x4b42728bed08f1 0x186c0f0479188ba 0x1b8c19e8aeb0b82) (w 0x155c38387030e8a 0x1eb613187e28f33 0x280433447b38ab6 0x15643cb47d38d12)))) (q (q (q (w 0x95c3b488591036 0x48c0ff88848f2f 0x1d543cb87270e86 0x22e403280630086) (w 0x1c9e12b8769143a 0x1c9c05e857504f5 0x287445c874b0ed2 0x1c9e12b82dd09d6)) (q (w 0x1c9c21e851b115d 0x28745af84eb1166 0x1e5e2f587d28e4f 0x22ac157865d1185) (w 0x2c46547278e4e 0x1c9c4d188be8fd3 0x268c2884727943a 0x144634a8a1d055a))) (q (q (w 0x215a3fdc0690245 0x1da4183855318e6 0x14443aa82571222 0x222c426899c9037) (w 0x25842228954904f 0x149428f8511055e 0x18e406f881a908b 0x287445c85d90d9e)) (q (w 0x22e421682af108a 0x17ac4bc481b943a 0x287440d85111172 0x21165bd88569037) (w 0x7fa40dc2af1035 0x54c42b8e490ff6 0x119c05e87690246 0x1a7445c875504ae))))) (q (q (q (q (w 0x13ac50e805305ba 0x1c743a280c703c6 0x33ac37487070e52 0x1c9c3aa825705d2) (w 0x4f445c83f7003e 0x9ec50e82dd0d3a 0x10b42da874b05ba 0x31e12b8a1d1172)) (q (w 0x2e44458d2108e5 0x1c9c3b480c70562 0x22e41fb801f0a22 0x9ec50e869d027a) (w 0x2e63a5825705ba 0x1c9c38e82e90dd1 0xb7434e88b907ee 0x119c04e8cd3143a))) (q (q (w 0x1a7409e801f0172 0x95c16e827b143a 0x54c422409d8e96 0x78c053812300d2) (w 0x1ca43aa825715fa 0x8438387450dd2 0xb7434e83f70e4e 0x27450e88b9040e)) (q (w 0x4e42ba8769099e 0xc2c42b8e4902f2 0x1a7404e875504ae 0x1a650e88b905ba) (w 0x206c03485111add 0x1764571816680d3 0x146c01a89590b8a 0x326428e8ec718f2)))) (q (q (q (w 0x114427d84b71d06 0xd7439c409d984e 0x33b42bd825504b6 0x2a0c52987af1362) (w 0x268417187b71006 0x224c369898304e2 0x29e2aa838510aa 0x1ff42be80730d35)) (q (w 0xac48a40b98f56 0x25bc2aa87fd054e 0x71404e8a3b0b4e 0x20dc345402b8cba) (w 0x40434d82d51bc6 0x31e32e897d0bd6 0x28c406a81930505 0x200c01587af11ce))) (q (q (w 0x28ec05388ff018e 0x7144b785eb12b2 0x19744be893b0b4e 0x2d843698983013a) (w 0x1162015c4b70d26 0xac01b894b0da6 0x13ac2f58b6e813b 0x23fc1d288e6814f)) (q (w 0x14f462e89e11252 0x40404e80a71306 0xdc6db896512fa 0x25bc49d802b1296) (w 0x274348402b8d2a 0x2564255814912fa 0x276640802b8056 0x197c0808e0d1c39)))))))) (q (q (q (q (q (q (q (w 0xae04e88e70056 0x1f5c015869512f9 0x1846868a368057 0xb9c2fa8706813b) (w 0x1c1a053c69d0d32 0x29e05384f109de 0x159c2ce8e030535 0x4061078bbc818f)) (q (w 0x48e45384b706f1 0x229c1b28a9519b1 0x2240458796827b 0x59e1b6848082a7) (w 0x1874044808b093d 0x262c0cf8df483ff 0xdec6a0420781aa 0x219c219836b0776))) (q (q (w 0x2a5c089806101c2 0x67c0ce84c3007e 0x4f609e88aa8227 0x22bc09e81130505) (w 0x231a089c8ab053a 0x1f4c0a985d91852 0x2141e188bf0866 0x130c01f80890116)) (q (w 0x232c54e88ba84e3 0x18742ed88c705bb 0x2bbc3e981531966 0x9c42d785a9117e) (w 0x282c3ee8b2509ce 0x2a843f887f706b2 0x10c04580450d12 0x19c0328063008e)))) (q (q (q (w 0x22bc455843d0112 0x81c08980b7053a 0x33a138c207027a 0xefa174c98b033a) (w 0xbac0648349069e 0x26bc16e42eb807e 0x1f4c50388c70bb6 0x22fc57787ef02a6)) (q (w 0xbac2d785a90d12 0xba4089813d0986 0x10c045804504e2 0x19c0328063008e) (w 0xabc44d41138112 0xacc44b41138226 0xaa444f41138226 0xba410341138226))) (q (q (w 0x54e1088984827b 0x167a103c6831001 0x44c46182718b4e 0x48c3f0866885bb) (w 0x22404584c10bd6 0x169c34982dd118e 0x44c4618b59117e 0x22e67488be8113)) (q (w 0x11c04481ff15dd 0x19402280670086 0x230c67d88bf00c6 0x44c46187e90226) (w 0x44c00588c28247 0x232c34a808a83ff 0x2bbc08988c303fe 0x19c02180470112))))) (q (q (q (q (w 0x231c0318065008a 0x37a473140438246 0x303a023c02b008b 0x164c2a6406389e6) (w 0x19e522891280cb 0x13ac48482a711b5 0x257c67d89608113 0x1f42578bea8117)) (q (w 0xcfc3d4411380f6 0xa02091c6271626 0x2f1c5238b15103a 0x90c64e41ff836e) (w 0xf3a16ece53065a 0xbae19e877b0bc2 0x34221bcc25f0fb5 0xc401780330aaa))) (q (q (w 0xfde43d802f888a 0x262c286870012 0x309a22cc48b1ab5 0x21cc017887b1682) (w 0x1ef451e874708b2 0x222c2aa8a530f6e 0x2601880330012 0xda017cce9111d)) (q (w 0x1b4c00344678ffe 0xbc003c037096e 0x242c28467110e 0x280a004c51f1126) (w 0xbe44580310066 0x223a004c3f70012 0x1b5c4438ce90da6 0x222a018c00b1126)))) (q (q (q (w 0xc401743f78d12 0x286c62b88728063 0xb40198a1910de 0x2443b802f0062) (w 0x15545c187bd0eee 0x246a3887e8013 0x29dc22c402f8956 0xcc1b283a70ee6)) (q (w 0xbc43b8873005a 0x246bf887e805f 0x31a4437402f805e 0xbe004887f005e) (w 0x16a41c984b101e9 0xb40198c568063 0xce01783f6805b 0x356c018802d10dd))) (q (q (w 0x1fdc3f7877514ee 0xcc439800910fe 0x2415988608013 0x222a004c02f1116) (w 0xbea016c02f0566 0x35f4240814f1a06 0x1b2410d850f1af2 0x4f443240338972)) (q (w 0x222c0168861055e 0x2512004c009005e 0xff2016c95f09d6 0x2442017c5d7083a) (w 0x2604492896b0772 0x53e452892481eb 0xc921d3cd0d1951 0x2413343258c72)))))) (q (q (q (q (q (w 0x20445a38b7e84cf 0xfde02186fe8773 0x1c0a22cc0430e01 0x10c02844678086) (w 0x11ce021870680a3 0x1c1224fc0430dd1 0x1baa258c0090086 0x1c2a267c0090086)) (q (w 0x1c3a2a6c0430012 0x266a2bac0090086 0x1b6a2c9c0090086 0x2437145c58012) (w 0x240218c2a8bc3 0x1b6e00486de8c4f 0x1b9a002c0090009 0x10c27b46df8012))) (q (q (w 0x1b8600486e089ef 0x2bc2371c0091865 0x10c5f446e78086 0x10c20946e98012) (w 0x10c31644138012 0x24690462d8012 0x240218c1c8dd7 0x240218c9e8dff)) (q (w 0x10c00481728e03 0x10c004804c82e7 0x1c0e0048782809b 0x283a27cc04309f1) (w 0x3342382c0090086 0x10c4cb47078086 0xdde02183768e17 0x65602180090329)))) (q (q (q (w 0x1c3e00480431a29 0xe00480430005 0x1c9e02180090fcd 0x1ce602180091029) (w 0xe0e00480430705 0x1182037c04300dd 0x13a230c0090086 0x10c008404f8086)) (q (w 0x244e740118012 0x246e847478086 0x10c2a8474b8086 0x10c1f045518012) (w 0x10c4ff43e18012 0x24021813a8ee7 0x10c00487988277 0x1e0e02188268eef))) (q (q (w 0xde2021c043014d 0x20f427c40098012 0xde62308a50814f 0xfda27ccbe5190d) (w 0x111447947978b8a 0x17842ba479991e2 0x11e622884788f7b 0x179e2f485e707ed)) (q (w 0xeca2f4c14f0fc5 0x2b3455743b383e2 0x68c35c47db81f6 0x25ca35cc29b0532) (w 0x10b434c407980f2 0x1f9e09f84f68fc3 0x1e23f4cd970a0d 0x104443640798a82))))) (q (q (q (q (w 0x203c5a387c10b0e 0x157430e86b31022 0x1ffe25e84888ff7 0x32fa074c0e90b89) (w 0x10d420448018a9a 0x20561918b7c886b 0x206e15d81d70ba9 0x209e3518ea1134d)) (q (w 0x21162b386490bad 0xcb242bc0750905 0x193440a48599946 0x76c3a5464d90b2) (w 0x3c4088474b83ba 0x1cec0d540f182e2 0x2d144ad41118aea 0x21660a48d4712be))) (q (q (w 0x216425588b11299 0x217634a895e90b3 0x1f5c497485990b2 0xbdc0d6485990b2) (w 0x1b4c2cf8bef0d22 0xab4479885912c6 0x1b4c366895a835b 0xac26289e11a8e)) (q (w 0x1b3634a895f0016 0x258c6748d4712b5 0x2c01584c510b3 0x6b446d869512be) (w 0x6b446d84c51426 0x6b45b0893e835b 0x1b4c42c802a90c3 0x24fc4af800b096e)))) (q (q (q (w 0x24fc32e8861035a 0x21644af41ad835a 0xac5b086d70da6 0x217242cc00b096e) (w 0x2c015896319d2 0x21745ac895a90bb 0x64c671808890c3 0xe042a889c51892)) (q (w 0x2534434892f0082 0x1b346a384ab0982 0x24fc27a84f3107a 0x2c42e895b0056) (w 0x257c2f58859035a 0x29a044c96310c2 0xac053c94d0c3a 0x216449f800b0956))) (q (q (w 0x1a1c044808b0d2e 0x2220d6c5b1125e 0x6b64ad81ad1426 0x12ac01580a7125d) (w 0x6b4005865b0982 0x1a5c42c893f12b6 0x22e34380890116 0x22c2d3859f0111)) (q (w 0x372471a81a08113 0x29e31185928117 0x25820d6ca0b1395 0x2122a8c0890d12) (w 0x84c0e940858b5e 0x10c41e0421383a2 0x1c842ba43c18722 0x16c61858dac8b3f))))))) (q (q (q (q (q (q (w 0x120a32dc8670535 0x2dc6e746878d06 0x1c8662c86b28d9b 0x1414534812708f1) (w 0x17440d18adc88f3 0x2dfc1c2861314a6 0x198456748598d06 0xa345294661972e)) (q (w 0x3422146c1850f6e 0x1e5a42ec1a301c2 0x1cba05ec0bd0186 0x5140af40c38b8a) (w 0x218e18e888c90c3 0x174a432c7b718a9 0x1764621486b87be 0x26441bd8b8690db))) (q (q (w 0xd644368a7290df 0xe840e28c270d7a 0x1144b6800b0ac2 0x2032022c00b1306) (w 0x116022800b038a 0x114406c3a1008d 0x1443c340458016 0x351c02247878856)) (q (w 0x222022c65d096e 0x25b401b8555137a 0x296a436c0451292 0x1cac6ae87dd06f2) (w 0x204c3d7878d168e 0x158440c8811101e 0x260c489885112f6 0x22421f896d0aaa)))) (q (q (q (w 0x1144a4800b006e 0x2ce42628d470292 0x20660228a7e86f3 0x203c25581491469) (w 0x38244c1827302ae 0x1144a48089087e 0xde40058819075a 0x9cc060886c90e3)) (q (w 0x1144a48e0911ca 0xdec432427386f2 0x12cc4c88e6d1c4e 0x126412b82731526) (w 0xde44c1887111fa 0x2c40c8089087e 0x25b2139c0451292 0x2d64730437586ea))) (q (q (w 0x260c139895706ea 0x252470489390016 0x9ce1d68975008a 0x169c640804104a5) (w 0xdd61bc8b59036e 0x1edc4078b9d1799 0xdd44b68e6d02ae 0x22421f8e091306)) (q (w 0x1144a4800b1032 0x249c59683ad12ea 0x3012139c37904e6 0x27a44e28bcd0052) (w 0x4143c4878f0b5a 0x10406088bd08de 0x22421f8e0911ca 0xeb402289491032))))) (q (q (q (q (w 0x260c736827311fa 0xa649c896d0016 0x255c01480fb0d71 0x260c4b68e6d171a) (w 0x22449c80451292 0xde41d6800b1032 0x38d408681a08053 0xa46a38dc9148e)) (q (w 0x2332014c37904e6 0x1a4c0a481c30ac2 0x24c4ab880f0956 0x10fc2aa81570f2a) (w 0x25244b683791c12 0x2244c18939008a 0x1e72082c00b1032 0xa0c743814b058e))) (q (q (w 0x1e540498957020a 0x25b42aa88b702ae 0x2064044843f1c12 0xde449c80451292) (w 0x41601483791c1a 0x3012086c1af0765 0x2714706886d04da 0x23f4060846f0f1e)) (q (w 0x382449c88e5020a 0x2064044843f06f2 0x41601480451292 0x15845c6806d12ad) (w 0x38344b685550d2a 0x22449c80451292 0x414014800b1032 0x8bc2c9402986f2)))) (q (q (q (w 0x4dc26a4045811e 0x20443c684ed08da 0x2cba082c80f0ece 0xa20d0c36709d2) (w 0x70e4dc80298fae 0xf2c1e381db0f2d 0x16f42df8263045f 0x2ec2139c7bf0fc6)) (q (w 0x214a1bac8bd13a6 0x237c47083799972 0xac67d836506ea 0x10fc71785d90a7a) (w 0x2c36980390112 0x1ae21bac0291c62 0x24c45568a8b01c2 0x33ec2a089d30d22))) (q (q (w 0x25042558b168933 0xac4a289d30d22 0xe40448cfb0a72 0x3992259c00b0da6) (w 0x27a44e986910956 0xdd447b8dbb0f56 0xac67d84990966 0x14e429e88910386)) (q (w 0xa436980390112 0x38c444885490016 0x33ec2f940398052 0x38c45e543758052) (w 0x9a471885488933 0x36b42aa884a8967 0x23641d2894e8b5b 0x22461885ad125a)))))) (q (q (q (q (q (w 0xac1858e31000e 0x12cc70682570016 0x1e0128d250932 0x10fc2688d931285) (w 0x2044407872b0f82 0xe9612b8b81186e 0xea404482711762 0xac67d80070a82)) (q (w 0xdd420c80250016 0xe401481c31c62 0xd942ab8156800f 0xac18586bb101e) (w 0x22421f89710a82 0x14e44a28cfb0752 0x33ec47c893518ba 0x940e180290da6))) (q (q (w 0xdd6003800b0072 0x1b4c34782f70d21 0x126465789508933 0x1a442558c5d0f5e) (w 0x2e0401544998da6 0x126417b893c8967 0x33ec2a084b31022 0x1a44255868f0016)) (q (w 0xbde01286d318ba 0x32ec47a8e0d11ed 0xea40448dfb1312 0x23bc1b28d2511e2) (w 0x2c0158e3105ee 0x2ab46118c8685ef 0x164407847f0d22 0x39dc13889310aba)))) (q (q (q (w 0x31741d489330112 0xc2c36982f711da 0x1064005802b004a 0x38c401c800706ea) (w 0x1f82003c0290386 0x48201cc5411686 0x56204cc099026e 0x1d8c66b41379046)) (q (w 0x200c45189068387 0x9c627584010542 0x9c4468830d0f45 0x13140a442719bf6) (w 0xdd64748df105ef 0x353c1198b950049 0xdd425f85eb0056 0x1f621bac00b08c6))) (q (q (w 0x268c3fe8a071a8e 0xac25f8549098a 0xbdc1bac3750016 0x224610803685ef) (w 0xbdc34884ab04e2 0x2c01583750dae 0x13ac458427188c6 0x351c0448e6303ca)) (q (w 0x1b5c00c806d14fe 0x2c01584c513c2 0x1b63eb869708c6 0x13ac06086d11c79) (w 0x2243ef8c11087e 0x118c34b8a7f0116 0x104138800b0056 0x1b634a87d700da))))) (q (q (q (q (w 0x22e0b880f70229 0x1a0c25085230ae1 0x282c50e84dc822b 0x1a5433b417180da) (w 0xac2f58bfe84e3 0x203c35b42f78016 0xbdc309873706eb 0x2c02b82710056)) (q (w 0x118c119802504ba 0x10062f582a485ef 0x1a5c01582f7116a 0x118c119805704e2) (w 0x14245ff42f78016 0x8cc01282f7085a 0x2c34a84630056 0x1e345558e1a85ef))) (q (q (w 0x1adc643881101ce 0x13ac3848067061a 0xac17b808910d2 0x2c3eb869708c6) (w 0x724440406784e2 0x46413f8507059a 0x1d9c6aa8cd705aa 0x240a0e4c4eb143a)) (q (w 0x203c35b88b1061a 0x1f5c01587230392 0x1b4349800b0d2a 0x72604484eb098a) (w 0x1a5c0e48d471605 0x3664262800b0d2a 0x118c1388067098a 0x72624886b680cf)))) (q (q (q (w 0x17ac0e48a7f0111 0x9c6005802b08c6 0x1e5217bc46314fd 0x2220b8cb0902e2) (w 0xa64070817105ee 0x19e0338271060a 0xe44e085b50825 0x2240168e1b0f12)) (q (w 0x24d437e836505ee 0x10f4033801911c2 0x1f5c231800b0056 0x399c62440198d2a) (w 0x13ac40187af0f1a 0xd9404488690382 0x254c49682f70bd6 0x1b43eb84630032))) (q (q (w 0x378c22d40198d2a 0x646aa82d50d0a 0x1ec4731402d80da 0x13ac6a380398d2e) (w 0x1a54005802b087e 0xb4401878d0fae 0x222016c0190956 0x6600c802d0a36)) (q (w 0xb6401878d0071 0x154c6aa82d514b9 0x1f5c34b8e630032 0x10fc005802b0d2a) (w 0x118c01b808900da 0x224275843f005a 0x1a543eb8463006e 0x2d0a016c00b0056))))))))) (q (q (q (q (q (q (q (q (w 0x10b40e086950a12 0xac00c802d0ace 0x159c74140398016 0x6401680390112) (w 0xb634a875c8033 0xe600580190d2e 0x19e5818de90389 0x1b60058a350055)) (q (w 0x26843fe8a070292 0x5c601c84b7085a 0x391c22884151d89 0x222138c4fb184e) (w 0x155442e42f79666 0x1adc1828299052e 0x9c4044844505ee 0x7941c282a118b6))) (q (q (w 0x5c434b8e63038a 0x12dc0a4800b0056 0xe425b8a330072 0x125419f86da85ef) (w 0x188c07086e9008a 0x11043598299012a 0x281c3b18305061e 0xa942228a7919da)) (q (w 0x268c0f288030ffa 0x5244b481c50bd6 0x12dc34b82b7106e 0x2104171800b0056) (w 0x5c4138808905ee 0x14441ba40458072 0x2c01580451d56 0xe425b8a3305ee)))) (q (q (q (w 0x370a01cc2f71a4e 0x13a4269404586ca 0xe40034171878e 0x153417283f684e3) (w 0x28743b387b485c7 0xdd600c800685ef 0x1a5c62d4413920a 0x1c00584b70292)) (q (w 0x35fc48244138826 0x104e20980070032 0x141423c86a5025d 0x1da41328272825f) (w 0x1414097879084e7 0x33c42b412f987e 0xdc406680608833 0x33606784810906))) (q (q (w 0x312149c2931629 0x256a23cc46f03ee 0x14aa23fc96f0a3e 0x34c43504499965a) (w 0x287442744a189ea 0x2244b086890fe2 0x23c0c4854c8967 0x281c24c89651566)) (q (w 0x2244b086890fde 0x18c41e84b307ee 0x247450584a11862 0x1a243f88a1d1a5e) (w 0x2244b085eb129a 0x15dc00487e28943 0x1b1c54244b386be 0x2bc329852a897f))))) (q (q (q (q (w 0x2be3648a9d0482 0x2582120c8610595 0x1a6a268c0890552 0x23ca13bc57d04ee) (w 0x13760448961055e 0x236a284ca610e8d 0xaa448445118566 0x28fc22c86fa8a93)) (q (w 0x1fdc2798a1d0eea 0x1a2452c81f70fe2 0x257c042892f06ca 0xa744a688690942) (w 0x118c0448961107a 0x25842a4810709ba 0x2244b085110112 0x32c42a6870a8943))) (q (q (w 0xacc09e88da8ae3 0x10622d6c08912c2 0x24fa2f9c0cf143e 0x128626e84a10b5a) (w 0x116226ec6291979 0x90c32245ad8bea 0x2245a689608c8b 0x2cd42a446538c26)) (q (w 0x258a33bc08912c2 0x19dc295468f8942 0x1094322865312ca 0x25945178550884b) (w 0x14422a8c3050a56 0x2244b0823f1182 0x14ec04489610a92 0x14462a8807f02d2)))) (q (q (q (w 0x154428883230a91 0x21a2191c08912c2 0x23ca288c43b0066 0x2184169453b8c0e) (w 0x19ca2a8c4af0a93 0x24222a3c6710a8e 0x2244b082a9178e 0x2d544b043238646)) (q (w 0xc8c4ad895f0112 0x134626889088647 0x1a3a198c33112c9 0x14ac21283310d92) (w 0xc8e268832312ca 0x14ea198c42d1a5d 0x25841918963055e 0x59c20c40898112))) (q (q (w 0x12840444323819e 0x109619582fa8113 0x332250c2f103fd 0xdca066c0cf02ce) (w 0x12e4069848908a6 0x1ab442d416780ba 0x26fc0678ae30836 0x64c14344d18c02)) (q (w 0x15f45de847a8a77 0x2ef223dc193033e 0x2854257464583d2 0x26fc22d81bd03e2) (w 0x51400941bd8ace 0x58e5ed82ab02c6 0x33ba155c0e11785 0x96c2f046538732)))))) (q (q (q (q (q (w 0x1c3c38d84788ce3 0x57c14c447988ce 0x19de18e8deb149a 0x15de33d85771541) (w 0x19ee6708deb19ed 0x17e2347c56f1141 0x107c25745f98c36 0x14d42ea85d117d6)) (q (w 0x14d65df80cc883f 0xf1e1e583c70f2d 0x2492348c02b1301 0x29d43af46a1804a) (w 0x1d746a385a70fda 0xa400c8b2d0016 0x1a5c00345a78d2a 0xb422d3c5a70d2b))) (q (q (w 0x171e2b685c7024a 0x154235ccbfb00c1 0xc6414b8bb50472 0x1b1e2938523006a) (w 0x1064368c19d0219 0x281c05c46d3906e 0x1b4c5d88cc10173 0x9c460886f91a1a)) (q (w 0x1a5c32f85eb1a8e 0x197e01585a7096e 0x1be471c8d0d0da5 0x9c40f28c11088a) (w 0x2246f48d470292 0x197c2d384b70056 0x2d20f2c6970d8e 0x20dc7394271858a)))) (q (q (q (w 0x110451a465f889e 0x7960f280068d8f 0x62e0c5854917cd 0x1a4a0f2c00b03c9) (w 0x1a1425b8c270036 0x6e2d381e508a2 0x12ec34985ab189d 0x7941d485a70036)) (q (w 0x6c27d84148037 0x304200dc5a703ca 0x79625b80390292 0xa428f86850ace) (w 0x4be228883f025e 0xb446cb83d90c41 0x1484197812f0476 0x121a097c01b0a3e))) (q (q (w 0xb446cb83fb07f2 0x39f46a643a98b9a 0x174c6d48d96882b 0xb0c140454985a2) (w 0x5941d484150a92 0x20fc342870d016a 0x110a161c8370036 0x33c34682ef1c0a)) (q (w 0xa2161c2c30d06 0x159c161802983ca 0x30fa0f2c0cf0d0a 0x2c0f242ef8d8a) (w 0xc7c01a41e58a72 0x34ec30840358642 0x6c0058ae507fa 0x4bc0f8856f002e))))) (q (q (q (q (w 0x1a3416782c30606 0x3814347412f83ca 0xba097c1e5025e 0x15bc0b0801b082a) (w 0xb2441f8451106e 0xfec243402f825e 0xa20f2c3df068e 0x36a40308219050a)) (q (w 0xb1401a81e50ba6 0x58420a82010ace 0x33c09680ab024a 0x4bc1648837005e) (w 0x12ec24b40358036 0xb0e34381e5890e 0x6c01a800b15c9 0x145c572886a806b))) (q (q (w 0xb0c01a82ef134e 0x2ac1008125082a 0x20dc01780cf025a 0x6c09782c902c2) (w 0x2ff40058028805f 0xbc03080dd0ace 0xbc44680cf0d0a 0x33c0f28482806b)) (q (w 0xd2097c02f111a 0xd6017812f028e 0xd420383fb0ba5 0x2ac1694035825e) (w 0xbc4468035106e 0x2ac25b8686806b 0x22341008837025f 0xd40f48d0d005e)))) (q (q (q (w 0x11143dc848e828f 0xd40f48d0c82c3 0x36e429c8a2683cb 0x12dc20c8481019a) (w 0x8040a382cd03ca 0xd40f480cf106e 0x1a1201ac02f111a 0x33601a802f0b96)) (q (w 0x33441b812f0d09 0x374014412f907e 0x39f409785391a1a 0x1a1405581290ace) (w 0xbc41f80cd106e 0x11440b14029806a 0xa60178029019e 0xbe26284f91279))) (q (q (w 0x2244df8d47007a 0x2c015830d0466 0x64014801b0826 0x2c014802d000e) (w 0xa600380190a7a 0x1c00c84ab005d 0xb6005802b061a 0x104c11980891a8e)) (q (w 0x1d72017cd7f0036 0x12ac34b80358292 0xbc1ba800b000e 0x52440681c4807b) (w 0xbc6ff84a50016 0x24233403d807a 0x31ac05c8c10819b 0x1c29c80390056))))))) (q (q (q (q (q (q (w 0x2ec400d84130016 0x259c32e89690bb6 0x11a01cc029005e 0x14e40368b030772) (w 0xf401485410016 0xa632e8039005e 0x6c209802d0291 0x6e01482330112)) (q (w 0xbc00d800b0eb9 0x6e1ba86950052 0x38da014c1871ad1 0x203c50e807714d6) (w 0x37a4044830b0d6e 0x2c01584b71a8e 0x1b2c00d8025000e 0xb625b801b1bd2))) (q (q (w 0x1a5c0058d4700cd 0xb601684b7000e 0xb2017c38500ed 0xd2016c4b70292) (w 0x1c00c86970016 0x24f4017892a806b 0x22401a84ab0982 0x2c01580371282)) (q (w 0xc2c2cb80070032 0xac00d8025005a 0x344c53540078016 0xaf4564400b8aaa) (w 0x13dc53c87550272 0x17d42fb8811101e 0x1bfc0ec85748033 0x2f1415d81830bc2)))) (q (q (q (w 0x1d2c2de401b84ba 0x147c04440258b7e 0xb629989348057 0xf1a01ac069182d) (w 0x24944b9811f0236 0x37a01bc007109a 0xc6411840398c7e 0x133c3ea403d83de)) (q (w 0x7d402d815e808f 0x10cc1de4067846e 0x8dc033824080d3 0x25fc4eb897280cf) (w 0x62c462406d800e 0x147c18e8aa900ce 0x154411c88c480cf 0x19c28f807f063a))) (q (q (w 0x2cc0a2801480ff 0x8e40df82cb05a6 0x1ec03f829f1482 0x19e18e851f00ce) (w 0x251a03fc6cf0649 0x1c4aa893716de 0x2e60038e5c8167 0xe142aa87690519)) (q (w 0x53c4aa8937088a 0xaa4003851f0112 0x4ec09e890481bb 0x244441486890fe2) (w 0x41c70a80dd1226 0x1c28f80890172 0x130c67e40dd8a4a 0x2e4094c5af007e))))) (q (q (q (q (w 0x16bc63e412f886e 0x14942c2812e8273 0x14a41128b2701ba 0xff206ec07f0d9e) (w 0x8ec6bd8595069a 0x159c0b4852b1386 0xaa44b5412f8a3e 0x1fc0a0812f1216)) (q (w 0x190400380dd0c72 0x1fc36786c280ff 0x171c342407f8c72 0x1d4201841881bb) (w 0x1d9426a412f819e 0x1114050809f0d02 0x296441c409f9612 0x16ca0a0c023106a))) (q (q (w 0x1c4b54147800e 0x57e00388e28293 0x251a0b1c00711f5 0x1c4aa4169800e) (w 0x61e00389368307 0x25e20c5c00712fd 0x1c48841bf800e 0x7660038972838b)) (q (w 0x28b20f2c0071099 0x1c74541f5800e 0x89600389fa8403 0x397a118c0071329) (w 0x1c1264233800e 0x8e60038760846f 0x322a11dc007154d 0x1c4174241800e)))) (q (q (q (w 0xa360038d22849b 0x26d214fc0071b0d 0x1c6f042bd800e 0xb160038c4a8587) (w 0x1e0a07ac00701e9 0x1c0a742c9800e 0xb2e00387da829f 0x3852177c0070bd1)) (q (w 0x1c6324303800e 0x25ec3d2818a800f 0x23f4157818a863f 0x293c1a880f2864b) (w 0x2d32079c5a3183e 0xd1e28f8e33166e 0xdec3cd821511f1 0x23b401f84c315ce))) (q (q (w 0x1acc4088b6d168e 0x2fc210ac8f70aba 0x31fc295434d9572 0x23b41a683518b5e) (w 0x85447f88f714de 0x34ba1a6c2b3119e 0xd343db8a1d003a 0x23fc03388eb1d7a)) (q (w 0x267c1818799042a 0x23c419282b3119e 0xd442e188ec803b 0xc0c00e8b3708ee) (w 0x23c44cf82b3119e 0xc0c14e83470f32 0x2f1a00ec2b3119e 0x6dc23282131ac6)))))) (q (q (q (q (q (w 0x18bc318859e842b 0x1fbc53b8ca10146 0x1ada051c689070a 0x1e6428f8e331cae) (w 0x38452343478606 0x281c53b8347091e 0x31421a3c48b0606 0x16a45238215182a)) (q (w 0xfc2d48214869b 0xd4607d8a46842b 0xd360db803f0699 0xd321bac64301e5) (w 0xd3601f84c30116 0x35aa1d4c6df1b45 0x7621dcc4c708b6 0x38cc34843bd9bca))) (q (q (w 0xfee36c81d887bf 0x7921fec99f0291 0x15ac4fa4403944a 0x37e36480de880f) (w 0x6d21cec39d037d 0x159c50a41b58ace 0x10562b48e0e8827 0xf0220cc5a90ca1)) (q (w 0x190405743c18b42 0x110e344818a815f 0xdda232c4c317c5 0x8c38740218042) (w 0xd4e341835286ef 0x2f2175c3f505d5 0x10fc0b8401f803e 0x5c628f8510817b)))) (q (q (q (w 0x27224bc51f0ced 0x5040f2409d896a 0x129667f81688283 0x1932255c6d509b5) (w 0x10fc08242438486 0x126024804e820b 0x222027c4eb00d5 0x115c044406b88a2)) (q (w 0x115e22e808888a3 0x2221ecc3d90111 0x14b404443dd87ba 0xf6e1ed808888bb) (w 0x22225bc4fb0111 0x13fc04444bb89fa 0x131628080888983 0x222263c51b0111))) (q (q (w 0x148404444d58a3a 0x13e6298808889b7 0x2221eac3d50111 0x4ac04444fb8a0a) (w 0x49e09380888257 0x22227ec5030111 0x1394044412d825a 0x4ce26581328113)) (q (w 0xf8a1f2c4cb07c9 0x132c5bc43e38996 0x56265801489cb 0x3102009c4cb0025) (w 0x5b407244cb80be 0x126025804881cb 0x10bc1058dd5095d 0x130c01f83bb0866))))) (q (q (q (q (w 0x295c5a489ae8097 0x444000870682db 0x12aa000c58b045a 0x30b2116c4b900d6) (w 0x194a11fc8c1047e 0x7fa27fc5a3036e 0x3654030860f05f2 0x199a280ccdf0762)) (q (w 0x38ea1f8c66507e2 0xc641d885010c0a 0x59440e800d0502 0xa6c14b8dc50526) (w 0x13ac3f942978b42 0x10fc17b43b18d12 0x9cc3f742f789d6 0x10fc34485018fe2))) (q (q (w 0x23ac0b1882511de 0x58a281c55d0056 0x14947324505803a 0x72288c303097e) (w 0x145e0b18303015e 0x14161d085110a09 0x36ec01989a91b61 0xacc25f88cf11f2)) (q (w 0x1edc51e8303003a 0x23d40b183a10a0a 0x2f544d2403391ee 0x23bc2818a0503ee) (w 0x149401f81710d82 0x23e423b8b0f0986 0x145c36484bf119e 0x22a4181801d0566)))) (q (q (q (w 0x23b447b816311ea 0x1afc59a401d8066 0x7418189f70a56 0x1b6c0d284ce803b) (w 0xce1c5876d0ee2 0x1534247844701d1 0x2f1a074c4450e5e 0x5c600e8303057e)) (q (w 0xc0a0d2c1b50a55 0xe600e86cf0072 0x202a0dac56b1745 0x176c0df42bf8d92) (w 0x98c37f444783b2 0x11de3b3876919ae 0x140e1c3835f0e29 0x1d9c23b83cb09a5))) (q (q (w 0x58c079823288ef 0x14161788d0a81e7 0x32a25ec4bd146d 0x222288c56b0ad2) (w 0x1174006417582ea 0x105407e445d89f2 0x394c07f828f02de 0x2f1c52385a3036e)) (q (w 0xbc43f58a2882df 0x1ec0148112882b 0xb44283802889f3 0x70e0e187888053) (w 0x95435080670389 0x145e09680888a0f 0x1aea24ec49d0305 0x111a28dc2bb0b6e)))))))) (q (q (q (q (q (q (w 0x1476181824d0c0e 0x146e3ab88110a35 0x16ec2dc86ff0581 0x10fc2b1872b0aca) (w 0x147e26088ac8583 0x932055c0150155 0x131403045218a1e 0x181c0b144bb8976)) (q (w 0x1276251849c898b 0x15a41cb845b06ad 0xb0428d4357802e 0x58c16a830b04ae) (w 0x26ec30386a90d42 0x13042f185e50d22 0x176412684bf0daa 0x139c28e81d903ca))) (q (q (w 0x1c0a160c52102d2 0x32440c3451b8f5a 0x1a8408c82d08a3b 0x7943b3847719ae) (w 0x2f423b4521887e 0xc2c35d880f0ece 0xb045824477887e 0x190c63b42c18bb2)) (q (w 0xb04126452d801a 0x1b3c206852a849b 0x139c69a84c08583 0x46c0e1846a881b) (w 0xe1c2e241c389da 0x9361268446870f 0x2fca223c1270111 0xf6c2e7446b8c3a)))) (q (q (q (w 0x28f450e827687b7 0x1da44078b2a84ef 0x3ac164425584aa 0x81401040eb81da) (w 0x14c62bd85830ab6 0x14ce2e783d900c1 0xf6e2b3864907b5 0x522053c625014d)) (q (w 0x15ac5c245399716 0xf742b685ce8a7b 0xf742e4812c87bb 0x13ac68343dd824e) (w 0x15261ec85d48a83 0x15462b7856d0d15 0x1022b1cde300e9 0x7360e581cd0b5e))) (q (q (w 0x17042df862b0799 0xb6464d82c88acb 0x79401283c9006e 0x9342df81dd0b7a) (w 0x138201bc6a103b2 0x61c0b4829f02ba 0x314a0aec24d03b2 0x1aec23b880f03b6)) (q (w 0x8bc2df41dd8616 0x16d412681e50b7a 0x120c0a586ae845f 0x11de3068061177e) (w 0x1ac2c5c5450905 0x2241fc8dbe8b2b 0xfe6035859518ea 0xf7a2cace011b09))))) (q (q (q (q (w 0x2dfc0a4459784d2 0xba46be459f800e 0x101456f45a78172 0xa04241848719c2) (w 0x36fa2d5c06b09f6 0x1aac2b1806106de 0x1ac27d82f10df2 0xf6467045b381ae)) (q (w 0xf143e881d914d2 0x16cc35081750616 0x16ac06b8607037e 0x16ae34884fb00d6) (w 0x5345238a69000d 0xa0413f88430286 0x1a841788505059a 0x2a2c64383050616))) (q (q (w 0x1a442d385ab0916 0x11d409980b48287 0xdbc4c6820d01fa 0xbe45df8483090e) (w 0xa0410b82f119c2 0xcb20a6c44f0506 0xa6c0e58165046a 0x17cc10681af0397)) (q (w 0x216a106c47d06de 0x339a0e5c1af0396 0x113c670827d041a 0x17ca106c5a7029a) (w 0x67411ac0610946 0x35c106827f1c4a 0x52106c5a7029a 0x29a42b18cf309f2)))) (q (q (q (w 0xbc4612882104fe 0x10452f8bbf041a 0x169c0a680d701aa 0xd2c673420d889e) (w 0x113c34282810ac6 0x72c1ea8074865b 0x11721a5c27d02ea 0xdbc07e829b0366)) (q (w 0x33841a58487131a 0x129c020832d05e2 0x83427d844f0b4e 0x50e0a1820d8306) (w 0xba4081c1af0205 0x37a196c44f019e 0x37cc12981470b1a 0x10419686851bbe))) (q (q (w 0x35c40fa434b8b4e 0x60c222834b0346 0x1a142a9802b030e 0x8d21a5c5a7065a) (w 0x5340a380d70b12 0xac020834b026e 0x50c52f8bbf1bbe 0x338209bc13d0b4e)) (q (w 0x50e140848706e2 0xcb40a180d70139 0x169c09b8a5f177e 0x52401785aa826f) (w 0x169c09b80e1148e 0xc2c1068691030e 0xcb4342402f8d22 0x1022106c5a7029b)))))) (q (q (q (q (q (w 0x6bc03a83550a9e 0x384106829b0d4e 0x2efc1968481026e 0x752106c5a714be) (w 0x27411ac041028e 0x17407082991ac6 0x3845238a5f175e 0x9f42d3832d026e)) (q (w 0x2a7c2f9434b85e2 0x3841a5820d08fa 0x169c52f8bbf026e 0x1a846bc802e841b) (w 0x1a4424e85b28697 0x5240c3834b1af2 0x76409b80e1148e 0x169c52f8bbf14d2))) (q (q (w 0x9fc0ce85f3013a 0xcb452f8bbf041a 0xba106c05d0b4e 0xbc420286a11bba) (w 0x8341408143090e 0x169c1968a5f177e 0x18406b8280805f 0xbe52f802f19c2)) (q (w 0x544099802b0b55 0x1c7c04a80b501de 0xad4243875106de 0xa24134832d033a) (w 0x1414083813701c2 0x85c5df82f919c2 0x3542d38d0b1316 0x67c030402f805e)))) (q (q (q (w 0x3384140827f01ae 0xacc3c588e081df 0x9fc5348193077a 0x3bc02e802f1a16) (w 0x2372099c6070a1e 0x1e2c2aa83bd137e 0x9f424383590cf2 0x4cc178850f0326)) (q (w 0x181c47085a7065a 0x6cc6c04137805e 0x1040a3823503a2 0x10409986071ace) (w 0x17c2d3832d013a 0x4da02ec0ef00ba 0x4f4017805d0566 0x1761b887fe805f))) (q (q (w 0x182077c30b190d 0x35402e41338be6 0x4de256896e80bb 0x5403d8bf90225) (w 0x248a03dc01719e6 0x1adc43c8ea51656 0xd5c20e83e28287 0x83633f84d683a3)) (q (w 0x79c4f581130025 0x85e5d5808883cf 0x134c226844b0dbd 0x664399876b06d2) (w 0x211211ac57d0af6 0x1adc4be427d8836 0xd2e35b88e685f3 0xd564be830b1245))))) (q (q (q (q (w 0x239a071c0e30e4d 0x57a1abc8d310f2 0xf560e28369854e 0x27446818c950111) (w 0x1ac2878dd507f2 0x85e10b848687c7 0x111c1fccc991b7d 0xbc181441b80d6)) (q (w 0x113c25184aa883b 0x1a3402d8534888f 0x36429a405b94d2 0x31d402d814b05e6) (w 0x11dc67a86ae80b7 0x2b8c06542f39baa 0x33c0658d768897 0x12e428784530882))) (q (q (w 0x32646dc85d4889b 0x2eec17d820f08eb 0x38a223eca69134e 0x127661f84bd104e) (w 0x31d46ac801509a9 0x84416884af0226 0x3646a4411380c2 0x17c202848718ea)) (q (w 0x2cac47c405f8226 0x1b1a06cc8ff11ee 0x1adc58483050556 0x33c6d880d90b2e) (w 0xabc06c411380d6 0x36634487ef140e 0x50c1ef42ab805e 0x1a243f78a07094f)))) (q (q (q (w 0xf8c20d8a688957 0x23fa20dcc3f0a1e 0x1a3406e44ad8e42 0x3742a2898481bb) (w 0x143c30189a7059e 0xd2a06ec2ab187e 0x210c14c42b18562 0x3845848e2c897b)) (q (w 0xac418284bd016a 0x1fbc50384ad14ee 0x91464c8ae30d12 0x37435782f5090e) (w 0xaac20d89bf0a1e 0xa6205ac02f083a 0xac418280b519aa 0x12b406e86af05ea))) (q (q (w 0x281c20e850f137e 0xbc15586890fde 0x24ec42c896e816b 0x12bc182827d0d6e) (w 0xf7a06ec1f117b6 0xbd44db86130d66 0x33c6d881f101ba 0x28f420e80b50d06)) (q (w 0x281c3fb89cd0fe2 0xaac01786890fde 0xfe40ba858a816b 0x222122c50f0a32) (w 0x52c0a284871932 0x297 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7261357683376951388025321393684503),(1,56826565841011985424360337510787956760),(2,1842008533760098308),(3,1053968765165699183),(4,1787965339641208836),(5,4612194981815633010738),(6,13825851550),(7,140204713017525),(8,63478344428853673424253514696039317508),(9,734173611150237787),(10,878288799226093659),(12,34986089388563624442908901171345706957765710667780),(13,234974297003671677466022897500842834367305869676396548),(14,140203169054772),(15,25692477869176789232009237),(16,2804139310576214229020),(18,60149798141751235799932432834730622980),(19,1148557008905388090),(20,1053945679448416410),(21,2089050),(22,1080992566852034632),(23,16980287669),(24,127008023060633),(25,487303126865525480055846476614610593136644),(26,69827377455157),(27,33069976080143050255253520412621774968399576973342),(28,140203907252276),(29,140754468823227),(30,8892402629444485177519),(32,13423018121),(33,14943574136288721600516),(34,544994935721074761),(35,201765618565150),(36,111234309995293603218694183),(37,42041703642714585734244390917127848089),(38,382843905034723349),(39,3858478138927955857346986421497822238285725717),(40,1842014031989407748),(41,1711436583582212125),(42,1153060609002922204),(43,139650460467263),(44,1720444883825385534),(45,42041602277713729762177338558255399061),(46,8117526771866264838297),(47,2832517266781611722885924427603622737210474648),(48,13691617436),(49,1531292598487629901),(50,72544367765507104617062536),(51,140203437547703),(52,8560212598639050653832),(53,14295916634),(54,9298212921440498843690),(55,1747458785141817348),(56,12617949221),(57,12147204133),(58,959373385405841557),(59,572007186294161470),(60,1080992561953177711),(61,628945177445739878217407496283),(63,17114734827),(64,16107577515),(65,208915598581789),(66,1085478023397286041),(67,14094852773211485650975),(68,990907380299677786),(69,972878135497531528),(70,9372081028507381481530),(71,25636626463),(72,13134626769917887266893),(73,1540287703517159497),(74,13020446739),(76,1270046982769172501),(78,959382182841122972),(79,12618014349764458110995),(81,314473343784951064844459819032),(83,1765480880501809182),(84,106663500767381),(85,5977456734395329323099),(86,116011497177237),(87,140204712616119),(88,14429937847),(89,64685353669655817117032540),(90,5152358509530848032819683297263737),(92,1491096),(94,1558304301049880653),(97,1319590976985120772),(98,10182836931263069331474),(99,8671010155021345276062),(100,873797844385079445),(101,959373384130699413),(102,22972025790621703985135620),(103,14295916706),(108,1144046262452387961),(109,116558635663509),(110,4259929676424577930276682291678586045962936407),(111,140204713033911),(113,31608786783900062795209508098280036513530339598359),(114,15975290243231277899801),(116,6937309544818164998851397186502660),(117,297131906443057227474093228055),(119,572007186294071318),(120,65289152325561135817457800),(121,1085498367583617144),(122,9371981919625543614546),(124,8560329700476840362134),(126,968380584794800279),(128,139103053521067),(129,117660026429592),(130,210562584322077),(132,1711436585125650469),(133,8117526774614708134039),(134,1058448729051529379),(135,1540281106178498585),(136,2877935295169953021982),(137,520008286304340098602004018915667202179193),(138,8486524709783492690070),(139,14021128846213328314451),(145,38387379751426189114761278),(146,873801142919995547),(147,102814874558554),(148,72846267097939997462438041),(149,102815008776282),(150,873801142919979098),(151,7969952816527339593890),(152,1044962121640239299),(153,66498890031610685111419036),(155,9371981886636101042244),(156,596756620140138458204742426777),(157,15385147557460670873604),(158,14295670937),(160,117661972004869),(161,1720507014755860607),(163,131957033582792),(164,15436021862),(165,66498779337645890473271386),(166,124259109626037),(167,102266796179507),(169,71636972352453842398699675),(171,15385399762888094793796),(172,17114521774),(173,972882533544042632),(174,8634031099576289296471),(175,10201530392),(176,441402797100253206),(177,12080578612),(179,626468692387831547679516893337),(180,14228062292),(182,69826572509254),(183,9372031483962671448247),(184,17114234932),(185,107598382906339412232339474),(186,8117513259417108389978),(190,1342104577746755623),(193,14362280022),(194,3615953696699328118806),(195,13422755912),(196,1860056470931546191),(197,16912449656),(198,17114734793),(199,1144052856032034879),(202,15385147566256697024516),(204,1315079681447600162),(208,1531273906924200013),(210,140203505025255),(211,1612349146650828835),(212,1612347497383387183),(213,1324087980348203042),(214,1878082964404478034),(218,127008828219545),(221,4686036005154894553148),(222,8671010164367529828535),(223,16107110512),(224,1711436585126027349),(225,3357690272468005511197),(226,12214796342),(227,1540287703248707657),(228,4686036004055382925374),(229,9371783759591464263816),(230,1085464278360948888),(232,70730683811603943758782555),(236,15704457322),(238,172881721471543969528890036383896180318212),(241,6369414459848786694579663816376346),(242,983045),(243,76773726363568916399358043),(245,9408767322481753350302),(246,8781708643209840279710),(250,100616522104934),(251,544982289659494429),(253,1342104578082299938),(255,1044962119760928949),(256,94907539839257717953232922),(257,886437612311621326650593574996),(259,8560329699377060315302),(260,13578415989046484197455),(261,1080962878092394632),(262,12765561280205473341466),(265,127554960015496),(266,1080990917652308121),(267,70730277974230418609832026),(269,140204712829101),(270,1085496715363393709),(272,17114259631),(273,1914091971288031279),(274,1144052859925217400),(275,103373340571621238872670229),(278,1139543211171323994),(279,60150000970799032473778193407108415506),(280,8855491115355361476676),(281,1490997),(282,3970003614080835345072786701174531601474011140),(283,98964436090941),(284,139650191523903),(285,15533122346360974778418),(287,118209782341785),(288,927846539149631608),(289,72544367779017352736620727),(290,626468692129563619848768405594),(294,15704457325),(297,1080991465596043400),(298,38387564218864176357367861),(307,163425616602537183590800834564),(312,519993456449618544274437226644),(313,567659611650740237131398539411679724404740),(315,1878069771338793013),(326,109959216537669),(327,131405465510039),(328,11437553315291882373142),(329,8560329705972787765399),(330,1071983720075436215),(331,8892371085555127460006),(334,14429905049),(335,116561655300165),(337,881485247728355371951600754724),(338,572025879401054268),(341,9372085532107277508729),(348,948299853193923863182257569851),(350,13208949749344904347686),(351,140204712976574),(352,17114734775),(353,9372080962528629981244),(354,15704457315),(355,954852741670437013),(356,36270652577777240387076114),(357,1148536114761638008),(359,1139541013624758459),(366,5152313940969350606445128260706462),(367,7261984150551355839013738349502537),(369,309508586679007398065590206468),(372,117112149811353),(373,14499703851817747701829),(375,15237848374478392541266),(377,42041703724425278157074240904642388122),(379,126039298403474342845046869),(380,1720514711739301950),(382,209464213725252),(383,14228742341),(385,1491124),(388,1414162722144378906),(394,1720444883556589615),(395,210015244214303),(399,1135039062928777340),(401,8117540287063193460898),(402,16912908412),(403,8560149539996856205448),(404,140754468823221),(405,131957302050973),(406,117112149827765),(408,208922913775675),(411,1441255788768526368),(413,12027664488512367419461),(417,128451984265228652957433923),(419,15238051035362179604532),(421,1720514705833312280),(422,127007083389081),(424,127008022913177),(425,8707921664714904912044),(426,1144046259230605375),(427,1720514708115750936),(429,4685936913318305931326),(432,544985588395778121),(433,963886880704323638),(436,10201530423),(441,112163609419970),(442,1085494516071694494),(443,3136257265096450080786),(444,572019282331656260),(448,4685981949314378358857),(449,255037713608641146354984435716),(451,117571836378654073933676548),(452,572013783364026447),(453,12027664488512367419458),(454,12027736546106405347394),(461,963883583378350274),(462,16107618416),(463,1035945575865442498),(466,4746608772218712112815189873090613),(467,118211795583124),(468,19949268479188367631859716),(469,13135613073079688339529),(470,138554169589859),(471,71334740848004541286244489),(472,563016481123295317),(473,1058448727910678691),(474,13355938164705535516714),(475,69826572509222),(476,118210789040281),(478,15704719466),(480,8892371093803075444872),(483,264946674236677399775751061508),(490,12215058552),(492,129206375243866),(493,1062978720179544154),(494,72846562344939210748944474),(495,17047126142),(496,213880648228971),(497,76472417254883841560215642),(498,1053955576127045723),(500,1486237360290619461),(503,1531271707766693965),(504,1657386792661917744),(505,195719647174733),(507,1747438439814627332),(509,15704965226),(510,15436513382),(511,927844889881985178),(512,572025879736598588),(513,14227791877),(515,127008023060643),(518,1531362976358637588),(519,1477241706377764937),(521,1058472920455176358),(522,9335007368884191142040),(523,633898146454999612642135916720),(524,140203236335799),(525,626468692129518576705131970650),(526,16980287670),(527,76775497467201913366208682),(528,1878059873988960291),(529,127558852665507),(530,72544293987514917947080876),(531,9372081028507381202968),(532,15385080012813586153514),(533,1513254010252525640),(534,15704498285),(538,8892393614000101343428),(540,1035927978377003071),(544,1720504262822486143),(545,25234997372),(547,139104395911381),(548,188022326992915),(549,584378730793824658406576955541),(550,115461750884161406188593279),(552,14430134362),(553,626468692387845065625761702041),(554,4612194979067458134084),(555,14161297498),(556,1769956437951479812),(557,14430134434),(558,14429831258),(559,972894631594729629),(560,4103821697397706834976641371905822460295135236),(562,1044948926493917337),(563,1783467236833591300),(565,4686017992406793510960),(569,1823999633479925764),(570,8707921660866949849258),(571,626470204061628417977104302252),(572,3791291394540506469262222596737340354397880324),(573,13135221294003410739298),(574,626468692387772999235026714780),(575,126452293746778),(584,1724947384008138837),(585,1860040527677186101),(587,9408686257138436579481),(588,17114292407),(590,5132031528041226777614487140130969),(591,1805985234970443780),(592,9335097463416726937781),(594,14228570196),(595,14094456518576549871796),(597,9372026982010365313145),(599,927844889882189994),(600,220457316237342),(601,1022658461473636684649176801284),(603,14832803930),(605,14832468058),(607,140204713058487),(608,16980353114),(610,139104395132980),(611,1761370),(612,1860056470931521615),(613,1139531664151912596),(615,224855362748446),(616,76473229100788564459217079),(618,1695834),(621,1302618),(622,71939609631215273526018215),(623,1724932538856071221),(624,1603340848153141321),(625,9335133493865227919517),(626,963886882651136091),(635,28110846098317549125206020),(638,121510330736730),(639,8892371093253319483550),(640,62642100633847953061627083719086145540),(641,463921344993206339),(643,9408893385879266435123),(644,69293758047160790948467845551450456068),(645,76775645036630012224061561),(648,1040456322787778709),(651,66498668621149352527937626),(653,1022656044101626319253721800708),(654,1540341031777263683),(655,1139540460647653466),(656,567622228330333073152516198910091170775084),(661,2089134),(662,72846304045470240361341086),(663,628950013370554905453929676921),(664,107598382784732876981567516),(665,71939794188743395593388122),(668,8486074297037351436338),(669,103366240927781),(670,130857454854307),(671,1058448729051619482),(672,4612172461069321281586),(673,8117540287062857719961),(675,1085498367919587504),(676,8707921672961913077850),(678,213860246470686),(680,1058470721297547445),(687,1612349146651091011),(688,9372081028507380973679),(689,959373385875759253),(690,60154260318906063223797990903155015722),(696,63478344428853673645614443581560569860),(698,217708537167902),(699,544989986441961492),(700,93091309811315878329204756),(704,3984938119419493163028),(711,108208232837395946498875465),(712,8338770589565932830883),(713,215509513912350),(714,76773652545041582827331666),(719,108207494967633548543713353),(722,56826565841011078619315151099922628612),(726,14499703851815465615364),(728,4685914397519326437426),(738,1751936541212688388),(740,8892402629444485013660),(751,1657386792662163501),(752,1787965338231652356),(755,14315236411082597957636),(760,1711436585461522509),(764,1657386792527945775),(771,16980517045),(772,138554573168874),(773,8781708649255744790698),(783,860270550479233111),(787,225330175238654026754770034692),(788,1071983718196240547),(790,1751970081485447198),(798,132507192090782),(800,17114734779),(801,132507192058014),(802,1139539913173590187),(807,1720507014487425151),(810,229260322119787),(811,112161730027669),(812,1040456322788065461),(813,873798944165216409),(815,1058464124227739799),(816,881512444057863269419273756742),(824,14647012061241271402500),(826,4686036005156035461182),(829,139101912604825),(830,127558852821175),(835,1022438076189417620),(838,1058449279075770522),(839,1071986469458370723),(840,17046683768),(848,12483231802),(854,927846539149631651),(856,1040456322788008085),(860,71939794188743397942329500),(862,9298122893429356421191),(870,990910679572062229),(872,1058448729051668643),(877,1769950939722170372),(878,3984938119419493122068),(879,1823994135250616324),(880,216060678782980),(881,1751946989861617668),(882,12752183319),(883,255041944849009797557095907332),(884,7017939052736485233372188291481618),(885,213861655527428),(886,4612194985665668808784),(887,69826169856038),(888,563012082405703748),(889,563003835665784909),(890,3547457),(891,572025879401300023),(892,12550840493),(894,572004986935042073),(895,225328059175747842285173432324),(896,7707630123939681408462028804554756),(897,1022656044101626310457158811652),(898,34155032438489284604035076),(902,8670929096825860694165),(904,126034132625999394608021571),(905,199567937781810),(908,3219733),(909,3252501),(914,3219739),(915,3858494480456550634180848156528324769718059026),(917,231453774987314),(918,90717830348898),(920,131951596871792),(922,200569863221943476769842831394),(924,38085258972482823352860702),(925,3252519),(927,3186987),(928,3219755),(931,567654465922341199449848743887566182514692),(934,3449141),(935,3449143),(937,3383611),(938,3416379),(940,115461271264304743219978312),(941,563009331009085466),(942,9372081028507381694548),(945,3383643),(947,3416411),(948,229254751731762),(951,3252551),(953,960749069052707266935260413956),(954,3481929),(955,4036588706510639401915147547395314026906009604),(956,139648178307193),(957,3219787),(958,1711499812279394396),(963,24483625881584896529629188),(965,66528037658660),(966,3449173),(969,1540278906819698713),(975,107603031922717144818294820),(976,127008761307302),(979,14094393464882962882622),(980,38387453542908282603651134),(983,3449189),(985,227054654545955),(989,572013784102199369),(990,23576488659887275137712132),(992,3416427),(994,3481963),(995,1067456477927514210),(996,128654941036650),(997,104465886863513),(998,3187055),(1000,572019282264277054),(1001,544997684567212080),(1006,3481969),(1008,208922913775708),(1009,227055728476210),(1010,98966248038424),(1011,28110846098317550266187780),(1012,918837140468916378),(1018,8670987630974753603747),(1020,76171182144862937689981130),(1021,4685981960860928368719),(1024,2988723862498156331038),(1027,1715922041267961876),(1034,140201558532279),(1037,6369260994277897953051183638077490),(1039,129208120172757),(1043,636377653495591242205761257625),(1045,1540278907021025305),(1048,131953475919984),(1049,11584834534455803985939),(1051,15772328131),(1053,1085498367583994039),(1055,15772303523),(1057,117658147291287),(1059,4464494916890578559001),(1065,195720318378052),(1069,12752183459),(1071,572019282331656240),(1073,9408911463508352622755),(1075,873798943896707223),(1079,4381532852081011252310391829413991),(1084,25636626491),(1086,1612358492768493606),(1090,11585118260682169860122),(1094,1071985916682657955),(1098,1044953874698936456),(1100,959370086870974617),(1102,103912238424172),(1110,1139540462862295221),(1120,118209782268057),(1122,140200283398310),(1219,103366308167801),(1220,4685981958111075426377),(1221,117110136406169),(1222,12148039828),(1223,9445872508402115453085),(1224,7969961829224420925593),(1228,4612194975768520573001),(1232,208915598770229),(1233,208915598811189),(1234,544997684701651024),(1235,139104127639708),(1237,195724143591522),(1238,139104396075221),(1241,1711436585126027341),(1243,8781708649255677542556),(1245,16980517051),(1247,15772475602),(1248,463921344993206345),(1250,3481957),(1253,1531305793096949842),(1254,3481959),(1260,9335110968168362188953),(1262,1630365194897940522),(1265,1040448626005287061),(1266,195720318345252),(1267,1603335349118509092),(1270,1540278906819895321),(1271,186923084324869),(1272,1540287703248683087),(1273,1540287703517159503),(1283,3383679),(1284,207266465562683),(1285,3416405),(1288,3615944689499939045396),(1294,3416445),(1296,69827377725499),(1301,210015244656719),(1304,1603350194404778020),(1306,1720507014756221055),(1308,911225422852347127722418962480),(1310,3416421),(1311,25502392365),(1315,15503646870),(1316,3137657),(1320,1612358493171146790),(1321,196819494158374),(1322,196819964190790),(1323,1612358493171146822),(1329,1153060607123562683),(1331,23892639749),(1332,1139539913106489500),(1333,208915598811195),(1336,196271349284926),(1339,3383639),(1340,3449175),(1341,12818833529),(1342,25636626487),(1345,563012082740985903),(1347,186931338715141),(1349,572017631923200022),(1350,544986138151632964),(1355,110513066582169),(1356,8523817022),(1357,3407993),(1358,140204713009335),(1361,107603253436816251594113076),(1362,77380144830941916288368798),(1369,210015244656687),(1372,3121273),(1373,68727597793372),(1375,1720477324451766382),(1376,195721459228708),(1377,208915598639157),(1378,544997684500144201),(1379,208915598762076),(1380,1540287703248683081),(1383,1603340847549161545),(1385,14094267337698205089876),(1386,102266125508775),(1387,1071983720075436230),(1388,139102651064468),(1389,195728975388708),(1395,1612358492768493638),(1396,30830375736082308503060484),(1397,1630365194897940554),(1399,569483248557709473859642834972),(1402,195720653922372),(1407,12147007509),(1408,195720251088973),(1409,9372081028507381710934),(1411,195720318378020),(1412,188022595969046),(1414,544989436686442532),(1415,1080992565509857332),(1417,572015983460925502),(1418,8560329705972787765414),(1420,486442641329111076),(1421,210563725279268),(1424,66527702040612),(1426,1531274456680013844),(1429,210015244656747),(1430,12550856879),(1431,1531274456680013892),(1432,127006345191574),(1434,12752183471),(1438,14021056788617881100317),(1443,3449191),(1445,8892402629447102455981),(1446,8523817070),(1447,7969930299079226622021),(1448,195720318345284),(1449,140754468823228),(1451,1085495065693233288),(1453,38387564232380472663433271),(1458,563016479982395465),(1459,4612172461069388365874),(1460,195726291542114),(1461,126454038732902),(1465,4058770141606545367113),(1467,544986138151632969),(1471,1612349146651091017),(1472,210015244632123),(1476,109961364316232),(1477,572019281995907122),(1480,1058449279075868826),(1482,69827377856571),(1485,72846340961476385917362334),(1487,572025879535640668),(1488,563009331613106212),(1490,4685968444562810060850),(1491,66527702081572),(1492,1540314091527749702),(1494,481932994387951666),(1496,15705358435),(1499,1053944575775555645),(1500,132507057873052),(1501,112712626946228),(1502,16980353196),(1504,544992185599729686),(1507,15503704247),(1510,196819964190758),(1511,117661972283475),(1512,1080980467190964308),(1515,1044962119291003016),(1518,210015244607591),(1520,107603769972684008659157118),(1525,9371792768990950310058),(1530,1896066026765459524),(1531,188022595969094),(1534,1139539911093215405),(1535,572025879535648827),(1536,1144030867007455301),(1537,8560329699926614810820),(1539,1711436583582261277),(1540,1062978719843999914),(1542,126458065084500),(1544,9372081028507381432372),(1545,210563054059570),(1548,1878054926186668085),(1549,1148549310846885972),(1551,1085498367583764663),(1558,118210252169369),(1564,14093884491596361588791),(1565,1531273906789957709),(1566,12175328524639866028107),(1570,188022327517206),(1572,1603340846676647972),(1574,1062978718837366954),(1581,9372081028507381448758),(1583,1540292101295194191),(1584,8523817019),(1585,963877533245440151),(1587,196271215050812),(1590,64685132308770366667554967),(1591,208915598368813),(1592,1067474619869798548),(1594,98966449619093),(1595,8781690634857772146863),(1597,1558295504352813082),(1601,188022327517254),(1604,1761454),(1606,103372455772009519513567314),(1607,1062978719843958959),(1609,9335124487216131694765),(1611,13208440770560141221967),(1612,13624737989),(1618,1878059875398467634),(1619,1720444884228071486),(1620,120960709206164),(1621,71939609631215274062962839),(1622,1153060608600146101),(1623,1603343596932210761),(1626,1071983718397690031),(1627,486442641329258546),(1629,69826572542020),(1633,117661368910023),(1635,14020480361403232649300),(1637,3615944689499939160084),(1638,83419239239165634297397269),(1639,4612172457770786373706),(1643,1558296054712672282),(1647,132506923622583),(1648,139101912670389),(1654,231452701007907),(1657,8744810636617775857818),(1660,209464213651524),(1663,116560447348820),(1664,71335294344902343740719266),(1668,31133455808773400576704534),(1669,117110606307481),(1670,14832804012),(1673,209463542431794),(1676,107603253337730456816025698),(1677,1531278304836354068),(1678,118210252169375),(1679,140204713017564),(1684,1139529467276443796),(1686,68727597793340),(1687,208915598770235),(1688,1531271707766530077),(1689,1720444884227842110),(1691,66527030820914),(1692,68727597662268),(1694,911225422852347127172663181384),(1695,544982289659535380),(1696,544983389372465174),(1698,42041703640235380555970091312843759698),(1701,116560313131092),(1702,1144045709810909342),(1705,1531292598890307604),(1707,1139513522209980564),(1708,8117526774615245340820),(1710,1878054926387961875),(1711,11584825526704914251795),(1712,9335124487216131555484),(1717,968389381894627481),(1718,102264782921786),(1721,210015244632095),(1723,1139527817807208596),(1724,140204712829116),(1725,1148547113099509926),(1729,12544200348022960726045),(1730,66527634800690),(1732,23891640325),(1733,132504641650841),(1735,109411845445267746617696335),(1736,71939794188743397875146910),(1737,1630372891680661578),(1739,112162871140533),(1741,1135028614817333413),(1742,9298154425777734983833),(1743,1139515171880214698),(1746,65289890285396626838331528),(1747,102761830983068566870712357),(1750,4685914397519326462002),(1751,4685882870121233834009),(1752,117112149319766),(1756,124808261599429),(1758,102768066577119801248350228),(1759,141301540077764),(1763,1607854893543809086),(1765,117659824758870),(1766,117659958976598),(1770,139101912670395),(1771,959370086870974621),(1779,12215058553),(1782,8892402629997261095087),(1783,8892393622248250540207),(1786,959382180894810260),(1787,188026622533719),(1788,12175729348854992699467),(1792,1144016572014116915),(1796,1135017065582338117),(1800,855784545655709849),(1803,103366241132692),(1810,12617949357),(1814,117657945423925),(1817,139650057355385),(1818,15503868067),(1821,138552223965370),(1823,963886880972759098),(1824,1080981572541087827),(1833,139651869827258),(1834,139650191573113),(1844,1711499815500619836),(1845,115461787773155301506318398),(1847,13135225826743652696132),(1850,963883583378350277),(1854,140203773485214),(1855,1135024768069632083),(1859,7822243745501602414744),(1870,1080992568865448047),(1874,1053944575909773375),(1877,1035930177400258623),(1878,3984938120519206076466),(1879,106663500800151),(1881,13577366650333441122352),(1883,990909030104211609),(1884,900822188578897983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c35384751b7d 0x52c5dd82fb134e 0x52e287802f048a 0x3aaa107ce2d11e1) (w 0x2fdc4df8eb9070a 0x1fbc53b8a070d6e 0x83c155814b0d12 0xbc1ef802f016a)) (q (w 0xdec314864e8297 0x83e3598bf70c26 0x1ac0678db107be 0x281c53b80b50296) (w 0xbc20e86890fde 0x1abc0a984ae816b 0x54e28886848297 0x36441384530895))) (q (q (w 0x32646bb802f14c6 0x143c05a84b90902 0x91423e84aa848b 0xbc6bb848101a6) (w 0x91605a84b90a1e 0x24ec26886130b1d 0x59c2268dd5136e 0x143c08981f101ba)) (q (w 0x3766d880cf0d06 0xa6c089c0f705b9 0x15540d7896f10b6 0x129c1078e011a6e) (w 0x27345038a7701ba 0x1fc43fb87ef147a 0x1ac0678db10d12 0xbc05a82450876)))) (q (q (q (w 0xcac02f40b5883a 0x143c1f1841b0d5e 0x92467682c880bf 0x217c04a881106ba) (w 0x15ac2b48b2b1976 0x1bf4342824d03b2 0x11140a48381137e 0x61c0af805f1312)) (q (w 0x60c0b181bf0d22 0x5241c2816c80bf 0x61c02f8d7702a6 0x17e0c181bf0d22) (w 0x58c06ec2ad02bd 0x206a0b3c02f02a7 0x154c1628755134e 0x5d435b8dad101e))) (q (q (w 0x35dc24080d31932 0x60c28781670972 0xbc0b182d704ae 0x107402f86a10616) (w 0x17e01780b50d22 0x59e359844100f1 0x204453c8df7148d 0x5d603580cf02ce)) (q (w 0x61c0ba89890291 0x10740358183037e 0xab438b8ccc82eb 0x64c6d6827b0dd6) (w 0xaec08f81d70322 0x1d343aa81af0402 0xc2c43c8811101e 0x5d4350825705ae))))) (q (q (q (q (w 0x17c341806b019e 0x79434881630306 0x10740178463016a 0x16c63a82f280bf) (w 0x135202dc48106e2 0xbcc23b814b03ce 0x16c24e80d30196 0xdb41b88d291baa)) (q (w 0x16e28784b50902 0x26fc05aca490c9d 0x23dc5878852823f 0x20443d782af0297) (w 0xd64017811f0286 0x12d41ef850f0902 0xbc20e805f00b6 0x2740cd81ca823f))) (q (q (w 0x54c06980cb007e 0x12041b6805b023e 0x17c25a802f1a52 0x107202dc50f083a) (w 0x34e02d80cf0206 0x52c1bd842f169d 0xfc15785870d5a 0x1ebc5a383fd10b6)) (q (w 0x28d474e8bb11022 0x313208fc4b5042a 0x22c596800d15b6 0x43401f83fd0326) (w 0x7c440887af042a 0x12d420e811f0882 0x34c1ef802f019e 0x43602d805f005e)))) (q (q (q (w 0xabc0c98b0f13c9 0x1ebc01f83fd0396 0x47e0a182151022 0x64c72982430545) (w 0xfc0e5885b0116 0x193c40887af07fa 0xf7c25a811f042a 0x17c20e810d01a6)) (q (w 0x22e017805b019e 0x75c0d789ab0321 0x764162807913ba 0x20443d781bf049a) (w 0x12a086c80f0f82 0xdec0d183b316d2 0x5240b683b70aaa 0x20443d7810d042a))) (q (q (w 0xbc0df841d02ce 0x95c10a8538821b 0x58c069810d0d42 0xbc0458691037e) (w 0x10ec341805f083a 0x1f9202dc05b019e 0x54c017805f8566 0x17c0a9408b805e)) (q (w 0x32c0dc829a819f 0x149c291800d15b2 0x113c2408991068a 0x22c07d850f0946) (w 0x16c202dc41d00b6 0x60c35082c504ae 0x23aa069c69102c6 0xbc07dc2af18c2)))))) (q (q (q (q (q (w 0xbc1ef805b1376 0x26ec045822d01a6 0x22e017805b135a 0x16e045844700b5) (w 0x86c68f8a9d0849 0x16c25f8d79015e 0xbe017850f083a 0x16e1ee812b0c79)) (q (w 0x22e18181f51189 0x19c2069c11d0611 0xdec60f410d84b2 0x1c42be411f8c26) (w 0x17643f88a3d0257 0x50e34482f10d5e 0x50e0a1855707f5 0x36e16380db19e5))) (q (q (w 0x1a140a5c19d08ad 0xa020a9c1b504fe 0x138c17886af01b6 0x1ec27280ac81b7) (w 0x6d40a982810d0a 0x1abc271814301b6 0x251203dc2f1005e 0xa02056c9431656)) (q (w 0x3004056840d016e 0x281c03d84e70462 0x1a243f887ef1416 0x32ea03dc2f1005e) (w 0x76434881bf053e 0x24cc5678942815b 0x34fa06dcd191656 0x34dc0168b0d04ea)))) (q (q (q (w 0x281c3f88a3d01b6 0x2a8a06dc6890fde 0x1a243f88a3d055e 0x2c340164143815a) (w 0x2ec410180710afa 0x27340a182f100f6 0x1a243f887f7147a 0x57a016c02f015a)) (q (w 0x1764022407b8f26 0x25c441889350a3e 0x25c2022c02f128a 0x2514022843f1a8a) (w 0x155c06d40ad805e 0x2b447c894512e2 0x25f44a28045087e 0x131c0164045805e))) (q (q (w 0x36e14e88d6815b 0x50e15489050566 0x30b420a4153805e 0x240c14e8b8882cf) (w 0xb40a98ac50552 0x14540f3402d808a 0x3122022c6af177a 0x355c0a9c5d90326)) (q (w 0x34fc27380b7115a 0x28f4056843f16ee 0x250c49986890fe2 0xb43e4802f005a) (w 0x9341468378805b 0xbc0b481bf03b2 0x2a62016c02d0d22 0x5b64be80ad86aa))))) (q (q (q (q (w 0x2b4a0bac02d037e 0x28f43ac8617195e 0x2f843f78a070fe2 0x66e34487f1147a) (w 0xa341858dc710a5 0x93434886a102d2 0xb401781750336 0x3a9454c81d882eb)) (q (w 0xb6016817512ee 0x2762023c0470c65 0x23e4178867b0a26 0xb415982af11c2) (w 0xc64305416d82da 0x136c26a800d03de 0x66e4d3853282eb 0x2b3a0dcc2b311ad))) (q (q (w 0x2e4400641cb8dc2 0x66c26a82f5024e 0x59416e419b9926 0x19a20f3cbc7148e) (w 0x30ea0f7c42b0e0a 0x1bc0f74201887e 0x80e3c3866683df 0x159c0ba86e51611)) (q (w 0x24f448c89051282 0x112403781ca841f 0x72e1b28d3f03ee 0x241c481882906c6) (w 0x4946fc84d88437 0x269c16782cd0232 0x26469f41258b6a 0x4942e783c509b2)))) (q (q (q (w 0x49621f888d06c2 0x80400180e31889 0x5d4092892d01c7 0x1ba092c3050b6a) (w 0xd94567843d03ee 0x159c533894f1262 0x38fc0e541758aa6 0x49448d882d122e)) (q (w 0x1dec107821b02ea 0x188c053854d0e4a 0x28f418286130c3a 0x29dc3f887671416) (w 0x32092c6890fde 0x192c324817589b6 0x83e29f800c8397 0x86e17889d90829))) (q (q (w 0x1fbc50381250d65 0xc2c188802f0d12 0x1a12092c30d061e 0x2504446856708b6) (w 0x30f4567422d9232 0x7dc04c806f09b2 0x27bc10082319a7e 0x16d41b284c7087e)) (q (w 0xc3c188854d0616 0x282c51e877b0e4a 0x90e34487f10ece 0x116c12189bf1261) (w 0x188c053822d111a 0xc2c09286130c3a 0x5b454c83050622 0x26fa121c02f005a))))))) (q (q (q (q (q (q (w 0xd84118424588a2 0x28f43b38245087e 0x247c34483650fe2 0x8b4121882d122e) (w 0x29c2a687250ef6 0xbc309861d0c46 0xc2c18883050b6a 0x5b454c8125061e)) (q (w 0x89a092cb4d005a 0x1f3408787190ee6 0x5b631a87390f9e 0x2dc1ef82f10501) (w 0x1fc45058c011b7a 0x6f2113c02f0d12 0x8b61ef81bd85e2 0xdec22d8d6b0ef1))) (q (q (w 0x15542ec86610d1e 0x89c116896f026e 0x30043f88a3d1caa 0x1a243fb87750c26) (w 0x8b649d802f1296 0x7dc47f843f0a3d 0xa744734231855e 0x6f447f88470487)) (q (w 0x252c263843f1caa 0x355c47f41bd805e 0x1b8c69f80b7003e 0x8c41fb819302ee) (w 0x17bc2f68b0d06fe 0x155452a8bcd0bb2 0x273442a896f026e 0x25f449d86890fee)))) (q (q (q (w 0x30040de8226803f 0xb4116801f005e 0x494600894b12fa 0x263422b401f805e) (w 0x6f615788ff137e 0x7cc2e886a50501 0x32b44df84cb09ca 0x5b410f82af11fe)) (q (w 0x184c20781bd0402 0x1dd451e88550b6a 0x16143f78a770fee 0x2dc0fb89590ace) (w 0x1fc45058c011b7a 0x2ddc273897d0d12 0x5b649d894b179e 0x1784375837d0e21))) (q (q (w 0x34042338095078a 0x17642f7806f06a6 0x31241258020812b 0x132c27280950cca) (w 0x28f442a88ff137e 0x25642b387f70fba 0x139c6de80b703ee 0x1fc4505820116ee)) (q (w 0x1fbc4948bcf0f66 0x6f4157894b0d12 0x282c6de80b702da 0x25f449d86890fe2) (w 0x116a04ac02f1802 0x2dc71989bf131a 0x254122843f1a7e 0xbc4a5893b005a))))) (q (q (q (q (w 0xb7a04ac125003e 0x146c037416d8aaa 0xdfc263843f03ee 0x1fbc42a8661037b) (w 0x27340b689590aaa 0x1fc451e87f70eea 0x6f452a41f38d12 0x15540b6895903e6)) (q (w 0x215404a896f026e 0x1dd43f88a3d0fde 0x24ec34487f7139a 0xbc600894b12fa) (w 0x7e092801f1252 0x136c26a812707fd 0x25617884c114d2 0x2dc35781530509))) (q (q (w 0x1e34597846f09ce 0xbc435b88110f5e 0x136c0cd4125887a 0x1dca09bc5670396) (w 0x80422481538b8a 0x1e3453c8ced08de 0x2044082837d0f5e 0x58c09b86b700ee)) (q (w 0x41621e81e5024a 0x49613f814b137d 0xf6c1ec8c8f02e9 0x32b409286a519c2) (w 0x57a092c4c10ace 0x8cc5238bc70226 0x4140928163055a 0x6fc0b4828d0306)))) (q (q (q (w 0xbc01681870d22 0x14ec6244113803e 0x6a092c5d90d4a 0x53c0e28dad01da) (w 0x203c3aa86a103ca 0x1abc16a8a470d6e 0xdf40708cad024a 0x139c10087af00ee)) (q (w 0x11bc04b80b7165e 0x10f435b88110f1a 0x1a840c1816901de 0x58c67681528037) (w 0x11bc10080970036 0x70c1be87af0f1a 0x1adc07780771022 0x41435083810226))) (q (q (w 0x6fc34881e5005a 0x61c0c1843d051a 0x6e017801f02d2 0x1a4400d835b0291) (w 0x7c0b481870306 0x369c4f3401b805e 0x28f4505876900ef 0x18742aa8b7f0f6e)) (q (w 0x86c0b18bc70292 0xc2c3508bfd177a 0x10f400d83050472 0x1a440c3802d0306) (w 0xbc0b4828d037e 0x1374209401b803e 0xc6412086490732 0x149c0f64097978e)))))) (q (q (q (q (q (w 0x322205bc5670d0a 0x148c05b80ef8c96 0x37205bc01b005a 0x29c45a84105853a) (w 0x452089c61d0bb2 0xb4420f856d1d5e 0x1145de854b03d2 0xec089851f115a)) (q (w 0x2304743404585e2 0x131c21f872b029e 0x279c5e681930346 0x1ad440887af168e) (w 0xa340c3802d008a 0x187400d802f02d2 0x5242aa81bf0d22 0x11c2022c01f016e))) (q (q (w 0x2f3412d827508c2 0x2d1c39587dd13ce 0x204440987af0f1a 0x155430e843f0d6a) (w 0x5240228163098e 0x1a440c381e5016e 0xbc0b4828d037e 0x1da022c01b003e)) (q (w 0x29543db8a3d1416 0x155412c825b0706 0x52430e843f1716 0x131c10d8163012e) (w 0xc3c3508bfd177a 0xc1411c83110616 0xb4146801b008a 0x6fc348818703ca)))) (q (q (q (w 0x6e017801f02d2 0xbc44568645083d 0xe3c1b58068803f 0xa410c80c90cae) (w 0xa0401f827f17ae 0x12846f3802d8b52 0x7ba022c2f10b52 0x11400d40698f02)) (q (w 0x39c6ae85a4808b 0x12840af8181038a 0x1f042d4802d13ba 0x20444078a790e56) (w 0xbc41d08ca70fa2 0x10f40ec81e50b0a 0x8e2016c18302d2 0xb140168305178e))) (q (q (w 0x11434881bf00f2 0x261a016c01b005e 0xbc42d4819f0942 0x27740eb8520808b) (w 0x203c3b387c1017a 0x5a403c82c51656 0x1140ec8691037e 0x147c2738bbd03f2)) (q (w 0x6c017802d115a 0x1c45d3402d85e2 0x17641788969008b 0x20443d7847a80e3) (w 0x2ec41788e6b04fe 0xfbc124880080ef 0x198c3328d731a66 0x1fbc50587dd140e))))) (q (q (q (q (w 0x1dc34487f10fee 0xccc33240779d3a 0x1dc34487f70fba 0x253a03bce9d0bb2) (w 0xe840388077008a 0x6c01785d905e2 0x116178850b005a 0x22b45de82f11c49)) (q (w 0x9fa022c04500e3 0x281c51a407785e2 0x1dc0c989e50f56 0x11412686910292) (w 0xe340c2402d805a 0x2cc43b7810d01c2 0x2acc51583050aea 0x1162c283a1194e))) (q (q (w 0x2774332874303f5 0x33b43e087dd021a 0x204440788130e56 0x30436e835f008a) (w 0x71410a815f0dfa 0x10f40df81e504aa 0xb140b1818302d2 0x3640ec869100f2)) (q (w 0xd7c0864045856e 0x25e51e876910a6 0x34f205bc0790d65 0x25c3ee8b010f0a) (w 0x204440788130f5e 0x58c3fd843d016e 0x5a403c81830292 0x7940ec8691037e)))) (q (q (q (w 0xe840228bb101b2 0x25e1f083f6808b 0x11412682af161d 0xb6016802f0036) (w 0x25c42ab872d037d 0x1764038404580ee 0x300a022c04500ef 0x18421984050b52)) (q (w 0x9fc038832b0432 0x64c4c340b785e2 0xed43e187af13ca 0x367c0b381d70872) (w 0x2f6178802f060a 0x329c40887af0255 0x1e1205ec2f1017a 0xd9c19d842b0ede))) (q (q (w 0x15ec3318a570412 0x1fdc51e87dd139a 0x250c4b386890fe2 0x122c1d0802f017a) (w 0x59c11c40bd9762 0x5f2060c02f060a 0xaf42df85df0e82 0x2d1c3e087dd0eda)) (q (w 0x204440788130716 0x3046538b130246 0x2f40ec81490ff6 0x11424582b70742) (w 0xb405b8e9d1762 0xb4a022c0770036 0x3abc07e823d1a9a 0x322409880f9196a)))))))) (q (q (q (q (q (q (q (w 0x12a420385a90a4e 0x20c40df40778726 0xee424d886e816f 0x3a7402f83fd0606) (w 0x58c0588232817b 0x1dc25480b7017a 0xb600d802d008a 0xaa4473829d1229)) (q (w 0x14bc34840458566 0xb601683df005a 0x8544694077815a 0xacc5248abf1702) (w 0x8541de40ad8c2e 0x6c03b80ad07f6 0xd7c3de4077805a 0x291c5748ba8815b))) (q (q (w 0x1cac0a7826304ca 0x2e043e8881114f2 0x60c350843d0616 0x6fc0b48079058a) (w 0x161403b81e503b2 0xb400d83a1005e 0x2de504868880ef 0x11ac75540c19246)) (q (w 0x176c52487a70666 0x2482060ce9d0182 0x2de74e80c1016e 0x97413182650751) (w 0x2d1c11d8223057a 0x2e0409188111026 0x5a40a486a10616 0x79412681d9037e)))) (q (q (q (w 0x1dc5d88e9d016e 0x66203bc02d005e 0x363a05bc7d30496 0x1e0405b842b0c32) (w 0x2c041af87030e5e 0x98c51e87c11cde 0x1e2c6c287f10fde 0x24a42ed85570d12)) (q (w 0x25dc4a5897d179e 0x9a403b869110aa 0xb400d83a1005e 0x2e0421e84de80ef) (w 0xb140c181630d42 0x30606c816900f2 0x1a444bb8bcf0b29 0xb401780770182))) (q (q (w 0xacc14e88e080ef 0x35b2060c2a9121e 0x2afc6538305185a 0x1cd206cc6171702) (w 0x198c2ef840b02f2 0x2c1c6c980e793ba 0x1ebc3e087dd1602 0x364408880f1026)) (q (w 0x36613486170bb6 0x30406c8c611241 0x17a06cc3a10286 0x20c425480bd0062) (w 0x15f2022c04501b2 0x1f043ee8b0101ce 0x204440788130f5e 0x9a41858b810fa2))))) (q (q (q (q (w 0x6fc0ec824d0742 0x1a84162807902d2 0xb403b80450d22 0x131a05ec02f0036) (w 0x1a8405e8163074a 0x1a440df8079058a 0xbc0168077008a 0xc3c17c402d8036)) (q (w 0x1162da8585008e 0xbe40d0809f0e4d 0xadc456851f09ce 0x164c3bd87c712a6) (w 0x1144b486310aaa 0x282c17885b5011e 0x317c50387f10ece 0x254c34487ef14ee))) (q (q (w 0x11e26a800c808b 0x39044a280450059 0x1164188b4d005e 0x3441a583050829) (w 0x292417882b30502 0x2ff203bc02f134e 0x1dc4568bbd14f6 0xbc6a54077805a)) (q (w 0x1d9c53b80e2813f 0x1fc43f7830d1416 0x372c04786890d6e 0x4dc04780a70ef6) (w 0x187415b85b50742 0x18741fe86250c46 0x27c34487ef140e 0x114016801b00ee)))) (q (q (q (w 0x2ff45de821a808b 0x6aa03bc6b5060a 0x1145a6409f82fe 0x1adc14a8238808b) (w 0x11c205ec1490ace 0xd9c2748c7b0132 0x29c2a6872500d2 0x712034c6250c46)) (q (w 0x27640af40a7854e 0x29a409a80691056 0x79415b83a105e2 0x1e340178169087a) (w 0x203c3b3881114f2 0x2ef405e88130fba 0x52409b85671926 0x60c30981bf0c3a))) (q (q (w 0x1a600d802d008a 0x58c05ec2950465 0x18740a4856700d2 0x6fc016801b0c26) (w 0x7fc1ea4069808a 0x7c35189d90b52 0xec178801b0ace 0x99c0508b08803f)) (q (w 0x157c5c5817f0516 0x2d1c00f814914a2 0x25403b881114f2 0x79415b802d04d2) (w 0x5a40c1843d037e 0x7e034802f008a 0x57a01dc3f10405 0x1de1568233042a)))))) (q (q (q (q (q (w 0x11400f81630036 0x60c21e807a812b 0x15b432d407b82d2 0x64c2ec83b30baa) (w 0xd6417f857f0af6 0x57c01f804b0416 0x7140b1802f055a 0x29441bd81a30542)) (q (w 0x2540a4855514aa 0x1acc40887af168e 0x6fc034801f02c6 0x7e016801b008a) (w 0x184c1548295121d 0x85448240458ace 0xbc15982a911ae 0xacc15480028097))) (q (q (w 0x12c34487ef14ee 0x189431185850742 0x23c00d802d008a 0xa5448340039492) (w 0x6c2b380030552 0x7c05a8613005a 0x2a5c05c4003969a 0x12e43c86a0808b)) (q (w 0x3ac0e981a30521 0x35842ad85590102 0x114395803f0b52 0x1a840a781c50172) (w 0x1d3c0178169087a 0xa542b380bd02c6 0x5242b3804b1022 0x184c30e86230c4a)))) (q (q (q (w 0x6fc00f802d0036 0x2b52025c0030306 0x2040e981d5033e 0xefc604806480d3) (w 0x1a42e885d505fe 0x15544d381490b52 0x114261803f0aa6 0x53c18180b90e56)) (q (w 0x16a433e4065805e 0x92451c40698ace 0x1cf40cc81ab13ca 0x171436f872f0f02) (w 0x1da460c826304ca 0x29442af8049192e 0xe8403481490aaa 0x2d1c3d7880f03ca))) (q (q (w 0x2e0440987dd1022 0x20440328289037e 0x1a8421e804b1702 0x7c00181690306) (w 0xe016801b005e 0xeec1eb83d3073d 0x15540ab83590812 0x25bc28984330c02)) (q (w 0x130c10a803f0cf6 0xacc15488e7122a 0x2f3c34487f107be 0xbc00186911296) (w 0x304001c02d0036 0xe4c63b8c88803f 0xc64291800c8097 0x12a032c1670636))))) (q (q (q (q (w 0x832025c0ef0ace 0x92419f803b0236 0x99413181110066 0xee20884d28067) (w 0xec019811d19ad 0x294413284610092 0x1d9c3ee803394ae 0x204c3d78b470e56)) (q (w 0x240401dc811101e 0x155421f8071157e 0x269c48584c70c3a 0x241441480450062) (w 0xbc48a83030172 0x7c00d848b0742 0x126154802d0006 0x17a034c29d11b9))) (q (q (w 0xa744694095853a 0x1f7453380328143 0x1ebc5a3872b0ece 0x2e04408880f1026) (w 0xe8430e80650142 0x12c03485550916 0x131c12180db087e 0xacc1548049012a)) (q (w 0x6c001802d005e 0x304c55f401f803e 0x18742aa843f029e 0x269c0a484c700e2) (w 0xc0c05c80450062 0x1a44001802d0036 0x7c0178169037e 0x1a8401d8b808063)))) (q (q (q (w 0x58c2638065087e 0x52430e8555020a 0x5a401882890096 0x7c0f28691037e) (w 0xbc01680030916 0x1e1a001c01b0742 0x181c001401b87de 0xb64dd8002803f)) (q (w 0x2a92018c01f0605 0xce36a84d509b6 0x2d4a01dc5571285 0x174436a80550202) (w 0x1162fd86370ace 0x184c21b85af0cdd 0x1260e386bb030e 0x17c52380f706e9))) (q (q (w 0x166c2b484168097 0x10dc335866d1076 0x130436a86a70066 0x3ea019c1b70b46) (w 0x7e001801f1376 0x15621f84ed1b05 0x7c001860707bd 0xc0198030803f)) (q (w 0x13140014033898e 0x47c5d24065803e 0x1a441858557175a 0xc018818304ae) (w 0x7c0178169087e 0x1a41a880dc80d3 0x764018803300ca 0xce00f802d0d42))))))) (q (q (q (q (q (q (w 0xc2c0c1843d1749 0x131c12b81490aba 0x764003860702c6 0x203c3e0822e80cb) (w 0x1aec276826304ca 0x9340f281dd174a 0x10fc0ec855d0616 0xcc0a4800700ca)) (q (w 0xbc0b4802d0d42 0xce00f86910006 0x204460c87950091 0x1b540c1823b087a) (w 0xc2c0a485550bf6 0x181c0b186a104ae 0x58c022802d020a 0x1a440b480330c0e))) (q (q (w 0xbc0018031003e 0x7e11c86b48007 0x1d9c236809919ad 0x33fa016c43f1416) (w 0x4c0554031805e 0x31c46cf82d10642 0xbc43558bbd0422 0x4e00786c90056)) (q (w 0x1cbc3c0842b016d 0x1ecc2ab878b0a36 0x28f46578af506be 0x14043f887ef0c32) (w 0xaa42ab88290d12 0x13b4274839d07f6 0x9c00785d904d2 0x181c364898f0026)))) (q (q (q (w 0xc0158031087e 0x1fc40d682828067 0xfec3c586890326 0x10fc3038033073a) (w 0xc6001802b0062 0xb642a68d5f0b89 0x66401086ff0e5e 0xfb41e583c903be)) (q (w 0x2bac2df85df0bf2 0x1d543e087dd15ea 0x1a243f887f7147a 0x251460d878b134a) (w 0x184c01588351286 0x11b457f8b208067 0x25c42ab827309da 0xac50589ef087e))) (q (q (w 0x9941af80c2808b 0x1e2c6c28af50332 0x2ec420c89328093 0x272a032c57d1892) (w 0x64c010828309da 0x9a4125804900ca 0xac4f78201087e 0x1f743d980450cca)) (q (w 0x1fdc3f78a3d1416 0xcc21f86890fe2 0x37c30982690056 0x263c00980270062) (w 0x176430386c9005e 0x1b241948003001e 0x56c19340278006 0xca2018c5a9007e))))) (q (q (q (q (w 0xc415f40338d92 0x181c364898f0026 0xc626180030066 0x15f407481db0331) (w 0x18540d38b51076a 0xc40a489f30352 0x3c2ec81e504d2 0x1cac3e187b70f2a)) (q (w 0x1a843b482a702be 0x1eac6578187038a 0x263c009814f0fc6 0xb14015843f0d92) (w 0xcc0ec8607037e 0x9c01781690006 0x2cd2007c0270306 0x4e294852b102a))) (q (q (w 0xa007c00f0006 0x3e00780278a4a 0x3c018c2af02e1 0x3c18140338006) (w 0x34c02a8024808b 0x1f8c3ab87c30f12 0x95c21f81e50476 0x9340ec82c5004e)) (q (w 0x37c54e86a10c26 0xcc0b48045015e 0x3c0b8802b005e 0x1c4c2df40038006) (w 0x23bc21e88f0801f 0x9e22789e2804b 0xbe0b4829f1d59 0x131a019c26f0b01)))) (q (q (q (w 0xc47e842d0382 0x21c51f8010808b 0x28745038a770312 0x23dc41287f10fde) (w 0x23c4012800311fa 0x1a243f88a1d008a 0x4ec3f8401191fe 0x461578010808b)) (q (w 0xc0a024c5310d35 0x352c008805599be 0xcc01740118062 0xb14181834d030e) (w 0x10f40b180cf049a 0x15400881690306 0x441a883028023 0x4245d34011819e))) (q (q (w 0x2cf404387470bee 0x28744e68a0714ee 0x1fc43fb87ef1416 0x23c401286890712) (w 0xbe00188fd104a 0xc0a019c0450d11 0x23d40178045812a 0xbe15788ff0022)) (q (w 0x1560938bb900b5 0xca02dc0030649 0xba032c4eb0282 0x2f02017cd4b0062) (w 0x1b9a034ca9902aa 0x2b9c43e80590456 0x14c27a880680b3 0x1c627986f280a7)))))) (q (q (q (q (q (w 0x19fc13780530315 0x319c0b940538006 0x284402983770bee 0x19fc2aa81690316) (w 0x9bc136825b04b2 0x14e0a4800304d6 0x9e42bf84691585 0x25600185550316)) (q (w 0x332c11b85790d35 0x1ff43d58163012a 0x5a42aa87e30e92 0x60a04ac0030316) (w 0x25421e843f098e 0x5240b4816300a6 0x141a008c011005e 0x2874024402f84ae))) (q (q (w 0x1fc40fb84f3147a 0x1a24012836516ee 0x17c1a6835111da 0x23f447c85eb0606) (w 0x9615780030022 0x12600182af1821 0x352c00880250062 0xb1401787e2804b)) (q (w 0x9e468d857a805f 0x200c5d087af0f1a 0x8dc03b89a3053e 0x6fc2f5816902c6) (w 0xc012818b0022 0xac6a981688063 0x28c402680030316 0x1a6440187af0f1a)))) (q (q (q (w 0x15542f581630de2 0x5a401584eb0292 0x8940df80030316 0xc00880250062) (w 0xfcc10284f68023 0x145a012c13f0afa 0x307c29e85691986 0x151a018c5a31076)) (q (w 0x2cac4ba404d849e 0xf441a140538006 0x164c5fb877f0db6 0x99404386e7099e) (w 0x8142be40958cfe 0xf204cc5f70d36 0x32c343403d8c7a 0x2ae2fb85ac8143))) (q (q (w 0x1bbc407817d0851 0xc30440af97ba 0x2de001860e816b 0x255a05ec0030601) (w 0xc49c40c18006 0x32e00189828187 0x25ea067c00312d9 0xc4a440d18006)) (q (w 0x36600188e481a7 0x244a06dc0030315 0xc4ba40df8006 0x39e001885081c7) (w 0x38ea074c0030ff1 0xc64640ef8006 0x3e6001822481ef 0x367207dc0030885))))) (q (q (q (q (w 0xc3ae40fd8006 0x4260018c5a8203 0x2c0a086c0030759 0xc73f41138006) (w 0x46e0018e08822b 0x63a08ec0030585 0xc213411f8006 0x49600185608247)) (q (w 0x1af2093c0031b35 0xc036412b8006 0x236001808c80db 0x83a001c003063d) (w 0x4c626d805509aa 0x16bc01f88950271 0x2d2c35c4137886e 0x2862b680a08273))) (q (q (w 0x173c09c8c990a85 0xf4347800d0142 0xc6c3e5403d8c7a 0xf6008803d0143) (w 0xf1412d86e90d6d 0x174c3958a070ec6 0x1ff4309862f0c62 0x4742ff81e91006)) (q (w 0x36c2738d0d0d3a 0x31a08ec6a10d22 0xfda063c00d072a 0x4a209cc5e71366) (w 0x12443594129886e 0x50e18d8d1c8283 0xc0c022810502c5 0x28e03480a2808b)))) (q (q (q (w 0x23b2082c4b9026d 0xa2400881050146 0x11447888f50606 0x17c08382af11fe) (w 0x33b40888a52826f 0x200c3db830f0622 0x17644d08277054a 0x111408e87bb007a)) (q (w 0xa2401a86a10262 0x12e406d82370d22 0x4140c383850aaa 0x60c18181630022) (w 0xf609b8149008a 0x7642cf81950f6d 0x118c0828187007a 0x1a440f280db0022))) (q (q (w 0x4dc0b180450306 0xf609b816301ba 0x111424987fd1341 0x1a842ae85250306) (w 0xabc1fe81d9049a 0x1fc01c806700b6 0xe6181803d0056 0x1a8201ec3030096)) (q (w 0x1a44708831b17fe 0x190c0fa815f049a 0xab430986370c7e 0x16c01e816301e6) (w 0xe618180390b0a 0x2cb401ec4db008d 0x9ec3668582808b 0x11e0fc81971a1a))))))))) (q (q (q (q (q (q (q (q (w 0x12e0c1810f02bd 0x12202dc73f03c5 0x12601c80f90072 0x37602482af0039) (w 0x7415682cb02bd 0x16a079c0dd0092 0x13bc27883f70dfe 0x7412b800a80b7)) (q (w 0xac0c184450d42 0x6fc0a480f30092 0x126406e80db0072 0x69c0f0401d8092) (w 0x18542ee83b50352 0x7600e83028093 0x23c434483470fdd 0xabc181805f06a2))) (q (q (w 0xd4348405f803a 0xd602f816301b6 0xf9c0eb86ff1109 0x35ec66180e90bae) (w 0xbc2a985590c8e 0x7d40f2872b19da 0x1d4c0c184450b0a 0x8dc25c80470ffa)) (q (w 0x268c401874d0f5e 0x6fc2f5801104ae 0xab40af835101b6 0x1dc01a802b0606) (w 0xe400e805f02c6 0x1002008c05f0d42 0x22c5e38691060a 0x8dc0df83030022)))) (q (q (q (w 0x742c2805f01b6 0x7613480118072 0x67c0ce8d0d0265 0x1f9c34d402f8022) (w 0x4425a8322806b 0x16405680948073 0x9940438091062a 0x1ecc2aa89cd192e)) (q (w 0x1da45038a77008f 0x9942e24059947a 0x1de543883480bf 0x22e48c84e1122d) (w 0x2512048c03311ad 0xdca04ac8490066 0x3adc24480ef0692 0x4425c80d51a16))) (q (q (w 0x440db8296815b 0x190c6f6800c81bb 0x343402e806081d3 0x324078405d8022) (w 0x2f5c1e0838f01d2 0x1684261803f1b16 0x331a074c011086e 0x101405b40f189d6)) (q (w 0x130c01f8b570786 0x4ba05bc011086e 0x2ee429683971b22 0x128c291845f0a4e) (w 0x4422786370ace 0x245c5b2891881e7 0xfdc02f805a820b 0x4202dc4f109de))))) (q (q (q (q (w 0x29ac082405f829a 0x4bc28681d0820b 0x113c71a84a30902 0xb6c045410f8022) (w 0x28f450e869b176e 0x3c434c408b885a 0x44603589be81e3 0x476218863b0ce5)) (q (w 0x92097cc6f0a11 0x252a099ca67181a 0x24c49541378762 0x1dc0198941127a) (w 0x1fc43f78a0b14ee 0x22c54d414b8d12 0x11e0238d36829b 0x9440e681b31911))) (q (q (w 0x117c017827f017a 0x44196813d0946 0x27412881cc817b 0xc8c22f81af033a) (w 0x44196813d096a 0x281c159835682a7 0x4f40aac6890fde 0x21e4469415b8022)) (q (w 0x1a243f78a070566 0xacc0484163853a 0x1a243f88a3d14ce 0xa740b187788123) (w 0x245c1b2815682c7 0x55e00889191c7e 0x2cf40b3c08f0a11 0x155443c815682e3)))) (q (q (q (w 0x1a243f887ef140e 0x24ec5e78ac882af 0x1fbc53b815712b2 0x8a441941578d12) (w 0x23c57787b308f2 0xeac21e8189167a 0x3aac16d8b8118de 0x25bc4988941129e)) (q (w 0x1d5450e8a3d123e 0x282c03b87ef140e 0x55c00e86890fe2 0x58c0ad8107010a) (w 0x31bc0b841578022 0x287446988d911ae 0x281c1598a0b00ee 0x1fc43fb87ef139a))) (q (q (w 0x55c5b587790d12 0x203bc15b02c6 0x35042aa87f7139a 0x4ac344838900d2) (w 0x34c08a80c30182 0x36409e8085053a 0x1dc06780cb0566 0x37a000c0110512)) (q (w 0x4f400840698552 0x1fc409d84c680ef 0xaa43448829120a 0x2e403480770566) (w 0x4409e80b88187 0x1fbc2aa805881bf 0xd8c48287f10fee 0x24044858829120e)))))) (q (q (q (q (q (w 0x30c06f82a90d12 0x5bc000c0011caa 0x2e6c0da8c6c80b3 0x291c7298b1502ca) (w 0x168c06e81b7178e 0x600080590187 0x2a5c0748bb9016d 0x395202cc0110b46)) (q (w 0x402bc0571532 0x15c409789688003 0x281c50e8189062e 0x8205bca3d14ce) (w 0x155403180990f66 0x2dc4b7897d1462 0x282c51e87ef167a 0x1fdc4e687f1143a))) (q (q (w 0x18e00e843d0d12 0x2da023c555008d 0x33a05bca1d180e 0x28f421e80b7008e) (w 0x281c3fb89cd0fe2 0x11e34487ef14ee 0x100c02380630195 0x234080829d0226)) (q (w 0x42a023c0770002 0x444c58d0b024e 0x1fc40f3808a80c7 0x1adc065408b8d12) (w 0x1a243f78a070116 0xe6c73a834f00c6 0xc14729828f0b3a 0x8540db8bc7148e)))) (q (q (q (w 0x402381b506a2 0xacc091400180ae 0x15e53d8bc6808f 0x2c82000c00102a9) (w 0x18e0088d2d00e6 0x1ce54680230065 0x252009c0130001 0x2874000802b020a)) (q (w 0x2045c6890fe2 0x2ae4078408d831a 0xe742f58077016f 0x1a4000802b011a) (w 0xbf434f408d8026 0x385c273835905aa 0x12e46fa8483090a 0x10b41fd80d505d2))) (q (q (w 0x534008801300d2 0x234034800100fe 0x1dc04540e98026 0x4c034808d01d2) (w 0x100c0194013820e 0x205459a81588117 0x155c031408d8a6e 0x1fc2168013077a)) (q (w 0x2dc01540e98002 0xacc06c40018002 0x356206cc013016f 0x20dc2a8870d01de) (w 0x1df41de84e700be 0x1a243f88a1d0caa 0x3a400980b9065a 0x2077c01101b2))))) (q (q (q (q (w 0x3a407787310bd6 0x1522000c0d90026 0x1a342b78d970bfa 0x1b44008401383e2) (w 0x4402a801281b3 0x24c40bd8ca48027 0x2b3c08b80211266 0x4cc0388b210132)) (q (w 0x1f8409f8a3d1762 0x34b434487f1143a 0xc2074c01d085a 0xa4a018c4db0c86) (w 0x168c5e38a47036a 0x21409880e901df 0x3a60088001027a 0x131c082c4d50251))) (q (q (w 0xf643f4410b80b2 0x12ec22b8089007a 0x4410e80550026 0x362401d80248027) (w 0x240c0668d36804b 0xd7c2348577040a 0x14c408b879f06ca 0x742798d2d027e)) (q (w 0x28746c487e1004a 0x34b434487f1147a 0x4009842d027a 0x96074810b0022) (w 0x47c067837b1625 0x32c04280591b16 0x7dc04b403b8022 0x15ec2f284c7022a)))) (q (q (q (w 0x1fbc51e8a071602 0xec08d86890fe2 0x4c06980e3021a 0x9407380cb027a) (w 0x1ca012c0110002 0x4ec67f403b887e 0x1a243f88a3d14ce 0x4f402c8085020e)) (q (w 0xcc4a540558022 0x154012403390aa 0xa74077814a80ab 0x1ce008813d020e) (w 0x4409e8a7d1209 0x224275803a8113 0x1cc34487ef140e 0x4f402a8033020e))) (q (q (w 0xce0088025020e 0x44019808500d1 0xa7407780f68077 0x4409e80d3087e) (w 0x1a243f78a7700d2 0x9601280330076 0x4425b806b1d6d 0xee11f845c8067)) (q (w 0x9601286410001 0x4202ac19d0021 0x74062407385da 0x25e14080108113) (w 0xad2062c2870021 0x35400840cd803a 0x35e06b801081ab 0x42071cd970021))))))) (q (q (q (q (q (q (w 0x3adc00840e99bae 0x3de141801081df 0x42085ce250021 0x874008410d8df2) (w 0x47e32a8010822f 0x4207ec0fd0021 0x740104123952e 0x49e22f80108043)) (q (w 0x42095c6590021 0x262c00840c98192 0x1d603a8010825f 0x42042c0850021) (w 0xba400841319a16 0x4ee0ff80108267 0x4209ec6b10021 0x125c008414b8e1a))) (q (q (w 0x55644c8010829b 0x420abc32d0021 0x154400841598ac6 0x7600e823482b7) (w 0x4c2008c0270021 0x406a83a700e6 0x3561548108804f 0x9408385eb0129)) (q (w 0x1292084c027098e 0x9c098cabb09d6 0x9e084829d098e 0x44a084c0450001) (w 0x2f4401381070116 0x1dc0848499004a 0x9406a408b8002 0x41c032408b8116)))) (q (q (q (w 0x2f44045802b004e 0x252032c02500ee 0x59a045c025020e 0xb9417389cd140e) (w 0x34b43f887f70fde 0x25f442489690d12 0x8204ac065004a 0x2acc17140d582f6)) (q (w 0x10f40c48087810e 0x34c43f78a77140e 0x17c40328d2d1416 0x42634487f1143a) (w 0xb9419a801b0cd1 0x42423f816d0412 0x1f743ba89cd1a62 0x1fc43fb8a3d1416))) (q (q (w 0x40420186891a5a 0x19401380250226 0x6e015809500ee 0x19401283b10201) (w 0x400d849900ee 0x254098801a812b 0x5200dc06500ee 0x219c29f814d028a)) (q (w 0x1f2c73e88630a56 0x56033831d0532 0x45e383190079 0x941ce80658036) (w 0x33fa080c5eb012b 0x3732084c0650066 0x17c40434027804e 0x281c53b81891a62))))) (q (q (q (q (w 0x1fc43f78a0b143a 0x100c344843d1a5a 0x2540848e55004e 0x194019802b0202) (w 0x9c03b808a804f 0x15c00d40658bd6 0x400a8077026e 0xec467f8065004e)) (q (w 0x6e013806500ee 0x494067809f1799 0x46c2b982150fc6 0x153439d806f03ee) (w 0x6240478ab30aea 0x1fdc3f789cd140e 0xec060811501f6 0x34c14480d101ce))) (q (q (w 0xac065802500ee 0x15c00140278036 0x401280150196 0x9e01380038036) (w 0x2f345d381770355 0x6c0128125019e 0x196a013c0270512 0x6dc0508b2d018e)) (q (w 0x1cec00080d9004e 0x14c559808f0aea 0x1fbc26489cd140e 0xcc08a80fb0fee) (w 0xac065803b0182 0xc00d802501a2 0x2001c01b00d2 0x52c138401b8026)))) (q (q (q (w 0x197c2b6815b0532 0x9622780d90d0a 0x2e2013cd0d02a5 0x960018001004a) (w 0x236405180271711 0x2e45b582890566 0x408b80250ef2 0xc023842d0006)) (q (w 0x9403f8730804b 0x962f5842d0006 0x10d2013c0670171 0x2ee4030836f07ae) (w 0xb5404b80d702b2 0x45c0128d0d1a5a 0xce00180470002 0x18a01dc0030171))) (q (q (w 0x9601280331762 0x9400084990075 0x940018090804b 0xc0dc401b8036) (w 0xc00d80468067 0xcc275845c8037 0x1a243f88a1d0fc2 0x6c0128001165a)) (q (w 0x2c8406a8d36808f 0x5e40104053979e 0x2c841de856500af 0x1dfc029857b06be) (w 0x13ac27982e500a2 0x299c3f08033027e 0x1fc451e8a1d0f82 0xec02386891a5a)))))) (q (q (q (q (q (w 0x2ec421680250006 0x94019401b8036 0x134c19e804e804b 0x14424f877f0e52) (w 0x1d9c6a9869907ea 0xb940118a0b143a 0x34e454687f105ce 0x13ac00082b70d12)) (q (w 0x16d40128023887e 0x6c013801b0056 0x2e200dc0030002 0x9600d800319be) (w 0x34b416a813b0171 0x10b400d80030b46 0x4b410b4025804a 0x1a1471a813d0ad2))) (q (q (w 0xfa42de402780d6 0x11e0ab89be8067 0x13e00d80031bce 0x1a1409584fd01c5) (w 0x2c40004027804e 0x25a029c0030172 0xc6c6318075113a 0x45238bc70206)) (q (w 0xc02980b90006 0x13e027842d0036 0x1de2008c0111951 0xe6465586130d6a) (w 0x2cb40a18305001a 0x281c0008a47178e 0x6c00186890fde 0x159c3d0403b8076)))) (q (q (q (w 0x2f1c18d8b2d001a 0x312006c1b70002 0x3473482d50052 0x210c18d8c630152) (w 0x45238bc70206 0x6c43fa400d8006 0x2e2014c56700aa 0x1fc450e803b001a)) (q (w 0xc00d80250d12 0x16d401181b8801b 0xc027800d0056 0x6c0338de68037) (w 0x2dc0018001001a 0x23c31640018006 0x3600080da8007 0x2e7a00dc00103c9))) (q (q (w 0x3434881d9000e 0x1c5ff40238002 0x40068691049a 0x2e5400c8a20804b) (w 0x6c18582db10f2 0x60c2318187001a 0xe200cc001098e 0x1ac25b8019107e)) (q (w 0x1a8401286910292 0x2f405c40198002 0x147402d403b80ee 0x139c53c875502a6) (w 0x98c408880f0bee 0x1adc5ca8a2101ea 0xec0c184451b5a 0xb6c0a485550032))))) (q (q (q (q (w 0x942da86910616 0x6c00680010d42 0x1a842758a208033 0x3400081690d22) (w 0xe1a012c019098e 0xfdc641826504c6 0x17d427a8a790476 0x2e5451088110bee)) (q (w 0x5242aa869110f2 0x34000801b0306 0x640b486a1004a 0x33e469740198002) (w 0xddc2bf4025801a 0x357412f80830042 0x17d43d7872b143a 0x1bdc408880f0bee))) (q (q (w 0xa740e2855514fa 0x40b484eb087e 0x1a4403b84c7001a 0x2e201dc0010292) (w 0x28fc1e3404f8162 0x1cac50e842104c2 0x204440784f1099a 0xec027801880a7)) (q (w 0x11c417584d28077 0x2ac3c68763017e 0x1c042c988030ffa 0x3418884eb087e) (w 0x47c3db404f8036 0x340a9818716fe 0x28fc01a405b8002 0x1ea440783eb143a)))) (q (q (q (w 0x16c11c801f0cea 0x12dc0ec824d000e 0x5242aa86910026 0x118c01d81830032) (w 0xd6000800d0036 0x1c5b98105030d 0xec0c181690d22 0x6401a8013049a)) (q (w 0xf202dc0010292 0x281c5ee4063843e 0x40ec8a3f0ffa 0x13d422c4065801a) (w 0x1a6006801b09e6 0x1e343e28033165d 0x1a43f08803100a 0x7642aa877b00ca))) (q (q (w 0x5a421e8389049a 0x164a019c001001a 0x1bf41c4803300c6 0x5a421e805b02be) (w 0x6400980070306 0x524348803b006a 0x1bf42c940338002 0x57c0c180ab006b)) (q (w 0x16e000800d0036 0x57c0c184450069 0x24c0c340358002 0x29e450384410072) (w 0x40c188030ffa 0x13bc22c803480c7 0xd6006801b09e2 0x1a6434e82e700b5)))))))) (q (q (q (q (q (w 0x11143178631006a 0x340318a3f0306 0x36405c40358002 0x2d1c5bf81870072) (w 0x343401a86b31022 0x60c348811700ee 0x1d1405740358002 0x203c50e8a3f0086)) (q (w 0x764126800717ba 0xadc0a48555006a 0xec34880330032 0x1e000800d0036) (w 0x91c04b86f5066d 0x474064881702d6 0x2ee42e48a7d1b4a 0x8e403e8465068a))) (q (q (w 0xfc09184c3038a 0x6404281291b16 0x27040c385af0046 0x524003816909d6) (w 0xec0c186910066 0x13a01ac00d0002 0xf3c35b8ccf0bee 0x1dfc0168071101e)) (q (w 0x140c25884cf0e52 0x18c401a815f0dfa 0x5242aa86130c5e 0x16d42228019056e) (w 0x1c0b484eb0046 0xec0c186910066 0xcba016c001001a 0x4840a8807b010a)))) (q (q (q (w 0x335c08c80a5059a 0x8ec3b38def0e52 0x17642fa849f14f2 0xb941738811101e) (w 0x6ec359814105aa 0xadc2aa85af005a 0x27040c384370032 0x5a427580230292)) (q (w 0xec0c186910066 0x3400d8001000e 0x3ba00cc525000f 0x4cc16d869f09ce) (w 0x190417786a10ffa 0x7642ae824d0582 0x60c222814900fe 0x34003802b0032))) (q (q (w 0xb0400340238002 0xb401180b8805b 0x13ac0c680b28047 0x1fc126802302d2) (w 0x1c01580190292 0x30a003c00d0002 0x29c00cc00702de 0x8e000807702be)) (q (w 0x9e0358111004d 0x44342850d1b71 0x1a008c44f021e 0x1a011c023004e) (w 0x3cc008402781ba 0xb601380070046 0x60c523861f178d 0x1c3488023005a))))) (q (q (q (w 0x37c16080df0002 0x53c68983308047 0x34016c2c50d42 0xc00f40338002) (w 0x32001c0010d22 0x16400340358dee 0xfe66f80068077 0x201438e8a3f093d)) (q (w 0x13d44e2809b0112 0x138465b80710b02 0x76412682c502ba 0xa7c21e8107007e) (w 0x8c0b4803b030e 0x3400d84c70306 0x13401e403f8002 0xf600386370b46))) (w 0x1a8401e85d91729 0x3401586910026 0x138002 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,1752110278815170667),(2,1842008533760098308),(3,1974502),(4,1787965339641208836),(5,4612194981815633010738),(6,124),(7,33249445018061265269309482),(8,8634116676221788553307),(9,16175161434),(10,1148520721598849115),(12,139654151487671),(13,5),(14,484619581796976970834080407858218652680196),(15,14094456486683531477102),(16,342297763419275292),(17,1974485),(18,59380205125691),(19,16174882999),(20,129208119943331),(21,2089050),(22,8633913996090708787282),(23,118761551339676),(24,4888632709277018648992328713691226),(25,128655344189522),(26,69826236874807),(27,33069976080143050255253520412621774968399576973342),(28,120960574890146),(29,16174882969),(31,132503433322586),(32,13423018121),(34,12550856794),(35,129208120156343),(36,60154828649755597062304746042462494764),(37,12618536800308528111647),(40,1842014031989407748),(41,7768472395550792772855097677242372),(42,1351843),(43,342297763821953052),(46,959377233092509849),(47,15168348343),(48,13691617436),(51,140203437547703),(54,1053908290884829226),(57,12685107373),(58,117111008805013),(59,1745049),(60,1080992561953177711),(63,17114734827),(64,16107577515),(68,1243008891927830546),(70,17114521783),(76,1711563579859943469),(78,959382182841122972),(86,990909029433163929),(88,14429937847),(90,16108069098),(92,1491096),(102,171531867439128),(110,132506654941367),(111,1745078),(114,15975290243231277899801),(116,117110606168221),(117,297131906443057227474093228055),(120,14020480361403232649307),(123,1343636),(124,139654084739192),(126,121510330581145),(129,117660026429592),(133,1540269),(134,1532077),(147,118761551708317),(151,14295531673),(156,960756323050486436711566114820),(163,131957033582792),(164,15436021862),(167,102266796179507),(170,117110606168217),(171,14295916727),(175,10201530392),(176,441402797100253206),(180,14228062292),(183,9372031483962671448247),(193,14362280022),(195,13422755912),(210,140203505025255),(223,16107110512),(224,1711436585126027349),(226,12214796342),(228,4686036004055382925374),(236,15704457322),(245,9408767322481753350302),(253,1342104578082299938),(259,8560329699377060315302),(260,13578415989046484197455),(265,127554960015496),(272,17114259631),(273,1914091971288031279),(284,139650191523903),(288,927846539149631608),(294,15704457325),(297,1080991465596043400),(335,116561655300165),(348,948299853193923863182257569851),(354,15704457315),(356,36270652577777240387076114),(379,126039298403474342845046869),(436,10201530423),(471,71334740848004541286244489),(483,264946674236677399775751061508),(498,1053955576127045723),(505,195719647174733),(507,1747438439814627332),(524,140203236335799),(529,127558852665507),(554,4612194979067458134084),(555,14161297498),(563,1783467236833591300),(569,1823999633479925764),(601,1022658461473636684649176801284),(605,14832468058),(611,1761370),(639,8892371093253319483550),(653,1022656044101626319253721800708),(670,130857454854307),(672,4612172461069321281586),(678,213860246470686),(712,8338770589565932830883),(722,56826565841011078619315151099922628612),(751,1657386792662163501),(787,225330175238654026754770034692),(800,17114734779),(826,4686036005156035461182),(840,17046683768),(848,12483231802),(879,1823994135250616324),(886,4612194985665668808784),(888,563012082405703748),(891,572025879401300023),(909,3252501),(917,231453774987314),(937,3383611),(941,563009331009085466),(945,3383643),(955,4036588706510639401915147547395314026906009604),(966,3449173),(983,3449189),(992,3416427),(994,3481963),(1000,572019282264277054),(1006,3481969),(1008,208922913775708),(1009,227055728476210),(1039,129208120172757),(1045,1540278907021025305),(1065,195720318378052),(1228,4612194975768520573001),(1247,15772475602),(1262,1630365194897940522),(1266,195720318345252),(1270,1540278906819895321),(1272,1540287703248683087),(1283,3383679),(1294,3416445),(1311,25502392365),(1315,15503646870),(1321,196819494158374),(1333,208915598811195),(1339,3383639),(1340,3449175),(1342,25636626487),(1345,563012082740985903),(1349,572017631923200022),(1376,195721459228708),(1379,208915598762076),(1387,1071983720075436230),(1420,486442641329111076),(1421,210563725279268),(1426,1531274456680013844),(1443,3449191),(1453,38387564232380472663433271),(1459,4612172461069388365874),(1482,69827377856571),(1507,15503704247),(1525,9371792768990950310058),(1530,1896066026765459524),(1564,14093884491596361588791),(1591,208915598368813),(1623,1603343596932210761),(1639,4612172457770786373706),(1647,132506923622583),(1668,31133455808773400576704534),(1670,14832804012),(1687,208915598770235),(1710,1878054926387961875),(1751,4685882870121233834009),(1844,1711499815500619836),(1881,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e346ae808908dd 0x1c6c0018811101e 0x5a421e846707ee 0xf6000801b038a) (w 0x98400187170111 0x1e343958a0708de 0xf451f88030ffa 0xb1401a84f309ea)) (q (w 0x10f434881d9049a 0x400681c502d2 0xec14f803f0026 0x8c08384c70306) (w 0x902001c0010056 0x2f1c0b780ff09fe 0xac0008007148e 0xc2009c0030172))) (q (q (w 0x81c02082130976 0x168c06e81b70032 0xc009802b000e 0x932001c0030172) (w 0x4e000800719be 0x13ac34c8bf51005 0x4c013829f02d2 0x3400080230006)) (q (w 0x29f417b880e8027 0x18dc000800d02d2 0x8c001824d0ace 0x1c0098691038a) (w 0xc27586f70002 0x1a440e2802302d2 0x1e00680010026 0x1c03f86410059)))) (q (q (q (w 0x5a4001843f0026 0xe00680010046 0x1e0018001037d 0xd7c28d87510199) (w 0x3c40b480250ffa 0x41c00a80770d42 0x5242aa85eb0512 0xac0468183088a)) (q (w 0x4003801b01f2 0xb22009c003001a 0xce45a387dd0412 0x9941318a8301ca) (w 0x1d440188051012 0x1a645b382d50d42 0x139c085810d01ee 0x49c01c809d005e))) (q (q (w 0x15542f584b502ae 0xac0c184450292 0x234009810302be 0x34000800701f2) (w 0x2ec16440198006 0x2c9441589f102f6 0x1e3453c822313ca 0x200c402835f0f5e)) (q (w 0x13ac2a086990de2 0x4c0af801902d2 0x17ac0468183088a 0x3e401581490aaa) (w 0xc00680070002 0xc7469786a08027 0x3843db8299143a 0x11141c28d0914a6))))) (q (q (q (q (w 0x94c0d185250306 0x15542f580770082 0x51c0c3802b0292 0x407c82210026) (w 0x66001800d000e 0x1c0b4829f08a9 0x2b2011c001001a 0x56015801501fa)) (q (w 0xac00980190045 0x40a480f90aaa 0x5e431340138006 0x1d4c4f282090576) (w 0x2a0c3d78b470fba 0x2c40188050ffa 0x29ac16d83070eb6 0x7140a486a1029e))) (q (q (w 0x3e401585eb0026 0x400680070036 0x4c06f400b8006 0x13ac21f84d28033) (w 0x177c0244027801a 0x82401383cf0c2a 0x1f143b187450efe 0x1b7c0028b470fba)) (q (w 0xd9c40188050ffa 0x1a64130825f06be 0x5a427585410de2 0xac00582b70032) (w 0x52407c85eb0aaa 0x340038013038a 0x16001801b0002 0x17ac006400b8b0a)))) (q (q (q (w 0x1a845ca8013800e 0xb6075848e8033 0x400680190d21 0xa422b89be8033) (w 0x61a014c0050032 0x7240b4402f9332 0x4c5e38047060a 0xc6002800d0002)) (q (w 0x1dc0af82391b5d 0xc40e2881f0306 0x1400086910052 0xc453e81c4806b) (w 0x5a40e087fd140e 0x1a440148013006a 0xda2014c00d0002 0x159c02f81c500ee))) (q (q (w 0x692018c001000a 0xbc00280290b52 0xc40b4843f09d6 0x1c00080290056) (w 0x40ec4029801a 0x11400c402f8052 0x2c454581828063 0x38400c869100f2)) (q (w 0x140008031148e 0x2d6a00cc0030052 0x1443bf83cd0816 0xfac7348c6f05c2) (w 0x19d43e88a1d0682 0x30e4189880f0572 0x640e2869100f2 0x40178003058a)))))) (q (q (q (q (q (w 0x3400d8013000e 0x5e458d40318052 0x2fac3a2821f03c2 0xb5417381d708e6) (w 0x1f0451f8e6913ba 0x1f4440783eb143a 0x1a8411c801f0cea 0x1a4403c82c50062)) (q (w 0xbc00980070032 0xa4001800d0036 0x14c3e840318002 0xb1411c801f0cea) (w 0x640e2869100f2 0x3400d802f0062 0xa40008013000e 0x7e01580198006))) (q (q (w 0x2b5a015c5250031 0x15340a881eb0722 0xb9401c81390ad6 0x1a8427384f105aa) (w 0x184c5358ac71cd2 0x64002861b0c32 0x6c006801f005e 0x1c00180010052)) (q (w 0x111420c80328063 0x400f802b0306 0xd60148019000a 0xf1c3bb83f3199d) (w 0x7c4298445058a 0xbc00d800d0026 0xee0148001000e 0x2e40aa807300b9)))) (q (q (q (w 0x640148067026a 0xe42d4853c807b 0xf401d81f91a1a 0xadc03381c504c2) (w 0x2b040c9817b006a 0x20143d7872b0f8a 0x60c22280311006 0x1430982c50056)) (q (w 0x3401480190002 0x12018c01f005e 0x46014801f0022 0x214c1ae800902c1) (w 0x7c0c18187058a 0x4009802f0036 0xdf4004403b8052 0x1eac53b87e3092a))) (q (q (w 0x7142a680ed0076 0xb9403383f708ce 0x39a435084f109de 0x18641628a6b158e) (w 0x60c22281870c36 0x7c00d80310022 0x3401480190002 0x26003802f0006)) (q (w 0x994097804b0591 0x7c30d86190d42 0xee003802f0002 0xec033802d0389) (w 0x214c0c9817b06ba 0x1ebc53c872b1582 0x60c22280091006 0xb1401881870022))))) (q (q (q (q (w 0x400f861b0c32 0x4c01780290032 0x53a004c007001a 0x6400280010832) (w 0x3ac2d280268023 0x4403381c504c2 0x15040bd802b0306 0x29e421f861b0c32)) (q (w 0x32bc0c387fd0ec6 0x1f8440187af1582 0xb1427586f106be 0x6c005800902d2) (w 0xa400c8001003e 0xbc0038013001a 0xebc07480608013 0x20403681cf05aa))) (q (q (w 0x16642c883e503ae 0x6c402a84230322 0xe400b856b0b52 0xd400480b509ce) (w 0x7c00180290002 0x177c00e4003800a 0x1ff43d787dd0ec6 0xc3f08803100a)) (q (w 0xe8400482c504be 0xd403381c508c6 0x1c00d8013003e 0x4014800d005e) (w 0x13bc02b40038032 0x2d9c58c81fd09e2 0x241628003001e 0xbc0158183088a)))) (q (q (q (w 0x4009801f001a 0x12cc3a140038052 0xadc03381fb038a 0x3acc4ee8179006a) (w 0x1ebc3ee87c51582 0x1bc440188050ffa 0xc0b484eb0fc2 0x60c2228009058a)) (q (w 0x64000801b0056 0x3401780070052 0xc1401b4003803e 0x77c3e2875301ca) (w 0x20241ae8bc703b6 0x57c03688050ffa 0x5416d8a6b004a 0xac0c381830012))) (q (q (w 0x1a8400182c50046 0xbc000801f0052 0x1c0068013000a 0x60c22280330032) (w 0xa4000801f0056 0x111453b89ec800b 0x84560400b803e 0x2c3d587fd0132)) (q (w 0x60c12f807702be 0xc16280230056 0x13c40028067038a 0x4017800d09de) (w 0x1600c8029003e 0x3c58c81fd00ad 0xb1427884ef000a 0xac0c184450012))))))) (q (q (w 0x7c0068013005e 0x1232002c0290002 0x1bc440183a314f2 0x61c00287e10dda) (w 0xac0c184450006 0x1c00f82c50012 0xa4000800d0026 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h84 h89 h111 h112 h114 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u20 := (R u84 Z951 84)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476097 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u70 Z1947 70),Z2787⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3968,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2164 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,(R Z1531 u96 96),(R u112 Z2359 112),Z3373⟩,⟨⟨(R u1 Z809 1),Z4166,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1751,(R (R u50 Z2566 50) u58 58),Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3902,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),(R u111 (R u71 Z2002 71) 111),Z2813⟩,⟨⟨(R u1 Z382 1),Z3986,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 (R u28 Z1376 28) 32),(R Z2220 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4085,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1576,(R u112 (R u111 Z2412 111) 112),Z3425⟩,⟨(R Z896 u114 114),Z1799,Z2679,Z3739⟩⟩,⟨⟨⟨Z189,Z3927,Z189,Z189⟩,(R u71 Z1155 71),(R u57 Z2072 57),Z2838⟩,⟨⟨Z437,Z4008,Z437,Z437⟩,(R Z1454 u61 61),(R u112 Z2266 112),(R u111 Z3257 111)⟩,⟨⟨(R u70 Z661 70),Z4117,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1658 1),(R u112 (R u111 Z2464 111) 112),Z3519⟩,⟨Z950,Z1850,(R Z2725 u61 61),Z3803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1232 57),Z2112,Z2862⟩,⟨⟨Z474,Z4028,Z474,Z474⟩,Z1491,(R u111 Z2315 111),Z3320⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1704,(R u57 Z2503 57),Z3619⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R u50 Z2758 50),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),Z1952,(R Z2800 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3972,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u28 Z535 28),Z4068,(R u28 Z535 28),(R u28 Z535 28)⟩,(R u32 Z1537 32),Z2363,Z3380⟩,⟨(R u65 Z828 65),Z1763,(R (R Z2616 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3909,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1126 7),Z2023,Z2819⟩,⟨⟨(R u65 Z396 65),Z3992,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u28 Z1382 28) 32),(R u112 Z2254 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,(R Z1582 u96 96),(R u112 (R u111 Z2416 111) 112),Z3446⟩,⟨Z916,(R (R Z1824 u44 44) u52 52),(R u84 Z2683 84),Z3763⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3931,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u32 Z1172 32),(R u57 Z2080 57),Z2844⟩,⟨⟨Z450,Z4012,Z450,Z450⟩,Z1468,Z2273,(R u112 Z3293 112)⟩,⟨⟨(R u70 Z673 70),Z4121,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u65 Z1675 65),(R u112 (R u111 Z2471 111) 112),Z3563⟩,⟨(R u84 Z993 84),Z1866,Z2736,Z3813⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3950,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,Z2135,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z487,Z4048,Z487,Z487⟩,Z1499,Z2334,Z3327⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z4154,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1715,(R u121 Z2528 121),Z3627⟩,⟨Z1039,(R u6 Z1912 6),Z2762,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R u7 Z1971 7),(R Z2805 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3976,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1348 u59 59),(R (R Z2194 u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z575,Z4074,Z575,Z575⟩,(R u32 Z1544 32),(R u112 Z2368 112),Z3386⟩,⟨(R Z840 u89 89),Z1778,Z2624,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),Z2043,Z2824⟩,⟨⟨(R u65 Z409 65),Z3996,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u28 Z1391 28),Z2258,Z3211⟩,⟨⟨(R Z628 u69 69),Z4107,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1589 32),(R u111 Z2421 111),Z3491⟩,⟨(R u84 Z928 84),Z1832,(R u84 Z2693 84),Z3780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u84 Z1202 84),(R u121 Z2096 121),Z2849⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,(R (R Z1479 u89 89) u125 125),Z2294,Z3301⟩,⟨⟨Z686,Z4127,Z686,Z686⟩,(R u65 Z1682 65),(R u112 Z2487 112),Z3581⟩,⟨(R (R u84 Z1001 84) u92 92),(R Z1876 u5 5),(R Z2748 u125 125),Z3823⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3956,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1274,(R Z2142 u58 58),Z2907⟩,⟨⟨Z501,Z4053,Z501,Z501⟩,Z1514,Z2339,Z3335⟩,⟨⟨(R u112 Z772 112),Z4158,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1730,(R Z2537 u114 114),Z3651⟩,⟨Z1048,(R u6 Z1921 6),Z2767,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1102 70),(R u111 (R u71 Z1993 71) 111),Z2809⟩,⟨⟨(R u1 Z373 1),Z3980,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2198,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,Z4079,Z580,Z580⟩,Z1571,Z2374,Z3413⟩,⟨(R Z866 u20 20),Z1789,(R Z2644 u123 123),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),Z2060,Z2834⟩,⟨⟨Z424,Z4004,Z424,Z424⟩,Z1433,(R u112 Z2262 112),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4111,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1640,(R u111 Z2427 111),Z3500⟩,⟨Z935,Z1846,Z2706,Z3787⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3939,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1225 57),(R u121 Z2104 121),Z2855⟩,⟨⟨Z468,Z4022,Z468,Z468⟩,(R u32 Z1484 32),(R (R Z2302 u47 47) u61 61),(R Z3312 u96 96)⟩,⟨⟨(R u71 Z714 71),Z4131,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1693,(R u57 (R u50 Z2496 50) 57),Z3595⟩,⟨Z1006,Z1886,Z2753,Z3827⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3960,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u28 Z1283 28),Z2152,Z2911⟩,⟨⟨Z507,Z4059,Z507,Z507⟩,Z1526,(R Z2353 u48 48),Z3351⟩,⟨⟨(R u1 Z798 1),Z4162,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1745 u114 114),(R u50 Z2560 50),Z3661⟩,⟨Z1057,(R u70 Z1938 70),Z2777,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),(R u70 Z1949 70),Z2788⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2166 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,(R Z1533 u96 96),Z2360,Z3375⟩,⟨⟨(R u1 Z811 1),Z4167,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1752,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3690⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u71 Z2003 71),Z2814⟩,⟨⟨(R u1 Z383 1),Z3987,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u28 Z1378 28),(R u112 Z2250 112),Z3198⟩,⟨⟨(R Z602 u5 5),Z4086,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1578,(R u112 (R u111 Z2413 111) 112),Z3427⟩,⟨Z898,Z1800,(R u84 Z2680 84),Z3746⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3928,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1156 71),(R u57 Z2074 57),Z2839⟩,⟨⟨Z440,Z4009,Z440,Z440⟩,Z1456,(R u112 Z2267 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4118,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1661,(R u112 (R u111 Z2466 111) 112),Z3521⟩,⟨(R u84 Z981 84),Z1851,Z2727,Z3805⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1234 57),Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z478,Z4029,Z478,Z478⟩,(R u32 Z1494 32),(R u111 Z2317 111),Z3321⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z4138,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,(R u50 Z1705 50),(R u57 Z2505 57),Z3620⟩,⟨(R Z1027 u5 5),(R Z1902 u69 69),(R u50 Z2759 50),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),(R u7 Z1962 7),(R Z2801 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3973,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 Z1324 28),Z2170,Z3095⟩,⟨⟨Z557,Z4071,Z557,Z557⟩,(R u32 Z1538 32),Z2365,Z3382⟩,⟨(R u65 Z830 65),Z1768,(R (R Z2618 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3910,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1127 7),(R Z2033 u48 48),Z2820⟩,⟨⟨(R u65 Z399 65),Z3993,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 Z1385 28),(R u112 Z2255 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,(R Z1583 u96 96),(R u112 (R u111 Z2418 111) 112),Z3467⟩,⟨(R Z919 u20 20),(R (R Z1825 u44 44) u52 52),Z2690,Z3775⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3932,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1178 32),(R u57 Z2081 57),Z2845⟩,⟨⟨Z451,Z4013,Z451,Z451⟩,(R (R Z1476 u89 89) u125 125),Z2276,Z3295⟩,⟨⟨(R u70 Z676 70),Z4122,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1676 65),(R u112 Z2473 112),Z3564⟩,⟨(R (R u84 Z998 84) u92 92),Z1869,Z2739,Z3816⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3951,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u28 Z1270 28),(R (R Z2138 u44 44) u58 58),Z2888⟩,⟨⟨Z490,Z4049,Z490,Z490⟩,Z1500,Z2335,Z3328⟩,⟨⟨Z739,Z4155,Z739,Z739⟩,Z1720,(R u121 Z2529 121),Z3639⟩,⟨Z1041,(R u6 Z1914 6),(R u50 Z2764 50),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u7 Z1974 7),Z2806⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1365,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z577 u92 92),Z4075,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1547,(R u112 Z2369 112),Z3388⟩,⟨Z845,Z1780,Z2639,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R u112 Z2048 112),Z2829⟩,⟨⟨(R u65 Z412 65),Z3997,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 (R u28 Z1394 28) 32),Z2259,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R Z630 u69 69),Z4108,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 (R u28 Z1592 28) 32),(R u111 Z2422 111),Z3495⟩,⟨(R u84 Z929 84),Z1837,(R Z2694 u114 114),Z3782⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3936,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1213 u96 96),(R u121 Z2098 121),Z2850⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2297 u47 47) u61 61),(R u112 Z3302 112)⟩,⟨⟨(R u7 Z700 7),Z4128,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1684 65),Z2488,Z3589⟩,⟨(R (R u84 Z1002 84) u92 92),Z1881,(R Z2750 u125 125),Z3824⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3957,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1275,(R (R Z2143 u44 44) u58 58),Z2908⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,Z1516,Z2346,Z3337⟩,⟨⟨(R u112 Z778 112),Z4159,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1742 u114 114),(R u50 Z2547 50),Z3652⟩,⟨(R Z1051 u69 69),(R u6 Z1923 6),Z2768,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3899,Z35,Z35⟩,(R u70 Z1103 70),(R u71 Z1997 71),Z2810⟩,⟨⟨(R u1 Z376 1),Z3983,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u111 Z2207 111),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z4080,Z590,Z590⟩,Z1572,(R u112 (R u111 Z2409 111) 112),Z3415⟩,⟨(R u84 Z872 84),Z1794,(R Z2645 u123 123),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),Z2064,Z2835⟩,⟨⟨Z425,Z4005,Z425,Z425⟩,(R Z1450 u61 61),Z2263,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4112,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1644 1),(R u111 Z2434 111),Z3501⟩,⟨Z937,Z1847,Z2707,Z3789⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3940,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),(R u121 Z2106 121),Z2856⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,(R u32 Z1485 32),(R u111 Z2304 111),Z3317⟩,⟨⟨(R u71 Z720 71),Z4134,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1695,(R u57 (R u50 Z2497 50) 57),Z3596⟩,⟨Z1013,Z1892,(R u50 Z2754 50),Z3828⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3961,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1294 u58 58),Z2156,(R u57 Z2926 57)⟩,⟨⟨Z510,Z4060,Z510,Z510⟩,(R Z1528 u96 96),(R u112 Z2356 112),Z3352⟩,⟨⟨(R u1 Z800 1),Z4163,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1746,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3663⟩,⟨(R u6 Z1060 6),(R u70 Z1940 70),Z2781,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R u70 Z1950 70),Z2793⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3970,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R Z2167 u122 122),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,Z1534,Z2361,Z3376⟩,⟨(R u65 Z821 65),Z1754,Z2594,Z3691⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3907,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1122 7),(R u111 (R u71 Z2004 71) 111),Z2815⟩,⟨⟨(R u1 Z385 1),Z3988,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u28 Z1379 28),Z2252,Z3199⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,Z1579,(R u112 (R u111 Z2414 111) 112),Z3443⟩,⟨Z911,(R (R Z1820 u44 44) u52 52),Z2681,Z3749⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3929,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1158,(R u57 Z2076 57),Z2841⟩,⟨⟨Z442,Z4010,Z442,Z442⟩,Z1457,(R u112 Z2268 112),Z3291⟩,⟨⟨(R u70 Z667 70),Z4119,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1670 65),(R u112 (R u111 Z2467 111) 112),Z3524⟩,⟨(R u84 Z987 84),Z1852,Z2732,Z3806⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3947,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1235 57),Z2122,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z481,Z4030,Z481,Z481⟩,(R u32 Z1496 32),(R Z2327 u125 125),Z3323⟩,⟨⟨(R u71 Z729 71),Z4139,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u50 Z1707 50),(R u57 Z2506 57),Z3621⟩,⟨Z1034,(R Z1904 u69 69),(R u50 Z2760 50),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u7 Z1965 7),(R Z2802 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3974,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1330 28),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z562,Z4072,Z562,Z562⟩,(R u32 Z1541 32),(R u112 Z2366 112),Z3384⟩,⟨(R u65 Z834 65),Z1769,Z2621,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),(R Z2035 u48 48),Z2821⟩,⟨⟨(R u65 Z403 65),Z3994,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 (R u28 Z1387 28) 32),(R u112 Z2256 112),(R Z3208 u125 125)⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,(R Z1584 u96 96),(R u111 Z2419 111),Z3469⟩,⟨(R u84 Z925 84),Z1828,(R u84 Z2691 84),Z3776⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3933,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1193,(R u57 Z2083 57),Z2846⟩,⟨⟨Z454,Z4014,Z454,Z454⟩,(R (R Z1477 u89 89) u125 125),Z2281,(R u112 Z3296 112)⟩,⟨⟨(R u70 Z677 70),Z4123,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1679 65),(R u112 Z2477 112),Z3566⟩,⟨(R (R u84 Z999 84) u92 92),(R Z1874 u5 5),Z2745,Z3818⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3952,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1271 28),(R (R Z2140 u44 44) u58 58),Z2901⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,Z1512,Z2336,Z3331⟩,⟨⟨(R u32 Z745 32),Z4156,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1721,(R u121 Z2531 121),Z3644⟩,⟨Z1043,(R u6 Z1918 6),(R u50 Z2765 50),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R u7 Z1977 7),Z2807⟩,⟨⟨Z368,Z3978,Z368,Z368⟩,(R (R Z1369 u89 89) u92 92),(R (R Z2196 u47 47) u59 59),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z578 u92 92),Z4076,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1549,(R u112 Z2371 112),Z3390⟩,⟨(R u50 Z854 50),Z1784,(R Z2641 u123 123),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3917,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),(R u112 Z2051 112),Z2832⟩,⟨⟨(R Z417 u89 89),Z3998,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u28 (R Z1399 u20 20) 28),(R u112 Z2260 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z633,Z4109,Z633,Z633⟩,(R u32 (R u28 Z1598 28) 32),(R u111 Z2424 111),Z3496⟩,⟨(R u84 Z931 84),Z1839,Z2700,Z3784⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3937,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1220 57),(R u121 Z2100 121),Z2853⟩,⟨⟨Z463,Z4020,Z463,Z463⟩,Z1481,(R (R Z2299 u47 47) u61 61),(R u112 Z3304 112)⟩,⟨⟨(R u7 Z703 7),Z4129,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1685 65),(R u57 (R u50 Z2490 50) 57),Z3591⟩,⟨(R (R u84 Z1003 84) u92 92),Z1883,(R Z2751 u125 125),Z3825⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3958,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1277,Z2145,Z2909⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,Z1517,Z2348,Z3339⟩,⟨⟨(R Z786 u96 96),Z4160,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1743 u114 114),(R u50 Z2548 50),Z3656⟩,⟨(R Z1053 u69 69),(R u6 Z1924 6),(R u50 Z2770 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3900,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,(R u111 (R u71 Z1999 71) 111),Z2811⟩,⟨⟨(R u1 Z377 1),Z3984,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1373 u92 92) u123 123),(R u111 Z2209 111),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z596,Z4081,Z596,Z596⟩,Z1573,(R u112 (R u111 Z2410 111) 112),Z3417⟩,⟨(R u84 Z873 84),Z1795,(R Z2646 u123 123),Z3733⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3921,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1152 71),(R u57 Z2067 57),Z2836⟩,⟨⟨Z431,Z4006,Z431,Z431⟩,(R Z1451 u61 61),Z2264,(R u111 Z3245 111)⟩,⟨⟨(R u6 Z651 6),Z4113,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1647 1),(R u112 (R u111 Z2462 111) 112),Z3505⟩,⟨Z939,Z1848,(R Z2721 u61 61),Z3791⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3941,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1229 57),(R u121 Z2107 121),Z2857⟩,⟨⟨Z472,Z4026,Z472,Z472⟩,Z1488,(R u111 Z2306 111),Z3318⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z4135,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,(R u50 Z1696 50),(R u57 Z2499 57),Z3613⟩,⟨Z1019,Z1895,Z2755,Z3829⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3962,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1312,Z2158,(R u57 Z2927 57)⟩,⟨⟨Z516,Z4061,Z516,Z516⟩,(R Z1529 u96 96),(R u112 Z2357 112),Z3353⟩,⟨⟨(R u1 Z804 1),Z4164,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1748,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3665⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),Z2782,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),(R u70 Z1951 70),Z2794⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3971,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1321 u92 92) u122 122),(R Z2168 u122 122),Z3052⟩,⟨⟨Z527,Z4067,Z527,Z527⟩,(R u32 Z1535 32),Z2362,Z3378⟩,⟨(R u65 Z824 65),Z1760,(R (R Z2615 u52 52) u59 59),Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1124 7),Z2011,Z2817⟩,⟨⟨(R u1 Z386 1),Z3991,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 (R u28 Z1381 28) 32),Z2253,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z616,Z4088,Z616,Z616⟩,(R Z1581 u96 96),(R u112 (R u111 Z2415 111) 112),Z3445⟩,⟨Z913,(R (R Z1823 u44 44) u52 52),(R u84 Z2682 84),Z3756⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3930,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,(R u57 Z2078 57),Z2843⟩,⟨⟨Z443,Z4011,Z443,Z443⟩,Z1462,Z2269,Z3292⟩,⟨⟨(R u70 Z668 70),Z4120,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1673 65),(R u112 (R u111 Z2469 111) 112),Z3559⟩,⟨(R u84 Z990 84),Z1860,Z2733,Z3810⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3948,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1237,Z2124,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z484,Z4031,Z484,Z484⟩,(R u32 Z1497 32),Z2329,Z3325⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z4153,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,(R u50 Z1710 50),(R u121 Z2525 121),Z3623⟩,⟨Z1035,Z1905,Z2761,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u7 Z1968 7),(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3975,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1334,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z574 u92 92),Z4073,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 Z1543 32),(R u112 Z2367 112),Z3385⟩,⟨(R u65 Z837 65),Z1775,Z2623,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),(R u112 Z2042 112),Z2823⟩,⟨⟨(R u65 Z405 65),Z3995,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u28 Z1388 28) 32),Z2257,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4104,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1585 u96 96),(R u111 Z2420 111),Z3488⟩,⟨(R u84 Z926 84),Z1829,(R u84 Z2692 84),Z3778⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3934,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u84 Z1196 84),(R u121 Z2093 121),Z2847⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,(R Z1478 u125 125),Z2283,(R u112 Z3298 112)⟩,⟨⟨(R u70 Z679 70),Z4126,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1681 65),(R u112 Z2478 112),Z3575⟩,⟨(R u84 Z1000 84),(R Z1875 u5 5),(R Z2747 u125 125),Z3820⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3955,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1272 28),(R (R Z2141 u44 44) u58 58),Z2906⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,Z1513,Z2337,Z3333⟩,⟨⟨(R Z761 u48 48),Z4157,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1724,(R u121 Z2532 121),Z3645⟩,⟨Z1045,(R u6 Z1920 6),(R u50 Z2766 50),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u71 Z1991 71),Z2808⟩,⟨⟨(R u1 Z370 1),Z3979,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u111 Z2197 111),Z3158⟩,⟨⟨(R Z579 u92 92),Z4078,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1550,Z2372,Z3412⟩,⟨(R u50 Z863 50),Z1786,(R Z2642 u123 123),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),(R u112 Z2054 112),Z2833⟩,⟨⟨Z421,Z4003,Z421,Z421⟩,Z1428,(R u112 Z2261 112),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4110,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u32 Z1611 32) u64 64),(R u111 Z2425 111),Z3498⟩,⟨(R u84 Z933 84),Z1841,Z2704,Z3786⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3938,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1223 57),(R u121 Z2102 121),Z2854⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,(R u32 Z1482 32),(R Z2301 u61 61),(R u112 Z3307 112)⟩,⟨⟨(R Z709 u47 47),Z4130,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1687,(R u57 (R u50 Z2493 50) 57),Z3593⟩,⟨Z1004,Z1884,(R Z2752 u125 125),Z3826⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3959,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u28 Z1280 28),Z2147,Z2910⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,Z1525,(R Z2351 u48 48),Z3341⟩,⟨⟨(R u1 Z795 1),Z4161,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1744 u114 114),(R u50 Z2551 50),Z3658⟩,⟨(R Z1055 u69 69),(R u6 Z1925 6),(R u50 Z2771 50),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3901,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1110,(R u71 Z2000 71),Z2812⟩,⟨⟨(R u1 Z379 1),Z3985,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1374 u89 89) u123 123),(R u111 Z2214 111),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,Z1575,(R u112 (R u111 Z2411 111) 112),Z3422⟩,⟨(R u84 Z882 84),Z1798,Z2678,Z3735⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3922,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1153 71),(R u57 Z2070 57),Z2837⟩,⟨⟨Z434,Z4007,Z434,Z434⟩,(R Z1453 u61 61),Z2265,(R u111 Z3247 111)⟩,⟨⟨(R u6 Z653 6),Z4114,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1653 1),(R u112 (R u111 Z2463 111) 112),Z3517⟩,⟨Z942,Z1849,(R Z2722 u61 61),Z3801⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3942,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1231 57),(R u121 Z2109 121),Z2859⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,Z1490,(R u111 Z2313 111),Z3319⟩,⟨⟨(R u71 Z723 71),Z4136,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u50 Z1701 50),(R u57 Z2502 57),Z3616⟩,⟨Z1022,(R Z1900 u69 69),Z2757,Z3830⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3967,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2161,(R u57 Z2928 57)⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,(R Z1530 u96 96),(R u112 Z2358 112),Z3372⟩,⟨⟨(R u1 Z806 1),Z4165,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1749,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3670⟩,⟨(R u6 Z1067 6),(R u70 Z1944 70),Z2783,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
