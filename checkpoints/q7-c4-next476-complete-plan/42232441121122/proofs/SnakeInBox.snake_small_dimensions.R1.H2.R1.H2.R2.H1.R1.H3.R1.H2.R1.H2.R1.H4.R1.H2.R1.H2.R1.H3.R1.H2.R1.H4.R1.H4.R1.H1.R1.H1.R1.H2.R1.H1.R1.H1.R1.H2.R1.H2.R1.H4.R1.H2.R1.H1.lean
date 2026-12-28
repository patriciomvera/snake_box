import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 10201653272) (lf 548883) (lf 548883)) (lf 252224121671548936) (lf 56630687883331) (lf 8389501035)) (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 15906513101) (lf 62129856946257)) (node (node (lf 252219172996694036) (lf 128657222615126) (lf 252219172996694036) (lf 252219172996694036)) (lf 3825655861) (lf 119311441666201) (lf 141304358969585)) (node (lf 1302683) (lf 8523341883) (lf 9445746396616225063072) (lf 3211591))) (node (node (node (lf 303109) (lf 15435874311) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 44535120453701) (lf 139104127639725)) (node (node (lf 1450129) (lf 136350717116456) (lf 1450129) (lf 1450129)) (lf 7583703087) (lf 1695943) (lf 9445818464107210014896)) (node (node (lf 50031738724379) (lf 16913268860) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 14698504347) (lf 3350935)) (node (lf 3422855203) (lf 140200551833775) (lf 59380205125668) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 426001) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 8560262142083443753096) (lf 69826572574799)) (node (node (lf 1946329107) (lf 109963377180726) (lf 1946329107) (lf 1946329107)) (lf 3959873587) (lf 8855446076609906966672) (lf 16711884985)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 139103322218701) (lf 3195157)) (node (lf 3020234789) (lf 4765294659) (lf 136905372803303) (lf 10201636888))) (node (node (node (lf 1286289) (lf 15704342545) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 981897982156300482) (lf 132507192058031)) (node (node (lf 47832447049751) (lf 131953878499386) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680279) (lf 5503483924) (lf 16980353213)) (node (lf 12684861589) (lf 8389107765) (lf 14698602655) (lf 3162407)) (node (lf 88859811084653856798556166) (lf 5167980613) (lf 495455339820105802) (lf 1835141)))) (node (node (node (node (lf 1335429) (lf 1105972) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 98531217821735768159698950) (lf 8389533805)) (node (node (lf 1695879) (lf 138548666662936) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 8707854109071898132676) (lf 62129789829168)) (node (node (lf 101715631349911) (lf 139652339056726) (lf 101715631349911) (lf 101715631349911)) (lf 3825655849) (lf 136904298930329) (lf 141304224686305)) (node (lf 1318945) (lf 8523341871) (lf 811043) (lf 3195211))) (node (node (node (lf 1351813) (lf 16107044871) (lf 1351813) (lf 1351813)) (lf 58827026571307) (lf 43985364615176) (lf 1135039063399415980)) (node (node (lf 1812111379) (lf 12482723892) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 62127843434573) (lf 9445818463007429755056)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 8389369947) (lf 3178765)) (node (lf 3615787041520735256611) (lf 1144019321196298398) (lf 60480052543558) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 12482723857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944578930204834) (lf 58829979607107) (lf 69826438324303)) (node (node (lf 3557007381) (lf 126456051843126) (lf 3557007381) (lf 3557007381)) (lf 3959840787) (lf 679955) (lf 1153058409375531192)) (node (lf 4093911069) (lf 103366643761306) (lf 1135030266232406172) (lf 3277079)) (node (lf 95119098552483) (lf 6644392003) (lf 136904835915945) (lf 1089588))) (node (node (node (lf 1417349) (lf 16643981329) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 6241755211) (lf 131407411994831)) (node (node (lf 100615985504407) (lf 117661166649416) (lf 100615985504407) (lf 100615985504407)) (lf 252231819058266134) (lf 5839142982) (lf 1040494)) (node (lf 2214846491) (lf 68723570810909) (lf 17114521759) (lf 3326247)) (node (lf 100617059377319) (lf 112713432342723) (lf 131407546245291) (lf 15704563818)))) (node (node (node (node (lf 1597575) (lf 12483354682) (lf 1597575) (lf 1597575)) (lf 128104447402121) (lf 127007486189767) (lf 68727060930605)) (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 5302214727) (lf 132507192074449)) (node (node (lf 101715631349897) (lf 131956025983066) (lf 101715631349897) (lf 101715631349897)) (lf 3825639465) (lf 1794139) (lf 1157563659344281824)) (node (lf 10625473221738958618640) (lf 69823216705567) (lf 7181459523) (lf 3244369))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 128107132035269) (lf 1957999)) (node (node (lf 3025491222364862709779) (lf 1835060) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030849705) (lf 123709085573321) (lf 6577340466)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 136351858360472) (lf 8389369933) (lf 3293453)) (node (lf 93469629776035) (lf 4228358177) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 368657) (lf 14362001425) (lf 368657) (lf 368657)) (lf 7315234859) (lf 129206509478091) (lf 110620845065368920025317422)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 6107586627) (lf 8389492796)) (node (lf 6241624093) (lf 4094124077) (lf 15101288607) (lf 3277083)) (node (lf 1368103) (lf 13624729795) (lf 132506789159081) (lf 12483338298))) (node (node (node (lf 1679533) (lf 17046683665) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 7315529805) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 128656283091016) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 14564384967) (lf 8523726910)) (node (lf 4228112411) (lf 103916332482716) (lf 15101305049) (lf 3309867)) (node (lf 127005338427555) (lf 112163609419908) (lf 130857723322538) (lf 16644087928)))) (node (node (node (node (lf 873787397950718084) (lf 14362402902) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 127008023109831) (lf 139104396091627)) (node (node (lf 401425) (lf 15033761832) (lf 401425) (lf 401425)) (lf 16040583343) (lf 16040730831) (lf 141303419347121)) (node (node (lf 7969822186296669536392) (lf 15436873830) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 50583642456090) (lf 3219847)) (node (lf 725166411895472272) (lf 105015911309471) (lf 7315431461) (lf 3318163))) (node (node (node (lf 1368199) (lf 10200743953) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 7969930299079227113608) (lf 62129856929839)) (node (node (lf 84672462880915) (lf 16643981364) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 132505178579145) (lf 17249018089)) (node (node (lf 120409073901723) (lf 138554572243056) (lf 120409073901723) (lf 120409073901723)) (lf 279256166205571098) (lf 139103322218715) (lf 3244303)) (node (lf 29140078338083) (lf 34088887386144) (lf 130857454854310) (lf 139269))) (node (node (node (lf 368669) (lf 1835025) (lf 368669) (lf 368669)) (lf 4094009381) (lf 120410416439491) (lf 132507192090831)) (node (node (lf 47832447000599) (lf 119859250413626) (lf 47832447000599) (lf 47832447000599)) (lf 252230719546621972) (lf 5570600981) (lf 17249050861)) (node (lf 14832345243) (lf 68723570860085) (lf 17114603727) (lf 3277089)) (node (lf 56628540153895) (lf 4899512387) (lf 1117020816129196200) (lf 14362386518))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 3288719399) (lf 14027432139) (lf 9372026984762365821102)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 123709622509769) (lf 140754603065534)) (node (lf 12819112095) (lf 1564735) (lf 17248821465) (lf 3309875)) (node (lf 8486285992611741450374) (lf 47834058006599) (lf 1941613) (lf 17046741118))))) (node (node (node (node (node (lf 548899) (lf 11274616839) (lf 548899) (lf 548899)) (lf 252227970163589128) (lf 56630687948871) (lf 7315742797)) (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 14832738501) (lf 62129856946225)) (node (node (lf 252215324504653832) (lf 131955757547606) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339772813353) (lf 136903762043033) (lf 141304358969569)) (node (lf 12819095703) (lf 4228309039) (lf 843875) (lf 3227975))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 43985364631620) (lf 139104396091597)) (node (node (lf 1712273) (lf 138549740404776) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 50031738740763) (lf 17047486590) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 120960977551514) (lf 3178761)) (node (lf 2886000675) (lf 140200551833759) (lf 7248314404) (lf 3342701))) (node (node (node (lf 79791760533807327459983364) (lf 1187892) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 1663051) (lf 69826572574767)) (node (node (lf 3556941843) (lf 117659958689846) (lf 3556941843) (lf 3556941843)) (lf 3691405347) (lf 712787) (lf 141303956185305)) (node (lf 1946378261) (lf 104466222637226) (lf 139103322218653) (lf 3277077)) (node (lf 3557105701) (lf 5033730115) (lf 132506789404873) (lf 11274616837))) (node (node (node (lf 1417361) (lf 15704662122) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 1053955576194228418) (lf 140203907735759)) (node (node (lf 84022336846697872777953286) (lf 136351925076026) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30239992635415) (lf 50583038361620) (lf 139104127525053)) (node (lf 14832607389) (lf 8389107757) (lf 17114554575) (lf 3211559)) (node (lf 96218610196643) (lf 5167980613) (lf 495455339820105770) (lf 15435874309)))) (node (node (node (node (lf 1597573) (lf 12214255623) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 118210990497987) (lf 7584194637)) (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 1695823) (lf 62129789599792)) (node (node (lf 101715094462601) (lf 15034171482) (lf 101715094462601) (lf 101715094462601)) (lf 3825655833) (lf 136903761928345) (lf 141303956250849)) (node (lf 2214846493) (lf 8523341855) (lf 7181492323) (lf 3342667))) (node (node (node (lf 1613957) (lf 16107233392) (lf 1613957) (lf 1613957)) (lf 58827831877675) (lf 128106595147973) (lf 1080994218401956012)) (node (node (lf 3422724115) (lf 13422362676) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 10404369013426366930962) (lf 138553901154406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717040758936) (lf 6241869853) (lf 3195149)) (node (lf 11208532131) (lf 1144019321196232862) (lf 60480052543526) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 12483436602) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 12175256455500821782594) (lf 69826438324271)) (node (node (lf 83417800140907063963435012) (lf 128655075131446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 92484965266054652776169490) (lf 6107619411) (lf 2072701)) (node (lf 6241394717) (lf 104466155389082) (lf 15101288663) (lf 3162395)) (node (lf 92370051022980) (lf 3615931174303144902723) (lf 128108608430249) (lf 12214255621))) (node (node (node (lf 1679493) (lf 16644186232) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 7315497035) (lf 131407411994799)) (node (node (lf 118208171548823) (lf 119860189937736) (lf 118208171548823) (lf 118208171548823)) (lf 279253966913847318) (lf 5839142934) (lf 8523726910)) (node (lf 2214846487) (lf 95509714816837451367415836) (lf 1008926177661403294) (lf 3162411)) (node (lf 127005338443943) (lf 918844288368394372) (lf 130307900137643) (lf 16107044869)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 127008023060679) (lf 8389501005)) (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 7449731147) (lf 132507192074417)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 51133398278171) (lf 3162371)) (node (lf 123705863954589) (lf 69823216672815) (lf 7315677253) (lf 3342673))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 128107668906181) (lf 62129856929895)) (node (node (lf 10134659219) (lf 15435874356) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 132505178595529) (lf 2072825)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 8389369885) (lf 3326221)) (node (lf 1351717) (lf 4228259873) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 630801) (lf 14362484822) (lf 630801) (lf 630801)) (lf 3288703013) (lf 120410282221763) (lf 110621361574202983892762670)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 6107586579) (lf 8389361724)) (node (lf 10805813403) (lf 4094124061) (lf 15101255887) (lf 3178785)) (node (lf 30239321546787) (lf 111063963566275) (lf 136904835670185) (lf 13422362629))) (node (node (node (lf 918828892453732484) (lf 17046839422) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 6241755205) (lf 9372026984762366017742)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 14564384919) (lf 17249067247)) (node (lf 4228112407) (lf 138551150198956) (lf 15101305041) (lf 3178801)) (node (lf 127005875298467) (lf 1630279) (lf 1071986469458493610) (lf 16912449541)))) (node (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 7896134315035445444742) (lf 132507057873101)) (node (node (lf 663569) (lf 126455112319016) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 13893198023) (lf 141303419314353)) (node (node (lf 7969822190145161576584) (lf 15705309290) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 50033282596890) (lf 3227907)) (node (lf 1008894837821505680) (lf 140200551866551) (lf 7248560196) (lf 3178861))) (node (node (node (lf 1630343) (lf 10201735192) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 8560226109437932765320) (lf 69826572574823)) (node (node (lf 1220629) (lf 16912449588) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 132506252353741) (lf 17249018041)) (node (node (lf 120409073868947) (lf 139654083887216) (lf 120409073868947) (lf 120409073868947)) (lf 270248416591036442) (lf 123709890977949) (lf 3260687)) (node (lf 3020202019) (lf 34088618950688) (lf 127558852591782) (lf 1187845))) (node (node (node (lf 630813) (lf 1835153) (lf 630813) (lf 630813)) (lf 7315234853) (lf 129206509461699) (lf 132507192090799)) (node (node (lf 30238650327059) (lf 15033909306) (lf 30238650327059) (lf 30238650327059)) (lf 270245118056103956) (lf 6241689621) (lf 17249050845)) (node (lf 10805813397) (lf 68723570860077) (lf 17114603679) (lf 3178789)) (node (lf 56628540137507) (lf 5167947843) (lf 1117024664621220008) (lf 14630469637))) (node (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (lf 4228259887) (lf 13758980293) (lf 9372026984762097385646)) (node (node (lf 18143619768341) (lf 119861129461846) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 136904298930391) (lf 141304359002361)) (node (lf 1319071) (lf 4228341815) (lf 17248821457) (lf 3277117)) (node (lf 1384489) (lf 56630151028807) (lf 7584194667) (lf 139271))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275395112) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163572744) (lf 98530627489893313900199942) (lf 7315742765)) (node (node (lf 1302663) (lf 131951596797976) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 15906480325) (lf 62129856716849)) (node (node (lf 252219172996694024) (lf 136353804124246) (lf 252219172996694024) (lf 252219172996694024)) (lf 31339772813337) (lf 136904298930377) (lf 141304358904033)) (node (lf 1302679) (lf 4228309023) (lf 876643) (lf 3342663))) (node (node (node (lf 1122437) (lf 15704342535) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 40136872591368) (lf 139104396091565)) (node (node (lf 1204243) (lf 139649252048936) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 1958095) (lf 9445818464107209818288)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 1810525) (lf 3211529)) (node (lf 3422871587) (lf 860289795624386718) (lf 1892455) (lf 3162479))) (node (node (node (lf 79791760605864921497911300) (lf 12214255633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 58829979623499) (lf 69826438324327)) (node (node (lf 1946361877) (lf 119858981978166) (lf 1946361877) (lf 1946361877)) (lf 3691405331) (lf 745555) (lf 141303956185273)) (node (lf 6241361947) (lf 104466222637210) (lf 1008927827197264028) (lf 3162391)) (node (lf 3557138469) (lf 5033746499) (lf 132506789404841) (lf 11275378728))) (node (node (node (lf 1679505) (lf 16107044881) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 1679437) (lf 140203907735727)) (node (node (lf 84023517438318590189256710) (lf 138550948364346) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279253966913945638) (lf 6174572564) (lf 1153060608667254972)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 17114554527) (lf 3227943)) (node (lf 100616656707747) (lf 598085) (lf 486447590205374506) (lf 15436128358)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 127007083520195) (lf 7584194605)) (node (node (lf 1695903) (lf 11274715176) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 5436465223) (lf 62129655382064)) (node (node (lf 119309428007063) (lf 126458467762266) (lf 119309428007063) (lf 119309428007063)) (lf 8120639543) (lf 1117015867454570696) (lf 1157564759124410592)) (node (lf 2214846489) (lf 69823216705591) (lf 6913024067) (lf 3178833))) (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 128107132035271) (lf 1135037413930401964)) (node (node (lf 3422740499) (lf 14362001460) (lf 3422740499) (lf 3422740499)) (lf 97318524526761) (lf 12396716465226540220432) (lf 811059)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 136351858475176) (lf 68725718605901) (lf 3244301)) (node (lf 11476967587) (lf 1144019320927797406) (lf 56631426072614) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 13422362641) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703019) (lf 12175328513094859710530) (lf 69826438291535)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 5839151171) (lf 68726792364093)) (node (lf 4093878293) (lf 1548349) (lf 15101288655) (lf 3195163)) (node (lf 94569074278532) (lf 13356277955) (lf 136905372803273) (lf 12214902838))) (node (node (node (lf 1417373) (lf 16912449553) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 5436448837) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 15034024008) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 47834259308566) (lf 1040446)) (node (lf 4228128799) (lf 139100906021037) (lf 1144037465017401502) (lf 3244331)) (node (lf 127005875314855) (lf 109964384813188) (lf 131407411765419) (lf 16107217008)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 127007486173379) (lf 8389500973)) (node (node (lf 139273) (lf 117659019165736) (lf 139273) (lf 139273)) (lf 12819226791) (lf 7449731143) (lf 141303419347177)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639541) (lf 50583642456138) (lf 3187075)) (node (lf 123705863954585) (lf 69823216672799) (lf 7315677221) (lf 3277149))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 128106595131529) (lf 69826572574827)) (node (node (lf 10403094675) (lf 15704342580) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 132506252353743) (lf 2064632)) (node (node (lf 102815008776339) (lf 139653681234026) (lf 102815008776339) (lf 102815008776339)) (lf 279256166205636650) (lf 12839492372788972978204) (lf 3162383)) (node (lf 29139809902627) (lf 34088887451696) (lf 131407143297191) (lf 1089543))) (node (node (node (lf 368645) (lf 14630469649) (lf 368645) (lf 368645)) (lf 4094042157) (lf 129206375243971) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 109963645616186) (lf 47830433718291) (lf 47830433718291)) (lf 270246767524986916) (lf 6241804357) (lf 68726725247036)) (node (lf 10537361557) (lf 8389107771) (lf 17114603735) (lf 3211553)) (node (lf 56627600613411) (lf 1613893) (lf 1117024664621465800) (lf 13422862408))) (node (node (node (lf 253969) (lf 92369177608216) (lf 253969) (lf 253969)) (lf 1433647) (lf 7315497029) (lf 9372026984762366017710)) (node (node (lf 7895918115861830975622) (lf 136352864600136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954168998) (lf 14430036119) (lf 17249067199)) (node (lf 279240771163602966) (lf 138551150198940) (lf 17248821469) (lf 3244337)) (node (lf 127005875364007) (lf 47833655337027) (lf 129758144315562) (lf 16912523388)))) (node (node (node (node (lf 73733) (lf 1835015) (lf 73733) (lf 73733)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 132507057873069)) (node (node (lf 1187977) (lf 128654135607336) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 1695947) (lf 141303419117745)) (node (node (lf 7969822190145161560200) (lf 16107962480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 14832853195) (lf 3260675)) (node (lf 2617548835) (lf 140200551866543) (lf 7248560164) (lf 3195245))) (node (node (node (lf 1122313) (lf 11274616849) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 8560262138234951729288) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 17046683700) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 132506252353737) (lf 16712016089)) (node (node (lf 837756402579759250) (lf 138555109113976) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 139103053766861) (lf 3293455)) (node (lf 3557072931) (lf 32989107322912) (lf 1071984270166769830) (lf 1089553))) (node (node (node (lf 630829) (lf 15435874321) (lf 630829) (lf 630829)) (lf 7315365933) (lf 129207314800843) (lf 140203907735783)) (node (node (lf 47830836371475) (lf 126456320278586) (lf 47830836371475) (lf 47830836371475)) (lf 270246767524872212) (lf 6174687300) (lf 17249050813)) (node (lf 12684894365) (lf 4094074925) (lf 14698602703) (lf 3195173)) (node (lf 56628540203047) (lf 5167947843) (lf 1925227) (lf 14630821978))) (node (node (node (lf 9961593105864873607174) (lf 119856968712216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 15906480331) (lf 9372022478413690945710)) (node (node (lf 13745439023113) (lf 15034138710) (lf 13745439023113) (lf 13745439023113)) (lf 104465886920854) (lf 123709622509721) (lf 141304359002353)) (node (lf 10671579287) (lf 4228341807) (lf 141302345441489) (lf 3350935)) (node (lf 26940786663461) (lf 56630687899719) (lf 68727060930667) (lf 1187847))))) (node (node (node (node (node (lf 1204357) (lf 425991) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 98531217785703672605851654) (lf 68726792478765)) (node (node (lf 1433735) (lf 136349643374616) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 15906611405) (lf 62129789829200)) (node (node (lf 252219172996677640) (lf 138552827412566) (lf 252219172996677640) (lf 252219172996677640)) (lf 66524279136309) (lf 123709622395033) (lf 141304224751841)) (node (lf 1564831) (lf 8523341879) (lf 811075) (lf 3162443))) (node (node (node (lf 1220741) (lf 15704580202) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 43985364631560) (lf 1135039063399416012)) (node (node (lf 1543675923) (lf 12214255668) (lf 1543675923) (lf 1543675923)) (lf 7583703085) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 10404224882845128286226) (lf 131956831289446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 6241869901) (lf 3227913)) (node (lf 6644129827) (lf 1144019321196298414) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 12215001142) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 58829979639883) (lf 61030076833871)) (node (node (lf 3556974613) (lf 15033876534) (lf 3556974613) (lf 3556974613)) (lf 3959840803) (lf 680003) (lf 141303956054201)) (node (lf 2214830101) (lf 855787295844155546) (lf 1135028616763637916) (lf 3227927)) (node (lf 88253503491431971867082756) (lf 6644359235) (lf 136904835915977) (lf 425989))) (node (node (node (lf 1286277) (lf 16107315312) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 5167996997) (lf 140203773485287)) (node (node (lf 100615582834835) (lf 139650460008506) (lf 100615582834835) (lf 100615582834835)) (lf 279253966913945622) (lf 1761367) (lf 2089087)) (node (lf 1302559) (lf 68723570810925) (lf 17114521807) (lf 3309863)) (node (lf 127004935774371) (lf 630853) (lf 131407546245323) (lf 15704342533)))) (node (node (node (node (lf 1335431) (lf 12482723847) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 118211393167559) (lf 68727060930637)) (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 7449747535) (lf 141303419363561)) (node (node (lf 101715094446217) (lf 128657491050586) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136297) (lf 1117012018962432152) (lf 1157564758855909600)) (node (lf 2214830105) (lf 69823216705583) (lf 6913024035) (lf 3211601))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 114912455614601) (lf 1135039063399170220)) (node (node (lf 5570256915) (lf 14630469684) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 114912858317001) (lf 679987)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 136351858475160) (lf 68725718605853) (lf 3260685)) (node (lf 11476983971) (lf 4228358193) (lf 131407277777095) (lf 3252619))) (node (node (node (lf 237585) (lf 13422960712) (lf 237585) (lf 237585)) (lf 3020251173) (lf 12175328519692063703115) (lf 69826438291503)) (node (node (lf 85771907383428) (lf 136351656640566) (lf 85771907383428) (lf 85771907383428)) (lf 33538661834773) (lf 5839151123) (lf 8389492828)) (node (lf 6241361941) (lf 4094124085) (lf 17114603739) (lf 3244315)) (node (lf 94569275629700) (lf 13624713411) (lf 136905372803241) (lf 12482723845))) (node (node (node (lf 1679517) (lf 16912621692) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 6241787981) (lf 140203773452495)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 5839044630) (lf 8523726910)) (node (lf 2080595991) (lf 139100906021021) (lf 1144034166482518174) (lf 3260715)) (node (lf 100617059360931) (lf 112163408068740) (lf 130857723322570) (lf 16643981317)))) (node (node (node (node (lf 1597603) (lf 14362001415) (lf 1597603) (lf 1597603)) (lf 101716705222793) (lf 127008023044291) (lf 110016824881924623630434348)) (node (node (lf 270353) (lf 119858042454056) (lf 270353) (lf 270353)) (lf 16040452263) (lf 1712335) (lf 132507057856689)) (node (node (lf 7969822190145161576596) (lf 139652607492186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 414381199000682522) (lf 3195139)) (node (lf 123705863938201) (lf 105015911309487) (lf 6644342821) (lf 3342685))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 8560262142083443769540) (lf 62129856929871)) (node (node (lf 10403111059) (lf 16107044916) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328720) (lf 123709085556937) (lf 2039929)) (node (node (lf 120407194820755) (lf 136355548954736) (lf 120407194820755) (lf 120407194820755)) (lf 279256166205636634) (lf 123709890977997) (lf 3211535)) (node (lf 2751766563) (lf 34088887451680) (lf 130857454854342) (lf 1106053))) (node (node (node (lf 630789) (lf 14630920282) (lf 630789) (lf 630789)) (lf 7315267629) (lf 129207314784459) (lf 140203907735787)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 270246767524986900) (lf 6241804309) (lf 68726725247036)) (node (lf 12684861595) (lf 33539064504349) (lf 15101255839) (lf 3244321)) (node (lf 56628003282983) (lf 4899512387) (lf 1117024664621465768) (lf 14362001413))) (node (node (node (lf 385041) (lf 10200973336) (lf 385041) (lf 385041)) (lf 3288719403) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 7896026205551422750854) (lf 138551887888456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168982) (lf 118761685827734) (lf 17114718399)) (node (lf 10805829783) (lf 138551150084252) (lf 15101272273) (lf 3309873)) (node (lf 6715398561535624495238) (lf 56629748359235) (lf 130857655943338) (lf 17046683653)))) (node (node (node (node (lf 172037) (lf 1835143) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 1646665) (lf 139104127639757)) (node (node (lf 1319057) (lf 131952670539816) (lf 1319057) (lf 1319057)) (lf 3288719401) (lf 16040714443) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 16644833400) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 14832853147) (lf 3293443)) (node (lf 2885984291) (lf 140200551866527) (lf 6577225764) (lf 3244397))) (node (node (node (lf 40134926082057) (lf 11275477032) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 1677893651) (lf 102266795671606) (lf 1677893651) (lf 1677893651)) (lf 3557187603) (lf 8265082710607389065360) (lf 16712016057)) (node (node (lf 981871590655615122) (lf 139654620758136) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 139103053766813) (lf 3326223)) (node (lf 29140078370853) (lf 1597507) (lf 130857387475110) (lf 1187973))) (node (node (node (lf 9887797121271134814212) (lf 15436226662) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 129207314768067) (lf 132507192058063)) (node (node (lf 47832446984211) (lf 128655343566906) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 6174687252) (lf 16980484285)) (node (lf 14832378013) (lf 4094074909) (lf 17114554583) (lf 3227941)) (node (lf 88858040197222780681601030) (lf 565315) (lf 59930565173291) (lf 1835013))) (node (node (node (lf 1302673) (lf 15033630744) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 14027432133) (lf 1974385)) (node (node (lf 31337759301653) (lf 126458199326806) (lf 31337759301653) (lf 31337759301653)) (lf 1515577) (lf 136903762043081) (lf 141304359002337)) (node (lf 12819095707) (lf 4228341791) (lf 141302345375905) (lf 3162439)) (node (lf 252227970163589156) (lf 47834057990211) (lf 62129722712109) (lf 10200743943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250e1868315114d 0x46a4a2c0ed09ed 0xf3c2f749478646 0x252e39b807c9293) (w 0x1f438b87b30e6d 0x76c0ee894d800a 0x116622c83d283bb 0x15b24a7c3e511d9)) (q (w 0x1b424a8c4a109ea 0x2556304895386c2 0x1ca4abc38d0dd5 0x1e3230fc6210c3e) (w 0x1ca24acc7870f62 0x256e02f87130f62 0x257e064895d800a 0x124b0c45f0be9))) (q (q (w 0x1c5406189638e26 0x259e31985aa92cb 0x25a602f87190e55 0x1ecc3aa47378e6e) (w 0x1cae02f81910e56 0x1ca4b5c2950361 0x17c42fb827108fa 0x25be1b7861e92db)) (q (w 0x256a4b8c53d00e5 0x124adc005038a 0x76417249738e2e 0x25de06c82e692eb) (w 0x25e607080df03b9 0x148a4bdc235068d 0x18cc48c497d88fa 0x260614c809092ff)))) (q (q (q (w 0x178a4c1c60112a5 0x17da4c2c5850bf6 0x128c4c049878486 0x1c5c2c380049303) (w 0x131435849898e32 0x26362c1859c9317 0xb524c7c3e50b3d 0x1dba4c8c2bb06b2)) (q (w 0x13823b7c7510f52 0x100c2744993898a 0x1e0a4cbc4cb132b 0x104c2dd47838f5e) (w 0x8400f82d89333 0x1d963d787649337 0x844cec5830b3d 0xfec2d4499f8046))) (q (q (w 0x268e1a783349343 0x264a4d2c32505f1 0xbe24c9c023003e 0x197437c49a783da) (w 0x26ae1aa86d29353 0x1a924d6c4c309c1 0x7c4d649af896a 0x190437449b18046)) (q (w 0x13a424a86e89367 0x26de304898c936b 0xeb23a6c7b30e99 0x1ec43a549b9830e) (w 0x26ee31280728e97 0x26f64c9854b0fb5 0x16a24dfc48f0dd1 0xa5404849c187e6))))) (q (q (q (q (w 0x271620985b69387 0x16e24e3c39b0689 0x18ec2d549c983da 0x160c2d649cb8b06) (w 0x273e2c185a8939b 0x188c4dd49d18c76 0x26ee4cf87e28c47 0xd2a4e9c64d0dd1)) (q (w 0x182436749d58276 0x1f5c4de87de93af 0x276635784e0937b 0xcda4dec9b11379) (w 0xe1c37649db86b2 0x1f4390873e93bb 0x7c15c82d88e43 0x1824368473f8042))) (q (q (w 0x16a24f0c35513bf 0x27962c589e387fa 0x16e24f3c1d105f1 0xe1c37549e983a2) (w 0x27b630087e693d7 0x1ba24f7c3f30b7d 0xa3434f49f18c62 0xc1c39f49f38d52)) (q (w 0x27d620984f68e7f 0x16da4fbc6ab131d 0x14fc4b849f98822 0x27ee33086a692e3) (w 0x16e24fec48307dd 0x88a4ffc66103e2 0x1b41b94a0183da 0x11ec1f7437386ea)))) (q (q (q (w 0x1ec43c34375879e 0x280e1f2859a8f0f 0x17f43674a05909e 0x282606382d6940f) (w 0x1b3a505c3610da5 0xff42744a0d8c02 0x219c31686a4941f 0x21cc37486310c6a)) (q (w 0x283429488570a9e 0x21bc050806500c6 0x258a508c0a310c6 0x284e15f89638e2a) (w 0x137a508c5791421 0x285e2618a15818e 0x263a508ca1110b5 0x1714427883f0386))) (q (q (w 0x1ca402f4a198b86 0x1c4c30187150e53 0x6f40e280050b36 0x132426384d90192) (w 0x161435882d705aa 0x1c560f682fc8e27 0x1ff43dd80930e25 0x210c18a834d10c6)) (q (w 0x286e50886b310d6 0x20fc2e581ed043d 0x1674154884f0366 0x219c2fd86891406) (w 0xe6c37c86310cba 0x27450d82b9108e 0xdc443185850142 0x210c36e806300c2)))))) (q (q (q (q (q (w 0x155442d4a1b9422 0x20ea50ec3fd10a6 0x31c17a82fd021a 0x70c0ec82dd108e) (w 0x287442785d1107e 0x16ac2d486a903a2 0x20437c86310cee 0x161405180a10106)) (q (w 0xd3436e86df10c6 0x1acc4358843062a 0x286e50d885f1422 0xe6c42382b90e25) (w 0x1ff43dd80931436 0x18c030837110c6 0x21ac4218315069a 0x20ea50dca110d66))) (q (q (w 0x34408682d10202 0xbd417e859d0766 0x7441bc85fb0d12 0x1a942d586eb10ce) (w 0x20442f867d0c8a 0x161405180a10106 0x21cc38982b9108e 0xc5436e86df1436)) (q (w 0x218c359886b069a 0x210c04987bb0ffa 0x172c427410d9422 0x7b410f83b387ca) (w 0x70c168883f09c2 0x1abc050809d0366 0x1aa250dc2b9108e 0x16742fd88671432)))) (q (q (q (w 0x1b7c389810d1436 0x284049834d0dba 0x16143fe87bb0146 0x1acc435831510c6) (w 0x216a086ca111086 0x219c50c86a90e12 0x2842ce85f90bf6 0x212a50cc5850146)) (q (w 0xb941bc837b0686 0x79c0f68247108e 0x287e040806303a2 0x213c510c5fb1405) (w 0x87c2e285cb10ce 0x70c50d883f143e 0x28404e8a190366 0x21ac18a88630b0a))) (q (q (w 0x1ba250cc8430d66 0x217c4318a1b8c8a 0x287e508810d1432 0x18cc37c86fd10cd) (w 0x28744274a238c62 0xd3c3894a258ba2 0x89c1a1884b0576 0x1eec0498867130a)) (q (w 0x287c4398a230ffa 0x1acc435831510c6 0x43450c885f1086 0x17e44c647139422) (w 0x289410f86a90366 0x16a40e887130dfa 0x28404e8a230b56 0x217c43185850146))))) (q (q (q (q (w 0x21cc508810d1432 0x174421d4713943e 0x17ec1ea884f10ce 0x2744c6859f131e) (w 0x216a511c5850146 0x174431586e50ae2 0x87c37a8a1d109e 0x7441f98a230366)) (q (w 0x19403185ab0b52 0x218c2c280a1013a 0x28440868a1910be 0x18ae3898a1f10e6) (w 0x1a9c2fc85d11409 0x18cc43386fd0d4a 0x28c050862b0c62 0x286442f88630b0a))) (q (q (w 0x287c4398a11021a 0xaec1a782d48c57 0x147c09f4713862a 0xe6c1a282fd016e) (w 0x76442387131096 0x1b9431885ab03a2 0x17ec43386fd0d4a 0x1840e1898d0bf2)) (q (w 0x161405180a100fe 0x2814315883e940b 0x286442f8a1f10e6 0x1acc4358843021a) (w 0xeda086c8631422 0x31c4d6462b869e 0x281615c82e6935b 0x964508c2530769)))) (q (q (q (w 0x1cde39b807c9433 0x1c6638c83df12e5 0x166a38bc7b30e2d 0x28762c289738bf6) (w 0x1b4250fc2c10d61 0xf9c2cd4a238c02 0x2572512c5850c06 0x166a513c4c70992)) (q (w 0x7f41da4a2987c6 0x28b632285aa9457 0x16a2517c2c105cd 0x16142ce4a318c8a) (w 0x28d60f985ba9467 0x1ac251bc1f30b7d 0x130c26f4a398986 0x28f61bc86ec9477))) (q (q (w 0x1ba251fc3f30875 0xc945004a418c6a 0x1372521c0a1013a 0xf9426e4a458986) (w 0x29261548688948f 0x28432b86190d49 0x3642754a4b8146 0x28862c28a20949b)) (q (w 0x213a527c4c309d5 0x70c16c4a5187ca 0x29560e1899c94a7 0x20ea52bc34d0da5) (w 0xbfc18f8a598236 0x294252dc09f013a 0x13741f983d50872 0x28c04e857109d2))))))) (q (q (q (q (q (q (w 0x15c642984c30a4a 0x216a528c4c3141d 0xfcc27445718ae2 0x297e1a7833694bb) (w 0x29862c181db0b55 0x1842a4854b0a8d 0x218a531c57100ca 0x1a9443386350bde)) (q (w 0xe0442583450dc6 0x47c221863106f2 0x146428a86e90dda 0x298c29280a30142) (w 0x152c42b84c50aea 0xb52371c8730ae2 0x1acc4354a638386 0x299e0ec85aa94cb))) (q (q (w 0x166a534c0c705b1 0xd144254a6b8bf2 0x29be0e1859e94db 0x1512371c6e310b5) (w 0x15c437185550abe 0x26322a2c06500c2 0x18c437c45718386 0xb52371c3790d12)) (q (w 0x162c2d44a718572 0x18ec3744a738c66 0x29de33d85ee94eb 0x217a53cc60910cd) (w 0x1b4a53dc5c30b06 0x182436b4a7d86b2 0x2a06304859a94ff 0x210a541c439109d)))) (q (q (q (w 0xff42764a85818e 0x2a264eb8866950f 0xb9239cc73900f9 0x28ca545c2e712f2) (w 0xff44e74a8d8bf6 0x2a461c086ea951f 0x29b61bc838114d9 0x16e2549c6310dd5)) (q (w 0x19544314a9583ce 0x2842fc86010d46 0x160c3584a978146 0x2a6e1bc86ea9533) (w 0x17c254ec3e50845 0x275c4374a9f8c62 0x160c3048a029543 0x2a9630486869547))) (q (q (w 0x2a9e41d80ed108d 0x1b3a554c631139d 0x130c5234aab8a4a 0x2abe1fe89d0955b) (w 0x2a0a558c5831501 0x28c04e83f307fa 0x2ace154868c9507 0xbf255ac60d0b39)) (q (w 0xaec16a4ab78736 0x1cec3d487489573 0x1e9255dc07d01c6 0x170c54b47a58f62) (w 0x2af61e78462952f 0x1ac239ac7b10e69 0x16144924abf8576 0xae445f4ac18b06))))) (q (q (q (q (w 0x19943534ac38576 0xe7437c4ac58562 0xe44e14ac78cca 0xb041bd82e49387) (w 0x2b2e2c18a029593 0xdc2566c35511bd 0x13a2567c06f00e2 0x150c0394ad1891a)) (q (w 0xe644c045438a82 0xe561ca86ec95a7 0xe9a56ac3fd09dd 0xbf21d3c3a90116) (w 0x7b417a43a983e6 0x1dfe3d8877e95af 0x189e31380710c51 0xd2c1a1815712d9))) (q (q (w 0x2b662c185aa8c53 0x1a2256dc6190d69 0x129c21c4add8c12 0x2b860a9834495bf) (w 0x2b7e1ea83f315bd 0x1102571c2430685 0x6bc1a14ae5808e 0x2ba6023811295cf)) (q (w 0x33a575c1ad0399 0x1b22576c0b502aa 0xd0a577c5d30a16 0x9e41724af18482) (w 0x1c5c0024af384f6 0x74406882e88e2f 0x1a8424086a695eb 0x2bde2fe86d08903)))) (q (q (q (w 0x13a257cc6ab0b35 0x1e643984afb8996 0x53c16b473180be 0xa1414182e495fb) (w 0x2c06132824695ff 0x1f2581c4510bdd 0x8ec1a147358e6a 0x186c30e8072960b)) (q (w 0x2c260c08344960f 0x472585c5eb0a45 0x13e421b4b0d808e 0xc144bb4b0f8826) (w 0x117433485ee9623 0x1a8424c86a89627 0x2c5620c85be8933 0x152458bc07106ed))) (q (q (w 0x97c15b4b1982c6 0xdd601583749637 0x2bb255ec47b1579 0xa40e54aed804e) (w 0x73601481cc8397 0xfaa1f8c02b07e1 0xac1f743eb8056 0x7e601c81f887df)) (q (w 0x73a0cdc09f0335 0x28415b41cf8052 0x3de01b80f6856f 0x3d20fbc03903ed) (w 0xdc07940f5806e 0x25460c2895081e7 0x12a4c0c03b1301 0xd4024404b806a)))))) (q (q (q (q (q (w 0x66604f81988093 0x33a15ac0a10569 0x28c26040cf804e 0x12fe05184be8983) (w 0xfb2026c0350099 0xec20d43ed8056 0x107601d841c8837 0x290a4fec02b13f9)) (q (w 0x1bf45254a438b92 0x2c6e0508b1a9497 0x32a130c26115d5 0x7402240cb803e) (w 0x12b604d84ac808b 0x10a020c01d0081 0x26c2554043803a 0x101e01984068957))) (q (q (w 0x1012204c0330811 0xc40ef44058066 0x78601881e083bf 0x71a071c02f01c5) (w 0x25c0c841c78042 0xaae04c82aa8323 0x2b4a072c02f01c9 0xca45774ad38076)) (q (w 0x279631989e495d7 0x25e20eec03103b9 0x16144c54979805e 0x1c6e38d800495df) (w 0x1238ec71d0009 0x1cbc02f40058e3e 0x1cb6396805e8e3f 0x1f202fc73300bd)))) (q (q (q (w 0x1cf403e472f8e76 0xb2e3bc82ca80fb 0x1d82399c7b10e89 0x1ec43b5473b8f62) (w 0x1d063d987408e7b 0x1e223a2c7b30eb9 0x1ecc3ce475d8f66 0x1c9e3d787268ec3)) (q (w 0x1d7a3a3c7af0e8d 0x1ebc38d475f8f5e 0x1c763d4871c8e37 0x1cba38fc7a90e3d) (w 0x1e64002472f8f52 0x1f63cc807c800b 0x17a3b4c77d0ed1 0xdc00c405f8efa))) (q (q (w 0x2260448018806f 0x6201ac0350031 0xec00c40398072 0x21604280188077) (w 0x62043c0870031 0x204400c476b9036 0x1df640280188ef3 0x623c4c8230031)) (q (w 0x202400c47999002 0x1ea640a80188f3b 0x623d7c8270031 0x20bc00c47b1906e) (w 0x200640f80188f67 0x62402c8330031 0x206400c4809901a 0x664158018901b))))) (q (q (q (q (w 0x242006c00d0121 0x44048400f801e 0x2463db80908023 0x102022c02d0089) (w 0xb40214041805a 0x11604a80448087 0x10a020c0950081 0x940254043812a)) (q (w 0x12601280488097 0x2c6a026c0250099 0xa413047b7850e 0xd6012803484c3) (w 0x1daa048c7bf0121 0x1f443bc476b8fba 0x1df63e2877c8ef3 0x1e623c4c7e50f11))) (q (q (w 0x1f243ce47998f82 0x1ea63ea87a88f3b 0x1ec23d7c7e90f5d 0x1fc43d947b18ff2) (w 0x1efe3f088008f67 0x20223eec7f51009 0x1f6440647f58f9a 0x663f680189003)) (q (w 0x25d2402c1c11319 0x2026160837b0612 0x20362f782650bed 0xed2408c45f07a5) (w 0x298a40ac37b0612 0x206e15d88198622 0x18ba40fc1c31321 0x16fa411c5ef101a)))) (q (q (q (w 0x4f2413c03b0072 0x3bc17b482b80de 0x1fc44358072905f 0xc6c18488789067) (w 0x223c18588748637 0x274026431b8636 0x20de4bf891a809b 0x3d243ac18501ed)) (q (w 0x1a542f7488f830a 0x2142b6497f8d1e 0x22c2b64b1b8112 0x2c7e1c686ec963b) (w 0x2c863048601125d 0x1ebc591c5850b35 0x2c9e4ee88be964b 0x2b04594c6010b35))) (q (q (w 0x2cb659189349657 0x232a597c1810279 0x2cc658f88cd1482 0x2cb4599c6011269) (w 0x2cd61c086ec965b 0x162c5164b27964e 0xec01b84f6945b 0x2ce62e185b6966f)) (q (w 0x12742fb880d0489 0x2c1c2f7480d811e 0x90c58385f09677 0x2cfe0f885be967b) (w 0x2d0614982970361 0x232a5a1c181027d 0x288c3d74b458c02 0x2d261218628968f)))))))) (q (q (q (q (q (q (q (w 0x2d2e1bd83550769 0x2d3624b84a1087d 0x2d3e2b385690021 0x206a5a8c2c105c9) (w 0xc544464b53869e 0x132c2754b55863a 0x2d663a6894a96af 0x49a5adc3e709b9)) (q (w 0x1bb44914b5996b2 0x34007876a96bb 0x234a42bc8570022 0x4944ae4b5f86f6) (w 0x2d8e06882f696c3 0x1ac25b2cb531149 0xe3c39b4b678b0a 0x180c4b4438f8722))) (q (q (w 0x106a1c8c59d1296 0x162c3584b698946 0x2db6154868a96d7 0xb525b7c1d91459) (w 0x3b417b4b71837e 0x2dd615483b496e7 0x2dde0eb81d51299 0x1cda5bcc4d10d61)) (q (w 0x1e8a5bdc85d1042 0x1c6a3d1c61700be 0x13244b14b7d89a6 0x13642cf4b7f898e) (w 0x2e0616c84d98d56 0x2e0e48c863b1239 0x16da5c2c6b31241 0x149c5ad4b878caa)))) (q (q (q (w 0x2e2e24e8abc9713 0x2ae25c6c1c30b45 0x192c1c84ab98386 0xfc10143918b0a) (w 0xbf44a885be971f 0x44006803892a3 0x2e4e06482d69723 0x17c25cac2bb06ae)) (q (w 0x16144804b978472 0x4a43b782309733 0x2e6e1f285a28edf 0xf6e26383db09b9) (w 0x2e7626480c309bd 0x1ca25cfc11f066d 0x137c2728b7f07ce 0x9f414181fe9743))) (q (q (w 0xf944fb84dc9747 0x2e962c2893093ef 0x2e9e04a80990409 0x101c5d4c3e509c1) (w 0x1e143a380e30186 0x2e425d5c7210e72 0x27d25d6c1f30832 0x24224fac0ed0a02)) (q (w 0x10c1004baf8986 0x1cb44b1872703aa 0x2ec606480c30e52 0x1c6c0b7874f0251) (w 0x2ed60d782449767 0x2ede48e86351235 0x22625dcc6451235 0x16244c44bbb96a6))))) (q (q (q (q (w 0x2ef620985be9313 0x27125dfc583131d 0xf9421249c58b86 0x22d431a88b69783) (w 0x22dc31d88b29787 0x2f1e2c288b4978b 0x13a25ddcbbb1161 0x171c3644bc9892a)) (q (w 0xc5c55c4bcb8a16 0x177e2ef82309573 0x13aa5e6c6451251 0x1f2a5e7c0a7099e) (w 0x3c3d9473f8e7e 0x2f4e007877c97a3 0x2f560b9816d0209 0x34008800f0f39))) (q (q (w 0xf842144bd79086 0x2f6e23c84be97b3 0x20125eec6150da1 0x89c2f84bdf8c2a) (w 0x2f8e0da82d897c3 0x2bf25f2c4271099 0x11dc4ae435786ae 0xd5a57ec5890b0e)) (q (w 0x7645a843578576 0x2fa60f782f497cf 0x1d625f5c1f50b7d 0x6042914bed8e5e) (w 0x2fc6226851a97df 0x11a628c84690a35 0x148a5f9c73d0461 0x130c2744bf5965e)))) (q (q (q (w 0x2fe61ac89de97ef 0xa9615286110d11 0x177a5fdc4cd09d1 0x2fb40c845df834e) (w 0x2ff62c1892c97db 0x108a5ffc3f517f5 0xd6455c4c0187fa 0xf3c23d83ea9807)) (q (w 0x163c0ea85aa980b 0x302630886d0980f 0x1aac274435b86b6 0x149c26e4c0b8b52) (w 0x182c5c64c0d87c2 0x25943944c0f87ce 0x12ac02f879292cb 0x304e31a86ea9823))) (q (q (w 0x3056019802f09d9 0x27c05185450b01 0x2e9e0e18ba6982f 0x306604d80990d15) (w 0x306e2ab85531721 0x249260ec78d0955 0x1ba460fca410c76 0x308e0e18a8c9843)) (q (w 0x30961e8849b0835 0x2f02613c9890d61 0xc4c5044c29807e 0x30b615083b49857) (w 0xe3e2998531071d 0x207a617c6090d19 0x31c0814c318622 0x67c12782309867)))))) (q (q (q (q (q (w 0x30d62628518849f 0x26c04a84291099 0x30e632a85b8986f 0x30ee0078011006d) (w 0xb5a4b3c58b12cd 0x88261ec0bd057e 0x13b261fc1ed064a 0x3ca620c4cd07ea)) (q (w 0xaf435840f382fa 0xd9c5ee4c438b12 0x256e0de895a97bb 0x216c007800d0f7d) (w 0x311e1cd8342988b 0x31262c0817b0331 0x1674625c6ad05a9 0xd8c2378c10989b))) (q (q (w 0x313e36886cf06ca 0x31461a282630695 0x222a629c1c31149 0x12f42c04c5581b2) (w 0x31661e6841c98af 0x138262dc4bd087d 0x100c4a64c5d818e 0x17342204c5f8802)) (q (w 0x1bc036862c98c3 0x31960e28a3298c7 0x1b5e30a83630dad 0x44a633c17b0335) (w 0x182400c4c6981d2 0x31b61ef895c98d7 0x6f40648c6f87ce 0x1df2638cb9d038a)))) (q (q (q (w 0x2400385cf14c6 0x199c37c4c738016 0x31de2618a4c98eb 0x1e2263cc3e51359) (w 0xaa440a4c7b94ea 0x31f635584e0902b 0x7fa63dcc7b0031 0x29543be4c7f8552)) (q (w 0x17042e78c818f12 0x320e0058009000e 0x8841128289056d 0x321603480250052) (w 0x258a643c3e50fa9 0x7da644c5870b12 0x322e2db85bb0cc2 0xeda646ca4f0fb1))) (q (q (w 0x6240894c8f8312 0x324e2ad80909923 0x1f9264ac1c30b39 0x12f42204c978826) (w 0x28ce0e18a329933 0x164e358859309b9 0xb624e2c6551389 0x165c2704c9b89b6)) (q (w 0x327e26a86b0993b 0x1ac22c9c5930d9d 0xe1c1724ca18996 0x329612085f09947) (w 0xe4e1c98aff0dd5 0x329e0e2835d05a9 0x1b42654c3590da1 0x2bfc3444cab86aa))))) (q (q (q (q (w 0x53451d4cad8542 0x51c51d4caf82a2 0x32c665783b70296 0x32ce236846f1489) (w 0x32d61508aff0d15 0x5261dd81490769 0x282265bc4c509bd 0x3b46464cb98632)) (q (w 0xd343724c8d81a2 0x32f602281029977 0x112a65fc2410121 0x330624983c38786) (w 0x1f643cc8c790fa9 0x1c27d85090a0a 0x168a661c00b0012 0x165c3584cc588ee))) (q (q (w 0x1dea663c4c509c2 0x13e4220477b8e3e 0x33260158025097a 0x91a1b3c3671811) (w 0x1b3a665c343051e 0x184c5c68ccd88e6 0x1c8c0638042999f 0x334e324873499a3)) (q (w 0x2c9266ac1bf12d1 0x171c63d4cd78c02 0x2c00480070b9a 0xae41808a0898f7) (w 0x336e1b08a0899b3 0x1f7266ec6ff0df1 0x152c4004cdf9416 0x2c06384df0986)))) (q (q (q (w 0x33863f080070012 0x31c6708cb70ed5 0x33860058009000e 0x1382671c2b91411) (w 0x1dac262852718da 0x36406988010a96 0x1ef43da801b05ce 0x6f4671835f06ba)) (q (w 0x1c3f08ce105b2 0x31c180800b0012 0x2002069c7cd0572 0x40406c8c6d8aaa) (w 0x34c1c383b10ff2 0x1c3f08ce3018e 0x1f34180800b0012 0x4740bb80f681a7))) (q (q (w 0x9c01280070232 0x172c52e843c8203 0x10465984290f52 0x1c5c4b187250e52) (w 0x13843f280c90186 0x1c2cb85830b0e 0x9400580090036 0x34c3de87b50056)) (q (w 0x6f40e281fb0986 0x942e88c9882ef 0x5dc35843b18056 0x5de3e682b90986) (w 0x29142d18afd0b3d 0x2bf63de87b50036 0x172c3c481db1399 0x1c21c844107e6))))))) (q (q (q (q (q (q (w 0xac012800b0012 0x87c14682b69933 0x76c3f285cb0b72 0x32d411981a903a2) (w 0x642fd8c99094e 0x2400380290762 0xc0403480250016 0x321c2c487cd0572)) (q (w 0x1dc438d85890b3a 0xf9c1ef87310e5a 0xd741af80c315fa 0x5dc16a82d90e26) (w 0xc043de87b50036 0x1c3d987cd0572 0x404196800b0012 0x40606987c109ce))) (q (q (w 0x60c1bd83450ef1 0x34407b817d05ce 0xc040058009000e 0x5de3e684e70572) (w 0x6a6180837b0c55 0x8ce4b48cb317b1 0x1021d8c3f909d1 0x108c212846f19aa)) (q (w 0x6c1eb83f5148a 0x10411943f58f7a 0xfd438b81b50372 0x30c3de87b50036) (w 0x2bf20dac2d705aa 0xf8427080c305a6 0x6c0da835d12d2 0x2e4a0dac4c30f7a)))) (q (q (q (w 0xec439a41b986be 0x1ef43da81b50e46 0x141c0dc87d50986 0xae406987c10202) (w 0x252a119c7cd0602 0x1ef43da82330762 0x40428387d50986 0xb9a119c0d30f82)) (q (w 0xae4180838501c2 0x1d5c39381b487eb 0x2bcc1dd81910eaa 0x6e41fa82330706) (w 0xc0408085070faa 0x1f3406987c10572 0x6d635987dc8203 0x282a119c6b30201))) (q (q (w 0x323c08a462b8a52 0xc04013802502ee 0x1f043e6838706c2 0x8cc3ee837701a6) (w 0x404284806900ce 0x2400380d30f82 0x21d408a41778016 0x9c01283b70312)) (q (w 0x139c28487cd0602 0x40400380d30f82 0x153c5a140d386c2 0xde41bd8779068a) (w 0x19c0058009000e 0x1f741bb80d30f9a 0x19c0058009000e 0x34e0bb87f900d2))))) (q (q (q (q (w 0x5de120839d0695 0x31b408086b301a5 0x34e003800b0012 0x782080c2990759) (w 0xa3c2f842338eca 0x1fe44ee87cc8eaf 0x9041a540d381a6 0x34e06987e08f9b)) (q (w 0xb52579c1eb0b79 0x2dc2508c35d1422 0x169c2744afd86ba 0x131429484de96e3) (w 0x2f6629486d29727 0x324a069c0d30f91 0x1c5a34c6d8ab2 0x280a5a3c00b0012))) (q (q (w 0x1ac263ec3e518fa 0x13e43f04c878992 0xa0413c83b49927 0xd3c51587129933) (w 0xcc2515c39b0fa2 0x34c17a82fd01da 0x32d41bc8a2a996b 0x1df435b80d303a2)) (q (w 0x28ae0058009000e 0x24265ac29503f1 0xada66ac3a10746 0x5b437642b78516) (w 0x338e25285ee99c3 0x86a672c3150f91 0x339e0f68ad7056e 0x1f64674c4c309d9)))) (q (q (q (w 0x16fc06883f30832 0xee2675c0d305f2 0x941bc82f31922 0x13da648c0d3004e) (w 0x34a676c0ed09fa 0x158c65f4cef85ee 0x30fe2e48c3e997f 0x33c606980250052)) (q (w 0x643ea8aa30369 0x33c43c485cf0ba6 0x2a8e00580070012 0x33c622e86590bdd) (w 0x180429487af0ed6 0x2444a98a0b0bf2 0x1f0435980e90fba 0x2c3ce80d30626))) (q (q (w 0x7a46428009000e 0xbfc17a82f71546 0x1dae0698ce50fe2 0x1e743b583110ef9) (w 0x1dae00480070016 0x4640bc85090335 0x2a8c11082f30226 0xc4418987c50f82)) (q (w 0x9c01280290ed6 0x1fc43ce80d300ce 0x1c00582ff19ca 0x2b543ec476b8012) (w 0x34c17b80d101da 0x2a8e1c587368fe3 0x31b2672c39b0df1 0xe6c37c82f5052e)))))) (q (q (q (q (q (w 0x255400c4c6d81a6 0x330c3648c7319e7 0x1c0c63687d10576 0x1c005879d06c2) (w 0x320c3f64c6d8012 0x2c3ce86c912aa 0x330c1f28009000e 0x24003800b0f3a)) (q (w 0x31ec3644c738fc2 0x1c63987a90a0a 0x31b43fc800b0012 0x33ca636c76b0fc2) (w 0x2c3ce8c6d0e16 0x6d43f08009000e 0x6d60058009000e 0x1a4012802919cd))) (q (q (w 0x6245744c6d81a6 0xd3c50483b70f82 0x1fe41cd87d10576 0x86c0e882f31396) (w 0x940148379056e 0x1e240698069004e 0x1c004867f18da 0x159c44740278016)) (q (w 0x1fe40c28c8d0122 0x1c0e881e91396 0x9c67782f501a6 0x34c63687890baa) (w 0x2c0048007036a 0x33aa013c67f0ed6 0xe641cb80910cd2 0x1ebc3bc81d105ea)))) (q (q (q (w 0xaa46118b5303fe 0x9c3be85d70386 0x1c0da80d30cfe 0x9e3b5800b0012) (w 0x13840dc8afd12c9 0x1ab42c4858708ee 0x263c4fb8b8d0d56 0x1ef43da801b07ca)) (q (w 0x31c5d841898386 0x1ed400d82d915fa 0x812179c1c30f7a 0x31c6688bb104ae) (w 0x70c3de87b50036 0x1cb24b2c3df07ce 0x259416e835d06be 0xafc15e89630e36))) (q (q (w 0x26741f383df05e6 0x1ea42e187890ae2 0x6c00381c30312 0x1ef43da800b0012) (w 0x2ba60dc872893ef 0x13943578b7f08ee 0x1ef43da801b09c2 0x1041fb84249763)) (q (w 0x25a4394872512c6 0x31b63de87b50036 0x10a44b187230081 0x31b4238847707b6) (w 0x2ec406180c70192 0x166c4c7825b037a 0x1f543c483e50b06 0x27dc3e285d10b8a))))) (q (q (q (q (w 0x1ed400d80270fda 0x1dac0058009000e 0xf6e0748090804f 0x12b2013c0270f91) (w 0x3444f349f7937e 0x279e06984ed139a 0x9421d84bd0fc1 0xe640484c6d8056)) (q (w 0xbdc17c81f50822 0x13b44f380d10fca 0x9c0698c6d07e6 0xff44f34c6d8986) (w 0x1f1411081ed0f12 0x130c63687d50312 0x9c3b580d3004a 0x1c00580290f3a))) (q (q (w 0x32443f84c6d8012 0x2ec406382d30f82 0x280c4c781bd038a 0x8943c4829d0b06) (w 0x6243e2822103da 0x34c012802907ca 0x2c00480070ed6 0xe5c0484189804e)) (q (w 0x1f823f8c0d30732 0x20040c487a91992 0x24003879d18da 0x279a3f0c0270016) (w 0x10443ec87890986 0x12cc21d83f3081e 0x24003802b004a 0x34a636c0270016)))) (q (q (q (w 0xa741da4c7399aa 0xde455c87c5044a 0x1ecc3b580250052 0x1e741a78027036a) (w 0x1f4400480070016 0x7a41ed87c08053 0x2d4c16b87c5018e 0x31b401482f705ea)) (q (w 0x1dac06981890f52 0x2c3ce834f0576 0x1f843e88009000e 0xbdc3f88028836b) (w 0x13b43f280d10822 0x6406983f313a2 0x2c0048007036a 0x16dc3f240298986))) (q (q (w 0x129c5b686310c76 0x89601580250876 0xa44e88c971001 0x32143be822507e6) (w 0x1c01381b50032 0x2732014c00b0012 0x31cc3c482f503a2 0x1c1f9840f0826)) (q (w 0x896069800b0012 0x8941edcc930879 0x1be2112c02b004a 0x125c63984c10afa) (w 0x10f42538b6d0c62 0xac012806b0876 0x2c00480070032 0xbdc2088c72881f))))))))) (q (q (q (q (q (q (q (q (w 0x13b44f380d10fca 0x1f64261840f07e6 0x34c01487f9044a 0x9c0da8c850efa) (w 0x9e0058009000e 0x9c3ea81890f91 0xa615e8962804f 0x6263da801b057e)) (q (w 0x6d61ec85870b3d 0x263a112c29d0d45 0x103e0e18a530d5a 0x13060fc82970ead) (w 0xbf22beca750031 0x624394475781e2 0x6c23a87d187be 0x14bc36947d58f7a))) (q (q (w 0x29224f3c3650fc3 0xd7c3ea4a538c12 0x267416e82d904ba 0xbca636c1c30ae2) (w 0x11d41ef89650312 0x25961fe8c2885e7 0x30a615181c103fd 0x31b44ce898f05e5)) (q (w 0x1dac3ce8c950386 0x24003877d0b06 0x34417e42f38016 0xd740e282dc933b) (w 0x1c9406a8cbc98db 0x6c394896912c6 0x41a639c7bd0f6a 0x1c8c3948045031e)))) (q (q (q (w 0xf9c1f283df0312 0x1ef400d86af09c2 0x331c29a4045818e 0x6c1f3871f0f2a) (w 0x2ec42cd41078f7a 0x6c0de8ba1020e 0x336c2c187bd0f6a 0x31c63680450372)) (q (w 0xc8c3cc876b03f6 0x34c01382f30f3a 0xb64003800b0012 0x1e740638c6d008a) (w 0xbcc0fd83230f32 0x34c0058009000e 0x2be2083c0270ed6 0xf6a0c4c4e11762))) (q (q (w 0x31cc2e588010826 0xf9c1f283df0f52 0xb640dc81bd0312 0x2c0048007008a) (w 0x1f14063802b004a 0x9608387e50ed6 0xd7c27083e70fa1 0x6c16c82dd0d5e)) (q (w 0x940e1801b8f7a 0x1dac63680c70ed6 0x17144e44025818e 0x9601287c88057) (w 0x11630a83630da1 0x13ba0c4c6fd0df1 0x1f64179c3f301a2 0x28ac33385bf05fa))))) (q (q (q (q (w 0x308c0ff87af03a2 0xe6c08387e50552 0x1ecc3b587130ef2 0xc8c3be81c3064e) (w 0x9c01287c10f3a 0x1c005800901a6 0x60465f8b4687b7 0xd8462389c71686)) (q (w 0x26a437e87dd06ee 0x19c1cd83db0fda 0x1de408387e500d2 0x70c19387b30e26) (w 0x1f043ce83230efa 0x240698027004a 0x1fb2034c0070016 0x254c15487dd0c32))) (q (q (w 0x17bc0e885f903fe 0x244334854d12a2 0xd1412081810a42 0x2c00480070686) (w 0x30a2048c1c301a6 0x3243ea82fd03a2 0x1ab464a859f191a 0x2441a682dd05aa)) (q (w 0x1c4c3bc81070fca 0xc8c3be81c30ed6 0xc9c3d980690f3a 0x34c01380250f82) (w 0x2460058009000e 0x17e42f7849d08c1 0x18c416a86ad192a 0x2d0c1a286e9069a)))) (q (q (q (w 0x1fe4033806b0122 0x1dac389877900d2 0x1df40e183270f66 0x943e0879d0646) (w 0x2c00480d3004e 0x254c3ee4067800e 0x1a62f785f90c32 0x176a035c66b1949)) (q (w 0x16e4208849b00d2 0xbb43f886690b7e 0x1de408387e500ce 0x70c19387b30e26) (w 0x1f043ce83230efa 0x240698027004a 0x1ac2033c0070016 0x6c26c80c90faa))) (q (q (w 0x161464a86050b3e 0x1df40e180670fd2 0x943e083230f3a 0x24003876b004e) (w 0x103a003c0d30016 0xaf416c4009818e 0x2adc3bc400b837a 0xdc15c82bb0fea)) (q (w 0x1cb200dc0070072 0x32bc2ce871b04ba 0xb6416e86ad057e 0x13840e1800b07be) (w 0x6dc4ae40258986 0x13aa033c1c1004f 0x2e8c2d5406981ae 0x95c4b4409183ae)))))) (q (q (q (q (q (w 0x34e5bb894b03fe 0x9e4c68805004d 0x19c013809101a5 0xf7c4ad40278b06) (w 0xe2c377406787ce 0x18ec413878881a7 0x199c2df41078c62 0x13661838a7087b7)) (q (w 0x4f2083c007020d 0x31c451d45ab82ae 0x215c2658a5c8ed7 0x1e56041807f0102) (w 0x24c3dd806705b9 0x172c42f47b58ffa 0x94033883f131a 0x1ed41a686e50bf2))) (q (q (w 0x2854293852b09c2 0xc543fe80930f76 0x13823dac0c70996 0x3543da843b07aa) (w 0x143c41d80c709d6 0x151427380a3013a 0x1fc04088570996 0x18441987950106)) (q (w 0x2ea23dec06500c6 0x1ed451f47c18986 0x13ac42b80d509d2 0x138429283d50a9e) (w 0x141c41d80c7142e 0x274040807f0106 0x1ed660b84c30146 0x187a3e2c00712dd)))) (q (q (q (w 0x1c4b6461f800e 0x1ce00380728f93 0x188a3e8c00712e1 0x1c5834623800e) (w 0x18a600386288fab 0x209a2a1c0070a85 0x1c01d47d9800e 0x1f960038b368077)) (q (w 0x22201cc0070071 0x1c01b4089800e 0x2160038084806f 0x2c6a3f4c0071675) (w 0x1c04347ed800e 0x1fc60038b48810f 0x2e423fcc0071679 0x1c5d64827800e))) (q (q (w 0x25460038c3a9067 0x2fea003c0071835 0xa9c39b495b8782 0x25be31988b492db) (w 0x25c615c830105c9 0x3c008800d0f31 0x16546254a2b9076 0x8c01085a2947f)) (q (w 0x3400887f4960f 0x28a258dc847001e 0x7ac2dc4a298c26 0x2d6259dc5c5166f) (w 0x146c28a8171028a 0x2d0e16386b0967b 0x1d4438d8989024e 0xa1439787391296))))) (q (q (q (q (w 0x124c0b880a90286 0x124e28a8c350dda 0x16dc2dd8661000d 0xa243514b47802e) (w 0x2c6a5a4c6610b7a 0x12145a485530aae 0x104c5878b4707de 0x2c3e25e85c3108e)) (q (w 0x2572268c4d116f9 0xb5c12d81a1057e 0xf5e1eb84db05ba 0xb445a3c5950d61) (w 0x9bc4b586289693 0x1c843d645e78bce 0x2d6612185f492d7 0x2df617c8cb505ed))) (q (q (w 0x22fa5c8c5fb0bc1 0x1d9c0ef4ba186aa 0x100c1c48bad80fa 0x27440fd86ef01a6) (w 0x219c2eb863b1396 0x16943fe80930e12 0x29b429085ee9763 0x15bc37486ed0c62)) (q (w 0x288c1bb85f910c6 0x20c365836112a6 0x1b9c03f806300c2 0x167c0de8bb097f7) (w 0xe1c42783d5087e 0x1bbc1f983fd1506 0x1c24433863b13a2 0x28c04e8bfb10de)))) (q (q (q (w 0x11025d8c58309ce 0x210a5fdc43f18b2 0xb625d8c6b71762 0x305a60dc59f0d5a) (w 0xfba5d8c85b1762 0x10fc2208c3b879a 0x196051809d00ca 0x190c32081b71299)) (q (w 0x1aac26686e90b3e 0x31663fe80930f76 0x26242cf81c31085 0x1eec32186411296) (w 0xf5437487fd0126 0x170c43385cb107e 0x16cc51e82fc98e3 0x31cc638843898e7))) (q (q (w 0x36406b80d5108e 0x34442f80a3013a 0xf540e18c1a98e3 0x20c639843917ae) (w 0x20fc051808100fe 0x27c08a80bb0b96 0x31642704c73813a 0xfcc5fb4c598176)) (q (w 0x31641ea843918f7 0x31cc42380e101be 0x274638883b022a 0x172c41f80a3013e) (w 0x34442f85c310ce 0xbfc1908a5898b3 0x27c04e80d118b2 0x217c03285cb107e))))))) (q (q (q (q (q (q (w 0x6dc38b4a599762 0x101c1ea87810b3e 0x133c26686410872 0x13ac37483f30d56) (w 0x20fc4338a5909de 0x107c03285cb0b86 0x1ff4051809d0f76 0x16da032cbb110be)) (q (w 0x2cc07b44ef8c62 0x20fa3c0c11d0236 0x7440f689691852 0xde414282fd1296) (w 0x24c3dd86ed0dd2 0x211c214846f0ffa 0x3fc06c80d701fa 0x2ec0a781151076))) (q (q (w 0xf941d884dd09c2 0x34404f809d0986 0x217c032884f149e 0xb8461340659762) (w 0x3f63fe87bb01be 0x88a07fc2bd17c5 0x28404e81ed0646 0x27403f878085c3)) (q (w 0x2bd408a43b1813e 0xb5c0d980bb043e 0x28404f809d09b2 0x1bfc60b4a598572) (w 0x29641b0886f10b6 0x20403f808317ae 0xec417f806510e6 0xec419684e705be)))) (q (q (q (w 0x296635b84e705be 0x199c34485fd10c5 0x15544294af58c62 0x2f8e09d85229763) (w 0x215a613c5290d9d 0x14a442d8c598a9e 0x31c6040807f0106 0x211a425c9ab1095)) (q (w 0x18042ce4c7393ba 0x321609d83489907 0x323617e820f05ed 0x2762648c2570769) (w 0x282618c8a09018e 0x1ca41c4838b19a5 0x2a9a649c6ed0dd2 0x296e1868a5b063e))) (q (q (w 0x3bc09f86dd14d9 0x2f5a553c07f00c2 0x20fc15481ff0386 0x2a9c17e81d103da) (w 0x211c1bc863b10be 0x296c4ee86ed0dd2 0x20c03288530a96 0x280a52dc08100fe)) (q (w 0x252c4c489690c1a 0x190406280bf0a4e 0x131437484e109ba 0xf943fe80930f76) (w 0x219c2bc8a5a954f 0xe2c5534a5b90e6 0xa1431886a510ce 0x1bb4374883b109e))))) (q (q (q (q (w 0x215c2b784fd09f2 0x284040807f0106 0x2a9e60b88730146 0x16fc2db820f0bb5) (w 0x283c42f89f1192f 0x20ec0898507109e 0x2742708a090176 0x293c06886b7013e)) (q (w 0x329626184e907e6 0x1ba42e5863b10bd 0xc7c0638025107e 0x213c283843b1076) (w 0x32941ea83e507ce 0x27404987bb10ce 0x130c27483f30ffa 0x1a9221dcc170146))) (q (q (w 0x214c5eb843b13e2 0x1fc0418aa70a96 0xd3405180a10102 0x151643985450dca) (w 0x2ec3338c970225 0x283c3e080d110be 0x1ef43ca884f09d6 0x132c5eb8a4b0f6a)) (q (w 0x153c5d8810d10ae 0x274040807f0106 0x1e5635b809f182e 0xef22a2ca650a8a) (w 0x1b8c1da47b58552 0x1acc3ca886a8dc7 0x3f406a8baa8f2b 0x19040b9894b1312)))) (q (q (q (w 0xf1c37486ed0c86 0x1ff404987bb0b06 0x3f626184e909d6 0x3f42ce82cd1471) (w 0x2f5c30c88670876 0x20403f8083021a 0x21ac2a285f9182e 0x3f63ca88730d66)) (q (w 0x20ec4278a8518f9 0x3f442984fd09f2 0x3f62a285f9182e 0x29a2086c38712ed) (w 0x1bfc52d43c7993a 0x3f4384870710d6 0x10ee1b183b481fb 0x137437483df0925))) (q (q (w 0x14a4262849389be 0x15542a5887310ae 0x20403f87bb0106 0x3f443787fd0126) (w 0x1eec249454590a6 0x151426187fd0126 0x21cc3828a888927 0x124e07e886f0926)) (q (w 0x5d23cac0fd1541 0x35e06b8ce10716 0x5d61c4864f0dd5 0x1ff404989d31296) (w 0x1ef454b885e8f7b 0x25a43a8812b01ae 0x26ac23a825d0e3e 0x31426e86d30d9e)))))) (q (q (q (q (q (w 0x19428784df017e 0x1c2c382886b10e6 0x24c3dd879510ce 0x20ec27380fd10de) (w 0x31624985450986 0x3f4437852918b1 0x35e03f80810106 0xe2c4a540c5818a)) (q (w 0x4ae3fe80930712 0x314439857900c9 0xd8c60440c58a8a 0x21bc3858a788927) (w 0x21bc5eb895301fa 0x1fc040808301fa 0x432062c0c510d6 0xd2a086c30b0572))) (q (q (w 0x103c41f4795835e 0x31c08688471486 0x1fc0408bd70626 0x213c53a885f0106) (w 0x31460b85051076 0x190c37447c18a8a 0x14c44b4894b1487 0x1eec50b83670a66)) (q (w 0x1a44da87fd0126 0x151426180fd10de 0xb2c35843679076 0x1e0c20380030b0e) (w 0x18ec06a873900fa 0x13ac27483810712 0x24c37686e9149a 0xd9c034841f0ffa)))) (q (q (q (w 0x139c3e0850f136a 0x31460b84c31076 0x259442f43678a8a 0x173c2e0884f107e) (w 0x1f062a2883b0a0a 0xe3c03e80d50595 0x1a452684eb036e 0x16745ef85710d9e)) (q (w 0x217c41f86b1136a 0x143c2e18a7b0ba2 0x1a9435385f90f82 0x1bb43748631050a) (w 0x24c3dd836710ce 0x21bc3fe80a30142 0x130c41d84e701fa 0x2860628c170a8a))) (q (q (w 0x47c1a689c71095 0x31c442b8c3517b2 0x20403f80830a9e 0x28443980fd10de) (w 0x130c41d8a4d108e 0x2ab442740a18a8a 0x28460b80a38a0e 0x452062c0d71762)) (q (w 0x28ec27680bb01a2 0x35e04f809d1506 0x28e05080a31761 0xfcc2df820f03ed) (w 0x3dc33384ed0026 0x281c08a886301a2 0x29641d884df0176 0x274040807f05be))))) (q (q (q (q (w 0x6de26184e7013e 0x34417889ef09d9 0x2ec08a811d15ea 0x27c04e82a909be) (w 0xb2e0db88470986 0xb2c41f83b305c1 0x217a0dbc1b7108e 0xf5405181b701ae)) (q (w 0x219c07e886f148a 0x130c381886b0e0a 0x28e06280a11762 0xee2062c2a112d9) (w 0x1d4c394819106c6 0x3f443780930f76 0x21bc63880a281af 0x2cc06740a381fa))) (q (q (w 0x274030811d0236 0xc9c63941b7813e 0xe2c37641b7836e 0xbc605188730597) (w 0x21cc0508509036d 0x2bb453641b78146 0x211c076811506ee 0x19442989dd0dda)) (q (w 0x27c04e806300c2 0x6dc43580fd0142 0x3102030c0a310e6 0x1ce438b874701c6) (w 0x24c3dd83890256 0x2e8c5f640638ffa 0xaf403186eb076e 0x13840618b4905aa)))) (q (q (q (w 0x254c299853107ae 0x20fc5eb83611416 0x1eec04188470646 0x1ff4049808100fe) (w 0x130c17f89b501f2 0x13f44298507109e 0x28c43982f100c2 0x18e07e886f0142)) (q (w 0x14c457f8a110e6d 0x24c3dd8a0b0572 0xf8426e40658ffa 0x194421407f8a62) (w 0x18c1c386eb1962 0x3f443782ff136a 0x130c051887305e2 0x28403084fd10a6))) (q (q (w 0x1b4412b83bc80c7 0x18444fb406586c6 0x2061fe86d1084e 0x171443382a701ad) (w 0x217c56b82e106f2 0x20fc02088470102 0xd8c032831d061a 0x1d4c3c687290322)) (q (w 0x3e404987bb0e46 0x21ac17880fd10de 0x214c0518873036e 0x184283884f09fa) (w 0xb82031c0630142 0xc3441f88470b8a 0x9f443383bb063a 0x644375885f0c86)))))))) (q (q (q (q (q (q (q (w 0x1cd43ac812b0f7a 0x18c022871f12d2 0x3e43fe80930f76 0x6dc43589b505e2) (w 0x28c43980fd10de 0x18427e88530986 0x14cc36940638142 0x18a040c36500cb)) (q (w 0x213c261808100fe 0x18427e850710a6 0x18607e886f0142 0xb5a031c4cb141d) (w 0xeda041c3610572 0xde417e40938296 0x27e31a8a48813b 0x1ca2050c58314cd))) (q (q (w 0x9741de40a38c1a 0x3d45be40d784ae 0x186030885a81fb 0x2c42095caf909b9) (w 0x160c2cd41b78572 0xb864b5865284fb 0xbc62c4819d0b39 0xaaa1b3c2b905d1)) (q (w 0x9ee1db83bd04f6 0x17c2155c37b145d 0x270421c438f8486 0xdae3bd836a8763) (w 0x25c21d9c36105ad 0xd5440a43b9870e 0xf8600a813c87af 0x29c2287c7611295)))) (q (q (q (w 0x15161b085338602 0x270a308c00f104d 0x7b4494476180c2 0x1acc467477b9142) (w 0x61417e47bb91a2 0x4400787d88f7b 0x27e43e0c061001a 0x3400887888ffb)) (q (w 0x3ca413c061001e 0xa3c5da40f3816e 0x177e12885de9077 0x28c241fc6611675) (w 0x129440648438b16 0x211e1888afc901b 0x2dea425c5851721 0xc45bb484f8fc6))) (q (q (w 0x216e0198c5e90a7 0x19d2033c02100cd 0x3192339c673011e 0x177459546758c0a) (w 0xe401b82fc90bf 0x2d3c007800d1636 0x1842431c0610ad2 0x219e14b861180c2)) (q (w 0xfba435c1831301 0x107421e843f08fe 0x223c507801511ee 0x1b0435f83270092) (w 0x24ac17a82fd064a 0x18435989070986 0x4400687dc887b 0x13aa21fc061001e))))) (q (q (q (q (w 0xae4358486f92f2 0x219c21e87bb10e7 0x1adc37c85590ab6 0x1c0c49585831176) (w 0x1acc2aa89070986 0xe7456186b0887b 0x15640c3843f0742 0x241c26185831176)) (q (w 0x24ac21e86b30aaa 0x19b437c443d8d66 0x5841bb47bb8742 0x184120862892cb) (w 0x25b60f482f492d7 0x257a4e0c23d0685 0x24824e1c4c7037a 0x242a21ec6b3087a))) (q (q (w 0x25bc45949ef8a52 0xa442fb496f916e 0x184006895093ef 0x27e605b813c92a3) (w 0x1522517c60911c1 0x70c4484a3180da 0x22a416088a69497 0x17342828436949b)) (q (w 0x296622f841a886f 0x2f5a52dc5851651 0x2996252855b0cca 0x19b42948a071169) (w 0x29945eb88af116e 0x27c445e855b0a9e 0x299625286b31176 0x904533ccab1151)))) (q (q (q (w 0x299a536c6b31176 0x29b42fb85210692 0x22dc30486d1069a 0x15445eb86b31176) (w 0x2cd44544a6d8a9a 0x309c4574a7192d6 0x290445a8a6d14f3 0x22ec53288b70c12)) (q (w 0x29742db4a6d8d66 0x29942618a6d0b82 0x29ee50788aa94db 0x29ea541c4c3097a) (w 0x29ee26186a70b9a 0x17c44538b6f1169 0xa2c35f869705ea 0xac44468289050e))) (q (q (w 0x22d234bca75116e 0x25ac5334a859436 0x1a5c34f85f9150a 0x22ec53a88b70516) (w 0x154453c46978d66 0x299e35988bb0bf2 0x2f5a53cc54d14f1 0x1a7c2fc8a7914ce)) (q (w 0x1c2c5418a7b0d2e 0x1acc45d8a75116e 0x1a5e5328a6d1166 0x1a5c2e68a511155) (w 0x29b44598a75116e 0x14a44d588a88d2f 0x1be45eb88af073a 0x1c0c2ac855b0a9e)))))) (q (q (q (q (q (w 0x22ec5328697117a 0x179c04346978d66 0x115c099813b00e6 0x210a2f3c06108be) (w 0x283445d4a6587fa 0xddc1a14a678d66 0x29e6250876094db 0x29ee0c385b90b6e)) (q (w 0x1a5c457854b1159 0x22b2541c8b10a52 0x2a2645885550d2e 0x2a5e34b85571159) (w 0x2a0e3598a831175 0x7d42dc4a6794ce 0x22b42a98bd69543 0x1a5e4588697152e))) (q (q (w 0x29ea54bca911151 0xa445eb4aa78b82 0x22d42f785f1093a 0x22ba57ac18714ce) (w 0x130c26288ad0abe 0x22ec54186ce95f3 0x29c445a4afd8d66 0x2bd454488bd14ce)) (q (w 0x229a538cafd0bf2 0x22f435d82f713ba 0x2f5c0c28af51512 0x17e42f7849d14e2) (w 0x1aee53388b515fa 0x22ec5418a570689 0x2f5c0c08af50d66 0x17e42f7849d14e2)))) (q (q (q (w 0x295e53388b515fa 0x22f452b8b1f1151 0x97c15a4a579512 0x1afc19286a11507) (w 0x1aec52b88a705ee 0x12745388bd7030a 0x17bc2f88af5116e 0x22ec57e85f90c12)) (q (w 0x1aee53388b50d66 0x22da52bc18705ed 0x196c45988bd14ea 0x1aec34b866b0cda) (w 0x12234bca67116a 0x1a7a35dc061042e 0x287a533c5f9094e 0xabc3524a718986))) (q (q (w 0x2bd62e886a89513 0x1ca464c81a317e5 0xcd423b81450bfa 0x32ac1ad8b51066e) (w 0x68e1aa82c11356 0xd6e1b182a70769 0x2bf61d183a117ad 0x22a41608af916cd)) (q (w 0x229c0c38bd7073a 0x13a44564b1195fa 0xfcc1e884610abe 0x16fc54c88b2963f) (w 0xb043b08af9163e 0x2bf4453839d1152 0x22d42fb85f108fa 0x2f5c14886f71622))))) (q (q (q (q (w 0x15644584af9830e 0xb045b34af995f2 0x2c4632288b495fb 0x2be657c8a3d1179) (w 0x1a7a58fc1330691 0x5f44fc4b298e12 0x2cae07782fc93f3 0x16e24ccc5cb1331)) (q (w 0x116c1234b3b8b92 0xf44230445b802e 0xa441224b498936 0xdec1868a8a969f) (w 0x3400887789517 0x9123bcc061001e 0x9162fa85ef0526 0x2d460ff83af05a9))) (q (q (w 0x16e2584c1871611 0x18417c85bb10d6 0x1840088bd290d7 0x18430f85f096ef) (w 0x68e18681a296f7 0xbf25c8c3871275 0x211a5d5c6f910ce 0x211e38b8969057a)) (q (w 0x2ec6030801117a1 0x2dca5dac3131879 0x9b40e64bd18646 0x2fb62c28c8297a7) (w 0x44007803b0b79 0x2fce0308611001a 0xb52604c4110b79 0x305e0e2898d04ba)))) (q (q (q (w 0x167c0a684750e59 0x1ca61ec2d505b2 0xd0c1a2823b0266 0x1843e24c4180c2) (w 0x187e030861e8f8b 0x1ca3e4c0610f91 0x1844c0407380c2 0x12e030804a9303)) (q (w 0x1f42024c0610091 0x18431147d180c2 0x1f5603087d48c47 0x150a314c0610c51) (w 0x184569454380c2 0x46030801095a7 0x3a006c0610019 0x1843f4400f80c2))) (q (q (w 0x1fc603087f08fd3 0x20ca3fcc0610ff1 0x184003483380c2 0xa4c32c8b76800f) (w 0x32030c5ef0bea 0x324262cc6590cb6 0xdb40394c5f84ba 0xe0419a4c6586de)) (q (w 0x31ce33886f898e3 0x68a641c23f001d 0x2da42dd41a386f6 0x17ec4804b698b72) (w 0x2c161b68b049923 0x329619383250091 0x1a6e34d869504e5 0x2b1c37c866312a1))))))) (q (q (q (q (q (q (w 0x32d63258cd2995f 0x32f6026850d0231 0x32fe337867112a1 0x330e0fa83a105e9) (w 0x40e190803f0205 0x20021dfc3bf0899 0x331e008800d001e 0xad2664c75f0e59)) (q (w 0x9ae353869f04d6 0x12940c38299001d 0x3400887b099a3 0x335614586a499a7) (w 0x1d5a66dc4170b7d 0x336c01b47578746 0x1d5c17e8b2b197e 0x2cae20b803a8eaf))) (q (q (w 0x302265fc4f505f9 0x7a417d4c098cde 0x339e0f482fc99b7 0x622675c77704f5) (w 0x13d459f4cef8cca 0x1d5e0fa82fd0eae 0xd2c5848263048d 0x17f45244cf38302)) (q (w 0x39e073833099eb 0x2d825bac31d16e9 0x131447d41218242 0x25425b0ca4509ba) (w 0x137267bc6590cb6 0x263c5ce84e51386 0x334e0078cd29387 0x8060e183110401)))) (q (q (q (w 0x33e649585291219 0x33ee0be80b701ed 0x1fa267ec2950759 0xb923f4c07308ae) (w 0x5841a44cff83ba 0xdbc0394d018266 0x22dc50e88b49a07 0x24e450e89329a0b)) (q (w 0x342659089529a0f 0x2402685c2b912e9 0x167a686c903143a 0x1c3c3724d0f8b0a) (w 0x148c2a6833d0d6a 0x344e53a89189a23 0x34462b183751a21 0x24bc44f8a33116d))) (q (q (w 0x24cc516892a9a2b 0x1acc34b8d091282 0xd040e781b103a2 0x171c2e98b590a46) (w 0xfbc1ba83ed00e2 0xd066888563002e 0x344649383fd11e5 0x24ac4518a551175)) (q (w 0x240c68888429a2f 0x344649d8927125e 0x346615a870d0d49 0x226a68dca6f1149) (w 0x29bc44e4d1d94de 0x346c68e86ef0c8a 0x347e560837915f2 0x347a690c1b30b3d))))) (q (q (q (q (w 0x22f268fcb590ac6 0x174468f4d1b9a36 0xf541ba83ed0b86 0xfb21a0c341002e) (w 0x2f344984d1f8b9a 0x2cb65968940979b 0x70c44e4d23947a 0x34962cf885f116a)) (q (w 0x158c1d54d279582 0xd061a0808f011a 0x2212694c4c311ad 0x240a695c8b7135a) (w 0x56c0674d2d8986 0x22aa08cc1190236 0x22cc45688b513ca 0x276e15d89da9a5f))) (q (q (w 0x34c66838b210b35 0x23820aac1550279 0x239c46e8d3394ea 0x4f42914d359776) (w 0x348269bc1870026 0x18cc56e4d399582 0x24b449a893b0552 0x34da56ec8a51282)) (q (w 0x5c1f7837500de 0xa6414885f09a6f 0x238c65c887a9a77 0x2e0e5c186ea9a7b) (w 0x1bb469fcd0f1269 0x350611e81b10366 0x350e49a8a1d1275 0xcf42914d458dda)))) (q (q (q (w 0x24cc2fd89389a8f 0x1bb45964d499642 0x1d841ce8d409a97 0xdd45ac8187001e) (w 0x34dc1a0837907aa 0xe741cf800e8683 0x350611e81b09a6f 0x15c2278c4f10835)) (q (w 0x22f4452892d1666 0x10ac1e683ec9a9b 0x354623f86a49a9f 0x354e218847f07e1) (w 0xfb41f880151055 0x355e59086d09aab 0x25ce49989731271 0x1a941bc86f51a95))) (q (q (w 0xa2c14c8d5307aa 0x356e6a785be9ab3 0xf546ad8ac11a61 0x5526adc2950532) (w 0x35646ad40b5816a 0x55c1f083ee82ab 0x1bd41f0c6e5159e 0x292c2cf4d598116)) (q (w 0x1c245608af91776 0x351435285c30ba2 0xa646a9837907aa 0x5546ac8d550516) (w 0x55604583750a46 0x44006882b07dd 0x442a78c449057 0x5540c383ab0ac6)))))) (q (q (q (q (q (w 0x35661ea8d4a82ab 0x356e18a8301119d 0x1b946a2870916b9 0xe74291833d1ab2) (w 0x5541ba837907aa 0x335e66b87ae867b 0x158c008800d087e 0x626aec18707aa)) (q (w 0x346afc7af143a 0xde46ac4d618022 0x35661a0833d1aba 0x4ec35f803716f9) (w 0x342449046bf8a46 0x3400c4b7d8d2e 0x351e6a386e49a13 0x346a6aec7e50fd9))) (q (q (w 0x226b1c9350b0a 0xde45ae4d658622 0x35646a386f50e12 0x35826b3c15506ea) (w 0x1bd40c3870f0a9a 0xd041ea8d671a8e 0x5541ba8d59067a 0x5546ac8d470d72)) (q (w 0x11fc25f415586ea 0x2874470433d8862 0x1914495447f91be 0x28ca6acc9331a8f) (w 0x2dc07a4a338c02 0x22a45258d0e81eb 0x4400687e49ac3 0x2a3c49647e58aba)))) (q (q (q (w 0x22ca6b3c90911f2 0x2eec23f4b119622 0x35ae52588a89ad3 0xe926b6c0110f7d) (w 0xbbc08e4d6f811e 0xaec52f4d71822a 0x2424528892c94bf 0x18ec4704d7391f2)) (q (w 0x2f0c45e4d7591ba 0x238c59a893e9787 0x35e633c87c09aef 0x23444958b6f1145) (w 0x12745f14d7b9266 0x1bb43d84d7d801a 0x360614c85ee9aff 0xdd46c1c82b0a45))) (q (q (w 0xdd40c38d81101a 0x361e15d82d69b0b 0x31126c4c8e7117a 0xd046c24c458022) (w 0x25240434d8582aa 0x446bf4d8b8532 0x362c2f786f7094a 0xde41ba818717c6)) (q (w 0x5566c281550682 0xd066a486cf12e5 0x16fc1458ac10d4a 0x1bdc2b187610022) (w 0x25ce29281870dea 0x352a6bfca45120d 0x353c1bc83d512e6 0x25ce0aa89fd1aa6))))) (q (q (q (w 0x2b043708d2104e5 0x1d84148828b0b7e 0x1f4437b85630022 0x1b6c3524d21830e) (w 0x24746108d3e8db7 0x13dc177821b0366 0x23c2b685bf0516 0xe9c14c8295030e)) (q (w 0xa2c2df86db0bae 0xeac29c8299052a 0x25cc3598d21030e 0x27f41f88433086a) (w 0x120c1ea8d4f1aa6 0x16fc56042ef82aa 0x3c0068cd6874f 0x335236dc43f0022))) (q (w 0x2f9c4514c218532 0x2f9e47288d11256 0x60c0bf80b90109 0x335e5dd88da99ab) (w 0x27f400b880d0021 0x55428e8d81030e 0x2ef85de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,1013428125336658082),(4,328793562680729625),(5,30789882634260),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,9408713264989821378611),(18,1764757819330583718820398099382276),(19,1148594558451811162241908863297452767048679428),(20,117570471166459235906142212),(21,1085498367583641769),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140366901257),(34,1024045),(36,11275534473),(37,13423018121),(38,13423149193),(47,15089778950057228369924),(48,596758434229790089760484769832),(49,56630956449865),(50,8389099549),(51,20855925909872747059740678),(52,47834258989081),(53,1062978720179380399),(57,13691617436),(62,14942214005766452543494),(63,68724980293705),(64,1024029),(65,562980743438311444),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,3800470662737129971748),(73,418868854232907805),(78,100616455241791),(79,572019282331656233),(80,60480052191273),(81,117269973957713831009583108),(90,102265185853589),(98,2292105426830165765949484571869188),(101,10182836931263069331474),(103,10470203538),(105,8523726879),(107,59927142178848),(113,10256632915856673923090),(114,10256777031044749778962),(115,9150418327107590611091),(121,100065961246871),(122,963857192078999703),(123,963870386419851410),(126,4665484102794038307563252797866130),(127,252230718942634004),(128,1144045709810909342),(129,4464440851152175808532),(131,7158066364011812626543),(134,572004985123282969),(140,7969822186296669520008),(144,15121510078609214046209153087049875460),(149,7248511044),(164,34088618950685),(170,8707912662465063198911),(186,8523669551),(187,1148547110146531482),(196,1148557009375576254),(200,1297054836638056472),(204,88521290514584),(205,123156108132508),(209,37783396483962196598063108),(212,32439284441120),(218,4899495972),(219,391847256133115929),(220,30789882757149),(227,10773132750418941878306),(229,11275640994),(230,11544076450),(231,11544101029),(238,2089281327771555914135819929124868),(239,10846928735012546469922),(240,10847144907794660253730),(251,819750800968704162),(252,1035923583082487970),(256,29139809910792),(274,8892402629997261094961),(281,14647174186978827886626),(290,8707921659766498492578),(295,1342130966160039973),(304,1400997),(309,77380144857964063808143528),(317,91882494631631095138156576),(318,7248601156),(338,563012083210625065),(341,32439351566358),(346,97318457409704),(347,131954214576300),(357,1040415),(368,2555858464789129534723152861593606),(375,8707912661913830940858),(376,7248076835),(377,13355901015),(397,100066833662009),(414,1049461872507076805),(416,9298240005709620805700),(427,418867204697006109),(429,563012079989489709),(435,252231819259592726),(437,2515206976177037316018260806860804),(441,16912982202),(442,1663173),(455,1071986469458370723),(456,172881887604689214683500412041150859362308),(457,571987942693027887),(458,8523276319),(467,1071985367463542883),(468,1040435979809480854),(472,534852968530378137405884260450),(473,562980743304069140),(476,69822679785510),(479,12175729348854992699467),(481,12175256455500821782597),(483,29923939553720879986974740),(491,563012079788154921),(493,1148547113099509926),(496,633901773380059429066960519323),(501,112163609419970),(502,13423386818),(503,13691822274),(504,13691846853),(506,47832447229983),(514,12027664488512367419458),(515,12027736546106405347394),(516,12027736550504854511682),(519,328793562680729620),(525,963883583378350274),(526,1035945575865442498),(539,75264524615078472987492548),(541,562984042040262701),(542,140204444532860),(543,1135020367473262716),(556,986402131136774339),(557,7637866384454172639403),(564,50033282621466),(575,1080992565912174650),(576,9445818464106941358256),(585,8389533741),(588,9445818463007429746864),(597,1513254010252525640),(598,1513271052884099148),(607,1008921229322191048),(608,8707921675158453280930),(616,14647124667723489001476),(620,544968543952085028),(631,127558852591727),(632,977394382260461762),(647,13466474479869688414214),(665,32989040255012),(673,139103322218668),(674,68723168157732),(696,59380540547113),(702,8855310942778535436391),(713,68725651423282),(725,851282594758877330),(751,1342132618984276011),(755,586854611093760847591421329563),(776,113261375971486),(783,139104127639708),(785,139104396091548),(787,138554573168874),(788,1071985916682657962),(789,8389353525),(825,1144046262788374758),(826,7181082669),(843,2039860),(845,77682376290325531360313508),(861,101716705083529),(863,338959955884130913937631179519365517476002),(875,8389361709),(877,9298212968723794608196),(881,77380660803779994600276016),(905,66524413337636),(906,1040435979809530006),(907,14499438098204019703812),(908,14499451609002901815300),(909,14647012050793696116740),(910,14794586003383372529668),(911,14794631044877875544068),(912,15089787958356128956422),(915,3252489),(916,14315015698961427202052),(917,188180185373013794954013704196),(918,14610163604140780027908),(919,14794640053176776130566),(920,14942204997467551956996),(921,3186967),(922,14351918195407746891782),(923,1582216129875072045039775274549252),(924,14610172612439680614406),(925,3186983),(926,3186987),(927,100063678734341),(928,3219733),(930,3219749),(931,3252503),(933,3186971),(934,3219739),(939,77077802691061419808841903),(942,3219787),(943,3252517),(944,113262516822174),(946,3252519),(948,3350823),(949,227807263910975982060196380676),(951,17614096474918247351157474233877225490),(956,927843789497942074),(957,9150409311109021220904),(958,873790697559441448),(959,3187015),(960,534854781291855223646099546248),(961,3252551),(963,3187019),(964,1035934577795940454),(970,855786744746107034),(972,873787398353469464),(974,106663500726324),(977,2515296122368746694291070814126084),(978,3187055),(980,900826588974825544),(983,1053948976305422442),(984,1144020968852832382),(985,1116999371088609400),(986,508939747000131616),(987,16107577515),(989,1153061708111470767),(990,104465886920863),(991,123158322757778),(992,1071983718733037726),(994,1139541013624758459),(996,1071985916615409820),(998,1058450378587496602),(1000,139103053766828),(1002,132507057873052),(1004,1071983717927633042),(1006,1135013769598091388),(1008,68725584134173),(1010,8080646800013473890462),(1012,8892402629446632571036),(1014,9371954913421747830930),(1016,1071985916682657955),(1018,873798394140835894),(1020,8892402629444485013660),(1022,8781695141206379839646),(1024,963876983758012502),(1026,59380540481577),(1028,56628808704041),(1032,1058466322244468931),(1034,508939747201572905),(1036,32988906012713),(1037,32989308690473),(1039,562982392772861993),(1041,9298240007917838893258),(1043,1035941175671111782),(1045,7600945869761186873499),(1047,968378385838825619),(1049,69823399079013472785457310),(1051,1053968771675201647),(1053,102266125508775),(1055,132506654728361),(1057,69826169856070),(1059,65299866919487974748890956681046966276),(1061,62129789821002),(1063,569483248557709473859642834972),(1065,2089281327771039405301756061679620),(1067,981897980142665818),(1069,2089303612203088261587729672962052),(1071,126452226678852),(1073,9408807864774205751350),(1075,131405465313438),(1077,8560329686730864517286),(1079,2089303615528815001277610695196676),(1081,53881573138485),(1082,117659959222418),(1095,117657945956498),(1185,12214804537),(1186,972895730301067417),(1187,65288746528717261354745992),(1188,1071986469458452675),(1189,14462598659850004201478),(1190,1582191371073917402547305542893572),(1191,15034024005),(1192,113261375897751),(1193,8389492789),(1194,8389533749),(1195,69826370822199),(1196,2761035),(1197,5839036483),(1198,1541626551262151142884897198227460),(1199,12629004730225485405573400152579817476),(1200,1062978719374139562),(1201,14351864145614343290884),(1202,138551150084245),(1203,62129588461606),(1204,14499483139698522718212),(1205,1071985916682657967),(1206,855785096552505513),(1207,1080992568865316916),(1208,34088551882790),(1209,76171034552894849522639039),(1210,3800308533151081578537),(1211,3210012722792375926809),(1212,2089303614319446410256819423412228),(1213,7010609527555657932954),(1214,1067474072664383642),(1215,1157557611157856458),(1216,131404995747998),(1217,8389484597),(1218,62129789820970),(1219,1071985917487964323),(1220,1769969080590188548),(1221,6577414194),(1222,7248601124),(1223,6577266724),(1224,562982392772861988),(1225,745477),(1226,56630687973455),(1227,56630956449871),(1228,1040449724912836774),(1229,30789882757125),(1230,104465886920727),(1231,843781),(1232,495452590436900937),(1233,279255616047169578),(1234,1121496923871953046),(1235,1040432681274646678),(1236,1153061708514517182),(1237,8389361723),(1238,47833319645209),(1239,77380144857966263972520112),(1240,712709),(1241,8523751503),(1242,69824827506767),(1243,68727060881444),(1244,139650796011694),(1245,1884165),(1246,5),(1247,8523489359),(1248,855787295844196515),(1249,16284909118237706773332317397737062404),(1250,1085496718316462281),(1251,1148521271623344282),(1252,1071984270166646953),(1253,69826572509222),(1254,6912786470),(1255,7382818886),(1256,69826572509254),(1257,8523669583),(1258,986392784549527699),(1259,8389533788),(1260,4563820564),(1261,562984042241630234),(1262,1040439),(1263,8389533756),(1264,8389533755),(1265,495452590436966473),(1266,508965588677877833),(1267,8389353501),(1268,130857454854183),(1269,8523726903),(1270,128651249950725),(1271,123159933067357),(1272,1958015),(1273,9445818463007429755055),(1274,1040449724912951449),(1275,1071985917487997103),(1276,102265051635863),(1277,77380144830941916288123055),(1278,14832672962),(1279,1085495069048692899),(1280,70126220762173494508462216),(1281,7248560201),(1282,279253966913970198),(1283,68727060914268),(1284,544972942334140441),(1285,8389361717),(1286,8389484636),(1287,56630687973449),(1288,279253966779727917),(1289,117570471166459236979884036),(1290,50583038238745),(1291,50583373783065),(1292,34088618926117),(1293,8523702375),(1294,7584178244),(1295,53881573171255),(1296,7584178249),(1297,8389484604),(1298,876621),(1299,205521017735412419855581757444),(1300,68726054035529),(1301,927837191354384408),(1302,69826169856038),(1303,1080966173539803194),(1304,1135030266232406189),(1305,68726657818665),(1306,1044962120432017571),(1307,1071983718196240547),(1308,6577381426),(1309,6174728212),(1310,1564799),(1311,490946789235949621),(1312,8523751531),(1313,8523751471),(1314,6174728260),(1315,6174687305),(1316,62129789829161),(1317,837761893560393765),(1318,102266795622451),(1319,712726),(1320,6912925769),(1321,68727060938793),(1322,56629412667433),(1323,101167351980182),(1324,71032472540147332377280711),(1325,8389484612),(1326,13355376722),(1327,34088820318234),(1328,60480052191267),(1329,270246767524986921),(1330,572015983461064777),(1331,9445818464106940571729),(1332,252230719546621977),(1333,15905603652),(1334,9298014799894695723164),(1335,53880633597993),(1336,53881908715575),(1337,62129588461638),(1338,8523751527),(1339,628946084214071732560241180846),(1340,109414226124958),(1341,130857454854335),(1342,68725651234869),(1343,68727060791356),(1344,68727060840516),(1345,97318457401512),(1346,128651384119348),(1347,463918595878494230),(1348,77380144857966262831407277),(1349,164713781164942721221413779886719528648708),(1350,7584178212),(1351,60480052453449),(1352,8523726907),(1353,16040058942),(1354,1071984270166532259),(1355,102263105110068),(1356,6912884786),(1357,12818833518),(1358,5369307206),(1359,129758144053359),(1360,1071984270166646959),(1361,21103076649220552562976365720838914052),(1362,68727060938832),(1363,1121528814340202687),(1364,16039862342),(1365,14832083052),(1366,6174728265),(1367,572019281995948105),(1368,68727060881476),(1369,62129655382057),(1370,62128984006692),(1371,1148520721598955670),(1372,544968544220520489),(1373,1582161660512826952449269436645382),(1374,128656686538949),(1375,53881573171253),(1376,15705358435),(1377,102266795630643),(1378,77380661380308926557708457),(1379,1153061708514156719),(1380,32439351566374),(1381,7248601161),(1382,1053944575775555645),(1383,13758865594),(1384,47834259398735),(1385,1076469725167837367),(1386,56630687899670),(1387,1040435979876753577),(1388,7382818854),(1389,136355617022187),(1390,76776087785534671073640574),(1391,7969898738139854856261),(1392,855787295844081821),(1393,1058450378654703779),(1394,70125667467947571225632921),(1395,855787295844130979),(1396,960664442142301825802503847940),(1397,1153058407294771353),(1398,1269909),(1399,7181393970),(1400,1058450378654703791),(1401,8781695141206178521257),(1402,77380144848943669944123561),(1403,68727060914236),(1404,1564724),(1405,6107619398),(1406,58829375496247),(1407,499930348655099951),(1408,1067481766225600674),(1409,1071986469458534605),(1410,1139539911093215405),(1411,884741),(1412,12617998495),(1413,8744815157811736830106),(1414,65289410679062857581273236),(1415,72846304040971588737613878),(1416,1053968765165625396),(1417,1062978720179642575),(1418,1071983719337287846),(1419,138552223965340),(1420,138553499295933),(1421,927841590474686518),(1422,1144037465017401519),(1423,986391685037899933),(1424,131957099831405),(1425,7248633924),(1426,8633950013894020661316),(1427,12483739775),(1428,76473450493255292561400016),(1429,1040449724778561682),(1430,1144052859521712196),(1431,102265051635858),(1432,1080992565644222523),(1433,1144042956669296749),(1434,1040443),(1435,1071984270166581417),(1436,1085498367583789254),(1437,1121527164602491046),(1438,15121631802781931071988749865056337926),(1439,1071983718196175011),(1440,131403384914083),(1441,53881573171235),(1442,1053942376752324662),(1443,59928887050277),(1444,119860459299015),(1445,562982392772878384),(1446,1044953874698936456),(1447,860289794953273506),(1448,19042647932984935764508708),(1449,3959857193),(1450,11275280441),(1451,6107619350),(1452,1062978718233223331),(1453,6174687309),(1454,17047486526),(1455,1144014369366466619),(1456,119861129478212),(1457,104465954168855),(1458,1144006672785039413),(1459,7181320242),(1460,8560329699376322068646),(1461,58830784970802),(1462,62129789599785),(1463,572015983460802601),(1464,499956189326098471),(1465,968378385838825625),(1466,544997681480040489),(1467,7600842277073078861864),(1468,53882177216562),(1469,1139541563380416668),(1470,1135044011403067616),(1471,1751945887061426180),(1472,373829558954508324),(1473,1080990369439539262),(1474,16711942268),(1475,1085496718383702214),(1476,6107578445),(1477,15705137349),(1478,59378191736873),(1479,2693476862731758125081),(1480,1144046254264148023),(1481,8389353492),(1482,32439351549981),(1483,1071986469458256035),(1484,128657222557782),(1485,7248355364),(1486,6174449683),(1487,698092031129903154),(1488,837769594638147638),(1489,499930348118155300),(1490,136355146301539),(1491,30789882683409),(1492,5503524884),(1493,77380661222659848177696918),(1494,1582161660513195954890786157494278),(1495,139652339056723),(1496,9150512897751291936888),(1497,1825580282690738614353850550763524),(1498,32988905807891),(1499,1080992568462794863),(1500,1053965466630742119),(1501,15033761851),(1502,1071983719337238694),(1503,6912811044),(1504,4899520520),(1505,1144046262451822644),(1506,1080990362929848372),(1507,15704285236),(1508,61028734484559),(1509,9445854489053589078169),(1510,9150639029325103300719),(1511,5838643219),(1512,968378385771602073),(1513,12684927138),(1514,283757564930498568),(1515,113261375897652),(1516,8389353532),(1517,1008921229322182856),(1518,8389042221),(1519,68726389317673),(1520,130857723322411),(1521,990912328102273171),(1522,900763910636969992),(1523,623991299897468042646137585720),(1524,855785096552505507),(1525,1071983718196240559),(1526,8389484580),(1527,120960977551519),(1528,817072465820247528577188773914),(1529,8781695141206715383966),(1530,8117553791813754781842),(1531,712774),(1532,68727060521013),(1533,574473699433001613256558190728),(1534,139653412798563),(1535,5839069251),(1536,463918595744276548),(1537,563016477834649641),(1538,13624737989),(1539,60480052076579),(1540,9408884439712907468966),(1541,60480052453446),(1542,50033282621513),(1543,62127574786089),(1544,200569863221943472370722406404),(1545,69826572542014),(1546,5839142919),(1547,463901551501918253),(1548,7584202769),(1549,306275564543836180),(1550,1747441190875791432),(1551,1053968765165641839),(1552,9445818463005819003055),(1553,62129588052009),(1554,117661368910023),(1555,8389492827),(1556,30789345812518),(1557,32988906012697),(1558,508940846780317743),(1559,68727060693040),(1560,68723436593193),(1561,252230717868785672),(1562,6174760986),(1563,13422329873),(1564,1085496718383702182),(1565,13691838661),(1566,65798996816653308357803874409194323972),(1567,9187518980837935972488),(1568,8670956115124821655739),(1569,5503361059),(1570,123159128162462),(1571,1148521271623344298),(1572,77379554481080115716653208),(1573,445889352217042980),(1574,486421748863377444),(1575,37782916724511538575179780),(1576,104466155413658),(1577,1144006672784990245),(1578,9371630605862884007959),(1579,77380144799410672119652512),(1580,1085498917607686291),(1581,72846340934460285912662152),(1582,45084540575769),(1583,59927544922157),(1584,75264524574546076341141640),(1585,138554371817629),(1586,139101912670395),(1587,15033704604),(1588,55617339931267281554931848),(1589,8855310942778535420013),(1590,30789882716180),(1591,170849024859902946555495235588),(1592,571990141984718890),(1593,1153061707843092655),(1594,1153061708111863998),(1595,5838921753),(1596,47833655189529),(1597,1630295),(1598,7248355348),(1599,508937546970218532),(1600,69520392721235584490176565),(1601,1058459173606678686),(1602,986391685037899923),(1603,6577078291),(1604,1751954682080706564),(1605,72846340961471986796920994),(1606,1049443179064270998),(1607,88514847277112),(1608,1053959968133062742),(1609,314469111548264554136493670404),(1610,59380205002793),(1611,74962256325246107747139769),(1612,32989107314727),(1613,3431405176874147921956),(1614,54431328804884),(1615,53882311450674),(1616,53882177380402),(1617,571987942693027878),(1618,136901614297225),(1619,30789882757165),(1620,68726724976693),(1621,8389492795),(1622,4169450580208131653679),(1623,77380661380285835404099735),(1624,47832917016605),(1625,5839134797),(1626,117572721930475793989894150),(1627,6174760980),(1628,544968543817842713),(1629,1153060608667254845),(1630,5030592243528124991268918475800724),(1631,968383334043803814),(1632,12175351037690066329669),(1633,1148544910922014895),(1634,51132458631204),(1635,963883581633183830),(1636,10810134324956612395012),(1637,70729171056983362176868514),(1638,68726725124165),(1639,68724644552745),(1640,16040583331),(1641,1144027566728003710),(1642,873803341943267476),(1643,15033909416),(1644,32989040255001),(1645,7010591510958125162646),(1646,1148557009174143166),(1647,9298032800547564388405),(1648,8523096095),(1649,129758144356554),(1650,1153061708312830135),(1651,855784546259771542),(1652,5839044630),(1653,122105640121996824505810976),(1654,1013428126947401881),(1655,1148557009375183023),(1656,1085497268340744399),(1657,8633932013241286017183),(1658,563012083211132969),(1659,1085498917607686295),(1660,1135033564565127261),(1661,117659959255191),(1662,1144019320927740062),(1663,140209296483178105209543627164724060356612),(1664,986391134141128853),(1665,1139522868595876012),(1666,131957099364404),(1667,1135039063197188164),(1668,72543150109230114912059504),(1669,3800308533151081603113),(1670,1080992567791370308),(1671,7181205540),(1672,76775645036653104183443568),(1673,126458870620273),(1674,1080992564704575596),(1675,1135033561209864260),(1676,345768760504175044473129028698399252512936),(1677,1144006672785358916),(1678,8486258934725462229045),(1679,1121528814004379842),(1681,1144052859522244676),(1682,8634112146777731514436),(1683,1053968767917203524),(1684,117660227100730),(1685,1080947480969535556),(1686,131955757547603),(1687,8634112172071532240948),(1688,1135039063196975172),(1689,1080966173673971770),(1690,9372026979813892243624),(1691,1148531167496462499),(1692,128658296840260),(1693,129758144225455),(1694,74960263689482561386881074),(1696,842269348727128227),(1697,1144046262451945540),(1698,1144046262451470398),(1699,9298194910891220000875),(1700,138554573144173),(1701,1144052859521237054),(1702,9371999958212369432701),(1703,15637995717),(1704,77380144857966262630260912),(1705,15638077637),(1706,900828239852978331),(1707,131957099831356),(1708,9298212981914779746415),(1709,136351656124469),(1710,9371954914521259458706),(1711,8855491104356890198084),(1712,837761896848851002),(1713,1144042959487877188),(1714,40135731519513),(1715,9371981935019914412142),(1716,8855491120851175407684),(1717,102265856147493),(1718,8265069182213501993106),(1719,932350138709885086),(1720,65289041739672835490742408),(1721,1144040763552235646),(1722,8855473085557985108026),(1723,139654621249656),(1724,76775645036653653402173598),(1725,76170960747876115205316732),(1726,8117553783566612283539),(1727,1135024762163789892),(1728,1062978718233256111),(1729,544759813575159615710372937886),(1731,270248416993779732),(1732,9371783728248402673684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2178986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a406c4a50021 0x34bc45b4d218362 0x34fe29d80729a5f 0x25426c2c30f12e9) (w 0x117433d4d8b8306 0x34ec11d85f10bea 0x363e4fe81549b1b 0x1f926c8c1b71111)) (q (w 0xe642ae87e5801e 0xfaa4dcc9b91b27 0x2a044a04d958ba2 0x158c0084a819276) (w 0x36661ce839f1b2f 0x34ec4a486590021 0x36641ea81871a46 0x9ca691c2ef1b1e))) (q (q (w 0x34e6148828b1a72 0x33c6b8833101f9 0x5c00a83990336 0x366469c89b9075a) (w 0x363c1ea818706da 0x17442e184350866 0x14fc29c848307e2 0x348c17781550fa2)) (q (w 0x3f411d85f481fb 0xbbc0aa8d230fa2 0x365a07ecd8f079e 0x2b041a049b9873a) (w 0x348e5228d0c8683 0x364c6914d398abe 0x147c1a44d71872e 0x1f441b683ad0522)))) (q (q (q (w 0x61c4b98d391ae2 0x3f4177852507aa 0x55424183f10866 0x25240c3880c81fb) (w 0x363c07e82ef9a76 0x2036695890281fb 0x25ce148828b04e5 0xd02695c5cd07d5)) (q (w 0xfc42e685c70d66 0x554241852507aa 0x3f66c782ef01fa 0x307c4938645125d) (w 0x1b4c5068acc82ab 0xd060e18d0e85df 0x246a60fc5c307d9 0x35c64908d3990be))) (q (q (w 0x363e60f83d50a9e 0x364e308895105f9 0x2344187837b17cd 0x2f9e472893d1146) (w 0x1b6a6cbc00d0279 0x360a36dc5630aca 0x33bc1ba85650ac6 0x360e07e8d8f13fa)) (q (w 0x237a6c7c1c31175 0x358446f4d998702 0x232c5a28b229ac3 0xe3452d88de9b37) (w 0xe344684a5b9b36 0x356c453438d91ca 0x217c4954d9b861a 0x36763748d990c8a))))) (q (q (q (q (w 0x15b404784a51a31 0x1c44fc818109ee 0xfbc1ba852300de 0x36746a54d9f93fa) (w 0x10c42e88d9e9b3b 0x360c1f684330856 0x36860fa82fc9b3f 0x368e29189f91b2e)) (q (w 0xa6c31886e91acd 0x4c15881e90492 0x17642918b2f1b2e 0x153455e85511b46) (w 0x296c1c64d678a96 0x359c596838d9a96 0xf541f5806f00e2 0x360c6cf89fd01fa))) (q (q (w 0x296e6a386e887d7 0x351e1ea8d9d1659 0xfae6c183eb0b86 0x358205ac1810169) (w 0xfb42e883d51776 0x352c38483e09a97 0x27f41ba85230302 0x2b0c52643e187d6)) (q (w 0x24ac50788f687d7 0x2e5c0424a4d920e 0x352e1ba85ee9587 0x1de45d88c0317ad) (w 0x17ba601c00d16ee 0x358660285d90caa 0x10fa05ac0b50a45 0x39c01b4c039806)))) (q (q (q (w 0x2c6a073c2fd05ea 0x2ddc41382fd0142 0x316432c886719ee 0x2866a586310cb6) (w 0x4bc09b8ac300e5 0x2e45618d18826f 0x22c09b81850aa2 0x2fba09bcbef08ae)) (q (w 0x170c0508ac386ea 0x2861f080fd1ac2 0x2cbc122c0130489 0x1bc038847b0a46) (w 0x2861f080a11b2a 0x2821f0c00f0f7d 0x320c2f840a193fa 0x34661ac833a99ef))) (q (q (w 0x22fa0c4c6570311 0x17441f64d4b870e 0x360e0aa86e89acf 0x29d44664d979a86) (w 0x368e3748b2c9b3f 0xf542a78b231235 0x7ac2df4da59a92 0xc8c07a4da78ce2)) (q (w 0x3d60f482f505fa 0x364a6d4c38111b5 0xa3c3e04d9381ea 0x159437983db0be2) (w 0x626d5cb1318ea 0x10fc413800f1562 0x15f46694ab1801a 0x2a022bec827001e)))))) (q (q (q (q (q (w 0x342be4a8197fa 0x2ff651789528afb 0x36b63bc8b3519a5 0x36be2f782930be9) (w 0xf541f685cb1ad1 0x28744664d698142 0x28e46864db19196 0x221a686c3eb1582)) (q (w 0x364c6864db398ee 0x365c1ea85630abe 0x35a42eb83750a46 0x27f405080fd07aa) (w 0x350c598847e9a1b 0x1bc4fc8da11ad3 0x36d61ea83ef1056 0x36d42eb8d931ad1))) (q (q (w 0x15342a58abd0a46 0x3f41ea8d0d0a9e 0x4f2050c9fd0142 0x1bc0388523048a) (w 0x4f64fe83ef06ea 0x282059c0b3006d 0x2864fe8ac3027a 0x4f63e08b3f0fb1)) (q (w 0x1372122c2c1119d 0x23323ecc4e1029e 0x33240e34ac386f6 0x33260f782fc967f) (w 0x8c2686c99b0f8d 0x8c619d833704fe 0xcee44c87b51239 0x2af23dacbcf0195)))) (q (q (q (w 0x19ea55ec5230ac6 0x34862f888671a42 0x338a6b4c3151179 0x320c0d84ce388ba) (w 0x36d654888da9907 0x23726dbca4111c1 0x2d7c4734db98702 0x36ee05b803696bf)) (q (w 0x23826decb3511bd 0x36dc46f4dbf966a 0x19146dc4b319662 0x18444a882fa9b6f) (w 0x1bb46db8d989b83 0x246c32289189b33 0x52c1de4db78dd2 0xd541b088a89b87))) (q (q (w 0x371e50588a89b8b 0x294a6e4c6d306aa 0x24744908899106e 0x226461888b094a7) (w 0x174c2a788db1242 0x22ca618c0a107da 0x2826e5c89b16a6 0x171c1f64dcd8d66)) (q (w 0x30c66e68c309b9f 0x373636283271891 0x24b4452880911a5 0x338c53b4dd191ce) (w 0x18ec67a4a779b5e 0x237447388e111be 0x33d66e88b351122 0x373417b89f90a45))))) (q (q (q (q (w 0x2b7467a8d7a93f3 0x30c407e8a7713f2 0x1bc1ba8d5313fa 0x174c2e6843307de) (w 0x34d405083ed0b8e 0xfb42e685d30b8e 0xbd24fccc310142 0x30c66e68add83ea)) (q (w 0x21c04480850af9 0x248c6898d1099eb 0x2c760478b1c9a23 0x28605086b313f1) (w 0x27e62f78daf0cf5 0x1fa2689cb590112 0x35040074d7b8cae 0x37361c388ce9a83))) (q (q (w 0x2ac26e8c1750e6d 0x2ac60438089010a 0x374e00781ef1a81 0x34c669885851235) (w 0x241c4998a6511ed 0x1ec2532c9411256 0x90c1a54dd58dd2 0x1e6608a87989baf)) (q (w 0x23326ecc3871191 0x363c4514ddb9722 0x3776103829a9b1f 0x1e743be83410f5d) (w 0x158c5a086768683 0x16c409e4b418df2 0x4f62b18d5f1a82 0x377e6a081f1001d)))) (q (q (q (w 0x35166a28a1d1bb5 0x35144988cb91105 0x4746828db10572 0x2b9c1a6819b065a) (w 0x153425285bf146e 0x73c09e8d5f1bbe 0x172c5f18bef019e 0x1bc0388433086a)) (q (w 0xfbc1f683751a9e 0x4f605080fd07aa 0x16fa6a2c3d51abd 0x355a6afc4a1094a) (w 0x13626d8c343069a 0x22d444e88cb0386 0x307c09e4de19262 0x10ac2af841a827b))) (q (q (w 0x307e58980fd1b56 0x643d881070dd1 0x41c1ba8be2820f 0x41e09e8c1f0142) (w 0x2f8c2f789f10f61 0x170c2e28d60983f 0x36ae09c834a9ac3 0x35840838243001e)) (q (w 0x3f409e8b1300d6 0xe1c46541078142 0x35866db8922827b 0x35165c58be31a89) (w 0x31dc0cd84330f31 0x2eac1f680cf0fea 0x153c40086db0dfa 0xdc5f783d50abe))))))) (q (q (q (q (q (q (w 0x4cc0448087006a 0x2e2c5f18d450a46 0x1ec23ccc0a101fa 0x1e243d787991436) (w 0x41c0508b8b17c6 0x282450e88828f33 0x36cc482480d901a 0x341408a880d119e)) (q (w 0x33c6c9880d99f6 0x8f41a1834d0336 0x157c2b1854f001e 0x175c2ea8433086a) (w 0x4c08380fd07aa 0x2af409981390f32 0x217c6f04c778142 0xabc14d81ef1a2e))) (q (q (w 0x8f41a1834d06ee 0x4cc1ea86db0cca 0x33bc00741ef957a 0x41c07e856303de) (w 0x28455e81390f32 0xac414d41ef98ee 0x3c332823d03c6 0x4e463b81ef0ac6)) (q (w 0x1e6405080fd157a 0x3c2a68d3083df 0x355c1a68343047a 0x203236dc3d51a0e) (w 0xa6c10c81190332 0x3c6c981e319f6 0x4c067854d0a96 0xbd410a81b08333)))) (q (q (q (w 0x8546a041e583ca 0x3c07981e3161a 0x794406855d09ee 0x175c1ea81990336) (w 0x10ac21a84330ce6 0x2fbc067833f069a 0x148c09980130baa 0x41c3cc81ef1716)) (q (w 0x1c3a079c0a101fa 0x2b9c1308d410a9a 0x1b6c07986e50686 0x1e6407e8b8b17de) (w 0x2502079c1ef0142 0x246a0ccc93510be 0x191444e41e38c02 0x2c442cf8d1d0386))) (q (q (w 0x358c0f2cac10dd2 0x41c0f783d50857 0x185c1c5850e83df 0xa1448c8645104a) (w 0x167c2cd825b0dd2 0x143e56086ed186e 0x3ce0798d6703dd 0x35f20f7cc810f39)) (q (w 0x19ce2b2813b02ee 0x17d236dc1850171 0x35f23ccc523067e 0x1cc0b08cf50db6) (w 0x375c1a5823b0482 0xd1236dc7990a42 0x307e60f8b0d8a42 0x307c63bc67303dd))))) (q (q (q (q (w 0x3cc05080fd07aa 0x27c46694c1f820e 0x21c0448d7b0fd2 0x1c423d8be317de) (w 0x2b8c60f8d9500de 0x307e07980a101fa 0x5840f781371af9 0x8ec12085ed00e6)) (q (w 0x31dc3cc85210696 0xf543cc847b18ca 0x2d642908dd6826f 0x1764218813683df) (w 0x28407981ef020e 0x375209bcc1f01fa 0xcfc2f986310cae 0x365423d8be30a46))) (q (q (w 0x3cc0f78c1f026e 0x28209bc0fd0142 0x2ac219fc0fd161a 0x27e42f786f30dca) (w 0xf54671833f17c6 0x3f405080f303de 0x2ac219fc107026e 0x31940f786db0ce6)) (q (w 0xcfc1ea879908f6 0x41c05080fd026e 0x29543ce40f381e6 0x1df42e0878907aa) (w 0x17346028be30b9e 0x28457180f30142 0x373c67a410781fa 0x2b8c0798b0d17c6)))) (q (q (q (w 0x41e08380fd0142 0x41c2a786730f7d 0x41e07e80a115c6 0x41c05083750f31) (w 0x1afc5b787f4820f 0x1ebc3d887890efa 0x4de2e085cf17c6 0x7be00c85fd1649)) (q (w 0x2f8c1ea87af0fba 0x3494490433f9716 0x16fc6888ac10ba6 0x1284252855d0a9a) (w 0x2b9c1a1823d001e 0x2fbc1ea8d1f067e 0xff455443759716 0x1c043d487890df2))) (q (q (w 0x7bc218c5cd0b82 0x7be3d787dd1002 0x157c0f789c1001d 0x2f8c5f783750ac6) (w 0x3f435983d51716 0x7be08380f30142 0x4de5c58137067d 0x157c40084311aad)) (q (w 0x2e2c5f187dd026e 0x4cc58b8d2a826f 0x3cc0f78b8b0a46 0x66219fc1070142) (w 0x373c1ea833f1b06 0x2b1a0ccc0f3020e 0x174c0e7433f8e02 0x1ae45a0826d07da)))))) (q (q (q (q (q (w 0x158c007833f1b9e 0x3cc07e81370332 0x41c5c58bef069a 0x3cc35980a103de) (w 0x338c6d780108143 0x354403940f397de 0x232a083c2350526 0x666322813793ba)) (q (w 0x7be24b84a50d49 0x16fa1bac2350685 0x41a1f6c6a50512 0xad40f74107850e) (w 0x277446844318022 0x8d46ee8272892f 0x249452889008bdb 0x7a414d46bf91e2))) (q (q (w 0x4dc5208dda8db7 0xd3413941378dda 0x241c2618a4c8efb 0x10ae2e8842a8f13) (w 0xf3c07983d507e2 0x19146ec47998142 0x35823d8c6e90dda 0x3cc35a86e50e12)) (q (w 0x248a3eec0a1079e 0x143e245854d0a1e 0x3d435f87b11ae5 0xe1c5ae40f58a96) (w 0x1ec649187b11196 0x36dc45e8a091115 0x15b448f87b117a2 0xd34287801101ea)))) (q (q (q (w 0x11941f485d90fba 0x2fbc07e83d50f32 0x148c35a86cb01e6 0x3d633f80a1079e) (w 0x442a6870f0b86 0xdb43728343046a 0x2fbc07e807307e2 0xf3c29181330d6a)) (q (w 0x332c2df450f8142 0x10c23ccc6e50d1e 0x1b7435247b18dba 0x1ec433085bf0512) (w 0x3f407a85c50f32 0x3cc5f783cd002e 0x1c41e786b51aa6 0x16fa07ac0a10a1e))) (q (q (w 0xd0c123828f0526 0x1e664f885be8dbb 0x1ec600881eb1a86 0xf542ed8bef0a9a) (w 0x143c1f480f50baa 0x2841e683cf01e6 0x7b4108880c8fbb 0x17542b6850d1abe)) (q (w 0x15743d848018bb6 0x175400a80cf1002 0x1f740998c670bb6 0x3d42ea86dd069a) (w 0xf54287807107d2 0x2fbc1e6801701fa 0x2841e7852301e6 0x1b9437985ec81eb))))) (q (q (q (q (w 0xfa4039836d055a 0x143e67785d50bae 0xfa4406877d00e5 0xa240fa8433086a) (w 0x319c2ed81cb051e 0x143c3388da70b7e 0x157c2a7801119de 0x3f41ea80f50ac6)) (q (w 0x3cc5f783cd002e 0x4cc35a8015019e 0x33e05083cf0a46 0xe3207acd990dd1) (w 0x1534008866117d6 0x198419e83ec871b 0xe343868431011e 0xf346a385c5165a))) (q (q (w 0x148c00a8b2f00da 0x33c1e78bef01e6 0x2b321c6c3d50142 0x341c6a486d11646) (w 0x33c079838d07aa 0x35c21c6c0a1079e 0x1bc1ea83f10b86 0x33c00a8523165e)) (q (w 0x153c05083cf01e6 0x3cc1c68da5071a 0x24121c6c0a1079e 0x170c21543e98986) (w 0x29046de43ed8dfa 0x35541f68d431b7e 0x10ae1ea8bef0a46 0x2034682834f08fd)))) (q (q (q (w 0x143e2eb8d9308ff 0x143c2df81f508fd 0x158c2af86f31056 0x10cc21a83ed0856) (w 0x16ac0a986e51aaa 0x2fbc07980b5165e 0xf54067838d0a46 0xf341e7801501fa)) (q (w 0x180446f40b58142 0xe362c28932819f 0x29b20ccc1990dd1 0x3f42e683f100e2) (w 0xf3c2918133020e 0x153400880b50e16 0x148a1f6c0a10aa2 0x15442e6842b9aaa))) (q (q (w 0x28405a83ed079e 0x421f6c0b50d66 0x10c221ac563067e 0x173c2b6808f0d72) (w 0x1ae40838a6c8863 0x3f4218855d0022 0x10d4291813307da 0x1c405083cf17de)) (q (w 0x1acc05a85cd07e2 0x1bc5fa4107816a 0x2d42e6801507e2 0x41e05083cf020e) (w 0x227445a80091105 0x2e3444e400991e2 0x2c8c45a43ed9646 0x30c409b43ed87da)))))))) (q (q (q (q (q (q (q (w 0x354c35e8b2d1b06 0x153c291813307aa 0xf3c5f7854d0022 0x3cc07e80b5020e) (w 0x31ca09bc0a1079e 0x35244a944318d72 0x3cc5be80b4886b 0x4dc05083cf020e)) (q (w 0x15342a88010826f 0x15742b0801088ff 0x17246c189228a1f 0x10aa2d5c47f19ae) (w 0x1ae42c0442b8116 0x10cc2918b2f02a6 0xf3c00a8d530856 0x171c69a44338b56))) (q (q (w 0x16ac219842b0ba6 0x2841e780f3016a 0xfc2215c137020e 0x10ce55e8b2f00de) (w 0x10cc2e985c714a5 0x5409b842b0a9e 0x2841e780f3016a 0x28605a86b3020e)) (q (w 0x1ba449140b593fa 0x18c423f80110aca 0x14744a48ce31b5e 0x341a083c0b50142) (w 0x368a09bcd490d9e 0xabc35286310a9e 0x2d423f810707aa 0x14ec03985730aea)))) (q (q (q (w 0x152c69180a10906 0x41c050852507aa 0x170c69c8d7e879f 0x41c29283d507e2) (w 0x10ae0508483079e 0x2cb42e183451b39 0xf54215855f07e2 0x58c083851f01fa)) (q (w 0x28424183cf0a92 0x28429283d5026e 0x19945444137820e 0x159437e833d0022) (w 0x14e43e880b50ac6 0x25ea19ec0a1026e 0x79449143cf86da 0xfc42e185d107aa))) (q (q (w 0x28409b85390906 0x348a0f2c107067a 0x794083852507aa 0x18c45f5433d8142) (w 0x365c6a18b310dd2 0xf3c0f283cd07aa 0x4dc3e880b50a1e 0x157c07e80a10a3e)) (q (w 0x22d2050c107067a 0xe045af40b59416 0x41e1878d0a81fb 0x28c209bc26d06ed) (w 0x181c4ae41e580e2 0xcf632d896a861f 0x14dc69f43cf9a76 0x10ae69d8af087e3))))) (q (q (q (q (w 0x19ea219c00d1761 0x6c422e85f1052e 0x27e22a4cb590486 0x117c1e985ef0946) (w 0x2ddc0838bd68b57 0xe7c58d88271762 0x2f8a083c379073a 0x3408345ed88c6)) (q (w 0x41e1cf839b073a 0x376236ecdcd127d 0x1bb43748ddb0c76 0x109c23684ac8de7) (w 0xaec19a4425884a 0x89c54f44ad86b2 0x1092386c3350dd6 0x22ca212c7210f26))) (q (q (w 0x136c16e477d9306 0x1df650d877c8f63 0x53c4b489d31295 0x333c1b081c305ba) (w 0x2d40ba838b17ba 0x1f9c49288b5113a 0x2d543be8861104a 0x296c499477d8dda)) (q (w 0xd7c16e477d8efa 0x1bb41c583910192 0x208442e86e90c92 0x226c18b81c30fc6) (w 0x22cc64a86051166 0xe465608a1b1136 0x1cc4670835f076d 0x185c3cd87a10e6a)))) (q (q (q (w 0xafc01347dd98be 0x1e6c30b8059182e 0x1f72013c3170e6a 0x1ba432680270716) (w 0xf7c64a84750122 0x9e0e183170b3e 0x32407f8a1305b1 0x185c3cd87a10e62)) (q (w 0x9c44e4091862e 0x20943f38925116a 0x1df4365839110c2 0x324a1c8cac10cfe) (w 0x184c2cd477d82a2 0x20455147dd87ce 0xf5453580a09003 0x1961b48064901b))) (q (q (w 0x1222151c2a30875 0xc5c5d3436988ae 0xc42d6443b9082 0x333413e482b8066) (w 0x24c36949498c26 0x14dc244409386ca 0x166a4bdc61b08ae 0x193c56c49c188ee)) (q (w 0x2844bd41d783ae 0x9c458497b8c36 0x28c64a488009427 0x28c4013c0271175) (w 0x267c2ee89d30dda 0x294e0eb85831056 0x17745298bdf004d 0x19fc2c1882b133e)))))) (q (q (q (q (q (w 0x130c5b886e8804f 0x25404c88510406 0xc741c8854b004e 0xe4442c802694a7) (w 0x28c4376402794a6 0x1ba4326864f008a 0x228c41e88030f86 0x31c0c84027804e)) (q (w 0xa1c13482b494a7 0x1fd252dc6a50be2 0x2ddc1bc81d901ce 0x1bbc56c847f001e) (w 0x18c432d8c5910ce 0x1b942a8854d14b6 0x186429c8709097a 0x31045828d028ddf))) (q (q (w 0x177433f8a1294b7 0x1222509c5830d96 0x186422b84b90a7a 0x20ac42c8a1294d7) (w 0x16a2509c583133e 0x1bbc5094a6d891a 0x2a260068b769427 0x9c3778a131131)) (q (w 0x167a013c3910bb2 0x22cc51f81c30f62 0x31041a686d10da6 0x2cd446e86ed06f2) (w 0x2462377c92b063a 0x12e637784b912f6 0x2ae441383cf11b9 0x22cc2a8854d069a)))) (q (q (q (w 0x186429c87090dca 0x2eec52d88dc8ddf 0x29ac37786ed06f2 0x226c25c86190142) (w 0x9e1c885d9004e 0x236a1c8c23b0be1 0x2641dd44b99356 0x2cd446d46ef812e)) (q (w 0x22a464a88908f63 0xe641cb843292f7 0x193420185a89427 0x20061c48800953f) (w 0x1fbc3ee89d30dda 0x24f42c18869105a 0x228449e892917be 0x1584120800c9547))) (q (q (w 0x2aa609d855d0696 0x15342a883cf0865 0x22e2558c027123e 0x228455888e316a6) (w 0x286c4984ab1804e 0x9c4948ab11573 0x2a8e0138aa29563 0x2ac455186191571)) (q (w 0x10a2013c0271252 0x1fa2551c04108e2 0x337c3ce4ab180de 0x2ae622b8b588f3b) (w 0x2af64958acb11ed 0x2a8a566c0410851 0x1c8c2728617018e 0x1c6c5bf812b0f3e))))) (q (q (q (q (w 0x13740de84c9098e 0x22ec2c183e5131e 0x1fcc418892b11ee 0x72411c8272898f) (w 0x132632d8cf68473 0x3a3cfc7d90e61 0x289a264ccf10992 0x289e27284dd0192)) (q (w 0x23524e1c3e51385 0x1bb2551c5d1166a 0x2f745184af19b72 0x22ac42688130fa6) (w 0x2c9616884e0961b 0x280c61b825b1461 0x267c2c183e5131e 0x1f40a58cea965b))) (q (q (w 0x2c344158b2c965f 0x17440ba89d30dda 0x2dfc3cf4b0d8b06 0x11dc30b879b0f42) (w 0x263c0e281bd098e 0x23dc55e88bb07ca 0x2c343f9883110da 0x17440fd867f0b06)) (q (w 0x1aac03f44c78bba 0x123c54e407f9452 0x1e94328879b892a 0x1bb4142807f0e52) (w 0x22cc5ee80650dd2 0x21743f188ef1256 0x9c2e8867f098e 0xff4213407f8bba)))) (q (q (q (w 0x131e04d809510a2 0x16743cfc2590da1 0x2ee43744abd8c2a 0x152c48c854b161b) (w 0x286c4784b2d80fe 0x2d0650d89009663 0x2d41b0814b04f5 0xbfc3bb89691622)) (q (w 0x232c17d807d1296 0x25e40e8837902e6 0x210c4e686ed17fe 0x267c55e84c702ea) (w 0x34401789491816 0x274c5a083fd15aa 0x2d656081fb1662 0x2af4506877d1445))) (q (q (w 0x1f8c47789251452 0x2b0405a885d1042 0x174403f8b2d14ca 0x22c203fc67f004e) (w 0xed205ac8db0576 0x1b9217dc34f062a 0x2c14558477798ca 0x1bb4318837914b6)) (q (w 0x2cd446b477d8dd2 0x29965518ad51453 0x29941bc81e91339 0x15443768dad164e) (w 0x1ec43be854b0a9a 0x1df457847b18efa 0x1df603f80270f62 0x22ca392c7251599))))))) (q (q (q (q (q (q (w 0x23bc4928a251386 0x2c3442e88210fc6 0xf9461b47b19582 0x14e412587b0933b) (w 0x23ba3d8c5250fa2 0x152c48d49c39662 0x1a92532ca1b0d7e 0x209c63282b10976)) (q (w 0x1c242a685510dca 0x1ba42fc86311232 0x1ec44e18a651406 0x9c07a85d11582) (w 0x1ac2013c77d00fe 0x70c18b807f9702 0x1ec614883448efb 0x1a92532cb1f0266))) (q (q (w 0x14841a58293050e 0x12ec0508c210912 0x2a8e29c8c650dbe 0x346c50584db0049) (w 0x20d43fb8871117a 0x1f74452893f063a 0x25042a589090b06 0x96013892d1246)) (q (w 0x152c4848baf141d 0x174447c892d0fbb 0x17ca012c025004e 0x248a2f9c6a517b6) (w 0x1b92012c027004a 0x2d4c2fc88e71546 0x22f438485390ae2 0x24b42a6855119a6)))) (q (q (q (w 0x9c0128923114a 0x24b43ee8922804b 0x9c01285d111f2 0x9e53a8902804b) (w 0x313c34683af0dd9 0x23fc26189b50da2 0x1f7630487e310ba 0x28c2551c31510ed)) (q (w 0x193c4328939157a 0x160c37486ed0c76 0x9c4158a9f133e 0x1f7449540278b06) (w 0x107c2a58027124e 0x2472013c0250baa 0x9c3eec91914ea 0xc1c5024027804a))) (q (q (w 0xa040d28bac9463 0x14d2558c6eb0d62 0x2b3602f8abd8f2e 0x327a56ac2d10b3d) (w 0x22f436886cf059a 0x24b42c18a81136e 0x9c49d89410c12 0x12dc1b44027804a)) (q (w 0xd3c15d870c896f 0x363452d470d8702 0x2a063e886210a7a 0x22dc586c70d11c1) (w 0xd3c15d8c70965b 0x2dec46e82271663 0x2d06318863b178a 0x2dec2fa849f0cf5))))) (q (q (q (q (w 0xab631087b7055a 0x2a045968b411b69 0x14e43e886210a7e 0x22ca310c025004e) (w 0x2ae403947b7862a 0x258400c8b1f0472 0x263447085f9190a 0x6cc13082130e26)) (q (w 0xab41394213916e 0x115c47080730476 0x8e630f8a770e1a 0x23842a4842b1a11) (w 0x16ac671870d0aa2 0xf9c5668a3a8a93 0x5942a580bb1206 0x1fac43285110266))) (q (q (w 0x7146df81970282 0x15242fc859d04fa 0x160c40682130472 0x84e3658927116e) (w 0x167c1ef8a610e35 0x22fc2c1898d187a 0x2a4440788dd1152 0xfac0528d0d1832)) (q (w 0x72417a80871b36 0x1cc2158d3b0496 0x2dec22b86310cf6 0x187c4b08a7719c6) (w 0x2fa43c040a58366 0x19ec2a8854b19a2 0x65c2f885f5093e 0xc541a78d868393)))) (q (q (q (w 0x17e44c688b311ba 0x47405d8d010392 0x2940368197039a 0x6cc1308207042a) (w 0x84c2ea8507008e 0x942eb80270c42 0x2f5c5988778814b 0x9cc113823b046e)) (q (w 0x115c0398551055a 0x72630f854d14ee 0x31044a889470759 0x3482103c06f14ca) (w 0x254406680b3047e 0x22fa059c11b023a 0x18ec066ca9113d6 0x22cc38688dc842b))) (q (q (w 0x81c0598323042a 0x2842d5854d0aa2 0x7240cb8507008e 0x25441cb8c408167) (w 0xec2103c11b0f02 0x8562c1863b101a 0x154410383230de5 0x141c023854b0a9a)) (q (w 0x852103c19700de 0x11c31d8687094e 0x942ea85070bae 0x2ec5cf8164842b) (w 0xc541a782bb05ae 0x5964598db911ba 0x2cc2fc8207042a 0x84c05281c9032e)))))) (q (q (q (q (q (w 0x9c01285d50bae 0x2c2c58f40a58c42 0xe1c51840b38266 0x101406e81c70393) (w 0x258c39a875f03be 0x1ca4396873b0efe 0x11b4178848d0782 0x272c4e8825304f2)) (q (w 0x306434486871056 0x18ec2ce802104fa 0x107c2eb81fb0b06 0x323a103c0250baa) (w 0x23740b28315069e 0x36fc10388b31b72 0x17e430f81410166 0x94052870f0dca))) (q (q (w 0x2c32052c621004e 0x31920b2c4b718ca 0x81e53b8dbf08ae 0x29401380250dbe) (w 0xe1c4bc8a308427 0x235c45f8a9f0802 0x152c1918a911152 0x272c4e881d10436)) (q (w 0x9a4136899f1832 0x22fa10ac63b0b06 0x34454888a90392 0x58408e81150646) (w 0x18ec10a8371032e 0x28425b8c6515e2 0x18842eb8047004e 0x17542838213014a)))) (q (q (q (w 0x29401386df004a 0x72631d8db4823b 0x29dc22b8c6515e2 0x47410980a5004e) (w 0x9c05286df004a 0x10ac38688e2814b 0x22e42a685510866 0x10cc1208348823b)) (q (w 0x84e099854d0aa2 0x84c10aca9111c5 0x18ec013811d0c3e 0x47601289371252) (w 0x9c3728a810429 0x9449b89290c76 0x14fc05982148427 0x47438782130c3e))) (q (q (w 0x24dc494863b004e 0x1eca08ec025014a 0xda45f1842d07a6 0x319429e84571572) (w 0x18ec10a421b8142 0x8543e2821a842b 0x2944948937023a 0x360c01380250baa)) (q (w 0x296c46d40a5804a 0x2e0c2618379157e 0x27e208ec8fd1162 0x8e6012855d0a3a) (w 0x160c29c853d0239 0x47601380250472 0x1c3c3728a75040d 0x94013811d0a96))))) (q (q (q (q (w 0x15e42bd84388473 0x10ac0078d7d006a 0x16ac2a88ce30dca 0xd453a8b2c806b) (w 0x8fe2d58ce3083a 0x2ac20b2c165116d 0x34f40698a9f0572 0x2a5c54888d71a52)) (q (w 0x59431d89cb1832 0x20ac11f834d18ca 0x31940e441658b06 0x59438786e5040e) (w 0xda425789f882cb 0x47411c816508ae 0x7ec01380a50142 0x47601285d50bae))) (q (q (w 0x24620b2c5391231 0x209a0e4c11d0a96 0x310469d818719c6 0x165c534420798ca) (w 0x81c46e82bb157e 0x246425b89ad0986 0xc640b281c911fe 0x175408e88b31102)) (q (w 0x2840528027004a 0x5965208924823b 0x476012811d1b05 0x94c0e4c48d1821) (w 0x1a2434389d107ce 0x107c2c1859d04fa 0x22dc5e287c71082 0x17c55e8b9c840f)))) (q (q (q (w 0x8e60e283e700ce 0x1fac414898d04fa 0x8fe365851110ca 0x27440e2846d0391) (w 0x263413e8c190d0e 0x107c11f863b133e 0x17e430f8141040e 0x942ea8027023a)) (q (w 0x166a0e4c0251b06 0xf1a103c59d0472 0x31c10386ab0d5a 0x17e436585110632) (w 0x22043f1882110ba 0x29430f81411166 0x59401381c9023a 0x47601281c9124e))) (q (q (w 0x34ec52d8abf11c5 0x130c67185510866 0x28425b854b120a 0x942c188b90baa) (w 0x9c29c811d1252 0x285c6368acc82cb 0x166c1f38313018e 0x1fbc36585110b06)) (q (w 0x5042fc888710d2 0x5942a589050c3e 0x24a445c80a5004e 0x86c10a40a5823a) (w 0x9c2ea870f0426 0x9408e89371252 0x19c2cd40a5814a 0x1f140594165931a))))))))) (q (q (q (q (q (q (q (q (w 0x24dc10a861f0a7e 0x5962c181648167 0x9401380b30149 0x24c2052c11d1252) (w 0x1abc0dc40b39482 0x24dc05280b28393 0x1072052c11d004a 0xd42d58ce30a96)) (q (w 0x14e405084b718ca 0x2ce0b58190806b 0x14d4522854b1211 0x19c305805f0f2e) (w 0x305c6c480c302ca 0xaec1a78713172a 0x1b2c288803511ce 0x35a441a87f710e2))) (q (q (w 0xd649d892d117a 0x22f40b282bf190d 0xd42fc861f0282 0x20d443880270baa) (w 0x24b42c18025127e 0xfd42024027814a 0x1cec3bf873503be 0xa8424684ab0f1a)) (q (w 0xf9c1ef868914e6 0x287456c8687037a 0x21c420f88bd0b3a 0x18cc2fd8583106a) (w 0x175c0fd8027126a 0x24b4012893b0baa 0x30c0334025814a 0x2940128922804f)))) (q (q (q (w 0x2dfc2cc84e0804b 0x182c394800b05b2 0x2b6413c8688806b 0x153c01240a58c7e) (w 0x1cc22b85ee823b 0x29443d442078cae 0x26e40068cc7104e 0x84e1cf855f0ac6)) (q (w 0x85601286570721 0x8dc2b185651805 0x195c5cb81cb0d36 0x86e012821506e6) (w 0x25cc008800d0f7d 0x86c2b186f90aca 0x195c5cb81cb06e6 0x72e012854f042a))) (q (q (w 0x343bc8b5300c1 0x1f22030cd8117ae 0x18428e86e504c6 0x1bf42b186f90aca) (w 0x195c03682150396 0x1bd46204061804a 0x1bc6bd41cb804a 0x72e01281cb042b)) (q (w 0x158c083c1070df1 0x195c1f88b190396 0x9046b641cb804a 0x159433986f50686) (w 0x86e01287050ac6 0x8e6264839f1bad 0x2f5c5bb801b14c5 0xd342f882410022))))) (q (q (q (q (w 0x158c5aa86570436 0x9411c86730aca 0x81c0998563020e 0x18401286570396) (w 0x29ac3e88776820f 0x28401281070dfa 0x2d3a083c0610bb2 0x6242f881870992)) (q (w 0x195c03081070d6a 0x343ce4061804a 0xe7c2648212820f 0x9435a8189073a) (w 0x1ad20e5c0610ba2 0x3ca103c0250dfa 0x294449540f388be 0x12fc11b82148437))) (q (q (w 0x3415886a50be6 0x372429280f30f7e 0x158c2b2821b0992 0x174408e88fd11da) (w 0x81c2af81cb00c2 0x1a9210ac0250cae 0x1f4429e82b3097e 0x17c41318b4e8437)) (q (w 0x1594264821b0dca 0x85408e85630df2 0x17440128657040e 0x10fa030c1cb00c2) (w 0x254c454411d8f76 0xf8c4ae41cb9956 0x305c26684cf037a 0x167413e83150576)))) (q (q (q (w 0x22ec52689070b06 0x20c449588e511ee 0x72e42c81cb0fe6 0x81e46e858312f5) (w 0x81c655811d17cd 0x158c2b281cb0ba2 0x1a542af86190bf2 0x1843ea8141004a)) (q (w 0x21a08ec0250a9e 0x41a0e5c39d0fe2 0x1be44c3839d1372 0x15942b185250a3a) (w 0x19cc00883e0820f 0x18642b18565020e 0x1a5408e8ac70cae 0x942a7802500c2))) (q (q (w 0x236c0f18caa80c3 0x18408ec921020f 0x9437e8705040f 0x8de26d859e842b) (w 0x199411cc3a10df1 0x942a78206847f 0x331c54787a8840f 0x209c007800d0022)) (q (w 0x86a131c6310cca 0x283a10dc7d10c4a 0x237446b88d51a52 0x1a9414e82fa84e7) (w 0x1b9457c8acf097e 0x17e4501427986f2 0x9e61398279055b 0x22ac522876b0e25)))))) (q (q (q (q (q (w 0x9e43e9881311d2 0x2eca13cc27310b2 0x1ac411680af028a 0xd3415d8335066e) (w 0xbc1bc86e515f2 0x2ffc52789bd055a 0x130c55f42ad91fa 0xdc647488ab06d3)) (q (w 0x9cc1b882ad04f1 0x1afc131821b0df2 0x17642af85630aca 0x81c0308ac10a22) (w 0x227210ac025042a 0x1df444a421b96a6 0x9ce15d8a390576 0x202467783a1114d))) (q (q (w 0x372c139888d17ae 0x15942af8ac111b6 0x18410a85d10ac6 0x942a78025040e) (w 0x16b417186b0840f 0x9ce00a8462842b 0x1e1c2f18cc10bc9 0x9641a18729044e)) (q (w 0x8c239834d02a2 0x217c511860117da 0x216448d8921141a 0x1bf438286f504f3) (w 0x18456080250a22 0x3c10942ad840e 0x81c1318ac70df2 0xab42b285630abe)))) (q (q (q (w 0x19d44af4213804a 0x2f3c1ef88b11886 0x28942618a3b148a 0x24644d888591056) (w 0x326c1a0426391fa 0x445bb81c30036 0x2b1c6be8bd7001e 0x15942b182630a4a)) (q (w 0x2b042a7891b16aa 0x81c03082130ba2 0x18601282ad0abe 0x81e1cd8caf1755) (w 0x34ea109c6650df1 0x153c48f42638c32 0x3142030c061004a 0xe7467742ad8a3e))) (q (q (w 0x241c53888d085c7 0x3c635434191ca 0xd545174371801a 0x46a1b9c6cf0da6) (w 0x2a2a0bcc1790306 0x100c20081838582 0xec63aa81908723 0xf1e046808b0ced)) (q (w 0x27021e9c5831165 0x5a43b743e188e6 0xf8e1da83b704ee 0x35ba20ec40314e5) (w 0xfac358442d811a 0x12be39e824e8867 0x23e2013c0c9004d 0x22f225bc8f10c8a))))) (q (q (q (q (w 0xf9469344bf9622 0x225440d88ac8a3b 0x152655f88ba8a6b 0x248a2bcc3e511f1) (w 0x24d22cbc91d14ea 0x24222d5c1550c66 0x18ba2eac8f9155a 0x18ec4a045f3890e)) (q (w 0xf9447946219272 0x1c1c48e46738b36 0x27e2fd809e8cf7 0x23b234dc5fb1491) (w 0x17ec45a470d9442 0x1d7e61189008e1f 0x30042cd863114cd 0x1dae2c183e5151e))) (q (q (w 0x22c22cbc5971231 0xc2c4bb476f92aa 0x29c4456477d8582 0xdec3be4797914e) (w 0x21ec6b288d48efb 0xc2c43b479d9122 0xca4364430b8602 0x23f23e4c5090f67)) (q (w 0x2b0435847d18986 0x20262c189188fa7 0xef2406c63d1295 0xf0a40dc0970132) (w 0x23c22d43c388ce 0x119e25084f088b7 0x20ca07ec33301f9 0xc5c07f44f183ea)))) (q (q (q (w 0x10de25e843681ff 0x16aa419c2bb1a31 0x19b40e545ab8b4a 0xdc600883708397) (w 0x179a41ac56710c5 0x22c67945e78bd6 0x1d5e33887568bd7 0x313a2bec0110af9)) (q (w 0x183401a485f8136 0x38406f8cfe806b 0x11f45a4486385ce 0x1f0414885f71a76) (w 0x1be40c387610b7e 0x1c0c4a3c54f0ab2 0x19fc2d5495d8cce 0x17ae0c385ea8b57))) (q (q (w 0x26323abc3a10ead 0x137a4afc60d038a 0xdfc52f49618192 0x25de2e786a092e7) (w 0x25e646d87d1157d 0x1a924bdcb9d02c9 0xd3c29a499f84d2 0x21e618988788a6b)) (q (w 0x34008800f0f51 0x84e38082128f53 0x25da404c80912f1 0x12f44f949778562) (w 0x222a4bcc70b0b9a 0x2cd448449b99856 0x26f6404854f06d2 0x254a4e0c50518ad))))))) (q (q (q (q (q (q (w 0x23944bc89d18bf2 0x294446a49799a66 0x1de447386b312f2 0x15342a889bd11ae) (w 0x24b24bcc8090a9e 0x25e44dec8dd166a 0x26f24bcc8090a9e 0x20244bc854f0b06)) (q (w 0x98e1318cee9013 0x336a4bcc809123d 0x76c42d49bd8646 0xfd61fa897109d2) (w 0x20244bc854f1aed 0x212c512844a92f3 0x25e64bc88b08897 0xcfc2b185651889))) (q (q (w 0x2124f9c6b712f2 0x91a4fcc45f0486 0x118e4fc8463002e 0x35342b885f9079d) (w 0x246a4fcc92d114a 0x2e423149839306 0x148c1bb806f02c2 0x61c58c834b18a2)) (q (w 0x2c745848181030a 0x1acc35b89790ada 0x260c34b446393e6 0x254c49049839242) (w 0x248c6db8cf10bf2 0x1acc34b89f308c6 0xde431887f088c7 0x2e24f9c6ed0dd2)))) (q (q (q (w 0x25965848c5112ca 0x28361ce866d12d5 0x247250bc1e50be5 0x118e490846312aa) (w 0x9040e5845f0bed 0x4ec0bb41cb8cda 0x118c45841cb8396 0x28c6150868888c7)) (q (w 0xd2a231c6b308c5 0x6fc1024a4d8266 0x10e39187290086 0x91a0dfc2a91149) (w 0x2adc58d4a5b98a2 0x25f2532c61112a2 0xbe22f9c62f0be6 0xbe201bc0370072))) (q (q (w 0x9c42f9497d8ec2 0x299e13883768be7 0x2332535c26d039d 0x2812538c8cb0bf6) (w 0x1c3c45b4a058602 0x229461189348e1f 0xc244464a779276 0xe5c4b643098602)) (q (w 0x15742b087e492db 0x13cc30889a48fcb 0x2472540c55d0ac2 0x30aa386c91b0e1a) (w 0x236c43f88b1069e 0x2a2e4ee88c690ff 0x6660cc8dd90dd9 0x2a06192896d1501))))) (q (q (q (q (w 0x1f92556c98f11ed 0x118c192896d1502 0x2dfc5128ae89503 0x1fc35881db038a) (w 0xe1c15c830105ca 0x234443688311266 0x2a045454ab18fe6 0x3c44a84a819246)) (q (w 0x2ae630088b4956f 0x1aa434f828d0569 0x2ba61cb833c957b 0x3c00686c1006d) (w 0x158457487e50a1e 0x260a01bc4630aba 0xde2cb80370d66 0xd22287c9f919a5))) (q (q (w 0x143c4a046c18f62 0x15742b08a8b0a1f 0x2a043598697006e 0x370201bc59708c6) (w 0x274469d43ab8756 0xbd408e83ab1242 0x157419283ab03d2 0x1a5c23180370ac2)) (q (w 0x25f45b943ab8d66 0x335a3d8c0ed064e 0x25021d5c0370756 0x31642f847e5964e) (w 0x3f425687bf044e 0x149446d84c901e6 0x1f944a98dc90bf2 0x246455889408993)))) (q (q (q (w 0x165c2648ac1020e 0x1acc1d586970ac2 0x29a201bc463006e 0x2f4c1a14305860a) (w 0x209443087368757 0xa5c2fb44c98fce 0x118c2af80368b2f 0xae418082d6806f)) (q (w 0x234c6cf88c888c7 0x5560aa89ea8f7f 0xbda3f2c4c31185 0x209619289a50ec2) (w 0x2c6c515810d17ad 0x1a9a086ccc719a6 0x364445d497d8516 0x4cc09b4983920e))) (q (q (w 0x219c1a58343043e 0x2696045808f0526 0xd0a4f5ca6706e9 0x27e615a825f04d2) (w 0x22ec4518d651111 0x29444134a2b91ee 0x15342a88cc70f52 0x2a06300813c8f53)) (q (w 0x4da558c2270535 0xe1c4c14137949a 0x2fec2bf87809307 0x174c02387c90652) (w 0xd8466c457f8a0a 0x174e4a088bd1116 0x260e4a0898311a1 0x234c45e81b71115)))))) (q (q (q (q (q (w 0x15441d641b79212 0x27c4994a4d9a76 0x2be64a089391146 0x344a585c58b0bc5) (w 0xeb2079cbe301e6 0x115c2a8810113ee 0x43432d86a693ef 0x2c362e68aeb042e)) (q (w 0x25f6080897d0759 0x2c466318a670685 0x43435386a90526 0x85e2e68aeb042e) (w 0xbf417a8327111d 0x25ac120886713aa 0x1bcc6c1888f872e 0x15342a88d730afa))) (q (q (w 0x179c3604aeb806e 0x9c631782711046 0x25020aac1550f7d 0x18be49d85e792aa) (w 0x147c2908a6701e5 0x3ce1a1834b0266 0x27dc526810104e1 0x15f4447824101e6)) (q (w 0x3ce2a886b30a9a 0x29da138c32512d9 0x5542e9451f9b06 0x147c13887bf0afe) (w 0x15342a8857d01e6 0x1a5c359803715d6 0x1c2c2e787c881e7 0x147e4a8882482ab)))) (q (q (q (w 0x23ba2beca0b0d2d 0x27ac31644b7896e 0xac44d286a10902 0x9c6138851e8aff) (w 0x1acc3c4851d1385 0x3cc3d48ae91ae6 0xdc2a6855104e2 0x1b246528bfa84e3)) (q (w 0x9c428285cd097a 0xdc2a680f30e16 0xde437681b684e3 0x318c4bb41b7867a) (w 0x173c35989a50afe 0x9bc316451d8562 0x40425d821f12ee 0x6dc28e897d19fa))) (q (q (w 0x554025810d0562 0x3cc38586b30b9e 0x9c401b85510a9a 0x66451e833c821b) (w 0x1acc08687a90a1e 0x15442a680f30d2e 0x85a086c271006e 0x6de2e6897d161a)) (q (w 0x4444e082ad07e1 0x2fec4be81b70656 0x14142e684bd0d92 0x15342a88271021a) (w 0x1acc01b80f30e16 0x2022079c0370a96 0xdc34b80f30a96 0x436185887881e7))))) (q (q (q (q (w 0x3ce079854f006d 0x6de2dc84a30b75 0x85e24f849b0b6d 0x9c62dd88670b6d) (w 0xab64588c231131 0x2fca004c31b0011 0x16e40f881af1b56 0xc6e5db892283e3)) (q (w 0x16ec2db82970cf1 0x22946b2888a8657 0x23c219ec8f9117a 0x105422c43f19736) (w 0xd1e58c834688b3 0xe601c803b0b75 0x16e224dc2990cf1 0x128e13887611302))) (q (q (w 0x143e22e8669130d 0x12a28ec06f162d 0xa344d2821d0652 0xfc65f683f08a3f) (w 0x6b42dc849b0685 0x18742f841ab8356 0x1b4457c41ad8476 0x126e573834d1a92)) (q (w 0x79458c82471909 0x28422c87ed1afa 0x1534047808d0c4e 0x11646ae41e58aba) (w 0x208c50b84851afa 0x23435e81e51626 0x16dc24e854d011e 0x79607984a1094a)))) (q (q (q (w 0x143c0f983ad0935 0x357c047808d03ca 0x129425085b70b92 0x147a0f2c6b301e6) (w 0xec20682930756 0x7ac59d829313aa 0x7946bc84a304e2 0x16e20f9c0f30aa2)) (q (w 0x23e2123c28f0526 0xeae49d89351442 0xa3614682890b71 0x91c0f98db115f1) (w 0x7942a884a31af2 0x3401c41f381e6 0xea22cc55108fe 0x9042fb89d508be))) (q (q (w 0x11640f9849b8cd6 0x7942a882710946 0x296c1a541f381e6 0x35e409c818708b3) (w 0x2caa287c0f303ca 0x2c7412384a313aa 0x3cc195850f0116 0x2482195c1f303ca)) (q (w 0x2fbc292891d13ae 0x61c4b2450f88be 0x143c01c451f830a 0x7cc07981390a3e) (w 0x2aa4595450f8656 0x143c2b682710946 0x7cc0f280f30656 0x15b4595827083e7)))))))) (q (q (q (q (q (q (q (w 0x10d621a8af88657 0x22f445a809f1119 0x1724287c435116e 0x29222bfc0f303e6) (w 0x2a2400c863106e2 0x3400cc7c1087e 0x1b021b8c55108fe 0x9042fb85210be6)) (q (w 0xdc421fc06b0cd6 0x7cc2e481e50afe 0x4400c437181e6 0x16bc4084019801a) (w 0x2fbc50b85ef0142 0x4e428f808508be 0xdc42bf843f0032 0x3cc0f281f30b92))) (q (q (w 0x10fc09b81aa8033 0x128c0078ddf047a 0x375c33c81f08143 0x2840458139030e) (w 0x3c21f84348143 0x6405085c90d2e 0x143a09bc0f303ca 0x4dc09c81871bae)) (q (w 0x3cc00c80a10b92 0x16da00cc6b303ca 0x1a82050c4a1094a 0x91c146870b1622) (w 0x54008832b0cc2 0x4de2e080a10946 0x340d5c24713a9 0x1acc25181370072)))) (q (q (q (w 0x642f585c10142 0x126c5f9413781e6 0x2c6458441e58946 0x147c01c845f17de) (w 0x1fa409981e50aa2 0x4dc32a8b87035a 0x642e080a10d66 0x288c4a0403981e6)) (q (w 0xd3431886e9126a 0x61c5848dd703e2 0xe44ff800f0272 0x642e086b30142) (w 0x27fc007401981e6 0x4de04584588073 0x79628e8b190bd9 0x620f9c1f50b79))) (q (q (w 0x66c08a423d8a9e 0x44a195c13315da 0x10342db43718d8e 0x311421ac671010e) (w 0x642b1823d01e6 0x28ac4a98696887f 0x319c1b8447f9a92 0xcae0998aed0656)) (q (w 0x11fa1a3c3470a45 0x7ac02683470656 0x1be41e885b9048e 0xe740e580870b6e) (w 0x158c0798c450ce2 0x642af843f01ee 0xe746394247847a 0x91c37d8c450657))))) (q (q (q (q (w 0x642b1823d01e6 0x34dc33881f0848f 0xe740d541f1801e 0x3cc0f88247001a) (w 0x22aa0d5c0190ac6 0x28841f888930386 0x247451580091a92 0x1bec36186c50232)) (q (w 0x31141ce81cb18e6 0x17240268563047a 0x3dc07981ab0b8e 0x10c207bc0190abe) (w 0x6ac07b800d073a 0x3de00c80f30ac6 0x158c53286711541 0x3dc16f801901e6))) (q (q (w 0x330c3628c728233 0x3cc08c856314ca 0x6407b839b05be 0x158c32e8bf281ef) (w 0x3cc07b85c1067e 0x3de00c85650032 0x2b5a08cc66b0bed 0x7b419281ab90d6)) (q (w 0x8f63358b3683e3 0x31ca123c36108c5 0x180449e433f8742 0x17ec34343479262) (w 0xfc63388b3686e3 0x2342218ca2311bd 0xa4463a443f8efa 0x17c2231c11912fe)))) (q (q (q (w 0x1d841478c750d2a 0x118c22f841b07b6 0xe140ee44638cce 0x126e25c892088ff) (w 0x2392287c5cb0439 0xe84673451f8a92 0x356c4a188b88a43 0x15fe15886da8a93)) (q (w 0x1822d7c3a11991 0x11c10f40618b86 0x7b460445d383d6 0x17ce08288388bdb) (w 0x246a124c2650491 0xfcc2de4265855a 0x130c2e581eb09d2 0x2bca132c8fd04ca))) (q (q (w 0x99438642ad8b96 0x99648e855f0ce2 0x12aa313c585157d 0x2654225837112b2) (w 0xf7c5128919106e 0x246c47e84c3143a 0xa74558444b923a 0x107c288844a8c5b)) (q (w 0x9962af82650e1a 0x1abc186847f10c5 0x7ac59d444b899e 0x19e62618b6688ff) (w 0x1ad21f8c5c507e1 0x263a34ac39d19de 0x237c46a8d6b0b0a 0x148c13988748d7b)))))) (q (q (q (q (q (w 0x56c037815f197a 0x158c3c0819b02a6 0x1342af850d0aca 0x56e29a88ac82a7) (w 0x54c00485851472 0x1af42af83eb065a 0x41c1c6851e8013 0xe8467788fd0986)) (q (w 0x9941f886950012 0x79436040098abe 0x541ce813b19de 0x9bc37a86a0820f) (w 0x199413081cd0536 0x15fc12486a282a7 0x143c197842f0742 0xab40a985d3043e))) (q (q (w 0x27fc33282b103d6 0x237c33c88d682a7 0x86c45a415f87d6 0x57c0ad86790337) (w 0xe84073415b87d6 0x41c0a9815b03ea 0x1844ff8435002a 0x9942b1855f0012)) (q (w 0x1865fb88fc8013 0x2b0413c410787e6 0xb8c0048511073a 0xaec3e9415384ca) (w 0x236a0adc8b311ba 0x162c0afc8b1157e 0x240a984c302b6 0xdec06f83f482b7)))) (q (q (q (w 0x237c45a88cb149e 0x56c3f38861124a 0x9d437e84c30472 0x240a982650cca) (w 0x204298830e82b7 0x248425c8cab058e 0x162c35880ad11b6 0x10044d880330986)) (q (w 0x246452788591236 0x157c0a9815b00c2 0x262af88fd0012 0x240798aa70425) (w 0x31fa004c2650cca 0x17c20a9c8911ad6 0xfcc1ed828f0db2 0x23f4004866d17ee))) (q (q (w 0x56e004855f18ea 0x41e14a810707b5 0x56e004855f02b6 0x56c388810718e9) (w 0x118a083c0090abe 0x158c2af8b871672 0x1820adc66d0aca 0x56c1f981e58abe)) (q (w 0x28e2083c1070012 0x38442d858f0586 0x22fc27484eb01be 0x34a43e788dd11ae) (w 0x24641c888c682b7 0x21640ad89b10066 0x9d400481cb12f2 0x7942af88fd0abe))))) (q (q (q (q (w 0x240e588da82b7 0xcec0b58aba83cb 0xb5c65c89bd179e 0x100c18a834f10fe) (w 0x9d448c88b1016a 0x34401982df10b2 0x23f41d081cb149e 0x72c2af897900c2)) (q (w 0x41c0f2800902b6 0x231a05ac00904c6 0x10044d888590306 0x246403080330806) (w 0xbf2030c8fd11b6 0x32ac2fc85210982 0x3442d783a11242 0x2d403088db149e))) (q (q (w 0x240e5810712f2 0x1862af88fd0abe 0xf6c2fb85c714b1 0x157c14a82910946) (w 0x3cc33685650ac6 0x41e2e4823c816b 0x2d463a86fb1241 0x56e004806101e6)) (q (w 0x60e46383d71131 0x60a0f2c02f1575 0x236c48e80f3020e 0x72c03080b50426) (w 0x16e20adc15b0012 0x31d433681f50d72 0x1840ad80f3016a 0x158c2b28c450012)))) (q (q (q (w 0x25a41a883b48013 0x21ba030c6ef018a 0x2d620084030896 0x287a0adc38d0681) (w 0xae451c41838b06 0xbc67488168397 0x37c27541eb8066 0x32cc062421392c6)) (q (w 0x30644d886890d0e 0xa9c2ff86888437 0x84e10987288493 0x7da130c5850395) (w 0x3dc08e41af835e 0x7c62e481f084c7 0x2222132c3d10835 0x107442f426f887e))) (q (q (w 0x279431982738d0e 0x27a417242798bfa 0xb8e5688686854f 0x44006800f0f5d) (w 0xcb665984aa861f 0xcbe23a84771489 0x2219dc4b115c9 0x161450140098a9e)) (q (w 0x5b40b582e68683 0xf5e03384e08723 0x31c35982471281 0xc9446983291116) (w 0x255449d4247917a 0x1a5c4a089230e16 0xca612386c90d66 0xad4143828b0685))))))) (q (w 0xafc05e82d8850f 0x130c47d40bd8632 0x2401243f1898a 0x15ac004856c804b) (w 0x10765d784e087eb 0x13a455d8001080d 0x1c843c284c3149e 0x85f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,1013428125336658082),(4,2089179),(5,30789882634260),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,139654688628923),(13,9408713264989821378611),(18,136355080093915),(19,2545889393294543290374),(20,117570471166459235906142212),(21,1085498367583641769),(26,18777556361774039248715488758828417028),(27,136904634532059),(28,8892375605648972603550),(29,109414427410578),(32,145138219417609),(33,528130862587728608763308392004059899494404),(34,1024045),(36,11275534473),(37,13423018121),(38,13423149193),(47,15089778950057228369924),(48,534942657727371861212458492072659976765444),(49,56630956449865),(50,8389042205),(51,20855925909872747059740678),(52,47834258989081),(53,1062978720179380399),(57,13691617436),(62,14942214005766452543494),(63,441383553365065764),(64,1024029),(65,562980743438311444),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,92798869805986791267739453826226967045300015060795396),(73,68723637944349),(78,100616455241791),(79,69826572541993),(80,15571149007),(81,117269973957713831009583108),(82,62129655570479),(89,1297054836503805975),(90,299612622556970357865029173252),(94,544964694386090003),(98,2292105426830165765949484571869188),(101,10182836931263069331474),(102,102266796236910),(103,1053944575775580218),(105,8523726879),(107,59927142178848),(113,10256632915856673923090),(114,10256777031044749778962),(115,74960559008592153927794850),(121,16711991515),(122,128658297012351),(123,16711901371),(126,139650191056955),(127,544964694721716244),(128,1144045709810909342),(129,4464440851152175808532),(131,1121525515335098537),(134,100065759141941),(140,1058472919582498986),(142,138554170409146),(144,15121510078609214046209153087049875460),(149,7248511044),(155,8633932013240480686234),(158,1053942376886517823),(164,34088618950685),(169,6862945462283651186726),(170,1121528813467279513),(173,9298212973122646622332),(175,123157785362514),(178,32644797397580346506215430),(186,8523669551),(187,1148547110146531482),(188,7969853728537095381128),(193,56630352240695),(196,1148557009375551678),(200,1297054836638056472),(204,128658296979583),(205,128654135607355),(209,37783396483962196598063108),(212,32439284441120),(213,8560329682882506596518),(214,1085498367852109997),(215,819750801170038951),(218,4899495972),(219,127558852665510),(220,30789882757149),(223,1144006672785481777),(227,10773132750418941878306),(228,45633491083293),(229,53881908682805),(230,11544076450),(231,11544101029),(235,69825900961833),(238,2089281327771555914135819929124868),(239,10846928735012546469922),(240,10847144907794660253730),(241,128657893859437),(242,193134968324319696343904960528),(245,1753095),(247,1153054011597381808),(248,136904701305001),(249,8781695141206178586799),(251,819750800968704162),(252,1035923583082487970),(256,29139809910792),(259,77380661380294631497326750),(265,118431889817069935260017736142320153182212),(266,3800470677032324751383),(267,127558852665547),(269,279807698323423920401317855238),(274,8892402629997261094961),(280,737844302162181460226912567322),(281,14647174186978827886626),(283,53882311180309),(284,1153061708312797359),(286,1058473471284469929),(287,1153061708514123951),(290,1116992771199557683),(291,1144051206966288510),(292,62129789820973),(295,1342130966160039973),(304,58829711007797),(305,1135044011000332507),(306,963883583579685063),(309,77380144857964063808143528),(311,9297978751853001367611),(312,1044962120969011358),(313,2535581008154782316999547996930052),(316,4612194984016065781764),(317,91882494631631095138156576),(318,7248601156),(323,846779546162528424),(326,127558852419759),(337,562984042040238121),(338,563012083210625065),(339,71939646596686239668559922),(341,32439351566358),(342,8781690621113876734121),(346,97318457409704),(347,131954214576300),(357,1040415),(368,2555858464789129534723152861593606),(369,4169459615996836462671),(375,128655343722588),(376,7248076835),(377,13355901015),(381,544969643732148272),(386,247727119919251481),(388,11274756151),(389,10201014327),(391,1053955574180593770),(397,1144046262452748399),(404,9372067513309513195646),(405,1153061707843068079),(406,1513257308988751944),(407,7315578957),(413,574472188275695565923736166553),(414,1144024267790418046),(415,1153061707843035311),(416,7248633929),(419,1135043461243666541),(427,418867204697006109),(429,563012079989489709),(435,252231819259592726),(436,53881908715573),(437,2515206976177037316018260806860804),(440,62129789821008),(441,131953878605916),(442,855787295844196525),(454,138554169589859),(455,1071986469458370723),(456,252231819058225183),(457,571987942693027887),(458,8523276319),(467,1071985367463542883),(468,1040435979809480854),(469,1144046262452551806),(472,1765429197884588056),(473,562980743304069140),(476,69822679785510),(479,12175729348854992699467),(481,1486237360290619461),(483,1080995317913796767),(487,1085497268340482223),(489,15435849780),(491,203038186075097432160418791430),(493,1148547113099509926),(496,6577430605),(497,144294678647088453969743795054987790475282),(500,136353804124243),(501,12483739699),(502,128654135623748),(503,13691822274),(504,14631485523),(506,123159665295518),(514,12027664488512367419458),(515,12027736546106405347394),(516,12027736550504854511682),(519,328793562680729620),(525,963883583378350274),(526,1144031961552551956),(530,2271823016320594566124354790293510),(533,1062978717293699247),(534,113812272791734),(535,16949421709033603860578351676620144646),(536,1053944575775178810),(537,102266795999314),(539,9187564039926101622980),(541,8120508433),(542,140204444532860),(556,8633932013241286017178),(557,932356736383549611),(563,119310435016898),(564,50033282621466),(575,1121527164602540201),(576,9445818464106941358256),(585,8389533741),(587,138550679953532),(588,9445818463007429746864),(589,138553499009116),(593,1044962120968954014),(597,1513254010252525640),(598,562984042241630250),(599,1751958532250755109),(603,9371999958214516793416),(607,1144042963648503860),(611,117654656983057),(612,579387977797812130688010534940),(616,14647124667723489001476),(620,544968543952085028),(631,127558852591727),(632,8523364145387386757278),(654,16913113277),(665,32989040255012),(673,139103322218668),(674,68723168157732),(676,16644489273),(696,59380540547113),(700,139651399532613),(702,16711131228),(713,68725651423282),(715,1058456974851915943),(725,1144042955796766823),(746,1144031966519083100),(751,1342132618984276011),(755,1144052852273848373),(757,128655411134623),(758,77077581330128137985908905),(761,5608062417580499017736),(776,113261375971486),(783,139104127639708),(784,9372081028500267327591),(785,139104396091548),(787,58829375496245),(788,1071985916682657962),(789,8389353525),(790,8781505959233354866731),(791,1144052859924365365),(825,1080973869248774242),(826,7181082669),(829,1157564209167204464),(843,2039860),(845,62129789820969),(861,101716705083529),(862,1053952276451098682),(863,1053968771004825706),(864,103366643802266),(875,8389361709),(878,1144050657008746559),(881,77380660803779994600276016),(887,4161208337),(889,1144046262183968895),(903,131957099700276),(905,66524413337636),(906,1040435979809530006),(907,14499438098204019703812),(908,14499451609002901815300),(909,14647012050793696116740),(910,14794586003383372529668),(911,14794631044877875544068),(912,15089787958356128956422),(914,14462607681895216250904),(915,3252489),(916,14315015698961427202052),(917,188180185373013794954013704196),(918,14610163604140780027908),(919,14794640053176776130566),(920,14942204997467551956996),(921,3186967),(922,14351918195407746891782),(923,1582216129875072045039775274549252),(924,14610172612439680614406),(925,3186983),(926,3186987),(927,100063678734341),(928,3219733),(930,3219749),(931,3252503),(933,3186971),(934,3219739),(939,1148544913002389679),(942,3219787),(943,8634040058944506208297),(944,113262516822174),(946,3252519),(948,3350823),(949,9445818460799748464713),(951,15033409649),(955,9445872506202152861883),(956,927843789497942074),(957,9150409311109021220904),(958,47832715681817),(959,3187015),(961,3252551),(963,3187019),(970,855786744746107034),(971,963870382392565812),(972,127006881923199),(973,7449731145),(974,7379535391383689314357),(975,68726724861989),(977,2515296122368746694291070814126084),(978,3187055),(984,9187446935889221238937),(985,9445854489604351402137),(986,10182994570444435292181),(987,126451958202425),(989,1153061708111470767),(990,104465886920863),(994,1139541013624758459),(998,1058450378587496602),(1000,15034138707),(1002,132507057873052),(1004,5503483933),(1006,131956832206975),(1008,68725584134173),(1010,117659958665270),(1012,8892402629446632571036),(1016,1071985916682657955),(1018,873798394140835894),(1020,8892402629444485013660),(1022,8781695141206379839646),(1024,2576175528250441160245465306939396),(1026,59380540481577),(1030,970579147049783329211019296774),(1034,508939747201572905),(1036,32988906012713),(1037,4026990609),(1039,562982392772861993),(1041,9298240007917838893258),(1043,1035941175671111782),(1045,6913015815),(1047,968378385838825619),(1049,562982392571445274),(1050,1148536115231572022),(1053,102266125508775),(1055,132506654728361),(1057,69826169856070),(1059,65299866919487974748890956681046966276),(1061,62129789821002),(1063,569483248557709473859642834972),(1065,2089281327771039405301756061679620),(1067,981897980142665818),(1069,2089303612203088261587729672962052),(1071,4612172451722599923716),(1073,17115575208504905251154860536659836932),(1081,53881573138485),(1186,972895730301067417),(1187,9445881514501926084833),(1188,8389451853),(1189,14462598659850004201478),(1190,1582191371073917402547305542893572),(1191,15034024005),(1192,113261375897751),(1193,8389492789),(1194,8389533749),(1195,69826370822199),(1197,5839036483),(1198,1148554809949610209),(1199,62129319616557),(1200,50583038238749),(1201,14351864145614343290884),(1203,62129588461606),(1204,14499483139698522718212),(1205,1071985916682657967),(1207,1080992568865316916),(1208,34088551882790),(1209,32439150043162),(1210,3800308533151081578537),(1213,32644797573234476540100614),(1214,633902075796035822704527851678),(1217,9372081014210508816508),(1218,62129789820970),(1220,1769969080590188548),(1221,6577414194),(1222,7248601124),(1223,6577266724),(1224,562982392772861988),(1225,745477),(1226,56630687973455),(1227,56630956449871),(1228,1040449724912836774),(1229,30789882757125),(1230,13422370833),(1231,77380144857966262831521965),(1232,495452590436900937),(1233,279255616047169578),(1235,1040432681274646678),(1236,1153061708514517182),(1237,8389361723),(1238,47833319645209),(1239,77380144857966263972520112),(1240,712709),(1241,8523751503),(1242,69824827506767),(1243,68727060881444),(1244,9371630605861072052274),(1245,1884165),(1247,8523489359),(1248,77380440019376194557911200),(1250,1085496718316462281),(1251,1148521271623344282),(1252,1071984270166646953),(1253,69826572509222),(1254,6912786470),(1255,7382818886),(1256,15905824821),(1257,8523669583),(1259,8389533788),(1260,4563820564),(1261,562984042241630234),(1262,1040439),(1263,8389533756),(1264,8389533755),(1265,495452590436966473),(1266,508965588677877833),(1267,8389353501),(1270,128651249950725),(1271,123159933067357),(1272,1958015),(1273,129205166956671),(1274,1040449724912951449),(1276,855786745417285800),(1277,77380144830941916288123055),(1278,14832672962),(1280,70126220762173494508462216),(1281,7248560201),(1282,34088551882774),(1283,68727060914268),(1284,544972942334140441),(1285,8389361717),(1286,140203504656559),(1287,56630687973449),(1288,279253966779727917),(1289,9150512907099087233144),(1290,50583038238745),(1292,34088618926117),(1293,8523702375),(1294,7584178244),(1295,53881573171255),(1297,8389484604),(1298,876621),(1299,1866169870975619543302517343436804),(1300,117660227461206),(1302,69826169856038),(1303,1080966173539803194),(1304,62129789829167),(1305,68726657818665),(1306,1044962120432017571),(1307,1071983718196240547),(1308,6577381426),(1309,6174728212),(1311,490946789235949621),(1312,8523751531),(1313,8523751471),(1314,6174728260),(1315,6174687305),(1316,62129789829161),(1317,837761893560393765),(1319,712726),(1320,6912925769),(1321,10625563295380907720725),(1322,56629412667433),(1323,101167351980182),(1326,13355376722),(1327,34088820318234),(1328,60480052191267),(1329,270246767524986921),(1332,252230719546621977),(1333,12684951717),(1334,495452590436917327),(1335,53880633597993),(1336,1080992565644075062),(1337,62129588461638),(1338,8523751527),(1340,109414226124958),(1341,130857454854335),(1342,68725651234869),(1343,68727060791356),(1344,8633895951455629451327),(1345,97318457401512),(1346,128651384119348),(1347,463918595878494230),(1349,15033876607),(1350,7584178212),(1351,60480052453449),(1352,8523726907),(1353,16040058942),(1354,1071984270166532259),(1355,102263105110068),(1356,6912884786),(1357,12818833518),(1358,5369307206),(1359,572013784102264911),(1360,1071984270166646959),(1361,83571004350488),(1362,68727060938832),(1363,1121528814340202687),(1365,14832083052),(1366,1135017065582444580),(1367,572019281995948105),(1369,62129655382057),(1370,62128984006692),(1371,968387181864665239),(1372,128651249950772),(1374,77380144848956864553386152),(1375,53881573171253),(1376,15705358435),(1377,1080963973643755579),(1378,77380661380308926557708457),(1379,1153061708514156719),(1380,32439351566374),(1381,7248601161),(1382,307037240588836579333829165060),(1383,13758865594),(1385,1076469725167837367),(1386,441390150434840597),(1387,1040435979876753577),(1388,7382818854),(1389,136355617022187),(1390,1040435979876753583),(1391,7969898738139854856261),(1392,855787295844081821),(1393,1058450378654703779),(1399,7181393970),(1400,126456320483430),(1402,77380144848943669944123561),(1403,68727060914236),(1405,6107619398),(1406,58829375496247),(1407,499930348655099951),(1408,1067481766225600674),(1409,1071986469458534605),(1410,1139539911093215405),(1411,884741),(1412,12617998495),(1413,495455339820146730),(1415,72846304040971588737613878),(1417,1062978720179642575),(1418,1071983719337287846),(1424,131957099831405),(1425,7248633924),(1426,369332556396912677),(1427,12483739775),(1428,76473450493255292561400016),(1429,1040449724778561682),(1431,1248968329119399527176746130041626525287186438),(1433,1144042956669296749),(1434,1040443),(1436,1085498367583789254),(1438,15121631802781931071988749865056337926),(1439,1541591888941272553707278082113540),(1441,53881573171235),(1442,1053942376752324662),(1443,59928887050277),(1444,119860459299015),(1445,562982392772878384),(1446,1044953874698936456),(1448,19042647932984935764508708),(1449,3959857193),(1450,11275280441),(1451,6107619350),(1453,6174687309),(1455,1144016572148334655),(1456,119861129478212),(1457,104465954168855),(1458,1144006672785039413),(1459,7181320242),(1460,8560329699376322068646),(1461,58830784970802),(1462,62129789599785),(1465,968378385838825625),(1466,544997681480040489),(1468,53882177216562),(1469,1139541563380416668),(1471,1751945887061426180),(1474,16711942268),(1475,1085496718383702214),(1476,6107578445),(1478,59378191736873),(1479,2693476862731758125081),(1480,1144046254264148023),(1481,8389353492),(1482,32439351549981),(1484,128657222557782),(1485,7248355364),(1486,6174449683),(1488,837769594638147638),(1489,499930348118155300),(1490,136355146301539),(1492,5503524884),(1493,77380661222659848177696918),(1495,139652339056723),(1498,32988905807891),(1501,15033761851),(1502,1071983719337238694),(1503,6912811044),(1504,4899520520),(1505,1144046262451822644),(1506,1080990362929848372),(1507,15704285236),(1508,61028734484559),(1509,9445854489053589078169),(1510,9150639029325103300719),(1511,5838643219),(1512,968378385771602073),(1514,283757564930498568),(1515,113261375897652),(1516,8389353532),(1518,8389042221),(1520,130857723322411),(1522,900763910636969992),(1525,1071983718196240559),(1526,8389484580),(1527,120960977551519),(1528,817072465820247528577188773914),(1531,712774),(1532,68727060521013),(1533,574473699433001613256558190728),(1534,1080966173539385397),(1535,5839069251),(1539,60480052076579),(1542,50033282621513),(1543,62127574786089),(1545,69826572542014),(1546,5839142919),(1548,7584202769),(1549,306275564543836180),(1550,1747441190875791432),(1552,9445818463005819003055),(1553,62129588052009),(1554,117661368910023),(1555,8389492827),(1556,30789345812518),(1557,32988906012697),(1558,508940846780317743),(1559,68727060693040),(1561,252230717868785672),(1562,6174760986),(1564,1085496718383702182),(1565,13691838661),(1567,9187518980837935972488),(1569,5503361059),(1571,1148521271623344298),(1572,77379554481080115716653208),(1573,445889352217042980),(1574,486421748863377444),(1576,104466155413658),(1577,1144006672784990245),(1578,9371630605862884007959),(1581,72846340934460285912662152),(1582,45084540575769),(1583,59927544922157),(1584,75264524574546076341141640),(1585,138554371817629),(1586,139101912670395),(1588,55617339931267281554931848),(1590,30789882716180),(1591,170849024859902946555495235588),(1593,1153061707843092655),(1594,1153061708111863998),(1596,47833655189529),(1597,1630295),(1598,7248355348),(1599,508937546970218532),(1601,8670897547437199876254),(1604,1751954682080706564),(1605,72846340961471986796920994),(1606,1049443179064270998),(1608,1053959968133062742),(1610,59380205002793),(1611,74962256325246107747139769),(1612,32989107314727),(1614,54431328804884),(1616,53882177380402),(1617,571987942693027878),(1619,30789882757165),(1620,68726724976693),(1621,8389492795),(1622,4169450580208131653679),(1624,47832917016605),(1625,5839134797),(1626,117572721930475793989894150),(1627,6174760980),(1629,1153060608667254845),(1631,968383334043803814),(1634,51132458631204),(1641,1144027566728003710),(1642,873803341943267476),(1644,32989040255001),(1646,1148557009174143166),(1648,8523096095),(1650,1153061708312830135),(1652,5839044630),(1654,1013428126947401881),(1655,1148557009375183023),(1660,1135033564565127261),(1671,7181205540),(1674,1080992564704575596),(1684,117660227100730),(1686,131955757547603),(1687,8855491124151589601332),(1689,1080966173673971770),(1693,129758144225455),(1697,1144046262451945540),(1700,138554573144173),(1701,837769594772381754),(1703,15637995717),(1708,9298212981914779746415),(1709,136351656124469),(1714,40135731519513),(1716,139646433435705),(1717,102265856147493),(1722,8855473085557985108026),(1723,139654621249656),(1729,131957100691583),(1730,4464575970687882510377),(1733,113262516879511),(1735,138549740404773),(1744,1040435979809579158),(1748,123157785600063),(1755,128658297323647),(1757,106663500800151),(1758,128655343738986),(1759,131953878622320),(1761,418867754452779037),(1762,12483272765),(1763,102262970744890),(1768,21103583714416332946942206356913963012),(1769,7600900832114974679198),(1771,1058450378587398298),(1772,1035927978377003071),(1773,1144046258962169919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2178986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a21ac18507e9 0xd7c394443f9076 0x310c16e82bf12c6 0xae44c5444b8d62) (w 0x155c2a9876088c7 0x2482258c2f905ee 0x7f459f44b993de 0x263434482f104a6)) (q (w 0x94e1e0840483fb 0x28a1e0c6b31281 0x20c4a040a38c16 0x27ea041c8bd11a6) (w 0xe1c46244c1851a 0x143e25d8abc8a1b 0x243a28fc3e511ed 0x2502290c9150c02))) (q (q (w 0x2d1446845359666 0x10c621888e48a9f 0x3f65af80fd1a95 0xd241a1817f0201) (w 0x158e5d088d08abf 0x2ebc2b2c00907e1 0x15b61e68c8a8ad7 0x17ba2bfc3790689)) (q (w 0x165e5c386551692 0x1ac22d7c0ab0b25 0x16bc06582cf1912 0x11d4394871f0e86) (w 0x1b3c26e825d029a 0x1782065c4c517b2 0x2fea223c4470c8e 0x6c466a45af969a)))) (q (q (q (w 0xcd416b82270176 0x1c4c1a782bb0366 0x13da0d8c2ed06f2 0x2840d9c271030a) (w 0x13fe27f84130b8e 0x1ac20b1c1630a8d 0x2dea2c8c4cd0b22 0x316a2e9c06d0476)) (q (w 0x2e1a2ffc5050b9a 0x2a6c17e46338b82 0xf6c2c2830e8cf3 0x44006803b0c22) (w 0x2a4c2de403b801e 0x1bb404e87f4861f 0x440078611001a 0x9ea04ec9dd12a2))) (q (q (w 0xf14226418f831e 0x18462658b3d09d2 0x1ac401d8583104d 0x3c0068bd70036) (w 0x47c61a400d8022 0x215c262800c801f 0x3604e8cd30012 0x460de84d10d61)) (q (w 0x1be200dc5fb11e1 0x225a01dc42d094a 0xe8c006409d96a6 0x1a5637488d289a3) (w 0x1bb235cc5590019 0x32361c6e9050a 0x17b61d083a30bda 0x230a153c631054d))))) (q (q (q (q (w 0x24fa362c8d70582 0x94409046c78dd2 0x1b540d383c908d6 0x69e19b83350a2a) (w 0x1b3c128c46f1565 0x1eb430989490ca2 0xf264a5872112d2 0x32235c4111671)) (q (w 0x244a330c6610cbe 0x14a448b46d58a52 0x7b42e28c388db3 0xd60a880348db7) (w 0x15fa37ac5511691 0x1ab436882e5069a 0x20ec096830d1406 0x234c2dc894103a2))) (q (q (w 0x3447c861d0db6 0x1f5425e8619107e 0x1a9c25a86a10bf2 0x2e1a2bfc5c50caa) (w 0x19542fb861d8dea 0x12d441f800d0afe 0x195449f84810d4e 0x11e430e44818b8a)) (q (w 0x15fe32a85ef0d3e 0x34406c81131115 0x22f404183670176 0x1c484408391a6) (w 0x15fc3ea81930106 0x24fc469830d03a2 0x20ec23c8c648107 0x17c42f7869f0dca)))) (q (q (q (w 0x82c04186190a86 0x171432a81e70412 0x1b6c24082b10566 0x186c25d869e8107) (w 0x171404185b88177 0x28400640838caa 0x171424082b10106 0x1bc2e285968107)) (q (w 0xd9e158800d1626 0x1bc1b3861d0bdd 0x13b21b3c5c50caa 0x132c220850718aa) (w 0x1c1f989090836 0x11ec22a85b7011a 0x17140f3820b0bde 0x1cc15886db11a6))) (q (q (w 0x19541b387e9122e 0x19542e285b90566 0x106c581800c8837 0xacc32a836700e6) (w 0xb0c63743678562 0x1a7434c83668837 0x2504613891686cf 0x19542bd86a288f3)) (q (w 0x11e4097852288f7 0x153423c412f8dea 0x19542db812f001a 0x20fc23d85f90faa) (w 0x2aac38485c506ce 0x25042e2847b0bf2 0x4be041870906ce 0x4bc30d84bb0d45)))))) (q (q (q (q (q (w 0x171432a808306ce 0x21c00640839246 0x32042c0850112 0x28413840878cd6) (w 0x222c31a88828113 0x4be2a981b28143 0x16345bc41b3882e 0xc1615c830484e3)) (q (w 0xd9e4558a511159 0x3223cc5690019 0x1c6a1cfc39f073a 0x5fc1d6447b9886) (w 0x7f20bfc3490686 0x1f320fec95f0c1a 0x61c00643ad872e 0x17dc23e84608903))) (q (q (w 0x19a458a44618be2 0x1c5c1ee896888fb 0x18f4536868687bb 0xb740a88c6e8af7) (w 0xc640058599017a 0x1abc01a40bd818e 0x183405e84e11412 0x112a01ac0c70632)) (q (w 0xb6423a83df0d5e 0x160c2b8859f18da 0x31ba05ec3110386 0x2c16e82bf06be) (w 0x3218ccc6d05b2 0x1602225c6590cb6 0x15fe348868f02f6 0x2da213dc77304f5)))) (q (q (q (w 0x5f422c458d802e 0x2afa22ccad305fa 0x161422c88e70ad6 0x20fc00b86db126a) (w 0x16ec20b85b90cc2 0x116645e85c503da 0x6ae0f685c50355 0x2b4c47382ff0361)) (q (w 0x16ec2dc81b70946 0x24fc45e81ed0b8a 0x6ae22c81ab064a 0xbf42dc81850cc1) (w 0x6ae2e281ed0356 0x6c625081850019 0xfd20dbc55b0019 0x15640db4459894a))) (q (q (w 0xfd60c383f4836f 0x163c35881a50b59 0x165e28385808b1f 0x1f230dc6011139) (w 0x22f230ec849101e 0x1be232cc8e70576 0x33bc0db465b830e 0x2e605c80848d1f)) (q (w 0x1342348c38111b1 0x1a662ac868f047e 0x236046808b0cf9 0x1a7645e8b6511cd) (w 0x1bd646184cb1189 0x229a0f3c1e71331 0x275a086c30b021a 0x2dc09f430b8a52))))) (q (q (q (q (w 0xa4c623834b06de 0x12941e386771756 0x16da05bc39b0df2 0x3f437543c7882e) (w 0x98a37dc3290cef 0x1c362a582638d66 0x1d0e5e18a971179 0x222c0508a9110f5)) (q (w 0xc4c1d940a1910a 0x56c1f58743018e 0x1acc38681f10142 0x28607980090032) (w 0x2419485051245 0x1a9a0adc0f30b92 0x3321d9c5b90412 0x1b240f883b30c62))) (q (q (w 0x474282870b097a 0x3cc2e480090032 0x286359815b0142 0x15e40adc9ad1211) (w 0xece07e86ed1116 0xecc4548bc70f2d 0x163413381cc8767 0xc940f68c3f1402)) (q (w 0x64050804b0766 0x28607985c90012 0x2820e6c6b30239 0x255c46d40a18e1a) (w 0x6449188c70636 0x142437d431b8012 0x172400480190636 0x3cc0f880a101e6)))) (q (q (q (w 0xc6c0aa811c8637 0x2400c86b30c62 0x154413140a18142 0x342a681cc823b) (w 0x11fc0048019023a 0x22f2050c0f30142 0x61c251411d870e 0x2cac27a83a8839b)) (q (w 0x10640c387b084c7 0x98a18dc503128a 0x140c4a2831b105e 0x1acc49c4263864e) (w 0x24ec5c886ec8637 0x11fe13188cd0767 0x11fe23f85551239 0x25746a48953116d))) (q (q (w 0x128e18d86cb123a 0xeca2c6c6ed1275 0x36fa1d9c8cd0946 0x14a400cc9110032) (w 0xf94359893909ba 0xc9c5e58d2d11e6 0x128c49d847f0766 0x18ac00c43b38cf6)) (q (w 0x128c49d83b31272 0x14a418d40198d2e 0xecc07989108767 0x282c18d40198032) (w 0x12c200cc6970032 0x13542cd43b381da 0x1ff223fc6ab0d9e 0x26d2251c00d0cd2))))))) (q (q (q (q (q (q (w 0x8f425144b18986 0x1eec1d186b8847b 0x47608e88a68947 0x35d200cc0191109) (w 0x293a26ac6e9166a 0x131460640e181c2 0x21f45ec88888cf7 0x4e009813e8d4f)) (q (w 0x21200ac015027d 0x3bc042413b8276 0x4d609a808481df 0x17ba042c1310109) (w 0x4d409b41318cce 0x4fe33387fc826f 0x111a194c0090651 0x5c2b644478b16))) (q (q (w 0x15b62c1857a802f 0x2da2bdc6e70de5 0x1740fe40b78012 0x4be27c812e83fb) (w 0x16742cd81bd07b9 0x1d9c0f043dd9312 0x31d421681cc8d73 0x35ac26c88a8839b)) (q (w 0x74c637859e8de7 0x183405181531912 0x5343e78849101e 0xae416c80c30de6) (w 0x35ac35988e3062e 0x54e47288a903f6 0x322463782550085 0x2e345cd858903a7)))) (q (q (q (w 0x53406181530b3a 0x1bcc60782d9060a 0x35ac3e78849101e 0x1acc471831703f6) (w 0x53647288a90572 0x54e37f87bb036d 0x285435680351929 0x95618b81c314d2)) (q (w 0x1fe35586af00fd 0xc1615f80c305b1 0x28fa379c2d10d61 0x167c68787a304ba) (w 0x325237dc317171a 0xb7463786ad04ba 0x3fe18b80ff05b2 0x95c16a80290085))) (q (q (w 0x310c637402984ba 0x1f3c424880f0052 0xf7c1f2830500fe 0x16240e98c4a8053) (w 0x3fc06380290b3a 0x212440786fb07ca 0xa618b83050f9e 0x1e62021c0cb1725)) (q (w 0x2ff434b40cb89ea 0x239207fc6b311ca 0x1de20e9c6b30afa 0x270420884c102f6) (w 0x1243ce85ff097a 0x5ee2e0870b0d2e 0x5ec19385090d91 0x149446d870b0b82))))) (q (q (q (q (w 0x14a446c80f303e2 0x3fc45f86b311ca 0x8fc0db40ff83a6 0x236a0bdc8db117e) (w 0x34452741d3836e 0x23c04583a11756 0x1c620e9c8bf03a6 0x25a40dc87d9057e)) (q (w 0xd740e28c4c84af 0x30c27042d58c1a 0x16c30583e707ba 0x290c165894b04ae) (w 0x95e16a84b11886 0x239c3e78849101e 0x104645484e71a52 0x104427ac3151151))) (q (q (w 0x3fc0e988e311c2 0x15f64a48dd08823 0x216c3b381df1399 0x5d43e788490c3a) (w 0xb2c62186b1057e 0x22a426189950b06 0x9ea30ec1d311ce 0x2cbc2be427b8296)) (q (w 0xf7c06488468e1b 0x252c23a80bd060a 0x160c0eb85710b3e 0x1f3c424880f1ad6) (w 0x75e16581fb1152 0x13d430e8583153e 0x3fc47181d311ce 0x136c505802883a7)))) (q (q (q (w 0x32542cf84750192 0x137230ec2dd1896 0x310c0148c6f198a 0xd741af8d29060a) (w 0x22446b5861d1b8a 0x139c3e78849101e 0x31ec2dd40299152 0x19fc01481ed0b8a)) (q (w 0x3fc471841109ea 0xa60e988dd117e 0x1b3a0e9c40709d9 0xd762988a4508ea) (w 0x70630681c11735 0xe92208c3e116b5 0x18640c48d3b0cb6 0x2b120c4c6990cae))) (q (q (w 0x72c01443a58ba2 0x22a42c2855511ae 0x310a23ac8df0dfe 0x1bb227ac1bd00fe) (w 0x24473861d81fa 0x1d0e29488d90e33 0x23943a182df01fd 0x1acc4728dc70d66)) (q (w 0x127624e83f481ff 0x1c1446c852906e5 0x11440043738012 0x1bb43e78849101e) (w 0x239a3a1c35d0962 0x236c014874306e6 0x54c23a437391ae 0x95a3a1c8db117e)))))) (q (q (q (q (q (w 0x238212bc4c3062a 0x203c01482570e12 0x3fc47187cf1092 0x1d0c47388a911b6) (w 0x235c1b988e50053 0x10c05f841a84af 0x2e4c2c98b610dae 0x212440788d90a52)) (q (w 0xb7c38c80810f9e 0x3f415380cc817f 0x238c18682df11ce 0x1bfc46d40cd81fe) (w 0x161446f80cd039a 0xb7c1f588a90396 0x235c69480bf11ca 0x104c09740bf84ae))) (q (q (w 0x236a05fc0bf11b6 0x29d446e40cd8aaa 0x2b6c594412f91ce 0x112c07f81cd8d6a) (w 0x334473855701ea 0x4bc47084bd017e 0x4be46d80bf019a 0x1b420bdc70502f5)) (q (w 0x160c35889b7059a 0x1b2c35a4257945e 0x21cc01442a781fe 0x2fc46e85831a52) (w 0xa9c472812f11ae 0x21cc3a140bf9152 0x236426285831152 0x3fc05f85a5004a)))) (q (q (q (w 0x7ec6b58b50825f 0x22fc1f5897503b2 0xa9e07f88e3062e 0x3fc0fd85a50bad) (w 0x274c0eb4373817e 0x236c1b9817b11ce 0x238c18b82a705be 0x1744699417b81fe)) (q (w 0x132c12b41d7817e 0x33409788d711ca 0x9446c81d711ce 0x174447080ff0b4a) (w 0x33605f817b1122 0x22a2097c4430a29 0x53401440cd819a 0x3fc46b86b50d96))) (q (q (w 0x170c47085cb1122 0xa605f80cd11ba 0x53443d89f5117d 0x1ad403f86cb04aa) (w 0x21244078a4b062e 0x224407f88e30f9e 0x23742e188e10b96 0x22a401480bf019a)) (q (w 0x224436d88be8053 0x2fe32689a080ff 0x1314694854b11b1 0x23541f280c909c2) (w 0x33645488db0052 0x1020a6c0ff0d69 0x11c42728429018e 0x2dfc391872908ee))))) (q (q (q (q (w 0x280c0e181c5037a 0x5ee1f286ab0b3e 0x11bc1ee8b8d0e49 0x167a0ebc05d08ee) (w 0x1ca464482558de6 0x1bec26c807e84af 0x183412e88dd11c2 0x263c2d188df0b06)) (q (w 0x75c36581c50cea 0x137462e84e10186 0x53445483e502f6 0x235407f88e3019a) (w 0x203c42487cf0052 0x138406181d704ae 0xf940bd84dd18ba 0xa446a80cd1152))) (q (q (w 0xa63e78849101e 0x1c3203fc4a30df1 0x7142d140cd82ea 0x2bd20a6c7290146) (w 0x5f400a42578566 0x5f400940159b76 0x12cc34f4013802a 0x180444140158b86)) (q (w 0xc4434b834684bb 0x22ea153c61b063a 0xa9e15388a30622 0x2402159c60111e1) (w 0x15f449243178c02 0xdce300861510c2 0x106e30086150991 0x22627b80eb0111)))) (q (q (q (w 0x1064078803901dd 0xf1c0774039882e 0x14a402140eb8cc2 0xf1e30089248087) (w 0x126635084990cf9 0x128e2b0855d0019 0x14d2272c02b1641 0x1974365859393e2)) (q (w 0x78a272cb2109ca 0x175e20984f709f2 0x28d42eb80f101d5 0x3ae59085c30826) (w 0x61459086611671 0xbce075831705e6 0x19742da86790a69 0xbcc3658b210c62))) (q (q (w 0x7d42a8800c8b6b 0xde426582fd0a42 0x1c1429a86ed09d2 0x170c2fc85b50d3e) (w 0xbcc07583170d96 0x78c59084bd07e6 0xbcc52b40eb8566 0xbb4187853485e7)) (q (w 0x106a187c3790746 0x10c2274c3b5053e 0xbbc36686cb166a 0x14d42ad81e28b6b) (w 0xc3c09b86cb0b6a 0x170c51a86cb05e6 0x7cc00642f39642 0x170c07582f30cc2)))))))) (q (q (q (q (q (q (q (w 0x164a075cb210566 0x170c2db81f38cba 0x3ac3658b21081a 0x197c23540eb8566) (w 0x3ae59082b301d6 0x7ce36581f31641 0xbce2e281ed0b79 0x28dc2df8beb000d)) (q (w 0x164e0f981e3061f 0x154c2dac5570019 0xe8437685348b7b 0x106424083790d96) (w 0x11dc27444818b26 0x13a617780930d9a 0x11c44df81470835 0x40c213810517aa))) (q (q (w 0x9741a3861b007e 0x3b417f85c10b8a 0xbd413a80d10072 0x1b2c278800d05fa) (w 0x10641f980eb1642 0xe637684810b26 0xd841c081370861 0xea437686cb1572)) (q (w 0x105c240803901e2 0x1d5c41a40398b26 0x120401c853505be 0x1c140f140398d96) (w 0xeda081cb211352 0x13ac177816b0d9a 0x1b2c30d82a709d2 0x128417941058996)))) (q (q (q (w 0xe6c006848b020a 0x40c1bc83a30742 0x2c8436580090a42 0x40e01c831703e6) (w 0x11dc25880810835 0xd9436941058596 0xb2c30981050836 0xfc39541058962)) (q (w 0xa0c32582030fce 0xeec04986eb0546 0x41403b829f0712 0x139430d82a70596) (w 0x40c29a80eb0c26 0xe601c83170d96 0x1b2c01c89dd0a9d 0x3ae1868092807f))) (q (q (w 0x40e3828ac7036d 0x2cc06c8555062d 0xbbc36682ab076e 0x1bbc62f89690eaa) (w 0x33c18689ed0c26 0x2c840f180eb0206 0xfc29a80390a9e 0x40c067837b0d96)) (q (w 0x2c840f1803f0a6a 0xfe36580390a9e 0x1c04350828d036d 0xfc1a385c10bf2) (w 0x33e0f18b210d96 0x2a042dc81d112e1 0x153c06785350b82 0xd1c5908ab90072))))) (q (q (q (q (w 0x1baa01fc6cb007e 0x197429a86311502 0x1b2c01c8b21007e 0x2bd201fc3c70073) (w 0x27b41b940cf897a 0xe4560803f1056 0x3ae2b3847881b3 0x1482082c03901e5)) (q (w 0x2ae436581050c56 0x12ec2418c48820b 0x15540f1406f80de 0x14842a581e2826f) (w 0x80e36584c503e7 0x1b4c020831f0199 0x1ce421283650e4e 0xb2c30a88530afa))) (q (q (w 0x16b429a8283017e 0x24263882b13c6 0x132c26684cf0a42 0x2c8433f831707fa) (w 0xd1c01f8ac113da 0x10601c86cb020a 0x3362d682830b51 0xc5a020c2030081)) (q (w 0x10401f8137141e 0x113c1ec83ca820b 0x252c056875d0e2e 0x210c1658a8715f6) (w 0x274c263858f019a 0xc5c1fe8c150d62 0xfc56089ed0c26 0x1b2c29a80410072)))) (q (q (q (w 0x14bc0f94041820a 0x184c20d83650da6 0xe456080bf0082 0x1b2c082853502ea) (w 0x1b2c29a82cb007e 0xc5455c4041820a 0x1cd402c827a817f 0x206c376838b0836)) (q (w 0x2c8433f83611416 0x274c41581750c26 0x2ae401c8ac1007e 0x1a8a05fc0bf03f6) (w 0x52c1de829d13e2 0x12f42fc83650da6 0x1041598b2103c6 0x41605f86cb054e))) (q (q (w 0x1bac1dd86310449 0x274c06c838b19c2 0x1b2c05f82a7020a 0x78c25e803f0bf2) (w 0x10602082b31642 0x148416589e701b1 0x1b2c020802513a6 0x9635b803f0072)) (q (w 0x241b287e10a41 0x10636580250a6a 0x106a05fc29d0d49 0x184c03a807700f2) (w 0x14844f6804281b3 0x20ac01285350012 0xe4560803f0d96 0x1a2021c04101b2)))))) (q (q (q (q (q (w 0x265c20d80d98996 0x15540db831704ea 0x148401f861303c6 0x10401285350012) (w 0x2ae2012c0430d96 0x3cc29085291416 0x1b2c01283470072 0x1b2435d85ae804b)) (q (w 0x173425e85050d52 0xfe19581b68073 0x31cc0db40418e06 0x4161ce81b68087) (w 0x6da09bca1f1181 0x207c1c6414b8742 0x308c48741e390e6 0x132c0f141f39222))) (q (q (w 0x257402080ff03e6 0x1d7c48141e38012 0x80e38186f883e7 0x1acc53d85c103c5) (w 0x7ec18486970406 0x155455381f283c7 0x257410181e30d2e 0x2274577889683c7)) (q (w 0x2437c8a7b0b92 0x78e0f1895d0e06 0xcfc4628aef1195 0x25743818009036e) (w 0x196c11c800c83e7 0x78c0f942038ab2 0x78c15d869683c7 0x80a020c04101fe)))) (q (q (q (w 0x41437c41e38e06 0x4140f183ea820b 0x15ac35841e38e06 0x33e40d341f38dce) (w 0x20843f1885d121a 0xd641bc81f30b06 0x155421e86f90ad6 0x1040f186b30d2e)) (q (w 0x41407f80090dce 0xa646c540418e06 0xd641a180fe834f 0x10f46a486d1069a) (w 0x199437b86b30d2e 0x6dc33686710526 0x19c40db40418082 0x7ce31f880c83c7))) (q (q (w 0x8965dd80f701fd 0x272201fc6ff007d 0x10448e425d8b96 0xb2c65a86e884f7) (w 0xa7e2e58a00851b 0x17c2151c3df0b3d 0x41c25142a78caa 0x8944f780370142)) (q (w 0x24aa01bc4fb13de 0x18bc34b42258c42 0x9ee13d893a8567 0x1a5a177c5ab1259) (w 0x243a184c93312aa 0x13da18bc9110c6a 0x1acc184432b81de 0x2f6418b43098c6a))))) (q (q (q (q (w 0x2cd41b088e101ee 0xc6c18486e71786 0x1dbc13d83098612 0x1041e0427b970a) (w 0xfba13dc30904f6 0x17fc22083cd00de 0x1c2c2e685050092 0x22c2b74049897a)) (q (w 0x121c55e406f811e 0x18c433b430980e2 0x22c584826b0d3a 0x10fc64143178ade) (w 0x2e4006897d1bae 0x318c18b840b0aae 0x1b40ac8abd039e 0x3cc5a481630a8e))) (q (q (w 0x43c19386b30082 0xc2421b84a10216 0x12463081110b02 0x1c2c25e85050d92) (w 0x318c55e40b98b9a 0x19542a8854700da 0x2e4260826b001a 0x4442c084a10612)) (q (w 0x12f4359843718c2 0x14142e6870b0d92 0x1294135406d8092 0x42c27b8317011e) (w 0xf3407985ff02c6 0x1acc02089fd002e 0x1b240248327097a 0x1b428285cd0e16)))) (q (q (q (w 0x44461d85fe802f 0x1c2c36480171382 0x1b402485050b9a 0x1c42428abc802f) (w 0x1c2c25e806d002e 0x1b0400640178b9a 0xe641cb800c8093 0xa542dc406d8686)) (q (w 0x2e61a1855f02fe 0x1a5c00b86b30c5d 0x19fc36582b28217 0x142419e410f8782) (w 0x15e452a41118216 0x22f4496810b114a 0xc9c2a288d282b3 0x42c3598941067a))) (q (q (w 0x1a5c0e185c10d92 0x24ec385811102b2 0x42e49188a5021e 0x3b417e81f50b69) (w 0x4462c48b42821f 0x17520acc1f101e5 0x1494491850509f6 0x42c07985c90652)) (q (w 0x161c23d41638012 0xaec35887fb0f72 0x4a42ef8832839f 0x13c0e7874f0eda) (w 0x1ac4654807700ea 0x165416d41cf8576 0x32a435881cf0186 0x73e15d83590a52))))))) (q (q (q (q (q (q (w 0x73c261854b10a1 0x29f4294885510b2 0x25546158018839f 0x1a9a00cc2bb06b2) (w 0x1b2c04e890b02aa 0xa9c079409d86b2 0xaec6158bd9013a 0x89c00c802506b2)) (q (w 0x254c1c085f9095a 0x27625c8a7c8033 0x24ea14ac07b0251 0x117c23342a797f2) (w 0x334c4458bef0a16 0x2e1c46984a119b2 0x41c2e481630356 0xa9c004810b0142))) (q (q (w 0x42c07985c90652 0x28600c83590012 0x28436580410139 0x173c12386c8813b) (w 0x58e5ec8916820f 0x28400c8359013a 0x1c4c51f80108033 0x1cb41ac82bb062a)) (q (w 0x247c297881d0fbe 0x32a43698bdd08ee 0x242c00c81cf06b2 0x2f8425640118012) (w 0x27600c88cf06f6 0x28641687ef1299 0xc54123c4d705ad 0x2400c82bb0daa)))) (q (q (q (w 0x1ac2153c3590da6 0x32a415d8315147e 0x272153c2a706b2 0x4438286570406) (w 0x941538ca90bf2 0x182449b40119952 0x27600880191952 0xcdc419827f049d)) (q (w 0x244213fc3590576 0x93c25642a797b2 0xace03d837f049f 0xacc0948513168d) (w 0xa9c57b827f0152 0x1c7c39887510ee2 0x264416b835704b6 0x11dc04e83151336))) (q (q (w 0x240088ca90da6 0x460e783590576 0x12b44ed82950bbd 0x30c358812902e2) (w 0x1b4c65482bb09ae 0x8c4294806506b2 0x1c7c39887510ee2 0x73c15d8bdd1886)) (q (w 0x53c6548477003e 0xd6416d83590da6 0xaec65480250bba 0xd6416d86d309ae) (w 0x141c02640658576 0x1ac204ec113022e 0x1b4c6548595048e 0x44e15d806506b2))))) (q (q (q (q (w 0x4a403d8171049d 0xaec5118231015e 0x1cc43b8871f0ea2 0x1b4c23b81cf0042) (w 0x194654825b06b2 0x45e27e83e8815f 0x16543588513015d 0x12b44ed819f028a)) (q (w 0x1b4c03282bb0702 0x44a032cca906b2 0x64032893f1ad2 0x172419440118022) (w 0x1c2c083406581e6 0x22f2057c9230216 0x13ec0ad41078bce 0x554057888b117a))) (q (q (w 0x248c35981071276 0x58a057c10b0af2 0x22f41b0850500ca 0x42c49186b31282) (w 0x184c3984065815e 0x2be36986cf06ca 0x2bc297852d0e61 0x273424a8404815f)) (q (w 0x2132083cc0703aa 0x1acc434410b933a 0xd84188881a8227 0x56e359886c828b) (w 0x1acc34b814510d9 0x58e1b0881a828b 0x17ca0b8c63b1831 0x10ec43441cf81a2)))) (q (q (q (w 0x54c4304145828a 0x172c5f241d590e2 0x7b42df89c907e6 0x25404d863b10ba) (w 0x8c63188145107a 0x3062123c3151081 0xde437742318462 0x8c44b381d4849f)) (q (w 0x91c0b1886d10b2 0x7b442781d11082 0x13c0298145107a 0x1d403b805100f2) (w 0x174425e81cc83ab 0x18c4430810b039b 0x1a644388ad9145a 0x21b442c86b70e12))) (q (q (w 0x744420824702c6 0x51441e81ed109e 0x14403c804f00a6 0x2192085c07500ee) (w 0x73a085c10b03aa 0x25c17a82fd0646 0x42c0a2883d012a 0x26404b83bb06f2)) (q (w 0x2140394095848e 0x73e12386ee8217 0x1bfc34586310209 0xdec1c3884910e2) (w 0x211404c809b039e 0x30bc43641d5812a 0x26c432885903aa 0x40c438409b8132)))))) (q (q (q (q (q (w 0xeec5a583871092 0x21141238099012e 0x93c3474097812a 0x26c04b886d048e) (w 0x21c41c381ce812f 0x216404a8845012e 0x25e0ca8580812b 0x206a04cc0950225)) (q (w 0x26443683610602 0x20f442081f1108a 0x26604a8869028a 0x173c04dca7510c9) (w 0x10427d88710d92 0x213c0a2883d10b2 0x1e402780530132 0x21a403a807700a2))) (q (q (w 0x26c4384113812a 0x26442780410e16 0x14403c804f00a6 0x254434807500ee) (w 0x58a089c8590226 0x56c089884105fe 0x213a089c09510d2 0x13c029809902e2)) (q (w 0x1d403b805100f2 0x2774438415b90ca 0x58e04a88690082 0xc94364870b0135) (w 0x51441e8163108a 0x13c0298099109e 0x1d403b805100f2 0x254434804110e2)))) (q (q (q (w 0x20f42e7815a8137 0x26c04a8869028a 0x254434804110e2 0x1414528884c8137) (w 0x214404a88690136 0x14c04c884f0226 0x1dc0288079009e 0x1cda027c85900ea)) (q (w 0x146027801d005a 0x244a029cb491045 0x115403940758d66 0x90c11d8135025a) (w 0x27ec14589a880ef 0x8fc07540798b86 0x1be469d80ea812b 0x26e2c1882a8133))) (q (q (w 0x20a44188955100d 0x44e40e870b0e0e 0xba20a2c5c90f65 0xae40a288030606) (w 0x98c281880b100e 0x20840898031005e 0x43461941138136 0xb401781f1100e)) (q (w 0x44c3ff809b1042 0xb41008806821b 0x43440180318062 0x1404044410d83d6) (w 0x2f02044c5cb0826 0x30ca019c02d0066 0x204a016c02d005e 0x20840f580890066))))) (q (q (q (q (w 0xbe01888030136 0x1ffc18f802d100d 0xb6086882d005e 0x8f2017c47d010d) (w 0x91447140318b96 0x1fe32b807e8067 0x21e3528c210569 0x2265f6838d1559)) (q (w 0x77204dc155002d 0x13c394410d809e 0x51602789688227 0x1c7a02fc04f00bd) (w 0x13c03e415b809e 0x13c397407d805a 0x13c3904163805a 0xb439a4171805a))) (q (q (w 0x13c39c41cf809e 0x13c4a541d5805a 0xb44b141dd805a 0x806016871a83d7) (w 0x1c72118c02d0e2d 0xb4002423d805a 0x8fe0168988800b 0x216a121c02d16fd)) (q (w 0x13c0334245809e 0x13c59e4067805a 0x13c1b54247805a 0x68e02781a2849f) (w 0x482131c02d1911 0x289a090c02d009e 0x24213fc04f005a 0x592048c02d009e)))) (q (q (q (w 0x2b320b2c04f005a 0xb4013428b809e 0x13c0624027809e 0x13c3d140c5805a) (w 0x79602781e4852b 0x86a153c04f10c5 0xb4030421b805a 0xb4027821280c3)) (q (w 0x2d602780b48427 0xf5a159c04f167d 0x31ba16dc04f005a 0x10ba180c02d009e) (w 0x1842181c02d009e 0xb82184c04f005a 0xf22170c04f005a 0xc6218bc02d009e))) (q (q (w 0x2f218cc04f005a 0x25ea05ec02d009e 0x28a18dc02d009e 0x13c01a40a3809e) (w 0x13c0fe4035805a 0x13c01683dc83fb 0xcf602786fa8653 0x7ce016804f03e5)) (q (w 0xa36016804f0519 0x75a0a6c04f0299 0x5ea0ebc02d009e 0x282016c02d009e) (w 0x13c05740a1809e 0x2be0e78112809f 0x263c2cd825b0565 0x7ac089417b87ca))))))))) (q (q (q (q (q (q (q (q (w 0x243450788ea867f 0xd6610a84ec86af 0x24b21b5ca9b05ed 0x3740f5437395b2) (w 0xe360e78c1c81bb 0x77a1d0c3a109a1 0x17ba1d1c1d50eca 0x24521d4c6f9093a)) (q (w 0xf0634b86b31416 0x23121e3c0411215 0x31e445743c993ba 0x29d4488815510fa) (w 0xf0425c804100ca 0x23ac4e880388797 0x5542d284e70796 0x29d4488870b115e))) (q (q (w 0x12e40208065122a 0xc941e440398782 0xe447d80370d92 0x29d448885cf0e16) (w 0x12e40208065122a 0x7c41e440378782 0xf0425c804100ca 0x1adc03a8037121a)) (q (w 0xe632081dc806f 0x225a03ac6b700e9 0x243c48a80371466 0x24420aac69700ea) (w 0x22bc03a891512aa 0x170432a86a08783 0x112c4d7800c8797 0xf2c0fc82fd02fa)))) (q (q (q (w 0xd1411d8241050e 0x5f63858ae30686 0x3425a81ad010d 0x5f41cc83970896) (w 0x1d448a89530bf2 0x1c2c01b88af02aa 0x1941e4890b0782 0xddc0ab83ac82fb)) (q (w 0x2efa0fcc26913f2 0x243400b88eb0386 0x5f41e481f90796 0x244438589530bf2) (w 0x225c48588af12aa 0x24540328155006e 0x267c04341f980ea 0xe5c225800d096a))) (q (q (w 0x254c2fc81f90732 0xf244aa89110e16 0x24540aa88af02fa 0x242c032803700ea) (w 0x19434886ec806f 0x1d61e38037806e 0x170c32e807904d5 0x884133822280f3)) (q (w 0x5f63a381d482ab 0x7e654e86811405 0x1ae2110c271054d 0x32419f4005800a) (w 0x55c00942238186 0x10602089208027 0x1e4a0abc28f035d 0x25020d7c4ab00be))))) (q (q (q (q (w 0x22ea133c041092e 0x228c07b80ff16a6 0x22220acc26702b2 0xdc262851f18ba) (w 0xa1e02088bb02b2 0x241c14380ed06d5 0x25044958d5900c6 0x1040ac803711ee)) (q (w 0x99c0f88267064a 0x24cc6c78088851f 0xecc4834089851e 0x7c4495892100c6) (w 0x1040ac803711ee 0xa3e1338287064e 0x16241118311081d 0x303c2cf81b50382))) (q (q (w 0x228c28f87f31272 0xfcc31941b591ee 0x241c5288bf71256 0x29e2044c08911ee) (w 0x2dcc4a282f902f2 0x6d4044850301da 0xc9c147804d1b1e 0x22645d8267050e)) (q (w 0x5e616586c303b9 0x4d628e81350689 0x2a8420680530ffa 0xde44f985c709de) (w 0x2394318822504f6 0x2cd437486ed11a2 0x1044a0808913ba 0x88c05e405382b2)))) (q (q (q (w 0x5664af8c0f07be 0x5c192887311a1 0xdc262892b0b06 0x1734364804101e6) (w 0x22438586970a0a 0x260a01bc92100a6 0x26c00b84ff03e2 0x22402980371242)) (q (w 0x8ac19f40178082 0x178c1638449088a 0x3fa01bc6b10bc2 0x21cc46340198032) (w 0x2a40a181268083 0x2263ab80ea80a7 0x1a5a04dc44d0a29 0x6407b80750c56))) (q (q (w 0x3a408d40198d2e 0x2a0c35240f3832a 0x1c428740f78be2 0x46e05382e680e3) (w 0x4320cac21704c9 0x28644c6410d89a6 0x6cc19541b598be 0x70620985c3146a)) (q (w 0x44a0f8c321171d 0x123c36881cf06c6 0x5141d842178d02 0x85c14181f0844b) (w 0x23ea115c2a90322 0x99e5fb82658aaa 0x12e432084950db2 0x124c089427b8d96)))))) (q (q (q (q (q (w 0xa14294827b039e 0x740108204850f 0x863078250803b 0xef41b08529115d) (w 0xaa400e828702da 0x370a128c31d0042 0x7c4255428786ca 0x99a0f8c1cf0502)) (q (w 0x1b6429481f1091a 0xef40b681910dd2 0x51436687550f1e 0xa945b68a490226) (w 0x7436584b904a2 0xc7415482870042 0x14a4527826483e3 0x8ac670816b0db2))) (q (q (w 0x1d543c7848f0956 0x1b340a28a491566 0x7c41da835b0776 0xaa400e8021050e) (w 0x7618e86cb0972 0x76618e81d905d5 0xef20e0c4f90381 0xeda0b6c3b502da)) (q (w 0x2daa0f8c3850722 0x12841d0422b898a 0x94632e89a905e6 0x9962f5879505f9) (w 0x160c4e680cd0745 0x1ac41648036819b 0x26d41ae80ae806f 0x99e5e482e2815f)))) (q (q (q (w 0x116421a818104c9 0x242a0c0c39b0cc6 0x1d62132c6fd0d32 0x37c0a380b3047a) (w 0xaac0d4877d033a 0x243c46285911592 0x245c384818904ca 0x1c4c3ed8b351216)) (q (w 0xc5415d834f05ae 0x4448a80751226 0x165451c40b391b2 0x245437f87130dc6) (w 0x1d4489831513c2 0x1a4448b834f0576 0x2cc48841a98666 0x23ea0d4c3330352))) (q (q (w 0xccc48585550166 0x2cd448b40b39222 0x18dc1b840b38166 0x1d440ad81630952) (w 0x2a413b83e30252 0xcd452f819f02d2 0xed450887130fb6 0xaec16b81470166)) (q (w 0x1d44898315076e 0x6741d140a9869e 0x243453989670806 0x6dc0d486710552) (w 0x1554487820311f6 0x231448581530dfe 0x1a441bd837d122e 0x1c4c48a80a906fe))))) (q (q (q (q (w 0x244c19980b30022 0x78c05b401180ea 0x2a637f8153020a 0x68416283010b35) (w 0x96430487db0d5a 0x161423f86b08167 0xbc40f040b78c12 0x5143b482e50042)) (q (w 0xb843d387ad070a 0x863048cad0ca6 0xf8400ec01d0565 0x8435682c30b3a) (w 0xd8c1b283610c12 0x864eb830d13be 0xf0c2f2819f045d 0x11cc089873d0f0e))) (q (q (w 0x2fb459185850c72 0xb92094c609140e 0x7520a3c2f10586 0xb941ca83170466) (w 0x2cc2ce4169861a 0x14340a381690d5a 0xd8c09480211486 0xb7c30489df06ca)) (q (w 0x244c3ed81a3061a 0x544059402180ea 0x1ab44eb86d10b3a 0x123c01040b38c12) (w 0x4a63048a491566 0xe1434482170d19 0x4a40f082e5075e 0x5143b1801d131a)))) (q (q (q (w 0x275c0a880b3195a 0x254c3688363061a 0x1f6c03a89130c12 0x2ce4eb8531003b) (w 0x31d412081b70e21 0x9ec53f41298c52 0x1a340598147075e 0xc343048021091e)) (q (w 0x4a2010c0751226 0x245c511890f0cce 0x51c6518379075e 0xc3436582f10586) (w 0x72094c0751226 0x4a455289d708de 0x236448680210d12 0x244c30487db0346))) (q (q (w 0x77200ec67f00ea 0x11b43464021870a 0x277c1b283af028a 0x6ec172838503e6) (w 0xb0c13e898d14c2 0x182400e80b303b6 0x1d4489830d0fb6 0x2ce18a88ae803b)) (q (w 0x1a094c0751226 0x116c0854007946e 0x8ec03b800d08a2 0xae41c940778482) (w 0x51e26786b08217 0x16a20a8c011115d 0x2a44628ad9016a 0x23ec3ed815111b2))))))) (q (q (q (q (q (q (w 0x2d603a89130b16 0x24542fe89e504e5 0x2444486890f016a 0x23ec33286710cda) (w 0x27c448b8555036e 0x245a05ac6310fb6 0xde40db81698dda 0xe740a888d8833f)) (q (w 0x5461bc8169033e 0x15540b4c9dd122d 0x36840fa80ca833f 0x243c3748645121a) (w 0x2d400888d912d6 0x155448b85bd02a2 0x46457819f118a 0x4e03680130695))) (q (q (w 0x2d2c19a81d10c59 0x32e16083551592 0x22bc44b81c318fd 0xf242df81d103da) (w 0x23ec05a8bf707e6 0x4a609489110022 0x32340e883b91189 0xfcc06885b70b7e)) (q (w 0x24420cfcbf7149e 0x4a6094890d14ea 0x68e0a880b519b9 0x24520d4c129122e) (w 0x231448881a9003a 0x6dc05a8238803b 0x6a600e8129122e 0x90435780b7121d)))) (q (q (q (w 0xbf4068801309d6 0x1bfc48a89e111b2 0x244400888fb0352 0x245c0db81f50ab2) (w 0x4e0a8801d0252 0x243a05bc239122d 0x25ac48a87db04f2 0x1bfc48a89e111b2)) (q (w 0x2d4009890d016e 0x244400888fb02a2 0x740948917036e 0x760128caa8027) (w 0x81c03f891511b2 0x1c142ad85590d32 0xdec06540258026 0x2dc08188d8816f))) (q (q (w 0xc340db8151016a 0x4c4898025118a 0x960d1891500ea 0x73407b40b782d2) (w 0x243450d890f0c32 0x1bc05a84bd1672 0x9448b87090022 0x242037c01300ea)) (q (w 0x30a45c681d71a1e 0x26b444b8bcf0386 0x67c52287d909c2 0x23ac1ab8bff07ca) (w 0x34417e81d100de 0x22bc5fb8a4f07e6 0x54405a87db07e2 0x4c33f801111f6))))) (q (q (q (q (w 0x1d44898025122e 0x2cc05b88c5122a 0x2ba009c0751226 0x23ec3ed83f10102) (w 0x4c02282cb0d86 0x460088025122e 0x29c0c883290ea9 0xedc16b81f101f6)) (q (w 0x6e2009ca050572 0xf7c0898201057e 0x28ec63684e108e6 0x11656a84e0804b) (w 0x1f6406485990631 0x1d60b98a4e80df 0x16745018a19035d 0x30c0eb828a8103))) (q (q (w 0xb462e84e109ba 0xb618a82d507ca 0x6e406486af1751 0x444854091862a) (w 0x29e37e89a88023 0x802057c6070f3d 0x90c35840b3857e 0x2de3558c9c816b)) (q (w 0x46a065c5870811 0x31c07140ab8156 0x91415f814681f7 0x4a631c8a308237) (w 0x1b20a3c315194d 0x17d42f8817f093e 0x111419f41518856 0x19449f41698892)))) (q (q (q (w 0x3fe07f88e280cb 0x5ce22183d50911 0x5a0bfc9d302f1 0x4200bc6b30032) (w 0x6c47940198012 0x67e00b891e8037 0x17ba0d1c1710f59 0x30d203bc5f100ee)) (q (w 0x6a600480110972 0x1fa0ddc0170d69 0x283c362407f8e0a 0x22fc2c186b1026e) (w 0x24142658a98839b 0x1bd40e640338066 0x76e1fe8358839b 0x23520f1c6c50d61))) (q (q (w 0x15ac0f181db026e 0x2437381cd0b06 0x158c36941378aaa 0x30820c1c18311a2) (w 0x16040cb81b70faa 0x65e25e87050a0e 0x14940cb852904dd 0x2400884cb0306)) (q (w 0x15641cf8189026e 0x6da0c1c07f0e0a 0x1b146c28895074a 0x12f42aa81831186) (w 0xde42ac839f026e 0x420c1c07f0e0a 0x62447280090a52 0x15641cf81830e0a)))))) (q (q (q (q (q (w 0x224410a81d8832f 0x1a7c0f585d10802 0x1b5c2fc86130226 0xb0c16281970d9e) (w 0xc342c180930d62 0x239446b88bf0996 0x2400881830f9e 0x62409b84bd0aaa)) (q (w 0x1c141bc8559073e 0xe7c019865700fe 0x1fc00480110ab2 0x1182019c0170aaa) (w 0xa441ed811907a2 0x240c381b70ec2 0x161c2c482128233 0x185430986b1026f))) (q (q (w 0xd5418686d10126 0x24a449587e306f2 0x132c46e88c90582 0x1fc216811911fe) (w 0x4401986570aaa 0xce08180170012 0x1fe38281030311 0x1fc01987050df1)) (q (w 0x2641d440338cae 0x186437e80330cae 0x248425c86ce80ff 0xcc2fc807f0012) (w 0x2425c849a8127 0x16da04cc07f0066 0x12e43694119832a 0xf6c0fb89c7069a)))) (q (q (q (w 0x2408c85c5184a 0x1dc035813100fe 0x24c32b8099071e 0x4d45a440778066) (w 0x2ce409f840d073e 0x1fc004846b0b86 0x1ac32b838f0262 0x2482098c0930132)) (q (w 0x4c403f803300ee 0x24c04c806b01d6 0x5dc08f81a880ef 0xcc2b38569001a) (w 0x26a049c09900fe 0xf9c08989950f0e 0x29141b2836307be 0x26647e89190da6))) (q (q (w 0x26e0118a450fad 0x4404d80991241 0x1b9c2b580090972 0xcc03f80770126) (w 0x5c2ec40098bba 0x1de00b85da8067 0x221a03fc0171251 0x5c45c4093802e)) (q (w 0x26e00b89048133 0x24f2075c01711e9 0x5c49b4131802e 0x4fe00b88ce826b) (w 0x1fba0bbc0171261 0x5c4504183802e 0x65600b83308313 0x1dea0cbc017192d))))) (q (q (q (q (w 0x5c6bb41a9802e 0x39e00b80e6839b 0x1b720ecc0171ab5 0x5c50941db802e) (w 0x7de00b834683c7 0x20a103c0170d8d 0x5c5d24083802e 0x45e00b81168427)) (q (w 0x1522050c0170141 0x5c5e64215802e 0x3b419182f8802f 0x8ce25f86e8842f) (w 0x8e62de81e9042d 0xa7c0aa82b715ad 0xc54458415583da 0x11c2e58154847b))) (q (q (w 0x996330802a82ab 0x1fa137cd6900c9 0x2404142738f6e 0x9de37e86988107) (w 0x60a101c6ff0405 0x70458742798e7e 0x9ee2e585ec8383 0x2a200ac65f0029)) (q (w 0x141c19d40a98206 0xa1e01183008503 0xb5200fc01f0445 0x8c18c4223862a) (w 0xa465838328851f 0x41a085c3070215 0x1540fe40038006 0x41e23981d680ab)))) (q (q (q (w 0x420ebc4570021 0x157400841fd88be 0xa9622e8010853f 0x42153c5370021) (w 0x14ec00842ab8a72 0xade2a580108567 0x4216ac54d0021 0x158400842e38aa2)) (q (w 0xb9e29e801085cb 0x42175c4530021 0x4cc00841398272 0xbc629f80108267) (w 0x4209dc13b0021 0x14442b740118a46 0x94637e82508603 0x56202ac05900a9))) (q (q (w 0x15c08340238046 0x166355813680af 0x41e34484710d15 0x4de26585551159) (w 0x22a43e384c5006d 0x268201bc58b0032 0x288a0acc58b0c8e 0xc1e45a88bb1b8a)) (q (w 0x62c0b4c1690a35 0x93411686af0592 0xce419b83b5076e 0x5a20c5c37f0246) (w 0x1f1c5b581110592 0xd4400c88b51166 0x62c26288a906a6 0x6409188b50f8e)))))))) (q (q (q (q (q (q (w 0x155469741699152 0x62e10a88b104ee 0x5a620f830702d2 0x8540dd80a91161) (w 0x29cc2108a1c845b 0x22dc4b7870f0d0e 0x22c2126c8b51166 0xc5e12682c98206)) (q (w 0xc66458827707d5 0xc861e980191942 0x43204ac6fd0129 0xfac5648b6b04e2) (w 0xc844568095114e 0x22a400c88b30f8e 0x22cc45a8159049a 0x62c18b830702d2))) (q (q (w 0x43620f8317060e 0x16a43ec8adf06e1 0x15540238565006e 0x22dc4b7870f0a0e) (w 0xc7c116827710ee 0x8f410a81bb16aa 0x22d404c88b307a6 0x2c201bc10d1156)) (q (w 0x134c16280ab01b6 0x77c117812306fe 0x1cec39e81cf03d6 0x29240e384490eb6) (w 0x1544258985088e 0x2b642ce819d014a 0x1f1c45b896f0e1e 0x11e45a88b307a6)))) (q (q (q (w 0x22a2058c3330631 0x2dac02380b10592 0x22cc01b88b50032 0xc1a058c019098a) (w 0xdc02380b10592 0xc2c00c40378032 0xdc00488b71176 0x2c650681b6808f)) (q (w 0x4dc00c40db806e 0x54c06d83eb0d62 0x22c401b804707a6 0x199c37f8946806f) (w 0x36e18588ba808f 0x1bfc101810507d5 0x1a6c5b380db0c62 0x6426588b1116a))) (q (q (w 0x41402380da820b 0x36e00c88b1006e 0x4164588275036d 0x13ac5ff816f17e1) (w 0x194c0ee8aa510be 0x17c0a2878b020a 0x14b429782670f56 0x275c2498609009e)) (q (w 0x1b9c2ee80471176 0x22c401b85a50f8e 0x372027c0190996 0x1d6c0e784eb12b6) (w 0x18c466e405f8996 0x286412488bb06f2 0x68402f81c7015e 0x2a345b382670252))))) (q (q (q (q (w 0x13c45a870f143a 0x132c33f88b10f8e 0x155445680db0032 0x52c56b404f9162) (w 0x13c17f821516aa 0xde04c88b1006e 0x155413b85650865 0x245e3801d1176)) (q (w 0x22dc45881031152 0x1bfc021401d806e 0x5dc2fd8134806f 0x30d416381208087) (w 0x112428a404f8d62 0xac0c4404f809e 0x17e04c81d90622 0x2be172829f0019))) (q (q (w 0x44c2cc824309c1 0xc4c0dc8a690016 0x65417a40db818e 0x37641f839703ea) (w 0x3b60768da1015d 0x41637e818119c9 0x131409f821310e5 0x14ca090c099021b)) (q (w 0x60c08980b5037a 0x1b941a681b90572 0xaac30186050e12 0xae40fb82130086) (w 0x67c2fc8099042a 0x2d60bb8121027e 0x48615382b300e5 0x314209bca4701d5)))) (q (q (q (w 0x3e05a81e3001e 0x3e007804f01fd 0x18c400b81f50535 0x3411a82af040e) (w 0x3fc0f18c510272 0x19409886e71356 0x149400c82ab0242 0x3e301800e8243)) (q (w 0x7dc2a1824b0426 0x26c26185250306 0x5dc0cf80b50242 0x1fc2c5800e8243) (w 0x92c15786a50cc2 0x155c26281f70a86 0x17e409082b70b7a 0x15d429281770306))) (q (q (w 0xd22007c19f0ae6 0x13c61a80ff023e 0x9a430184c50306 0x14942fc81ef04be) (w 0x150c1258709001e 0x162c0cf81f70556 0x4da027c17700fe 0xaac262804f002a)) (q (w 0x149400781f70e12 0xad2007c19f0bf2 0x1a9434f82690b8a 0x13e04784b50cbe) (w 0x291c207814f0515 0x60c180809900be 0x32fc5f5405f8d96 0x3ac301860500be)))))) (q (q (q (q (q (w 0x1a4c0458c2103ea 0x62455e82b50b86 0x13c05a827702ee 0x67c384800f0dca) (w 0x61438a405f8bf2 0x17c158800d030e 0x3c372804f016a 0x17e2fc819f0e12)) (q (w 0x22e2d881870f79 0x17c35286a90cc2 0x17e40cf8709016a 0x1342bb811480bf) (w 0xbf417b81ed032a 0x2746b28092809b 0x16940d481ed05da 0x298c0c4409d8132))) (q (q (w 0x24a08ac2ff0132 0x4c619181219856 0x13404e82f9022a 0x26415d84bd01d6) (w 0x27615d8130809b 0x27456b81a70055 0x20640c4409d8132 0x26415d804d013a)) (q (w 0x31940ae816101fe 0xd3402f84bb00e6 0x1c24372804f016a 0x1362fc800f033e) (w 0x87410f83230095 0x6240d480cf0b8a 0x9a407f809916a6 0x1694026836d04da)))) (q (q (q (w 0x67c38486e5016a 0x26a025c00f0bf2 0x1314261804d856e 0x2faa025c19f0096) (w 0x7da02fc00d0cc2 0x4242cb404b8096 0x1c2417e82f5032a 0xac4144809d897a)) (q (w 0x42638484bd1842 0x33c35282970139 0x1c2425e8c210212 0x3fc5a98098813b) (w 0x624019807118ca 0x2f4409041098e12 0x3fc15d876b0136 0x1a8425d829918ca))) (q (q (w 0x3ac384834d0d52 0x3fc15d8c2a822b 0x28e404d41318132 0xaec0988093042e) (w 0x52e04c858b01fe 0x294462484f30135 0x12ec64682f50646 0x52c632836f03c6)) (q (w 0x1b941a68099022a 0x17e404e80eb0e12 0x27408482b103d2 0x1c24372807f02ee) (w 0x67c0fb85f9001e 0x1ac208ac04b016a 0x83c10880f3022e 0x4c40a582bb0126))))) (q (q (q (q (w 0x1a9425d8c6501fe 0x5dc1a6858b0932 0x9dc08a867d001a 0x42403f8099016a) (w 0x7dc00787090dca 0x3ce2fc819f0096 0x24c104820b18d1 0x4c40a5819302c2)) (q (w 0x9a41a68c6500e6 0x86410682f4822f 0x12ec567869f0732 0x1fc08480f3022e) (w 0x3c38481770dca 0x45433e800d0bf2 0x2d40cf81f704ee 0x174415a40f38096))) (q (q (w 0x12f4352869f04d2 0x9dc33e80f30213 0x3c3728115016a 0x17e40cf81f70e12) (w 0x18c07540b58096 0x154c084809b01e7 0x2d404782d5094a 0x17e40fb87090dca)) (q (w 0x12c03f800f033e 0x2b7455b82f6801f 0x149465b82aa8097 0x2d65b18b56811f) (w 0x42007c00f0085 0x75c03940438266 0x190c01c41158bde 0x45e03585bc8073)))) (q (q (q (w 0x4ea098c1fd0bdd 0x4c609981310ff2 0x5dc09dc34101d5 0x3c565414b801e) (w 0x2620acc0eb0bba 0x6242ee800f0ae2 0x1c240ac84bd04ae 0x1b20acc5430c4a)) (q (w 0x12f400a86a904be 0x131429281370b86 0x1504632807f0556 0x562a186250e12) (w 0x26400a8873027d 0xaac26285dd0426 0x12f40a5401582b2 0x1a7c3188a90826f))) (q (q (w 0x3fc2a186250e12 0x562ee8137002a 0x1fc00a85c30275 0x562ee800f02b2) (w 0x74061826304a9 0x131427087d90226 0x183430587e70032 0x861c18020826f)) (q (w 0x238209dc27d1259 0xfe457d41599586 0x5764d988f91212 0x58649d838111c1) (w 0x23206ac0d50611 0x1a9425283010116 0x22e1da829d0d52 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12027741054104078983203),(2,252559716987521837669936152580),(3,589329282467926971639938793639),(4,17114734827),(5,30789882634260),(6,13825851550),(7,15704457325),(8,120959836307546),(9,2190653759895205370223203237199876),(10,76473450434700244021084267),(11,1053968765165699183),(12,2089050),(13,1080992566852034632),(14,2089012),(15,2804202365919269502997),(16,215509514051639),(17,4169428069356686090274),(18,8053077280417360708277371870019588),(19,37936708231189),(20,1523770),(21,1085498367583641769),(22,307045703918187175468071092228),(23,8818602140153620512926),(24,1058472919515340958),(25,128108541313192),(26,36574175498446681124577284),(27,1148557008704381118),(28,1765480880501809182),(29,1153061706232447158),(31,1148557008704381115),(32,1008906378666459189),(33,990902981246558298),(34,441397848022884403),(35,1148557008972865761),(36,927844889881985178),(37,8523364149236147355831),(38,123703111925846),(39,77380144848956315938709693),(40,23576857594774246886965257),(41,1270046982769172501),(42,508967237944975399),(43,28110366433419391318294546),(44,29924124111234708738899972),(47,8892371088304913178782),(48,65300617398360822901911437020588376068),(49,56630956449865),(50,17046683768),(51,310777513829957650),(52,47834258989081),(53,1062978720179380399),(54,927844889882189994),(55,4021759534028009218052),(56,77380144848956865694507176),(57,13691617436),(58,5838987295),(59,131957033337000),(60,77380661380308376802107560),(62,222656339492894),(63,15436021862),(64,2190742897925706221899583144034308),(65,1085496718316085374),(66,873801142919995547),(67,633898146676459625115962146984),(68,140203236450487),(69,2854841152344492036703126784524474932076707896),(71,139103322218516),(72,66525352861725),(73,10201530392),(74,1148557009375387831),(75,77379554481080115716677785),(76,983092),(77,14362280022),(78,626470506366910834173569065135),(79,69826572541993),(80,36270652577777240387076114),(81,1747458785141817348),(82,62129655570479),(83,1148557009375518910),(84,1148557008301416631),(85,279253966913708051),(87,14429831258),(88,140203504967867),(89,14647012061241271402500),(90,855785096551817303),(91,6644080660),(92,76775349875214034392236202),(93,77380144857965714686615757),(94,463899901428924420),(95,9445818464107209818161),(98,34155032438489284604035076),(101,12027736557652217020487),(102,31132717862433863353253918),(103,77380144848953015792959657),(105,8523726879),(106,449190338452497620982965793343653275705367),(107,59927142178848),(108,50033617788953),(109,32946032728316119856914436),(110,8892371077858546016408),(112,5838921759),(113,10256632915856673923090),(114,10256777031044749778962),(115,7158192485145096011938),(117,13422755912),(118,8523364140439584317530),(119,968380584794800279),(121,900785903084724311),(122,128658297012351),(123,633898146676459639960509989032),(125,84022336950283962742382610),(126,139650460467263),(127,12483231802),(128,1144045709810909342),(129,140203907621051),(130,631425893486019174494327234743),(131,62129789575216),(132,633898146676459634462482210990),(133,572023676820955183),(134,1053942376416632885),(135,69823768085965186472009881),(136,5503410211),(137,1747438439814627332),(138,8781713157801966272602),(139,8707921675712034693307),(140,8781695141207252492488),(141,2089330851720578241193169717018628),(142,139650191056948),(144,684613118084948018),(148,62129655603247),(149,7248511044),(151,111606604980306),(152,72846562344939210748944474),(153,102814874558554),(154,16107110512),(155,9408893382034398724164),(156,102815008776282),(157,1144040757645901892),(158,1053942376886517823),(159,12214796342),(162,1769956437951479812),(163,66524010659885),(164,34088618950685),(165,15705112696),(166,117269973809090646937665540),(168,9372008968161745920170),(169,1148557008972816567),(170,72544072477964496748748953),(171,100067035119783),(172,1080966177365033023),(173,1805985234970443780),(174,9371909869723456331855),(175,123157785362514),(176,1144046259230605375),(177,220457316237342),(178,486445388161843218),(182,32989107322911),(184,224855362748446),(185,8707854109071897092165),(186,8523669551),(187,15704457322),(188,26307715150),(189,242659219983966055769280053252),(190,153387106943006),(191,26307715175),(193,983045),(196,11275272232),(199,752701396022321931371778646041),(200,1297054836638056472),(202,12416516248),(203,8855509139098915356857),(204,128658296979583),(205,128654135607355),(207,1835128),(209,201765618565150),(213,9372031483960523825278),(214,1085498367852109997),(215,24483625881584896529629188),(216,13356089495),(217,8560329705424709935299),(218,56629010038829),(220,30789882757149),(221,252),(223,1144006672785481777),(224,8892371098751414640694),(227,10773132750418941878306),(228,45633491083293),(229,53881908682805),(230,17047175288),(231,213860246470686),(233,807167736432570919158876225558),(234,217708537167902),(235,129206375243866),(237,139650191523903),(238,215509513912350),(239,10846928735012546469922),(240,10847144907794660253730),(241,927846539149631608),(242,23576045938027306682605586),(243,1040449724912836771),(245,1751936541212688388),(248,270246767659204639),(249,1765473183786131486),(252,508967787365474374),(256,1787965338231652356),(257,1148557009174143159),(265,15704457315),(266,1491001),(269,34156213174246084033363996),(272,2089313520560286540824248676925444),(273,66528037216301),(274,22971214034791723016847364),(277,58830785044530),(280,1769950939722170372),(281,1144042963648634932),(283,53882311180309),(284,1013428125940654233),(286,15033376825),(287,216060678782980),(289,213860581916676),(290,255041944849009797557095907332),(291,225329873007266686439346520082),(295,307032101584111000490510352388),(296,9408979020804250853545),(297,12027664488512367419461),(302,1071983718397567145),(304,58829711007797),(305,213861655527428),(306,1085494516071604382),(307,508966137359908943),(309,77380144857964063808143528),(311,17046683705),(313,15435874361),(316,12214247429),(317,9408879919619531792553),(318,7248601156),(319,27808098062509589542486020),(320,70125999504837298370191513),(323,310772565826306066),(325,37480131907816965250711556),(326,26106388587),(327,310779164171206676),(328,14499627259835474739218),(330,307042983687591149205452980228),(337,6577217572),(338,129206509461594),(341,139103322218586),(342,8781690621113876734121),(347,15101255770),(357,1040415),(362,15101190234),(365,3025504739211461427218),(368,38085258972482823352860702),(369,15100797018),(371,139103053652058),(373,112713566543962),(375,9371999958209550753903),(376,139103053258842),(377,8892402627246200119465),(381,544969643732148272),(385,252566065028810558625733132312),(386,30789882642451),(388,54832804986877150998897191570270175250),(391,8781690634309157306551),(397,486445390779293724),(406,1513257308988751944),(407,7315578957),(414,20605488383549778781624073930628366340),(435,117661166788660),(436,53881908715573),(441,1144040757645918246),(442,855787295844196525),(454,2988723862498156331038),(455,1071986469458370723),(464,140201558532279),(465,23576045938032805247467550),(467,1071985367463542883),(469,1144046262452551806),(470,1058448729051619482),(476,69822679785510),(479,12175729348854992699467),(487,1085497268340482223),(489,15435849780),(496,6577430605),(501,12483739699),(502,128654135623748),(506,123159665295551),(515,12027736546106405347394),(520,6577340493),(526,1144031961552551956),(534,113812272791734),(537,102266795999314),(547,486447590541058127),(549,132507192090782),(561,53882177118261),(564,50033282621466),(570,9408979016955557527610),(574,1058472920455176358),(597,1513254010252525640),(599,1751958532250755109),(600,8523538511),(603,9371999958214516793416),(607,1144042963648503860),(608,9445818460808339390639),(612,579387977797812130688010534940),(618,131956831895679),(620,544968543952085028),(634,3758530595),(673,139103322218668),(693,14362329171),(694,62129655570511),(696,59380540547113),(700,139651399532613),(701,131956831862911),(703,72846599224911063942889631),(710,139654083772478),(734,15101255854),(745,1139541563380555949),(782,139650460467327),(783,139104127639708),(785,139104396091548),(787,58829375496245),(788,1071985916682657962),(812,139650460008499),(813,140754603065503),(816,132507192058014),(825,1080973869248774242),(826,7181082669),(829,6107537481),(842,139650191441974),(846,139650460352638),(862,1053952276451098682),(863,1053968771004825706),(864,103366643802266),(865,1040431),(903,131957099700276),(905,66524413337636),(906,1040435979809530006),(921,3186967),(925,3186983),(928,3219733),(930,3219749),(933,3186971),(934,3219739),(942,3219787),(944,113262516822174),(946,3252519),(955,9445872506202152861883),(959,3187015),(961,3252551),(973,7449731145),(978,3187055),(986,10182994570444435292181),(994,1139541013624758459),(1000,15034138707),(1004,5503483933),(1006,131956832206975),(1010,117659958665270),(1016,1071985916682657955),(1026,59380540481577),(1034,508939747201572905),(1055,132506654728361),(1081,53881573138485),(1191,15034024005),(1200,50583038238749),(1208,34088551882790),(1209,32439150043162),(1221,6577414194),(1223,6577266724),(1225,745477),(1226,56630687973455),(1227,56630956449871),(1233,279255616047169578),(1235,1040432681274646678),(1236,1153061708514517182),(1238,47833319645209),(1240,712709),(1241,8523751503),(1242,69824827506767),(1244,9371630605861072052274),(1245,1884165),(1247,8523489359),(1250,1085496718316462281),(1253,69826572509222),(1255,7382818886),(1257,8523669583),(1260,4563820564),(1262,1040439),(1272,1958015),(1274,1040449724912951449),(1281,7248560201),(1282,34088551882774),(1288,279253966779727917),(1290,50583038238745),(1293,8523702375),(1294,7584178244),(1298,876621),(1300,117660227461206),(1308,6577381426),(1309,6174728212),(1312,8523751531),(1313,8523751471),(1315,6174687305),(1316,62129789829161),(1319,712726),(1320,6912925769),(1321,10625563295380907720725),(1326,13355376722),(1333,12684951717),(1335,53880633597993),(1336,1080992565644075062),(1346,128651384119348),(1349,15033876607),(1351,60480052453449),(1352,8523726907),(1354,1071984270166532259),(1356,6912884786),(1357,12818833518),(1358,5369307206),(1361,83571004350488),(1367,572019281995948105),(1369,62129655382057),(1370,62128984006692),(1376,15705358435),(1380,32439351566374),(1386,441390150434840597),(1387,1040435979876753577),(1388,7382818854),(1392,855787295844081821),(1393,1058450378654703779),(1400,126456320483430),(1405,6107619398),(1406,58829375496247),(1407,499930348655099951),(1408,1067481766225600674),(1410,1139539911093215405),(1411,884741),(1413,495455339820146730),(1426,369332556396912677),(1427,12483739775),(1434,1040443),(1449,3959857193),(1450,11275280441),(1451,6107619350),(1459,7181320242),(1461,58830784970802),(1462,62129789599785),(1466,544997681480040489),(1469,1139541563380416668),(1476,6107578445),(1482,32439351549981),(1484,128657222557782),(1486,6174449683),(1489,499930348118155300),(1492,5503524884),(1498,32988905807891),(1502,1071983719337238694),(1505,1144046262451822644),(1506,1080990362929848372),(1507,15704285236),(1508,61028734484559),(1511,5838643219),(1531,712774),(1535,5839069251),(1543,62127574786089),(1545,69826572542014),(1549,306275564543836180),(1554,117661368910023),(1556,30789345812518),(1557,32988906012697),(1558,508940846780317743),(1562,6174760986),(1569,5503361059),(1577,1144006672784990245),(1582,45084540575769),(1586,139101912670395),(1590,30789882716180),(1598,7248355348),(1599,508937546970218532),(1606,1049443179064270998),(1608,1053959968133062742),(1610,59380205002793),(1612,32989107314727),(1624,47832917016605),(1625,5839134797),(1629,1153060608667254845),(1650,1153061708312830135),(1652,5839044630),(1654,1013428126947401881),(1671,7181205540),(1674,1080992564704575596),(1684,117660227100730),(1686,131955757547603),(1697,1144046262451945540),(1703,15637995717),(1729,131957100691583),(1748,123157785600063),(1755,128658297323647),(1757,106663500800151),(1758,128655343738986),(1759,131953878622320),(1769,7600900832114974679198),(1772,1035927978377003071),(1773,1144046258962169919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2178986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x552046cda91245 0xc7c55141558646 0x4c409c844a82d3 0x460eb80110263) (w 0x8c209cc4550bdd 0xf14123416f8892 0x5bc12340018002 0x3e40ca416f9886)) (q (w 0x38c17982f70303 0x2bec5ab83f301a2 0x26a401d83f481c7 0x265c110403b8dfa) (w 0x240c49388cd02b2 0x6161be8c2c82b3 0x2ca091c12312e5 0x12cc03c40b3857a))) (q (q (w 0x29c01d827b0742 0x290450188f08077 0xb445d440798ce6 0x1e4358801b131e) (w 0x1a603480928037 0x9fc00d81c90515 0x161433a84f5144a 0x23cc49787eb07ca)) (q (w 0x1e636588b7062a 0x22dc49785850035 0x6e49d8079098a 0x77203cc3ab1482) (w 0xb2c4d981451486 0x244111802d0cf6 0x24d43f386cb116a 0x52c03c801b11e2)))) (q (q (q (w 0x1e60b086ec8037 0x1942053c16b149d 0xf840bd414b8346 0x58635682b90586) (w 0x240c30b867b056d 0x9f4528898f04b6 0x1f40a587a10b06 0x23cc2ee83e50f36)) (q (w 0x317445b416b8d96 0x5ac374417b910a 0x6c376838b0712 0x9041cb862882d7) (w 0x61e17182d5001a 0x280a08ac61f0229 0x2acc0e3418b847e 0x6860f680768327))) (q (q (w 0x68e25580c50d19 0x68a0d3c4c51711 0x32c50141a98146 0x32e3428683153a) (w 0x18340d7c1af0d15 0x62a0dbc21b018a 0x2ea43ec8bcf0146 0x1f2c3f2818b87ca)) (q (w 0x146a0e3c8c31182 0xd1408f8085077e 0x47e2ee861f0f8a 0x110c28d80531751) (w 0x1fc433d811f0bde 0x354527411f898a 0x23a406ac1a70606 0xde42ee8187023e))))) (q (q (q (q (w 0x2354694818a823f 0x71c08f88d70f9e 0xe40e7874d0eba 0x47e318863b0c82) (w 0x19ac33482e30019 0xe2c08f86e88317 0x47e1c383890702 0x71e31482410b79)) (q (w 0x1bb41bc811f0c62 0xe04014801b02d6 0x3c438a411f8dda 0x12c006810f032a) (w 0x1ba2078c66b0cd2 0x4cc024411f823e 0x45417182d506de 0x30a412740498ba6))) (q (q (w 0x2bfc14182b902c2 0x38406282e1076a 0x1b2c2d28049034e 0x18c419987f70bba) (w 0x2a7208ac30d0f36 0x24b409d83fd0d02 0x291c3ec811502c3 0x194a08ac56b1212)) (q (w 0xae40a68aff0f4a 0xadc45e81a70122 0xc343fb85dd0b4a 0x25c4127416b91a6) (w 0x7e41da81490b4e 0x160c0da860b0d06 0x4540b5892d0276 0x1fdc36588d3061a)))) (q (q (q (w 0x1ed208ac79b0666 0x1e9406c8741029a 0x36632982e10f4e 0x88c4d682250775) (w 0x1ec15088bd04de 0x169402481a701b2 0x1e6c31887f70bba 0x15e420e87d91212)) (q (w 0x24240b088f90ad6 0xed203dc57911f2 0x98c065898f05a6 0x9bc0a680c30efe) (w 0x13145d487d9117a 0x1fdc2d28187034e 0x32e273879b0c62 0x5241dd818d00a1))) (q (q (w 0xfcc676888b063e 0x1a0c34081f90852 0x18fc2c1860d0c16 0x1ec065892d0276) (w 0x23e43cd8579022a 0x73c051827c80a3 0x24243ec807505c2 0x1ee14287f70ad6)) (q (w 0x1e940d380910299 0x5ac3298187117a 0x18c43fb85dd0b4a 0x24604888bc8197) (w 0xadc45e84c518b9 0x844698ced1116 0x7e41f98091028a 0x4ec2c1860d0c16)))))) (q (q (q (q (q (w 0xa1403d80cb125a 0x1fdc2ee879b00a2 0x122010c57911f2 0x29c0c840498316) (w 0x1d644c782d3076e 0x534061815b04c6 0x22f41378223135a 0x2a3c4968049034e)) (q (w 0x15ac484841d0fb2 0x842bc88f90fee 0x263c16981f080a3 0x3174399826301ca) (w 0x22f450282b9029a 0x1fdc469830d0156 0x1ee3ec8ba909ce 0x222c4c7823918a5))) (q (q (w 0x53462e80c304c6 0x2ea43ec807b117a 0x1fdc15b81a7098a 0x2ea400f88bc80f7) (w 0x244089819d0486 0x1834305898f07ee 0x4ec2c189cf15b2 0x24ec47c87f7125a)) (q (w 0x23e403d80508123 0xb4c1de40518af2 0x3143ac898f0322 0x30c0ae815b04c6) (w 0x9bc11189ad029a 0x1d402481a7117a 0x15ac484841d0fb2 0x1442bc88f90fee)))) (q (q (q (w 0x6740e181e080f7 0x98c072898f05d2 0x317406187330e76 0xe1445e82b9029a) (w 0x1fdc469830d0706 0x2ae3ec8ba909ce 0x131405580f1038d 0xde403d82b7034e)) (q (w 0x8404885a500a2 0x15e449d88f90036 0x3841704021823e 0x14618682c115fe) (w 0x1fdc365802d1179 0x312016c93b11f2 0x22f417d812302ba 0x15ac3ec802d034e))) (q (q (w 0x239c2bc893b0fee 0xa84257833480f7 0xbec1a78713029a 0x13143ec88bd0cb2) (w 0x177403d82b7034e 0x15e449d87f70036 0x1ee08f802111ce 0x22f40a6815d039d)) (q (w 0x15ac3ec802d034e 0xdfc2bc893b0fee 0x262a016c8e706fa 0x19640a680c304c6) (w 0x13145d487d9117a 0x1fdc01682b7034e 0x47c2bc893b11f2 0x192010c02100f6))))) (q (q (q (q (w 0x1fa016c0210dda 0x2b5c03b407b955e 0x10542db8077832e 0x2142f48241001a) (w 0x2b8c1a28343025a 0x462042c61f0f8a 0x18c42f78c2500ee 0x3fc03d80850dd2)) (q (w 0xb41bc81db0702 0x194075801b0136 0x11f203bc021026a 0x78c3348419000e) (w 0x21408b4007872e 0xafc0504007800e 0x262c1fd83f7057a 0x1fc31d8583139e))) (q (q (w 0x3fc15b8099000e 0x76c1c583810712 0x3ac00d8077005a 0x1e010813500ca) (w 0xe3200dc78d0351 0x1dd40c7402184ce 0x31b405982cd00ce 0x26b406383df051e)) (q (w 0x233415f8155110a 0x7ec18a81cb1472 0x24bc68a88b70b0a 0x30c148402d8fd6) (w 0x7540e780250192 0x190427a82cb0072 0x1de11184c30c86 0x1ee4d88bc3062a)))) (q (q (q (w 0x34c1508cb30041 0x1ec26186890d0e 0x240a010c02d083e 0x8601089011482) (w 0xa1c0ea80751961 0xb61ef82bf0166 0x6f4094807b96ce 0x350c2ce8267038a)) (q (w 0x242445e826f0b0a 0x1fdc49a893b0ad6 0x3440e940218042 0xde40ea87150f06) (w 0x107c6098a431366 0xb2c2cd83df0b4a 0x130c09a8873027e 0x26404f81890136))) (q (q (w 0x5dc03281350426 0x29403d40218042 0x1674133819d038a 0x22f41378d4315b2) (w 0x15ac48482ef125a 0x360c3fb89351276 0xf7c059407b9582 0x86010807a810b)) (q (w 0x180c037828d0225 0x26c4261892f0c0a 0x290c16584c880f7 0x1834305806f0962) (w 0x1ec4d884c30bf6 0x84007870f062a 0x3244481407b800e 0x24d42fd893a8123))))))) (q (q (q (q (q (q (w 0x1c010809100f6 0x12ac3c187908043 0x4041a5407b84a6 0xab46dd80ef0526) (w 0x155c2de81b309ee 0x104c27c81e70b96 0x162400f82d88123 0x70c60783df0d5a)) (q (w 0x22741f68223192a 0x2965aa8a41116a 0x2940bb809f0311 0x324147409f9a2a) (w 0x13d4182859f050e 0x227c30285850386 0x161c00f40a5925e 0xf542cf8c1b0b12))) (q (q (w 0x18c45b684a70872 0x8140e8803d0b7e 0x182c15481c318fe 0x2942fd889d0c1a) (w 0x27c007870f16aa 0xf627c84130122 0x28744df83e70719 0x1bac521838b0d0e)) (q (w 0x8401e8d82813f 0x1abc50a403d800e 0x182c306803501b6 0x16a42b6807a806b) (w 0x244177892d0d0e 0x32546a188a507ce 0x24ec2fd8585117a 0x84273803d126a)))) (q (q (q (w 0x168a010c007083e 0x1741f38cb30326 0xf63a28cb100c2 0x36f42fd8635013d) (w 0x16f2030c41f1b7e 0xb5a03dc413055a 0x350c2ce809f804e 0x196445e826f069e)) (q (w 0x24ec47385fb0b0a 0x1c0108061126a 0x52c1c4858c8043 0x32030c5dd0b4a) (w 0xafc07d40a585aa 0x1ac46748749004a 0x73c0b181d50396 0x249c32785830236))) (q (q (w 0x1fac62182cb00c2 0xc5437489031792 0x960108d2d116e 0xb2c376838701a9) (w 0x7841dc88c280c3 0x8c2055c1fb04ba 0x70c182823f0546 0xc5462180ab112a)) (q (w 0x1d9c03087d7115a 0xb2c01c807d0eba 0x177420f8049098a 0x190431d86310666) (w 0x1bc05140618c86 0xb2c03b81cf00df 0x1f8c5e282730986 0x190431d806111fe))))) (q (q (q (q (w 0x9401080070c86 0x6940ef40258dd2 0x8fc15180a080c3 0xc440c18c43060a) (w 0x97404c81890386 0xb2c376817903b6 0x138a03ec07f0986 0xf9c293846900a6)) (q (w 0xe40e7874d0036 0x1f2050c6430c82 0x18c431d86410c86 0x9404d8135000e) (w 0x28c1f3827c804b 0x1f60ee81cf028a 0x1834055c107035d 0x26c2618068818b))) (q (q (w 0x9601286e880d3 0x44401e8cb10145 0xe44d888a90702 0xb2c3218641039e) (w 0x2d5201cc0790986 0xe40b4821502aa 0x1bc03b4039800e 0x73c01c83150986)) (q (w 0xb2c03c86410c86 0x13540128a291362 0x73201cc6e9004a 0x2ad2012c039004a) (w 0x25c4356824f04b2 0xa0c57f83b50292 0x69c17082a10706 0x1b2c2d2804901c2)))) (q (q (q (w 0x22f201cc3330bba 0xf649685830396 0xeea01cc7f70072 0x93a037c075014e) (w 0x32c45ba8c290386 0xb8414282831746 0x69c45282a900de 0x1b2c2d2804904ba)) (q (w 0xccc03287f70bba 0x2b5420e40758c62 0x1fdc51c8c43005a 0x88c016c9090ad6) (w 0x194484856b1792 0x24b445e863f0b06 0x2f2401c88d300ea 0x22f201cc9090ad6))) (q (q (w 0x1242958a3b0192 0x2c11b851680eb 0x7ac45e8127037a 0x12441ff80590e96) (w 0x2fdc30680a301be 0x1d40db826709d6 0x107c02480e1034e 0xccc49d87f7000e)) (q (w 0xe4484856b007a 0x1c01080251276 0x1bc01881be8017 0xe6438a406f82ce) (w 0x1ac5b6800d114a 0x2fdc2fc80d1091a 0x6dc245826709d6 0x12403a81a700de)))))) (q (q (q (q (q (w 0x24ec3fb8007083e 0x32641af80aa8093 0x107c45e802d0542 0x160c2b589950fee) (w 0x24b41b9890900aa 0xe400588d30092 0x24242b58021000e 0x9413780251276)) (q (w 0x2bfc0da807c8017 0x32c4160805101c2 0x1943fb80fd11a6 0x2d4c45e402d91ce) (w 0x18c412e88a50073 0x1465ca88bc8093 0x242402ac6591471 0x239c024892d0b06))) (q (q (w 0x1f402e801a8093 0x124016401b839e 0x15ac2ee80071792 0x86a016c93b1212) (w 0x107c02881b70c16 0xaa406240498fee 0x160c02a40519492 0x1444528031125a)) (q (w 0x1240b3837f1962 0x24243fb8007083e 0x2c01688e71276 0x28e2018c021004a) (w 0x234c65882c100b2 0x12647387f701fa 0x55444580351179 0x146032893b0fee)))) (q (q (q (w 0x24b202ac48d17ed 0x2db44528051132a 0x1834305804900aa 0x1c016803104ce) (w 0x24ec484856b0042 0x94137800b004a 0x52c08588b68017 0x15ec01085dd0b4a)) (q (w 0x2e8a012c8cd0596 0x52c45b889f0386 0x18c42ee85a500f6 0xb600380210016) (w 0x5ec3588085116d 0x8e4018c5830fd6 0x35a028c2b7098a 0x51407c88050322))) (q (q (w 0x802018c7eb0062 0x14ac1ef84df0182 0x227c00180310fb2 0x1fac27381a700a2) (w 0x1e0c16582b7098a 0x7740ea81cf0ea6 0xb2c01689270c9e 0x2c003841f004a)) (q (w 0x65402540038dd2 0x376c49389f500f6 0x1bb44e9863106f2 0x1c001848b0dd2) (w 0x22da001c93b0016 0x1452001c003062a 0x2c1c0d184c50a4e 0x17dc2fc81410886))))) (q (q (q (q (w 0x16fc0ab85f116f6 0x73c3c6841f13e2 0xadc52189b30596 0x2c04884130006) (w 0xc3a012c0070042 0x2a6c078402d8826 0x1c012802d0c62 0x138a012c0210016)) (q (w 0x14540a1844d07be 0x28402d852b0a32 0x1d74199841f098a 0x26cc52182cb03ba) (w 0x177401286e91376 0x2c15b80070006 0x155c01740258042 0x70c63f81d10b7e))) (q (q (w 0x104c04888bd114a 0x1c010800b0006 0x50c271402f804a 0x8c429583df0a32) (w 0x18f426281f30036 0x1ac415c88bc8037 0xadc018c583098a 0x2c017892d11a6)) (q (w 0x14ac0b2404b804a 0x1462628035142a 0xaa405e82cf02d9 0x1444458239114a) (w 0x1ac427a82bf0036 0x18fc2c184c50fee 0x24b415b841f117a 0x2ed41d780808037)))) (q (q (q (w 0x15b434386890a56 0xd450a8051034e 0xfcc45e8ced1116 0x160c025801b139e) (w 0x1fdc262802f125a 0x2c00182b7004a 0x8e444d401b800e 0x18ec0168af0804b)) (q (w 0xc59386e90c62 0xe00d80070016 0xbe35884c5056d 0x2ef401ac66b0b79) (w 0x24b42c1802e8097 0xb0456481d10096 0x1c010800b11a6 0xbe00d800311ce))) (q (q (w 0x1ac2016c0350059 0xadc2c184c50cb2 0xc017802d125a 0x1c010800b0036) (w 0x220200dc2150007 0x8e45aa4025804a 0x2c00d802f82d2 0x7441dc40038006)) (q (w 0x18ec03f8bbd0132 0x2c37580650c62 0x76c09a8065000e 0xe8a00dc003027e) (w 0xaf416589d31486 0x29ba01ac2df1396 0x160c15e80350046 0xadc26280991532)))))))) (q (q (q (q (q (q (q (w 0x6c016807f026a 0x19400380210016 0xb4451c40038006 0x2ea41f285850b3e) (w 0xe1c46088c30fca 0x1e376813d023a 0x31941da84bb017d 0x22f2005c6e5069a)) (q (w 0x2424469893504c2 0x2e2003c0070037 0x1a7c54a86df1602 0x8600187090982) (w 0x1bac011c3870d29 0x170c010802d8c62 0x860018007097a 0x1304010802d04d5))) (q (q (w 0xc2e184bd0e12 0x6c0cc8b27000e 0x2ec2e280f6800f 0x150c3728c650976) (w 0x1864384806b035a 0x20c34e401b8caa 0x8600d80fd0dda 0x230a016c003000e)) (q (w 0xd61c388c100c6 0xd408486310045 0x150c3728c650022 0x1bb41bc8dd9160a) (w 0x18641e78709005a 0x1dda003c003000e 0x186438482ab0022 0x242401e88d28047)))) (q (q (q (w 0x122003c02d000e 0x22f450885830822 0x18742b58909125a 0xb400380fd07d6) (w 0xb444c54007842a 0x161426284e10b3e 0x230446588a707ca 0x1c15b89dd0382)) (q (w 0x21cc25f402d8006 0x2b041c386eb098a 0x232c50d88c8806b 0x1c01682b7006a) (w 0x1c23182b6805b 0x24d42c288bd11a6 0xc010802d805a 0x6b42a1800a8043))) (q (q (w 0x186438486eb0c62 0x18641e785bc8017 0xc003802d0c3a 0x234c018892c805b) (w 0x1c01082b7005a 0x3fc11389a2800f 0x186432a801b0be2 0x1b0405240218132)) (q (w 0xb8c31186df0266 0x39c1758488805b 0x17c04385b31a9e 0x29ac25d80711ba6) (w 0x1b941b68c65009e 0xb8c330802b005a 0x992018c7090556 0x5a45aa89a701d2))))) (q (q (q (q (w 0x6c417e403585fe 0x17140f6883f0b76 0x18c40be80e2807b 0x293c37480ad0962) (w 0xb7c4568bc71472 0x12c40b781788093 0x22543e18a39057e 0x12e2c28389098a)) (q (w 0x167c1ef801f051d 0x3254302860309ea 0x12e2c2804b0386 0x24044da814b0dd1) (w 0xe241c584c50096 0x169433f803d0092 0xe2c1bc80350666 0xd601886ed0712))) (q (q (w 0x16f2024c553021d 0xde401a804901ba 0xe6433040358dda 0x198201ec02b007a) (w 0xa2015c02b05c6 0x1c01a8029966a 0x2ffc05940358006 0x191425b81d511fe)) (q (w 0x1f8c4598a390c92 0x1afc3748a1b11fe 0x2b04376838b0712 0xac416a867c8093) (w 0x1242e880cf0d3e 0x274006404b8976 0xaac01682e305aa 0xce0198070809f)))) (q (q (q (w 0x1b94632804f0096 0xd40038709005a 0x3d2016c2ab0006 0xb615b802d006a) (w 0x16742cd814100cd 0x7a025c5f90c46 0x23c26e824b07be 0x2582028c5250a86)) (q (w 0x44a02ac4c50a56 0x1540d380598cea 0x2bea02ec28d00b7 0x2404492805f848a) (w 0xd34045838900ba 0x1c240d380510dca 0x8cc16584c5000e 0xaf415f804b0006))) (q (q (w 0x2b0435889bb0466 0xc2628049097a 0x9ca024c02d006a 0xd40248315150a) (w 0x17450d88b28093 0x1d64529404b9376 0x13240b18c6d01ae 0x1544e9817502ca)) (q (w 0x22d449281a7057e 0x131456086b10096 0x1b841ba404b8596 0x1b7c570405d8a86) (w 0x1742c0809d0c46 0x12f42a9800d072e 0x12a02ec5570e12 0x124017802d006a)))))) (q (q (q (q (q (w 0x13e402e402d800e 0x167c02a8286806b 0x2d9c15e82bf0cea 0x22f40e184c50b0a) (w 0x6ac45289350062 0xc60018007005a 0x2294018803911cd 0xb400380030356)) (q (w 0x6e406489d88063 0x263c0de827f0516 0x1b2c02788f90af2 0x22f413787f7000e) (w 0xa1c02240398006 0x15427a8045857e 0x19d401c84c516d6 0x161413788bd144a))) (q (q (w 0xb4018892d126a 0x2e5412181128063 0x1ac427a8a250cea 0x1fdc1378659117a) (w 0x24d401888e70b0a 0x6c014402d805a 0x2d2018c003005a 0x9444088ff0646)) (q (w 0xb6c16e402583f6 0x15fa01cc0c7176a 0x3dc019844b0a0e 0xe4440802500e2) (w 0x1b941a68c650976 0x2c02a805106f2 0x9cc4598c43034e 0x131430c83cf0e12)))) (q (q (q (w 0x3bc64640258046 0x42405d813906ce 0x18456c8631071e 0xde416f83d30d62) (w 0x4059403383f6 0x7546218147019a 0xcc02a81130003 0x131419982df03f6)) (q (w 0x7543b281cf1326 0x11940ba82cb13a6 0xcc4f880f68067 0x150c3728c650976) (w 0x1c240058379160a 0x8c0128619079e 0x1bb405683088017 0x22b40d386b116ae))) (q (q (w 0x2c18a802f07a6 0x274c0ba81dd0eba 0xccc2ee82cb004a 0xc40148023098a) (w 0x2e0018007005a 0x150c370823b02a1 0x149465d82d6804b 0x59418d8027057e)) (q (w 0xa62c1859d0b36 0x319425e812f0911 0x1b9447c83d509b6 0x7142a1898f0b3e) (w 0xa414a824b18da 0x13140d380550b06 0x1b2c00d8023125a 0x18642ee87090cfe))))) (q (q (q (q (w 0x2c13788bd0fee 0xa52017c003005a 0x24b44848029065e 0x51c45281ab0472) (w 0xd3c5ca8b531372 0x1b2c01788e70cb2 0x177400387090cfe 0x22f413787f70c32)) (q (w 0x2e016800b0006 0x3c01e8c950311 0x1682014c0990426 0x3aa016c6b1164a) (w 0xa4003402f9406 0x132014c00b0006 0x1fc02780eb151e 0x77414080688063))) (q (q (w 0x8a411885d100da 0xf7c1438189044e 0x2c2c22382bf07aa 0x8ac621802d0ae2) (w 0x3ac26281770306 0x504007809b151e 0x26410986230dbe 0xb40b985e08067)) (q (w 0x12f401986e518ca 0x1c2404d8a8f01d6 0x84c0bb8015001e 0xba00ac4c50132) (w 0x5c0188015006a 0x1c109802900fe 0x2c0328003001e 0xac5a98188801f)))) (q (q (q (w 0x2c0018099000e 0x26200ac00b01fe 0x131431340298016 0x3fc0bb80150052) (w 0x2a4200ac00b001e 0x3c07f8015002e 0x82007c00b00ca 0x6c07f83810576)) (q (w 0xe2402f40158132 0x60c15f82bd0de2 0x5e0498c2b0136 0x59c00b8507012d) (w 0x3cc08486310896 0x1b941a68c650976 0x5403f80990e12 0x26c30c83cf0046))) (q (q (w 0x3c30c8024802f 0x16f400b401b8006 0x3c30c83cf0036 0x5e001800b00ca) (w 0x1fc2c183690135 0x48200dc09901fe 0x6c5a981890472 0x5c07f82bb069e)) (q (w 0x1940078099002a 0xe00180070016 0x2a2c4914007833e 0x30c458400b8006) (w 0x1f7c5018ba9047e 0x22641968ab2801f 0x3e00788ed04ba 0xf941ef840717ed))))))) (q (q (q (q (q (w 0x1e4c00780a30fb2 0x5c40ee81cf0f0a 0x16943e888fd0596 0x190c32086310fbe) (w 0x7c0618056801f 0x53c458814718ba 0x1aac35685890b0e 0xf940958a0318fa)) (q (w 0x7fc0e188b0802b 0x74444c831d0552 0x16da00bcbbd04ba 0x108c1f985bf0342) (w 0x253c47680150d02 0x248c005800f002e 0x1ba43188003123a 0x1f1a007c0031246))) (q (q (w 0x3c3ee401584f2 0x1e00380031246 0x602007ca2500b1 0xfcc17b81e505e6) (w 0x2fdc1bc80d1015a 0x1ac416586ed149e 0x1f4447e82df000e 0x37405740178006)) (q (w 0x1bb41bc808d01da 0x18c4324864b002e 0x1c545891b0b0a 0xc6db86e90006) (w 0x1f7c02d88b0802f 0xc48d8003051a 0x14c61a4017802e 0xb44687401b89be)))) (q (q (q (w 0x1ac415f828709c2 0x19d42c284f50486 0xc491400f801e 0x131400d4017802e) (w 0xa9417880428037 0xe6411d800d00e6 0xeb463283450692 0x341738010801b)) (q (w 0x1bb2006c6190262 0x2c0068003011a 0xc4918007002e 0x23f44e288ec801b) (w 0x16940a584b10f36 0x1ba436185dd0cfe 0x31b426d833c8023 0x5fc0a28001038a))) (q (q (w 0x1bb4008891913a6 0x1f7c16f867f0d86 0x22c402a84c50596 0x659a823d034e) (w 0x1c4c100874f0035 0x137c26e802707be 0x13146218001173a 0x1b2c3ef88b10596)) (q (w 0x2c0068007002e 0x67c00189230006 0x2bf446640018006 0x4940024003925e) (w 0xb040c28815066e 0xdc33783a0800b 0x15542b540078406 0x13145b3892e8017))))) (q (q (q (q (w 0x3241118012801b 0x2d9c00a82d71196 0xd3c26283eb001a 0x4dc04f84d8801b) (w 0x3453880030bf6 0xd3c00c84c507d6 0xe00e8315003a 0x1ac45cc8a5d074d)) (q (w 0xc32e865b0ec2 0xdc21683790dfe 0x11c01f847507d6 0x15540008019098a) (w 0x59446440038002 0x1ac415c82bf14e2 0x10ca006cac100aa 0x1b9c2b5800d0206))) (q (q (w 0x2b04000801d0032 0x3600085550006 0xd3c1bd80051591 0x161c2c188c911ba) (w 0x15ac0ac86b10b12 0x2c41f585551376 0x64373800d0012 0xc000801d062a)) (q (w 0x1b9c00586b08007 0x11d415d80071582 0x7400181530152 0x43400e40038002) (w 0x1600180010032 0x140238a9900fd 0x131400e813f0572 0x1600080190006)))) (q (q (q (w 0x3fc10982bb1315 0xc00280a902a6 0xe000801d0032 0x161c00f80b705b1) (w 0x1ab40d381471886 0x6411e8041000b 0x400c84c5003a 0x2242b540078006)) (q (w 0x114358400b8dce 0x88c02a80051886 0x6411e8005923a 0x66a005c00b003a) (w 0x264c02a86bd001e 0x19741288ce50076 0x2c37e8009012a 0xc11e801d0032))) (q (w 0x12005c001000e 0x4140af4005898a 0x131400480951582 0x6400280010032) (w 0x2c0038001003a 0xc0cf8003047a 0x376 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h90 h106 h111 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3944,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z975 u52 52) u148 148),Z1760,(R u50 Z2758 50)⟩,⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2862⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4127,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u32 Z1376 32),Z2258,Z3295⟩,⟨(R u111 (R u71 Z727 71) 111),(R u32 Z1538 32),Z2487,Z3644⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3967,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,Z1800,Z2788⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4045,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1172 32),(R u111 (R u71 Z2002 71) 111),Z2907⟩,⟨⟨Z590,(R Z4145 u48 48),Z590,Z590⟩,Z1395,(R u111 Z2317 111),Z3328⟩,⟨(R u1 Z800 1),Z1578,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨Z162,(R Z3983 u90 90),Z162,Z162⟩,Z1045,Z1851,Z2814⟩,⟨⟨(R u42 Z428 42),Z4065,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u57 Z1229 57),Z2061,(R u122 Z3094 122)⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,Z1468,Z2369,Z3413⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),Z2678,Z3904⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4005,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z2839⟩,⟨⟨Z493,Z4086,Z493,Z493⟩,Z1334,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u122 Z3203 122)⟩,⟨(R u70 Z676 70),(R u32 Z1494 32),(R u111 Z2421 111),Z3498⟩,⟨Z921,(R u42 Z1704 42),(R (R Z2721 u61 61) u181 181),(R Z3924 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3948 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,Z1772,(R u50 Z2764 50)⟩,⟨⟨(R u71 Z310 71),Z4030,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),Z1952,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z559,Z4131,Z559,Z559⟩,(R u32 Z1380 32),Z2268,Z3304⟩,⟨Z739,(R u32 Z1543 32),(R u57 (R u50 Z2497 50) 57),Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3971,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1008,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z373 1),(R Z4049 u90 90),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1181 32),Z2014,Z2911⟩,⟨⟨(R Z602 u5 5),Z4155,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R u42 Z2335 42),Z3372⟩,⟨(R Z814 u145 145),(R Z1583 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z188,Z3987,Z188,Z188⟩,(R Z1055 u69 69),Z1869,Z2820⟩,⟨⟨(R u42 Z440 42),Z4071,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u57 Z1235 57),(R u57 (R u42 Z2074 42) 57),(R Z3103 u123 123)⟩,⟨(R u6 Z647 6),(R (R Z1479 u89 89) u125 125),(R Z2381 u106 106),Z3427⟩,⟨Z872,(R u1 Z1659 1),Z2682,(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4009,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u6 Z1914 6),Z2844⟩,⟨⟨Z506,Z4103,Z506,Z506⟩,(R (R Z1346 u59 59) u155 155),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z688 7),Z1500,(R u111 Z2427 111),Z3506⟩,⟨Z929,Z1720,Z2730,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,Z987,Z1778,Z2768⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4034,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z2891⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,(R u32 Z1386 32),Z2276,(R Z3316 u96 96)⟩,⟨(R Z761 u48 48),Z1550,(R u57 Z2505 57),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),Z1837,Z2806⟩,⟨⟨(R Z391 u137 137),(R (R Z4055 u48 48) u90 90),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1196,Z2042,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R (R Z1427 u90 90) u96 96),(R u42 Z2346 42),Z3378⟩,⟨(R (R Z840 u89 89) u113 113),(R u32 Z1590 32),Z2627,Z3866⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3995,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1067 6),Z1881,Z2829⟩,⟨⟨Z474,Z4075,Z474,Z474⟩,Z1277,(R u57 Z2081 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z653 6),(R u32 Z1483 32),(R u111 Z2412 111),Z3446⟩,⟨Z898,(R u65 Z1679 65),Z2692,Z3912⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4013,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2850⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1356,(R u111 Z2201 111),(R (R (R (R Z3237 u47 47) u59 59) u61 61) u191 191)⟩,⟨(R u7 Z700 7),(R (R Z1528 u90 90) u96 96),(R u111 Z2462 111),Z3524⟩,⟨Z937,(R (R Z1745 u106 106) u114 114),(R (R Z2748 u113 113) u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z1789,Z2781⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4040 u48 48),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2900⟩,⟨⟨Z577,(R Z4141 u48 48),Z577,Z577⟩,Z1391,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3320⟩,⟨(R Z786 u96 96),Z1572,(R u50 Z2560 50),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,Z1847,Z2810⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4060 u90 90),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),Z2049,(R u122 Z3089 122)⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,(R (R Z1452 u61 61) u157 157),Z2358,Z3385⟩,⟨Z850,(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3899⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3999 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),Z1889,Z2835⟩,⟨⟨Z484,Z4081,Z484,Z484⟩,(R (R Z1293 u58 58) u154 154),(R u42 Z2126 42),(R u122 Z3195 122)⟩,⟨(R u70 Z668 70),Z1488,(R u111 Z2416 111),Z3472⟩,⟨Z907,(R u50 Z1696 50),(R Z2697 u114 114),Z3920⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4017,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z2856⟩,⟨⟨Z527,Z4112,Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),Z2254,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1534,(R u111 Z2467 111),Z3560⟩,⟨Z947,Z1751,Z2753,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3945,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z976 u52 52) u148 148),Z1763,(R u50 Z2759 50)⟩,⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2863⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4128,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1377,Z2259,Z3296⟩,⟨(R u71 Z729 71),(R u32 Z1539 32),(R u57 (R u50 Z2490 50) 57),Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3968,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2793⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4046,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),(R u71 Z2003 71),Z2908⟩,⟨⟨Z596,(R Z4146 u48 48),Z596,Z596⟩,Z1409,(R (R Z2327 u105 105) u125 125),Z3351⟩,⟨(R u1 Z804 1),Z1579,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨Z163,(R Z3984 u90 90),Z163,Z163⟩,Z1048,Z1852,Z2815⟩,⟨⟨(R u42 Z431 42),Z4067,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1231 57),(R u57 (R u42 Z2067 42) 57),Z3095⟩,⟨(R u6 Z638 6),(R (R Z1476 u89 89) u125 125),Z2371,Z3417⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),Z2679,Z3905⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4006,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R Z1901 u69 69),Z2840⟩,⟨⟨Z495,Z4087,Z495,Z495⟩,Z1336,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3204⟩,⟨(R u70 Z679 70),(R u32 Z1496 32),(R u111 Z2422 111),Z3500⟩,⟨Z925,(R u50 Z1705 50),(R (R Z2722 u61 61) u181 181),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,Z1774,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z311 71),Z4031,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z561,(R Z4132 u48 48),Z561,Z561⟩,(R u32 Z1381 32),Z2269,Z3307⟩,⟨(R u32 Z742 32),(R u32 Z1544 32),(R u57 Z2499 57),Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3972,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1013,Z1828,(R Z2802 u114 114)⟩,⟨⟨(R u1 Z376 1),(R Z4051 u90 90),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1186,(R Z2033 u48 48),(R u57 Z2926 57)⟩,⟨⟨(R Z605 u5 5),Z4156,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1422 u90 90) u96 96),(R u42 Z2336 42),Z3373⟩,⟨(R u65 Z821 65),(R Z1584 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z189,Z3988,Z189,Z189⟩,Z1057,(R Z1874 u5 5),Z2821⟩,⟨⟨Z442,Z4072,Z442,Z442⟩,Z1237,(R u57 Z2076 57),Z3158⟩,⟨(R u6 Z648 6),(R (R Z1480 u89 89) u125 125),(R u111 Z2409 111),Z3441⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1661 u161 161),Z2683,Z3909⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4010,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u6 Z1915 6),Z2845⟩,⟨⟨Z507,Z4104,Z507,Z507⟩,(R (R Z1347 u59 59) u155 155),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),Z1506,(R u111 Z2430 111),Z3517⟩,⟨Z931,(R Z1742 u114 114),Z2736,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1780,(R u50 Z2770 50)⟩,⟨⟨Z315,Z4036,Z315,Z315⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2892⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,(R u32 Z1387 32),Z2283,Z3317⟩,⟨Z769,Z1552,(R u50 Z2547 50),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1028 u5 5),Z1839,Z2807⟩,⟨⟨(R u65 Z396 65),(R Z4057 u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,Z2043,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,Z1428,(R u42 Z2348 42),Z3380⟩,⟨Z845,(R u32 Z1595 32),Z2630,Z3868⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3996,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1069 6),Z1883,Z2832⟩,⟨⟨Z477,Z4076,Z477,Z477⟩,Z1286,(R u57 Z2083 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z661 70),(R u32 Z1484 32),(R u111 Z2413 111),Z3469⟩,⟨Z900,(R (R Z1687 u105 105) u113 113),Z2693,Z3915⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4014,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u6 Z1923 6),Z2853⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,Z1365,(R u111 Z2203 111),(R u111 Z3245 111)⟩,⟨(R u7 Z703 7),(R (R Z1529 u90 90) u96 96),(R u111 Z2463 111),Z3545⟩,⟨Z939,Z1746,(R Z2750 u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3962,Z35,Z35⟩,Z998,Z1794,Z2782⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4042,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u71 Z1997 71),Z2903⟩,⟨⟨Z578,(R Z4142 u48 48),Z578,Z578⟩,(R u32 Z1392 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3321⟩,⟨(R Z789 u96 96),Z1573,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,Z1848,Z2811⟩,⟨⟨Z421,(R Z4061 u90 90),Z421,Z421⟩,(R u57 Z1223 57),Z2051,(R u122 Z3091 122)⟩,⟨⟨Z625,Z4164,Z625,Z625⟩,(R (R Z1453 u61 61) u157 157),Z2359,Z3386⟩,⟨(R u50 Z852 50),(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3900⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4000 u48 48),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),Z1890,Z2836⟩,⟨⟨Z486,(R Z4082 u48 48),Z486,Z486⟩,(R (R Z1294 u58 58) u154 154),(R u42 Z2135 42),(R u122 Z3196 122)⟩,⟨(R u70 Z670 70),Z1490,(R u111 Z2418 111),Z3488⟩,⟨Z913,(R u42 Z1698 42),(R Z2699 u114 114),Z3921⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4018,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2857⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,(R Z1373 u123 123),Z2255,Z3291⟩,⟨(R u111 (R u71 Z721 71) 111),(R u32 Z1535 32),(R u111 Z2469 111),Z3602⟩,⟨Z951,Z1752,(R u50 Z2754 50),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z977 u52 52) u148 148),Z1768,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z308 71),Z4028,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2869⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4129,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1378,Z2266,Z3298⟩,⟨(R u111 (R u71 Z730 71) 111),(R u32 Z1540 32),(R u57 (R u50 Z2493 50) 57),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3969,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2794⟩,⟨⟨Z368,Z4047,Z368,Z368⟩,Z1176,(R u111 (R u71 Z2004 71) 111),Z2909⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,Z1410,Z2329,Z3352⟩,⟨(R u1 Z806 1),(R Z1581 u96 96),Z2594,Z3818⟩⟩,⟨⟨⟨Z164,Z3985,Z164,Z164⟩,(R Z1051 u69 69),Z1860,Z2817⟩,⟨⟨(R u42 Z434 42),Z4068,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 Z1232 57),(R u57 (R u42 Z2070 42) 57),Z3096⟩,⟨(R u6 Z642 6),(R (R Z1477 u89 89) u125 125),(R Z2377 u106 106),Z3422⟩,⟨(R u50 Z863 50),(R u1 Z1653 1),Z2680,Z3906⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4007,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),Z1905,Z2841⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,(R (R Z1344 u59 59) u155 155),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3208 u125 125)⟩,⟨Z682,(R u32 Z1497 32),(R u111 Z2424 111),Z3501⟩,⟨Z926,(R u50 (R u42 Z1707 42) 50),(R (R Z2725 u61 61) u181 181),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z984,Z1775,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z312 71),(R Z4032 u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z563,Z4134,Z563,Z563⟩,(R u32 Z1382 32),(R Z2270 u106 106),(R Z3313 u96 96)⟩,⟨(R u32 Z745 32),Z1547,(R u57 Z2502 57),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,Z1831,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z382 1),(R Z4053 u90 90),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1190,(R Z2035 u48 48),(R u57 Z2927 57)⟩,⟨⟨Z609,Z4157,Z609,Z609⟩,(R (R Z1423 u90 90) u96 96),Z2337,Z3375⟩,⟨(R u65 Z824 65),(R Z1585 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,(R u6 Z1060 6),(R Z1875 u5 5),Z2823⟩,⟨⟨Z448,Z4073,Z448,Z448⟩,Z1274,(R u57 Z2078 57),Z3178⟩,⟨(R u6 Z650 6),Z1481,(R u111 Z2410 111),Z3443⟩,⟨(R (R Z896 u90 90) u114 114),(R u65 Z1670 65),Z2690,Z3910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4011,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2847⟩,⟨⟨Z510,(R Z4105 u48 48),Z510,Z510⟩,Z1353,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),Z1516,(R u111 Z2433 111),Z3521⟩,⟨Z933,(R (R Z1743 u106 106) u114 114),Z2742,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z1784,(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4038,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z2896⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,(R u32 Z1388 32),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3318⟩,⟨Z772,Z1553,(R u50 Z2548 50),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3977,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1841,Z2808⟩,⟨⟨(R u65 Z399 65),(R Z4058 u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1210 u96 96),Z2045,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R (R Z1450 u61 61) u157 157),(R Z2353 u48 48),Z3382⟩,⟨Z847,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2639,Z3897⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3997,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1071 6),Z1884,Z2833⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R (R Z1291 u58 58) u154 154),(R u42 Z2122 42),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u70 Z664 70),(R u32 Z1485 32),(R u111 Z2414 111),Z3470⟩,⟨Z902,Z1693,(R Z2694 u114 114),Z3916⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4015,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u6 Z1924 6),Z2854⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,(R (R Z1370 u89 89) u123 123),(R u111 Z2214 111),(R u111 Z3247 111)⟩,⟨(R (R Z709 u47 47) u143 143),(R (R Z1530 u90 90) u96 96),(R u111 Z2464 111),Z3547⟩,⟨Z942,Z1748,(R (R Z2751 u113 113) u125 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3963 u48 48),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z999,Z1798,Z2783⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4043,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u111 (R u71 Z1999 71) 111),Z2905⟩,⟨⟨Z579,(R Z4143 u48 48),Z579,Z579⟩,(R u32 Z1393 32),(R u111 Z2304 111),Z3323⟩,⟨(R u1 Z795 1),Z1575,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1041,Z1849,Z2812⟩,⟨⟨Z424,(R Z4062 u90 90),Z424,Z424⟩,(R u57 Z1225 57),Z2054,(R u122 Z3092 122)⟩,⟨⟨(R Z627 u69 69),Z4165,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,Z2363,Z3388⟩,⟨(R u50 Z854 50),(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2645 u123 123),Z3901⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4003,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),Z1892,Z2837⟩,⟨⟨Z487,Z4084,Z487,Z487⟩,(R (R Z1295 u58 58) u154 154),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u122 Z3197 122)⟩,⟨(R u70 Z673 70),(R u32 Z1492 32),(R u111 Z2419 111),Z3489⟩,⟨Z916,(R u50 Z1699 50),Z2700,Z3922⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4023,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2858⟩,⟨⟨Z529,(R Z4124 u48 48),Z529,Z529⟩,(R (R Z1374 u89 89) u123 123),Z2256,Z3292⟩,⟨(R u71 Z723 71),(R u32 Z1536 32),Z2478,Z3613⟩,⟨Z952,Z1754,Z2755,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3947 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z1769,Z2762⟩,⟨⟨(R u71 Z309 71),Z4029,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R u70 Z1951 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4130,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1379,Z2267,Z3302⟩,⟨(R u111 (R u71 Z732 71) 111),(R u32 Z1541 32),(R u57 (R u50 Z2496 50) 57),Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3970,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z370 1),(R Z4048 u90 90),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1178 32),Z2011,Z2910⟩,⟨⟨(R Z601 u5 5),Z4154,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R u42 Z2334 42),Z3353⟩,⟨(R u1 Z811 1),(R Z1582 u96 96),Z2613,Z3820⟩⟩,⟨⟨⟨Z187,Z3986,Z187,Z187⟩,(R Z1053 u69 69),Z1866,Z2818⟩,⟨⟨(R u42 Z437 42),(R Z4069 u48 48),(R u42 Z437 42),(R u42 Z437 42)⟩,(R u57 Z1234 57),(R u57 (R u42 Z2072 42) 57),Z3097⟩,⟨(R u6 Z644 6),(R Z1478 u125 125),(R Z2380 u106 106),Z3425⟩,⟨Z866,(R u1 Z1656 1),Z2681,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4008,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R u6 Z1912 6),Z2843⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R (R Z1345 u59 59) u155 155),Z2170,Z3211⟩,⟨Z686,Z1499,(R u111 Z2425 111),Z3505⟩,⟨Z928,(R u50 (R u42 Z1710 42) 50),Z2729,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z986,Z1777,Z2767⟩,⟨⟨(R u71 Z313 71),Z4033,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2890⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,Z1384,(R Z2273 u106 106),(R Z3315 u96 96)⟩,⟨(R u32 Z751 32),Z1549,(R u57 Z2503 57),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1832,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z386 1),(R Z4054 u90 90),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1193,Z2038,(R u57 Z2928 57)⟩,⟨⟨Z610,Z4158,Z610,Z610⟩,(R (R Z1424 u90 90) u96 96),Z2339,Z3376⟩,⟨(R u65 Z830 65),(R u32 Z1589 32),Z2626,Z3854⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3992,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),(R Z1876 u5 5),Z2824⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4074,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1275,(R u57 Z2080 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z651 6),(R u32 Z1482 32),(R u111 Z2411 111),Z3445⟩,⟨(R (R Z897 u90 90) u114 114),(R u65 Z1673 65),Z2691,Z3911⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4012,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2849⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,Z1354,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R u7 Z697 7),Z1517,(R u111 Z2434 111),Z3522⟩,⟨Z935,(R (R Z1744 u106 106) u114 114),(R (R Z2747 u113 113) u125 125),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3959,(R u65 Z33 65),(R u65 Z33 65)⟩,Z994,Z1786,Z2777⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4039,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u111 (R u71 Z1993 71) 111),Z2898⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,Z1390,(R (R Z2298 u47 47) u173 173),Z3319⟩,⟨Z778,Z1571,(R u50 Z2551 50),Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3978,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,Z1846,Z2809⟩,⟨⟨(R u65 Z405 65),(R Z4059 u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1213 u96 96),Z2048,Z3052⟩,⟨⟨Z619,Z4162,Z619,Z619⟩,(R (R Z1451 u61 61) u157 157),Z2357,Z3384⟩,⟨(R u50 Z849 50),(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3898⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3998,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1073 6),Z1886,Z2834⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R (R Z1292 u58 58) u154 154),(R u42 Z2124 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u70 Z667 70),Z1487,(R u111 Z2415 111),Z3471⟩,⟨Z905,(R u42 Z1695 42),(R Z2695 u114 114),Z3919⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4016 u90 90),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),(R u6 Z1925 6),Z2855⟩,⟨⟨Z526,Z4111,Z526,Z526⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u111 Z3257 111)⟩,⟨(R u71 Z717 71),(R (R Z1533 u90 90) u96 96),(R u111 Z2466 111),Z3550⟩,⟨Z945,Z1749,(R (R Z2752 u113 113) u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3964 u48 48),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,Z1799,Z2787⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4044,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1168 32),(R u71 Z2000 71),Z2906⟩,⟨⟨Z580,(R Z4144 u48 48),Z580,Z580⟩,(R u32 Z1394 32),(R u111 Z2306 111),Z3325⟩,⟨(R u1 Z798 1),Z1576,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,Z1043,Z1850,Z2813⟩,⟨⟨(R u42 Z425 42),Z4063,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1226 57),Z2059,(R u122 Z3093 122)⟩,⟨⟨(R Z628 u69 69),Z4166,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2365,Z3390⟩,⟨Z856,Z1640,(R (R Z2646 u113 113) u123 123),Z3902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4004,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),Z1895,Z2838⟩,⟨⟨Z490,Z4085,Z490,Z490⟩,Z1322,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u122 Z3202 122)⟩,⟨(R u70 Z674 70),(R u32 Z1493 32),(R u111 Z2420 111),Z3491⟩,⟨Z919,(R u50 (R u42 Z1701 42) 50),Z2707,(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4024 u48 48),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z2859⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,Z1375,Z2257,Z3293⟩,⟨(R u71 Z726 71),(R u32 Z1537 32),Z2481,Z3642⟩,⟨(R (R Z973 u52 52) u148 148),Z1757,Z2757,Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
