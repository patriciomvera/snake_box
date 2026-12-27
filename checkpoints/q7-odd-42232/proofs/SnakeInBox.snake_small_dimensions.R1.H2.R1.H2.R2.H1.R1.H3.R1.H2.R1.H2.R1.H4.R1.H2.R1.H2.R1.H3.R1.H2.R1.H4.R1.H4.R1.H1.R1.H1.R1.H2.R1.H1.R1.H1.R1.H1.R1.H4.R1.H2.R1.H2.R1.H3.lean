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
private def s2456790 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1032197) (lf 155653) (lf 155653)) (lf 3557105701) (lf 69823216672815) (lf 811075)) (node (node (lf 385031) (lf 100065759117336) (lf 385031) (lf 385031)) (lf 129204361732267) (lf 127007083520195) (lf 1062978719843958954)) (node (node (lf 30238247673875) (lf 128657088397396) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 15906611405) (lf 3318163)) (node (lf 10537361557) (lf 66524279136281) (lf 14564368585) (lf 3227975))) (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 56628003282983) (lf 1548473) (lf 7248560196)) (node (node (lf 1187857) (lf 119858042454056) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 40136872591368) (lf 61030076833871)) (node (node (lf 18143619768341) (lf 15436021862) (lf 18143619768341) (lf 18143619768341)) (lf 6863008549520194945170) (lf 14966972619) (lf 3293455)) (node (lf 4228112407) (lf 833265998702641304) (lf 122610245001371) (lf 3342687))) (node (node (node (lf 1122439) (lf 1032199) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 13624713411) (lf 1071984270166999238)) (node (node (lf 5570256915) (lf 12080611380) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 58829979607107) (lf 1958121)) (node (lf 6789122479188201341064) (lf 103915996881045) (lf 6107603027) (lf 3178789)) (node (lf 53328528777241) (lf 105015911276699) (lf 53332555767837) (lf 1089543))) (node (node (node (lf 368669) (lf 14630469649) (lf 368669) (lf 368669)) (lf 128104984289447) (lf 117111478853827) (lf 61030076801067)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 6241755211) (lf 68726792364093)) (node (lf 120409073901723) (lf 279253416822489110) (lf 121510599237781) (lf 3178809)) (node (lf 11476967587) (lf 11658617006051033448476) (lf 12913153249393756454942) (lf 13422362629)))) (node (node (node (node (lf 286739) (lf 1105937) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 12819325111) (lf 6913024035)) (node (node (lf 647215) (lf 119856968712216) (lf 647215) (lf 647215)) (lf 102816082649251) (lf 13893165251) (lf 7315742797)) (node (node (lf 87421443301523) (lf 14630518874) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 6376005711) (lf 3211529)) (node (lf 12684894365) (lf 66524279021593) (lf 119311240331416) (lf 3195211))) (node (node (node (lf 172037) (lf 14630469639) (lf 172037) (lf 172037)) (lf 88858040197222780681601030) (lf 1515697) (lf 7248314404)) (node (node (lf 663569) (lf 11275272232) (lf 663569) (lf 663569)) (lf 7315234853) (lf 114912455614601) (lf 69826438291535)) (node (node (lf 252219172996694036) (lf 15704490090) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834789) (lf 16040845519) (lf 3277077)) (node (lf 10805829783) (lf 34638576115755) (lf 120960977551514) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 11274616849) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 1017924579749298371) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 129206509478091) (lf 1941737)) (node (lf 7969822190145161576584) (lf 828761849185206420) (lf 6107586579) (lf 3162407)) (node (lf 10805829785) (lf 855787295844221082) (lf 68725718556701) (lf 1089553))) (node (node (node (lf 1286289) (lf 15435874321) (lf 1286289) (lf 1286289)) (lf 8560118009301034123428) (lf 918844288368394372) (lf 486447590205374506)) (node (node (lf 86321931657363) (lf 12483280954) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 7315529805) (lf 68726725247036)) (node (lf 981886983952629915) (lf 105015642742935) (lf 990910679573102740) (lf 3309885)) (node (lf 12013854883) (lf 12685107357) (lf 53332690051153) (lf 14630469637)))) (node (node (node (node (lf 1204357) (lf 11274616839) (lf 1204357) (lf 1204357)) (lf 774711505958748292) (lf 12819292319) (lf 15504007363)) (node (node (lf 1695889) (lf 10201530392) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 8486430125394151096454) (lf 8389501005)) (node (node (lf 10671562903) (lf 14630748250) (lf 10671562903) (lf 10671562903)) (lf 12550840499) (lf 6375989319) (lf 3244301)) (node (lf 14832607389) (lf 101717107974297) (lf 423388948615282762) (lf 3342673))) (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (lf 100616656707747) (lf 4765294659) (lf 60480052543526)) (node (node (lf 1712273) (lf 102266661453876) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 128107668971721) (lf 16040943847)) (node (node (lf 88520954929301) (lf 1032316) (lf 88520954929301) (lf 88520954929301)) (lf 33538661720085) (lf 53331750395977) (lf 3277079)) (node (lf 12819095707) (lf 270248416591036442) (lf 53332555817037) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 12214255633) (lf 110512261243017) (lf 110512261243017)) (lf 216195324652584968) (lf 5167947843) (lf 128108608430249)) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 120410416439491) (lf 1908913)) (node (lf 10404368998033204142098) (lf 34638441930791) (lf 51132995624981) (lf 3162411)) (node (lf 2617548835) (lf 1548349) (lf 121510666272924) (lf 11274616837))) (node (node (node (lf 1417373) (lf 983057) (lf 1417373) (lf 1417373)) (lf 8560118009301034107016) (lf 1630279) (lf 130307900334251)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 1450159) (lf 14027432139) (lf 8523595838)) (node (lf 6241361947) (lf 855785096552431766) (lf 14967054535) (lf 3277119)) (node (lf 8338730055520019054755) (lf 12685058205) (lf 53332622934096) (lf 15435874309)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 1564861) (lf 7315677253)) (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 44535120453641) (lf 15906726061)) (node (node (lf 12282159251) (lf 983136) (lf 12282159251) (lf 12282159251)) (lf 12282388643) (lf 14027448519) (lf 3162383)) (node (lf 6375612447) (lf 12416622761) (lf 423388398255423514) (lf 3342675))) (node (node (node (lf 73735) (lf 983047) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 5033746499) (lf 128108608643239)) (node (node (lf 3422724115) (lf 12080382004) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 8560262138234951729288) (lf 16040911023)) (node (lf 88520954929289) (lf 270245118056103956) (lf 14027448525) (lf 3277083)) (node (lf 14966841503) (lf 103916399648939) (lf 68725718605901) (lf 3187075))) (node (node (node (lf 237585) (lf 13422362641) (lf 237585) (lf 237585)) (lf 97318121824421) (lf 5704851525) (lf 61030211084363)) (node (node (lf 46732801122323) (lf 109963645616186) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 981897982156300482) (lf 679987)) (node (lf 120407060603027) (lf 279253966913945638) (lf 46734747664404) (lf 3178801)) (node (lf 3422871587) (lf 68723570860077) (lf 69825498701903) (lf 12214255621))) (node (node (node (lf 253969) (lf 1032209) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 12027628456416746422278) (lf 129207851638955)) (node (node (lf 6641530511650192507012) (lf 13422805064) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450153) (lf 14027432133) (lf 3219847)) (node (lf 6241361941) (lf 31339772813337) (lf 14899937430) (lf 3227973)) (node (lf 2751766563) (lf 34638576148511) (lf 53332488618016) (lf 983045))))) (node (node (node (node (node (lf 286725) (lf 1089662) (lf 286725) (lf 286725)) (lf 3557138469) (lf 69823216672799) (lf 811043)) (node (node (lf 647175) (lf 102264782405656) (lf 647175) (lf 647175)) (lf 102815948431523) (lf 13893181639) (lf 1071985919098699946)) (node (node (lf 30238650343447) (lf 14228062292) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 8707854109071898132676) (lf 3326211)) (node (lf 12684861595) (lf 31339638497305) (lf 14564368537) (lf 3260743))) (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 12685025441) (lf 7248560164)) (node (node (lf 139273) (lf 11275075624) (lf 139273) (lf 139273)) (lf 4094042157) (lf 43985364631560) (lf 61030076833839)) (node (node (lf 18143619768329) (lf 15436054630) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 16040714443) (lf 3326223)) (node (lf 6375596055) (lf 1531963) (lf 122060556427466) (lf 3178861))) (node (node (node (lf 1237127) (lf 1106046) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 15235326147) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 12080627764) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 12175256455500821782594) (lf 16040927441)) (node (lf 7969714099905612644488) (lf 6936804533563976614036) (lf 5704933443) (lf 3195173)) (node (lf 10625473221738958618640) (lf 105015911211163) (lf 68725987057741) (lf 1106053))) (node (node (node (lf 630813) (lf 14630920282) (lf 630813) (lf 630813)) (lf 128105521160359) (lf 117111747289283) (lf 495455339820105802)) (node (node (lf 83417800140907063963435012) (lf 128655343566906) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715651750) (lf 7315497035) (lf 8389492828)) (node (lf 120409073868947) (lf 101717107957911) (lf 119311307415701) (lf 3277113)) (node (lf 12013838499) (lf 11658900734477227884572) (lf 14967070927) (lf 13422862408)))) (node (node (node (node (lf 548883) (lf 1187975) (lf 548883) (lf 548883)) (lf 99517413499043) (lf 12819325103) (lf 7181459523)) (node (node (lf 9961593105864873607174) (lf 10201333784) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 127007486173379) (lf 7315742765)) (node (node (lf 100615582834835) (lf 126458467762266) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 7449747535) (lf 3227913)) (node (lf 14832378013) (lf 11511025036863824265240) (lf 1794139) (lf 3342667))) (node (node (node (lf 303109) (lf 14630838362) (lf 303109) (lf 303109)) (lf 88859811084653856798556166) (lf 1450145) (lf 1892455)) (node (node (lf 1187977) (lf 11275305000) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 128106595147913) (lf 69826438291503)) (node (node (lf 252215324504653832) (lf 15704506474) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834773) (lf 8781650092566125297862) (lf 3162391)) (node (lf 12819112095) (lf 34638576115739) (lf 122060489179290) (lf 3342701))) (node (node (node (lf 79790579942186610048679940) (lf 11275477032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1384489) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 120410282221763) (lf 1941713)) (node (lf 7969822190145161560200) (lf 846776247694688404) (lf 12470404363979179180050) (lf 3211559)) (node (lf 10805813401) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 1187973))) (node (node (node (lf 1417361) (lf 15436226662) (lf 1417361) (lf 1417361)) (lf 8560081976655523119240) (lf 954873085387358340) (lf 495454789460115498)) (node (node (lf 99516071190675) (lf 116561655005256) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 6241755205) (lf 69826438225983)) (node (lf 1286173) (lf 855785096552530086) (lf 120960776315028) (lf 3162431)) (node (lf 15235080355) (lf 103916399665325) (lf 53332690051105) (lf 14630821978)))) (node (node (node (node (lf 1335429) (lf 11275395112) (lf 1335429) (lf 1335429)) (lf 810740302977712260) (lf 105015911309487) (lf 15504007331)) (node (node (lf 1302663) (lf 10201563160) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 1646665) (lf 8389500973)) (node (node (lf 12282175639) (lf 14630764634) (lf 12282175639) (lf 12282175639)) (lf 12148170915) (lf 7449731143) (lf 3260685)) (node (lf 8117414157133615939732) (lf 12416639145) (lf 423388948615282714) (lf 3162451))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (lf 127004935774371) (lf 5033730115) (lf 56631426072614)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 8560262142083443769540) (lf 16040943823)) (node (lf 84122774184073) (lf 270246767524986916) (lf 12396576851988690042896) (lf 3162395)) (node (lf 14966579355) (lf 279255615845777434) (lf 68725987057755) (lf 3309935))) (node (node (node (lf 6198790635083801870468) (lf 12215001142) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 252224121671548936) (lf 5704818755) (lf 15638012073)) (node (node (lf 29138736029715) (lf 12214796342) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 129206509461699) (lf 1071986469257216176)) (node (lf 102815008792731) (lf 34638307680295) (lf 46734814781461) (lf 3195179)) (node (lf 2885984291) (lf 33539064504365) (lf 121510263619740) (lf 11275378728))) (node (node (node (lf 1679517) (lf 1187960) (lf 1679517) (lf 1679517)) (lf 1400875) (lf 56629748359235) (lf 130307900137643)) (node (node (lf 117108525703317) (lf 128656283091016) (lf 117108525703317) (lf 117108525703317)) (lf 11879686313) (lf 13758980293) (lf 3162371)) (node (lf 2214830101) (lf 855784546461073558) (lf 14967054487) (lf 3309887)) (node (lf 1351717) (lf 851282596235411612) (lf 53332622934048) (lf 15436128358)))) (node (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (lf 30239321546787) (lf 1564857) (lf 7315677221)) (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 44535120437257) (lf 130307833036972)) (node (node (lf 12282224791) (lf 1015904) (lf 12282224791) (lf 12282224791)) (lf 12282388627) (lf 14966989007) (lf 3211535)) (node (lf 2080595991) (lf 12416622745) (lf 122610379350219) (lf 3277149))) (node (node (node (lf 188423) (lf 1106040) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 5570617411) (lf 128108608413863)) (node (node (lf 5570207763) (lf 126455917625396) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 131407411994831)) (node (lf 88520954912905) (lf 270246767524872212) (lf 14027448521) (lf 3178785)) (node (lf 8191210140627843104918) (lf 103916399648923) (lf 68725718605853) (lf 3219847))) (node (node (node (lf 368657) (lf 13422960712) (lf 368657) (lf 368657)) (lf 101716168335525) (lf 5704884293) (lf 61030211084331)) (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 1053955576194228418) (lf 6577340466)) (node (lf 120409073885339) (lf 279253966913945622) (lf 414377900465750036) (lf 3211569)) (node (lf 6644129827) (lf 68723570860061) (lf 69825498701855) (lf 12214902838))) (node (node (node (lf 385041) (lf 1187966) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 12027736546106338197510) (lf 1071986469458690250)) (node (node (lf 7822122132367603810436) (lf 119860995244116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 14832771277) (lf 3227907)) (node (lf 6241624093) (lf 66524279136309) (lf 14497136790) (lf 3342661)) (node (lf 3557072931) (lf 69823216705591) (lf 1859683) (lf 1089656))))) (node (node (node (node (node (lf 155655) (lf 139271) (lf 155655) (lf 155655)) (lf 88253503491431971867082756) (lf 11732412989545260630046) (lf 7181492323)) (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 127007486189767) (lf 1941613)) (node (node (lf 10256524826167014998022) (lf 14228095060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959873587) (lf 1695823) (lf 3350935)) (node (lf 14832345243) (lf 66524279119913) (lf 14564270233) (lf 3342663))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 1548465) (lf 6577225764)) (node (node (lf 270353) (lf 126455112319016) (lf 270353) (lf 270353)) (lf 7315267629) (lf 43985364615176) (lf 69826438324303)) (node (node (lf 18143619751945) (lf 15436071014) (lf 18143619751945) (lf 18143619751945)) (lf 31339638579237) (lf 14966972615) (lf 3195157)) (node (lf 6375858207) (lf 34638710399003) (lf 122060556427418) (lf 3195245))) (node (node (node (lf 1368199) (lf 10200743953) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 13624729795) (lf 8781695141208057757862)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 12175328513094859710530) (lf 16040927409)) (node (lf 7969822190145161576596) (lf 846777897163571364) (lf 5704933395) (lf 3227941)) (node (lf 10625756950164884652048) (lf 102816351084699) (lf 68725987057693) (lf 139269))) (node (node (node (lf 630829) (lf 786449) (lf 630829) (lf 630829)) (lf 128105521160357) (lf 117111747322053) (lf 495455339820105770)) (node (node (lf 83418980732527781374738436) (lf 12483231802) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 5436448837) (lf 8389492796)) (node (lf 837756402579759250) (lf 101717107859607) (lf 121510330671253) (lf 3178813)) (node (lf 15235063971) (lf 12685107381) (lf 14967070879) (lf 14227767301)))) (node (node (node (node (lf 548899) (lf 10200743943) (lf 548899) (lf 548899)) (lf 99517413531813) (lf 12819325087) (lf 7181459491)) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 15503777987) (lf 68726792478797)) (node (node (lf 10268893331) (lf 128657491050586) (lf 10268893331) (lf 10268893331)) (lf 3959840787) (lf 6375989323) (lf 3178765)) (node (lf 12684861589) (lf 12416639157) (lf 52233044189259) (lf 3178833))) (node (node (node (lf 565253) (lf 786439) (lf 565253) (lf 565253)) (lf 88859811120685952352403462) (lf 855787295642878112) (lf 61029808136231)) (node (node (lf 1319057) (lf 11275321384) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 119311039013061) (lf 13503516619794991923246)) (node (node (lf 252219172996694024) (lf 1015928) (lf 252219172996694024) (lf 252219172996694024)) (lf 29140480991253) (lf 1712209) (lf 3211543)) (node (lf 14966595743) (lf 279256166205636650) (lf 1810525) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 12080021521) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 2066251531580122365960) (lf 4899512387) (lf 15638257865)) (node (node (lf 12013756563) (lf 12214599734) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 129206375243971) (lf 1941681)) (node (lf 1269787) (lf 846777897163456660) (lf 1744981) (lf 3227943)) (node (lf 725166411895472272) (lf 846779546229620890) (lf 121510733455565) (lf 10200743941))) (node (node (node (lf 1679505) (lf 15704342545) (lf 1679505) (lf 1679505)) (lf 8560118005452542083208) (lf 954875284410613892) (lf 131407546245323)) (node (node (lf 117108257235091) (lf 119860189937736) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 7315497029) (lf 8523726942)) (node (lf 2214830107) (lf 855785096552530070) (lf 118761551593620) (lf 3211583)) (node (lf 12013887651) (lf 103916399665309) (lf 53332689952801) (lf 786437)))) (node (node (node (node (lf 1597573) (lf 12080021511) (lf 1597573) (lf 1597573)) (lf 810742502000967812) (lf 105015911309471) (lf 15772442819)) (node (node (lf 1433735) (lf 10201579544) (lf 1433735) (lf 1433735)) (lf 1053944578930204834) (lf 44535120453701) (lf 13429788191944845393964)) (node (node (lf 100615985488019) (lf 15435874400) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 7449862223) (lf 3293453)) (node (lf 1302559) (lf 12416639129) (lf 423388948615217178) (lf 3227987))) (node (node (node (lf 1613957) (lf 15704342535) (lf 1613957) (lf 1613957)) (lf 100617059377319) (lf 5570601027) (lf 60480052314150)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 7969930299079227113608) (lf 16040943791)) (node (lf 101715094462613) (lf 270246767524986900) (lf 12396644407632502292496) (lf 3195163)) (node (lf 12819095703) (lf 105016045559987) (lf 53332555816989) (lf 3342703))) (node (node (node (lf 7379382255801213173892) (lf 12482723857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 252227970163589128) (lf 46734412161093) (lf 128108541313192)) (node (node (lf 46730922074131) (lf 12214829110) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 129207314800843) (lf 811091)) (node (lf 120407194837147) (lf 30239992635415) (lf 50583239802948) (lf 3244331)) (node (lf 3422855203) (lf 33539064504349) (lf 1826911) (lf 12080021509))) (node (node (node (lf 1679533) (lf 1015825) (lf 1679533) (lf 1679533)) (lf 58827831877675) (lf 56630151028807) (lf 131407411962059)) (node (node (lf 117110136316053) (lf 13422755912) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 14832738507) (lf 3187075)) (node (lf 4093911069) (lf 1515577) (lf 14966907031) (lf 3350935)) (node (lf 24741763391523) (lf 1564735) (lf 436900847076114464) (lf 15704342533)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 1564849) (lf 6644342821)) (node (node (lf 1695919) (lf 109962437656616) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 43985364631620) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 1032288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824099) (lf 16040730831) (lf 3244303)) (node (lf 4228112411) (lf 101716973658265) (lf 122610379350171) (lf 3277151))) (node (node (node (lf 319495) (lf 1015815) (lf 319495) (lf 319495)) (lf 127005338427555) (lf 5570650179) (lf 131407143526567)) (node (node (lf 1812127763) (lf 128654940913716) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 8560262142083443753096) (lf 131407411994799)) (node (lf 119307817394325) (lf 103915996995749) (lf 14027432137) (lf 3211553)) (node (lf 1318945) (lf 103916399583387) (lf 53332555767885) (lf 57349))) (node (node (node (lf 630801) (lf 14227767313) (lf 630801) (lf 630801)) (lf 92919941079177) (lf 97926090784102505085681668) (lf 59930565173323)) (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 1679437) (lf 1859763)) (node (lf 102815008776339) (lf 252231819058266134) (lf 50583239688212) (lf 3244337)) (node (lf 3615787041520735256611) (lf 68723570810925) (lf 69825364451407) (lf 12482723845))) (node (node (node (lf 647185) (lf 92369177608216) (lf 647185) (lf 647185)) (lf 10994736881380318609451) (lf 113812943986883) (lf 1071986469458690218)) (node (node (lf 7822230220957683957892) (lf 14227865684) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 14832738501) (lf 3252619)) (node (lf 3394471143134332141588) (lf 31339772715033) (lf 122060287819926) (lf 3162439)) (node (lf 29140078370853) (lf 69823216705583) (lf 843875) (lf 1015813))))) (node (node (node (node (node (lf 286727) (lf 1187847) (lf 286727) (lf 286727)) (lf 95119098552483) (lf 11732696719070832476190) (lf 6913024067)) (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 15503794375) (lf 8389501035)) (node (node (lf 10256632915856606773254) (lf 14228111444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3691405347) (lf 5436465223) (lf 3178761)) (node (lf 10805813397) (lf 66524279119897) (lf 119311307448473) (lf 3162443))) (node (node (node (lf 73733) (lf 14228185172) (lf 73733) (lf 73733)) (lf 56628540203047) (lf 1548449) (lf 59380205125668)) (node (node (lf 401425) (lf 128654135607336) (lf 401425) (lf 401425)) (lf 4094009381) (lf 128106595147973) (lf 69826438324271)) (node (node (lf 31338296188937) (lf 15704457322) (lf 31338296188937) (lf 31338296188937)) (lf 31339638579221) (lf 16040714439) (lf 3227925)) (node (lf 10805829787) (lf 33539064487979) (lf 999920078253801626) (lf 3244397))) (node (node (node (lf 1630343) (lf 10201735192) (lf 1630343) (lf 1630343)) (lf 8486322021408760414342) (lf 15235342531) (lf 1044962122311188646)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 4228243499) (lf 120410416455883) (lf 1958097)) (node (lf 7969822186296669536392) (lf 846777897163571348) (lf 6107586627) (lf 3309861)) (node (lf 10805829789) (lf 855787295844221098) (lf 68725718556749) (lf 1187845))) (node (node (node (lf 9887797121271134814212) (lf 1187936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 6789194545579406164104) (lf 7822338331541218279556) (lf 495455339819909162)) (node (node (lf 83418980840616371454885892) (lf 12483264570) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1369121227842879504) (lf 6241787981) (lf 8389361724)) (node (lf 981871590655615122) (lf 100617327796375) (lf 120960776315076) (lf 3277117)) (node (lf 11476983971) (lf 12685107373) (lf 122610177917086) (lf 14228168788)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 12819292335) (lf 15772475619)) (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 15503843527) (lf 68726792478765)) (node (node (lf 100615985504407) (lf 14630715482) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 7449731147) (lf 3195149)) (node (lf 14832345237) (lf 101717107974313) (lf 51133398278171) (lf 3211601))) (node (node (node (lf 1122437) (lf 1106016) (lf 1122437) (lf 1122437)) (lf 96218610196643) (lf 1597507) (lf 60480052543558)) (node (node (lf 1450129) (lf 100067638165556) (lf 1450129) (lf 1450129)) (lf 12684992683) (lf 128107668906181) (lf 13503584176538449985582)) (node (node (lf 252219172996677640) (lf 1032312) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538930286629) (lf 53331750412361) (lf 3227927)) (node (lf 10671579287) (lf 279256166205636634) (lf 53332555817045) (lf 3211631))) (node (node (node (lf 79791760605864921497911300) (lf 12080783412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 252227970163589156) (lf 46734412128323) (lf 15638257833)) (node (node (lf 801725406134829203) (lf 126456051843126) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449600047) (lf 129207314784459) (lf 1908945)) (node (lf 10404224882845128286226) (lf 1499191) (lf 51132995625029) (lf 3309863)) (node (lf 1335331) (lf 855786745484361882) (lf 121510733455517) (lf 10201636888))) (node (node (node (lf 1286277) (lf 15704662122) (lf 1286277) (lf 1286277)) (lf 8560118009301034123400) (lf 954875284611965060) (lf 130307900334283)) (node (node (lf 117110136283283) (lf 13422559304) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 7315628109) (lf 8523726910)) (node (lf 4093878299) (lf 828762948696850582) (lf 120960574849172) (lf 3244351)) (node (lf 15235113123) (lf 12685058221) (lf 53332555735073) (lf 1089632)))) (node (node (node (node (lf 1204359) (lf 12080701492) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 860289795624386718) (lf 15772442787)) (node (node (lf 1695879) (lf 98967321215016) (lf 1695879) (lf 1695879)) (lf 1053944579064422562) (lf 40136939708425) (lf 15906726093)) (node (node (lf 10671546515) (lf 15704342624) (lf 10671546515) (lf 10671546515)) (lf 12550856883) (lf 14027448523) (lf 3326221)) (node (lf 4228128799) (lf 101717107875993) (lf 414381199000682522) (lf 3277139))) (node (node (node (lf 1105927) (lf 15704580202) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 6644342851) (lf 128108608643271)) (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 8560226109437932765320) (lf 16040911055)) (node (lf 119307280507029) (lf 252230719546621972) (lf 114912858317001) (lf 3244315)) (node (lf 14966579351) (lf 105016045559963) (lf 68725718605909) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 12483436602) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 252227970163572744) (lf 5167980613) (lf 1925227)) (node (node (lf 46731190509587) (lf 12214845494) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 129207314768067) (lf 811059)) (node (lf 102814874558611) (lf 34638307581975) (lf 50583239802900) (lf 3309867)) (node (lf 2886000675) (lf 68723570860085) (lf 69825498701915) (lf 12080685108))) (node (node (node (lf 918828892453732484) (lf 1187964) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831861283) (lf 56630151012419) (lf 131407411765419)) (node (node (lf 117110136348821) (lf 13422788680) (lf 117110136348821) (lf 117110136348821)) (lf 1450157) (lf 15906480331) (lf 3195139)) (node (lf 4093878293) (lf 31339772813353) (lf 14899937478) (lf 3178821)) (node (lf 29139809902627) (lf 34638576148527) (lf 53332622835744) (lf 15704563818)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 1564833) (lf 7315431461)) (node (node (lf 927837191354318982) (lf 116559507521576) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 360328107062231048) (lf 69826438324327)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 13893198023) (lf 3260687)) (node (lf 6375596059) (lf 12416524441) (lf 121510733373595) (lf 3318163))) (node (node (node (lf 581639) (lf 1106044) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 13356277955) (lf 131407143297191)) (node (node (lf 5570224147) (lf 12080578612) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1663051) (lf 1958125)) (node (lf 119307817394313) (lf 99517816152213) (lf 941365585509941392) (lf 3277089)) (node (lf 53328528793625) (lf 105015911276715) (lf 68725987057749) (lf 1105925))) (node (node (node (lf 237573) (lf 14228267092) (lf 237573) (lf 237573)) (lf 128104447402149) (lf 112713432342723) (lf 59930565173291)) (node (node (lf 46732801155093) (lf 12483035194) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 5167996997) (lf 1851570)) (node (lf 120407194820755) (lf 279253966913847318) (lf 121510599237829) (lf 3309873)) (node (lf 11208532131) (lf 68723570810909) (lf 69825364451359) (lf 12483338298))) (node (node (node (lf 253959) (lf 98966247473176) (lf 253959) (lf 253959)) (lf 102816082665643) (lf 13490512067) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 15906480325) (lf 3260675)) (node (lf 10805813403) (lf 66524279136297) (lf 14899789974) (lf 3211591)) (node (lf 3020234789) (lf 69823216705567) (lf 876643) (lf 1089660))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191a499c0f50ad9 0x110433d49358472 0x1c6c04549378886 0x1bdc3dd871a9273) (w 0x89c49dc00f0116 0x1344224493d844a 0x250622c88ee927f 0x1bba4a1c4870aed)) (q (w 0x1b7449a494587f6 0xc441f283c8926b 0x25263198914928f 0x252e38c87b90f19) (w 0x19c37987b90e19 0x3844a7c00f129b 0x185430b802292a3 0x1a024aac68312a7))) (q (q (w 0x3a4abc61509ae 0x1be438749598de6 0x257638d895b80ce 0x1a0c15c84f700ed) (w 0xc7c011495f8cfa 0x80c4a64961863a 0x183c36f494d801e 0x25064a088fc92c7)) (q (w 0x14aa4b2c22306b1 0x10341e4496788e2 0x25ae0b185a492d3 0x155a4b6c0d1066d) (w 0x112c224496f81a2 0x25ce225862492e3 0x27a4bac5ff0cd5 0x132c268807704fe)))) (q (q (q (w 0x27a4bbc15b02c2 0xa0c1448077098e 0x58c0b089770046 0x184c011497782b6) (w 0x25ee170809e92f3 0x25f62ff86870cc5 0x25ea4bfc6b10d05 0x1804007497b8a4e)) (q (w 0x1da4c0c6f90dee 0x17f4311498387de 0x261e22c8624930b 0x262617f83d70665) (w 0x9c25085070949 0x16042bd498b805a 0x263e2a08558931b 0x95a4c8c7b70f01))) (q (q (w 0x191a4c9c02b004e 0x1b543124995890e 0x2666243898c932f 0x266e0158029066d) (w 0x1edc3a6499d85fe 0x26862fe8624933f 0x18ba4d1c02d0056 0x268c3f849a588ea)) (q (w 0x26a62d986e6934f 0x26ae187838f06dd 0x15fa4d6c2f904dd 0x9c12949af8bca) (w 0x266c3ea49b18056 0xc3c1c6836c9367 0x26de2ea8578936b 0xcda4dcc5d70de1))))) (q (q (q (q (w 0xac01489bb85fa 0x26fe2ea86f0937b 0x263e0168029131d 0x1f924e0c2ff066d) (w 0x16fc2ae49c3931e 0x271e12987d0938b 0x16aa4e4c4630acd 0xdb24e5c5e309aa)) (q (w 0xb3c20249cd862e 0x1eec39a49cf8dda 0x274618883c88e6b 0x274e37885150ddd) (w 0x4ba399c7b90e65 0x4ba4eac029004e 0x175437649d78702 0x276e28586ec93b3))) (q (q (w 0x27a4eec5d90bee 0x8e44d549df85ba 0x278e35586ee93c3 0x1f824f2c4870c81) (w 0x8e432149e7893e 0x273620489cc93d3 0x18ba4f5c5fd0c65 0xc5c1e449ed8bfa)) (q (w 0x27c635486ec93df 0x156224fc471093d 0x58c2d549f38db2 0x27de36e867c93eb) (w 0x1c8a4fcc3d7075d 0x279a382c08b0e0a 0x15e42bf858108e2 0x17b42f5855d0fca)))) (q (q (q (w 0xb401480270baa 0xe6417c842c8bdb 0x1f741f289c70e47 0x1bc41fa835707f6) (w 0x6f407f802b0bda 0xa43fc8381025e 0xd5e3ea87ed004e 0x271e18883e50689)) (q (w 0x279e01680291389 0x258a1abc3571001 0x14244ed49fb8622 0x1cac3dc873a93b7) (w 0x68c2f68107038a 0x43de86f1025e 0x17c3e28029004e 0x1f544da880107ea))) (q (q (w 0x61ab87d901fe 0xe243e88239134d 0xc3c1c6836f0002 0xd5c3ec80ff0faa) (w 0xe1c4de40018ff2 0x8644d8405f8ff2 0x10241c983730fa2 0xcdc3ee82fb139a)) (q (w 0xe1c0158029133a 0x1fe4000805f0fb2 0x86431a400181fe 0x1c7c3d8877080bf) (w 0xdba1abc08b080a 0x183c32045ed8432 0x1dc634387f48e57 0x1b4a4d8c2190c95)))))) (q (q (q (q (q (w 0x1a7437649bd8c9e 0x27fe35b864093fb 0x1bba500c4830af9 0x8c41b74a038d3a) (w 0x281e0ef8344940b 0x15ea504c22f04d9 0xbcc1384a0b8906 0x283e243857a941b)) (q (w 0x261a508c5830af5 0x1240974a138daa 0x285e27e846c942b 0x190432386b90485) (w 0x27a50cc021091a 0x15fc35c86b70236 0x286e2468a190c82 0x27fa233c4fd08cd))) (q (q (w 0xe4c1b549ff891e 0x1ae411e8642943b 0x288611c826e943f 0x32c08e4a238726) (w 0x77c1b283488197 0x1104279846c944b 0x1e1e3dc8786944f 0x1ab4390879f0f65)) (q (w 0x11643104a298116 0x28b606f83349457 0x2562517c6870dc5 0xe2442549598dea) (w 0x28ce2df86e29463 0x37c2ab4a3590ce 0x28e63868066946f 0x9ac34e82190c61)))) (q (q (q (w 0x28f61cc884e9477 0x21ea51fc0db0669 0x99c10c86310d3e 0xe642ff80af0156) (w 0x138c2614a4190de 0x1524335c66b0cca 0xc0c1fd86db04f2 0x1e243a6800f0452)) (q (w 0x1be437e86f70ea6 0x694045871b0e3a 0x11d437686ef0596 0x9ac329885b08e6) (w 0x284318862f0432 0x201c3e380af0156 0x80c43d869f0496 0x17fc520884f03f6))) (q (q (w 0xd6a37cc1f310de 0xbf451e46fd85fa 0x1c043ab474d86ba 0x1c540e982c704f2) (w 0x19c33286ef128a 0x1b4c27582a70d3a 0x1a6c37186e50b8a 0x284036806b10ee)) (q (w 0x17fc3e380b1015e 0x219c43d886f0c3e 0x193c135823910a6 0x1be443580af0156) (w 0xf4421646f983e6 0x25764ae808a8e03 0x1bda3a6c3750e99 0x1a1c43b46f78f76))))) (q (q (q (q (w 0x21bc2ff8621147b 0x171437146f98df2 0x290e34386e49483 0xd141a6831501f5) (w 0x1882522c0690f96 0x291e2ff868908b6 0x292618983150045 0x292e2a18545129d)) (q (w 0x160c42d8a2b10bd 0x16fc4334a4d8b0a 0x217c52283d10dd2 0x40400746e9949a) (w 0xc3c379812b10a6 0x15bc1a286f501a2 0x19c2d683d10e1a 0x113452086e30dca))) (q (q (w 0x216c433804908ae 0x211c1c486e90b02 0x1a1c310844b149a 0x201c3e380a110ee) (w 0x7fc0f9886f0bfe 0x21cc100884f03f2 0x214a374c6f91096 0x1bcc007838d0202)) (q (w 0x344386812b0dea 0x16b42e2856f00ce 0x201c3e380a10dc6 0x88c31946f386ea) (w 0x16b4225856e8deb 0x21dc34386e30c42 0x1bca520c86f0bfe 0x1b8c31084eb089a)))) (q (q (q (w 0x158c43b85ff0d0e 0x216c024886f1482 0x212c42788670b02 0x1a1c51a46f3908e) (w 0x21bc379885f10ee 0x212c0fc81ff0402 0x1ba41cd86e90df2 0x1be44258201109e)) (q (w 0x1bce22b86208dd3 0xd6a37cc69f0c61 0x17fc3114a35860a 0x291611f86469483) (w 0x17da526c23f0c95 0xfd43784a4f837e 0x294e34e862e94a3 0x155252ac1e50dbd))) (q (q (w 0x80419b4a5788b2 0x296e10089a094b3 0x1b9a52ec2010675 0x18444bc4a5f87a2) (w 0x12da4bcc80b0f96 0x18c2530c4470886 0x522531c5fd044a 0x19ea532c8470226)) (q (w 0xe1c5324a678c1e 0x299605680ab06ea 0x29a608983950291 0x18a2535c0ad0156) (w 0x88c3184a6d8402 0xcda538c5fd14df 0x1a143104a7381be 0x29de100898494eb))))))) (q (q (q (q (q (q (w 0x284253cc44b0ad9 0x3bc1a54a7b8226 0x29e60688a7894fb 0xf1a529c47114a5) (w 0xbf41994a7f862e 0x2a0e302862e9503 0x1b9a542c40910ad 0x27bc42b4a8787ae)) (q (w 0x16741c6884f07ae 0xfd41e885e7085a 0x24404686f10dce 0x17542d680af015a) (w 0x52a4f7c87710f6 0x213c423858301ea 0x2ac1ba837b0702 0xfd43804a89815a))) (q (q (w 0x1bc4545c6e70e03 0x17542d680af015a 0xa4a546c87710f6 0xf2c36e831d0cf6) (w 0xfec34288570792 0x1bb437886e30d3a 0x106c210808f00d6 0x21ec2ea85ad151a)) (q (w 0x166c4f7885310ee 0x24404685e70b3a 0x1bd62fe86f493df 0x21ba546c6850dc5) (w 0x1b741e44a8f945e 0x255c1e285aa9523 0x3fc1ad43c589ae 0x2a561fa835a9527)))) (q (q (q (w 0x1bb254bc3fb0de1 0xc3c36f4a998d3e 0x1ec439f81c29537 0x174254ec08b0e3e) (w 0x22a54fc06900da 0x150452b4aa18e3a 0x2a9618a86de9547 0xd12553c9610521)) (q (w 0x29944294aa98832 0x1241294a659512 0x2ab611986429557 0x1a1c36986b110dd) (w 0x2abe05880af0d0a 0x1b7a558c5fd0db5 0x3241e44ab392a6 0x2ade08e80cb156b))) (q (q (w 0x1bba55cc08d1016 0x116424e4abb87ea 0x2afe1cf842c957b 0x19f2560c4590ab9) (w 0x86450e4ac38d3a 0x2b1e0668164958b 0x2b260f789530525 0x2a9a565c679079d)) (q (w 0x19ec33e84d703da 0x3bc1a34aa78dbe 0xd1c0778952959b 0x212c4278399154e) (w 0x88c17d82fd10de 0x1a141e8869d0d3e 0x1b9c377835f06b6 0x16b42e98a890dc6))))) (q (q (q (q (w 0x1a43e5880b00da 0x21dc54f808f00d6 0x2a26435885310f6 0x1a7434f8aa710dd) (w 0x111c37186ef0d0a 0x15e42e985810922 0x24403685ad0afe 0x1ac03487cb1016)) (q (w 0x21dc54f89ef011e 0x2a2407f886b10f6 0x15fc1cf8ab89513 0x18bc11184711096) (w 0x2b421688530c62 0x5d42f94acf815e 0x1eec387806715a3 0x1aa4375808b0e36))) (q (q (w 0x1f1c2fe8691159e 0x100c1fa88070142 0x214c1fd88570802 0x1b8c37382ab07a2) (w 0x16b44358a8910ce 0x2a2643d887713de 0x2a9a549c3f51525 0x2abc43786c10c1e)) (q (w 0x1ac3e5880b0d0e 0x1b8c3428a9f011e 0x2a2643b8a890b5a 0x25e443786c10cf5) (w 0x167c0b18687155e 0x2a7c18b84090792 0x193c42549798d0a 0x216c09586d30092)))) (q (q (q (w 0x250c423869d01fe 0x158407a86ef0af2 0x10b41a383f501a2 0x2a1c427830f071a) (w 0x2bc056897910ae 0x1b8c34289ef0162 0x16b443d86e707a2 0x21bc4a98aa692f3)) (q (w 0x3bc377869d0d3e 0xe34216834707ea 0x1ac3e5880b061e 0x27be05780ad011e) (w 0x1ac3e5880b1591 0xf1c0b186df011e 0x215c18b84090792 0x21ac4f7884f150e))) (q (q (w 0x1a403685d312f2 0x1b8c3428a89153e 0x16b443d86e707a2 0x28c4423497990ee) (w 0xd1c43580f50c9e 0x1b4c427830f13de 0x1bbc42b869d150e 0x2b421683f50812)) (q (w 0x1a141ba80b1015e 0x174c37383d10dc6 0x2a7c034806d0b5a 0x25e4544887b10ee) (w 0x250e2c0894292f3 0x21ca4f7c69f1505 0xc5c36f497992f2 0x1f2c4058a489463)))))) (q (q (q (q (q (w 0x2a0e10c86329493 0x1eb2544c2ff0665 0x193455747ad8f72 0xc401a856e953f) (w 0x136e22084da954f 0x247a564c7b90e31 0x15fa567c5fd0bfe 0x20ec04f4ad3836a)) (q (w 0xbfc17e88c495ab 0x277e02289de95af 0xdb256cc5fd1455 0x3ea56dc411021e) (w 0x6361a48345031a 0x1b9a522c6131489 0xdca568c5c515a2 0xfec1d74add847e))) (q (q (w 0x2acc4804adf860a 0x2b8611c836a9567 0x188c314860108b9 0x1df63dc877c95c7) (w 0x257a572c3e50859 0x257e1e783c70306 0x8c1f481570791 0x2b9e26484d300ee)) (q (w 0x1b4a574c5fd0c61 0x1b9403b86850a7a 0xf441f483e7120a 0x2bae42f87e7085a) (w 0x2aca576c4d30891 0x46411c88ff0d3e 0xe4c18b836b139a 0x241c57488270fce)))) (q (q (q (w 0xdac10c823911fe 0x15da559c393062e 0x271c45a4aef8912 0x69c0bf81cc95e3) (w 0x2bd623f857695e7 0x11fc4b9c9730971 0x9bc0f981df0046 0x43417c865304e2)) (q (w 0x209c3f3858500a2 0x17542bb4af78bfa 0x2ad618f8ab495f3 0x2ade0d48427156d) (w 0xd4c19981f304d1 0x18c437788b50432 0x10b434e83d107ca 0xbe455988c915d6))) (q (q (w 0x221c1c08ab70ca6 0x241c2fe882715ee 0x2bde55988c91206 0x17f4319847112e5) (w 0x2bee18883c692e7 0x9c410c81f312e5 0x524215865304de 0x10ae57b858500a2)) (q (w 0x25ce1e48af30859 0x1bb257ec28f078d 0x252c0454aff8bae 0x100c273894b8a66) (w 0x1bc42fb85f30d56 0x27742bf85d50dda 0x10b44b081bd08fe 0x168a4b0c49312e6))))) (q (q (q (q (w 0x1a7447d89d9099e 0x2bac2d685b31202 0xf9c3738a4300ee 0x25841e883e9084e) (w 0x2174412885f0fce 0x258647e8905104e 0x2582580c5d71531 0x2324329890705f2)) (q (w 0x10ae2158af71566 0x15dc088851b013d 0x9bc25d82370af6 0x1944243858500a2) (w 0xf44521890092c3 0x2adc575842d0d62 0x25845598651120a 0x217c413842b11fe))) (q (q (w 0x15fc34e89d8956f 0x8dc0d6809e95ef 0x1b7432389ff0afe 0x1944243842d12e6) (w 0x2bac35889009607 0x2c0c1e884271486 0x217c4b08ab7120a 0x10ac47f8651104e)) (q (w 0x258610c835c8857 0xf1a215c2f90855 0x16b42f94ab7855a 0x2c0e2d986e295d7) (w 0xf1a582c293078d 0x852583c1e903ce 0x60407e4b0983c2 0x34419a4b0b818a)))) (q (q (q (w 0x1caa587c3d1161b 0x1edc3bc4b11890e 0x19c22e87110ef3 0xf742e184351627) (w 0x1b94371862107be 0x27de4fb83c6962b 0x1dc0ca816b12b9 0x27dc1468287013e)) (q (w 0x1a4c369853d0a76 0x240458a86850d22 0x1aa4355869f0db6 0x209442f87e70bfa) (w 0x124c413885d0fca 0x1a1c58a4b178d3a 0x17ec30786db1202 0x2c5c47f84870c82))) (q (q (w 0x124c42e87e50d3a 0x1b6c21d8478962b 0x191a58bc5fd0c5e 0x47410c81611522) (w 0x15fc07f8ab506ba 0x1e0458b88ff090e 0x23ec045871d0f6e 0x100420185d50bb2)) (q (w 0x2c5437786ed15fe 0x2094483890511fa 0xe7c249882710ba 0x22d4210842905fa) (w 0xdd455988c90732 0x15f2215c6530856 0x3a38ec0ff08e2 0x10ec31746f78dee)))))))) (q (q (q (q (q (q (q (w 0x2a462d988fa8f03 0x1c5255ac6d50c41 0xcd238ac0670f3e 0xf7c3738b1582f2) (w 0x36c1ef83349633 0x19a43c484c29637 0x1c6c2ff842f0f76 0xa2404589010046)) (q (w 0x27c2008403051a 0x168c2ea85e30de2 0x7244bb816304e6 0x23ec4b98947078e) (w 0x1b8c2d685c30b66 0x2174412885f0fce 0xc441f288fd104e 0x254c062834692ef))) (q (q (w 0x72404f8ae70cf6 0x251c143828f051a 0x1a1c48089f712e6 0x6f44ee89770d0a) (w 0x1f9c1f283110e46 0x2acc464882710be 0x1bc24a9c8fd05f2 0x2b9e20189738bb6)) (q (w 0x2c7616782cd06b1 0xf7c1ee85c300cd 0x1b9a58fc6e50dc6 0x2c8e2e28b2187be) (w 0x2c96348869300cd 0x1c6c3dd870f163e 0x1f9441289dd0116 0xdec58e8ae710ba)))) (q (q (q (w 0x128a593cb2305fa 0x22c0e18513024a 0x1ee43d887190e7e 0xaa4033870d0e26) (w 0xcd419985c30bde 0x10b41e886e50dce 0x2c745918b27037a 0x254c45a82fd06f6)) (q (w 0x21743f288250d3a 0x10ac4758ae705f2 0x240c48388fd120a 0x2402594cab31192) (w 0x25dc343809f0d66 0x251c1e382db034e 0xf94188872312a6 0x2acc464882710be))) (q (q (w 0xaa4199495385f2 0x25de2e186e100ce 0x10b4595c1bd0bf1 0xf7403383d109d2) (w 0x2c8c58f89770dce 0x254c45a82fd06f6 0x22c38d87bb0e1e 0x1bbc37684010bb2)) (q (w 0x21743f288251652 0x23f44828ae705f2 0x2acc4648903120e 0x48c4b0864292a7) (w 0x128c480864f0c1e 0x1aa428986a511fe 0x2c9c58e85ef0116 0xbf457388250d3a))))) (q (q (q (q (w 0x1c343dc87190dc6 0x17be3f2885d163e 0x1bb420085d90115 0x1ee438c85ef0dde) (w 0x1f944128b1f0e1a 0x2c922f7cae710ba 0x22c38d87bb0e1e 0x21743f288250e1b)) (q (w 0x1c6617e8b1d1646 0x128c37081250669 0x176428585130be2 0xbf45738b270e32) (w 0x10042ec870c8e33 0x209438c86ef0dda 0x2c8c573885d0fca 0xe6444388b50bde))) (q (q (w 0x23f44a98375073e 0x10ac4758907120a 0x10ae55988c91206 0x1b9a2f7cac90115) (w 0xa1c1e3470d82f2 0x1a5c34c80768e33 0x25de069812892a7 0x19a559c1b30791)) (q (w 0x1c3c58f868f0d1a 0x1a94045871b0f76 0x19cc2d4470f9646 0x2b26028814a8e37) (w 0x255258fc4d50a55 0x13544e583c302c6 0x1a7c2eb890111f6 0x23f437786f10d3a)))) (q (q (q (w 0x103404f83f50fce 0x241c413885f0816 0xd624aac42b11fe 0x1c3c5784b258432) (w 0x1a1c3118ae703e6 0x17ec30789010d4e 0x232442e87e5104a 0x27fc21589070812)) (q (w 0x103420d840b013e 0x2554327885f104e 0x1bbc215890511fa 0x10ae215890707ea) (w 0x1a024aac48f0c95 0x1440a44af189aa 0x2ca618b8ae0964f 0x136a513c035144d))) (q (q (w 0xc458544db89e6 0x2bce0568af29617 0x84a107c033041d 0xcc10842138066) (w 0x85601982148423 0x11a2237c03508dd 0xd42364469806a 0x916022824488db)) (q (w 0x91a124c0450491 0xcc10b4247808a 0x90e0228242842f 0x25ea08ec0430239) (w 0x2b40e6497b808e 0x1560208054839b 0x3f2029c04100a5 0xc407d40fd8062)))))) (q (q (q (q (q (w 0x3e601880f881f7 0x15a29fc0b10a7d 0xd423540578082 0x1246023849088d7) (w 0x285a065c0430195 0xd42334a17806a 0x2c261568b0888cf 0x13a071c02901c5)) (q (w 0x2a4299404f804e 0x14d605485348a67 0x132025c0270095 0xb422e404d804e) (w 0x11ee01f847a88bb 0x8b223cc03f08f1 0xf4114422d807a 0x8ae01e822a8453))) (q (q (w 0x812083c03b020d 0xa407342058056 0x39601480e481cf 0x70a0e2c0a50389) (w 0x183c4bf41c3814a 0xb9e05382e692ff 0x287a082c03b0209 0xe5456d4a1f8c26)) (q (w 0x2b7618c8adc95b7 0x24f2512c3191449 0x6c50c493d807a 0x286e00d8a1a9433) (w 0x3a37dc6fb001d 0x1c0c00746ff8dfe 0x1c0e3898066801f 0x19a388c71100cd)))) (q (q (q (w 0x1c7c04540678e2e 0x22e390808a8e27 0x152a38bc7950a95 0x1e4c2a5471f8f32) (w 0x152e3cb854a8e43 0x1d423a4c7b90e91 0x1ee43b547518f72 0x1c863dc87208ed7)) (q (w 0x1d0a392c7bb0e49 0x1eec3a947438f76 0x1e263dd87888ea7 0x1c2a3c9c7bb0f49) (w 0x1edc393470b8f6e 0x1cbe3db872e8e4f 0x1bea3a2c7b70e89 0x1edc38b46fb8f6e))) (q (q (w 0x1e0e3d887828e2f 0x1c0a37fc7b10dfd 0x1ec438947038f62 0x22e3cf808a8e27) (w 0x19a007c775001d 0x10c01140678eea 0x25e04b80228087 0x8a3bac7bf0045)) (q (w 0x1040114037806e 0x11602280228083 0x8a023c0470045 0x25401140938126) (w 0x1e564048022812b 0x8a3cbc80b0045 0x207c01147999056 0x1e9640980228f3f))))) (q (q (q (q (w 0x8a3d8c8330045 0x205c01147b7901e 0x1eee41180228f73 0x8a3dfc8370045) (w 0x20ec01148099086 0x203e41780229017 0x8a409c83f0045 0x209c01148179036)) (q (w 0x5e00b809e8047 0x27a00cc019013d 0x1f0c04f401b8036 0x13e01c804e813f) (w 0x132025c0390095 0x28c027404d8072 0x12e051804a809f 0x152026c0a30099))) (q (q (w 0xbc0294055805e 0x15e017805680a7 0x1dd23e1c0331611 0x1f0401b4775804a) (w 0x1060178040806f 0x1e5a3cac7c90f29 0x1f2c04f47978f96 0x1e663f58798813f)) (q (w 0x1e923cfc7df0f3d 0x1fcc3d847a58fa6 0x1ede3e787b68f63 0x1eea3dcc7d70f71) (w 0x1fdc3df47bb8fc6 0x1f2e40188088f7f 0x203a3f5c7fb1015 0x1ffc40948098fde)))) (q (q (q (w 0x203e3ed88169017 0x2862011c7e70045 0x184450d48138c22 0x206e0ff8984902f) (w 0x1a0a107c2ad041d 0x1122158c67b0562 0xad4108481f89ae 0x3bc411c349068e)) (q (w 0x20ae1008988904f 0xdaa107c1e1041d 0x114325482f83ce 0xc41a64833808e) (w 0x1cc0b248378066 0x10c02283709077 0xc5441343218642 0x16cc4044827803a))) (q (q (w 0x4641b6483f8f32 0x15b40c785669087 0x286e0b285a89433 0x84202bc0ab00ad) (w 0x2c261a3834d0626 0xc4c36f81e50689 0x2cb6308864083cb 0x19ea597c6150dbd)) (q (w 0x1b7a598c6c10d92 0xd22599c6170626 0x235a59ac0330062 0x2cde45689250dea) (w 0x1efc59cc5ff0c41 0x2cf634386209677 0x2ce44954b3f959e 0x2d0e0d981649683))))))) (q (q (q (q (q (q (w 0x2d045a2c6871255 0x245c2d9890c9683 0x1be630286f8968f 0x2d2602380430af5) (w 0x2d2e29285210891 0xa425a6c64d0c81 0x14845a7c6830562 0x254c33d4b51813a)) (q (w 0xa3c4a9867c96a7 0x239454b892e96ab 0x8f43254b5791a6 0x2d6e0d681cc96b3) (w 0x2d76048808d0bcd 0x2d7e1c4804904ad 0x16a25b0c68711a1 0xdfc43e4b638882))) (q (q (w 0xe244404b658702 0xd1a5b2cb651132 0x1b4a5b3c0f707e2 0x257a256c4ad095e) (w 0x149425d495f851e 0x16cc4874b698a36 0x10fc2bd4b6b9232 0xa0433f4b6d8ada)) (q (w 0x2dbe18283588503 0x2dc644b837b1131 0x2dc41bf8385115d 0x27742de895c96e3) (w 0x1cd449c4b738be6 0x70c0b6859296eb 0x17cc4ed87130e7e 0x5b62a085af0be2)))) (q (q (q (w 0x15525bbc5fd11fd 0x2dee2de8b7988b6 0x2df60e187030e7d 0x2a825bfc3190489) (w 0x2dd40a74b818e5e 0x2e0e17f86da96eb 0x6c00b80190f31 0x2942fb486390c6)) (q (w 0x1c9c3884b858152 0x2e2607f836c970f 0x1b6a37fc6ff0e51 0x1b741b64b8b8bfe) (w 0xffc1fe895c971b 0x24e4344895a971f 0x146429f4b918c46 0x2e561fd835a9727))) (q (q (w 0x1be25cbc5af0aad 0x7441164b998446 0xcca5cdc25704aa 0xdb25cec3d303fa) (w 0x6dc2f34b9f8226 0x250c4cc89e50a52 0x2e8e29885f09743 0x87449d4ba58b62)) (q (w 0x70c2fc493b8442 0x2ea60898578974f 0x29e419b4bab8b06 0x1c8451c4a798c4a) (w 0x21a4418895c975b 0x11ee218847a975f 0x2ec634a80670f55 0x29e42d686d50b25))))) (q (q (q (q (w 0x29e619b80d10ad6 0x189449c84ed12b5 0x17f453b89f11767 0x152437d4bb58402) (w 0x15042d78a56976f 0x2eee2de8ba29773 0x2ef62a1854512b1 0x2efe2d78541146d)) (q (w 0x12242f380990489 0x2f062bd8579091a 0x18925e1cbbf02d9 0xcdc2a9c6d50aa6) (w 0x2e7617f8b9c978b 0x16f44ad4bc7870a 0x1ac43204bc98b82 0xeae1d585929797))) (q (q (w 0x2a225e6c52109b5 0x112c3144bcf8402 0x17fc3538b9097a3 0x29dc3558bb29723) (w 0x192a5d9c2010bfa 0x8641274bd3891a 0x2c5c4a1892297ab 0xb9c4498b5f11ee)) (q (w 0x1c143ac87851756 0x25141fe88d50bde 0x2c5e43a883d0dde 0x12424689b104a5) (w 0xc6418d88931016 0x2f5e4a188f71756 0x2f5c46a8b1d1451 0x24a4491860f0dbe)))) (q (q (q (w 0x2c5c34e8b911766 0xbfc1008bcf07aa 0x2f1c3fe8875107a 0x1754455892d070a) (w 0x95258bc5d90bb6 0x12412a4bd7824a 0x6c00b804497b3 0x115c298849e97b7)) (q (w 0x24e410c895b0c96 0x2d7c02482c304a6 0x38419a449f8d3a 0x19f25eec2ff07aa) (w 0x17da5efc617050a 0x276c2f84495892a 0x1cf42f78bc917c3 0x2e040824be38e76))) (q (q (w 0x15525c0c35b163a 0x155a227c543089e 0x1bec5f2c54501b2 0x24e451c8bc9089e) (w 0x15725f3c5ef1542 0x24e451c8bc908b6 0x10dc36d4be98bde 0x2fae164895c886f)) (q (w 0x2fb616182cd049d 0x284e22c8a130aa9 0x95a5f7c5ff124d 0x9325f8c0a3014e) (w 0x14c40eb804d05ce 0x70c0a885f90766 0x1d6451c87351792 0x17bc49c87070e76)))))) (q (q (q (q (q (w 0x176c2ec8bed17ce 0x2f744cd86ef0de2 0xcdc06f80d9173a 0x70c5b9424d85fe) (w 0x11642ac499b97c6 0x8fc2478bda96e7 0x283e2c28a0e97c7 0x2f6a5f3c47113d9)) (q (w 0x2f8c11f857f0bc6 0x2fd60898a0e97e7 0x2fde18c831b0f95 0xa424dbc0ff136d) (w 0x37c4e04bf983ce 0x41a4e0c2010706 0x151437b4bfb817a 0x1a7c48b4bfd8a86))) (q (q (w 0x30061ca8b9e97ff 0x15fa4c0c6031301 0x19344f24c03890e 0x301e3c48938980b) (w 0x113e51c844f0ded 0x155a604c0dd01aa 0x24e45e48c0917fa 0x28d44574c098bde)) (q (w 0x16142bc80ff0226 0x302e2fe8986946b 0x1bda606c4590941 0x116c2298a3901ae) (w 0x2f245fe85570aaa 0x24e206bc5ef1272 0x2f82227c5ef089e 0x16fc5434be18bb2)))) (q (q (q (w 0x1986330827a981f 0x28e2608c385179d 0x342a54c138d26 0x1ce40a84c158012) (w 0x30660898146982f 0xec40a88bfb12ed 0x1ce4398895b053e 0x17ac389893913aa)) (q (w 0xfec1ff82ff0bb2 0x4095497787fa 0x9ea000c029004e 0x2df42fb465f8cbe) (w 0x17645f089db0b86 0x2df62ea8baa93ab 0xc6c2b3843f0089 0xdb450883710632))) (q (q (w 0x14bc2fb4bfb8226 0x307634f89209837 0x27564ad89d51271 0x1b9454485c30552) (w 0x21241eb8a871646 0x9ea60fc8110fa2 0x1c3c0a883b103f6 0x28e437687390ea2)) (q (w 0xaa406989770e06 0x1b9454483350b86 0xf5c60f8a871646 0x21241fe83ff05fe) (w 0x2fea4bbc8110fa2 0x2a1c2d68bfb8b06 0x307e44c887d0fa6 0x3925d1c5c31745))))) (q (q (q (q (w 0x3fc0964b87970e 0x2242611c8451843 0x1faa612c8d316fa 0x103c56a4c278032) (w 0x2eac5fd85e50bc6 0x2faa56ac8730ff6 0x2a241d686ef0552 0x2a1c37285c305fe)) (q (w 0x2df443e4beb87ae 0x1e92614cb71070e 0x1c0c3cd4c2b8032 0x65c0964c2d8b96) (w 0x2f40a84c2f8342 0x16cc543419b8336 0x2a42619c8a11863 0x2f041904a918b7e))) (q (q (w 0xdc41b683190636 0x1a444ad4bc18226 0x13a45d34c359272 0x2f842f789d50e76) (w 0x157449d8bd6974f 0x13b417386ad0bf2 0x24006868d09d2 0x30244ad87590f66)) (q (w 0x16fc49c85ef0116 0x6c00c87b897af 0x2e9a61bc84f002e 0x1b9c37183d907b6) (w 0x30ee278853e9873 0x1b9261ec3d90dcd 0x31061ec8c3f8d26 0x1f541fe893912b6)))) (q (q (q (w 0x2572621c84d102a 0x17c45f083d909d2 0xff41ff86e70dc6 0x103c61b4c458de2) (w 0x2e561828b94988f 0x128a624c6931035 0x24e2625c9db0a26 0xeb2626c3ff07fa)) (q (w 0x313e1ec86e5053e 0x44c2bc858511ed 0x70c2fc85311126 0x31342f7895b0e76) (w 0xff42ec85db0baa 0x123431a88308e77 0x15fc18c831b0642 0xf4406811306da))) (q (q (w 0xe8c39d803f0f82 0x1cee37583f50baa 0x1cee39d83951125 0x1cec01680290ab9) (w 0x2e741c2892c8e77 0x1114405473b8e76 0x6f40be814d0b56 0xc6418d80fd0282)) (q (w 0x44c2bf816b06da 0x15e42c28057072a 0xf541fa85d50226 0xe145ee40fd81c2) (w 0x5f407e889082fb 0x80412640fd8e76 0x1cee41e824d870a 0x17e25cec58b125a))))))))) (q (q (q (q (q (q (q (q (w 0x3f45eec0a9014a 0x3f45ee8b9c81fb 0x2e760688a5881fb 0x266a07ec0fd1209) (w 0x5f44ce899b907a 0xff41ff8385178e 0x12344d7417d8de2 0xc6c120832117e6)) (q (w 0x44c1b6837115ba 0x2e140be892c8643 0x229207ec0fd120a 0xe54190837100be) (w 0x212c1d183f50dd6 0x44c2bf84710fa6 0x3f44554c518baa 0xec01c812a81fb))) (q (q (w 0x267419b81f71812 0x37c1c182ff178e 0xbfc1ea8a3e98a7 0x27064e08904947f) (w 0x2f846294c559156 0xff41ff892d17ba 0x3f2629c9050de2 0xfec46a40fd98aa)) (q (w 0xf41b0881898ab 0x3154126c24d0076 0x2f742c5892d05fe 0xd6c05a8a5898af) (w 0xe141fd89451702 0x217441289031192 0x17642ed82ff18ae 0x7445fe4c579382)))) (q (q (q (w 0x37c51b8939066e 0x2f945c08b6f163a 0x22645b883fb128a 0x1f4440888a9113e) (w 0x176c2ec8c571092 0x314c0be4c5785fe 0x2d5c44c88c910a2 0xe8c07e8c57152e)) (q (w 0xc6c222804681fb 0x168c1b6857f0632 0x1f0440683950226 0x2f2439d83f5189a) (w 0x162c1c28bc7133a 0x1cee2ec85d50b5a 0xe540a0841f0641 0x147c02b84910226))) (q (q (w 0x15fc5858585088a 0x44c2d185a50af2 0xe8c3fd88731122 0x11c4251885896af) (w 0x15e42bf858518a7 0x1cec05188450226 0x17a42ea85ad16ae 0xfec40c8c4c8e77)) (q (w 0x2f1c4ce8bc9049a 0x24b42ec82ff070a 0x283c629857e849b 0x2dbc07f822310d2) (w 0x21141c283fb06b6 0x934051887110a2 0x17542c582ff0e76 0x9364e089050bd2))))) (q (q (q (q (w 0x1cee1fd8c511131 0xa741648bc91271 0x1bbc164c3b3075e 0x17642ed873b16af) (w 0x1cee40887d11092 0xf4c5e48c4d16ad 0x21f41c380df066a 0x227c2d2814d0e76)) (q (w 0x21243e888111152 0x17542ed85d9049a 0x266a126c5ad05fe 0xe145e3899d170a) (w 0x24b437883fd07fe 0xf5458a473b8b82 0x270439d890487ab 0x3f607e824d1156))) (q (q (w 0x5f2126c5d71221 0x21c40b6417d970a 0xffc0be890f1072 0x270448286f107fa) (w 0x22845e1889e82db 0xff40b688491022 0x3f412686f107fe 0x1c4c3ce85e081fb)) (q (w 0x3f607e891a82db 0xf520bec2011721 0x2e742b5424d85fe 0x128c23d84a487ab) (w 0x176c5d9447b8092 0x2c5c07e473b8bb2 0x266e2c085788f3b 0x3e60c080c501f1)))) (q (q (q (w 0x94a4cec23b06d5 0x270601c803d0402 0x312a58ac2410c95 0x139c2f94b178092) (w 0x160c5e044e78bee 0x2e760d985a896af 0x5f649486a502f9 0x2cb25dacbb51245)) (q (w 0x20cc26b848d1662 0x183c36f831b0632 0x21d441e869d02fa 0xffc5da87fd0ffe) (w 0x20f437686f107fa 0x2a5c46a87fd10ea 0xe1451f8bc70f3a 0x1242504bc19156))) (q (q (w 0x124625849e9787 0xe9453c858111ee 0xbfc3078201179e 0x20f437686f107fe) (w 0x28fc5e387fd10ea 0x1bc41ff817d070a 0x1ff443a883d0dda 0x2ed41c28a3f178e)) (q (w 0x20f437883fd07fe 0x28fc5e387fd10ea 0x3f45e08911070a 0x24a20bec8ab0f3a) (w 0x248c36e8b530d3e 0xc841b685cf0b36 0xfd41d1811317f6 0x1ffc376869d0de2)))))) (q (q (q (q (q (w 0x224c54b88d510ee 0x1bc41fa83a316ae 0x224c54b88d50ffe 0x5f444983951756) (w 0x1e7454b80fd11aa 0x185c36f40fd925a 0x3f448d417d8632 0x2faa1d2c82b01fb)) (q (w 0x1bc44e985db1646 0x1f44424858b12ee 0x3f41d28c331022 0x1bc41fa8c1e874b) (w 0x30a41c3837b06ea 0x127e1d280fd070a 0xe1424f8c0f113d 0x228a1d2c0fd074a))) (q (q (w 0x3f41eb83a51822 0x127e41588a8874b 0x22441ba85ad15a9 0x127c1bb88d30706) (w 0x2a1c1d280fd1152 0x30c4487449f81fa 0xe9407e8919093e 0x240c6078918893f)) (q (w 0x3f607e83a5093e 0x11a21d2cb9d0b45 0x304a24fc43f094e 0x2a1c59186e50b86) (w 0x14c424e479d87ae 0x76e0ed865e8fff 0x24c232fc5810acd 0x1c2c388497781fa)))) (q (q (q (w 0x2b561eb8c1094f3 0x3f44568977125e 0x2d5e279846892ef 0x8743184b9d8882) (w 0x25dc4604bb58c12 0x1bc42ea8a349783 0x2f1e2c28ba8946b 0xdc445d847100bd)) (q (w 0xe5408983210afe 0xfd41fd86eb115e 0x175442787d70746 0xc842088c4680bf) (w 0xc8642787d7072a 0x2d405e82c90aad 0xc141ad8b810a8a 0xc84247857e8593))) (q (q (w 0x2c4445e43218226 0x1b92588c69d0d4a 0x1ed41ec86ad0d1e 0xff41ff8705171e) (w 0x170c45d864d1622 0x213440a8ad1188a 0x31045c74b118faa 0x31142e18b110d52)) (q (w 0x213440a87d515a2 0x94c15082e69623 0x2c4445c4bc984aa 0x31044ea4b119166) (w 0x2c4658886ec979f 0x1bb41ff8b171885 0x2e8c5e78ad11746 0x22e444b8b1115a2))))) (q (q (q (q (w 0xffc42688150faa 0x4643dc4b1187fa 0x121c40b8a450afe 0x15da40bc84f0c9a) (w 0x30225e7c58117ce 0x2f3c45a85bf187a 0x1f5440b88bb176a 0x2f3e44b884d102a)) (q (w 0xa945f5c3d90dc9 0x2ec36d4c0f85ce 0x24ec07f830d0256 0x18bc23884730afe) (w 0x2e6c12a85fd0092 0x2f3c4598049181e 0x267c02f887f0712 0x22dc2f78aa10eb2))) (q (q (w 0x17542eb85d90dd6 0xfec1fe88af1622 0x1f5445c889707fe 0x17e45f884d102a) (w 0xa2c1714b118de2 0x30dc11d82f1081e 0x120c08c811b0f72 0x16042bb857908fe)) (q (w 0x2e9c1c48bd6979f 0x1b9c37183d907b6 0x22f45e788b50b7e 0x205c45d869f0d56) (w 0x213440a87d5112e 0x250c45a48178d3a 0x86c43f88bb1812 0x2c7451a8c4f0446)))) (q (q (q (w 0x22bc5b8830516de 0x22e444b86ef102e 0x22fc42688150faa 0x267c6078b9a902f) (w 0x28d62f78aa10eb2 0x28d416182cd04a9 0x21fa51ac3890092 0xe8c45d8a350642)) (q (w 0xc861a7884d102a 0x128c2f4861f0dc5 0x2d7c12a862d0942 0x30e251ac3890092) (w 0x21fc5d588b50b7e 0x17bc3ac8c0f146a 0x20543ea83210d56 0x17642ed85d5109a))) (q (q (w 0x1bda190c5d7116e 0x12408084a1089a 0xb242c188b4946b 0x15fc2388a3510fe) (w 0x3fc10d89390af2 0xc141ad8b6f163a 0x1bbc19088af16e2 0x176c2ec88171166)) (q (w 0x22fc02f8b110baa 0x20543ea88b9112e 0x2f044bb88c3109a 0x2b445d18a3880bf) (w 0xc8618c899c8593 0x171440bc3db0dcd 0x1cfe39f81c4933b 0xb9a51ac0670f21))))))) (q (q (q (q (q (q (w 0x95c588c253057e 0x2e9e1008bf09737 0x2f061d6865b0ddd 0x2f3e0e9829b04f5) (w 0x8b4604c2e7049d 0x30462a08592981f 0x2a405184a510b1 0x307e22585669827)) (q (w 0x27c2614c6b10c85 0x6c0214c318bba 0x119432f4c338032 0x2d3e36e8b4e9873) (w 0x260a61ec0510971 0xc0c19a498396ce 0xb2c1ae4c4381a6 0x69449c4c4786b6))) (q (q (w 0x184c3df4c518a22 0x6bc08e4c578c22 0x316e1cd89c698b3 0x314262ec3d70669) (w 0x10c423c4c5f92b6 0x317e01f8c5e98c3 0x318e30183010db5 0x2f2a61fc3dd187d)) (q (w 0x7ec4a64bcb8c1e 0x6400b8808929b 0x137c22e4c6590ce 0x31a636b833298cf) (w 0x307c3104c6b8c46 0x75c13c4c6d8bf6 0xabc1e74c6f858a 0x56c2d442af8792)))) (q (q (q (w 0x1cc038869a98e3 0x31ce07a83468d37 0x50263ac2031481 0xc401781c9021e) (w 0x31e629085a898ef 0x253a63dc5bf0dcd 0x271263ec45b08a6 0x30624e2c45901be)) (q (w 0x256260cc031005e 0x90a63fc6010c06 0x320632086470d72 0x320e5de87410409) (w 0x188a642c2f904e1 0xcc6424c878402 0x1adc321402f805e 0x29061008a40990b))) (q (q (w 0x17e2644c19712b9 0x1552645c5330382 0x3012646c6db0c32 0x18742ac4c8f8d62) (w 0x323664686e29923 0x16b42df8aa70045 0x2a9e00a80130022 0x27a649c28d0cf9)) (q (w 0x32242f94c9589aa 0x9437582cf15a2 0x1bb437887c90f82 0x2c743774c8997c2) (w 0x326649c8c978802 0xdec5918c9b92b6 0xc4418b87b90fb6 0xbec3e487c1004a))))) (q (q (q (q (w 0x5400980110fd6 0x1a4464485db17c2 0x2a9c37186e70556 0xdd458e4c9d9006) (w 0xc3c41b86ef0fb6 0x1f5c4ad8b8f1272 0x32743ef83d7133a 0x1a445f08c890bb6)) (q (w 0x1b9c37183d10556 0xbec3e487c1004a 0x202c3f78aa71006 0x20de00a80130022) (w 0xdc264ec6730795 0x169264fc235081e 0xf5c3724c7998f2 0x328e5538a869943))) (q (q (w 0x329611b82ed05c5 0x25ca653c3871459 0x168c41f497387fe 0x5400980110b5a) (w 0x32ae1f283c69953 0x32b62bf85810921 0x32be381876707c1 0x130a658cca30fdd)) (q (w 0xb142f74cb38866 0x274c1ac85c31472 0x267462783ad15ce 0xd2c1ba83d10dce) (w 0xc401280330692 0xc1441b87c90f82 0x200c3ef87db07f6 0xb1465187b8858b)))) (q (q (q (w 0x5400980110fde 0x4c008880b0fbe 0x1c0c3b342c5802a 0x5ec2758ca387c6) (w 0x1f240128a370ab2 0x5341e44cb581be 0x175c378859307ea 0x32e62d6856e996f)) (q (w 0x5400980111015 0xf743488c9a9977 0x1b8c5918ae717c2 0x1f243e080250dce) (w 0x1f6c3f7837b05fa 0x15a23edccbb1006 0x40c1ad4c9b8b02 0x2a9c3f74cbd8806))) (q (q (w 0x53a3edccbb0fb6 0x13ac3714aa7816e 0x33063488a6d197f 0x100c1ad81a30de1) (w 0x1bb428785989987 0x331e35285ee998b 0x1fdc59dc6871675 0x332600a80130022)) (q (w 0x1f6c3eb83e50695 0xb1441b80310066 0x180437d42c58ff6 0x332e14686828fb7) (w 0x19f2666c99f0455 0x14443174ccf85ae 0x334e14683ce99a3 0x192266ac9d31701)))))) (q (q (q (q (q (w 0x16dc2ab4cd7846e 0x16dc3734cd98a82 0x17e4284853299b7 0x141e28385348a13) (w 0x14d618485450db5 0x1b8a66ec4ef0be1 0x9141b94cdf8b5a 0x338e18186da99c3)) (q (w 0x912672c21906e5 0x44c4e64ce785ba 0x1bc2675c39519d3 0x19ea676c1970332) (w 0x1f5a677c5a30a52 0xf4463d4cf18692 0x1f5c1a1880b19e7 0x4c0088033070e))) (q (q (w 0xdd441b8031002a 0x4463d880a99eb 0x33de1e880150026 0x33e61628837173d) (w 0x1fdc11c869f0f61 0x1e6408989cb06de 0x27c37886ef0bae 0x1024207880302ca)) (q (w 0x54009801107ea 0xb1463b883700de 0x1ee41c287d319f2 0xcc41b80310686) (w 0xdd40098011002a 0x1fbc67a87cf19ee 0x2cd641b8b3498ef 0x33d626a86b30cf5)))) (q (q (q (w 0xb123fdcc770ff5 0x1ee41c387cf1832 0x4c3f58375166a 0x1f3c2c18011002a) (w 0xdd459a87b9070e 0x443fd80230fd6 0x17b23fdc0150026 0xc044ac45ed81fe)) (q (w 0x31de3e080250606 0x33de22686010c49 0x33e629682e50da5 0x11c410c849d049e) (w 0x1efc3588bcb0c86 0x1a142fd85ff0fe6 0x4453686251342 0x33ee10080150026))) (q (q (w 0x1f3c67ec5831831 0x190c10c82530092 0x1f8c16286b10c1e 0x102402f87de99ff) (w 0x125c1294d01858a 0x34041b5821913d6 0xb1441b8cff0f62 0x1f8c22c80230496)) (q (w 0x125e00880150026 0x202a680c69f0ddd 0x4424b87f70d0e 0x80419180150026) (w 0x17fc67f87be892f 0x125c4c286230fe6 0x80467d84590046 0x1fec00a80130022))))) (q (q (q (q (w 0xc40198cf10fc6 0xbc3e94497906e 0x1b5c4c34497892e 0x1b9a3e9c20114b2) (w 0xd401883d11972 0x4400980151016 0x1fde67e82c4806b 0xd4678c6d10859)) (q (w 0x1bc1b6811b039a 0xd63fb82c5106e 0x10243ef8cb11015 0xb1459a87b9006a) (w 0x125c00a80130022 0x15042db8554806b 0x4466489cb0f32 0x27c40580150026))) (q (q (w 0x1024207841102ca 0x4c00882c500de 0x1f8c3f38459002a 0x1f7e16f8cce892f) (w 0x125c1b681130b11 0x125e01a82c5106e 0x2b041a180df0f71 0x4401985bf19e6)) (q (w 0x20dc01880150026 0x5400980111016 0x125c60c87b70fde 0x540098011058a) (w 0xd63f180350fce 0xdb224bc1650b49 0x2cd43eb47e38236 0x1f9e65d87fb1056)))) (q (q (q (w 0xb9c16182c10ddd 0x2c8c12787150ebe 0x941008cc1187e 0xf941a147f78f92) (w 0xc641b80310066 0xc43dc87f70fdd 0x1e7c204836b0432 0x5400980110fce)) (q (w 0x32ec3fd82c5106e 0xce3ef82448063 0x4c00880310f49 0x194c0174031802a) (w 0xbe40180350062 0x1a541ef80db0675 0x268427680251766 0x24e43c9869f0402))) (q (q (w 0xc63e487c10d56 0x4c0088c3f1015 0x8841ab4035802a 0xd401886310dde) (w 0xd3c3e487c100be 0x1ee43d28c87058a 0x5400980110bfa 0x32a42ed8c888063)) (q (w 0x14142f184d50062 0xf241468161013e 0x20dc21087ef078e 0x80401a89a109da) (w 0x1efc40183950f6e 0x10242fe8c870d0e 0x1e943fd882b0f3e 0xbc1c687b90726)))))))) (q (q (q (q (q (q (q (w 0xb1400880150026 0x177c37840319976 0x26408d8ce08687 0x1f7e16288370026) (w 0x202c1e8883f0dcd 0x10243ef81670792 0xe4c018805f0f3e 0x540098011071a)) (q (w 0xbc162883700de 0x16ec37340318c56 0x1f7e248857e80df 0x155c15586e11969) (w 0x1b5c36c82ff0c46 0x1e9410083370676 0x4c00880df0726 0xbc3fd82c5002a))) (q (q (w 0x12140b0809e8fcf 0x1eec2cb8b4d0f32 0xa3463b8cf70866 0x28e4358860f029a) (w 0xf7c3df83c9078e 0x102465d86e10d0e 0x188c312879f09da 0x9436b86d905fe)) (q (w 0xc43f988370f92 0xb141c987a50402 0x540098011005e 0x58464a409f87a2) (w 0x19ec25f85970f32 0x1ac4307814d051a 0x1a1c3df83c9078e 0xf4441b86850dc2)))) (q (q (q (w 0x54009882b0f3e 0x33044a747ef8022 0x1fbc31186030c02 0x94415879f0812) (w 0xc43f987c90f82 0xb141c987a50402 0x540098011005e 0x2d7a3e0ccbb0ff6)) (q (w 0x1de422e80491622 0x1fbe4ad87110eb6 0x188c31284ed086a 0x36c06987c10daa) (w 0x1f24012809f066e 0xe4c3d282010fce 0x4401782c50fd6 0x27e3fd80150026))) (q (q (w 0x1efc3e0c60f191d 0x33dc3dd8cbb1486 0x18942768a3918ee 0xccc06d86d70c46) (w 0x1e94100809f0676 0x1fec3e480250726 0xb1401887f3005e 0x4600880150026)) (q (w 0x42009c64f13d1 0xe343eb4011806a 0x46162802f0022 0x5630786bd1925) (w 0xbc00883950f9d 0x37c3e94011858a 0xbe1c98370804b 0xc60fd8301066d))))) (q (q (q (q (w 0xd61c984091651 0x7fc04fc1f9129d 0x8845f68630858b 0x93c152895a8f93) (w 0x27a3e7c93b1272 0x1f3a04fc9851036 0x17f4162809f0f92 0x183c3588644813f)) (q (w 0x116c229894c8c8b 0xecc0eb822a8f9f 0xc3c1c6836e8faf 0x1fce18884168fcf) (w 0xd123fbc37b1501 0x62c0e647fb8422 0x20de15682909007 0x59241fc69d1289))) (q (q (w 0x13cc26c41838306 0x10c023857e89b3 0x16fc589494d8022 0x1b8c59184350b86) (w 0x6141e5494f8db6 0x4403b49e98322 0x636008818c80ef 0x20ca4a9c01112a5)) (q (w 0x4402348338022 0x2a060088b48808f 0x25a022c0110089 0x4402140978022) (w 0x24e00880928087 0x252588c01116a5 0x444af40958022 0x2c4e0088b5492bf)))) (q (q (q (w 0x2f6a594c01117e5 0x445f14b358022 0x2d4e0088bfa9693 0x260a5aac0111865) (w 0x12bc23340118022 0x6c00b87b688cf 0x26c23dbc8470032 0xfec4a283590d3a)) (q (w 0x26c630d8c689307 0x2f6e29a83070df5 0x2f8e016802b0c51 0x192c5f9c64f0485) (w 0xc445a784450c82 0x183c1898833061e 0x6c4074bfb862a 0x30664298019002e))) (q (q (w 0x17cc297817512b9 0x28e2297cba30be2 0xf5c1ee84050ed6 0x1bce34886f29867) (w 0x193c63bc2370c85 0x325663486249913 0x16440ce817116e9 0xb3c4a54b758b32)) (q (w 0x1bc45f085f1033a 0x155422d84591822 0x1b6a654c5d715fe 0x151c5db430b8616) (w 0x3142b88568976f 0x1692658c5a90b46 0x1b6a65ac5e502be 0xc7c4074cbb8c36)))))) (q (q (q (q (q (w 0x175c2ca4cc9863a 0xfb403b4ccf8b66 0xa3c3404ce187d6 0x33f600f80fa99f7) (w 0x33fe1b78ce706d9 0x23144748b9911c5 0x2d5e49b8b569a07 0x5fc10882590859)) (q (w 0xdac1e383c903ce 0x1c4204838d069a 0x9640c0894684b3 0x2b457242598812) (w 0x1b5c19b4ae5815e 0x3d42b54d058c4a 0x342629985f69a0f 0x218a685c3110dbd))) (q (q (w 0x2c1c1214d0d8b4a 0xbfc54288529a1f 0x110c2344a8585fa 0x344e0b185a89a23) (w 0x34560b18acb0b51 0x1b8a68bc44308d9 0x1b46884d198b6e 0x34763c785329a37)) (q (w 0x113a51aca350a65 0x1aac10e8c49032e 0x212c4f886f10be6 0x194c568862f0c66) (w 0x16fc25a84bd08e2 0x1f1c036885f1a2e 0x201c05880ab0142 0x185c3cb80b30bf6)))) (q (q (q (w 0x113e307886b0c2a 0x19bc33a84a70da5 0x31406185a9131a 0x2d7422785670ad6) (w 0x175405880af10ce 0x21ec30a86170f2e 0x31b4519885e889f 0x219c227886f0d0e)) (q (w 0x215c2108ab8889f 0x214c1248a9704ce 0x1e5c2bd8119021a 0x185c30a84910caa) (w 0x7cc369886f0c1e 0x28ac4c386850d0e 0xfd468d856710be 0x24437686f10d3a))) (q (q (w 0x2c405780ab011e 0x216c43d85d50bf6 0x2e3c42b444f889e 0x5ec15384eb078e) (w 0x1b94310862307a2 0x1f1c34286710dc6 0x1b742fd88070142 0x2f5c371466f87ea)) (q (w 0x214c5b285bf0806 0x31241b9885f108e 0x212c12285810b0a 0x28404787c70ca6) (w 0xfd435586dd100e 0x219c56886d30c2e 0x1a7c437866f0ae6 0x1bb434e86f113e2))))) (q (q (q (q (w 0x113c43580b10baa 0x19c6057887310f6 0x19d636e839306d9 0x214c54b8d1510ad) (w 0x15cc33886550cea 0x1e5c33786d316ba 0xfd443786170c2a 0x1bc44f8869d0d3e)) (q (w 0x2c4057886b0dda 0x21ec22785d50dba 0x19c634386228cdf 0x183c55cc86f0dd2) (w 0x113e2fd844f0cde 0x1692337c5fb1571 0x217c431856f018a 0x256451c85c90b76))) (q (q (w 0x99c10c86330862 0x7ec22584eb1096 0x188c3108a770406 0x2343e380910dc6) (w 0x2bc05580a1011e 0x2cc22785fb100e 0x21ac30a86170f2e 0x4642bf4ab98c1e)) (q (w 0x194c124849116bb 0x23c048827104ce 0x2f5e3cb80af0156 0x1d44180827d03b9) (w 0x1f1c3888a390df6 0xcea68ac8070142 0x1bea386c3df0e1a 0x1c444038d15043a)))) (q (q (q (w 0xdba68ac7c70142 0x88c2b788530186 0x10c4229863310be 0x1f24225870d1a2a) (w 0xe1441582010c4a 0x1a4c5eb884b048a 0x30dc10a8ab90d22 0x23c046806b0122)) (q (w 0x195c22786dd0bf6 0x185430b87970166 0x2ae6439860f10d6 0x3440628cd91a19) (w 0x244413882310be 0x113c36e808f011a 0x217c66c886297af 0x34406280ef0b4a))) (q (q (w 0x113c047808d0122 0x12dc52986d29a1b 0x217c4c3885b0ca6 0x1894342844b0ade) (w 0x34341a481f30c46 0x2bc0558ab917ae 0x1e5c36e85fb0162 0x183c43586150c2e)) (q (w 0x844210834a9573 0x2ae436e806b0732 0x185430b87971a1a 0x1b4a5ebc66f0843) (w 0x1a14100884b1476 0x34443108625095e 0x2bc055806d0896 0x183c43585fb0162))))))) (q (q (q (q (q (w 0x183c6564a3b8cde 0x113c2b780c30c2a 0x85451d86150f2e 0x30dc035866f0c2e) (w 0x244047808d17ae 0x32b634886e29477 0x34362c2810d0fbd 0x25ac42b82ff18b9)) (q (w 0x211c06f8cd910c6 0x30dc51d885f1a1a 0x1e5c55c837517ae 0x19bc30786170c2a) (w 0x113c047808d0122 0x28ee39380e28cdf 0x1e5c547c617151d 0x50c0868577088e))) (q (q (w 0x15ac42f85bf0156 0x113c056866f10ce 0x213c210886e8287 0x15043718a370d0e) (w 0x1e5c06485a510c6 0x23c0468091151e 0x219c2b5885f0b7e 0x111c2bc8143108e)) (q (w 0x50e227866f0aee 0x169443784211615 0x150437188630d0e 0x1534047808d0122) (w 0x50c22788670b7e 0x16fc0a180d10aae 0x30c2bc442190ce 0x1a1c43786170f2e)))) (q (q (q (w 0x112c0a185fb0c42 0x217c2b3844f0886 0xf320a1c66f0842 0x25e40a1442182c6) (w 0xe64133414390ee 0x111e2238490889f 0x2e5a337c1bf0be5 0x37c4f94a8f8a82)) (q (w 0x168a4f9c387145a 0x292436f4a2d89ae 0x2ae61c98ae09493 0x280a585c4010ddd) (w 0x2dfc1b84bd787ea 0x11542aa4b7f86da 0x172437344558b8e 0x34362048ae498bb))) (q (q (w 0x34419a80f5109d 0x346e2228490909f 0x1ac3cb81630521 0xa3c0b2406b811e) (w 0x234034806b003a 0x9bc0ef821480d7 0x77c108479784e2 0x34862d98a2e9a3f)) (q (w 0x188c1e881f30689 0x1a1c2ff8a431a47 0x349e26b806a9a4b 0x17e260dc5d91835) (w 0x1692694c4ef09d2 0x17542eb88631a4e 0x219c047808d0122 0x2ad655a85549a57))))) (q (q (q (q (w 0x1fca696c5fd0c41 0x1fce047808d061e 0x26746278b1d1869 0x201c05087c70dc6) (w 0xfec18288670b7e 0xdd452f842c986b 0x2a5c20b85d9186a 0x23c046834f128a)) (q (w 0x25cc2df80af015a 0x2cc261ac86710ae 0x3114369867d1a56 0x28bc4ce868510de) (w 0x2bc05087c70dc6 0x219c0a188070162 0x1a7454586ee8163 0x30d4429838d0162))) (q (q (w 0x16fc05780ad10ae 0x15342e9887710ce 0x3432058c06d00d2 0x19f44374a8b871a) (w 0x50c3718a2f0d0a 0x175c43185a50786 0x1bbc378869d0baa 0x23c046809107ea)) (q (w 0x349c4314c3590ce 0x23404884bf199e 0x313e0a68867011e 0x1a743588a7110d5) (w 0x251c627867b14e3 0x28bc342886f078e 0x30d4391884b0dc6 0xf941888a8b10a6)))) (q (q (q (w 0x174c0a180ad0162 0x16fc03680690a9a 0x218a036c86710ee 0x175c0778c35092e) (w 0x1bc41a389790baa 0x24421683f50fe6 0x2b4047808d00d2 0x217c43b8867015e)) (q (w 0x2c742f740b180da 0x26744a283051472 0x2b9c40380a10f8e 0x313c33d449790ce) (w 0x251c5388311078e 0x212c429849710ae 0xdd420d8399071a 0xf444378be10162))) (w 0x28bc34286910d26 0x219c0a186e30dce 0xb190ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3758301189),(7,15089733908562725355524),(8,64382827017342573841105040),(9,1071983720075288745),(10,1062978720179380399),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,954869784503271508),(18,3136275286093304504345),(23,855784545857093782),(24,30789882634260),(25,71335294362929935181734050),(26,127006143865001),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,145138219417609),(38,145140366901257),(39,145140367032329),(41,92369178460297),(42,109961364504713),(43,13423149193),(47,12080971835),(51,15089778950057228369924),(53,8670956109625988178065),(54,99515534139477),(55,68725584134173),(59,112161730035856),(69,14942214005766452543494),(73,106663500832914),(74,106664373272722),(75,113812473921682),(79,1148594558451811162241908863297452767048679428),(88,99515534139484),(101,819753549076562071),(107,16118613646840965749856204609550336004),(113,10182836931263069331474),(114,10182981046451145187346),(115,10182981059645553156114),(124,98966449619093),(125,954848893111279762),(126,810740300426731573),(130,1252017190694215698),(131,1252030385236402194),(142,819742003801809042),(161,1859729),(182,237713202851774099552966148102),(190,15772082339),(193,851282594758877330),(198,64079857656643871470452882),(205,1270064574820999191),(225,1297054836638056472),(226,1297089471455674396),(230,88521290514584),(237,10994750414719189090347),(242,103366442524835),(258,10773132750418941878306),(263,98967523492005),(264,94569275629730),(265,98967322140834),(266,98967590576290),(267,98967590600869),(276,10846928735012546469922),(277,10847144907794660253730),(278,10847144912193109418018),(289,819750800968704162),(290,1035923583082487970),(291,1035927981128999074),(292,1035927981531652258),(294,418867204697006109),(300,6936818045462571794589),(320,8781713157803979694253),(343,855786745484386458),(344,1071985919098699949),(354,1541626550355567458638367574507524),(356,960679252996409779283183140868),(371,167129056133164),(389,53881573171235),(400,855785096552505507),(417,69825095778335),(427,193137688850243785514731831302),(466,120960977551519),(469,28413151371725998458888243),(482,71335294326897291684176051),(490,66498890031541957647810601),(528,8080520683831013228691),(533,116560783286356),(539,45084607799346),(547,1035952722691031239),(551,6678514081137148854408),(554,562996688169050185),(558,11953868503918762827842),(563,8597178153177540239554),(564,112163609419970),(565,116561655931074),(566,116561924366530),(567,116561924391109),(572,1468216364308684866),(573,98531217794714170529488921),(584,1035941177416278210),(586,3579091728801565548576),(591,128106796474565),(598,8781713147908308115632),(620,981897982089142466),(621,128656686538949),(627,53332622811168),(643,1513262256791060551),(644,101553347943871697564270624),(663,1393928620086824383383787193400215114419847172),(665,1513254010252525640),(666,53881774465043),(671,114912791199944),(677,14757800629119163580434),(681,46734814511125),(758,828762948695810071),(759,14351918195407746891782),(802,1058473471284658342),(815,120960574890180),(816,90069069184355891866329122),(821,817073675336435017756311044138),(823,436900847075713049),(824,68726658187300),(826,1022421581300048022),(845,15906717853),(884,128657424261157),(889,68726054035529),(890,56629546901545),(891,14499438098204019703812),(892,69826169856038),(893,14647012050793696116740),(894,279253966913970198),(895,10219793473103403728900),(896,828759099197349949),(897,14794631044877875544068),(898,15089787958356128956422),(901,3252489),(902,562980743303954461),(903,172884213834883293242057598706275743481860),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,14647120164676906270738),(908,8670825501939333480621),(909,8744815157811736830106),(910,122060286779415),(911,15052948534298516406290),(912,14351972259497553444882),(913,855787295441494176),(914,3219733),(915,3252501),(917,1071985919501590726),(919,3252503),(921,3186971),(922,3219739),(925,1416248422593385540852269279136796977997594628),(927,1801492629721169948),(929,3219749),(930,3252517),(932,3186983),(934,6826056495327844024342),(936,3186987),(937,3219755),(949,3187007),(952,128651249950725),(954,106663500726277),(956,3252549),(958,3187015),(960,495452590436933699),(961,3285319),(963,3187019),(964,3219787),(969,3219821),(970,106663500726289),(971,70124486750212318741995656),(972,981891382267494490),(974,117270416625519060339261444),(975,873800593164091450),(978,873790697559441448),(982,3187055),(984,1035934577795940454),(987,927837191354384408),(988,873797294629208116),(989,900826588974825544),(991,1053948976305422442),(992,15772475593),(993,12080996517),(996,3800470662737129971748),(997,106663500726398),(999,1724175668055445663579429754945540),(1001,3136275286093304504340),(1003,5963280981982132467249294055104538),(1005,14647160669581399343108),(1007,8486502186286791016598),(1009,855785096552530079),(1011,100617462005910),(1013,106663500726392),(1015,11053542867070597079293945264961039053737513058308),(1019,544968543952085028),(1021,56826302738956096959217826),(1023,436891499952128068),(1025,121506840690840),(1028,106663500726368),(1029,106663500726396),(1031,873798394140835894),(1033,1044962120230682792),(1035,68725651234845),(1037,59380540481577),(1039,8670987648569087393987),(1041,6789217068525479542932),(1043,959367887847751827),(1045,562982392772861993),(1047,7010591510958326505635),(1049,8781690634857503539346),(1051,837765199679496354),(1053,923340188796805266),(1055,131400162828343),(1057,855785096552530067),(1063,64380945269281621774106674),(1073,981897980142665818),(1177,972894630655205529),(1178,8560329690579088072873),(1179,1071986469458452675),(1180,14462598659850004201478),(1181,17115392637100354808231985657279463428),(1182,2089281327771555914135819929124868),(1183,8338914723447854104771),(1184,116561655103557),(1185,127008492921033),(1186,69826370822199),(1187,104466155479194),(1188,1035881796807999526),(1189,200569863221943473470368251910),(1190,122058811130002),(1191,170159130026328651384667212895127003594756),(1192,115708633757849303062952939926953771712516),(1193,130307899752592),(1194,1071983720075485350),(1195,1062978719374139562),(1196,14351864145614343290884),(1197,14499483139698522718212),(1198,1582216129875072045039775274549252),(1199,589330491430527478378198753424),(1200,752131927787847702),(1201,15772475570),(1202,3800308533151081578537),(1203,8781650092566125297735),(1204,846779546229530778),(1205,999920078253678739),(1206,671067134360961060),(1207,81919790981202),(1208,1017924579749290053),(1209,69825498406943),(1210,60480320782378),(1211,98967321272373),(1212,1810577),(1213,1076469725167599760),(1214,68726859587658),(1215,129208120066218),(1216,1769969080590188548),(1217,571996609764136556332776349746),(1218,7248601124),(1219,53881774612516),(1220,562982392772861988),(1221,5302198277),(1222,117111478861974),(1223,6107602949),(1224,3252551),(1225,30789547139077),(1226,1044962122311213222),(1227,5570592804),(1228,127007888842902),(1229,122060086517910),(1230,68725986779165),(1231,3252519),(1232,6912770084),(1233,843781),(1234,495452590436900937),(1235,1884165),(1236,68725987041340),(1237,824258248953872534),(1238,1044936279962468488),(1239,120409812099222),(1240,490946789235949621),(1241,98959805005829),(1242,104465887043734),(1243,14496292887),(1244,69825498669118),(1245,252231819259576340),(1246,8781713155605359100073),(1247,14966317118),(1248,30789882683399),(1249,14227824645),(1250,4612122914325386403865),(1251,102816686710948),(1252,990910679573176515),(1253,129207314800794),(1254,102816686727318),(1255,96114288555730745097109534),(1256,855787295844245658),(1257,8523472958),(1258,1416267477408586064645015188729272055726391300),(1259,4464359781411080798216),(1260,14966317166),(1261,8523489359),(1262,69825498570784),(1263,927846537807249552),(1264,1040432131384615062),(1265,69825901084719),(1266,1071984270166999241),(1267,68725986992133),(1268,995399983804268701),(1269,6912786470),(1270,7382818886),(1271,69826169856070),(1272,69825901346895),(1273,4464494909193460293657),(1274,999919527357014163),(1275,71939794188723605458084010),(1276,4611965274043435073562),(1277,129208119943349),(1278,16040058974),(1279,127558852821199),(1280,999917878425231510),(1281,16040058942),(1282,6789226075724801400982),(1283,6936804533563976638627),(1284,70124486727690471777525896),(1285,118761148981398),(1286,8560118007651766665352),(1287,127007083143318),(1288,117111277166742),(1289,50583239729188),(1290,2693476858882863341588),(1291,121510263562434),(1292,118761551593629),(1293,66499000662538279307149458),(1294,855784546461098150),(1295,127558852403363),(1296,70126220762173494508462216),(1297,8560329682332281020552),(1298,6752323574330410852500),(1299,14228742341),(1300,274854729019061305799199555590),(1301,59380205264969),(1302,1058467972988494019),(1303,8389484636),(1304,15168135351),(1305,68726725288021),(1306,200569863221943472370722406404),(1307,414377900465627161),(1308,14315015698961427202052),(1309,14646948997100780822546),(1310,9731678315),(1311,265743167897444377),(1312,59380808982569),(1313,8389484604),(1314,1044962120432017571),(1315,7181344845),(1316,124257834541201),(1317,1724210337328127398455371941068804),(1318,8781690634857772146851),(1319,436900846270406681),(1320,12818833502),(1321,131404995027042),(1322,11946729635),(1323,50583239802953),(1324,252230719546662932),(1325,56629412667433),(1326,270246767524913172),(1327,12684599388),(1328,8560311681679344820360),(1329,60480052191267),(1330,7969952786285869867061),(1331,1071986469458731210),(1332,972878135564640392),(1333,118759537975441),(1334,59378191736873),(1335,495452590436704297),(1336,1076489513289048105),(1337,3136198723250170396697),(1338,15905603652),(1339,59380540547113),(1340,9777116656828877504516),(1341,117111277412505),(1342,7859159751647963676819),(1343,855787295844262058),(1344,118760276246674),(1345,91816133935174),(1346,105013091672115),(1347,68725651234869),(1348,270248416993779748),(1350,15905824860),(1351,53332421550100),(1352,981901275388715101),(1353,860270545714208818),(1354,860218318844739606),(1355,69825297080375),(1356,69826169856094),(1357,15168102581),(1358,193132549993065123368197554182),(1359,1040442024572985453),(1360,14610172612439680614406),(1361,50583642480713),(1362,15168086163),(1363,10404224882845128286229),(1364,860288696045682852),(1365,2693476858883266084889),(1366,8781695141208057520291),(1367,1044962116874772589),(1368,6912884786),(1369,8228103644170304241823),(1370,59379802611780),(1371,7010609527555859259557),(1372,1040435979809603753),(1373,12818833518),(1374,46734613487686),(1375,7010609521507941220505),(1376,50583239729172),(1377,1062978719843696751),(1378,855784546461098023),(1379,837767947586076827),(1380,65289410679062857581273236),(1381,71032767638504118662086810),(1382,7859159753297432559763),(1383,15705358435),(1384,68725987065885),(1385,122059079803039),(1386,563016477834649641),(1387,102266795630643),(1388,59380540809289),(1389,100617260621977),(1390,1040435979809480854),(1391,571990141984759834),(1392,8523251547150365376681),(1393,97926976263849039387459588),(1394,855786745887105169),(1395,69825498374175),(1396,7382818854),(1397,121502545199136),(1398,8670987641972017627331),(1399,122060287893699),(1400,8707921672962852905130),(1401,10805797016),(1402,122060287844547),(1403,131404928303231),(1404,14497136735),(1405,855787295844245674),(1406,8670825501939333480611),(1407,69826371133531),(1408,572015983461146715),(1409,68726725288027),(1410,579413369298807706251911594146),(1411,855787295844130979),(1412,6936804533563573993620),(1413,69826370789423),(1414,671069333585567794),(1415,851262246947823666),(1416,8781708649256549843088),(1417,71939757254701410447229072),(1418,8781690634857772146863),(1419,4685972937716472815641),(1420,562980743304069149),(1421,4611938249146934468633),(1422,499930348655099951),(1423,71939757236704607144108230),(1424,68725651185693),(1425,68725986730013),(1426,752135226389880882),(1427,65289410679062857581273238),(1428,571994493590761637083394261136),(1429,88517196349520),(1430,1071984270166769859),(1431,15772180658),(1432,129208254480586),(1433,15772065955),(1434,7600842276523591581840),(1435,1035927981128663110),(1436,7248633924),(1437,70729318513819818398670916),(1438,68726658187332),(1439,1053968765031374916),(1440,128651317190724),(1441,1004404981955256466),(1442,128651317190765),(1443,1053962167961600093),(1444,69822808711140571769716880),(1445,1017936125225369795),(1446,1071983720075436230),(1447,71939757146614470708412578),(1448,71939757254721204609564834),(1449,8117526763618786795673),(1450,7600842271575050961040),(1451,8781713157804047007941),(1452,8781690634857772081315),(1453,122606352302232),(1454,122059079737491),(1455,4464440855001540362265),(1456,1053942376752324662),(1457,990912327766794394),(1458,819747501359702073),(1459,959367887847833757),(1460,8560293671679284551816),(1461,119855157018717),(1462,972894630587842708),(1463,279255616248537126),(1464,819754099503210553),(1465,46734747705364),(1466,127961291594075644193300841144209903845382),(1467,126458065084500),(1468,50583239802957),(1469,53332018872397),(1470,117110270533727),(1471,69520245219352135603650710),(1472,151098332143503642042877495923767377002502),(1473,53881573171253),(1474,6510329873),(1475,1703910586891928834940339568640004),(1476,855785096552529943),(1477,7181320242),(1478,1022421581367271574),(1479,21103076649220553042591711637287256068),(1480,172881887604689214683500412041150859362308),(1481,114912656949447),(1482,571989592027619350),(1483,436899197338927124),(1484,572015983460802601),(1485,11215872622586547699720),(1486,13624737989),(1487,855785096552530073),(1488,8560329705974599950537),(1489,563003286044123209),(1490,436900847008981065),(1491,30789882683409),(1492,122060287697049),(1493,122060086370457),(1494,14955518880508028857597636092471934980),(1495,4665206772184756009858194104090628),(1496,307042076882410848209233641476),(1497,1416248422593000071080116403602661934895251460),(1498,60480052076579),(1499,14647124667723489001476),(1500,53332421550153),(1501,436900846606327881),(1502,14351949740946371952644),(1503,436899197338689561),(1504,38387416644891793995292722),(1505,328801260268757017),(1506,3136320322089578283044),(1507,122059281064089),(1508,11215872623686059343880),(1509,129208187412678),(1510,128657827389637),(1511,1342130966160039973),(1512,13221330980),(1513,1071983720075387046),(1514,752131927318011940),(1515,16040583295),(1516,2693476862731758125081),(1517,982954013011416257030707527684),(1518,6510313489),(1519,1071986469458256035),(1520,69825498677327),(1521,884741),(1522,50583239565331),(1523,13355565159),(1524,132043682994921191422674445203847115751428),(1525,68726724976685),(1526,499930348118155300),(1527,15704457315),(1528,30789077336081),(1529,8597223169929810075810),(1530,127007083389081),(1531,106664910282878),(1532,837765199746654375),(1533,8781708652003919814830),(1534,14499523693536048365572),(1535,1053912139242987616),(1536,104465887019161),(1537,127008492822678),(1538,130857387704521),(1539,12212095882857438904326),(1540,91880428533237847614079012),(1541,56630553681956),(1542,46734143701000),(1543,50516627120806971729597039405896597538),(1544,423388948615307290),(1545,13422329873),(1546,1801489334609272867),(1547,14757800599428658323474),(1548,927841590474686518),(1549,572010484292198432),(1550,1035897741337550955),(1551,120960776314949),(1552,680074332206211080),(1553,5608490272739909836808),(1554,959332697703366680),(1555,62266837830567208183529592),(1556,1058473471284887718),(1557,510089935508051612032952303656),(1558,1947341606001797778061369811271684),(1559,283757564930498568),(1560,69825901322319),(1561,170153812404372038469782069836555776819204),(1563,927840490963058740),(1564,120960574922953),(1565,114912791191752),(1566,70125667436420724566597785),(1567,8389042221),(1568,8389091373),(1569,270246767524782099),(1570,21104029974474776713742284939205853188),(1571,252231819058339862),(1572,68726389317673),(1573,572018180873592840),(1574,118479416146543790858043398),(1576,118478235523397875182731270),(1577,900829332249911304),(1578,819724959491809339),(1579,1053969321632612458),(1580,819740354534367378),(1581,102816485245081),(1582,68725181480989),(1583,1927017100693637863179502787624964),(1584,1468216364308684869),(1585,5503361059),(1586,927848187544453216),(1587,11953868503369007013954),(1588,445889352217042980),(1589,486421748863377444),(1590,1022438076189417580),(1591,1342104577746755623),(1592,990912328102273181),(1593,7859159753297432559769),(1594,59380808982573),(1595,8781695141208057569449),(1596,120960977592474),(1597,68725986992188),(1598,1724175665335251888982071854546948),(1599,1751954682080706564),(1600,70126220951332925597876386),(1601,1724210330074572507794143667339268),(1602,1044962122311262374),(1603,59380205002793),(1604,1071983720075223209),(1605,831925026245453431609464430617),(1606,563000536661114930),(1607,129208120262857),(1608,445903097857089556),(1609,8781713157805590405295),(1610,306277763768557604),(1611,571987942693027887),(1612,7951019024977553058324140567691270),(1613,990909029500354708),(1614,71637525696216612669448346),(1615,828762948495548566),(1616,68726724976693),(1617,307032101584110996091390001156),(1618,8781690615065019236521),(1619,4464494904794943995929),(1620,314466089824223028445259628550),(1621,855786745685754026),(1622,8389361741),(1623,188185324230183448801647394820),(1624,66499000712086674053038227),(1625,12175256455500821782597),(1626,120960977199251),(1627,465521978620982868001753358418),(1628,117111142907997),(1629,59928887050277),(1630,4685725226541284319257),(1631,68726725124165),(1632,68724644552745),(1633,571987942693027871),(1634,4685896383120481574938),(1635,963155738054457713162245505030),(1636,873801144262352950),(1637,8781708649256550097071),(1638,14647174186978827886626),(1640,495452590437032015),(1641,8670825501388973662362),(1642,172881886691926316482509199003524198957062),(1643,8781695141206178521257),(1644,68725584338964),(1645,68725584339004),(1646,490945692006219853),(1647,14832083052),(1648,918838240383246480),(1649,53881573122067),(1650,855784546460942375),(1651,1035932928931324066),(1652,102816686727321),(1653,12550856857),(1654,8523096095),(1655,71335294344912241560248522),(1656,1049443179399938208),(1657,103912238227541),(1658,1062978719844098255),(1659,4899495972),(1660,1071986469256175665),(1661,8707921672961711890595),(1662,954870333856481429),(1663,69520023853916902279889046),(1664,69826169856062),(1665,8633913996089231884329),(1666,306275564543836180),(1667,990910679572979865),(1668,101553347939360401355505696),(1669,15168135349),(1671,57430913249739798144680103),(1672,124808261599429),(1673,990912328102273171),(1674,108511565152415330920439503667247054988554546639503378),(1675,124808798503109),(1676,68726725238869),(1677,1035941177617612999),(1678,1765455589385273416),(1679,94569275646117),(1680,68726658179163),(1681,6789217068521452486717),(1682,828761849184886891),(1684,59929893904416),(1686,7248601156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456790,get4 s2456790 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456790 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c0a184d71491 0x23c04880b10b66 0x106e4338877011a 0x1ac00f8d0b02c9) (w 0x1a420d86830b52 0x16cc43185ad0286 0x23c04888770162 0x2b92034c867011a)) (q (w 0x212c1fa88570732 0x1a7453886ef128a 0x1ba460f406980d2 0x2c42d686230c42) (w 0x1a1c2ff806d10be 0x1a6034887710de 0x50c0348a9b10a5 0x213c380835a80d3))) (q (q (w 0x2ac0a4814b01fe 0x212a035c0af015a 0xbf4035839f07aa 0x25e45348a6510a6) (w 0x30dc43980ad0156 0x244047808d00d2 0x10b4549814080d7 0x1fdc19b83d101a2)) (q (w 0xbf405780ad0156 0x1ae2c1806a80db 0x2a1417e8c0110a5 0x16fc43b40b185f6) (w 0x34442d84590aba 0x29ac08981410b0a 0x219c05680ab072a 0x2c3c0a043d590be)))) (q (q (q (w 0xd741fa80ff085a 0x212c133821906b2 0x2ac03681f30402 0xdec05880af015a) (w 0x23c0468069186e 0x24e2036c8730122 0x4140e18c4713ba 0x1b6c4c0872d0e7a)) (q (w 0xcdc07080d90aa6 0x1b41cf884b0402 0xf54429837b15ce 0x219c40380a10f8e) (w 0x2c442f811f10e6 0x2340348c3700d6 0x10b2035c091011e 0x2bc05683930812))) (q (q (w 0xbf465e8c9880db 0x1b44ad88530163 0x1b9437183d10b86 0xe1c40380a10f8e) (w 0x2c21eac8671646 0x2c61c388070142 0x1aac37782cb15d1 0x18cc0fd82288837)) (q (w 0x30bc24d84990c4a 0x17dc3788533092f 0x106c49c81bf0bb6 0x2b841e8886b1362) (w 0xe4c204831700da 0x1e443a780b110a6 0x1a44033871512b6 0x201c05087c707aa))))) (q (q (q (q (w 0x21dc61f8b230496 0x219c0358847070e 0x23c0468069186e 0x1d32036c8730122) (w 0x216c10c8c4b0246 0xf444f2842d0c86 0x193c2028aaf0dca 0x21ac34e87150ee6)) (q (w 0x27c437683f50b86 0x17644e989dd17c2 0x30fc03680870112 0x1f1c42b88771646) (w 0x50c05780ad0142 0x30dc035884710ce 0x244047808d00d2 0x2b63278a2280db))) (q (q (w 0x27c454b886b10a6 0x219c05780ab0bb2 0x2bc05580ac8163 0x267c0cd87d68157) (w 0x2c7449c8aa10e6a 0x25141ad8b6f0bae 0x2ac42983fb152e 0x92c40380a110d6)) (q (w 0xe1c51f897305fe 0x23c0468069186e 0x2c403588470122 0x2ae433887300da) (w 0x21dc3ce841b0bdd 0x1b44b980b10156 0x219c40380a10f8e 0x23c0468069186e)))) (q (q (q (w 0x28f468a406d8122 0xcdc15580db01a6 0x25dc36c84350666 0x211c1c385fd0f92) (w 0x21cc4d084ed00d6 0x1b44258a770402 0x23c0468069186e 0x176c2fb40ab8122)) (q (w 0x1aa45d98533037e 0x1e442188cf70c5e 0x28e4033830312b2 0x2c8c61f8c630db6) (w 0x219c40380a10f8e 0x13b42fe806b108e 0x212c53b82011342 0x2340348c3700da))) (q (q (w 0x21dc0558091011e 0x1b6c06987da8157 0x318c1008807066e 0x1b44258cc10e22) (w 0xe1c43b8c3f1646 0x30dc433806b108e 0x244047808d00d2 0x2b63e380a110e6)) (q (w 0x1bec67b8a9f10b5 0x2b436b8303190e 0x30fc6608c630e22 0x2843e388771646) (w 0x212c1008867100e 0x2340348c3700da 0x2ac4358091011e 0x10d406d87ee8157)))))) (q (q (q (q (q (w 0xcdc53982ab09da 0x1b6464386250666 0x212c10080ab0daa 0x1ac423838700da) (w 0x30dc43980a10f8e 0x244047808d00d2 0x180c0e8862280d3 0x1b617e835c80d7)) (q (w 0xdaa046c02108d9 0xa3c33e408f8462 0x1574068834c8123 0x842050c45903e6) (w 0x1a443d40ab83c2 0xa9c151824e80d3 0x2be1cc8344815b 0xdba058c5d913e1))) (q (q (w 0x36e18781130722 0x48e2eb85b30be1 0x2dba0a1c0d10ab9 0x6459a435b87f6) (w 0x126e03489de87ab 0x1ba645482391241 0x5c00d80191065 0x6c3d8470180d2)) (q (w 0x1d360348019002e 0x31623cec60f18ad 0x78441b47c78192 0x1f6e28f8d1a8faf) (w 0x76a3f7c2d717f1 0x10cc63341db853e 0x1fce1c98c9e853f 0x2d62403c61719f5)))) (q (q (q (w 0xfc62848378c26 0x212e35c8c88908f 0x2eba427c52916a1 0x29454e48538fe2) (w 0x216e01e893a90af 0xb123e7c02b0f9d 0x92c02f42c58056 0x219e1ef8c3290bf)) (q (w 0x1da435c6d717b5 0x210a437c0690302 0x1a2c63a48438636 0x21de32b8b3e90e7) (w 0x217a07ec32301f9 0xc144c1485f8646 0xf5603483d490f7 0x144137493b85be))) (q (q (w 0x25e6028827092ef 0x11b24bdc1b512f5 0x260e25c84bb09f2 0x6400d80171015) (w 0x8d41b549df80d2 0x61427e85d29447 0x28f651385ab0b46 0x25462a181fb12a1)) (q (w 0x2a4447e85b71211 0x1a400b8b549493 0x29ae064816494cb 0x226a538c0710ba5) (w 0xc144574a858402 0x17fc59e4a8b9162 0xb3c2878a289523 0x2a4e37886ed0b22))))) (q (q (q (q (w 0x2a7651c875104f1 0x25f254fc5bf145d 0x8cc1364aaf897e 0x2c3e3428ad895cb) (w 0x22c259ac2351439 0xc141b04b3d80be 0x145c61d4b3f87f6 0x2d560da80ce96a3)) (q (w 0x2a9a08bc1170125 0x2a9e2cb8591033e 0x2d6611182250409 0x25da5d7c381115d) (w 0x1a7c45e49778ca6 0x282e0898a0a97b7 0xf325fcc4830aed 0x177c2e54c1f82b6))) (q (q (w 0x256c3cd89390bb6 0x1bcc0bd82a70e06 0x1a1c51786a70c46 0x12822e5c5ff1486) (w 0x6bc535479b8096 0x16bc2a08ca894d7 0xc7c18e87b89867 0x26563288994986b)) (q (w 0x30ee01084d30525 0xa42627c18f068d 0x315e30b8c5185b2 0x19fa392c7250e59) (w 0x1e7a62bc67b18ae 0x1a400c80170036 0x19ec16d829098b3 0x17342d44c678d02)))) (q (q (q (w 0x3226100862498eb 0x472559c1b91565 0x25ec321411d8186 0x25ee034836f0c8e) (w 0x30ae034801b1855 0x2c26078839b1611 0xae615c82b70699 0x15ba64cc06919c1)) (q (w 0x309a64fc4ff0a02 0x852613c0690036 0x17fc3384ca9856a 0x333e2c1856c8ce3) (w 0x1a42e785cd00ed 0x64023864899c3 0x1a41ea80170036 0x1adc242864899f7))) (q (q (w 0xaac1994d0d8c9a 0x24f268ac203130a 0x32ba68dc5430a8a 0x1a403b4d278556) (w 0x156034805480ef 0x254a029c06900a5 0x1a400d495380d2 0x5e03480168037)) (q (w 0x2c4200cc0690031 0x1a44af4b1180d2 0x2c4e0348b1292bf 0x2d22594c0691651) (w 0x1a40084b4980d2 0xb6c3598c2a8023 0x1e92034c67b0d02 0x1a603486150c2e))))))) (q (q (q (q (q (q (w 0x34ae35986b5002d 0xf1a628c3c318a1 0x274c5144d2f8506 0xf9c03b4d318dde) (w 0xa2c00c4d3387d2 0x34d610483448517 0x56c69bc4cf00ed 0x1da69cc5a50b46)) (q (w 0xaea69dc3f107de 0xdba69ec6d10d92 0x3c41a34d3f8472 0x350e1ca89cc9a83) (w 0xa42663c6a7198d 0x351633f867b03de 0x351e18a83130f95 0x3c46a4c2110699))) (q (q (w 0x2aae1c48aaa9a97 0x35361c480490255 0x63407d80710421 0x184c3088042831b) (w 0x128428384a49a9f 0x9045a4857e8a0f 0x1c0431b857e9aa3 0x5c0234cfb99f6)) (q (w 0x2b826a9c48d091e 0x319a6aac30f071e 0x1d143884d5789ae 0x1adc35c8a649ab3) (w 0x1af435d8a649ab7 0x357e00c8d529abb 0xe342078a6506dd 0x3586208849b061e)))) (q (q (q (w 0x358e00b801b0f95 0x26646b2c1191a9d 0x35a620483c89acf 0x357a6b5c3931a7d) (w 0x357e2478411081e 0x35b608d841106e5 0x192c35b86b90031 0x12340234d6f8c26)) (q (w 0x35ce26b867a9ae3 0x24d26bac2ed04cd 0xdca6bbc6510902 0x16045fc4d79846a) (w 0x35ee1ca837097f3 0x90a6bec3190125 0x4342bf4d7f85ba 0x360e07a8cce9b03))) (q (q (w 0x341a6c2c20d0699 0xc4c6b84d878b06 0x1b741a44d89862a 0x363618686da9b17) (w 0x2b926c7c4fd1a75 0x34ec6a04ae58412 0x13c42244d4180ee 0x15ba6c8c45f096e)) (q (w 0x136c2d44b0d961a 0x25442aa4d9398f2 0x25464c38be50aba 0x365617c864f04dd) (w 0x18c26b1c0191ac5 0xd326cbc2210d46 0xfe449c4d998732 0x1d41f943f787ee))))) (q (q (q (q (w 0x6bc1e743f380e6 0x326460f43f9836a 0x19f434b8953183f 0x133c5884d9b8622) (w 0xaac4ae4d9d80ee 0x2b9c20d8d9f8d22 0xdc37186e713a6 0x277c63287750f2a)) (q (w 0x358c60c874d002e 0x368e2ff86249b43 0xd141a5839d01f5 0x369e30986de9b4b) (w 0x15526d4c4af0aed 0x296c4604dab8b7e 0x230a52dc9231156 0x36b64568b45190e))) (q (q (w 0x24c26d7cc891159 0x36bc4614dad9b5a 0x307660e89269b5f 0xaea6d8cb411261) (w 0x1dc18e82f714aa 0x36ce3438c8694ab 0xf0c2d184c714a9 0x295663c83b702b6)) (q (w 0x29426dac39b18e5 0x112c6dbcdb10baa 0x295429088071b73 0x22f410088a694ab) (w 0x2b3c6ddc62510ee 0x36fe3788db09b7b 0x370625784a70aed 0x34ec6e1c38d0689)))) (q (q (q (w 0x371e30286309b8b 0x31e24fcc2ff13f1 0x74234807302ca 0x295604d8a550042) (w 0x5926e4c05f11cd 0x82c03b4dcb8302 0x373618c8dc501ee 0x239c44d8db311c5)) (q (w 0x178c2bb4dcf81fa 0x295652a84af094e 0x37460dc81b10b4d 0x24726e9c1f30c49) (w 0x24c4483892b153e 0x1cc00e8a1a9bab 0x842368a271ba2 0xb8416c867c9437))) (q (q (w 0x376620580189baf 0x37622d3c5a702c2 0x295451385a70372 0xa240f845a79436) (w 0x376e30b8dd69437 0x11a403981651b25 0x377604c8021003a 0x742b58dcb1b25)) (q (w 0x169c04c8ddd095e 0x6c42d245a79bb6 0x169c00c4ddb8372 0xaea2d3ca551bb6) (w 0x376c6ec4ddd8416 0x372a2d3c5a714aa 0x7cc1334a55818a 0x377e2ea8dbe9bb3)))))) (q (q (q (q (q (w 0x11b26f0c38d1045 0x20ee00d80171076 0x168a59dcb3b0f7d 0x289c1fa844b1bbe) (w 0x17542258dbe9bc7 0x24ac2ff8dae9bcb 0x37a610982ba9bcf 0xd1a6f5c5e30035)) (q (w 0x12bc2b54ded873a 0x37c634f89229bdf 0x1a1c5204df39252 0x239c44d88b11483) (w 0x364a6fac05f11c6 0x2e742d14df794aa 0x376c6fb856b095e 0x6c00b8a809bef))) (q (q (w 0x377c6fb4df98bc6 0x377e6f183f50896 0x378e46b837b1185 0x22c25edcbdb1175) (w 0xc3c1a44df7950a 0x136c22080969bf7 0x178c3788d6289b7 0x136c2d1840b0baa)) (q (w 0x376c6ef8d9302c6 0x1f326c9c5a707ea 0xbfc1d74ddf8002 0xd2a6fec8e5117e) (w 0x340c44d4dff9a76 0x441a24d0391c2 0x29f2008c30f071a 0x380669d8a7d862a)))) (q (q (q (w 0x380e00b85211a25 0x136e4b584db0b45 0x315a4dfc9bf0f95 0x16a2702c2e10502) (w 0x315a41dca271076 0x14a468b8e0780ea 0x381441d85a3109e 0xcd2427ca271ba2)) (q (w 0x30c4c64d1785fe 0x25425784a70ad6 0xb84702893716ae 0x38262d38d93109e) (w 0x16945ce8a551bdd 0x381c2344e0b8b46 0x34446334b5796ae 0x16a40b2807300e2))) (q (q (w 0x12bc6fc4e07973a 0x169c6c98ddb1c0e 0x37bc5ab4df99c12 0x5c63c852914aa) (w 0x376c7058df9003e 0x38242d38d93109e 0x2d5e00b89be909f 0x37be17089370129)) (q (w 0x37e633f83c30b51 0x37e4294801b137d 0x374468985a31bde 0x364c2d383f5144e) (w 0x7cc69e4dd1909e 0x2f5c3e54def8c4a 0x19f42fd8dee97af 0x169414383b717ae))))) (q (q (q (q (w 0x112c516896b1a72 0xede4278d930b4e 0x2d5a5ebc40b109d 0x2e746fc85290036) (w 0x26fa5abcddb07ea 0x169c1fa8b5708c2 0xedc5eb8e031b26 0xede6e88ddb109e)) (q (w 0x5922d3cc990695 0x7c2d581850362 0x36dc1db8a27142e 0x5c59d484f8896) (w 0x16aa4dfc01b0032 0x15da59dc57d14d6 0x213c27e849f0abe 0x8e4325484f876e))) (q (q (w 0x2f5e1c6834696af 0x19346ad8d110c95 0x213a6c9c49f0af6 0x34ec1a3484f9b72) (w 0x173c2af8b3a9b73 0x36a427e846f173a 0x2cee1db84fd093e 0x2994236898d08d1)) (q (w 0x166c2f18e050036 0x13f424f8b3b0372 0x3782427c84f076e 0x185c5784b3b861e) (w 0x37ea578c2850032 0xc3c6e24da98722 0x63c0c8834a9b8b 0xc4c18a8a809ba3)))) (q (q (q (w 0x37be2f180189bb7 0x2592701c05f11d1 0x2a1c45f4e0586fe 0x157c2334e0791ca) (w 0xefc1da82ba88cf 0xefe50b83b6876b 0x84a2d3c3110b4d 0x2bc46f44e09863a)) (q (w 0x2bc652d8dbd050e 0x1b7c706c5fb0c49 0x2bc418885a703e6 0x102c20683e705ee) (w 0x13f422584690c9a 0xefc6708565109e 0x194c23443bf876e 0xedc27e83bf15e3))) (q (q (w 0x24dc359801a877f 0x112c0dc8db71bae 0x36de51e83bf0886 0x1b7a6ebc2870d01) (w 0xfd46f285ab0782 0xefc2218441109e 0xedc6db8ce11bae 0xefc2218441109e)) (q (w 0xb6416a82ba876f 0xf061888e08877f 0x8046d143b5876a 0x240463d8916909f) (w 0x375e00b81649b6f 0x168a704c2011181 0x383e5ce846909fa 0x38464688b611671)))))))) (q (q (q (q (q (q (q (w 0x2512709ca9111c5 0x248c49488d50d3e 0x37047074e1591ce 0x38441fd8e129c2f) (w 0x315662a88e69c27 0x36c46dfcdbf1c26 0x385470986f09c33 0x37d270acdb11c27)) (q (w 0x19541b98639154a 0x35e47094e1b9c32 0x386c32785e31bae 0x2d0c53581b3019a) (w 0x11ac6d8807318ea 0x17542258b9d08d2 0x35e61c68df4819b 0x16a40398a6b0af5))) (q (q (w 0x36c26ebc46d144e 0xe345ed4df58896 0xc845404e138dda 0x17942bd884314ca) (w 0x373c7094e1b8bc6 0x17546fa8e1b159e 0x129c32686531c2a 0xedc22580cd095e)) (q (w 0x1bb2066ce170baa 0x29526f8c8771be2 0xfec4644df58366 0x10c11d8a649c27) (w 0x2a2a11dc36d06d6 0x2f7c0494a8b95ae 0x19543588a6695af 0x37d42d44e17973a)))) (q (q (q (w 0x2b5c03b4e1b8b46 0x38760aa815f15af 0x387e30b82850d01 0xa2e30b828b0cf9) (w 0x2a02710c3fb12c9 0xa2c711c57b0186 0x375c2b58e1b09aa 0x33470b84a7095e)) (q (w 0x20ec4ec8e0a9baf 0x1a7435a86b31ac6 0xec241dc0cd1bae 0x24c44618dd787ae) (w 0xf5c4574e0b91d2 0x17ba712ca970762 0x30fc4f882c91986 0x237c45888e1118a))) (q (q (w 0x3154712881d11b2 0x2a2c6098e0b0de2 0xac13383750732 0x160c02a862503e6) (w 0x9cc3f78291057a 0x319c33f85fb0cea 0x3242b5801d1a56 0x386c2ea814d1686)) (q (w 0x13cc2358e0f0b52 0x193c17c807300ea 0x112c41d8af10ca6 0x2382148c0cd076e) (w 0x20ee02f8df71342 0x20ec07b80ef15ad 0x2bc4513844b0ad6 0x2e7432684af099e))))) (q (q (q (q (w 0x2b5e0668291074a 0x34ec03b8ddd0125 0x20ec2b580f701de 0x193456b86c50cee) (w 0x289c5ce8af1095e 0x112c14883a5099e 0x1f5c6ff4291819a 0xa06140867f169e)) (q (w 0x2f7c140859b1b81 0x11a450b8ce10aca 0x20ec06686c109fa 0x13f42348af10c9a) (w 0x369a066c44b0522 0x9941a542818626 0x328445c4291868e 0x34ae106834495af))) (q (q (w 0x24a6bec31b1af9 0xdec19a415f82be 0x238454b88ce9bff 0xdec1c388809c17) (w 0x389616b864a9103 0x389e33d82db0d01 0x2452714c3990691 0x30c0214e2b8b7e)) (q (w 0x1c0441b88329c5b 0x20de18288d29067 0x38be2ac81790aa9 0x21926accd590409) (w 0x37c2ac4e31970a 0x277c6d580229c67 0x10b26d5c01918ca 0xb1c13d426184c2)))) (q (q (q (w 0x54271ac3b1075e 0xe3c1a24e37833a 0x1140174e39861e 0xdfc710402f8086) (w 0x13546774e21860a 0x38ee0bf8ac699df 0x239c46f85bf11b5 0x32606480429c7b)) (q (w 0xdc271fcd3b015d 0x24a2720c3d514ca 0x31ec48a4db79b6e 0x36dc34f892311fe) (w 0xdac09a83729b6f 0x390e0878a64826b 0x2b1e2d483a5158d 0xdaa715ce2b1245))) (q (q (w 0x286c00c4e458482 0x391e06885589437 0x202a724c41b12b9 0x1b9a725c7bf10ee) (w 0x1514162855d02ee 0x16fc6d586250a86 0x25c04988090bfa 0x25401b87951016)) (q (w 0x36ae01187a50f62 0x178c00c82891955 0x194c6d585a3074a 0x289c68983110896) (w 0x1374066846b076e 0xc446d34dab88da 0x11ac3268daa9c9b 0x36ae2df890088d7)))))) (q (q (q (q (q (w 0x392a235ca1708d5 0x1dc1e38283050e 0x1c8a50bc3111932 0x2bcc232865507ca) (w 0x3bc50b84f318ea 0xedc683856b01ee 0x285e066846b0896 0x26fe4058097137d)) (q (w 0xa0c143827f02c2 0x326403b83c713a2 0x392e188844b08ca 0x342c3098095137d) (w 0x2e741d2864f1c2e 0x3dc0778a171c96 0x11ac1db844b0ad6 0x1bb43e549bf819a))) (q (q (w 0xef433f8a178d3a 0x18940f9834b1c97 0xc4440387b10bfa 0x374c71486549c9f) (w 0x17541888e4f159e 0xc441f28db49ba7 0x2541498caa9c9f 0x1d46e989631c9a)) (q (w 0x11a47078c751a26 0x26fc2578563173a 0x11ac18883b70896 0x2adc2d34563819a) (w 0x13f42b28ce11932 0xedc188846b0ac6 0xa3c1e7446b819a 0x15961f38d2e8ac7)))) (q (q (q (w 0xb8a4dfce091155 0x213c3df425f84be 0x62427c7b90f4a 0xc743098a1b047a) (w 0x14a4325423d8bc6 0x112c4274ab78a4a 0x234410087f6909f 0x34be49388bd114e)) (q (w 0x368c59c8687137d 0x1d410b823c9ba7 0x193c689884f08d2 0x383c5ce83a508d6) (w 0x385a10bc0cd0c9a 0x85e10b864d0c9e 0xdd41bd8371101d 0x1da11ec043008a))) (q (q (w 0x168c2d284f302b6 0x36de6db86ec909f 0x1ec43df8a990f95 0x136c2ea8bcd1a26) (w 0x213a26dc217019a 0xa246f745658aca 0x9940f84def878e 0x286a0f8c23106d6)) (q (w 0xedc2b24a1b8bc6 0x159606684db063a 0xbc4704c9fd05c5 0x1b7c0f585e30032) (w 0x36b41d2831d0baa 0x2f342d483bd159e 0x83c0f78a1a9c2f 0xedc70b83c7160e))))) (q (q (q (q (w 0xe9410b84db063a 0x11ac0668565179a 0x24ac43b893083df 0x641178e08841f) (w 0xef417c820f0bc6 0x85c26d83b70896 0x2f342d483a50baa 0x37bc0f780cd0aca)) (q (w 0xe9426d831d076e 0x7be0668565179a 0x27dc1e086c50575 0xa1c1db83e7078e) (w 0x2bc40f780cd1a72 0x158a26dc5a309e6 0xef43404563863a 0x27f433e45658b52))) (q (q (w 0xee618f83b90f96 0x285e6898a170cf5 0x285c5138e230ad5 0x136c0f780cd0baa) (w 0x85c32a84a7095e 0x1a464487b8894f 0xf24559867902c6 0x129c2fd86dd078e)) (q (w 0x33423583b70896 0x2bf2034c4db03de 0x27f46b144a7863a 0x2c8c40444af9b3a) (w 0x106c66185ef1472 0x1e543ba803713e2 0x203c3e589fd85fa 0x1a4c25786dd06e6)))) (q (q (q (w 0x25c11e85fd0c42 0x10c04a87b11016 0xe943f587b9008a 0x1d426e84f31a26) (w 0x129c0348af100e6 0x33423583b70896 0x136c2ea81ef042e 0xa1c1f4807680d3)) (q (w 0x16842ea83b9079e 0x85e2b284f30aca 0xee636e85a11595 0xdcc10087f7101d) (w 0x1ee402280430f4a 0x1b741dc8d130fd6 0x158a10bc3d1042e 0x85a1dcc8070b42))) (q (q (w 0x7bc26d83b908d6 0x85e03483b7019a 0x13cc6898e4b0b51 0x1754034821715e2) (w 0x3340f784db0772 0x2a644534069876e 0x33bc713801a83df 0x34cc15d4217874a)) (q (w 0x6c1218ab68773 0x804454446b8042 0x136e13f8dea895f 0x84c22f80771a7a) (w 0xaea2b1c0210caa 0x157212fc27f04be 0xcc46f985658dc2 0x1bb45ed86250c42))))))) (q (q (q (q (q (q (w 0x17542158db7159e 0x1dc2318db10b43 0x158c2f1801b04be 0x1b4436083b70896) (w 0x136e26d807684bf 0x24a448b85bf0be5 0x10ac39181bd1be2 0x117c23186550baa)) (q (w 0xc441e3844b09b6 0xedc225825f1b62 0x158e11a82e284bf 0x117c23185a10ca9) (w 0xf94225820f1a66 0xb22107c15b04be 0x23cc48b86ad0f5a 0xb3c6e987f51252))) (q (q (w 0x37946d88c130dda 0xaec13f801b0a0a 0x175422580770532 0x14ba12fc0210426) (w 0x234461f85bf15ce 0x23cc48089171a5e 0x22f443688351252 0x1b7c17d89b31ba6)) (q (w 0x16866f385d516e2 0x24b44938a411151 0x11ac15e85a1117e 0x112c12f84631462) (w 0xa4a12fc62b0886 0xf1c26d80751c4a 0x841db825f0622 0x1b040ad8443087e)))) (q (q (q (w 0x83c327864d0da2 0xeec22186de841f 0x16a410784410b52 0x11042218217074a) (w 0x80444f420f80d2 0xe4c70c425f916a 0xeee32a82f9085a 0x193c6d88d791b7d)) (q (w 0x38521ddccf10776 0x1934329883b071a 0xeee2ea8cf10776 0x5fc1d281830896) (w 0x85c2d4801f1686 0x1a410784410886 0x1a1c471417f876e 0xbe41c9842c8307))) (q (q (w 0x118e2ff8928841f 0x1a4220817f0b45 0x2ce453688a680d3 0x5fc59c88bc82ff) (w 0x11ae6d5891682ff 0x136e46685bf1191 0x16862f185e50035 0xf3a368c31f1501)) (q (w 0xaba50bc31d0506 0x119c6708a170da2 0x33427e846d0b3a 0x1682066c069076e) (w 0x110c034859b1c4e 0x34cc1e54467819a 0x3342d0827f0b37 0x1a42ce8ce109fa))))) (q (q (q (q (w 0xad410746d1876e 0x2d6c6c9883b04ce 0x1b7c1b1836700aa 0x112c70c857b0226) (w 0x2a6c70c43638baa 0x17942d082eb06c6 0x175427e83b70896 0x11842338443087e)) (q (w 0x33842e7855f019a 0x14ba066c6d100d2 0x36f452d42eb832e 0x193432983bb13a2) (w 0x16741db844b08de 0x174c0c8818b08ce 0x33603484fd019a 0x84c0c5c2f70771))) (q (q (w 0x84e6998287094e 0xd8e02380430af9 0x33427e849f0aed 0x28f2034c0690abe) (w 0x16aa034c069019a 0xa4a066c01b02c2 0xd9e4e883cd05b2 0x6a1dbc07514e1)) (q (w 0x8740ee43b989a2 0x7de0fb81dd8602 0xeee2f7875905cd 0x1b9a233c6ab0bdd) (w 0xa64175449f87ba 0x16b467086e70be6 0x157e2048d7a85d7 0x1b4600d8a650fbd)))) (q (q (q (w 0x324a3efc7db0afd 0xc5c664483b8d6a 0x286e00b8c26942f 0x174a51ec39b1a81) (w 0x33840c88a5b89ea 0x25ac15783c90b56 0x132c03b4a7182c6 0x2a062d285a302b6)) (q (w 0x15ba565c47f0891 0xc7c2104af199c2 0x23ac2df88ee8843 0x1692583c8f715fb) (w 0xc5c6b44b4399c2 0x1c6e38d83cc979b 0x2312613cd331799 0x4b2644c89b06fe))) (q (q (w 0xe2443f41998332 0xbfc1d64c93870a 0x68c0cc4cef87ae 0x1bbc1398ac28333) (w 0x3dc5784ac3875a 0x2541c68e4095e3 0x12444a4d418126 0x22d41bd88c89ad3)) (q (w 0x22cc1bd88c69af3 0x32843428ac29af7 0x42c0214ac387ae 0x24ce2c389328217) (w 0x15ba6c9c4bf0cc5 0x1a7c4714dab81de 0x35841b64db791c2 0x36fe23f80469b7b)))))) (q (q (q (q (q (w 0x28bc2d68aaf0b45 0x374e2c08576955f 0x1a7c37685d5155d 0x229452088ba9bcb) (w 0x36cc45d4de59bca 0x1aa45d94db3914a 0x379e06b816c9767 0x2ed43778511034a)) (q (w 0x7726f5c6ed0c5e 0x1c443ab86fb04fa 0x16fc5918be50e2a 0x1f24229891703bb) (w 0x1a4c3488dbb1056 0x24041c28c870402 0x1fd448f88bd114e 0x2b3c6f2886d106a))) (q (q (w 0x69442f83569057 0x374a6f2cd010a22 0x37c62388def8baa 0x1e1c033807d1965) (w 0x5ec14f87770ef6 0x290c4be84eb054e 0x36ec33889a3145e 0x2b3c249858b0d3e)) (q (w 0x1dde5678db30a9a 0x36ce3768df10c5d 0x33b42ed87911a11 0x245c5918bb300ce) (w 0x21b42498db30d52 0x1a4434987f5106a 0x1dec22e4bb3990e 0x22f45d988a69a13)))) (q (q (q (w 0x19544158777123e 0x37944f74777959e 0x1bb457482210446 0x24a44558df31182) (w 0x1ddc41e88751246 0x3454181809e8eef 0x17bc3d1869500c2 0x10e44ba482b870a)) (q (w 0xea618683a910b6 0x216e187838d06d5 0x25d6288843b08f1 0x10144ba83a90db5) (w 0x22c55087731322 0x14441118221007a 0xe3469243a9834a 0xea44288875061e))) (q (q (w 0x1a7c57482230dda 0x124c68089ef1346 0x5ec62f43a9959e 0x106c68082a709d6) (w 0x21dc5178a4313de 0x1f444558bb38ce2 0x1a7c1d486ed1092 0x32ca1d4c7770caa)) (q (w 0x176c48a4dbb8a1a 0x1e2c6dd897d198e 0x13ac0bd80671472 0x21dc5178a43054e) (w 0x1fc441888690ce2 0xf826ddc58b1246 0x1bb437886a5171e 0x5ec6f2c7030ece))))) (q (q (q (q (w 0x28bc52181ff09d6 0x21a4191867110ee 0x36ec49187f11062 0xea63bb83a9114a) (w 0x20d443686eb1bd5 0x379a6ddc9010fea 0x18826f3c35f0346 0x18ca6f5c45b0d22)) (q (w 0x37c6006821d08f2 0x379a6ddcc491b75 0x379e4b28223060e 0x3022704c5db01ad) (w 0x22c0fc821d0ebe 0x274c48b85db1c12 0x20d4436858b1b76 0x240420d8c490fea))) (q (q (w 0x23445e3888e9813 0x1754604837f0712 0x36ce3758db29813 0x88c319871d06bd) (w 0x10c2e68dcc8e3b 0x11fc2b3856d0232 0x23446e98dc10af2 0x36cc45385810e3a)) (q (w 0x2eac447471d8baa 0x1c741bf838911a2 0x24a42ea88a71812 0x247c3bb8acf0caa) (w 0x349c373471d8752 0x28cc2df8ad1188a 0x2ae15680aa8eef 0x29d62258a7500d1)))) (q (q (q (w 0x24e42998ced0bed 0x3026033895b0f22 0x3024656c5c31959 0x124c624891715a2) (w 0x27c43fa883510da 0x24a448f86ed0d56 0x19541d488a70e3a 0x1c764c88df08753)) (q (w 0x2e9a62ec3df18b9 0x37364268dbb870a 0x18bc01e851102d9 0x106c37581a515d2) (w 0x338c37d4dd38bfa 0x114c3bf8df1177a 0x18944ad8a390e22 0x31244d1820118ba))) (q (q (w 0x18ca671c5fd1bd6 0x34b270ac03f007a 0x1da65fc691197e 0x13bc3104e17850e) (w 0x8843558ae89c33 0x21942df85f89c47 0x2a4052885d1c4b 0x382438e8aa09c83)) (q (w 0x38544d185d90bb6 0x207a38ece230bfa 0x2d746b0823b0c2a 0x207e1c6830f163e) (w 0x11fc6b088430475 0x2d761c6830f0906 0x2d742bb84b1103d 0x233467181951172))))))))) (q (q (q (q (q (q (q (q (w 0x274c6f3869d02da 0x162c38e8dd30dde 0x38544d185d50926 0x12c66248e230bfa) (w 0x1b9c40fc1750bf1 0x256c3c685c50a66 0x17642ed89390bde 0x268c24984b111fa)) (q (w 0x32fc71185fd1c2a 0x4a2258ce411892 0x155c1b785eb01fe 0x230406a830f071a) (w 0x2ff4415809f11aa 0x114c02682190446 0x189412b824f1be2 0x7fc15287071322))) (q (q (w 0x2a8403080651036 0x176c38e89390bde 0x21d4482891b0bb2 0x268c32b84930962) (w 0x18671185fd1c2a 0x1964668bc71115 0x5d404fc5330bf1 0x275437384b18f1a)) (q (w 0x17642ed85bf0bde 0x175424980650e3b 0x32fc2fe8e151346 0x23245e3888680cb) (w 0x2947124de78baa 0x388c62480650152 0x23545e3889280cb 0xdfc1c48de700ca)))) (q (q (q (w 0xea432a8a7500c2 0x322a030c5fd0baa 0x17bc38e895b0f1a 0x28cc20d86931272) (w 0x17642ed85bf197e 0x212444f88ab1146 0x124c03087d11022 0x12c442940618caa)) (q (w 0x19641888690bde 0x15742aa81771495 0x93a258c1f90c3e 0x2fb437782c10596) (w 0x233c5e3888c8e3b 0x12c438e837f0712 0x1b9c348869300ca 0x38ac51985d90bb6))) (q (q (w 0x229447f8923122a 0x18443488310fe2 0x1862ea86550926 0x385a032c2990d29) (w 0x2fb61e483c702b6 0x205a645cc990622 0x379e5c788178b92 0x22e46458df191be)) (q (w 0x32fc6248ce30eee 0xfd42fe8e151346 0x200c2d24e098de2 0x2e7c4da81a915e6) (w 0x31541c6830f19e2 0x200e1fa8d3b1916 0x20ac69c819715d5 0x1a1427684530426))))) (q (q (q (q (w 0x37244df8a771342 0x382448d88031182 0x1bc41fa83a90cae 0x385437686ab0d52) (w 0x124c03085fd1346 0x3141a541978caa 0x1ddc1e888b91012 0x1bb43548ce30dce)) (q (w 0x200e2fe89a31c2a 0x3146e48de118a9 0x844401880b14e2 0x185c30a85ad0b56) (w 0x14f46ce85030dba 0x1d426e8697099e 0x1a741d4819700e6 0xfd42fe8a750dda))) (q (q (w 0x195424980610de2 0x15cc36784b4832f 0x2d745cf89b500a6 0x322c62a838d061e) (w 0x27da2b9c5e507ea 0x29dc699828d0d0a 0x277c2b988c11b92 0x124c70485e30bca)) (q (w 0x1bc41fa85fd14ea 0x237c1ed8b8e8ae7 0x1ddc1e883c91007 0x268c6248ce30dce) (w 0x1bc41fa85fd1c2a 0x17c4676894a9057 0x1674415891b0be6 0x367428186dd0b5a)))) (q (q (q (w 0x137434b84cf0a7a 0x65c2b9807300ea 0x1aa43558a751c2a 0x195424986ed0d3a) (w 0x65e2fe80610752 0x2e3a2b9c78d0a65 0x2e3c378459d933a 0x27c4604482b93e2)) (q (w 0x32fc5688c491c46 0x209448287e511fa 0x18432a8493032e 0x30220cbc0611c62) (w 0x28cc20d89f10d26 0x22ac4518ad1197e 0x1f444088849113e 0x18432a8493032e))) (q (q (w 0x116c2748620832f 0x33b42f7878d0a66 0xf3222dc5f30be2 0x5c615494b8b3e) (w 0x1a4c1678c0895d7 0x1bb43788be10d22 0x24547158ad11466 0x1fc441888690926)) (q (w 0x1840cb892311fe 0x252c33f40618caa 0x197c0cbcce1050e 0x372a4a5cc990622) (w 0x28b46d5856f1c3a 0xbdc1da4b5d8b4a 0x34cc67081970426 0xa1c5ef8de8832f)))))) (q (q (q (q (q (w 0x252c0cb8d3905ee 0x3322109cd330baa 0xfd45f68317078a 0x84c34e86ef14de) (w 0x36fa1dac5d51a66 0x16042b68def01de 0x17545ae8ce117be 0x1cea1e2c6ef0d3a)) (q (w 0x22c446f8c491646 0xf1402f8dc91b9a 0x17f470a89a30dde 0xea403083b51b66) (w 0xed603485fd0caa 0x25d41a9c3530db5 0x2ba4377862f080a 0x124c1d182130d3a))) (q (q (w 0xa6403b43c58bfa 0x226c4ce895b1432 0x2a843b98991078a 0x32fc20d89390116) (w 0x176442488110fa2 0x22ac45185810bb6 0x19541d48061076a 0x29d42b743b580d2)) (q (w 0x33845a1886f0bfa 0x1842ea83b50d32 0x173428143b58752 0x1a5c267853d08ca) (w 0xf143608212878b 0x2dbc467421380d2 0x1bbc0f982cd0022 0x1a444298b8f0e3a)))) (q (q (q (w 0x16b41c482990dc6 0x28642b3888d00ee 0x238402f899d1266 0x20c443480690426) (w 0x176c2ec89230fe2 0xed44528581122a 0x19541d48061078a 0x21bc6e085688427)) (q (w 0x84c34c8ce11686 0x1841e285d50b02 0x27da109c6550752 0x3384373828707a2) (w 0x2c8c4ae43b58b5a 0x82c4ab88088e77 0x4403b8827055a 0x2e3c466816b071a))) (q (q (w 0x322c43288df152e 0x2b44604482787ea 0x252e6248cbf13e2 0x32fc62488271c62) (w 0x192413c6f113e2 0x6f403b898509ce 0x1e4c6788b6703e6 0x3134187838d0022)) (q (w 0x21d448d88e718aa 0x1bc41fa8c8b104e 0x268c70a8e2313e2 0x124c69d85fd0cae) (w 0x1964b6856e8023 0x34cc5f6819705f6 0x22e446f8201070a 0xf140cb865e904f))))) (q (q (q (q (w 0x38544d1894a832f 0x65c6e48e230bfa 0x1bc434e83f5104e 0xf142498dcd0dda) (w 0x84c034801100be 0x19541d48061078a 0x209e57880768023 0x106c4f88c090532)) (q (w 0x1f442498ad1197e 0x65a4a5c8491022 0x226c0cbc6ed0d3a 0x22ac451894b00be) (w 0xf1410980690022 0x4632a83a900c2 0x33c45b38b5b16b9 0xc3c1c68d3b0b5a))) (q (q (w 0x322c4708e0b188a 0x1a7456886f107ea 0x21a403489330dda 0x248c48a87f11062) (w 0x17c0cb88e09267 0xf1403480111266 0x84c32a83a900c2 0x135c56540118d92)) (q (w 0xa146ee40618c2a 0xea66708d388427 0x174c5ef896b0fd5 0x24e44ad816b00ee) (w 0x20e43fc869d0d56 0x24ce6458abb10e2 0x252e40381630fd5 0x1acc29d8483163d)))) (q (q (q (w 0x102c2068a1a92db 0xedc62889ca92eb 0x1acc4038df90cfe 0x6a55dc97509aa) (w 0x584146861519ea 0x251c1e384cf1296 0xc441f28abb1916 0x24e44ce895a9597)) (q (w 0x17642ed8e23163f 0x37ac43888390ff2 0x24646248acb11ca 0x22a449689030bfa) (w 0x1bc2615c0111242 0x21c441c87f90b3a 0x31242fe89191bd6 0x2b2c4728c2b13e2))) (q (q (w 0x24b449088a91206 0x84c3f54acb8022 0x15b467080ef05ee 0x34ec2c080610cbe) (w 0x14cc5274c2b878a 0x19c4ad87911272 0x19546158aca949f 0x34ca565c01100d2)) (q (w 0x30ae40384a7099e 0x257e30b831d12bd 0xf3c2f2828d002d 0x58c18f8a711396) (w 0x18603087eb1397 0x17c4728abb1856 0x4456580690caa 0x25d425380609577))))))) (q (q (q (q (q (q (w 0x17c472896d1a66 0x1861e280690baa 0x257c3f586151ae5 0x184034819692db) (w 0x19540088acb1576 0x18402f88e480c3 0x2aba030c0111596 0x175449089270d3e)) (q (w 0x2a644934197925a 0x16b451749759242 0x1840cb89749577 0x28cc48c40118022) (w 0xc4464c871a80c3 0x463648010832f 0xbd4143820d0575 0x261c3dd471b87d6))) (q (q (w 0xaec21081f3040e 0x12c27484a492eb 0x34cc4ba842a9597 0x185c41d801892eb) (w 0x3146103818a9857 0xa1c03a85fd12e9 0x1574198855292eb 0x22ec22c85550dce)) (q (w 0x23c447f89231c56 0xbd438d8a2d12ea 0x307c03b4975876e 0x56c2d54c1f8622) (w 0xfd4501867e9993 0xc4460f83c7099e 0xc44627807699c7 0x37644c34c4f87ca)))) (q (q (q (w 0x1eec02080451ae7 0xa3c62784cf13ea 0xe6421583e519c6 0x4432985d512ea) (w 0x313e00882f90bfa 0x135c67a883b0199 0x313c69c4ce38c2a 0x194c2ea897519c6)) (q (w 0x24c6d04c4f8022 0xc7418b8cf51076 0xf3421083f50dba 0x5ac0ad819113d2) (w 0x5843684da18b5a 0x19fc35986b50b56 0x338c6d085d3099e 0x2d5400b4da18baa))) (q (q (w 0x15fa538c31f14e2 0x13543ed8a710086 0x29c60c7815b0b56 0x106c61f81fb01ad) (w 0x202c2ec85db130e 0x8c40487bb0f2a 0x133c2d581630f72 0xa3c1468a710ba6)) (q (w 0x268c2ea8ce31b42 0x202206bc5fd1c2a 0x34e2538c0230b7e 0x17544ba8c4f01ae) (w 0xd2a06bc0110ca6 0x7cc19888bb0622 0x15741e880d10aa6 0x38ac22c86e70aaa))))) (q (q (q (q (w 0x35c47888ff1246 0x392206bc0110ca6 0x176c65f89759646 0x1dd43ca880b0bb2) (w 0x2d5640487b9006e 0x338c5aa83e70841 0xea438d82870532 0xa1c03a8c510baa)) (q (w 0x1ec25aac5d50752 0xf440c58421040e 0x30aa627c0750dce 0x168c3d8816109aa) (w 0x313c2d6896b0b4a 0xea41438b551246 0x1754671801101ae 0x2d56267880681af))) (q (q (w 0x248c47b8ad91209 0x1b8c2d68d389857 0x1a641d48c2b0d0a 0x4432980d70d0a) (w 0x11422740d78baa 0x4342bc4c4f8082 0x135c1584c5186c6 0x37c5654d398c2a)) (q (w 0x1e9c383855d0d2a 0x150c37d8bbd156a 0x261c2aa81fb0a8a 0x241446085fd08b2) (w 0x1ff441e892311ee 0x81c14282ba9597 0x1f7e53587de9b43 0x313a6d9c5a50b46)))) (q (q (q (w 0x313e1068a5f1b42 0x4432983b71b65 0x36ce03880d70baa 0x313c30a84d71661) (w 0x297c53e85ad05ea 0x238253ec5ad041a 0x22c440e885512ea 0x237c54388b892eb)) (q (w 0x25d63ee8974989f 0x21343ea88151c91 0x25d454383db1176 0x1a4462785d90bb6) (w 0x29f4627c6e70dc6 0x36cc14c80110b5a 0x1b0470e4a7d81ae 0x28b4038807502ca))) (q (q (w 0x3142b741658b4a 0x29f40b2c5a502ca 0x175406b8db300d2 0x11245298b1094fb) (w 0x202a529c61509ae 0x1d41068b331c02 0x31546be81f09b83 0x1ad437789df07ea)) (q (w 0xa145ef8cf50d3a 0x19d462a41f18c2e 0x2c4413983b307ea 0x5342cf8a6b0cfe) (w 0x1ffc4ad427391ce 0x18b449e8939089a 0xd645c086ab147e 0x235462a894506f6)))))) (q (q (q (q (q (w 0xbfc43a883d0ffa 0x9cc067428591ce 0x12443598cb10ac2 0xc6c2bc857f0fb6) (w 0x202c05982850232 0x370446082ff03e2 0x17f42ec85db14a6 0x248c47b891b11ce)) (q (w 0x443298db314fa 0xa6403480d70baa 0x1ad414541f180e2 0xa160bb8d2684e7) (w 0x1f7442a84590aba 0x158634888d911b6 0x28e40e78bbd0aa9 0x2194416880908b2))) (q (q (w 0x18b647787ed11fa 0xdc3ca87751c91 0x8246d246758f62 0x63c6cc47ff8626) (w 0x176c33a82090ffe 0xaac1e8862d0bb2 0x1b8c2b083db0d22 0x1b9c00886530646)) (q (w 0x355a316c0d70b5a 0xd1a3ffc0210c2a 0x314148426584ca 0x3742148c3150b56) (w 0x133c03b818f04ca 0x1b9c18a83d10522 0x1ffc2ea85ad0c5a 0x99600880d703e2)))) (q (q (q (w 0x238456c85610dcd 0xa4646c88db1c7a 0x1d1c2b0ce2f0e29 0x261c34982051906) (w 0x32fc22c81cf1456 0x219441688090bfa 0x245447787ed11fa 0x33d413980188c5b)) (q (w 0xc4c05742738c2e 0xaac34886750412 0x267437386e307a2 0x194c3ff83230c5a) (w 0x34ec39146758496 0x168c0d881a7099e 0x19d453882730b4a 0x92c31685d90bb6))) (q (q (w 0xc8c14887ff0baa 0x56469b46758ca6 0x19d43a3c5a50b46 0x35c2ea801104ca) (w 0xaac627426583e2 0x2b0a33ac6e70dc6 0x219431682ff1ba6 0x28e2316c58b122a)) (q (w 0x106c2f78809987e 0x209442e87e5116a 0x26742df85c311fe 0x9cc0ca862d0bb2) (w 0x38f43a38a710c2e 0x92c13286750b5a 0x1ffc2ea80110ca6 0x1b42132c0d703e2))))) (q (q (q (q (w 0x5540ac8273012a 0x168c26784d500ee 0x18b63ff8ce11686 0xeb4389816f182d) (w 0x2ba437586ab0766 0x151464181d103a6 0x38bc5d846758db2 0x17642ed867516f6)) (q (w 0x1ff432b858b1236 0x11644738875107a 0x17f44c38c2b0552 0x19d648288f71246) (w 0x2ef427787a30d29 0xbfc0fd8acb0db6 0xaa433a83230da3 0x239c2fe89871856))) (q (q (w 0x20f449188f7120a 0x92c31682650ffa 0x195c2ea80110ca6 0x35e36481f101ae) (w 0x261c22c83310ab9 0x1b9c4798901117a 0x12c28341f1945e 0x27cc4ad87090f1e)) (q (w 0x23cc48084590b92 0x1a44370886d0fea 0x2ff471742658d0e 0x74462f88470ceb) (w 0x1f945d947478596 0x1ffe47f890110ba 0x144462f86751899 0x23c233ac2cb03a2)))) (q (q (q (w 0x2f8c51588591766 0x21945d94a7d8d0e 0x2b0e48a89170fda 0x1b9c22c82850ac9) (w 0x28cc4f3886d11e6 0xc8c5618a9f0b7e 0xa163ff8deb0746 0x22f45158c3f04c9)) (q (w 0x7c453e85bf11e6 0x9963ff828503e3 0x1164523868b0e8d 0x1be44f78d01130e) (w 0x24a447b89051856 0x1ff441e88751246 0x44329824b04ca 0x3922132c0d7159e))) (q (q (w 0x21b441a891f0d26 0x267454f8a3313ce 0xa4456185d90bb6 0x2b3c3ff8deb0646) (w 0x2b3c12587ff03e2 0x291c345867483e3 0x27bc680898708b2 0x24144738c2b0df2)) (q (w 0x21d4491892911ee 0x9940f887fd107a 0x35c56780110ca6 0x8341888e3e83e3) (w 0x176c39d426580ea 0x106c142cac30bb2 0x1fd448f88bd197e 0xa4614c886d106a)))))))) (q (q (q (q (q (q (w 0x21a441885cb11e1 0x2abc5f1869f0d4a 0x15962a685d50d0e 0xa462b282650521) (w 0x15bc07a8055089d 0x30fc142444f8412 0xbbc117844f117a 0x1efc03b84c70032)) (q (w 0x168c540815b02c2 0xa446708b4312d6 0x1fd448f8cbf0836 0x17542b2886d106a) (w 0x17642ed8b1e850b 0x238c65f841b1586 0x21b441a87f5123e 0x194c2b288e31882))) (q (q (w 0x2b3c53a8653050a 0x7c60f880d70022 0x31bc345829b0c45 0x19ac0eb822907f6) (w 0x2a843a98789133e 0x14444238473034a 0x1be44f78d010596 0x248c49488f71be6)) (q (w 0x162c0f8883d10ea 0x2b3c00886530496 0x252c2d540d781ae 0x17642ed8933099e) (w 0x7c62ea8ce31232 0xa1c2108da10fd5 0x28e423386ee850b 0x17642ed899d0b3a)))) (q (q (q (w 0xa6e34c871a8523 0x37ac56c869303e1 0x240c49689210bfa 0x4432980d711ea) (w 0x194c47a8921161e 0x7c606b89030022 0x15742aa80e11495 0xa161f38284889f)) (q (w 0x30fc233c45912a1 0x17f46f585bf0bfa 0x1fe40f888bf1232 0x23d449088711072) (w 0x240c49680110ca6 0x1a4c14841f181ae 0x24642fe8deb15b2 0x248443888390ff2))) (q (q (w 0x24b4008865311ea 0x35c0f888e51206 0x172e14d83a883e3 0x21c441c87f90521) (w 0x248414c8919195a 0x7c42e588e5125a 0x19d606b80110baa 0x168c70784cf104d)) (q (w 0x194c33a8ce1145a 0x19d60f885d50022 0x1a6417a8ce30509 0xa42142c5d50752) (w 0x20e43fc8e070b86 0xa6448c88e510e2 0x1a1465042919242 0x5540ac87eb04e6))))) (q (q (q (q (w 0x28b42d184cf00ee 0x23941488ce11686 0x7c433a88bf050a 0x35c49685d50022) (w 0x24b422c887682ab 0x159449341f1924e 0x24b40aa81f11206 0x4432980d711ea)) (q (w 0x2c1c22d88ee81af 0x17f420d89f102ab 0x194c47588591042 0x2ba0f8c01101ae) (w 0xc444c381f307ca 0x440f8842b0bfa 0x18544e587b0815f 0x257c64580731b3a))) (q (q (w 0x1bb4378869d07ea 0x4414d80d7015e 0x23bc6f58776815f 0x23ac42c88210fc2) (w 0xc8c06b80110ca6 0x1ddc6f841f18bfa 0x32fc2fe8a2b0d26 0x31042ce42858de2)) (q (w 0xa1447e88db0523 0x268c70a86f11c62 0x17f40f889f1197e 0x7c6057832301ae) (w 0x38ac48a852f0dcd 0x1bb437882cf07fe 0x23c447f88e11882 0x7c443488310fe2)))) (q (q (q (w 0x2bc06b80110ca6 0x246c5dd869483e3 0xaa43788c4d0f26 0x239c2fe89f1130e) (w 0x248c47b89051856 0x2bc0f8883d10ea 0x195c06b80110ca6 0x7c61968558815f)) (q (w 0x28e4142cbbd0db6 0x23aa1d4cc5d03f6 0x1ddc45c415582aa 0x261c51582a90752) (w 0x10ac65f85fd08b2 0x38544f88e3102aa 0x17f432989a30836 0x1ea45de856082ab))) (q (q (w 0x2b2c27786950f46 0x11644c3820303f6 0x23dc4828c2b1182 0x5543fe883d10ea) (w 0x195c329824b0bfa 0x1bcc36a845482ab 0x144c2858abc88ab 0x28e43d686ad08b7)) (q (w 0x1bb437882cf08aa 0x248c45d8c3f18ba 0x21a43f888f111fe 0x310462e882a88ab) (w 0x236447588b3197e 0x15863f0882110b2 0x1a4c1d48de71161 0x28ac6098e150de2)))))) (q (q (q (q (q (w 0x11644c3802b197e 0x38d21d4c5fd13e2 0x5e40b8833903f6 0x1bc46268b8f0ea6) (w 0xf5c65f8a871882 0x236c45a856585fe 0xea4412885d0fca 0xea632b856113e2)) (q (w 0x23044c382a90da1 0x23dc4828c2b11ce 0x17f41d487fd107a 0x11540aa865708aa) (w 0x44329824b015e 0x1a2057c65701ae 0x1dc1e18af1032e 0x5566708c8b183e))) (q (q (w 0x201c6898b2f0f75 0x33840aa8697099e 0x65e32983110536 0x27c437686ab1811) (w 0x1f8442c88ef1042 0x23bc65f8c3f1646 0x2bc06b81971166 0x4432988f711e2)) (q (w 0x16742e18c44832f 0x27c437888ef133a 0x216441087e11882 0x65c32988d911e2) (w 0x35c008865311ee 0x55614d8154832f 0x1a45ce8c7112a5 0x37e41de87228753)))) (q (q (q (w 0x361c0e686c30cfe 0x31d41d483a50a06 0x33840398697099e 0x44329829b02aa) (w 0x31c45294155815e 0x22e43dc82eb09ae 0xed21e1ce151c62 0x203a1dacce10d32)) (q (w 0x3e42d484d713fa 0x2fb418b856f1102 0x3e661f895f1a66 0x1a5c26786cf0a05) (w 0xf0c2b3858301f2 0xb3c2fe89a3197e 0x1bb434e83b512be 0x3e637883f51396))) (q (q (w 0x135c5168ccb0b41 0x272c07c87b10c2a 0x1bc41fa83b512be 0xed41d486ed0d3a) (w 0x1bb4378869d07ea 0x2bc06b80110ca6 0x16a207cc155032e 0x135c529815b0b9e)) (q (w 0x257c4e5880a82ab 0x1bb4378869d07ea 0x248c2fe8a7502aa 0x3e605780d701f2) (w 0x32fc17588030dcd 0x338414c85ad1c62 0x202c1c988428753 0x27c452983a918aa))))) (q (q (q (w 0xfd42fe89a31c2a 0x2f7c2e786f1059e 0x338434c86ed0d3a 0x248c17589148753) (w 0x1a41d488310fe2 0x1bc41678ce10d32 0x1c8a175ce310dda 0x133c5ae8d3b16b6)) (q (w 0x15bc07b8e1b12a6 0x159445c43a99b0e 0xe1c24b43b591be 0x17dc1c98b531106) (w 0x1d242018ced118a 0x22c461f82c912ea 0x92c65f83b50522 0x1bb437882cf07ea))) (w 0x17f470a89a31c62 0x3b593e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3758301189),(7,15089733908562725355524),(8,1049465171712737407),(9,1071983720075288745),(10,1062978720179380399),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,954869784503271508),(18,3136275286093304504345),(23,7158192485145163088018),(24,30789882634260),(25,71335294362929935181734050),(26,127006143865001),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,145138219417609),(38,145140366901257),(39,145140367032329),(41,11275534473),(42,13423018121),(43,13423149193),(47,12080971835),(48,68727530684501),(50,66498779274516321725202468),(51,15089778950057228369924),(52,129758010237125),(53,7248076835),(54,252231819259592726),(55,68725584134173),(59,13691617436),(69,14942214005766452543494),(70,116561924366499),(71,7010591510958326489251),(72,8781713157805590405283),(73,106663500832914),(74,106664373272722),(75,113812473921682),(79,101553347930353202100764704),(80,56826302738908812119973925),(85,11476992165),(86,274750366615412774),(87,8671019179815202357375),(88,69825901371471),(100,106663500800151),(101,819753549076562071),(102,67103463590368790980288686),(107,1049465171712401503),(109,100617462005913),(113,10182836931263069331474),(114,10182981046451145187346),(115,10182981059645553156114),(124,71032989121046136033894521),(125,954848893111279762),(126,92367500042293),(130,1252017190694215698),(131,1252030385236402194),(133,873798943896707223),(139,106663500832919),(142,819742003801809045),(145,572025878663094352),(154,7010587004609114611861),(161,81919790981188),(170,581898015011948418292071063650),(175,986394981894971547),(178,39216992818859038200741553766250528941),(182,237713202851774099552966148102),(190,15772082339),(191,1053941280126369860),(193,1053944575775580218),(197,8707782039930840367268),(198,4300326452619072284963998948040850),(203,8671019179815201661000),(204,427872753006354440),(205,1270064574820999191),(225,1297054836638056472),(226,1297089471455674396),(230,88521290514584),(237,1342132618984276011),(238,51427341030020800726833006179154191192790681884130092353612464132),(242,103366442524835),(247,8633832901059369746472),(248,3136315825087020687397),(251,3800470661087526985763),(258,10773132750418941878306),(263,855787295575711904),(264,94569275629730),(265,71335294173754012357468323),(266,98967590576290),(267,71335294344912241560207555),(276,10846928735012546469922),(277,10847144907794660253730),(278,10847144912193109418018),(285,510089936098419493731738828946),(286,58639912743720936706351157),(289,819750800968704162),(290,1035923583082487970),(291,1035927981128999074),(292,1035927981531652258),(294,418867204697006109),(300,6936818045462571794589),(303,954862088324022309),(304,70426939602078055414423712),(306,102816485318825),(313,1062978719373877406),(320,15503630499),(322,7890099997760382392165378937634820),(325,8781713157804248031390),(328,21104029974469940420186047504741089284),(333,1058448728917385385),(335,1459212463790161989),(343,855786745484386458),(344,1071985919098699949),(348,1067454278904684692),(354,188186834760201105790816354310),(356,960679252996409779283183140868),(371,167129056133164),(373,319904143336560835864166564594661523701833),(389,53881573171235),(400,855785096552505507),(417,69825095778335),(425,441397847687356455),(427,193137688850243785514731831302),(429,571989592027619366),(433,999917877552496786),(435,579412764798977389192006615194),(466,120960977551519),(468,39549299785617919194824894943644262569),(469,28413151371725998458888243),(474,21011539408555052636517299342732877393498483703881),(475,14832795821),(476,986399931912011934),(477,23575861470594266571079686),(479,8707723493685574607012),(480,102816351060133),(482,1058466323251175625),(490,113261375971486),(505,112712626946228),(507,118477608298068373619736582),(508,842270998262964375),(525,8523669551),(528,986391685037899923),(533,116560783286356),(539,45084607799346),(547,1035952722691031239),(551,15287846144530282596244116079808397316),(557,61028600242249),(558,11953868503918762827842),(561,15704490083),(563,16284909140521534359301314054897844228),(564,112163609419970),(565,1053958869426716765),(566,116561924366530),(567,116561924391109),(572,1468216364308684866),(573,98531217794714170529488921),(584,1035941177416278210),(586,3579091728801565548576),(589,113262516822174),(591,68725651185709),(595,1058450378654703779),(598,8781713147908308115632),(599,92367030231077),(600,148378399823673698236675333728253306257412),(620,981897982089142466),(621,954863184950042678),(627,53332622811168),(643,12396644404883387613192),(644,101553347943871697564270624),(663,1393928620086824383383787193400215114419847172),(665,1513254010252525640),(666,53881774465043),(671,114912791199944),(677,14757800629119163580434),(681,46734814511125),(687,842273746773549206),(689,71938096854073946102120617),(697,1747441190875791432),(717,918838790138970266),(720,122610244935854),(723,918837140468826260),(741,71032583243133619988242601),(758,828762948695810071),(759,14351918195407746891782),(790,4787230567801684317396088284201132),(802,1058473471284658342),(815,120960574890180),(816,90069069184355891866329122),(821,817073675336435017756311044138),(823,436900847075713049),(824,8389484580),(845,15906717853),(884,824250549083619368),(889,68726054035529),(890,56629546901545),(891,14499438098204019703812),(892,69826169856038),(893,14647012050793696116740),(894,279253966913970198),(895,10219793473103403728900),(896,8781690634858308944030),(897,14794631044877875544068),(898,15089787958356128956422),(901,3252489),(902,562980743303954461),(903,172884213834883293242057598706275743481860),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,14647120164676906270738),(908,8670825501939333480621),(910,571987942156083236),(911,15052948534298516406290),(912,14351972259497553444882),(913,855787295441494176),(914,2285845),(915,3252501),(917,1071985919501590726),(919,3252503),(921,3186971),(922,3219739),(927,1801492629721169948),(929,3219749),(930,3252517),(934,1035941175671111782),(936,3186987),(937,3219755),(949,3187007),(952,128651249950725),(954,106663500726277),(956,3252549),(958,3187015),(960,495452590436933699),(961,3285319),(963,3187019),(964,3219787),(970,106663500726289),(971,70124486750212318741995656),(972,981891382267494490),(973,9740209672178912002072),(974,127008827916394),(975,873800593164091450),(978,873790697559441448),(987,927837191354384408),(989,900826588974825544),(991,1053948976305422442),(992,15772475593),(993,12080996517),(995,100065961246871),(996,3800470662737129971748),(997,106663500726398),(999,210470662604424519479910858758),(1001,3136275286093304504340),(1003,102266259726501),(1005,126457461932231),(1007,69521425896550592589037723),(1009,855785096552530079),(1011,100617462005910),(1013,106663500726392),(1015,102266125508775),(1017,100617059377302),(1019,544968543952085028),(1021,56826302738956096959217826),(1027,1062978718233223331),(1028,117270416530940167951876100),(1029,106663500726396),(1031,873798394140835894),(1033,1044962120230682792),(1035,68725181472797),(1037,59380540481577),(1039,436899746759024669),(1041,6789217068525479542932),(1047,7010591510958326505635),(1049,589329282504779927391449628818),(1051,100063611674675),(1053,1062978719843836079),(1055,131400162828343),(1057,104465954168979),(1059,14462675234789779685392),(1061,127008761045161),(1063,8191345281054807646380),(1065,569483248557709473859642834972),(1067,23575750731575332442406918),(1069,104465887043750),(1071,3959857193),(1073,981897980142665818),(1075,20770729053268071102268319071845089284),(1077,119989023840512291612180484),(1079,112161730027669),(1081,7181082669),(1083,126452226678852),(1085,69823804902848700724215863),(1088,819738703185780789),(1178,8560329690579088072873),(1179,1071986469458452675),(1180,14462598659850004201478),(1181,131405465313438),(1182,2089281327771555914135819929124868),(1183,8338914723447854104771),(1184,116561655103557),(1185,127008492921033),(1186,69826370822199),(1187,104466155479194),(1188,1035881796807999526),(1190,122058811130002),(1191,170159130026328651384667212895127003594756),(1193,15906726044),(1194,1071983720075485350),(1195,1062978719374139562),(1196,14351864145614343290884),(1197,14499483139698522718212),(1198,1582216129875072045039775274549252),(1199,1071985916682657955),(1200,752131927787847702),(1201,15772475570),(1202,3800308533151081578537),(1203,8781650092566125297735),(1204,846779546229530778),(1205,999920078253678739),(1206,589330793994154381401329385592),(1207,81919790981202),(1208,1017924579749290053),(1209,69825498406943),(1211,7416419876731041923225),(1212,70125113957525223174865049),(1213,574474002033287802400930152614),(1214,68726859587658),(1215,129208120066218),(1216,1769969080590188548),(1217,70125667485961969869537416),(1218,7248601124),(1219,53881774612516),(1220,562982392772861988),(1221,5302198277),(1222,117111478861974),(1223,6107602949),(1224,3252551),(1225,30789547139077),(1226,1040455772226789542),(1227,5570592804),(1228,127007888842902),(1229,122060086517910),(1230,68725986779165),(1231,3252519),(1232,6912770084),(1233,843781),(1234,495452590436900937),(1235,1884165),(1236,68725987041340),(1237,824258248953872534),(1238,1044936279962468488),(1239,120409812099222),(1240,490946789235949621),(1241,98959805005829),(1242,104465887043734),(1243,14496292887),(1244,69825498669118),(1245,252231819259576340),(1246,8781713155605359100073),(1247,98967321804837),(1248,30789882683399),(1249,14227824645),(1250,4612122914325386403865),(1251,102816686710948),(1252,990910679573176515),(1253,1058466321707524243),(1254,102816686727318),(1255,96114288555730745097109534),(1256,855787295844245658),(1257,8523472958),(1258,1416267477408586064645015188729272055726391300),(1259,4464359781411080798216),(1260,14966317166),(1261,8523489359),(1262,69825498570784),(1263,113261375897724),(1264,1040432131384615062),(1265,69825901084719),(1266,1071984270166999241),(1268,995399983804268701),(1269,6912786470),(1270,7382818886),(1272,69825901346895),(1273,4464494909193460293657),(1274,999919527357014163),(1275,71939794188723605458084010),(1276,562984042241630234),(1277,129208119943349),(1279,127558852821199),(1280,999917878425231510),(1281,16040058942),(1282,6789226075724801400982),(1283,6936804533563976638627),(1284,70124486727690471777525896),(1285,972891332455882905),(1286,8560118007651766665352),(1287,127007083143318),(1288,117111277166742),(1289,50583239729188),(1290,2693476858882863341588),(1291,106665178718262),(1292,118761551593629),(1293,113261375897720),(1294,855784546461098150),(1295,127558852403363),(1296,70126220762173494508462216),(1297,7010591510958326538409),(1298,6752323574330410852500),(1299,14228742341),(1300,274854729019061305799199555590),(1301,59380205264969),(1302,1058467972988494019),(1303,8389484636),(1304,15168135351),(1305,68726725288021),(1306,200569863221943472370722406404),(1307,414377900465627161),(1308,14315015698961427202052),(1309,14646948997100780822546),(1310,918833841732681881),(1311,265743167897444377),(1312,68726657818665),(1313,8389484604),(1314,1044962120432017571),(1315,7181344845),(1316,119860995530845),(1318,8781690634857772146851),(1319,1081714101260212095536821780300099548677718020),(1320,12818833502),(1321,71032472459076488615747682),(1322,102265185853589),(1323,50583239802953),(1324,252230719546662932),(1325,121510263611548),(1326,270246767524913172),(1327,12684599388),(1328,8560311681679344820360),(1329,60480052191267),(1330,113261375897751),(1331,1071986469458731210),(1332,972878135564640392),(1333,102265051635863),(1334,59378191736873),(1335,495452590436704297),(1336,7822293274650800529501),(1337,3136198723250170396697),(1338,128107803091042),(1339,59380540547113),(1340,9777116656828877504516),(1341,117111277412505),(1343,855787295844262058),(1345,91816133935174),(1346,837761893560393765),(1347,68725651234869),(1348,270248416993779748),(1349,102266796671027),(1350,15905824860),(1351,53332421550100),(1352,8389484612),(1353,21103644621071707725002177566252072966),(1354,860218318844739606),(1355,69825297080375),(1356,69826169856094),(1357,15168102581),(1358,1541606744826354489052078899593220),(1359,68726658179157),(1360,14610172612439680614406),(1361,50583642480713),(1362,15168086163),(1363,698225990808482368784529850389),(1364,860288696045682852),(1365,4464440851153048338457),(1366,8781695141208057520291),(1367,999919522189000811),(1368,6912884786),(1369,1004406083547447455),(1370,59379802611780),(1371,1040455773703495846),(1372,1040435979809603753),(1373,14832083051),(1374,46734613487686),(1375,7010609521507941220505),(1376,50583239729172),(1378,855784546461098023),(1379,8117553791813754970268),(1380,65289410679062857581273236),(1382,7859159753297432559763),(1383,15705358435),(1384,68725987065885),(1385,122059079803039),(1386,563016477834649641),(1387,810716659651969083),(1388,59380540809289),(1389,100617260621977),(1390,1040435979809480854),(1391,571990141984759834),(1392,8523251547150365376681),(1393,97926976263849039387459588),(1394,70126220762172394527023240),(1395,69825498374175),(1396,7382818854),(1397,927837192025522216),(1398,8670987641972017627331),(1399,122060287893699),(1401,10805797016),(1402,122060287844547),(1403,131404928303231),(1404,14497136735),(1405,855787295844245674),(1406,954873080554692680),(1407,69826371133531),(1408,572015983461146715),(1409,68726725288027),(1410,579413369298807706251911594146),(1412,6936791017816621031577),(1413,69826370789423),(1414,66498779274518520949809202),(1416,1071985919098699932),(1417,8781708649255543267484),(1418,8781690634857772146863),(1419,4685972937716472815641),(1420,562980743304069149),(1421,4611938249146934468633),(1422,499930348655099951),(1424,68725651185693),(1425,68725986730013),(1426,752135226389880882),(1427,65289410679062857581273238),(1428,69823546580903520151781526),(1429,88517196349520),(1430,1071984270166769859),(1431,15772180658),(1432,129208254480586),(1433,15772065955),(1434,855784546461147305),(1435,1035927981128663110),(1436,7248633924),(1437,824258248886730900),(1438,102266662354996),(1439,571989591960371222),(1440,128651317190724),(1442,128651317190765),(1443,1053962167961600093),(1444,8523292078996651827358),(1445,1017936125225369795),(1446,1071983720075436230),(1447,71939757146614470708412578),(1448,14027415752),(1449,8117526763618786795673),(1450,8707921669113622519971),(1451,8781690634857772146857),(1452,88255385108873683681992741),(1453,122606352302232),(1454,323988030301525040969969259140754234097845),(1455,4464440855001540362265),(1456,1053942376752324662),(1457,990912327766794394),(1458,819747501359702073),(1459,959367887847833757),(1460,8560293671679284551816),(1461,119855157018717),(1462,972894630587842708),(1463,279255616248537126),(1464,819754099503210553),(1465,46734747705364),(1466,127961291594075644193300841144209903845382),(1467,126458065084500),(1468,50583239802957),(1469,53332018872397),(1470,117110270533727),(1471,69520245219352135603650710),(1472,151098332143503642042877495923767377002502),(1473,53881573171253),(1474,6510329873),(1475,1703910586891928834940339568640004),(1476,855785096552529943),(1477,7181320242),(1478,1022421581367271574),(1479,21103076649220553042591711637287256068),(1480,172881887604689214683500412041150859362308),(1481,114912656949447),(1482,571989592027619350),(1483,436899197338927124),(1484,572015983460802601),(1485,11215872622586547699720),(1486,13624737989),(1487,855785096552530073),(1488,8560329705974599950537),(1489,563003286044123209),(1490,436900847008981065),(1491,30789882683409),(1492,122060287697049),(1493,122060086370457),(1494,14955518880508028857597636092471934980),(1495,6715425557287482589209),(1496,307042076882410848209233641476),(1498,60480052076579),(1499,14647124667723489001476),(1500,53332421550153),(1502,14351949740946371952644),(1503,436899197338689561),(1504,38387416644891793995292722),(1505,328801260268757017),(1506,3136320322089578283044),(1507,122059281064089),(1508,11215872623686059343880),(1509,129208187412678),(1510,103366643867802),(1511,1342130966160039973),(1512,13221330980),(1513,1071983720075387046),(1514,752131927318011940),(1515,846777347407757460),(1516,2693476862731758125081),(1517,8634112153374935605300),(1518,6510313489),(1520,69825498677327),(1521,884741),(1522,50583239565331),(1523,13355565159),(1524,132043682994921191422674445203847115751428),(1525,68726724976685),(1527,15704457315),(1528,30789077336081),(1529,8597223169929810075810),(1530,127007083389081),(1531,106664910282878),(1532,122060086567113),(1533,8781708652003919814830),(1534,14499523693536048365572),(1535,1053912139242987616),(1536,104465887019161),(1537,127008492822678),(1538,130857387704521),(1539,12212095882857438904326),(1541,56630553681956),(1542,46734143701000),(1543,50516627120806971729597039405896597538),(1544,423388948615307290),(1545,13422329873),(1546,1801489334609272867),(1548,927841590474686518),(1549,572010484292198432),(1550,1053968765165699183),(1552,680074332206211080),(1553,5608490272739909836808),(1554,959332697703366680),(1555,112162736890010),(1556,1058473471284887718),(1558,1947341606001797778061369811271684),(1559,283757564930498568),(1560,69825901322319),(1561,4685909893919564496902),(1562,873801144128135220),(1563,927840490963058740),(1564,120960574922953),(1565,7637866384454172639403),(1566,70125667436420724566597785),(1567,8389042221),(1568,8389091373),(1569,270246767524782099),(1570,21104029974474776713742284939205853188),(1571,252231819058339862),(1572,68726389317673),(1573,572018180873592840),(1576,999917877552496793),(1577,900829332249911304),(1578,837769594772881471),(1579,71939794188730202729169068),(1580,927843789497942074),(1581,102816485245081),(1582,68725181423645),(1584,1468216364308684869),(1585,5503361059),(1586,927848187544453216),(1587,71335294344902343740719266),(1588,445889352217042980),(1589,486421748863377444),(1590,1022438076189417580),(1592,990912328102273181),(1593,7859159753297432559769),(1595,8781695141208057569449),(1596,120960977592474),(1597,68725986992188),(1598,1724175665335251888982071854546948),(1599,1751954682080706564),(1600,70126220951332925597876386),(1602,1044962122311262374),(1603,59380205002793),(1604,6863008542919232012345),(1606,563000536661114930),(1607,129208120262857),(1608,445903097857089556),(1609,810731503931039785),(1610,306277763768557604),(1611,571987942693027887),(1612,112162871140533),(1613,990909029500354708),(1614,71637525696216612669448346),(1615,130306423758996),(1616,68726724976693),(1617,307032101584110996091390001156),(1618,8781690615065019236521),(1619,4464494904794943995929),(1620,103915929772194),(1621,855786745685754026),(1622,8389402701),(1623,188185324230183448801647394820),(1625,12175256455500821782597),(1626,120960977199251),(1627,465521978620982868001753358418),(1628,117111142907997),(1629,59928887050277),(1630,4685725226541284319257),(1631,8389451853),(1632,68724644552745),(1633,571987942693027871),(1634,4685896383120481574938),(1635,117572721930475793989894150),(1636,999919527357014173),(1638,14647174186978827886626),(1639,117111142949012),(1640,495452590437032015),(1641,8670825501388973662362),(1642,172881886691926316482509199003524198957062),(1643,8781695141206178521257),(1644,68725584338964),(1645,68725584339004),(1646,490945692006219853),(1647,14832083052),(1648,121510733455532),(1649,8707921670763829551291),(1650,855784546460942375),(1651,1035932928931324066),(1652,102816686727321),(1653,12550856857),(1654,8523096095),(1655,562984042241630250),(1656,1049443179399938208),(1657,103912238227541),(1658,1062978719844098255),(1659,4899495972),(1660,1071986469256175665),(1661,71939609662744868360011926),(1662,954870333856481429),(1663,69520023853916902279889046),(1664,69826169856062),(1665,8634112156677161943098),(1666,306275564543836180),(1667,990910679572979865),(1668,15052921508301967499330),(1669,15168135349),(1670,127007486189734),(1671,57430913249739798144680103),(1672,124808261599429),(1674,463901551501918253),(1675,270248416993779732),(1676,68726725238869),(1677,2089298664070889265111775794298884),(1678,1765455589385273416),(1679,94569275646117),(1680,68726658179163),(1681,6789217068521452486717),(1682,828761849184886891),(1683,269893900405549592242462785540),(1684,59929893904416),(1685,6936804533563976687785),(1686,7248601156),(1687,8633895980595573243964),(1688,314468810276121417001933602822),(1689,13691756731),(1690,6936804533563976655011),(1692,1071985918628880557),(1693,13691756725),(1694,1049442078881562788),(1695,8523224525002509721750),(1696,62266837902638548465762450),(1697,102816619372694),(1698,71939794188730202393526444),(1699,106664776065150),(1700,56826302738952798155849876),(1701,465521072037501322492722258073),(1702,4464440851152175808532),(1703,127008827957394),(1704,8523395661787611512982),(1705,1040440927007817886),(1706,1040435979809628329),(1708,1541591888941272553707278082113540),(1709,131407142961303),(1710,1076489519061254295),(1711,127006949236919),(1712,113262516953269),(1713,113261375897726),(1714,127008828219543),(1715,1040456322788171959),(1716,684616417492148233),(1717,1040432131183288470),(1718,100617260679327),(1719,1040440376715141278),(1720,127006948999314),(1721,455615133428830154071904788553),(1722,6789190041979778793608),(1723,8523301092793580413097),(1724,7822239241349198676025),(1725,7379517383580169338937),(1727,860287595661549730),(1728,122059079491731),(1729,117111143178393),(1730,6936804533563641110676),(1731,120960574726297),(1732,127006949154995),(1733,1022418282630906004),(1734,53881573171219),(1735,121509256863925),(1736,70126036389318246668984456),(1737,914291204744372322),(1738,1040432680335097992),(1739,481941791554527273),(1740,846776247090708628),(1741,71939757254719004244091050),(1743,20771398409923192490702219710784651268),(1745,7181205540),(1747,15503605923),(1748,824258248618221716),(1749,990909029164687507),(1750,1053941280126517346),(1751,810740300359942212),(1752,15704506436),(1754,959370086871089305),(1755,8634112156673470488634),(1756,918835491201499284),(1757,66524010586129),(1758,7600887321317233541270),(1759,110514274582674),(1761,846777347407757476),(1762,112162468438180),(1763,60480321019942),(1764,102266662355068),(1767,8633913988394261430325),(1770,15705211006),(1771,4611951759945816686618),(1773,118760276402355),(1774,71333560148283137287602339),(1775,10201006085),(1777,819754096684638265),(1778,172881222727015050756460195328134337314820),(1781,68726054101069),(1782,6936791021115222990996),(1785,1053968765165731951),(1786,122608030015637),(1787,837768498012176421),(1789,828762948898160788),(1790,6862999509327738798106),(1791,4464382312055480664084),(1793,102266662355070),(1794,4464575970687882510377),(1795,837768495127003228),(1797,8486340043501166444638),(1798,15234269220),(1800,1053942376751988790),(1801,7822239212209657339963),(1802,6913015815),(1804,53882311516228),(1805,990912328102264981),(1807,1062978718233108643),(1808,4686017986905946644521),(1809,69825900961833),(1811,1062978719843958959),(1812,815249400431673492),(1814,106663500767381),(1816,770065),(1817,382851052867067929),(1818,737844302162181460226912567322),(1819,10404369016175146000402),(1820,846777347407683748),(1821,837767947787419803),(1822,116560715554874),(1825,927842140230459543),(1826,8523251547150365376687),(1827,81919321194564),(1828,21103583714416332946942206356913963012),(1831,117110539198617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456790 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c2988cdd0c41 0xe1c51f8d15171e 0xbfc1c98b531126 0x2304473891b18aa) (w 0x27c453a83a9076a 0x195c2fe89a31c2a 0x1bc41fa86ed0d3a 0x345c45d43b59c62)) (q (w 0x112c21683a907a2 0x12740de8127024a 0x142c28989dd1896 0xe4c5d1885313aa) (w 0x24544b9899d1882 0x1fc449188e11c16 0xbe417583b51062 0x65c05780111c62))) (q (q (w 0x1bc416783f50d3a 0x3e607c80d70dda 0x254c26b8ce118e1 0x257c4b687eb0d32) (w 0x1bc434e83f51396 0x3e405780d70dda 0x4963798290815f 0x1bc2047c319011d)) (q (w 0x21c441c87f9024a 0x23d449085fd13e2 0x35c49689190ca6 0x3e405788e50022) (w 0x3e66f986ec815f 0x1a4c31182a70dc9 0xee42d08966824b 0x8d402289eb07aa)))) (q (q (q (w 0x14b450e808f0432 0x17dc18b83931086 0x6542018ced11a2 0x245c09282c90bde) (w 0x21b441a87f511e6 0x1a7434f86ab07ea 0x2b3c37686f113e2 0x130c334412781f2)) (q (w 0x7ec3a8878704f2 0x113416486a70d4a 0x49452186ed1bca 0x188c56886f310ee) (w 0x23c448f89150d0e 0x49c43488310fe2 0x3e41d18acf0b16 0x2bc06b80110ca6))) (q (q (w 0x21b41488916824f 0x1bb4378869f1b6e 0x27c465f89a31c2a 0x35c0578127159e) (w 0x32841ed8de4832f 0x1a1c37981251486 0x1fc4478891f11c2 0x2b3c0cb88691062)) (q (w 0x194c06b80af024e 0x35c05780f90022 0x189427686948023 0x23c421802e815f) (w 0x3ea07cc39301af 0x2f1436d4127803a 0xbae00d8c64832f 0xf3216cc2d90791))))) (q (q (q (q (w 0xa3421043a9863a 0xed61398d630f96 0x9ca1e1cb450dc5 0xf340d8815b12a6) (w 0x1f2c147831d094e 0x130a22ac96b145a 0x9e433286690d42 0x21bc6ee87ca892f)) (q (w 0x1b1433b856f1b56 0x1694516806916ba 0x1f2a24ec5a3099e 0x387c3e5450b93ea) (w 0x34f2298c59f02c6 0x142a141c2830416 0x5ac03b84f516aa 0x32bc0b5895319c6))) (q (q (w 0x142e1d1880110f2 0x17f46f583230dce 0x31242d68a2f1256 0x15860088925115a) (w 0x2b64349850b18f5 0xc8c2b0865311f2 0x24ac49285fd1bd6 0x142e00885ad145e)) (q (w 0x28647c80a1130d 0x24c448e83b70a15 0x32ba285c011120e 0x28bc52182a70b92) (w 0x2d144958deb0c46 0x21e4483850b08aa 0x24c449285fd1002 0xf9419183a30022)))) (q (q (q (w 0xa1c29883cc8a17 0x28bc495815512a6 0x16b42e78ce114ea 0x32ba2b0c9250bfa) (w 0x36c451784eb0b8a 0x24743728623054e 0x158422a8b451256 0xc8c18883e50a16)) (q (w 0x24942fe880110f2 0x142e1d180111262 0x80422987c903b9 0x23e432988ad1b5e) (w 0x200443c8c3f08ce 0x17f46f588c31082 0x294c11e41dd945e 0x2f34253818502c6))) (q (q (w 0x24ac0ee8de30812 0x24bc48e8a75145e 0xe8c49889250bfa 0x16b4008850b1186) (w 0x16b4008893114be 0x81c1e083cc847b 0x10840c585310f96 0xf9c34c828719c6)) (q (w 0x241c67085cd0786 0x4449885ad047a 0x81e34b8b548317 0x11545168d330f96) (w 0x1a8c54e423d92d6 0x7ec5578b230cd2 0x24746d884570c46 0xe8c2fe880110f2)))))) (q (q (q (q (q (w 0x24c44958873168a 0x194c2d184bf11f2 0x230c0c5823d1b5a 0x4449285fd0a16) (w 0x8f623889ea8317 0xf065de8d8d12b1 0x2ed44f5851308f1 0x114c1e0821d843a)) (q (w 0x22b424984b10c4a 0x1df437188410caa 0x200443c83d91472 0x267449285fd1bd6) (w 0x2821e1c91d120e 0xf441e186530732 0x16fc54386e71186 0x24942fe8907123a))) (q (q (w 0x440c588e91262 0x3bc2c0856c8143 0x108410987ca8843 0x1b8c495868514a6) (w 0xbdc1f78a75145e 0x17f42d685cf19c2 0x17c32a8931124a 0x161c68342138022)) (q (w 0x11564a9849c8843 0x19a421a83a70db5 0x1c443bc829f08ba 0x36c437286e30b86) (w 0x200443c8b451256 0xa7e48e8931133a 0xa7c1e28d3b08a9 0x29d4624856f01ee)))) (q (q (q (w 0x22b402f84930426 0x24c449285fd0caa 0x2842a6818b11d2 0x294c6a3429f8022) (w 0x28bc1f78d2b1256 0x17f42d685cf19c2 0x1f7c2d243a78732 0xfbc3164467958e)) (q (w 0x3494495895308aa 0xe9c2b780f708ce 0x2840c589310732 0x17f414f865314ea) (w 0x18b222ac011124a 0x1a145a285ad02ca 0x11544618ca1150e 0x28414f865314ea))) (q (q (w 0x17f4498818b11d2 0x358a050c011124a 0x2acc4e8840b0bc6 0x1f2a0b2c31107ca) (w 0x254c0c5ca5304e6 0x2acc0b2815b02c6 0x7720b2c31107ca 0x24ac0b288c3070a)) (q (w 0x241c2df8a75145e 0x4449285fd125e 0x197a0b2c3a30142 0xf942b081dd94ea) (w 0xa7e49285fd0622 0x5542f185e50769 0xf143428d3300d2 0xa7c4618dad190e))))) (q (q (q (q (w 0x24942fe891d02ca 0x4445689310142 0xf0c37341658caa 0x247447489070b7e) (w 0xa7c10981dc853f 0x17f432a816511d2 0x5960088931124a 0x62a0eeca530f95)) (q (w 0x15bc6d585e501ee 0x84e05d80e48317 0x3441988d991185 0x1b9c2ae81f307a2) (w 0xa7e2df8459130e 0x2d9c10481dd1255 0xc444e38d251b56 0x7762fe8399074e))) (q (q (w 0x1ad44e5895f0f95 0x1e1c24b415582aa 0x113416481fb0ea2 0x24ac6d88c3f0c46) (w 0xaf42058155168a 0x162c2f185e51ac6 0x1bcc2ea880110f2 0x23e449885fd123a)) (q (w 0x241c0ee88c30746 0x24c447c891d053e 0x62a0aac9250bfa 0x62e2b780f712a6) (w 0xf44133849b0e45 0x2d1431186e503e6 0x15407b8b5b0316 0x360c2b785e30bca)))) (q (q (q (w 0xbe42fe8399074e 0x38d471b8cee8317 0xcd40fd8bcf0176 0x77617f83d71312) (w 0xe1c2078b531129 0xaf40ee83751bc6 0x162c2f185e51ac6 0xb2439987511186)) (q (w 0x30fc52186db0b5a 0x230c1eb82ff150e 0x5544748ad10316 0x247453a829f120e) (w 0x24c40b2865311f2 0x17f4497880110f2 0x2842ea8011124a 0x28657a8dda8023))) (q (q (w 0x5560c38189068d 0x2ba20b2c37b0df9 0x35d20c3c6ef06a2 0x363c6da4189845e) (w 0x376a0c5cd830842 0x16146c1818b08c2 0x1b94194894e8317 0xa7e36c855683bb)) (q (w 0xe9e16b81e70491 0xed645883871105 0x85a1e1c10d0085 0x24a210bc61509ae) (w 0xd5436d43c588d6 0x254c67a43558c66 0xa0e1f5828288ab 0x119e61b83d718b1))))))) (q (q (q (q (q (q (w 0x36e224bc2f30859 0x8241a6449d8732 0x6d40a444b18732 0x135415841ab8356) (w 0x14c61db85a48a17 0x38622b0c5fd1175 0xddc45f456589d6 0x16765ed88c286ef)) (q (w 0x8ea2cfce1311b5 0x23e211dc30f1ac2 0x9222d0c90708b2 0x295c47c462d85ba) (w 0x3140c080fa8cab 0x961c18024818b 0x3ee71387d70d01 0x38d233ac1f30699))) (q (q (w 0xe7c4bc4677816e 0x136622084d88d87 0x38ea362c3111869 0x137c65946cf834e) (w 0x1b4604e8c3a89bf 0x2d2237ec6171625 0xc3c12c471b8482 0x1cee3098a4c84b3)) (q (w 0x7da3a3c2ff1bad 0x90459441f78c12 0x1dde3028d968e93 0x2c223c9c0971a81) (w 0x299467d47a380e2 0xd9e18883668f53 0x8ea1ddc0a70775 0x2f8c571423b871a)))) (q (q (q (w 0x1ec63528b908f5b 0x293a297cb850a5d 0x2e1462247b9970a 0x9661f682588f97) (w 0x1c3a3d1c3f10f45 0xac0ee470f8d4e 0x3842e0855683bb 0x6c00c87ba8faf)) (q (w 0xb4c12447bb802e 0x1152169c27104da 0x257a22ac4d51992 0x1bc437683f50d3a) (w 0x1f860e085f28fbf 0x28e402681fd04ad 0xc5c1b542578e0e 0xabe15782928fd7))) (q (q (w 0x326403b815b06cd 0x200e16b82688fff 0x209e35a828d1b35 0x5841e682071931) (w 0x209c6cd86b30032 0x81e1888617051e 0x11ba413c4091711 0x44c502446f89fe)) (q (w 0xc5c2098a229057 0x12e422189829087 0xb4e10a82d28887 0xf12478c2ef04dd) (w 0x24ce37386e50d0e 0x22f24a5c11b14c9 0xb641e6494f8d0e 0x254636e837285b3))))) (q (q (q (q (w 0x9ba4b3cc0b1245 0x29ca11ac2ef046a 0x2354449896d86f2 0x230446a82fd1182) (w 0x20d4436895c92eb 0xb7c34149798fea 0x272e02a82709313 0x19024f3c2b70429)) (q (w 0x1902291c5230a3e 0x168a49dc6471276 0xee604e809b0772 0x27be30886131299) (w 0x27d600d80191299 0x191a49fc48b127d 0x19f2022c045008e 0x22724fec2870d32))) (q (q (w 0xabc1e7489d8402 0x14942948640855f 0x281650f8018879f 0x264049831f055d) (w 0x6360c68822943f 0x148e29184451275 0x188235ec6bd18ed 0x2aec6364a23886a)) (q (w 0x29363428d2c9497 0xf32527c6110dbd 0xc442d383eb055a 0x249c343892c87d7) (w 0x294e0e48abe8b4f 0x24fe308893f0035 0xaea53acad711bd 0x96e179842d04b6)))) (q (q (q (w 0x29f64608c871155 0xbd413882b70da5 0x2a7607a834c9503 0x2aee17a820d04e1) (w 0x112255fce370761 0x13942f84ac38902 0xe7c59344e589d6 0x22045d7887e958f)) (q (w 0x2b2e4f6892290ff 0x2122177c2ef0ac5 0x8d22b1c84d174e 0x4256bc39700a2) (w 0x161c61e4ae38c9a 0x2bd63288cd695e3 0x3212583c45911e9 0x19a2584c6130466))) (q (q (w 0xab41494b0f84f2 0x2c7e29686d29627 0x922593c6131045 0x90a594c6c303be) (w 0x1fbc3214b4383ce 0x183c4bf850b1662 0x5c4fa450b89aa 0x2d26225855c93eb)) (q (w 0x6c00b80190f7d 0x2d560a88e348f7f 0x2c3a583cb071205 0x32844574b0f89be) (w 0x1b745ab4b5b918a 0x2d762a0891296af 0x2e260f98e0d01f5 0x1b6c3888bb71859)))))) (q (q (q (q (q (w 0x290c2b2832907be 0x7ec43985ff145e 0x34c19b4b918ce2 0x1da5d7c3870606) (w 0x13e45d9cd3b1b0a 0x2b2425d84b90396 0x10b25ddc39f00a2 0x264176826f0936)) (q (w 0xda41244bc5813a 0x2f165e2826f085a 0x2f6e2428537096d 0x1da478c23711e1) (w 0x13e45efcd3b092e 0x120407884bb0972 0x6d40e480931592 0x14457285850212))) (q (q (w 0x2792084c651073e 0x12ec07a851d0886 0x42453284851776 0xe7c028865111e2) (w 0xbcc5e241098b0a 0x38b422f8d3b00ee 0x6424189828887 0x147601082091412)) (q (w 0x38b4221847f0971 0x3d407881310a3a 0x4242c2839f00a2 0x11fc2ba894c8213) (w 0xbb43618209021a 0x2992176c5851776 0x4245dd82ed0906 0x42632981110b0a)))) (q (q (q (w 0x62610481890031 0x6246df81090af5 0x1441cf814701d6 0xbb60848ac70392) (w 0x144176865316d1 0xbb40848a0085db 0x15f423f83628887 0x72417684430312)) (q (w 0x1440a38ac701d6 0x9ba084c109073e 0x51e1cf80511652 0x4220c4c6dd0891) (w 0x13fc36941098b0a 0xbb629e8bdb0d6e 0x365436182330429 0x14408482f9073e))) (q (q (w 0x96c2c281aa86c7 0xd8c15b82ad056a 0x365436183d50392 0x1441cf88f105f2) (w 0x9b4179821484b7 0x1fbc4c4421584de 0xd8e30686da856b 0x244448d85af1209)) (q (w 0x16d43f044439492 0x183611c89948a3b 0x23da3f0cd2b00ed 0x33642ac898388b2) (w 0x2444343890c9313 0x28265a289309403 0x2352563cb6111a9 0x30c0c64ac989b6))))) (q (q (q (q (w 0x2e464640c39046 0xcac63f86da8173 0x1c0c39480b901c6 0xaac0bb84ed1472) (w 0x150466d86e30aaa 0x30140888d5a8173 0x3742ab418d941e 0x15d40db893a8657)) (q (w 0x19046c089ee95cb 0x434502804293df 0x16fc4984b298222 0x2f846cf4b45920e) (w 0x10045688a330dce 0x8c53886f115ce 0x6c3ca8775006e 0x17ba5ddc0170032))) (q (q (w 0x2b4416489d5162e 0xa4465742c99746 0x290c3528c8703fe 0x1e7457586870ce2) (w 0x1924325864f0bf6 0x1bc43768ad10d3a 0x25343dd85d51746 0x11c53283d51332)) (q (w 0x6c3ca8775006e 0x30da5d1c0170032 0x154c0f983311b32 0x15542ae83d101a2) (w 0x8c53884590dce 0xcc600b80190036 0x1e6461b85cb0f3d 0x17542eb8b23133a)))) (q (q (q (w 0x106c49c852f12b6 0xaac3488ba30e9a 0x1b8c3738be10f7e 0x1e543ba8037145e) (w 0x6c00b87a50662 0x1d32297cae70032 0x2e8e35485cb9746 0x1ab22e5c41b0b95)) (q (w 0x1b9415389850ce2 0x22c4ad87b30d26 0x14bc2e185c51272 0x1e543ba803715ce) (w 0x1e9419885cb1746 0x14be00c801b002e 0x1bc42e5c5d51299 0x6c00c80170f4b))) (q (q (w 0x191632786449747 0x127a5e2c9d913e9 0x28e44ef849f8b66 0x1eec6188ba50bde) (w 0x15f43d485810e9a 0x29945df851d0046 0x11c3ca8775006e 0x1a7400c801b002e)) (q (w 0x26e42eb86ed059e 0x17ca5dfc2fd1986 0x2c8c5edcbe110ae 0x2efc40585d70b66) (w 0xbc60c82fd1986 0x179c37683f5059e 0xdc2c585d71372 0x358c00d8019002e)))))))) (q (q (q (q (q (q (q (w 0x29c45ed4bbf85d6 0x1bb43788a11059e 0x11c01b8a650baa 0xbac00c801b002e) (w 0x2c8c66189f50f6e 0x358c0178c1913be 0x6400d8c3705d6 0x2e8a4fac2fb002e)) (q (w 0x27d46b18bed87ea 0x1e7400882d293eb 0x1041e382870dbe 0xe7c61b8bbf0f32) (w 0x5c01789f50f6e 0xb4e32b80190036 0x5c3cf846715bd 0x99a604c01b0032))) (q (q (w 0xb4c14982f3055a 0x5c02083d5078e 0x1edc1cf801b0032 0x2dc66a42d393ea) (w 0x30244a283fb066a 0x330c169879f08ce 0xdc0178c1905fa 0x6c00c80170f2a)) (q (w 0x358c5f68d63186e 0x6400d80171016 0x5c5f6802e85a7 0xbe6b1801b0032) (w 0x34413384230281 0xf44199833503e6 0xf543db82d3073e 0x6400d804114ca)))) (q (q (q (w 0xbc60c82fd002e 0x32fc51c42d3986e 0x17bc0f9833307ba 0x277c354826b1646) (w 0xbe4322874d0022 0x1043ba803707aa 0x1e6465e80470f2a 0x6c00b8019177e)) (q (w 0xbc60c82fd163a 0x1922211c2eb1ac6 0x1efc34f874d0c9e 0x11c1ea869d0846) (w 0x358c00c801b002e 0x108c5e28d628847 0x203a169cc3705a6 0x30dc169837b005e))) (q (q (w 0x286c00d8019002e 0x277c727833085a7 0xcc616981090f76 0xcc43cf852f1289) (w 0x306412581090f76 0x6416989df005e 0xbac6b180170036 0x1ea400889ac8663)) (q (w 0x1a744dc85d50f32 0xf544a283fb152e 0xbc60c83990082 0x5c00d801905a6) (w 0x1c8a020c2eb1ac6 0x2eec1fa8b67039a 0xbc60c83990de2 0xcc41758d6313be))))) (q (q (q (q (w 0x1e7c19186c507ca 0x6400b82d30082 0x6400b85cb0036 0x183c419402f8036) (w 0x6c00c8017008e 0xb4e50b83728083 0x2c12198c4390989 0xabc0b3807107da)) (q (w 0x6400b8c370d8a 0x312416442af8036 0x1bb437886ab185e 0x175417580490712) (w 0x28444a687bb0f6e 0x1dd401b8a65131a 0x6c00b80470f2a 0x358c0178aeb0032))) (q (q (w 0x26d402f40479436 0x29bc3758e0485d7 0xb4a1f6c6d90daa 0x144431a42d38812) (w 0x358a211c9f10d52 0x108c55044679746 0x306411184010806 0x1e5401b83f50f26)) (q (w 0x2bac00d8019002e 0x5c3d28d63005e 0x14466b180190036 0x6400b885f0f3d) (w 0x30dc0178aeb0036 0x172e169880e8a5f 0x1aa43558aa10806 0x1e5401b8a6507aa)))) (q (q (q (w 0x5c288852f08ce 0x18d66b180190036 0x2a8420282230845 0x171c51b46458ede) (w 0x157c0fe87b70e22 0x18c4407824f0daa 0x191411084010582 0x119c31a86ed034a)) (q (w 0xe1462e852f0746 0x29941ea8511186e 0x358c3ca8775006e 0x8c50d802f15d6) (w 0x6400d8017008e 0x2bac7118d6283fb 0xf542e54221805e 0x6c00c801714ca))) (q (q (w 0x119e2df85e08583 0x1e8405a8cd90aae 0x181c382835d0df6 0xfb453784230dae) (w 0x884160837f0446 0xdc37581a5176a 0x2bac6b187950eea 0x11c0118a1b005e)) (q (w 0x7f400c801b002e 0x2d453885568443 0x1824303835d0df6 0x1dd401b86d50dae) (w 0x29c42aa45118046 0xdc36d886b0862 0x8c11186330eea 0x2bac00c801b002e)))))) (q (q (q (q (q (w 0x7d41dd455f805e 0x4140248aab04aa 0x2ff42a1835d08f2 0x18cc29a855f0db2) (w 0x11c01187750a22 0xdfc0fe89910e5e 0xdc20189390446 0x6c00c80170f2a)) (q (w 0x8844f886ed0d56 0x286c6b1802f15d6 0x5c53283d50b96 0x119a0fac0190036) (w 0x1c142aa87a10b6e 0x21ac1aa81a30862 0x38141af83ed0dae 0x1aac160837f0446))) (q (q (w 0x7d437786f113a6 0x358c3ca8775006e 0x8c50d802f15d6 0x6400d8017008e) (w 0x8ec407402383fa 0x8c3cf852f1c42 0x286c00d8019002e 0x202c6b1802f15d6)) (q (w 0x8e00c801b002e 0x1d3201bc4e50aa9 0x10634e80230082 0xccc0bb82ab1945) (w 0x1e4c4074047866e 0xfd442f83fb186e 0x6400b879f1746 0x7d60178aeb0036)))) (q (q (q (w 0xa640bd8565195d 0xf1c1498a43145e 0x1c042fd879d0c1e 0x8c3a687950eea) (w 0xf9436283a313be 0x6400d83f503ea 0xaba00bc017186e 0x1ac434e87bf155e)) (q (w 0x7d41fa86ed0baa 0x5c34e80230e9a 0x2f1200bcba313be 0x1a3437140198082) (w 0x1b92011c5c70037 0x1efa020c68f07ba 0x2bac00b80191482 0x5e6b189df005e))) (q (q (w 0x1bc200cc4ff0acd 0x20620fac6ed059e 0x7f601d803d00da 0x1b54371865d0b21) (w 0x5dc5c342218b66 0x7ec00480310666 0xabe4db8b948477 0xc2437d84c116e9)) (q (w 0x3dc03b42c1860e 0xd561c88b9e8613 0xf3a1eacaf5002d 0xfb604e8ab717e6) (w 0x380a233c60f1851 0x12145a645119b9e 0x22bc37a88968a5f 0x1ae435b80168abf))))) (q (q (q (q (w 0x8e432784668b97 0x1b4c278867a8bc3 0x181e358860f0d2e 0x190428c8c050a7d) (w 0x181c358860f0da6 0x32d228cc64f05f2 0x244c00b8d7119be 0x142a304c91d1606)) (q (w 0x244c30483ed08aa 0x119c32082331606 0x1784358860f1096 0x1464342864f123a) (w 0x1ac45fd43ed9262 0x193c35e8c9f093a 0x15413644558c1e 0x2fec2248ac30c7e))) (q (q (w 0x9b630786bd09ee 0x118403b80551419 0x19b4320450b89fe 0x9c402a84811586) (w 0x142c136807705e6 0x3bc3078399008a 0xcfc18980f701ea 0x25400b426d88aa)) (q (w 0x1afc3204095812e 0x3d455d80550902 0x1141cc8bb300ee 0x1a6c18a83130dba) (w 0x272a04bc64f04da 0x2b0c2b780f5067e 0xbe404b84f70a02 0xc4c36e80450732)))) (q (q (q (w 0x142a04bc64f062a 0x1a6c5d980f5067e 0x114136809709fe 0x1b7418983150c9e) (w 0x34ec3f040458732 0x293a04bc39916ce 0x24c04a426d808a 0x355204ac26d0127)) (q (w 0xbe4134426d9ac2 0x369c04a42f38c9e 0x25c27f85011b56 0x6e45694045808a) (w 0x15e42438588812b 0xe0446b44558afe 0x103400b450b912a 0x182620683c68a33))) (q (q (w 0x11220c4c1890689 0x5744e84635891a 0x123c00b83e5081a 0xf3c49d46419ae2) (w 0x197615b82108c8b 0x19b62bd8ae50aed 0x237a346c4610965 0x1bba34fc8cd152e)) (q (w 0xea21fec6ab07fa 0x5540e643a9851e 0x7364b5809282ab 0xf22362c2fd12d9) (w 0x24d469f47019a66 0x1dbe0ba88568e9b 0x27323bac41319a5 0x1aec4aa47938726))))))) (q (q (q (q (q (q (w 0x1e6618883cc8f2b 0x114637b845112b5 0x1e762fe86030455 0x1e7e35986b5002d) (w 0x4b409780b501cd 0x1546548a528f43 0xe4c10a841105e6 0x8411c864f05f2)) (q (w 0x191c24086430b96 0x1e9632782390c22 0xe3c187897b1aa9 0x8e432786110f4a) (w 0x34fc6b2897a8f4b 0x1ea611c864f15c2 0x1e945fb87b78726 0xc7e18f80928f4b))) (q (q (w 0xc5463384410125 0xc5404947bb8622 0x2d2425b47bf8626 0x1eee18987ba8fc3) (w 0x202e43e8317173d 0x1b4a407c687114d 0xe1c4054425884a 0x2dc42048375112e)) (q (w 0x202c02f889a9017 0x44c56d87489017 0x241a3a4c30f01b6 0x454021483396ba) (w 0xf240f682928087 0x24a08ac18513d2 0x184429140cf819e 0x148e2cf890683db)))) (q (q (q (w 0x167e4508541113d 0x5c087841116fd 0xc546b88c80821f 0x12345964315861e) (w 0x1844309809290af 0x1b74189831490d7 0x21f6338892a862b 0x15c449ac5cb0c91)) (q (w 0x21aa2b8c5a3074a 0x2472435c6dd159a 0x10b24a6c91517fe 0xda46a843f187e2) (w 0x357c20886470c8a 0x19b6246866c92ab 0x1ab2086c10d1a9d 0x36a24b5c085010e))) (q (q (w 0x7ac67f496d81ea 0x18824d6c6dd06de 0x26de36a86e30a9e 0x24a18ec31d063d) (w 0x2d1448e415982b2 0x2a945978092863f 0xfc61cc83f09397 0x224c4558d4d11ed)) (q (w 0x7600e816693bf 0x24a00fc01f02cd 0xc6c04940b38166 0x31e063809282cf) (w 0x24a0b1c1630125 0x3b404940eb81d6 0x3a6074809281db 0x24a08cc1190125))))) (q (q (q (q (w 0x55c049415d82ba 0x24e077809282af 0x35dc077c31902cd 0xc6e187835482cf) (w 0x287a1aac3170ee9 0xc64415477582ba 0xb4e1a782d29057 0x67e0cf81a51bf9)) (q (w 0x27d630886131c59 0x188c31081fb08a1 0x1b640cb44519302 0x36419b4a0d8daa) (w 0xaac4d84a118606 0x29b43128da31762 0x2e466c49b1870a 0x19be2ed866e8173))) (q (q (w 0x285e2ed8ced0be5 0x15620e1cced0385 0x32fc7244a1b81b2 0x293e06880ce943f) (w 0x318a532c56516f1 0x2362538c1fb141a 0x1efc36f4aa594ae 0x2ade5998092955f)) (q (w 0x322445881091105 0xd3c472837b0702 0xbe45a886d29577 0xdec58c4ac38c9e) (w 0x1aa44d24acd85fa 0xdec17e8cc295a7 0x2c160fd862495d7 0x23944628a8b1bfd)))) (q (q (q (w 0x33b40e24b499162 0x129406f804a838b 0x28e427784e90aba 0x80c0fd8bbd0e0e) (w 0x1b543128a2b0402 0x4c4624b5d88b2 0x26c43fb86b11136 0xa124d8c2ab11c2)) (q (w 0x28e440e862503f6 0x31fa142c8550fba 0x28e414286d51436 0xa163ee8855103a) (w 0x17ec2fe86931361 0x21cc312862911c6 0x1f7442a82850406 0x170446f428591ca))) (q (q (w 0xdaa4d8c0e10aba 0x37ac4734a1b92f6 0x2dec46f4b878daa 0xa164d88285170e) (w 0x237a4d8c69111cd 0x26c447386e30b86 0x27c43548cd09363 0xd5c5668a1e93e3)) (q (w 0x17f44f8841b187e 0x2e8e59188de970f 0x30b40088b1f0bed 0x2c7e3ee885511ba) (w 0x2c7c5db83310b31 0x267c3c3822913d6 0x1e7c5d187111472 0x33b457581a5033a)))))) (q (q (q (q (q (w 0x215440e8b87032a 0x1b9c61f86570fba 0xbe420d86e50d0a 0x239447085fd13e2) (w 0x177c2ed8c2c8663 0xcc43788ba3143e 0x37dc10081fb13e2 0x207447085fd0c4a)) (q (w 0xa1419187dd10aa 0x239c3738c3f1362 0x2774090835c8663 0x7ec49c822b13aa) (w 0x1fdc5758c9711be 0x23145458b4906f6 0xc8c40e824b0bc2 0x1c444cf895b0c56))) (q (q (w 0x239461f87dd10aa 0x37dc1c28c94963f 0x2d2619188e51136 0x178458f8acd1189) (w 0x26c447283311692 0x2d41ae433191ce 0x18946828c7f0f3a 0x141c46c479d86f6)) (q (w 0x220c4ea804b141e 0x28e440e8c7f0202 0x3fc03387910e16 0x1c444cf822b06ba) (w 0x141e31587dd10aa 0x18843708be111bd 0x24e43ce81fb0a0e 0x2a2c1bd8aeb192e)))) (q (q (q (w 0x207412585e1118a 0x267c4ad8a390646 0x215419883df0e22 0x239461f89b10fba) (w 0x13f4234450791ce 0x325c4ea88de88d3 0x1f7442a881d15d6 0x1c74607479191ca)) (q (w 0x180c63f80d30f22 0xe143128d050dae 0x18ac283889b1bee 0x267c51c8323103a) (w 0xf7c38a875f0e22 0x30fc4d888550662 0x141e3ee88e711ca 0x29ec23c849300a9))) (q (q (w 0x44238843b04e2 0x8a446e839313d6 0x1b6c5758bb7118a 0x7ec1948a1f05f2) (w 0x27c40f98df70402 0x23842fe841b0c4a 0x1c444cf89910a0e 0x215440e833107be)) (q (w 0xa1446d83230fba 0x239c4728c3f1362 0x1a1c473428591d2 0xa1614288e31672) (w 0x7e06481af003d 0x251c00f81af0039 0x9641c68409139a 0x7e1fd8818803b))))) (q (q (q (q (w 0x223a194c2f700ed 0xe242d343318d0e 0x1e4645588930a0f 0x1e441988507101d) (w 0x1e466b0831a8a0f 0x5a3cec30f1b79 0x37ca4d8c40f0822 0x26e437789110e92)) (q (w 0x282448d831b07ea 0xdfc2d34b1f8a0e 0x2c7e4558b1f158e 0x23045a4c3850b4d) (w 0x23ca58fc8ab163e 0x1a1c4804b878d0e 0x203c5a4894e9747 0x287c48f4b49963e))) (q (q (w 0x2ed6343869310da 0x2aa25ddc687122d 0xc6c06d8ce703be 0x2b1c187850706ea) (w 0x2c7c40785a706fe 0x112c5a54aa99692 0x34407585590c72 0x15c28d81410da6)) (q (w 0x28042a08a0f1aa2 0x36c0898749047e 0x358456d85cb0d0a 0x2e8c20e841f1552) (w 0x2b1c187841918e6 0xdd440785a706fe 0xc6c58f85071692 0x2d242d3837f158e)))) (q (q (q (w 0x5062838b1f101e 0x141e343869312f1 0x1b4a31cc2f90da5 0x123c5944a0f8b96) (w 0x4343224aa9891a 0x4362bd85770222 0xd8a58fc20905e5 0x281408c4363860e)) (q (w 0x2ca6246848f0236 0x2d262e588570231 0x247a5dfc5b70171 0x178c00b4bc58d0e) (w 0x63c2e94bed8bca 0x141a0c7c097093a 0x2b440fa85f319da 0x2fce5dd85b30bae))) (q (q (w 0x21b43fa829111c5 0x2fde3438691106a 0x8d457a84a90da5 0x6d400b85cb05aa) (w 0x59c3268ae11a7e 0x1a141c982391a1a 0x14ec20e86d2846b 0x2542e586490936)) (q (w 0x1f8216ac64d090e 0x17c44a7852d01be 0x17545dd85bf136a 0xcc44cc857f1746) (w 0x19342438bf500a6 0x8d634282d5046a 0x291411a811b1691 0x8d65c3864d090e))))))))) (q (q (q (q (q (q (q (q (w 0xb564d78aff1401 0x282434e8d6d0c7e 0xb5224dc5cb0236 0x126c08d80ef091a) (w 0x2eec50485cb0d3a 0x9044a88b1485ab 0x112c07e82848937 0x2d5c07783171696)) (q (w 0x80455542858dba 0x12a610c85a70662 0xdb41b9880f072a 0x8d450482851ad6) (w 0xb542bf89b5129e 0x35b4254880e850b 0x253c11a8d6b15b6 0x88447144a9936a))) (q (q (w 0x2d5c18b80fd0a22 0xa1400b8a090952 0x253c24d8bed1402 0x15fc5dd85d5136a) (w 0x26e4500422185aa 0xfd44d885e31412 0x8862bf8bbb0442 0x17ac142c1f50a0d)) (q (w 0x282437381bf09de 0x5cc21683d11776 0x4ac09682e5037a 0x5c024850504aa) (w 0x50410c836506d2 0x4c3258b15101e 0x44c08c83310c22 0x8d411080ff0236)))) (q (q (q (w 0x192a009c2d50e76 0x1cec08c83690c22 0x8866af8012837f 0x3bc110811b0951) (w 0x141a1b2c013091a 0x13a40cc849b82e6 0x128c4e986f1025a 0x169c40780491a9a)) (q (w 0x44c1ba864f0662 0xdac15e80ff1652 0xd9438d801706e6 0x3bc2478471046a) (w 0x6661108013091a 0x30bc27489db0935 0x1246a684a3025a 0x193c19885a7101e))) (q (q (w 0x3fc594811306ea 0x5c1b9836b057a 0x123c23882350e36 0x884009848d01de) (w 0x33e425141998332 0xcc21b2c04904aa 0xdd4342836515b6 0x46c1b9821906da)) (q (w 0x11c416a823501de 0xdcc11c880f0c76 0x3bc11081990236 0x4e5048013091a) (w 0x666292851f0b45 0xb22110c2010e39 0x17644c586ed0d26 0x34c211ac07d0106))))) (q (q (q (q (w 0x18440b142c9906a 0x27441e386df0512 0x28041e881830622 0x26744a785d70dce) (w 0x141c5668ad10b8a 0x2b1c3488bbb046a 0x19345c3880f0026 0x2eea16ac64f057a)) (q (w 0x2b1c16a836595ce 0xb2216aca090026 0x176c28380590d0e 0x126e4e986f10d22) (w 0x1641ed8bc10591 0x60c1828cc30a0e 0xfd42058a0913a6 0x18ac34882bd05aa))) (q (q (w 0x193c0a08013158e 0x105e0ca841685ab 0x2dbc10f8d311411 0x1a1c41a886d082e) (w 0x4c563862b0306 0x193c407814105aa 0x391c5d1441787ea 0xcc41cd8e4f069a)) (q (w 0x187c4a7804907ca 0x1b6417e825503e6 0x325c10f871d0586 0xd94563421f970e) (w 0x87c16442c38026 0x4c563862b10da 0x28241fa82c30dde 0x203c0a0864d082e)))) (q (q (q (w 0xa121b2c6870c9e 0x2824142c69115ce 0x14140098ac715a2 0x175c50444179776) (w 0x105e5008bbb082e 0xc14377821f0305 0x2eea10fcc970802 0x12a65008a090bae)) (q (w 0x19642628835180d 0x16542c9843d0a1e 0x1642dd86e702de 0x1b845db8a92887b) (w 0x253c69782fd0476 0x2af43888ba31c9e 0x1a9419887f50d26 0x20c4ed8513162e))) (q (q (w 0x60c21e850700fa 0x1a440fa86ed152e 0x2e1c0098ac70c56 0x193c40781410c9a) (w 0x105c00b81951402 0x20e50484a905aa 0xf7c28382351775 0x5844a3894f1a5e)) (q (w 0x100c10f83650d22 0x2e1c54b81830de2 0x193c40781410c9a 0x20c5048013158e) (w 0x5c2828a28846b 0x18ac41a886d046a 0x1bc420186ed043e 0x203c0a0864d05aa)))))) (q (q (q (q (q (w 0x4c5638a090c9e 0x35bc0b142358d0e 0x5844a344179a1e 0x141c2ec8bba887b) (w 0x10f44a78d2f07be 0x65416483fb0306 0x87c1b2862b0d22 0x203c0a080831412)) (q (w 0x4c563864d0c9e 0x8d6343886d046a 0x123c1f28417128d 0x2eec5668bf7129e) (w 0x141416185070592 0x21b411a8017127e 0x1a4504821f0d0e 0x50416a83650106))) (q (q (w 0x1a14327864d101e 0x4c563862b0d22 0x184c4ff8a0480d3 0x20e2e5885702c6) (w 0x14f45a884fb0b51 0xc741e48d33084a 0x1a42e588570106 0x18e4121421f8d0a)) (q (w 0x16ac32486130a2e 0x20c5f6848f13fe 0x87c20580170b96 0x20e34280690026) (w 0x1b4c10fc53b002d 0x172c17c8af5046b 0x90c0a08b6e8487 0x172c24386490432)))) (q (q (q (w 0x60c5638a0907f6 0x4c34280690106 0xb0e64b849a8487 0xfec5dd862b0282) (w 0x4c5638183060a 0x2eec31582c28593 0x2b1c0c1830507f6 0x13ec2b842c38026)) (q (w 0x5c29f8579046e 0xcc44f7848f1552 0x1bc42ea82c30702 0x2b1c0c183fb0b96) (w 0x1b4c50482c90026 0x90c16482f91586 0x1a42e58a090106 0x175c54b40838d0a))) (q (q (w 0x1b4c29681228487 0x28240418a0105e2 0x172c34280691776 0x28043488bf28247) (w 0x5c2828a090106 0x2f8414240838246 0x48e2eb85b315a2 0xe9216ac013158e)) (q (w 0x96c5a8853f09f6 0xe0417c83310da6 0x4c56386850282 0xd96041809b00d2) (w 0x5841e488570639 0x1b9c16183d1081a 0x2804041806906ca 0x2fb42d2406985aa))))) (q (q (q (q (w 0xe92161c09902c2 0x17944a182c91586 0x16b42df8ba30586 0x1a1416a8a0100d2) (w 0x1a65dd8a090106 0x10f42838b23129d 0x60c2ec83f50802 0x28044a286ed0dde)) (q (w 0x2b1c0ca86910246 0x282434e80830026 0x4e2d38bbb00d2 0x16ec5904069978a) (w 0x2b4451a85f68107 0x17143c6809e8247 0x48c2ed8a1f0bde 0x1b9a04fc41b0162))) (q (q (w 0x33b450f85c502ea 0x1a1c349886d013e 0x2c424987710d22 0x38545dd8a0900d2) (w 0x48e0348013159e 0x7245d48b69002d 0x16140288ad714d2 0x11fc2308af08587)) (q (w 0x2b3c5698a088593 0xd5a16ac0690026 0x18bc377849913ae 0x50450a43659c2a) (w 0x1a7436982f9101e 0x17e40bb852d06ca 0x17140e0899d0dce 0x176c5008bb50022)))) (q (q (q (w 0x38543b886850bae 0xb544368013159e 0x2e1c504841b0d0e 0xd9603481231776) (w 0xbc4214882f0525 0x109436983c705ee 0x17dc5a3852d0022 0x33b43378ac7062e)) (q (w 0x2ed414283f517ee 0x1bb456886f10d3a 0x1a1c16a8a0906ca 0x2e1c70a87710d0a) (w 0x2b3c03481231776 0xc5c60042858026 0x2b9c1fa8bf7158e 0xa141988bbb0de2))) (q (q (w 0x2b3c70a8771176a 0x2eec5688a090026 0x2b3c5048ad300d2 0x1a40918b870026) (w 0x393c4c38ba28527 0xd5c4a7874316b2 0x21b4591899d108e 0x1a1c349850717ee)) (q (w 0x282420d85db0dde 0x1a44318862f08ea 0x48c5dd8b871c2a 0xcc40098acf00d2) (w 0x2e8a16ac293050a 0x60c0bb8e4f1582 0x2c8c4ce86e7129e 0x106c2ed85070b8a))))))) (q (q (q (q (q (q (w 0x2eec5c386911412 0xa1419880690246 0x1a614982d50a2a 0xe4463941238b4e) (w 0x18cc166862e8307 0xa4e23f868c850b 0x1faa166c5c50dcd 0x184408c42d58812)) (q (w 0x18dc2468aae8663 0x31e06386de86cb 0xe966a685ed1555 0x105e07280090ced) (w 0x109630886130125 0x2c9a214c4690ad9 0x1b7430986110126 0x11a60498346887b))) (q (q (w 0x12d223ac2fd12c1 0xc7436f449b89f6 0x26c40cc857e8953 0xe4c3f9836d17da) (w 0x5d40bb812e8333 0x3914721836c8a0f 0x145e11c82688a23 0x6ea2b8c6030615)) (q (w 0x11fc24d45ed9566 0x2864029809300ee 0x16046c1865f0ada 0x126e1878dc280a7) (w 0x12d425e84870021 0x193c00844bd8b0a 0x18c60b089688023 0x22b21dcc3b70771)))) (q (q (q (w 0x24a31bc8d706fe 0x339c5cf4639965e 0x2e231dc30f01b6 0x16dc43c88011082) (w 0x10da05cc9071262 0x16fc4324437886a 0x1604609463f950e 0x16b42b5856f0896)) (q (w 0x18fc42e83d70dce 0x3b411882688c93 0x38d2076c2170022 0x21842c78bb70eaa) (w 0x16b436d82f901da 0x290c34281230c36 0x20143e28ca10dce 0x2b54424863f10ba))) (q (q (w 0xce40fd81f306ea 0x21141bd885100b6 0x19240688335070e 0x3b643883d705fe) (w 0x1d1a31fc08502a1 0x19262c78bb703a6 0x32ea337cbcf19dd 0x1b9c65082ff0c92)) (q (w 0x18fc0ed464987ae 0x5440ce8cef13f2 0xbfc2a880d90db6 0x31741eb86e71942) (w 0x1d5c20b8e350b6e 0x1c0c38a87390e52 0x3b417f8c3f18c6 0x5e465084ef0052))))) (q (q (q (q (w 0xf5c19c83d70dce 0xbfc65081230cae 0x20e463f880883b7 0x1b6c0ed838701a6) (w 0x13bc0148a8901da 0xce437381791942 0x1c0a0edc2ff07ae 0x13bc0768729187e)) (q (w 0x18fe1eb86e71942 0x9cc01781190fe5 0x243c0ca821718f2 0x16b40a6858f02a2) (w 0x2daa017c7030e72 0x38d40068bad0b16 0x30fc38a8757005e 0xde41c188d31152))) (q (q (w 0x2ec31f80e5070e 0x48c32b81db0aa2 0x1a140148a8901da 0x1b9c0bc8ca109de) (w 0x39617f83d70672 0x15fa0a6c37b1199 0x192438840c98192 0x4425741db8b76)) (q (w 0xac07681da8673 0xaa41eb86e709de 0x145a0edc0e51942 0x67c54b44af8726) (w 0xe8c56f80c102a2 0x3b438187390646 0xf5c37384ef0552 0x67e072802b1942)))) (q (q (q (w 0x85c71a80b3005d 0x8c42d381fb1486 0x67c469839304d2 0x22a430d82f90db6) (w 0x2c8c38a87570402 0x2dac48c858b0672 0xac0f980ed05fe 0x16b407282a90d0a)) (q (w 0x32841eb86e709de 0x38d44b98150805f 0x30b439c875703f6 0xe1c58d87030e2a) (w 0xaa401580ed05fe 0xf5c37384ef01ca 0x4640cc419f9942 0xe4c07782690462))) (q (q (w 0x4417c80e503e6 0x16b4091821701fa 0x328434283d70dce 0x105c05d819e8023) (w 0x186c39487570db6 0xcd412687030e2a 0xbfc2a680111102 0x394154802b01da)) (q (w 0xbc1eb86e709de 0x328409186570b16 0xe1c621819e8023 0x222a0ccc3d7110e) (w 0x187c0cc85bf13e6 0x39409186570022 0xbc1eb86e71942 0x290c0cf40118b16)))))) (q (q (q (q (q (w 0x153444483871886 0x6661eb86e70886 0x6644d4882d03b5 0x461eb802f0022) (w 0x20b44d48a4316a9 0x16002807f000e 0x544042819d0cdd 0xbfc5218e350182)) (q (w 0x1c543ab87030e72 0x1b9c27780ed0056 0x39465082a907ae 0xec41ff8150800f) (w 0x1c00481d3075a 0x186c36d800503b6 0x1c0c38a87390eae 0xaa401580ed05fe))) (q (q (w 0xf5c37384ef01ca 0x2d4c47e40059942 0xebc1ba83f5029a 0x171462e8171049a) (w 0xbfc37385ad000a 0x16017801107ae 0x27e40e9858f000d 0xf5c37380e519de)) (q (w 0x144ce891c8023 0x240e98abe805f 0x1ce436d8011000e 0xaa427787030c36) (w 0x24744d48ca10dce 0xac07683d705fe 0x16017800501ca 0x168c3df84cf012d)))) (q (q (q (w 0x34cc1e64007945a 0x58c36e8679099e 0x271a008c6150c2e 0x20ec00b402f8732) (w 0x17ca008c4d50022 0x1efc04b40858a12 0x5361878bd681cb 0x5462b7844b1711)) (q (w 0x6664988df31595 0x183c3258d5d06dd 0x74e07a885c833f 0x76e097839b1089) (w 0x192a10bc4610ad9 0x2a4358864d18a6 0x95410c860f0146 0x258a118c0a70146))) (q (q (w 0x1164252424d861e 0x2144126884c8673 0x8c4438837f070a 0xebe6dd88708463) (w 0x942118c23108cd 0x86410080a70146 0x2aba118c84d0462 0x16b42d98861145a)) (q (w 0x21947188bdd0baa 0x8c4307887504a3 0xec609186e28463 0xd2c1e881230dc9) (w 0x76a1e6c8750462 0x34405180a506ea 0x25e452183d1068a 0x1641188875079a))))) (q (q (q (q (w 0x17403c807b00fa 0xe2409741db80b6 0x21321e6c0a3014a 0x25e20edc1db075e) (w 0x76c0f982310ce2 0x1e403d807d00b2 0x76e43a805b00ba 0xdfc426830f10a1)) (q (w 0xebe0ed8871070a 0x1a1c51586ff01cd 0x17fc36d83cd0176 0x74418a864d10b2) (w 0x28c3e28bf104aa 0x25e41258805014e 0x17403d805900f2 0xebc17d805b00fa))) (q (q (w 0x1efc21782310646 0x159a073c87103b6 0x39c422431588c2 0x74c1a640e790ea) (w 0x290c36d83d10a9e 0x1a1c1d885ff0c42 0x1e44bc8bf103e6 0x1f402e807b00b2)) (q (w 0x76c1d782fb00b6 0xe6c43a80e70462 0xebc5d340e781ce 0x2192073c0e7109a) (w 0x92c2b141d397ba 0x213456a885483b7 0x8641ca80db19d2 0x21d412a822310a2)))) (q (q (q (w 0x214c05380a310e2 0x1f402c805d01ce 0x8c603c807b00b6 0x4b407f87e703b5) (w 0x88c4288219014a 0x214c05380a304aa 0x1f402c805d01ce 0x211403c807b00b6)) (q (w 0x94443640a78462 0x8644d688750df2 0x214c12580db0226 0x1f402c805d01ce) (w 0x21e403c807b00b6 0x21441c2884d06ea 0x29c1c4884506fe 0x360c42e40a790e2))) (q (q (w 0x304c2fc844b0b7e 0x42443a80a50152 0x39e43280a71092 0x21b42fb85d5000d) (w 0x16fc430885d1a4a 0x2a40e985ad0b66 0x21d41878865014a 0x39c422838110a2)) (q (w 0x1e053884906ea 0x16142388abd10b1 0x21740898ba90afe 0x2e1405485d516fa) (w 0xe1c422837b10a2 0x1e4328007109a 0x39e05180a90671 0x3421882050c49)))))))) (q (q (q (q (q (q (w 0x26043c189eb08f2 0x1cb439882190e86 0x20143e281071356 0x27844298323069e) (w 0x174053884901fe 0x1ec02d807d00b2 0x4bc09680b500f2 0x1c05180a50926)) (q (w 0x1c9408341d3908a 0x4bc09687a1016a 0x1640e9885901ce 0x1c0518079014a) (w 0x2d64228323069e 0xf442d686e710e9 0x217463980f50ade 0x2164252844b01ce))) (q (q (w 0xe3c18780b50212 0x29c42480a30152 0x2df42df885c816b 0x29405485f717ba) (w 0x2154413812c820f 0x294083884501da 0x2d442680070146 0x3b605388490726)) (q (w 0x21d2083c5251361 0x21d2076c86501da 0x215405a884d000a 0x1da05ac0ed062e) (w 0xe7c4bb40ed82ae 0x266c42e41d385f2 0x17dc2fc85d50b7e 0x308405280a910ca)))) (q (q (q (w 0x211400380a3014a 0x21d4053884903a6 0x160c611857e83b7 0x128c42e84710aee) (w 0x28c05280a901ce 0x17540ed8859000e 0x17b2051c865170a 0x55c20681c7022e)) (q (w 0x1dc42b8d53063a 0x8cc11b89fd1a66 0x2f2c358860f0146 0x212432782f90c0e) (w 0xd6c43c40a5814e 0x1c05280a990aa 0x28c10c80b510a2 0x26dc2b7885c814b))) (q (q (w 0x1b6c220886f13d2 0x1a5c4a986990d06 0x1b7417d831d0d0a 0xe9c1e583c713ee) (w 0x2ba434e80b50bfa 0x28c10c80a510a6 0x1e403d807d00b2 0x2172073c05b00ba)) (q (w 0x13644308b0d19b6 0x16b433f801105fa 0xf943738697109a 0x214407383d11a66) (w 0x92404c809d074e 0x2ba434e80b512be 0x28c10c80a510a6 0x1ec03e8059000e))))) (q (q (q (q (w 0x21d402d805d00f2 0x1e640c084b08023 0x1bf417e83e9109a 0x441fa862d06b2) (w 0xe9c42880a71092 0x214c574869d016a 0x1c0518219014a 0x1e403d807d00b2)) (q (w 0x2144054805b00ba 0x1c0518219016a 0x214400380a88023 0x2960518219016a) (w 0x732054cd2110c9 0x2a4430885717da 0x193c0518233046e 0x28bc2d680a71092))) (q (q (w 0x163406688608153 0x25f43ba85d5097e 0x1a7435b85cb0dda 0x8dc0528a2f0152) (w 0x21e437c88690466 0x1f402c801112f2 0x16c02e807900f6 0x28c05388490432)) (q (w 0x19042bf40a990ea 0xbf407f85d5109a 0xfd41ac835f0de2 0x29405a88510152) (w 0x1be44348233046e 0x164008897910f2 0x17403c807b00fa 0x212410c800700b6)))) (q (q (q (w 0x1e43880a3014e 0x1c013803912b9 0x9c53c804e8023 0x171c5bc4027800e) (w 0x1f0c4f3867c809f 0x54c266807680b3 0x16e147828702ba 0x236c4738cdb11b9)) (q (w 0x25ec4fa834680bb 0x8e46aa838f13c2 0xfc4f54079861e 0xc6c40c407b807a) (w 0x4ac406407d901a 0xdfc03e40a381a2 0xe5c415407d8712 0x121c2c2810c814b))) (q (q (w 0x193c41840a78ca2 0x316c05140a980f6 0xfc60640b58696 0xec05a40cd8072) (w 0x7cc40e83e50072 0x1b41ae881505f6 0x94c420803b167e 0xd3205ac039007a)) (q (w 0x16dc66d83d112de 0x1cfa073c8250a82 0x1b9c26e85bf0e06 0x3441a683d11a76) (w 0x2034095812d01ba 0x20f407388290e92 0x1fc01d87bd071a 0xa84412807b1062)))))) (q (q (q (w 0xf412981f304aa 0x1c05a88190072 0x1fc4e0881480ff 0xfd44dc882c80ff) (w 0x20543a4831b1052 0xe241c28819101a 0x1ec418807f06fe 0x208203fc8411072)) (q (w 0x1ec41880a7019a 0x2d603f8811104a 0x18343a68a450661 0x39e24386510726) (w 0x3441f28399068d 0x4ac40e881505f6 0xe0459f81fd06ba 0x33441080e71032))) (w 0x20c401e80390076 0x1fc408884100f6 0x209441c80b5101a 0xff)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3758301189),(2,8389091381),(3,17),(7,15089733908562725355524),(8,23576857594774246886965257),(9,128658363621485),(10,1062978720179380399),(11,13825851550),(12,1067474072463122637),(13,68726658138189),(14,119859318284469),(15,819724955398135815),(17,68726658080845),(18,382846104058011673),(19,2804229382568962916361),(23,102816485286052),(24,30789882634260),(25,71335294362929935181734050),(26,127006143865001),(27,3579091739247865643085),(32,68726657818669),(33,873798943896756375),(34,1067480119575486633),(35,20605244905497411524121488118362800132),(37,145138219417609),(38,145140366901257),(39,68725181661261),(41,64382716368401679103885474),(42,13423018121),(43,13423149193),(44,8781708649255073521826),(45,8670884048183659585691),(46,981901279482052666),(47,12080971835),(48,68727530684501),(50,66498779274516321725202468),(51,15089778950057228369924),(52,128651250049133),(53,7248076835),(54,252231819259592726),(55,68725584134173),(59,13691617436),(60,8560329685081529950377),(61,843783),(62,7010577966066462695431),(63,1736711),(65,68725584076829),(66,12396648917279309365280),(69,14942214005766452543494),(70,116561924366499),(71,855785096552456355),(72,8781713157805590405283),(73,959373385405841557),(74,13289119903),(75,959378882964111529),(79,172884213672599251265898942001097803350020),(80,999917878022414515),(81,5608481265539983933447),(82,100616656674969),(83,127007083274393),(84,15637749767),(85,11476992165),(86,274750366615412774),(87,110016824868412174943748132),(88,69825901371471),(89,13020446739),(92,116556689006616),(97,524942193923226597285644402839),(98,116558635663509),(99,124257834385557),(100,999907981947846811),(101,819753549076562071),(103,7158138430403755819156),(107,873802793664045225),(109,100617462005913),(113,10182836931263069331474),(114,959378883836551337),(115,127007083389097),(116,873787398689071253),(117,873797844385079445),(118,7527145383217088184475),(119,13020618931),(124,106665380077737),(125,8707921672961711882405),(126,92367500042293),(130,1252017190694215698),(131,122608902725815),(132,110513066680473),(133,873798943896707223),(134,1044962121640099993),(135,69520835515162494309302425),(138,579422738547701204470283468957),(139,106663500832919),(140,106664910143639),(142,819742003801809045),(145,15704498285),(146,8389410861),(147,954852741670437013),(154,7010587004609114611861),(160,128654135631929),(161,81919790981188),(163,574473698879455158262861996185),(166,103366375415956),(168,584378731052128619432391254164),(170,6789217068525009748120),(171,873801142919995547),(172,986394981894955163),(174,873801142920011931),(175,986394981894971547),(177,986394983572717723),(178,544969643463712790),(179,1040442027123564713),(182,237713202851774099552966148102),(190,15772082339),(191,1053941280126369860),(193,7859159752747676745881),(195,572017632728260663),(196,500187624931366537391318147236),(197,117111478722713),(198,127008761258137),(199,995407679983075497),(203,3615944675205281366052),(204,128658296504390),(205,1270064574820999191),(207,581901641235950890175106957470),(213,7969853728537095381128),(223,8781690619464139595927),(225,1297106513885888536),(226,1297106518113787932),(233,110512261349529),(238,20771378177042071702229884386209472528),(242,103366442524835),(246,1044962120767660190),(247,8633832901059369746472),(248,3136315825087020687397),(250,8523595823),(251,463899901496205347),(254,100059316658183),(258,10773132750418941878306),(259,1058466321506148515),(263,855787295575711904),(264,94569275629730),(265,10182981076687983411221),(266,70124486750208470048587912),(267,972894630990864532),(270,12027741046407094935587),(271,114912455409822),(272,571987942558785577),(276,10846928735012546469922),(277,10847144907794660253730),(278,10847144912193109418018),(282,71939794175218853084512414),(285,13958435557536798704387263746931818500),(286,13355507750),(289,572010485097390135),(290,1035923583082487970),(291,1035927981128999074),(292,1035927981531652258),(294,129208119910581),(299,528130862587728608763308392004059899494404),(300,102816619602077),(301,8560329694978342461593),(303,954862088324022309),(304,70426939602078055414423712),(306,102816485318825),(310,1040444775902650537),(313,1062978719373877406),(320,15503630499),(321,1049441529662644387),(322,56631426072623),(325,8781713157804248031390),(328,21104029974469940420186047504741089284),(329,8560262144832692625603),(333,1058448728917385385),(335,50583239548948),(343,7969565449225964552247),(344,1071985919098699949),(346,71032730740510171787002023),(348,1067454278904684692),(352,297080443650887201917686930974889700292589568558940164),(353,1044945626750853273),(354,188186834760201105790816354310),(356,8560248627435868070041),(358,68725986787357),(361,873801144329355414),(362,102816686727334),(364,846779546229661850),(371,167129056133164),(373,855784545789853755),(374,70126220865768382243668104),(375,8781505963632006348969),(377,1040432680335098020),(388,959378882964062357),(389,53881573171235),(394,990910679573143747),(397,104465887043737),(398,13020651699),(399,14228111453),(400,855785096552505507),(404,13691658396),(405,414377900465430553),(417,69825095778335),(425,441397847687356455),(426,1058448729051619482),(427,193137688850243785514731831302),(429,571989592027619366),(433,58829375463459),(434,128108608413877),(435,70729097265500169176367258),(443,810713907450011689),(466,3732416506927949220889058504548372),(467,126456052408487),(468,1058449279075770522),(469,28413151371725998458888243),(472,15704498268),(474,6862999526923884249145),(475,14832795821),(476,8191340773607560732845),(477,2877912777172151681030),(479,8707723493685574607012),(480,963146972382850174830203944964),(481,106663500783767),(482,128657088397405),(487,1044962122311393487),(490,71939609590684527153717406),(501,7527113854721228750996),(502,129208119795838),(504,7010577996310549627037),(505,112712626946228),(507,118477608298068373619736582),(508,842270998262964375),(510,69825901060143),(525,8523669551),(528,990909029500231833),(529,69825901223974),(530,1040456322788008085),(532,8154433775210545561748),(533,116560783286356),(539,4631060530),(542,8523418196279563821224),(545,14631469149),(547,1035952722691031239),(551,15287846144530282596244116079808397316),(552,7971254385303482668233657216450564),(554,1040453573941592214),(557,61028600242249),(558,11953868503918762827842),(561,15704490083),(564,64382458077957500022702242),(565,1053958869426716765),(566,116561924366530),(567,130306356609221),(570,752131927787872278),(572,1468216364308684866),(573,98531217794714170529488921),(584,1035941177416278210),(586,3579091728801565548576),(587,7010609525906256240800),(589,103366375415972),(590,918833841732657300),(591,563003285842599981),(595,1058450378654703779),(596,15168192699),(598,8781713147908308115632),(599,8560329682332281020580),(600,846776247090700436),(606,8080610763521349853320),(621,954863184950042678),(623,1486237360290619461),(626,53332622811205),(627,53332622811168),(643,274750365541539848),(645,819738703521849401),(648,69823066997088299727077529),(652,113262516986030),(654,436900847008587801),(657,954865387798429759),(663,1071983720075485385),(664,999919528027988122),(665,1513254010252525640),(666,53881774465043),(671,114912791199944),(677,14757800629119163580434),(681,46734814511125),(687,6715425583129092997172),(688,126455917600820),(690,6577430605),(696,5503410211),(697,1747441190875791432),(717,918838790138970266),(718,1053968768722395188),(719,981901278274281512),(720,116561655349317),(723,15704457325),(741,16040911006),(752,129208119910569),(759,14351918195407746891782),(771,1058473471284715696),(772,846779546229620895),(774,1040455772226904233),(790,1035932929870848162),(792,986391685037965471),(794,1040455772294119619),(795,819747499614871609),(796,8670929080881868193941),(797,69520023853918551547330713),(802,8560329705974935371934),(810,900789200881360978),(814,130303403532450),(815,120960574890180),(816,90069069184355891866329122),(821,817073675336435017756311044138),(822,8560329705974465675459),(824,8389484580),(826,846777897163325477),(845,15906717853),(847,837769594772652126),(862,8671014676765800259753),(865,8560194570494699405465),(866,382836208453320729),(871,102266595188891),(872,932356736383549611),(884,824250549083619368),(889,68726054035529),(890,56629546901545),(891,14499438098204019703812),(892,69826169856038),(893,14647012050793696116740),(894,1071985916481134748),(896,918838790139035802),(897,14794631044877875544068),(898,15089787958356128956422),(901,3252489),(902,562980743303954461),(903,21104030009141027007087100420042047492),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,14647120164676906270738),(908,8670825501939333480621),(909,1040440927611838622),(910,571987942156083236),(911,15052948534298516406290),(912,14351972259497553444882),(913,855787295441494176),(915,3252501),(917,1071985919501590726),(919,3252503),(921,3186971),(922,3219739),(925,1071983718196240547),(929,3219749),(930,3252517),(936,3186987),(937,3219755),(949,3187007),(951,23576304192445988286431238),(954,8633950029289935356063),(955,58830784684073),(956,3252549),(958,3187015),(960,495452590436933699),(963,3187019),(964,3219787),(968,113261980065945),(969,102816619503766),(970,1058472921193373862),(971,70124486750212318741995656),(972,846779546430947482),(973,9740209672178912002072),(974,927842690590482582),(975,16040943774),(976,683368291194011359987143745544),(977,99517077889177),(978,127005875314814),(980,1040432681274720425),(982,11953976594708134690852),(984,21103746045484012737152831666322980868),(987,127005875388585),(988,132045178376490734318459689978039495606276),(989,71335294344899594626162860),(991,13020602547),(992,15772475593),(993,12080996517),(995,100065961246871),(996,3800470662737129971748),(997,2576175533993503016814243766910980),(999,210470662604424519479910858758),(1001,3136275286093304504340),(1003,436895898602479645),(1005,126457461932231),(1007,1058448727709048926),(1009,855785096552530079),(1015,102266125508775),(1017,100617059377302),(1019,544968543952085028),(1021,56826302738956096959217826),(1023,70730241040197231972810914),(1025,70124486732197370409590948),(1027,1062978718233223331),(1029,810740300024061992),(1033,1044962120230682792),(1035,68725181472797),(1037,59380540481577),(1039,436899746759024669),(1041,6789217068525479542932),(1049,119860995539027),(1051,100063611674675),(1055,131400162828343),(1057,842274297670394025),(1061,127008761045161),(1063,8191345281054807646380),(1065,569483248557709473859642834972),(1067,130857454854339),(1069,104465887043750),(1071,3959857193),(1073,981897980142665818),(1075,20770729053268071102268319071845089284),(1077,8523418196279832281269),(1081,7181082669),(1083,126452226678852),(1085,69823804902848700724215863),(1086,128651317190692),(1087,819754098429468729),(1102,900812289283104805),(1144,8560329682881969725576),(1177,128657088553020),(1178,1044962120431878302),(1179,1071986469458452675),(1180,14462598659850004201478),(1181,8560329705973794521246),(1182,2089281327771555914135819929124868),(1184,116561655103557),(1185,127008492921033),(1186,69826370822199),(1187,104466155479194),(1188,1035881796807999526),(1189,113261980008599),(1190,128658296397920),(1193,15906726044),(1194,1044962122311131319),(1195,1062978719374139562),(1196,14351864145614343290884),(1197,14499483139698522718212),(1199,1071985916682657955),(1201,15772475570),(1202,3800308533151081578537),(1203,1035896089720987684),(1205,1648378493627318303),(1206,959367338091905177),(1208,1017924579749290053),(1209,69825498406943),(1210,6715425574334409383972),(1213,574474002033287802400930152614),(1214,68726859587658),(1215,129208120066218),(1217,109959484973125),(1218,7248601124),(1219,53881774612516),(1220,900769958958088212),(1222,117111478861974),(1223,6107602949),(1224,3252551),(1225,30789547139077),(1226,1040455772226789542),(1227,5570592804),(1228,127007888842902),(1230,68725986779165),(1231,3252519),(1232,6912770084),(1233,843781),(1234,495452590436900937),(1235,1884165),(1240,13825990839),(1241,98959805005829),(1242,104465887043734),(1243,68726725189715),(1244,69825498669118),(1245,252231819259576340),(1246,8781713155605359100073),(1247,98967321804837),(1248,30789882683399),(1249,14227824645),(1250,4612122914325386403865),(1251,102816686710948),(1252,990910679573176515),(1253,1058470169394167970),(1254,102816686727318),(1255,96114288555730745097109534),(1257,8523472958),(1258,1416267477408586064645015188729272055726391300),(1260,14966317166),(1261,8523489359),(1262,69825498570784),(1263,60452489771355546346242068),(1265,69825901084719),(1266,1071984270166999241),(1267,130304208838818),(1269,6912786470),(1270,7382818886),(1271,8781695141207789322393),(1272,69825901379663),(1274,127008827957397),(1275,71939794188723605458084010),(1277,129208119943349),(1278,1071985919098577069),(1279,127558852821199),(1281,16040058942),(1282,1044962120968724638),(1283,6936804533563976638627),(1284,15704506477),(1285,972891332455882905),(1286,382851601817575460),(1287,8707908164912011411614),(1288,382836758209134611),(1289,50583239729188),(1290,2693476858882863341588),(1291,69825498677279),(1292,118761551593629),(1293,70126220951325229083672742),(1294,855784546461098150),(1295,21104029989325219710870354255985819652),(1296,70126220762173494508462216),(1297,59380205248579),(1298,6752323574330410852500),(1299,14228742341),(1301,59380205264969),(1303,8389484636),(1304,15168135351),(1305,68726725288021),(1307,414377900465627161),(1308,14315015698961427202052),(1309,14646948997100780822546),(1310,918833841732681881),(1311,265743167897444377),(1312,68726657818665),(1313,8389484604),(1315,7181344845),(1316,119860995530845),(1317,8375794704090026311787),(1318,15905644612),(1319,7158138430403755819029),(1320,12818833502),(1321,7010609521507941212313),(1322,102265185853589),(1323,50583239802953),(1324,252230719546662932),(1325,121510263611548),(1326,270246767524913172),(1327,12684599388),(1328,8560311681679344820360),(1329,60480052191267),(1330,53881774686285),(1331,1071986469458731210),(1333,102265051635863),(1334,59378191736873),(1335,495452590436704297),(1336,46733002711075),(1337,3136198723250170396697),(1338,837768495126904928),(1339,59380540547113),(1341,117111277412505),(1342,810740300225806434),(1343,855787295844262058),(1344,71939646493170526301003912),(1345,91816133935174),(1346,837761893560393765),(1349,102266796671027),(1350,15905824860),(1351,53332421550100),(1352,8389484612),(1353,21103644621071707725002177566252072966),(1354,860218318844739606),(1355,69825297080375),(1356,69826169856094),(1357,15168102581),(1358,7859159753297432445081),(1359,68726658179157),(1360,14610172612439680614406),(1361,50583642480713),(1362,7379535349597751361594),(1363,698225990808482368784529850389),(1364,1044962120498880663),(1365,4464440851153048338457),(1366,8781695141208057520291),(1367,15168192693),(1368,6912884786),(1369,1004406083547447455),(1370,59379802611780),(1371,1058463023441027221),(1372,1040435979809603753),(1373,905325783575633975),(1377,8781713155605023752361),(1378,855784546461098023),(1379,128655075156022),(1380,116560447119414),(1383,15705358435),(1384,68725987065885),(1386,563016477834649641),(1388,59380540809289),(1389,100617260621977),(1390,1040435979809480854),(1391,571990141984759834),(1393,15638159561),(1394,8560329705974935437463),(1395,69825498374175),(1396,7382818854),(1397,572023676820955167),(1398,8670987641972017627331),(1399,122060287893699),(1401,10805797016),(1402,8781690621113876734121),(1403,131404928303231),(1404,14497136735),(1405,855787295844245674),(1406,954873080554692680),(1407,69826371133531),(1408,572015983461146715),(1409,68726725288027),(1410,53880633597987),(1411,116561655300165),(1412,1044962121035882659),(1413,69826370789423),(1415,3680028592285670980589248279334514784429506594),(1416,1071985919098699932),(1417,1053937981793280162),(1418,8781690634857772146863),(1419,4685972937716472815641),(1420,562980743304069149),(1422,499930348655099951),(1423,8523224523902394089635),(1425,68725986730013),(1426,752135226389880882),(1427,69823841733316148160954516),(1429,88517196349520),(1430,1071984270166769859),(1431,15772180658),(1432,129208254480586),(1433,15772065955),(1434,855784546461147305),(1435,1035927981128663110),(1436,7248633924),(1437,824258248886730900),(1438,102266662354996),(1439,571989591960371222),(1440,128651317190724),(1441,819750801170038951),(1442,116556689055837),(1446,1071983720075436230),(1447,71939757146614470708412578),(1449,8117526763618786795673),(1453,6863008549516570624054),(1454,210474894582734991224308023300),(1455,4464440855001540362265),(1456,1053942376752324662),(1457,990912327766794394),(1458,819747501359702073),(1459,959367887847833757),(1460,8560293671679284551816),(1462,972894630587842708),(1464,819754099503210553),(1465,46734747705364),(1466,127961291594075644193300841144209903845382),(1467,126458065084500),(1469,53332018872397),(1471,69520245219352135603650710),(1472,151098332143503642042877495923767377002502),(1473,53881573171253),(1477,7181320242),(1478,1022421581367271574),(1479,21103076649220553042591711637287256068),(1480,309517352129172953714269405188),(1481,114912656949447),(1482,571989592027619350),(1483,436899197338927124),(1484,572015983460802601),(1485,11215872622586547699720),(1486,13624737989),(1487,855785096552530073),(1488,8560329705974599950537),(1490,436900847008981065),(1493,122060086370457),(1495,544964694386090003),(1496,307042076882410848209233641476),(1497,7527100343922078220436),(1499,14647124667723489001476),(1500,53332421550153),(1502,14351949740946371952644),(1503,37782289553197740387778564),(1505,328801260268757017),(1507,122059281064089),(1508,11215872623686059343880),(1509,129208187412678),(1510,103366643867802),(1511,1342130966160039973),(1512,13221330980),(1513,1071983720075387046),(1514,752131927318011940),(1516,2693476862731758125081),(1517,2576106208444534676650056919220230),(1519,61662227391855946120822940),(1520,69825498677327),(1521,884741),(1522,50583239565331),(1523,13355565159),(1524,132043682994921191422674445203847115751428),(1525,68726724976685),(1526,14967070894),(1527,15704457315),(1530,127007083389081),(1532,122060086567113),(1534,14499523693536048365572),(1536,104465887019161),(1537,127008492822678),(1538,130857387704521),(1544,423388948615307290),(1546,1801489334609272867),(1549,572010484292198432),(1550,1053968765165699183),(1554,959332697703366680),(1555,112162736890010),(1558,1947341606001797778061369811271684),(1560,69825901322319),(1561,4685909893919564496902),(1564,120960574922953),(1567,8389042221),(1568,8389091373),(1569,270246767524782099),(1571,252231819058339862),(1572,68726389317673),(1576,999917877552496793),(1578,837769594772881471),(1579,71939794188730202729169068),(1582,68725181423645),(1584,1468216364308684869),(1587,71335294344902343740719266),(1588,445889352217042980),(1589,486421748863377444),(1593,7859159753297432559769),(1598,1724175665335251888982071854546948),(1599,1751954682080706564),(1603,59380205002793),(1604,6863008542919232012345),(1606,563000536661114930),(1607,129208120262857),(1608,445903097857089556),(1609,810731503931039785),(1611,571987942693027887),(1613,990909029500354708),(1614,71637525696216612669448346),(1616,68726724976693),(1618,8781690615065019236521),(1619,4464494904794943995929),(1620,103915929772194),(1621,855786745685754026),(1622,8389402701),(1623,188185324230183448801647394820),(1627,465521978620982868001753358418),(1628,117111142907997),(1630,4685725226541284319257),(1631,8389451853),(1632,68724644552745),(1633,571987942693027871),(1634,4685896383120481574938),(1635,117572721930475793989894150),(1638,14647174186978827886626),(1639,117111142949012),(1644,68725584338964),(1645,68725584339004),(1647,14832083052),(1650,855784546460942375),(1652,102816686727321),(1653,12550856857),(1654,8523096095),(1656,1049443179399938208),(1657,103912238227541),(1659,4899495972),(1662,954870333856481429),(1663,69520023853916902279889046),(1664,69826169856062),(1665,8634112156677161943098),(1666,306275564543836180),(1667,990910679572979865),(1668,15052921508301967499330),(1669,15168135349),(1670,127007486189734),(1672,124808261599429),(1674,463901551501918253),(1676,68726725238869),(1677,2089298664070889265111775794298884),(1678,1765455589385273416),(1679,94569275646117),(1680,68726658179163),(1681,6789217068521452486717),(1682,828761849184886891),(1683,269893900405549592242462785540),(1684,59929893904416),(1686,7248601156),(1688,314468810276121417001933602822),(1689,13691756731),(1690,6936804533563976655011),(1692,1071985918628880557),(1693,13691756725),(1695,8523224525002509721750),(1697,102816619372694),(1698,71939794188730202393526444),(1700,56826302738952798155849876),(1701,465521072037501322492722258073),(1702,4464440851152175808532),(1704,8523395661787611512982),(1705,1040440927007817886),(1708,1541591888941272553707278082113540),(1710,1076489519061254295),(1711,127006949236919),(1715,1040456322788171959),(1716,684616417492148233),(1718,100617260679327),(1721,455615133428830154071904788553),(1724,7822239241349198676025),(1725,7379517383580169338937),(1727,860287595661549730),(1729,117111143178393),(1730,6936804533563641110676),(1731,120960574726297),(1732,127006949154995),(1733,1022418282630906004),(1736,70126036389318246668984456),(1737,914291204744372322),(1738,1040432680335097992),(1745,7181205540),(1754,959370086871089305),(1762,112162468438180),(1763,60480321019942),(1764,102266662355068),(1770,15705211006),(1775,10201006085),(1777,819754096684638265),(1781,68726054101069),(1782,6936791021115222990996),(1785,1053968765165731951),(1786,122608030015637),(1787,837768498012176421),(1789,828762948898160788),(1793,102266662355070),(1795,837768495127003228),(1797,8486340043501166444638),(1800,1053942376751988790),(1805,990912328102264981),(1808,4686017986905946644521),(1809,69825900961833),(1812,815249400431673492),(1814,106663500767381),(1817,382851052867067929),(1818,737844302162181460226912567322),(1820,846777347407683748),(1822,116560715554874),(1826,8523251547150365376687),(1831,117110539198617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456790 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a05ac61312f5 0x20e401e8039070a 0xe1403e8814819b 0x107417c881104aa) (w 0xf401c86d305ca 0x17a4517407d9072 0x1a7435886ed106a 0x60641e807b1062)) (q (w 0x160c0688d4d1019 0x20e401d85670ade 0x360c40a41c780fe 0x187c55580cd101a) (w 0x20440e385ad0dc6 0xf40c0807d0152 0x128c29684a10896 0x1fc41e8039007e))) (q (q (w 0x208441688411072 0x1f610080cc807f 0x1440e803503f9 0x204441e807b1062) (w 0x78c4f340a980fa 0xdec40c84af0f6e 0x193c191803f1072 0x204417c807b1062)) (q (w 0x37ea03ec0a900fa 0xec1c6896d0146 0x1fc03e88150072 0x1b8c0bd86e48147) (w 0xd7436b86f312b6 0xb9c3ad80a31032 0x94c12a81f30542 0xf401c803b0f7a)))) (q (q (q (w 0x2044342883d0102 0x1fc03e8815008a 0x208403d8831007e 0x19c441a403b800e) (w 0x25b45b381f312a6 0xdfc4068819061e 0x20f401d83750712 0x1f440a80451022)) (q (w 0x1ec418803f00fe 0x126c00f403b9072 0x2b440a81f3195e 0x2bd440889c104a6) (w 0x2b442e183d10d3a 0x1b8c37286ed0de2 0x2c0c4148bed1082 0x20b401e80390f7a))) (q (q (w 0x250c2ea8487107a 0x1fc03d88310076 0x1f04034401f800e 0x20f441c807b1062) (w 0x85200fc01f0076 0x59c11c8ab9016a 0x2064406865100a2 0xe141bd83871022)) (q (w 0x20e403d8831102a 0xe600f83750076 0xe403f818b0075 0x67c5218834807b) (w 0x1e404d848507a2 0x2044328826d0472 0xc3c01e880d0712 0x20e441e807b1062))))) (q (q (q (q (w 0xe400f83750076 0x2044084880c807b 0xf440c837f0702 0x20e401d801f0072) (w 0xe64fa8b26803f 0x1b9c01dc5bf1145 0x42445583d1113e 0x167c5cb403d8316)) (q (w 0x50201fc89f1142 0x188c451803f12ae 0xfc45140698bfa 0xfc5718812807f) (w 0x2ac32e8069114a 0x62c1cd834503e6 0x3ac0688109007a 0xf601e839b068e))) (q (q (w 0x227c3e88bbf1141 0x287a01fc007003e 0x81c0ca889b07b6 0xaac342812304e6) (w 0x22b43e886e70dc6 0x27c401d801f000e 0x22942fe803f115a 0xfe084889f023e)) (q (w 0x48a01dc03b113d 0x42401d86e3191e 0x191a01dc03f0c26 0xfe3098487140e) (w 0x22ac01e818b0075 0x1754050403b8212 0xf6188889b152e 0xf2034c0f5042d)))) (q (q (q (w 0xec44c88ad0212 0x1a201dc5850212 0x235201ec7bf0b0e 0x1ee01d806986fe) (w 0x235a03ec67111a1 0x267403fc5d50f96 0x233426d85850142 0xc4464487d900f6)) (q (w 0xec1bf803d0212 0x2b24373407b803e 0xec1bf88d507a2 0x33b43b740818316) (w 0x1f044678e23013e 0xaac3ec849316c2 0x13b404fc007003e 0x2f841a380d10aba))) (q (q (w 0x23545648a330dce 0x233446b88c9023e 0xe6c0408db506fe 0x27a01dc03b00f6) (w 0x28cc3738be10d22 0x2334464811f11ae 0x42444c8db51592 0x1fc050407b91aa)) (q (w 0xc4446283db0b0a 0x1f6437383d100f6 0x1ee00f88cd11aa 0x1ec2d684211591) (w 0x2bec168842c80f7 0x5bc0cd407f8816 0x2f6a040c3ad0766 0x27e00f81f515a2)))))) (q (q (q (q (q (w 0x58a051c5850aed 0x102c16c8afb0512 0xf9423f8483002e 0x29846c840a98622) (w 0x35240b1853d0276 0x9fc14682890ffe 0xe6c20582d915f6 0x2b618883e50212)) (q (w 0x2a40568bed0145 0x4c41a340ad8392 0x2d62c280a10afa 0x4ec25c8a271c35) (w 0x2d8c25c40cd8b0a 0x15ec09c8a6b0786 0x1dc066834d0416 0x62c1cd8d3b0ba6))) (q (q (w 0x15ea066c1cb0b0a 0x33429e84bb0272 0x33657180ad0b0a 0x1efc1cd8427068d) (w 0x82c1a2413988fe 0x340a0a0cd3b00ee 0x13fc13986d3107e 0x2cdc0a0853d097a)) (q (w 0xbc409c813b01d6 0x11fc24187bf002e 0x2b40668471090e 0xe6c0e581c915c6) (w 0x1982056c07b0212 0x1b6c56f83b3053a 0x22c05f80bd0eae 0x325c66185151702)))) (q (q (q (w 0x251454b83fb172a 0x2f6003801f060a 0x33647086f51135 0x330c28a80091701) (w 0x251454b83fb017a 0x7c59b80cd060a 0x13f470d40cd800e 0x33423884b309e6)) (q (w 0x14f45718585023e 0x13cc27e85a88273 0x33209dc07314d6 0x51409d84b308e2) (w 0x4241cd811f0272 0x2b8c2c2807b0076 0x184c1e141398a7a 0x63424388130af6))) (q (q (w 0x2b8c09c813b8b0a 0x13f442741398212 0x1fc0548bed0966 0x4e41f283110c62) (w 0x16141cd8ae30a7a 0xf0c0a2413980ea 0x2b409c414181d6 0x33431880a88273)) (q (w 0x11c4243847f0f7e 0x1ec01d8109023e 0x18c403f821e8153 0x340c05e8dd482cf) (w 0x606365827282df 0x63608885e50af9 0x12cc0b3818102dd 0x73c189803f08da))))) (q (q (q (q (w 0x4241cd811f0042 0x6340c5807b0076 0x2b409c8d3b0152 0xee451e403f8b0a) (w 0x16140c585e30142 0x28f452a853082cf 0x63469d839b068e 0x34e43788dd482df)) (q (w 0x6046a580768303 0xbc421683f505c2 0x62c084816f0baa 0x5040b3801700fe) (w 0x1614054818d007e 0xe6c05681391a76 0xbc454a842c80ff 0x1fc17d857b01fe))) (q (q (w 0xfc0a08167002e 0x63403d803b0736 0x2b409c8d3b0152 0x244a01fcae30b0a) (w 0x33c41fa86f10172 0x15dc1cd811f0baa 0x1fe01f818b0b0a 0x82c21686c9077d)) (q (w 0x3c400b807705d2 0x5040a4814b0222 0x1fc23f84830956 0xb8a03fc5850736) (w 0x5c141827f048e 0x19342388483019a 0x4c42bd40a98d82 0x20cc36d40ad869a)))) (q (q (q (w 0x340a05cc305152e 0x19fc56780b915f6 0x179c29080ad055a 0x1b0405480b50baa) (w 0xe6c08f86c9083e 0x7242c2807b0212 0x193401d818b007e 0x1fc0e5807705ee)) (q (w 0x236046821080ff 0x51421680f10651 0x179c2ba81c90372 0xbc421640a98736) (w 0x15e408880170816 0x2b61cd811f019a 0x4c41e1820b0699 0x2b40e580770af2))) (q (q (w 0x121c23f84830152 0xec084839b08e2 0xee01f858500f6 0xae436940a38146) (w 0x2341cd834d0566 0x14a409984b3069a 0x4442f38b690a36 0x62c2c281090736)) (q (w 0x28c01d803f00fe 0xee01d85850af6 0x51203fc39b03c9 0x842046c1c90222) (w 0xec03a810900fe 0x12d4278818880ff 0x1efc1a240a388be 0x15ec09980a30153))))))) (q (q (q (q (q (q (w 0x1fc1a6803b0b0a 0x11fc054403b8736 0xee1cd807f0076 0x248c18285411561) (w 0x1b9c02e8911120a 0x193409d405d8886 0xec1f283d100ba 0x62c03d8109007e)) (q (w 0xe636e80388077 0xfe3088613022d 0x249202ec6530965 0x20dc472407b9c16) (w 0x118c4c1862480ff 0x4c37140a3920a 0x28e33880a28027 0x24f2054c3e50c11))) (q (q (w 0x7c38740ad800e 0x1c51c40b5800e 0x336003895a8173 0x19a098c0070e21) (w 0x1c38a4067800e 0x4ee00387028273 0x22e00f80070115 0x50600f80070e25)) (q (w 0x52e00f80070e09 0x59e003801f0bdd 0x5be00f80071541 0x60600f80071271) (w 0x1bea0c4c01f12b1 0x7c37b418d803e 0x3e00f800e8337 0x71e00f80071701)))) (q (q (q (w 0x27520e6c01f0f95 0x30b20edc01f000e 0x7c5c741e3800e 0x7c5f441e5800e) (w 0x7c3d841fd800e 0x7c5de4207800e 0x85e00f8bfc842b 0x87e00f80070f9d)) (q (w 0x8c600f80070589 0x2eda123c00710cd 0x1c5ba4251803e 0x7c6194255803e) (w 0x1c5494273800e 0x1c68d427f803e 0xa260038d268507 0xa7600f8007198d))) (q (q (w 0xfda150c01f18fd 0x34c2156c007003e 0x113a15cc007003e 0x5b2162c007003e) (w 0x1ee20b6c007003e 0x7c1dd42d1803e 0x77600381dc85c7 0xa42172c007195d)) (q (w 0xf02148c007003e 0x1c12b42e9803e 0xbde0038bb084af 0x11a189c0071ab1) (w 0x7c5c84047800e 0x1c63e4329800e 0x1c11d4331803e 0x1c00f82c08477))))) (q (q (q (q (w 0x1c00f8a1e8583 0x7c00383568673 0x1c00f845086af 0x7c0038bbe86bf) (w 0x7c0038b5c875b 0x7e0b380b8800f 0x261c31082a90625 0x62405c43af88b2)) (q (w 0xeee0c6816e8773 0x2dc4454837711a5 0x9442da813086ef 0x24921dfc5990b2a) (w 0xdec46843c195d2 0x2d321e6c927117a 0xba1fbc6dd0902 0xc3c62a43ff8412))) (q (q (w 0x6dc06544178622 0x10760798192836f 0x15aa210c7890301 0xe746c244418126) (w 0x60e1878182873b 0x1312227c7870171 0x46467f44218842 0x1adc572445181de)) (q (w 0x30144a189990c9a 0x119e1be896488bf 0x11b60b7899f0451 0x7a242c3111955) (w 0x290445044a38b8a 0x22245d588ca8957 0x12be2eb85d511f6 0x12ce0d381af0291)))) (q (q (q (w 0x1d7a25ac2510db5 0x19f225cc2e70272 0x92612483a70d6a 0x342225dc38514b1) (w 0xc041818625001e 0x179432244bd8dae 0x2bb226cc943090e 0xe6c54e44f18912)) (q (w 0x36407083b889e7 0x13fe0ef824481b3 0x189216bc2d71685 0x59c2b9450988ba) (w 0x145e15086248a2b 0x2e228ac9db0a29 0x110c5514531853a 0x5741e4454f920a))) (q (q (w 0x15ce1ed81e48ac7 0xd5a2bac7350301 0x7d40588593033a 0x156a2c3c5d70de2) (w 0x2c9a2adc02d0052 0x1636309861101d6 0x229200dc5c30035 0x1b3421641ef83de)) (q (w 0x164e17e8c468b1f 0x1666116899f0261 0xa222cfc38917b1 0x1b8c37381cd09d2) (w 0x18820e6cad10be2 0x109436f45d3889a 0x27ac142846c884b 0x1efc4e5446d8bfa)))))) (q (q (q (q (q (w 0x25c1fb80e48bdb 0x17be17c86b10c0e 0xd5a30dca17013d 0x1b4a30fca1717c2) (w 0x326c47646318d62 0x6243128cf70896 0xc042d684ef0172 0xccc37386e501a2)) (q (w 0x30fc3f48c690676 0x5dc172463f91f6 0x1ac18383588c83 0xc1e666816e80d7) (w 0x33a4322c00511b9 0x22241bd88cb06ea 0x1b92324c90f070e 0x22da32ec623065e))) (q (q (w 0x27c419c46498c92 0x178448586618bfa 0x2674620890d12e6 0x24241ba87e91a4a) (w 0x83a337c649061e 0x10241e4867795e6 0x244c33788dd07ca 0x22241c088cb061e)) (q (w 0x1a36324890f0212 0x83c4a381a702a9 0x19bc46e83e50812 0xdd4324830f1226) (w 0x1b94349813a834f 0x23741e88763133a 0x47c7278c730716 0xd3c12583230fd2)))) (q (q (q (w 0x178448585fd0de6 0xdd41878d25121a 0x192434688ed1212 0x2f442b741a7834e) (w 0x16b41e884f303e6 0x19be07a86e30dca 0x360a346c5ad1b0d 0x37b41ce86dd0f76)) (q (w 0x48c34686e707a2 0x222407a866f0d0a 0x243c0d388cb0702 0x19d42a941a78c92) (w 0xe762aa855d01a2 0x285c28a881f0671 0x242c489841b13e2 0x22241c088cb0bc2))) (q (q (w 0x186422c88ed0212 0x1fa437383d1073a 0x2434221864906ea 0x69c47d890f153e) (w 0x1b8c34886931212 0x36a0d3c1a70886 0x3d44b68b3b03be 0x1f0431d466f9112)) (q (w 0x267405c82e9039e 0x1a4c44487e911ba 0x186422986910246 0xe7422c88ed0dc6) (w 0xdd4221890919e6 0xdfc465866f11f6 0x69c48788a10712 0x22244658ce90c92))))) (q (q (q (q (w 0x69c450838906fe 0x11020d3c375121e 0x134c340439d9392 0x4ac07f83711362) (w 0x19c410c890d0c2a 0xe340d380491556 0x6a43ce4619921e 0xc3c4d8842d02aa)) (q (w 0x11f45764649871a 0xacc48686150c92 0x7cc08f82110ce2 0xace1a0809308c2) (w 0x26c437885d517f1 0x77c489836b07ea 0xace1c6830f0566 0x1b9c23285ad0cbd))) (q (q (w 0x5341e88d3b0683 0xf441a042b38566 0xc3c15983451b8a 0x2c5c14842b3871a) (w 0x17ac48986f10dda 0x34426e86e7025e 0x37ec6e283d111ba 0xc3c3f48345138e)) (q (w 0x4be02481a7071a 0x12e2166c5070599 0xa8c2cc4341854a 0x73c1a086e5130a) (w 0xafc0f987e90422 0x2d7c1a784dd00ea 0x4bc0f98253059a 0x228415988ed0092)))) (q (q (q (w 0x73e48781a71212 0x82c06886190125 0x1dc0a680ab056e 0x4bc0f981cf1a76) (w 0x2d9c45082b311da 0x19bc484838d061e 0x1e442c28a0a825f 0x295c0978442839f)) (q (w 0x73c476812f11f6 0x11c4319890a839f 0x1bc42ea857f1aa2 0x86456d83f51226) (w 0x1b5406d81130636 0x7320e7c30f039e 0x82e3f489090886 0x1462129c6910199))) (q (q (w 0x113c26142b38816 0x199c30584e10a1a 0x3b461342bf8cca 0x5c46584c90da2) (w 0xa1c487819515d6 0x1b4407642cd851a 0xa1c02d80170992 0xb1c15f405b851a)) (q (w 0x2a640d2835681db 0x18144f88b991a02 0xbf464b42bf8eee 0x32f408080ac858f) (w 0x14a400b4341972a 0x1442170c2e10372 0x11021a2c395062e 0x46c2bf4315862a)))))))) (q (q (q (q (q (q (q (w 0xfe61fc8d5c889f 0x176c23ecc970571 0xfec0d38909152e 0xe3445b44b9860a) (w 0xa3c1fc44dd800a 0x244426e88dd12be 0xc6456e823f06d6 0x2374358895e8633)) (q (w 0x244431586570972 0xc6648983191196 0x12e44658d5f0e75 0x1bbc34e84a911ba) (w 0x244c18c83f51222 0x18ac30b86570042 0xfe662083388633 0x237419c85db0fbd))) (q (q (w 0x1fa461f80051646 0x22da26ec9090162 0x244448984dd1666 0xce218cc3191216) (w 0x23746208973133a 0x13864ce83f889bb 0x1fa437885db0bb2 0xb3c076450d9212)) (q (w 0x243414e86ec81db 0x67e247819e8a23 0x67c485850d1221 0x23744d8830f1ada) (w 0x216c1fa838d05aa 0x6fa0cfc8cb1226 0x2434680890b091e 0xdbc377869d033e)))) (q (q (q (w 0x216c4d883f5061e 0x67e465838d1226 0x67c10c86f91225 0x29241d841bf9216) (w 0x6fc11c8911025e 0x6fe0cf86571196 0x9046a980430f39 0xe34247848d047e)) (q (w 0xb9414e89448483 0x19c42e282a70172 0x195c3f483b11486 0x244c4848ae70036) (w 0x6fe48881bf0646 0x1372286c68f17d5 0x242405887e9003a 0x7648989111216))) (q (q (w 0x67c2c482410aed 0x73c10585d50f82 0x243419185e1025e 0x244c1a78911037e) (w 0x342c46e401d803a 0x232c48984b9025f 0x183c3158911003a 0x2120cfc1bf121a)) (q (w 0x1e340e7c55d08b2 0xce40b3817702ea 0x342c2fd8deb0836 0x242451982ab0fd2) (w 0x24243f484e08417 0x9060cf890b1222 0x5740a986151621 0x251c146805b10c6))))) (q (q (q (q (w 0x243415984a7090a 0x1e620a9c3e5037e 0x19e4290851f0192 0x254a064c6170c2a) (w 0x55e3cc867f02ae 0xd2c1a383990421 0x1b9a25cc3e50622 0x24c47d84430416)) (q (w 0x3240ab82870972 0x243409786150c2e 0x23740a983e5037e 0x67c48580b10482) (w 0x74465890915ce 0x28ca064c9131222 0x2f9c2bf412f8d0a 0xacc5598947035e))) (q (q (w 0x32434e86b30f3e 0x90446e831107ca 0x24244898ae70162 0x7446581bf121a) (w 0x73a00ec19f1216 0xf84031817702ea 0x32615587650f1a 0xd5a0a9c40113c5)) (q (w 0x2b1445041578596 0x4b424c804913d6 0x17dc2998ceb1112 0x232c1fa81a1062e) (w 0x2b9c676878f0de2 0x30fc19c80cd0bb6 0x244c59180b1195a 0x7445b89090fd2)))) (q (q (q (w 0x7445b8645034e 0x1c2ac419f9222 0x11cc16280d90b82 0x116425284a109d2) (w 0x261c0fd82031456 0x28fc00341af8bfa 0x6bc02583871c66 0x17f44c3820108b2)) (q (w 0xacc59287948097 0x218a0d7c60f07ea 0xf241e3815d051a 0x258a0aec4a7063a) (w 0x8e46ca41bf862e 0x98c130420b8726 0x906246864b10ae 0xd44508a410d59))) (q (q (w 0x1ecc0c08ae71196 0x2c8c46e8139019a 0xb3c0028c3f195a 0x24243f486f10dda) (w 0x242c488801d116e 0x244c2f38505033e 0x34cc0ae42618baa 0xbe4327860710ae)) (q (w 0x1bb405c869d0a22 0x1fa46568c3f1646 0x17540cf890b1212 0x9840dc81950136) (w 0x22dc488800511ba 0x98e4508913003a 0x8641e88bd302b9 0xb9c202824f0fee)))))) (q (q (q (q (q (w 0x4e434e875f0ee6 0x1c7461f8b230dda 0x183c4898cad0de2 0x98c5208201121a) (w 0x243c3f4800511ba 0x242c00e88b71212 0x175448881a7033e 0x9840dc81950136)) (q (w 0x2d605a86ec84c3 0x98e4888cad1211 0x16c5e682c71195 0x19f4066828f0302) (w 0x1a1415583d10cf6 0x285c37186e717c2 0x2c8c489860f0fd2 0x1446e86b11212))) (q (q (w 0x7445b8911034e 0xb16131819f1216 0x1f0456182211141 0x183c358867b1226) (w 0x24440d3819f1216 0x1b2165c01d116e 0x8040fd80ff0456 0x218c0de863f0376)) (q (w 0x277462183f5080a 0x6040ed82b90a0a 0x3344cf87730596 0x195c3f481310272) (w 0x24242df82631646 0xb3402d80150dc2 0x19ec16283190cfa 0x244c30786b10d0a)))) (q (q (q (w 0x242c130800511ba 0x22dc48881a7033e 0x22dc4888c3f003a 0x11d432542cb803a) (w 0x6f40dd844501fe 0x27741fa886302ba 0x325c0c082b90a0a 0xb345e688cb05fa)) (q (w 0x5433d867d00b6 0xc64358860f0cae 0x1b941ee80cd07a2 0x237459189130596) (w 0x98400e88b7000a 0x24440d3819f1216 0x9863f482631212 0xb362ed896b0dd9))) (q (q (w 0x12bc01a847b1141 0x1f0447682c71196 0x16fc04481f50bd2 0xf740988991058a) (w 0x2c8c48982cb0dca 0x23743f482631212 0x22dc48881a7000a 0x2260cf890b003a)) (q (w 0x6f42c782410741 0x47c1fa834f02ba 0xae4123850513ba 0xb34044818103b6) (w 0x4e406687b304c2 0xb2c37283d107ba 0x244c59186b104c6 0x24243f486570c1e))))) (q (q (q (q (w 0x67c485800511ba 0x22600e88b71222 0x57605a85d90301 0x90646580350955) (w 0x1446e815d15ce 0x243400d8041019a 0x22dc0448b230fd2 0x24440cf890b003a)) (q (w 0xb1c12040419212 0x242c00288dd0082 0x7445b81a7033e 0x244c4888089121a) (w 0x106181818c803b 0x189a007c00f0e3d 0x1ca409d82a70556 0x157436a854501c6))) (q (q (w 0x9ec04040898aaa 0x69e36a8c90833f 0xc1405e8009038d 0x3433541c793a6) (w 0x2420ebc22903ae 0x28ec09840918c2e 0x91e0668d1c8483 0x19fa130c2f50575)) (q (w 0x62131c50109ea 0x35fc1e540198a02 0x4f40aa42bb85ae 0x5560f08b12827b) (w 0x16520f0c6dd0b19 0x18e2162c3bf0b62 0x6dc4c642cb867e 0x2863df80a108fe)))) (q (q (q (w 0x15542ab80dd0661 0xa3420982ee836f 0xbbe0a587b4859f 0x16e33e805b0cf5) (w 0x14fa17ac31d0ac5 0x15fa18cc4f9095a 0x53c2ca433f8786 0x160c0798b6c86af)) (q (w 0x27ac28986ae8743 0x11021dfc22514c6 0x22e21f0c0930852 0xbaa209c8c10b66) (w 0x152175c7f3081e 0x17a135c26b073e 0xdae1b5838d0726 0x1ea2178c2f10da5))) (q (q (w 0x16ac00e44298dba 0x2f4c170857e8883 0xdc436e80ef091a 0x7211cc2391a7e) (w 0x44c11c42e18b46 0x110e40588a88473 0x2392222cde3125d 0x35e448144759912)) (q (w 0x12866bd88f488f7 0x8e21dac3b511c9 0x183c35e4397872e 0x12ae1cc8bb2894b) (w 0x14ba256c60f0f29 0x1b743dd44af8d6e 0x13861c6879c89bb 0x2a2149c5810525))))))) (q (q (q (q (q (q (w 0x18445e940a98622 0x13c630a84f089f3 0x2cd21a2c9b10689 0x1d41f5440f881e) (w 0xc4e015831287d7 0x2f7a198c02d0661 0x194412d45018732 0xbb632682ec84b7)) (q (w 0x18ea161c6530585 0xa406c43918722 0x14461c48a1481b3 0x24b208ac1910229) (w 0xe54087419193be 0xe5626c8ba0821f 0x153a26cc3d90ae5 0x194c2f745198b16))) (q (q (w 0xf601e80a08a3f 0x292a050ccad0521 0x2f8c1af42918d0e 0xb1e1bd82c686bf) (w 0x872001c0030475 0x264c12b421d801a 0x95e36c82c08477 0x72160c4cf0039)) (q (w 0x131c00e44cf89ae 0x135e2f1801c898f 0x7226ac4d50039 0x132c00e45218bca) (w 0x5860b0801c8997 0x720adc15b0039 0x173400e45298b9e 0x1346268801c8a5f)))) (q (q (q (w 0x720acc1590039 0x57c00e416382c6 0x14ce2d2801c82bf 0x5a200ec5a90039) (w 0x162c2f341698b16 0x153e2c585d08a7f 0x16a2b1c6dd164d 0x1c408a405b8122)) (q (w 0xf62c0803c80e3 0xa08ac5411311 0x195c05140038602 0x95e18282568147) (w 0xb7606d82dd0635 0x286a2b9c2371269 0x224a2c2c613047e 0xc8c1c383b5000a))) (q (q (w 0x112630a8448876b 0xa5a2c5c93709e1 0x1a844d2429785b6 0x35419842db8c0a) (w 0xb846fa801c8b1b 0xcae2e0832a8b1f 0x166629084d7002d 0x18222d1c29d0ddd)) (q (w 0x5522d2c09902aa 0x7320aac79905b2 0x9ac17945a98bae 0x14b4178426b85f2) (w 0x14842cc85f10b96 0xde444842f18baa 0x16ae308863486f3 0x2c52174c30b05d1))))) (q (q (q (q (w 0x14ca185c0170b96 0x252c1b645b182c6 0xe14221436d9c8a 0x17544a143858646) (w 0x173e0ad801c8b9b 0x27429d8a0f028d 0x23122e8c65305f2 0x261409189f7000a)) (q (w 0x96c467862d11aa 0x77c0f98a810a76 0x14417c865304e2 0x1adc12d45e383a6) (w 0x194c17c82df028e 0x279c2f142df83a6 0x22bc3cb8ca90f86 0x14417c827103be))) (q (q (w 0xb7c1ba865303a6 0x77e1bb88d310fe 0x6ac25985210375 0x19fa0d5c1110392) (w 0x740b083bd0f3e 0x16cc3428d330582 0x1b9c37288c50b5a 0x22bc52183cd000a)) (q (w 0xef646688d507a2 0x233c6a9864f0e55 0xce415e8091081a 0x76c34e88c50d0a) (w 0x30fc3718b230762 0x285c3778005195a 0x10b41fa88d513a6 0x233445783870fb2)))) (q (q (q (w 0xdd41de837705f2 0x26f446742bd91a6 0xec434283390f3e 0x235461f86e31646) (w 0x17cc2fc85db0a5a 0xaf40de81c91836 0x233445787d90b5a 0x128443f837705f2)) (q (w 0x233a259c8d303be 0x176c17083391586 0xb822f1c7d90baa 0x179e2cc85e58582) (w 0x27dc143828d00ee 0x193c4678a99079a 0x178c2fb852d0da6 0x33439e81c31836))) (q (q (w 0x2c8c65687d9187e 0x235400288c5070e 0xbe446688af0966 0x77c25083bd06ee) (w 0x3b420245e991a6 0x1bb41e68ac7034a 0x1434e879f0dde 0x30fc59180b90ed6)) (q (w 0x16cc65687d9115e 0x19c2076c8cd11aa 0x254c37283cd065e 0x2942197c8af0d0a) (w 0x70c60d85e90bc6 0x1f6461f80cd0e7a 0xcbc1c38b23195a 0x233445784b311aa)))))) (q (q (q (q (q (w 0x234c0ef84a106ee 0x175c2d9861a8387 0x1e7c07683b083bf 0x77c0e481cb0386) (w 0xe1c43f88cd11aa 0x1072197c8d3115e 0x136c07681c302b6 0xcbc21682bd081a)) (q (w 0x235400288c503be 0x233445783870966 0xdd41de837705f2 0x3b646b88d310fe) (w 0x19ea0e1c4c705c1 0x34cc47242bd89aa 0xcbe1fa83fb085a 0x64c07484cf0039))) (q (q (w 0x2392074c15b0752 0x160c4814193800a 0x21fc1bc88be877b 0x1a1432e437981da) (w 0x10764968bef117e 0x194c3cb82b704e1 0x2aa42bc42b780a2 0x4cc540410d821a)) (q (w 0x286400c8ccf00ee 0xb82099c5830afa 0x1f6c20e89530a52 0x17542eb810d0266) (w 0x1afc22289190896 0x2c1c2c186c90d96 0xddc1bc82f9056e 0xcbc378413386ea)))) (q (q (q (w 0x1972039c0730396 0x4cc039895317de 0xbe44968685088a 0xddc1bc80ed117e) (w 0x28cc1de407386ea 0x24641bc892d0d0a 0x1a1459c83cc8267 0x2e742b4407380e6)) (q (w 0x17542eb852905c2 0x72c079832f0de2 0x3b4039869712a6 0x24641ba82f9056e) (w 0xddc1bc84450266 0x4ce519847a80e7 0x2464496868500e6 0x180c153831280e7))) (q (q (w 0x15ba197c6210c52 0x1c5c1b143bd81e6 0xa9c18981310012 0xef44a983cd0ce2) (w 0x11ec197844b089a 0x32b451985ad0b8a 0x92c0ef86e30dca 0xadc2508685023e)) (q (w 0x23043ea837505f2 0x3b41bd88c306f2 0xdec45c807306ee 0x76a039c0ed00e6) (w 0x13bc2e284010d26 0x1b9437386ef15ce 0x22e43ea8379023e 0x2304076837b1186))))) (q (q (q (q (w 0xce21dec0ed06f6 0x1b9c57386930b8a 0x299c1e644018dca 0x1a7456188c11486) (w 0xde403983bd014e 0x1076076837b06ee 0x1b9c57386930945 0x1aa44608cbf0dca)) (q (w 0x22e420e88bb0d56 0xdec3ea88c3077a 0xb0403b43bd81da 0x314220ec67b13fa) (w 0x22c437e841d0c2a 0x17540b583db0b06 0x1b84349809f0172 0x27e45c87d5023e))) (q (q (w 0x26142e282a703b5 0xd44377441d8dc6 0x27c34e818686a3 0x2c45738167083a) (w 0x23040ef8cbf0836 0x22e43ea8073023e 0xdec46183bd06f2 0xf6c064409f81da)) (q (w 0x1a4c0b380b9030f 0x28cc20d80b115ce 0x11ec4608cbf0b7e 0xef445c87d5013e) (w 0x27e076837b1186 0xf342ce83511b8d 0xdec46188bb013e 0x160c086409f81da)))) (q (q (q (w 0xdec46186f10baa 0xddc04f864f01da 0xdec46183fb06f2 0x26c2e8435181da) (w 0x37ac044425b84b6 0x128422c8a570daa 0x47c45c85bf04b6 0x27c3ea807306f2)) (q (w 0xdec46083db06ee 0xd4423d83bd01da 0x27c05383788113 0xbe41bb435186ee) (w 0x16b42ea82e0883b 0x14b40ef85f90bee 0x172c32786d31586 0x10742168a53037a))) (q (q (w 0x1cc1bc811f06ea 0x230404f83bd07a2 0xdec45c83771186 0xaf21a8c35101da) (w 0x27ba15ec60f0d76 0x172c36983bd8a36 0xacc24782f90c9e 0xde41bb8351081a)) (q (w 0x224458809f00e6 0x2392044c0ed06f6 0xc74380409f9942 0x5c69982f486a3) (w 0x135426782c10566 0x5430780910cf6 0x6ee0b081ba86f7 0x10764968193117d))))))))) (q (q (q (q (q (q (q (q (w 0x16f41f1813b0ecd 0x27dc0c9447b8b82 0x58c16481328327 0x2c0c00288e50796) (w 0x24b465481930b4e 0x1b0c1d3822f0c5a 0xb7c0e98919028e 0x1cc1bc825b0ca6)) (q (w 0xddc17c8089117e 0x22fc302865c8267 0x22449085a7079a 0x24b20c9c089125a) (w 0x22420e425b800a 0x4fc03a87968593 0x1b4c4f7810d1726 0xf2209fc64f0b96))) (q (q (w 0x146c502853f02c6 0x109c20f831d027e 0x7242e586d310ae 0xbca09fc64f05f2) (w 0x5c2168ca9046e 0x193c17c82b3140a 0xe9e24783bc8393 0x1dd41dec6131559)) (q (w 0x215c1d382b30392 0x4fc32782f90da6 0x1cc09981930592 0x7261ba837706f2) (w 0x44420685990375 0x7242e586b91606 0x2464164892d027e 0xddc1ba85a70326)))) (q (q (q (w 0x4cc044807306f2 0x181c5c98630827f 0xbe432781939796 0x2b9c0fa801e8377) (w 0x175c65680b1093e 0x72649687f90106 0x2cc26789370891 0x298c23884730312)) (q (w 0x185433d42c993da 0x30fc0664379899e 0x2c8c0a98ae70302 0x3b448c80b1195a) (w 0x24b422288bf0ff2 0x4cc09f81bb1242 0x1ce044837700e6 0x5bc59f872f0209))) (q (q (w 0x2b0c33d4089815a 0xde437e8162815b 0x185423440ed82b6 0x24a099c6dd0c2e) (w 0x15209fc7bf1a6a 0x99e13382690ca6 0x19a433286a50985 0xf3630b87fa86ef)) (q (w 0x182206cb770c45 0x135417040618246 0x2d4c0838a7a883f 0x1b641d541079756) (w 0x86437c86e88757 0x10b62658092884f 0xd2e5978ab70695 0x1a020eac1d50625))))) (q (q (q (q (w 0x72222cb9d1a22 0x1e7a224c56f173a 0x74076c0ed02c2 0x133433d44698582) (w 0x10e412a449f8c2a 0x91c2fb400b8016 0x1061808040848f 0x1ab221cc1a502d9)) (q (w 0x8045ea42ef85de 0x1b6c0f889868943 0x7660ec82288947 0x55a174c2e90171) (w 0x17fc4804157834a 0x12ce43980b8834b 0xc0c19881f10c49 0xac68287d483e3))) (q (q (w 0x1152014c02d0052 0x2e540e380ff023e 0x12ce52384b28057 0x44c10c823d0afd) (w 0xa0c1a9423d81b6 0x7fe0ff86228507 0xd4e48b8a991229 0x7fe2ff868b03fd)) (q (w 0x1df410a89870439 0x15142a180b90462 0x15641968da28a37 0x85436d83030662) (w 0x8f416e8598865b 0x17fc538832c847b 0xda196c4b310e6 0x7e44c340378b7a)))) (q (q (q (w 0x85c0c044b3843a 0x17f40588a710db6 0x30c421984208ad3 0xdc2aa859103ea) (w 0x175c2a08a1704fe 0x1632210c5af006f 0xfac1b3432b8656 0xcda2bec7c71c5a)) (q (w 0x164a0d3c0d9034e 0x66c3968181020a 0x16364fa856a866f 0x2f65ca81010179) (w 0xaa2c9cc930885 0x2a5c4a283fb0baa 0x236c51588d88057 0x14cc0b080168ba3))) (q (q (w 0x2222f1c599083e 0xff436d85350a86 0x36a044c3050bfa 0xdb227fc2dd09fe) (w 0x56c2cd45e99362 0xe5c02a8a208bd7 0x40409545ef8726 0x1b14101821f004e)) (q (w 0x28dc2de85c10ab2 0x2ee4483412b81be 0x85c384421f91f2 0x13041dd404b8096) (w 0x164450b8363016e 0x1504547861f1822 0x1a940fa89b90b5e 0x1bb21b1c5d70dda)))))) (q (q (q (q (q (w 0xcb21ddc5d90d4a 0x139431044c18fae 0x22b4520892a89cb 0x10ac46d45919262) (w 0x1a1c643889f1942 0x69648081a5120a 0x12a423784cf0b55 0x150c1dc446f86f6)) (q (w 0x14d436d80230062 0x88444c402385fa 0xaac06c4221858e 0x284c67b8c6909de) (w 0x26fc3e98a6d130e 0x23dc4c18a711156 0x2e419885168773 0x30fc62e8cc11422))) (q (q (w 0x29b2254c20114e2 0x13c06c45178d26 0x1f4c36d86030c02 0xaa40ea45178a2e) (w 0x1b6a0eac6251a5a 0x37ac05c821503e2 0x1a52154cc3f18ba 0x7646438a5d0556)) (q (w 0x1dfc63089eb050a 0x1040cd87a70e96 0x29942ac830308a6 0x17f406f87fd0db6) (w 0xaa22acc38714e2 0x254c07645ab94e2 0x2c122dec15b01db 0x2e43bd818908ba)))) (q (q (q (w 0x10ac1c2460580ce 0x30fc62e81f08c13 0x15720f8ca710db6 0xada305c5450662) (w 0x239215bc2f9073e 0x29c406c46138812 0x61a30cc6930d22 0x22ec20d833902ce)) (q (w 0x48c50b87d50f82 0x230c5f086e70d26 0x22e451988c10b7e 0x130449441879182) (w 0x1b5c01481f11236 0x28cc45144c18db2 0x61c3e084c08c4f 0x8ec15180d88c6b))) (q (q (w 0x3843008b7b0542 0x65c5398a0d1422 0x26fc53884bb0666 0x3664d9891b1156) (w 0x13e300804f034d 0x1f0409184a90c4d 0x26cc0c3849301b2 0x60423d8be081b3)) (q (w 0x7ec10182170056 0x1b6c65382c7197a 0x118c44988d512ea 0x246c3e080a701ce) (w 0x3644d981871262 0x1ac41bd40a78c6a 0x1b54301804e81c3 0xf142a88022809f))))) (q (q (q (q (w 0x1f0407383b109b6 0x317461f804f0db6 0x18d44d980d9014e 0x15644494023830e) (w 0x239c46a865719d6 0x1b6417f82fd0982 0x29e498891b0162 0x85427385c10171)) (q (w 0x34542ed8ced142e 0x106c05385690db6 0x248c48d85fd14e2 0x7c2053c7fd1262) (w 0x16aa06cc6d70db2 0x30fc06c89b3009e 0x8c053c0a7009f 0xb42011c1870926))) (q (q (w 0x8b405883390bb6 0x1814006843705fa 0x93c5d782a10c4a 0x1c745cd82e7009a) (w 0x236c215889f04be 0x267c38580b9000a 0x30fc066875b0262 0x22d45918cad0fca)) (q (w 0x23f42498907120a 0x10a430640238046 0x3661618892809b 0xa7a0d3c2c31115) (w 0x7f20f8c5bf064e 0x154c61f841b0162 0x317415486db03f6 0x22343e685fd142e)))) (q (q (q (w 0x69c2df81f10586 0x61c1c2804d070e 0x136011837500e6 0x36402682c31129) (w 0x1cc0c38385070e 0x1446d404d8046 0x22d448283850856 0x22ba011c023009a)) (q (w 0x60444b8c970bc2 0xce406682311176 0x261c2ae8be102ee 0x1b5436c85450a86) (w 0x48c34986910dce 0x28cc22c8a57142e 0x22e446188b30b7e 0x17ba026c8c10faa))) (q (q (w 0x157206cc2f90c9e 0x37c653820308f6 0xbf43fe889312ea 0x12942f1418791aa) (w 0x16b42e0832d1252 0x150c19b41a78ffa 0x69c52b8be517c2 0xac4738187023e)) (q (w 0x193c06c88d515ce 0x246c5dc83b914e2 0x1ff449888f71306 0x1340278023009a) (w 0x170450b41878046 0x128c36c80070ad2 0x248c48d85fd0836 0x1164014804f1262))))))) (q (q (q (q (q (q (w 0x8c0268187014e 0x17c2f088ba809b 0x2f840bb82e50672 0x37ac2ae86e70d26) (w 0x285c36a88bd156a 0x16fc22c8a571522 0x1f5445c88c31166 0x12c36d404f9182)) (q (w 0x33ac0fd832511ce 0x224c48d87fd12ce 0x248c2fe88f7070e 0xe141ba88930472) (w 0x8c039804f070e 0x8e402a404b809a 0x33ac46f40a78416 0x33ac44241879116))) (q (q (w 0x7c4646800711b2 0x144d381870b7e 0x12c053838718ba 0xdd4011804f070a) (w 0x29da003c04d00e6 0xb3450b83330dc2 0x33dc02481db0082 0x227c12f8b9b0e3a)) (q (w 0x4c400288db0856 0x32b406687af0eb6 0x22d461f8b230fca 0x69432b8907120a) (w 0x22d447e802311d6 0x1446d8609000e 0x1e00388b5120a 0x24642df87c10761)))) (q (q (q (w 0x24b2025c92d0047 0xcc42aa404d80c2 0x1b64180830318ba 0x16fc6248201032e) (w 0x185406b404f8bfa 0x1864728a310812 0x16fc373804d07ae 0x248402788a90726)) (q (w 0x2f32053c92d1232 0x12c05341978cee 0xc430540a7917e 0x16fc37383dd18ba) (w 0x4ac018c92d1232 0x125a06fc91901be 0x18b4654852d1656 0x1b0c3698797045e))) (q (q (w 0x1440e9839f028e 0x37c44882df056e 0x194c17c80a711a6 0x16fc45f804f1152) (w 0x2484249892d1232 0x3f4472404b8096 0x12c481404f99d6 0x33ac448404b800e)) (q (w 0x22a407e802511ca 0x23d445f80d9125e 0x183c358846e804b 0x145c472804d0a82) (w 0x23d458388a901fa 0x240c49682fd125e 0x29e1d8892c809b 0x1340538a8d0375))))) (q (q (q (q (w 0x16fc45f802511a6 0x2464481804b125a 0x18640184025800e 0x248456c8a570a86) (w 0x24b42df88bf004a 0x2464481804b11ea 0x16fc1d84025800e 0x96c0304031925a)) (q (w 0x22441c188a90062 0xc60398375117e 0x22fc01882c3009d 0x9403989191206) (w 0x24b2018c007125e 0x33ac703404b938a 0xc447a804b1122 0x240c48c85bf117e))) (q (q (w 0x940398007125a 0x1c9c0e287a0800f 0x9606681310e7a 0x188c2b282a703c5) (w 0x297c5e6403182f6 0x1ac41bd805b0826 0x230434281230c1e 0x56c07688bc8097)) (q (w 0xf4417283c903fe 0x1b8c3728b030b8a 0x32b418b84090096 0x225c02f88b9167a) (w 0x362025c7d51182 0x12e025804d81ce 0x2b42012c0490049 0x22e4144804f8bae)))) (q (q (q (w 0x1a4420986e700be 0x18646187d51182 0x184053c4130dc5 0x330c23e40619182) (w 0x22c454580df87f6 0x48c34386b106f6 0x22bc460862b0d0a 0x56c64e85ce81db)) (q (w 0x1ac41fa837b12a6 0x7fc38e88bd0572 0x170c57382e5054e 0x5ec02f88b91162) (w 0x1b8c37285ad07a2 0x1f54460862b01da 0x225c02588af1186 0x5d4144406180c2))) (q (q (w 0x175c3738a970bea 0x18c429688b90826 0x230434281230d22 0x12c45788c30faa) (w 0x3f603082f90c9e 0xd6c64b806b0455 0xb943a5830507f6 0x29c460412b819a)) (q (w 0x19cc2cd40a781fa 0xae40ad85cf07ea 0x181c64b837b00ee 0x22c445e86d70d62) (w 0xa9c62086710c46 0x170c573812b0532 0x1b942d6817b1172 0x230431580ed0dc6)))))) (q (q (q (q (q (w 0x92c17c88af0faa 0x12c46180a70c9e 0x5ec19d404b80c2 0x196412a406182f2) (w 0xb4a053c5d70776 0x133410c80170086 0x19ec613824f0992 0x24402d8015054a)) (q (w 0x29c49482f70c1e 0x1b6418181f50d3a 0x11c2eb8aff1372 0x18402f891b11ce) (w 0x22ac014868509de 0x7d430f4043937e 0x246c2eb80619372 0x10e1a7804300be))) (q (q (w 0xc3018b5f0a11 0xb9c127822d001a 0x273a006c2010e3a 0x228c2eb89b9059a) (w 0x1dcc3d98779001a 0x4e4098874f0ebe 0x1a1c3498691000a 0x153401480430106)) (q (w 0xd3c025862b000e 0x13bc4cb827e8087 0x11c2eb868909da 0xbf4575805f1236) (w 0xa431589bf11aa 0x9442ee827e814f 0x2bac10d86e10302 0x804006824f0fee)))) (q (q (q (w 0x1de43a780cd0d0e 0x4e43af82e70262 0x3b634980830d22 0x60445185b317c1) (w 0x334076889915d6 0x1a4c34880830442 0x15340218029014e 0x10e025862b000e)) (q (w 0x165c39b80b70319 0x1b543018601154e 0x13bc27186251a0a 0xf8a053c06309da) (w 0x1ff409c876910be 0x32e413f40ed82ee 0x175c0df88d515d6 0x1c1e988e71236))) (q (q (w 0x1f0447b40fd8c56 0x3f4076412b88ae 0x31ac09580d11156 0x118c2ff844b0976) (w 0x29f431486d50dae 0x10c02588ab137e 0x2dc2ee8cc481db 0xa8457589bb0302)) (q (w 0x321c006871d0daa 0x1d3c05c80cd0402 0x4c43bc81390ebe 0x16ec5f185b9187e) (w 0x1b8c2d988a30dc6 0x10c076862b0a9a 0x2a9a021c04b000e 0x12ec19982510dc2))))) (q (q (q (q (w 0x33dc02480410006 0x1ce40988ad50402 0x330461f80830276 0xc3e088f88007) (w 0x1d7c100854d1736 0x30fc40080830272 0x1a1433d84bf1982 0x2904495860f0d62)) (q (w 0x2472001c931115a 0x24c400180b79606 0xe02580070086 0x117c4cc85810b19) (w 0x246c00385f10b5a 0x80c29882f68087 0x2e942f880470b6a 0x2a5c296804311ee))) (q (q (w 0x2bfc34e86d315d6 0xbf417c864f0ffa 0x13446a891b0bae 0x3b6001804b0d0a) (w 0xe5428a85fb09c9 0x193c00384930086 0xb12021c91b0bae 0x143c0a7862303f6)) (q (w 0x2e40c087390542 0x5a07ec35f0276 0x1294282812b85ea 0x31ac49482ef07a2) (w 0xef4315820310e6 0xcd20a3c64f0d3a 0x16d42f9817502e6 0x23dc5d2814701fa)))) (q (q (q (w 0x215c1de80b30086 0x2a5c1fa8c550d3a 0x246c2eb89b915fe 0xbf4076864f0ffa) (w 0x235402582c715d6 0x245a021c003009a 0x160409182911606 0x48a076c7c108be)) (q (w 0x4aa07ec6850326 0x12944af850510ae 0x245c0c081af0d62 0x33417e82c715d6) (w 0x16e41e888cd0652 0x1b8c3728b0314ea 0x153401480ed01fa 0x193c61f8083000e))) (q (q (w 0x15aa076c2f9009a 0xec44fa812b8b5a 0x1f0422f85811332 0x2bac5f08180828f) (w 0x12c0768002829f 0x1a6c36940438086 0x14fc27e853b0a9e 0x27d42b5856d0b96)) (q (w 0xe544a18999007e 0x2dc49840ed8f82 0x10c49883ed0246 0x160407640038006) (w 0x3b602485068087 0x56e6568cc11145 0x26644fa812b05e1 0x19342c083951286)))))))) (q (q (q (q (q (q (w 0x2d7c1528b9a8257 0x1d7467588930092 0x1ff417e804111aa 0x4ac47b8cf702e7) (w 0x3844948689008e 0x239c48d87fd0d0a 0x254c294856e82f3 0x112c25d80e101a2)) (q (w 0x29f453686d708c6 0x22ac4df88e702f2 0x17c00380030096 0x334370814e82f3) (w 0x1c341998221118a 0x1f7436f82fb01de 0x3841bc88df1bee 0x1a4c348860f0d62))) (q (q (w 0x1eb20a7c6850246 0x1a9c4be4193913a 0xeec1bb84c304f2 0x5fc453861d089a) (w 0x102c14685ea834b 0x3842f1869712a6 0x7ec54281a5034f 0x1b5c03241a58402)) (q (w 0x69431486230896 0x1d5c3bc878b0326 0x4e4098806703c6 0xf742a6802902b6) (w 0x1b8c2d686e507be 0x5e40038147029e 0xa602f80030096 0x19634280e10245)))) (q (q (q (w 0x34cc29481cb01d1 0x3a6070869712a6 0x4ae48d812b000d 0x21cc3448a3f0171) (w 0x274c15c81c702ce 0x53e163894507f6 0x15fc24687751aa5 0xd642cc80ff07ea)) (q (w 0x8ac11b823300da 0x7cc0fd874f04d6 0x1a241dd80470116 0x53c47380e11252) (w 0x193c3fe824b0c56 0xb1c573868505fa 0x13446a891b0256 0x1a1400180290096))) (q (q (w 0xfc2b985988257 0x117c4a184871332 0x1ac183414f8c9e 0x1ae1fd835b13a6) (w 0x1d4c3c4827906ed 0x7ec22684570302 0x188c31088730776 0x254a0adc4631252)) (q (w 0x56c07081a70a52 0x2b9c315806b11ce 0x4ac0a788f7058e 0x1c48d804d11aa) (w 0x12c00180290496 0x29d40d3891680d7 0x1fb437185ad0652 0x9e2070c0070a9a))))) (q (q (q (q (w 0x198c0fd83770d4e 0x19c41dd844d09be 0x1e1c4688e110bfe 0x231c05c81a70ea2) (w 0x30fc00287d916b6 0x1b8c2d68b23195a 0x1b6c51187208257 0x215c1de80b30542)) (q (w 0x59c2ec86ed0d3a 0x2b9c16389b30172 0x32b4591812b05fa 0x134327854d187e) (w 0x3f40708007029e 0x1c32782f9029e 0xa4001804b00d6 0x1de403287ac8053))) (q (q (w 0x30fc5918cc10262 0x15344568e030402 0x24c4001804b000e 0x53c014891d1002) (w 0x1ae00180070926 0x1d7c5cd80e91ad1 0x16441008cc10272 0x24c461f8801115a)) (q (w 0x86405f806c81c3 0x7cc0fd826b0312 0x113417e86db0172 0x235c2ff801b0ce2) (w 0xfb43d2892b1682 0x2c8c47480e10c9e 0x1ac47c8005187e 0xa44988801123a)))) (q (q (q (w 0xe02580070006 0x6e1fd82af0de1 0x1ff40b980a7008d 0x5cc25e402991ce) (w 0x26843fe81990862 0x24a44918a770d12 0x7ec05789848097 0x10436d8d1504a2)) (q (w 0x1ff40a5816f0f56 0x7941a1406b8bfa 0x17f44f88cbf0672 0xf6c037406d9882) (w 0x12f2053c06d00df 0x26e412a84330052 0x11c18186d90bae 0x11a2014c7fd09da))) (q (q (w 0xa42de8c270a5e 0x11c17e88d50096 0x37244d0868509da 0x22ac4df8a7d00be) (w 0x23043fe80070a9a 0x106c2fe89f11236 0xa649880031246 0x13c42258a4d126d)) (q (w 0x5c34e8df3008f 0x273410c811b15d2 0x102406b884305aa 0xbf446a804b8726) (w 0x17f45c186db11ce 0x75c37c40af9246 0x1e2c4948df31602 0x27c40b7899f0296)))))) (q (q (q (w 0x151c03540e19246 0x6f41fa820e80d7 0x310c09483b307a2 0x224c05d80c1017e) (w 0x11c421d8a7b0a96 0x1ac60a846d04f6 0x15341a780e10cae 0x2bc36c8d150496)) (q (w 0x25cc04587570282 0x17f44f8841b1236 0x8940cf412b9246 0xd6c5ca8d011372) (w 0x1d5c09588d518aa 0x25cc0a0808b0e72 0x17f44f8891b11ce 0x2bc36c8d150836))) (q (w 0x1264013412b9246 0x147427385f713d6 0xb544498219025a 0x68446a839319d6) (w 0x26e40358ced15ce 0x27c448d8b010bae 0x3454125841b0bfa 0x278db2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3758301189),(1,127005673594936),(2,8389091381),(3,1736884),(5,1906771832616264273028881444192302),(6,29598798269414128196222977064205768087205761613865),(7,27203930368168594872877060),(8,23576857594774246886965257),(9,128658363621468),(10,1062978720179380399),(11,13825851550),(12,130306625151181),(13,972847342460272695),(14,120959836307546),(15,23576857594774246886965252),(17,1040442023230767189),(18,1416228002494027809485154854404308413647626244),(19,3793229058004110857026603128913973),(20,810740300225912888),(21,69823288074221679716786206),(23,102816485286052),(24,267424670710416444194231394308),(25,71335294362929935181734050),(26,127006143865001),(27,4685950429615216091221),(28,8523418180336443785367),(29,905323592807555193),(30,959377233763803315),(31,127008828022935),(32,1787965339506991108),(33,8560329698826633216091),(34,1067480119575486633),(35,1071985917823574119),(37,69520134534376393983098983),(38,15503646889),(39,572025878663094301),(41,64382716368401679103885474),(42,13423018121),(43,13423149193),(44,8781708649255073521826),(45,8781713157805590405275),(46,7969930299079227113641),(47,12080971835),(48,38386973864503724565020726),(50,1040434326649282650),(51,1842014031989407748),(52,819723310022991913),(54,38388006922703697042702340),(55,68725584125981),(56,8634071626479874457757),(57,12215287865),(59,13691617436),(60,8560329685081529950377),(61,1035930181091246174),(62,1053942376751874084),(63,102266796179507),(64,85232590976020240381853719),(65,68725584076829),(66,12396648917279309365280),(68,2576121061004406556806915383558148),(69,222656339492894),(70,972878685253345428),(71,855785096552456355),(72,1071986469458370723),(73,959373385405841557),(74,13289119903),(75,959378882964111529),(79,837738258221596725),(80,38388006895674952721588228),(81,116561655193636),(82,100616656674969),(83,4686036001306603642884),(84,102816485294239),(85,11476992165),(86,71939794188746147996696745),(87,8486263452070729891893),(88,69825901371471),(89,13020446739),(90,314474552858389679604389625860),(91,69277622042715),(92,1747438439814627332),(94,4685738737890257813523),(97,524942193923226597285644402839),(98,116558635663509),(99,124257834385557),(100,960674417293122320165440536628),(101,819753549076562071),(102,1769956437951479812),(103,7158138430403755819156),(107,873802793664045225),(108,127007016280233),(109,100617462005913),(111,38387305941907704065220658),(112,38884584145391879461527225010617647134),(113,10182836931263069331474),(114,959378883836551337),(115,127007083389097),(116,8671010163267950813274),(117,873797844385079445),(118,2693499385127941414937),(119,13020618931),(124,106665380077737),(125,8707921672961711882405),(126,8560329691678129496173),(130,1252017190694215698),(131,990909028359397529),(132,110513066680473),(133,873798943896707223),(134,1044962122042900633),(135,8486430116046624325785),(138,109957270380564),(139,106663500832919),(140,106664910143639),(142,819742003801809045),(145,15704498285),(146,8389410861),(147,954852741670437013),(149,569516800234119379041439383605),(151,130300517294165),(152,1783467236833591300),(153,8670992148869508694197),(154,7010587004609114611861),(156,1823999633479925764),(157,1805985234970443780),(158,65591014931162157737558165),(159,64382458077957500022628501),(160,220457316237342),(161,81919790981188),(163,127007888842877),(165,224855362748446),(166,103366375415956),(167,1040448625401208922),(168,584378731052128619432391254164),(169,69825901027375),(170,70729097265500169579045018),(171,3505232689414258737191),(172,873787398689087578),(174,7951019039184313195844386435612676),(175,873787398823305306),(176,102815008776282),(177,873801142919979098),(178,544969643463712790),(179,213860246470686),(180,837756402579759195),(182,3542202753600092225566),(183,217708537167902),(190,15772082339),(191,1053941280126369860),(192,215509513912350),(193,959370087005331609),(195,100611756867608),(196,1751936541212688388),(197,117111478722713),(198,1787965338231652356),(199,995407679983075497),(200,7379454317792424280084),(203,7010609527556194771096),(204,128658296504390),(205,1769950939722170372),(213,7969822189595405647962),(219,227806659927640986616747671556),(221,1062978720179486889),(225,999920077448519770),(227,314470319957642904091991719960),(228,38387822455266260629774389),(230,38388006895683750760710148),(231,101553347930357050391134228),(234,255045269579580267613238132764),(236,10846928737761728200743),(237,21104029974469334850386011432547450884),(238,2535568625127206018338608933863461),(239,572025878663094296),(240,8523418180336443785369),(241,237712598388891330329757057028),(242,314460346836157933512206548996),(246,1044962120767660190),(247,8634112146777865699368),(250,8523595823),(251,463899901496205347),(255,7181017129),(258,10773132750418941878306),(259,314470321617782305734646792196),(261,127005875314824),(263,855787295575711904),(264,94569275629730),(265,10182981076687983411221),(266,1751946989861617668),(267,1769961388371099652),(270,1468230108203786275),(271,954873080621834331),(276,10846928735012546469922),(277,10847144907794660253730),(278,10847144912193109418018),(280,2804202359321729925138),(282,71939794175218853084512414),(286,824258247879614554),(288,188182603630472384435493945348),(289,572010485097390135),(290,1035923583082487970),(291,1967626487858455394482401742913540),(292,71335294362929936121258146),(294,129208119910581),(296,1787979085415464964),(297,14499703851815465615364),(299,65965109741414274247610344732266708996),(300,102816619602077),(301,8053547061),(304,8707709974640019710116),(305,1071985918763180202),(306,102816485318825),(307,6789194545579406164120),(309,8560329691677660070052),(310,1040444775902650537),(313,69825498669141),(319,314468810276265557482871078942),(320,15503630499),(321,2089330851116373630843831474962436),(322,56631426072623),(324,32946032764349315459284996),(325,8781713157804248031390),(329,1044952225498603715),(331,1076488966285648034),(333,1058448728917385385),(334,1751970081485447198),(336,213861655527428),(342,1765453939111059511),(344,1071985919098699949),(345,13825990843),(346,71032730740510171787002023),(348,4685950432361981526046),(349,56826413423918640950165658),(350,1062978720179544154),(351,572015983460827177),(352,129206375243866),(353,110513200898201),(355,572023676820955183),(356,529518912249085397642042568213570787926020),(357,8670929080880995778709),(358,13503588677389030006815),(359,8781708627814798188713),(360,16118796188536466591608848874272399364),(362,102816686727334),(363,100067035119783),(364,846779546229661850),(365,58830784946249),(366,100617462079641),(368,122060556288090),(369,351307712057147422),(370,22971841336692315527544836),(371,167129056133164),(372,1987886615750325720662679362961412),(373,100617059221563),(374,8523328119890110709896),(375,4095654622004349616158),(377,1040432680335098020),(378,7158192487895150117023),(388,959378882964062357),(389,8523413688832585293982),(393,22971509232241996432949276),(394,8117540287063193460898),(396,71939794107669258733920432),(397,104465887043737),(398,13020651699),(399,14228111453),(400,855785096552505507),(404,4612167956369712259076),(405,240186060320607384854585352213),(407,32643801340972504824741916),(412,314474552710730131132458958852),(415,999907981947846809),(416,172880557788473845234996022732917355782148),(418,1040444776171102361),(421,8670929084730360348836),(424,918840989363691674),(425,1053968765165502558),(426,1058448729051619482),(427,5719872268765808202900952330764306),(429,571989592027619366),(433,38387342812895447479697412),(434,128108608413877),(435,70729097265500169176367258),(437,855784546461073467),(438,8523323608043005337778),(443,6693509638619974900721425469423658),(444,1071986469458436186),(450,92367097372725),(456,8486326532155280474265),(459,127005875314841),(462,8117540287063461896354),(464,959373933550968982),(466,3732416506927949220889058504548372),(467,8781695141206916980889),(468,1058449279075770522),(469,3468402267055121195059),(470,562999986904825860),(471,1987886613936826247715452528852996),(472,15704498268),(474,837753101695262773),(475,14832795821),(477,69826169806927),(478,1071984270166532259),(479,110621361551683333334089763),(480,126452293812262),(481,106663500783767),(482,128657088397405),(486,581900431941196392972229640360),(487,1044962122311393487),(490,71939609590684527153717406),(496,7969952816527339593890),(501,842272647731691668),(502,129208119795838),(504,7010577996310549627037),(505,112712626946228),(507,1071983718397665459),(508,314474552710730139378796167172),(510,69825901060143),(511,102816485286051),(512,314474552710815718219090157572),(518,1035944469776203812),(519,100617260753065),(521,98962288369716),(523,815249947368587327),(525,8523669551),(526,12483723384),(527,1058467972988395610),(528,572015433302630485),(529,69825901223974),(530,1040448624059105429),(531,6752260501942509068328),(533,116560783286356),(534,64382863973879465500647514),(539,4631060530),(540,3542202753600092364846),(542,8523418196279563821224),(544,122059347935322),(545,98967321255976),(546,8707921660866949849258),(547,1035952722691031239),(548,8117526769114331381850),(551,122059079737503),(552,8486376073401455673506),(554,1040453573941592214),(557,61028600242249),(558,11953868503918762827842),(559,127008761356489),(561,15704490083),(563,3800308532600990146585),(564,8707921669663378333786),(565,1053958869426716765),(566,31132717862433863353253918),(570,837769597523804217),(572,1468216364308684866),(578,104466155479210),(584,1035941177416278210),(586,3579091728801565548576),(589,103366375415972),(590,918833841732657300),(591,1071986469458518211),(592,752131927653613609),(594,1058473471284469929),(595,1058450378654703779),(597,918833841128571028),(598,129208120107174),(599,127008761307337),(600,846776247090700436),(601,12027741060702021165091),(602,14647156197320001077252),(604,842272647664648340),(605,544964695325745172),(611,113813212455002),(613,112713566543962),(615,129206240960602),(616,113813078171738),(618,129206509461594),(619,14966972506),(620,314474551788383930695167729668),(621,954863184950042678),(622,8707921657017383936172),(624,113261980065942),(633,959370086870974617),(636,130857387450534),(639,8486326532155280498841),(640,7527127365519842476188),(643,274750365541539848),(645,819738703521849401),(646,68726657867821),(648,4464440851152645595156),(652,116556554788937),(653,2089330851116558156825316546543620),(654,436900847008587801),(655,8671010163268890566825),(656,14966579290),(657,954865387798429759),(660,121510330343514),(663,121510330736730),(665,122060555894874),(666,53881774465043),(671,122609372217435),(677,14757800629119163580434),(679,121509726355547),(685,50583239802885),(687,6715425583129092997172),(688,126455917600820),(689,8523418180336443785364),(690,6577430605),(696,5503410211),(698,155586130198558),(702,4746564224816147030676105101246615),(706,8560329682882506670243),(707,314467903397424398024279801910),(709,1071986469458534595),(711,990902981179383898),(712,128654135771189),(713,810740302104961081),(716,14966702170),(717,918838790138970266),(718,1053968768722395188),(719,4464440855001540378649),(720,116561655349317),(721,1751970081216643102),(722,8633923006042299736223),(723,15704457325),(724,38388006895682651181973508),(728,8191345267310241005658),(734,129205166891098),(741,16040911006),(742,127007888842847),(743,990902981246558298),(744,7822320309440153927738),(745,59380205166659),(753,1058466871261904986),(754,1058467972988379226),(755,1058466872469864538),(756,1040444775969775794),(758,1058470170266607778),(777,105015642357818),(781,4686035998008270356504),(795,819747499614871609),(800,22971841336692315527487492),(810,900789200881360978),(814,563009333626347573),(815,120960574890180),(816,38388006922677856573292548),(821,817073675336435017756311044138),(822,8560329705974465675459),(824,8389484580),(845,15906717853),(847,837769594772652126),(871,102266595188891),(889,68726054035529),(892,69826169856038),(894,1071985916481134748),(896,918838790139035802),(908,8670825501939333480621),(909,1040440927611838622),(910,571987942156083236),(912,14351972259497553444882),(913,855787295441494176),(915,3252501),(917,1071985919501590726),(921,3186971),(929,3219749),(930,3252517),(936,3186987),(956,3252549),(960,495452590436933699),(963,3187019),(968,113261980065945),(969,102816619503766),(972,846779546430947482),(973,9740209672178912002072),(975,16040943774),(977,99517077889177),(991,13020602547),(992,15772475593),(996,3800470662737129971748),(1005,126457461932231),(1007,1058448727709048926),(1009,855785096552530079),(1015,102266125508775),(1017,100617059377302),(1019,544968543952085028),(1025,70124486732197370409590948),(1027,1062978718233223331),(1035,68725181472797),(1037,59380540481577),(1041,6789217068525479542932),(1061,127008761045161),(1065,569483248557709473859642834972),(1067,130857454854339),(1069,104465887043750),(1077,8523418196279832281269),(1083,126452226678852),(1085,69823804902848700724215863),(1086,128651317190692),(1144,8560329682881969725576),(1177,128657088553020),(1181,8560329705973794521246),(1184,116561655103557),(1186,69826370822199),(1188,1035881796807999526),(1189,113261980008599),(1190,128658296397920),(1193,15906726044),(1194,1044962122311131319),(1199,1071985916682657955),(1201,15772475570),(1202,3800308533151081578537),(1203,1035896089720987684),(1205,1648378493627318303),(1206,959367338091905177),(1208,1017924579749290053),(1209,69825498406943),(1215,129208120066218),(1217,109959484973125),(1218,7248601124),(1223,6107602949),(1224,3252551),(1226,1040455772226789542),(1228,127007888842902),(1230,68725986779165),(1231,3252519),(1232,6912770084),(1233,843781),(1235,1884165),(1240,13825990839),(1242,104465887043734),(1243,68726725189715),(1244,69825498669118),(1245,252231819259576340),(1249,14227824645),(1251,102816686710948),(1257,8523472958),(1260,14966317166),(1262,69825498570784),(1266,1071984270166999241),(1269,6912786470),(1270,7382818886),(1271,8781695141207789322393),(1272,69825901379663),(1277,129208119943349),(1279,127558852821199),(1281,16040058942),(1284,15704506477),(1291,69825498677279),(1294,855784546461098150),(1298,6752323574330410852500),(1301,59380205264969),(1303,8389484636),(1305,68726725288021),(1312,68726657818665),(1315,7181344845),(1319,7158138430403755819029),(1321,7010609521507941212313),(1323,50583239802953),(1325,121510263611548),(1327,12684599388),(1329,60480052191267),(1335,495452590436704297),(1341,117111277412505),(1343,855787295844262058),(1345,91816133935174),(1346,837761893560393765),(1349,102266796671027),(1351,53332421550100),(1352,8389484612),(1355,69825297080375),(1356,69826169856094),(1357,15168102581),(1359,68726658179157),(1362,7379535349597751361594),(1364,1044962120498880663),(1367,15168192693),(1372,1040435979809603753),(1373,905325783575633975),(1380,116560447119414),(1383,15705358435),(1388,59380540809289),(1389,100617260621977),(1391,571990141984759834),(1395,69825498374175),(1396,7382818854),(1397,572023676820955167),(1399,122060287893699),(1401,10805797016),(1403,131404928303231),(1404,14497136735),(1406,954873080554692680),(1407,69826371133531),(1409,68726725288027),(1411,116561655300165),(1412,1044962121035882659),(1413,69826370789423),(1415,3680028592285670980589248279334514784429506594),(1416,1071985919098699932),(1420,562980743304069149),(1422,499930348655099951),(1423,8523224523902394089635),(1425,68725986730013),(1430,1071984270166769859),(1431,15772180658),(1432,129208254480586),(1433,15772065955),(1435,1035927981128663110),(1436,7248633924),(1437,824258248886730900),(1440,128651317190724),(1442,116556689055837),(1447,71939757146614470708412578),(1449,8117526763618786795673),(1458,819747501359702073),(1459,959367887847833757),(1465,46734747705364),(1469,53332018872397),(1471,69520245219352135603650710),(1477,7181320242),(1478,1022421581367271574),(1482,571989592027619350),(1484,572015983460802601),(1485,11215872622586547699720),(1486,13624737989),(1487,855785096552530073),(1493,122060086370457),(1495,544964694386090003),(1500,53332421550153),(1505,328801260268757017),(1507,122059281064089),(1508,11215872623686059343880),(1509,129208187412678),(1510,103366643867802),(1511,1342130966160039973),(1520,69825498677327),(1521,884741),(1530,127007083389081),(1536,104465887019161),(1537,127008492822678),(1546,1801489334609272867),(1550,1053968765165699183),(1554,959332697703366680),(1555,112162736890010),(1560,69825901322319),(1564,120960574922953),(1567,8389042221),(1568,8389091373),(1569,270246767524782099),(1572,68726389317673),(1578,837769594772881471),(1579,71939794188730202729169068),(1584,1468216364308684869),(1587,71335294344902343740719266),(1603,59380205002793),(1611,571987942693027887),(1618,8781690615065019236521),(1622,8389402701),(1627,465521978620982868001753358418),(1631,8389451853),(1633,571987942693027871),(1644,68725584338964),(1645,68725584339004),(1647,14832083052),(1650,855784546460942375),(1653,12550856857),(1654,8523096095),(1659,4899495972),(1662,954870333856481429),(1664,69826169856062),(1665,8634112156677161943098),(1667,990910679572979865),(1670,127007486189734),(1672,124808261599429),(1674,463901551501918253),(1676,68726725238869),(1679,94569275646117),(1680,68726658179163),(1681,6789217068521452486717),(1682,828761849184886891),(1684,59929893904416),(1686,7248601156),(1689,13691756731),(1693,13691756725),(1697,102816619372694),(1698,71939794188730202393526444),(1700,56826302738952798155849876),(1702,4464440851152175808532),(1704,8523395661787611512982),(1705,1040440927007817886),(1711,127006949236919),(1715,1040456322788171959),(1718,100617260679327),(1721,455615133428830154071904788553),(1729,117111143178393),(1731,120960574726297),(1732,127006949154995),(1733,1022418282630906004),(1736,70126036389318246668984456),(1737,914291204744372322),(1738,1040432680335097992),(1754,959370086871089305),(1775,10201006085),(1781,68726054101069),(1782,6936791021115222990996),(1785,1053968765165731951),(1795,837768495127003228),(1800,1053942376751988790),(1808,4686017986905946644521),(1812,815249400431673492),(1814,106663500767381),(1818,737844302162181460226912567322),(1820,846777347407683748),(1822,116560715554874),(1831,117110539198617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456790 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19aa025c04b1245 0x24a46f981990876 0x1bac0b2406b9262 0x34a42f889ed0242) (w 0x2ec109800f0876 0x159427483e3066a 0x34543fe869500c6 0x50460a87670e52)) (q (w 0x1b64661814b0f56 0x3e2fe89f10836 0xa3426785990881 0xfd41d483cb0166) (w 0x2fc19a816507a2 0x34b421a854b0176 0x1ac32b85bd001e 0x30543c5875704f2))) (q (q (w 0x330c0a0814b0116 0xe8c013804b11aa 0x2bc36c8d150256 0x17f44f8841b0052) (w 0x2304491891b1262 0x3e00180070a9a 0x1b6c15080d303b5 0x1c744dd82cd05fa)) (q (w 0x2e41008a41001a 0x3343d7875b0e96 0x30fc59181310ef2 0xb3413f4027995a) (w 0xa62eb8d210b66 0x10bc1c9840901ad 0x1fc417e8041119e 0x110414685988097)))) (q (q (q (w 0x1a7405984cf0d06 0x233a031c6ed0fbe 0x214c16082c7184e 0x18c2ea85d90882) (w 0x17fc15085bd059a 0x12c36d85fb159e 0x1ebc01388a50052 0x238406680b90262)) (q (w 0x146568b23187e 0xc45d89150fe2 0x2f82013c0070a9a 0x1c7416680110dc2) (w 0x345cd8c870fee 0x3636a82011482 0x1ab4287896b06ad 0x34842a485b303ea))) (q (q (w 0xcd2008c5d715fe 0x277431081210dc2 0x4142a5843717c2 0x214c202835d017e) (w 0x1b6436a815d0572 0x34115876d0e5a 0x1d2c3ad81310ef2 0x2e43998011182a)) (q (w 0x4ec00280cd0f5e 0x30fc3f88cad1646 0xddc2e981dc8053 0xb3434388770ce2) (w 0x1d4436a82790052 0x1ccc0088c150f0e 0x1406687af0172 0x1fc46568b230276))))) (q (q (q (q (w 0x6f41074029987e 0x2ec621812907a2 0x1e4c21780ff0a96 0x102467580d7111a) (w 0xa416388cf0726 0x238400688a50022 0x1d6c3a5813b000a 0x2e439980cd0f5e)) (q (w 0x30fc59181310ef2 0x22ec48a87f1195a 0x9c003854d0006 0x360078003124a) (w 0x104c2f185bd06a9 0x2b9c37388af0b5a 0x32fc45c866105ca 0x25cc37688b10b3a))) (q (q (w 0x17f409286610bb6 0x1102008c8b91186 0xacc2cc802789aa 0xa62de83c905b2) (w 0xec437383d1196e 0x444ce85c51162 0x17f400786db05f6 0x230c0068003134e)) (q (w 0x2fc2a5404b9172 0x157c111835d0876 0x1ae45786d9112e 0x73426785d50881) (w 0x189421a854b0166 0x1d0c60a824b040a 0x330c0c0814100d6 0x16f45e683a9115e)))) (q (q (q (w 0xec437383d1009e 0x444ce85c51162 0x27c420d804b0db2 0x1c2a688c31172) (w 0x17f40928003134e 0x228a008c00f001a 0x4643c983730942 0x1e7c21782e712be)) (q (w 0x4e40ca80410ebe 0x106c65f86610262 0x1446f840905f6 0x178a025c2fd119a) (w 0x1b9c2de85ad06aa 0x233402583df0106 0x237c2fe812505fa 0x10d40c4404b800a))) (q (q (w 0x8040fb89a1175e 0x35c023801680d7 0x228c023c393059e 0x9f40c3840900d6) (w 0x2bac3ab879f119a 0x198409c80b9032a 0x245c0258b190db6 0x4942a6832911be)) (q (w 0x106c65f80050bfa 0x33dc16888828097 0xbec5458a851802 0x161a041c1310082) (w 0x321c0f740af8b66 0x1a5c23440bb8246 0x16f438080d38a5e 0xfd44d380830176)))))) (q (q (q (q (q (w 0x20e17d80070de2 0x7644f58473048d 0x10405780830496 0x2b9c098899f0db6) (w 0x2c8c33085db19da 0x32fc4f8841b0096 0x269c2fe8125000a 0x200a041c0070006)) (q (w 0x1643418b4f1662 0x185417c84cf165e 0x1642d9859480b3 0x35c047842f098a) (w 0x1ac10940598726 0x226a035c6d90976 0x16647188c500b2 0x10ec36e80630e41))) (q (q (w 0x8a469989eb0792 0x153460a85bd01a6 0x1652031c6f107ea 0x23e2a385b3098a) (w 0x34b421d849508f1 0x18c114812313d6 0x1ac02c808f182a 0x1a741fa819d0106)) (q (w 0x1bb43788a9904fa 0x267c4c887570f16 0x176c6768ae70e4e 0x4e4033813b0172) (w 0x12c59186610262 0x153465f89f10836 0x49400189a7000e 0x3392025c0050bfa)))) (q (q (q (w 0x1abc4af83c10232 0x195c0ca80870f3e 0xdcc4af811880b3 0x27ac4f682190d3a) (w 0x10bc02c818108ee 0x22b42c882010f92 0x1043d9842f01f2 0x17f40988139019a)) (q (w 0x235c20482fb134e 0x1e7c023404185fa 0x11e20487930236 0x254c26785290b9d) (w 0x9440c482c90166 0x18bc531843b08f2 0x21c3cf86af12be 0x195c4c885fd032a))) (q (q (w 0x34c217835080b3 0x2fc128818d0b7a 0x101c1ac8165044a 0x1e040c6405980b2) (w 0x141411280bf0d5e 0xfd4159835902ca 0x22b402388d700b2 0x153432b827d00d6)) (q (w 0x17f436d872711d2 0x7ec16d8b0e80b3 0x188c581843508ba 0x164504892b1682) (w 0x1de405c80050a9a 0x1ecc3b987570262 0x32b4033878b0272 0x17f436d81251646))))) (q (q (q (q (w 0x17f410087c880b3 0x2c7411383c080c7 0x8643518ae880d7 0xc5c0238a1d1256) (w 0x22b403588d70812 0x269c020805900c6 0x1447485fd024a 0x12c48e8cad1646)) (q (w 0x1c007800d0022 0x14a400e40038006 0xa1c18e8077099e 0x16f4699859b0792) (w 0x1a4c129400d81a6 0xacc26b8026801f 0x5a006c00d0b7a 0x35b408c879f0b16))) (q (q (w 0xa34107824506e6 0x2f3425383c715e6 0x234c204831719d6 0x18ac37383d10392) (w 0x1a1448c85b3125e 0x10740068b03125a 0x4648c88bf125a 0x2a642ea8d9305c1)) (q (w 0x2c0c2fe8a2f0b5a 0x442d38927183a 0x24bc48c892d0c56 0xbe432780fc8023) (w 0x9e001841c803b 0x13e46a982b305e9 0x2f3415d864b095a 0x5402d8a5f0c1e)))) (q (q (q (w 0x183c342801d0122 0x24b42d986b10f82 0x9c0068b031232 0x444908919125a) (w 0x24b200ac003000e 0x9e00188bf013e 0xb842d8816103d9 0x8dc11985990a66)) (q (w 0x22a4327814f04d6 0x16b433881f30402 0x24b40038a2f1606 0x249c0138003117e) (w 0x4449080150b4e 0xe0018919000e 0xc5c3c9840f1295 0x56021814e8023))) (q (q (w 0x9e14e8b0b02cd 0x2a5c02f804d11a5 0x102453f4041925e 0x2a640ab86f88087) (w 0x14bc03b40479a02 0x16cc030404b8a52 0x33ac0cb40598bae 0x1c452d405b8812)) (q (w 0x5c0b084410a66 0x732030c9ff0566 0x2f8400082ef016a 0x77c37681f5142e) (w 0x182000c5b30bae 0x1f8a030c84b0b32 0x16cc47e4063882a 0xbac1c288b080e3))))))) (q (q (q (q (q (q (w 0x294a041c0730fe6 0x5c2a782f907e6 0xe840418599021e 0x14944d88b9f01de) (w 0x2eac675810714f6 0xc03983750226 0xed400681228107 0x224c44685fd0cba)) (q (w 0x1c0418003070e 0x26744b98660810f 0x11c00688bc811f 0x494058808f1162) (w 0x23042b088b91176 0xd3c04387d51186 0x36003800300e6 0x134c58883e900b5))) (q (q (w 0x223c043c6150f3e 0xb5407c82190df2 0xc5c03184090022 0xe1c44a888d076a) (w 0x20c2c9807306ea 0x16a2041c003000e 0x230c46088b90826 0x3600680830faa)) (q (w 0x11fc24189b101f1 0x33ac17588e48107 0x2465d585990226 0x1d400c8c67124d) (w 0x92c3ed854f084e 0x144079831703d2 0x2e7c1b88b8d16fe 0x6e40a4814516a6)))) (q (q (q (w 0x24429f8099035a 0x2eac2c18a7b0a4a 0x6649783750226 0x1344699852f05c1) (w 0x4402d80f909ae 0x1cc00288e50812 0x22441c188a9125a 0x184a002c8bf0006)) (q (w 0x381a028c0f904b6 0x249a02dc92d0b66 0xb540318427010e 0x14402d83170022) (w 0x22441c188a9000a 0x1cc1ba80070032 0x246449788bf0006 0x25c40bf4005801a))) (q (q (w 0x77c07484d100ca 0x42c308848b000e 0xd1416a8d43047e 0xdd402f88b11186) (w 0x230422183890b26 0x1cc02683851172 0x2392006c003000a 0x1c612804119d6)) (q (w 0x22fc1c18891069e 0x14039804d0886 0x237a001c00d0006 0x16dc47e400580b2) (w 0x1c62003cb030dc6 0xc8c001400d87ce 0x20c2cc85768023 0xc2c0830f081e))))) (q (q (q (q (w 0x106036891c8033 0x16cc2dd89150fda 0x179447140518dce 0x103c692852f0b32) (w 0xc1c7830f012e 0x245c092808e80b7 0xc692891f1256 0x1794031cacf00bf)) (q (w 0x25c207852f0b32 0xc4d3838f061e 0x14474406580b6 0xc10482ca800b) (w 0xf4471c834700c6 0xd3c032800500a2 0xc4d3838f061e 0x2cbc0498b3a80e7))) (q (q (w 0xafc471808782fa 0xc3c47088e91136 0xc3c04340918006 0xe3403180878006) (w 0x18e00189a7061e 0x26600184ff12d9 0x16a2048c0630121 0x1cc048409f8b66)) (q (w 0x24629785e680e7 0xfd44a9849f01f1 0x24457f89b90d3a 0xc3c04b8b67081e) (w 0x384001838f1262 0x239c4b9834f0496 0xfd41b540af9262 0xc3c57486ef0432)))) (q (q (q (w 0x21c6f940b38006 0x2bc49889230166 0x24c448d85fd0836 0x1ce039892311ce) (w 0x133c07d84f304cd 0x1b7c59987bf0492 0xc1cc813305f2 0xf444a9804f015f)) (q (w 0x5ac2e286e70762 0x4944f88ae70672 0x231447488df0bfa 0x12aa05ac8e10fba) (w 0x3d46c385290a5e 0x5c456f40bb8006 0x2512074c8cd03c6 0x17641828c970d5a))) (q (q (w 0x4e403d88cf0f66 0x13bc074899d011e 0x3a662086e70dca 0x23c3308cc31199) (w 0x325c42940ef9882 0x32b44b985d901e7 0x3bc48a807b119e 0xf6c09986df05f6)) (q (w 0x153462080e907a2 0x3a64d380030cae 0x1c841e880c11c69 0x18943428437015e) (w 0x1d143ab8205130a 0x4c409c80b9182a 0x267409286db0276 0x24742fe8305195a)))))) (q (q (q (q (q (w 0x195c074892511ae 0x269c1cc824b0a9a 0x1c82057c0030022 0xc4c05c86db0012) (w 0x188c2b282fb086e 0xf6c2a6805f0c42 0xec400886e507b2 0x264d38123159e)) (q (w 0xe641258073015e 0x14bc61c405f8006 0x24542eb807a815f 0x1ecc1df40c1814e) (w 0x1b6c098813904a2 0xc146568d2100d6 0x249446b891d0bfa 0x1441ec83db0182))) (q (q (w 0x2d402f8051934e 0x2f3c312405f80e6 0x1d5c39c84370102 0x22c0a081c70682) (w 0x34044b9835b172a 0x54c4dc86ef13a6 0x235462a85fd060a 0x248c47389311236)) (q (w 0x144404240b58ffa 0x5dc3df8db51106 0x1b9c1bc83d102ea 0x5ac2e2878d12a6) (w 0x2ba419c81670d3a 0x31246568ae70162 0x237c68181530446 0x238446288e91136)))) (q (q (q (w 0x2332042c003134e 0x310404788a31c42 0x325c2ec801e81d3 0x32b44ce8973060a) (w 0x3a448a88cf00f6 0xab200fc9a71882 0x29bc4b280cd0a26 0xc14656899d1892)) (q (w 0x24744568b370bfa 0x21400f892511ae 0x13c19c401f934e 0x237c6188c4915ce) (w 0x238446288e91136 0x17c4d3801f00a2 0x59a00fc073016a 0x2c437380c9142e))) (q (q (w 0x237c71e841b1466 0x13e00888e111b6 0x15447782191ae5 0xe3c23880830c66) (w 0x14aa028c0030bfa 0x5c29d805f89aa 0x15dc2bf85890236 0x8f42cc88fd00a2)) (q (w 0x29c047869d129a 0xbe4187840f0166 0x315a028c0031882 0x26c420f84d5076e) (w 0x1bbc34e837901ae 0x10845f081e50b32 0x267454f86850246 0x23fc51985bf195a))))) (q (q (q (q (w 0xe3c6208051122a 0x13c4d3830f081e 0x1aba028c003003e 0x18bc14288f908b6) (w 0x1ce2fe84710106 0x46c329879f0469 0x16642bb857f0b12 0x155203dc003047a)) (q (w 0x2a3c1d685710656 0x1ebc039807b0a82 0xec40928685001e 0x267454f85fd0dc6) (w 0x2474474831f05f2 0x269c0288925120e 0xc187840f003e 0x79c4d8836a801f))) (q (q (w 0x185c33d867d09aa 0xe34187837908a2 0x114c17440518006 0x254c69689b702d6) (w 0x253447e80510d0a 0x2cc04780a70d3a 0x1ce6208cbf0bfa 0x48c0f28a0300a1)) (q (w 0x32b454f84210d0a 0x28cc2df899d17c2 0x3104039891511fe 0x3c4d3801f009e) (w 0xc3419580e280e7 0x15c436d85570aaa 0x267409d851b0e52 0xc7c62485fd1bd6)))) (q (q (q (w 0x241c48e88e9115a 0x269c00f8073124a 0x259a007c011001e 0x18cc23688f703a2) (w 0x17f41a784710106 0x9a2039c24b1246 0x194c0f98c611506 0x16243118d2d1456)) (q (w 0x1cc03d85770d0a 0xc3c20782f90b32 0x248c11e85fd120a 0x332039c003071a) (w 0x85c40d816b16f6 0x144259868512a6 0x1a746f980731156 0x9cc2fe87fd0166))) (q (q (w 0x25cc0b789910302 0x246c48283fd0162 0x3c47389231262 0x3540db400f803e) (w 0x15042db8cd90ae2 0xc14661816c80f7 0x30404788cd0d3e 0x106c09289f1009e)) (q (w 0x3c00f85fd1346 0x2f8418280f2809f 0x16fc4ce8ae7195a 0x245446788ff1882) (w 0x3c00f804f11c2 0x1ed41df8214809f 0x19c05c806b0db6 0x26746568305024a)))))))) (q (q (q (q (q (q (q (w 0x23a446b85fd153e 0x2494483891d1002 0x7e007801f009e 0x4466d864119b1) (w 0x19e03d83ac809f 0x3e00f800f0169 0x26c437885d5083d 0x5441a4401f87ea)) (q (w 0xc29782c10b1e 0x216008809e80d7 0x23e281842d0add 0x25140f2850d11a1) (w 0x494172409f8dde 0xeb2059c011014f 0x289459d40b5931e 0x117a060c00301ea))) (q (q (w 0x51c00740cd9ace 0x222c519888681ab 0x300c26b84e081c7 0x39c09180070186) (w 0xe342c28bf50f82 0x3be001864d061e 0xaa03cc0790005 0x136c5ca80e30206)) (q (w 0xec4091831f1c7a 0x3bc01d87c1001e 0x35600180d5001e 0x17a2071c4d7178d) (w 0xc1c6830f057a 0x14dc297850281e7 0x9b404b84c708ca 0xa07cc003061e)))) (q (q (q (w 0xb5c4bf40fb849a 0x13e442b84cf0c9e 0x183c07d8b330bda 0x33a07dc0030d62) (w 0x1efc08b815f018e 0xef45e588571aa6 0x1ac4307864f1096 0xc1406f40c78006)) (q (w 0x40e07d800e81bf 0x1ac430780450159 0xb5c27c40ad8006 0xa04126867d0bda) (w 0x92082c0030c1e 0x222c48e88ef1882 0x16cc2dd85b91146 0x237a083c0111bbe))) (q (q (w 0x3c31588cd01be 0x42e007862b0002 0x3540dd86b10209 0x42c05b4105801e) (w 0x254c69d80f7029a 0x195c08286850d2e 0x1c205bc0030206 0x447e40718b6e)) (q (w 0x156c0334001920e 0x1b9c15580010a82 0x18ac003800500e2 0x2dc081834f001e) (w 0x236c06f88c88003 0x16007862b120e 0x18ac06f8a57118d 0x2a9432a85b70a82))))) (q (q (q (q (w 0x195c00285410b6e 0x3c05b80d50002 0x19c447140018206 0x141ad807c800b) (w 0x8640f9887d0002 0xbe41058d9504e2 0x400783990c9e 0x1600180d500aa)) (q (w 0x238c2ff85650165 0x2f8c1d886e502f6 0xe9445340678246 0xc18788f3111e) (w 0x5340f980d10ce2 0x1f6001838d0936 0x27a05bc0df11a1 0x25cc1dd80b9053a))) (q (q (w 0x5ec2ff80310aca 0x3c31580b707b2 0x27e000812317c6 0x8c406880bf1a99) (w 0x13ac22686db0ade 0x19c42ff83050896 0x24ac44a88d71682 0x1f404f88f9115a)) (q (w 0x5ec6c3800500ce 0xec437285ad07a2 0x1534000812301aa 0x21ec5a0407d8006) (w 0x1efc225843f1c22 0x21ac07a8db50ade 0x1b941e88079000a 0x48c37185ad00ce)))) (q (q (q (w 0x3c32783990002 0xf3c29f40058006 0x13f4086808d1a22 0x360c6c3858301ea) (w 0x1e6001864f0732 0x15346c380d5020d 0x1b8c03380030b5a 0x1403e80010246)) (q (w 0x2e426c85a2800b 0xc42b283bb12e6 0x2bf41e285ff1456 0xf641ed8be3063e) (w 0x48c00381230dca 0x19c00780050026 0xa000c00101aa 0x104438d40059536))) (q (q (w 0xc3c1b789b50afe 0xdb2009c003071a 0xe3418789ff12aa 0x10f400240318006) (w 0xc1c680f9000b 0x23542e68a9680fb 0x235203ec93100fa 0x1f42eb80cd152e)) (q (w 0x24c4473800f1236 0xe34002407d8002 0x5042a5409f8006 0x325c59c8101086a) (w 0x2e5444989d31716 0xec62a830501be 0x246c4b9809f11aa 0x1534473800f0c56)))))) (q (q (q (q (q (w 0x315204fc0030002 0x246c04f89b9019a 0x3c03e8685008a 0x1f600180011262) (w 0x4e17585990025 0x27e05c81e50b45 0xe34002c0d90009 0x2de001807d001e)) (q (w 0x325c32d85750101 0x251406f8b9513a6 0x2dc46a8c55060a 0x3c315891b12e6) (w 0x206000893111ce 0x30441180d10321 0x216c4da823f01fe 0x315420b8ab9071a))) (q (q (w 0x246a05bc00307ea 0x2f411640bf9372 0xb8c102819b0b3e 0x224c1bb827504ee) (w 0x6046c1874f0f16 0x11343a0808b0296 0x1a9c311844b08ae 0x24a42318b39053a)) (q (w 0x18ac48d897301f6 0x24c44e986ef0ffa 0x2fc04080030022 0x3c03e88f7016e) (w 0x1f6000893111ce 0xc407380390025 0xc6001864d071a 0xc4015c02b11a9)))) (q (q (q (w 0xc6498891b12e6 0x26e42ff83ab0db5 0x246c2eb85af006e 0x239c00780310a82) (w 0x403e89051262 0xc2c26b85768063 0x2f0c06884710ac6 0x162410588ab0322)) (q (w 0x44c08d889300aa 0xe3447b801301fe 0x246c4b9802b0006 0x146448289831262) (w 0x3c03e803111ee 0x113a000c00111ce 0x3512007c4870a42 0x13541db818f0d2e))) (q (q (w 0x16c270801f0d66 0x114408c80d7081e 0x19c36f8b330c2a 0x237c000837500b2) (w 0x7e001830f069e 0x38f42e881670191 0x100405d8ae711b6 0x17f4058815303be)) (q (w 0x23141c08abb1106 0x23a446f801f08ea 0x4400088e10fba 0x222c4ce806c803f) (w 0xae3e6888d112a 0x4fa018c03d0005 0x197c2b685ad14be 0x25c29e84650526))))) (q (q (q (q (w 0xc1ba86530062 0x285c20d8166806f 0xe2c44387610b7e 0x4444688951116) (w 0xf6359805e8073 0xf644b987e5013d 0x2d142df846b0b86 0x48c4ce83b10dca)) (q (w 0x12ac0938e2c80b3 0x14ac34d84f709a2 0xc01e82f90da6 0x106c21c86ee80b7) (w 0x16448a891d06a6 0x14ec01e805b0d3a 0x15fc08d80170a0a 0xc3c20780190b32))) (q (q (w 0xc16180830ca6 0x14f4232805c8033 0x16e0018581012e 0x1b4a02ec6851605) (w 0x138202fc53b0d66 0x17a033c0031296 0x1ea02fc3b100ba 0x17c47e87ed1882)) (q (w 0x6402d80710072 0xd3c32980830586 0x19c28282f90496 0x66001830f081e) (w 0x252201cc2630bc9 0xe402fcacf00b2 0x56425580750fde 0x122429380eb019e)))) (q (q (q (w 0x29410c857f08e2 0x19c28280db0226 0xc187840f0b32 0xda410482668073) (w 0x15e424480d70232 0x19401c85890aee 0x19c17c83750b32 0x7c00c830f081e)) (q (w 0x360a01cc0030002 0x160c04b8d0709fa 0x13246a240658006 0xec402e86b300db) (w 0x1d420780670b66 0x176001830f012e 0x87a020c0411229 0x1bc020808500ba))) (q (q (w 0x400c89a70072 0x1a0c02f4019803e 0x15fc23887db0a4e 0x8640f581e70a0a) (w 0x1e441c880e30b32 0x26416e80db0226 0xe60018019003e 0x26c403383210185)) (q (w 0xe24445404189c2 0x6144a9405d9146 0x1354028841f0882 0x141426b80590d66) (w 0xc18780630082 0x14626b8aee8083 0xdd401c804100b9 0xe600c801f0002))))))) (q (q (q (q (q (q (w 0xac04283891159 0x23f2015c9a700ba 0xfd448380419372 0x47c04c831b075a) (w 0xe400189a70056 0x6600f80010032 0x1aa015c581006d 0xc5b3809712a6)) (q (w 0xad4364826e806f 0xbe45a7867b0562 0xc3df84cf0dba 0x17e2ec80a08073) (w 0x1bb43778945119a 0xdc59980390d3a 0xac02a8009134e 0x41ba80bb0a16))) (q (q (w 0xc1258019003e 0x6144a98d448013 0x1354220841f076e 0x2b22015c09d09ae) (w 0xcfa031c61b152e 0x2c42038c615088e 0x1ee22082e1030a 0x1f626787db067d)) (q (w 0x1b7430a80eb1bd9 0x1b9c4a983d118ce 0xb842d683b7030a 0x206001807d0882) (w 0x15fc69d81370961 0x1ec24882c10aee 0xc30b80210056 0x1a7405086ee8117)))) (q (q (q (w 0x17542ec80810116 0x47c004801f00c6 0xc00c803b134e 0x15746f582408103) (w 0x241c2fe81250a6a 0x249418f88d70b42 0x204045c011134e 0x2408f803b133a)) (q (w 0x164001801f0032 0x267404580630bb2 0xec08f8009003e 0xd82040c0030032) (w 0xebc1fd81a3044a 0x32fc40b808903aa 0x233434f85fd13e2 0x23f44a0891d11de))) (q (q (w 0xec4d38081122a 0x92c00c801f023e 0x2600180110012 0x1f34040c0b107f1) (w 0x2664b9899d111a 0xe0446787d90101 0x2064ce89730132 0x20446683811115)) (q (w 0x1a1426e40818a16 0xec4371879f0562 0x1b742d6808d173a 0x160c68380f51b06) (w 0xc000837500ca 0x22c291804080cb 0x269c03783ad00ca 0x20408f803b0012))))) (q (q (q (q (w 0xc00c801f0002 0xec43cf82b08013 0x14bc5ce8d1100ee 0x360c3d181ab0b5a) (w 0xc02b85831a0e 0x1f4038807a8083 0x7cc519840c80af 0x34ec145834d0d0a)) (q (w 0x15fc1608111026e 0x185c248807b0aee 0xc01580570042 0x15e02f86ee8043) (w 0x16402b869d0041 0x22c03185d50bb2 0x10408f801f133a 0x2d9401d89a706ea))) (q (q (w 0xc00480190002 0x2454074891c8043 0x6400f89a70042 0xdfc466401f8012) (w 0x77c00f40219146 0x2d9408f86370042 0x2600080190012 0x77c04283890fa1)) (q (w 0x23241c088868033 0x22b41c48894803f 0xfd44dc823c80af 0x246c49189310636) (w 0x241202fc0090006 0x1bc42ed80bb0112 0x1ff448d80b11372 0xdfc455811f1262)))) (q (q (q (w 0x402f88d518aa 0x2449888e71246 0xc3c041805a80bf 0xe0446a83891156) (w 0x24000805f1126 0x9cc039405b8006 0x3843c2805b120a 0x106c05889730296)) (q (w 0x235449888e71236 0xe2445585fd0702 0x248c000805f1126 0x1a74036405b8012) (w 0x1ac2078aff00ce 0xdd404b80750d2e 0x239c4b980e1061e 0x246c2fe89310836))) (q (q (w 0x23541c488ab1246 0x402f88930702 0x1ca032c0030012 0x3843c280650a32) (w 0x2c420d89730296 0x235449888e71236 0xe2445585fd0702 0x248c000805f1126)) (q (w 0x26004805b11ee 0x16e45583891125 0xc1ba80cd0009 0x1bc42ea8d50800b) (w 0x2b6c06d811307ea 0x17e001830f173e 0x4004800501dd 0x14411f811880cb)))))) (q (q (q (q (q (w 0xc3c1b6885b136a 0x2be437840518006 0x6402883f51abe 0x17c02e80650b12) (w 0x134000800506ea 0xc3c2f440518012 0x14402d405d8006 0x41ba804d00be)) (q (w 0xeb400940518012 0x15c48383890226 0x24c440088e9115a 0x4002804d00a2) (w 0x21447e40058012 0x2ea028c3ad0027 0x15e001810900f2 0x33c26b869b02d1))) (q (q (w 0x1b7436983c301d6 0x2c2442b872b13de 0x1adc24789ff074e 0x17e001864f0136) (w 0x3ac067800702bd 0x2bdc42b40658006 0x196032806b891a 0x83420c82951949)) (q (w 0x8dc07582f3068e 0x172c00b8857094a 0x17c000837500ca 0xbe4084864f01fa) (w 0x8cc58f405f8006 0x1c1c3cd40658006 0x15fc4a2829d08e2 0x31c2ea85db1252)))) (q (q (q (w 0x23dc4c189b90de2 0x246c46a8c55120a 0x194125805f11ce 0x42408f800106ea) (w 0x172c596405f8006 0x1b60888aa90786 0x1b402f806b0f7d 0x193c000837500ca)) (q (w 0x168459c405f8006 0x17c1f68a091256 0x24002810900ae 0x346426b40578006) (w 0xf5202fc7c10246 0x3464290406b8b96 0x121c091805f00d6 0xe04449405f8f82))) (q (q (w 0x17c22a406d91aa 0x127412e82ec80bf 0x12bc686811d1b16 0x1be00182f90136) (w 0x33f46c8825d1c51 0xfc1f889950a02 0x1ac0da81170352 0xbe4327805f00de)) (q (w 0x121c036837500ca 0x17e0018001003e 0x6a439183d11265 0x1a7404a89d908aa) (w 0x1b744f289ff1276 0x121c3e0801500be 0x2428582f90c9e 0x4002805700da))))) (q (q (q (q (w 0x14e436940158006 0xc642b7405f8d6e 0x1b4c04983e109f6 0x1ae001805f10ae) (w 0x25c035863d0dbd 0xc02282f90c9e 0x2540d6872280d7 0x27fc24680170afe)) (q (w 0x1ac36e87bf067a 0x1c8a037c0030c9e 0xcf406581b50352 0x1ae001806f00d6) (w 0x354c08a81b3149d 0x11542bd8599091a 0x34642cc406f8b12 0x19b2038c48f0aee))) (q (q (w 0x1ba01fc117007e 0x5c01f857b1b12 0x1ac2c4801f00e2 0x3f46ca88f104e2) (w 0xbe4327801500aa 0x1b4004837500ca 0xc000800500ae 0x5e03488aa802b)) (q (w 0x2e742e58b110761 0x360c3d1808d0b5a 0x78407a85831b0e 0x400b837516ca) (w 0x133c557401f8006 0x176402c86b100f6 0x7c03180190baa 0x78408f863708ea)))) (q (q (q (w 0x2d9401d800906ea 0x1400a8021002e 0x23a000c0030002 0x14f42328b030a5e) (w 0xc241a640058006 0x12dc14b825d04c2 0xfdc23086c70c8e 0x25c072886b0902)) (q (w 0x147c09180051a76 0xc032864f008a 0x260c58002800b 0x560018d230dc9) (w 0xa200bcceb0001 0x6600183e50622 0x2504197401f8002 0xec451985c90b8e))) (q (q (w 0x8600889330246 0x92c01080b5003d 0x50a010c0010856 0x7cc05c834d0b82) (w 0x291c051868b004e 0x6449483bb1672 0x246c4c1851915ce 0x1ff449888d511ee)) (q (w 0x42421580170042 0x393c1cd83e5023e 0x29a00bc0030002 0x2b3c372856502f6) (w 0x41d181230762 0x4d2010c011134e 0x254c1e68d490066 0x2fd4010800d094e))))))))) (q (q (q (q (q (q (q (w 0xc4401d840904b2 0x400b839b07ca 0x1bcc172400d8006 0x5ec23585ff024a) (w 0xec44998be315fa 0x241a014c0110246 0x7c4e183ad00a2 0x3400083a30052)) (q (w 0xc0008e4f023e 0x4675803a801b 0x170411840298006 0x2dcc2ae85430a8a) (w 0x291c0f9834d01a2 0x146400f89290146 0x241400083e51236 0xa44c1800311ee))) (q (q (w 0x5c00688ab120a 0xc0008e4f0736 0x2f8c2b280a6801b 0x1b8c0bd80010746) (w 0x1b8c23580110bfe 0xa61cd8002802f 0xa019c3990005 0xf94001403b87de)) (q (w 0x1461888002807f 0xa02bc3470005 0xc3c0014059869a 0x1a6078800280c7) (w 0xa036c0f70005 0x1c8c001406f871a 0x1ce4e3800280e3 0xa2203ccb330005)))) (q (q (q (w 0x36c001407b8022 0x20669d800280fb 0xa044ce4f0005 0xa6c001408b86ce) (w 0x23e6928002811b 0xa04ac01105c9 0x30c001409987d6 0x27613280028137)) (q (w 0xa04bc0970005 0x1e640014045808a 0x28e3df80028143 0xa052c96d0005) (w 0x138400140938126 0x2d60c18002814f 0xa05bc7910005 0x126c00140a98152))) (q (q (w 0xbe0178002817b 0xa029c0530005 0x121400140bf86ca 0x30e14080028183) (w 0xa063c3ff0005 0xc5400140c98972 0x33e28f80028197 0xa068c39d0005)) (q (w 0xb2c00140d5827a 0x3664fd800281af 0xa06dc1e10005 0xd2c00140df827e) (w 0x38e0aa800281c3 0x92072c4250005 0x15f400140118022 0x9602886de8007))))) (q (q (q (q (w 0x1f41cb823f0421 0x12c224407d814a 0x34c04b404b8132 0x1bc204cc00100a2) (w 0x1c2052c5df0806 0x35c06440e795e6 0x404680c7005e 0xaca064c123011b)) (q (w 0xb8406bc07109ae 0x14bc265808b15e6 0x25c063803f001a 0x22e000809d00a2) (w 0x2b3c00080510029 0x5604680330192 0xaac01684ed009d 0x41d186e70aaa))) (q (q (w 0x7c016c5410b6e 0x13e00080150856 0x276205828d0181 0x404e8cdf0bc5) (w 0x54215804f1a32 0x2cc372404f8002 0x1b8c2e485c7134e 0x2b3c09180010746)) (q (w 0x400a842b009e 0x16dc01686e2802b 0x1dc1438444805b 0x1e7a027c0d10196) (w 0x13c37e828f0152 0x159c2b5806d12a6 0x2ac05e404f8002 0x14a036c03f0086)))) (q (q (q (w 0x1d427a84fd100e 0x312400840538a9e 0x228c48e888b122a 0x16ec027858111de) (w 0x15342d685b30b72 0x64006806d16ca 0x21445140118002 0x3b44774075915a)) (q (w 0x126428340779116 0x17e459b889511f2 0x1ec0ba8077010a 0x41d186e30d22) (w 0x1de0068b6500ea 0x1dc2c08053009d 0x1a14348807b02d6 0x6400886e30dce))) (q (q (w 0x403689a70746 0x2ac0704011802a 0x34c2de8d330142 0x4c483401580a2) (w 0x4400c802d0fca 0x2b2008c0210002 0x3640084013819e 0x39c1e440218002)) (q (w 0xbe4022805f0566 0x34028864f012e 0x12a016c001007e 0x394061861102c6) (w 0x252022c051004a 0x16e403a891703fe 0x51c0bd80451606 0xe8c3728be30762)))))) (q (q (q (q (q (w 0x8401681230002 0x5c37240118022 0x4600880210246 0x5e00080990029) (w 0x2bc3088d330005 0x30c01280cd1332 0x86000800d008a 0x162025c06d0001)) (q (w 0x10c03780c50156 0x10e0068001179a 0x87423c82510015 0x246c02485d71372) (w 0x59c4c887591792 0x27ac21180a502de 0x224c3fe83a302a6 0x3402d80171262))) (q (q (w 0x403688d50446 0x4404688ab1246 0x2e000805112c6 0x31c02b808b0125) (w 0xfc00580510066 0x88c46a40178002 0x5c455806d15d2 0x24c46f980011246)) (q (w 0x246a00bc0110016 0x37cc024c01115fe 0x5c008800b1262 0x5c0058020802f) (w 0x95c0fc84b48043 0x1a9c201816f040e 0x26e41dd851d03fe 0x1ff448d80490bae)))) (q (q (q (w 0x44498800d1126 0xb4455804b11aa 0x4400584631252 0x7a005c021002e) (w 0x2c482891b0842 0x5e32b80111262 0x340402385db0505 0x246c4f88ae91532)) (q (w 0x24143fe80010746 0x442fe89310016 0x248c00b89291be6 0x10a00fc0111262) (w 0x86000803f006a 0x1844039816301c5 0x193c019806100ca 0x73a016c03f00a2))) (q (q (w 0x2e42e081c101ba 0x1e3401688ab03fe 0x235457383bb004e 0x224c3fe80010042) (w 0x246c00f8931001a 0x241400b8929148e 0x246c1b180110016 0x24143fe80010746)) (q (w 0x5c49489310016 0x132c17040018022 0x4496400b8a5e 0x4600087f8801b) (w 0x103c2cc81c300cd 0x5e03180970a5e 0x18c043808f124d 0x7e000800d00de))))) (q (q (q (q (w 0xf41d84017802e 0x103c2cc80670a76 0x16fc00680630106 0x400689191206) (w 0x9e359802a8043 0x169c031840f00ce 0x248401088f515b2 0x8600080171206)) (q (w 0x26c405383210135 0x18c01380b700ce 0x240c2df83b100de 0x340108919002e) (w 0x2bc04b40178002 0xcc01b40218062 0x1b3c0d88070804f 0x148404884410102))) (q (q (w 0x133c01c879f0d6a 0xcc01380a300f2 0x8601080bb00aa 0x24840108d01124d) (w 0x24bc47288d307f6 0x119a010c0170002 0x24020402787f6 0x2244004c00d0052)) (q (w 0x248401088a9004e 0x1fc46988e5125e 0x2e2010c001002e 0x3400888171882) (w 0x54c4b980b102ce 0x240c00685fd1bd6 0x239400b88d30042 0x448c8921125e)))) (q (q (q (w 0x2f34073806c802f 0x86044803f0812 0x169406a80d70015 0x14bc06980d101be) (w 0x31c017809700ae 0x5c01f80510066 0x545cc89268017 0x84469800b1152)) (q (w 0x400b892f1242 0x641d8800c8017 0x5c00589030b7e 0x2e000800d1232) (w 0x3449780851231 0x2e000800b0022 0x2c05a803b00f9 0x169c58180ba802b))) (q (q (w 0x3400589190026 0x24bc12180090002 0x234c04488e51232 0x9c2004c001002a) (w 0x1544788d9500d6 0xbe40268065000a 0x2c32789190066 0x7c0048001001a)) (q (w 0x274c573809e800b 0x31044ce801107f6 0x3ec4938cad001a 0x3446988e50016) (w 0x1446982430002 0x448c88e5125e 0xa008c021000b 0x9406189990c22))))))) (q (q (q (q (w 0x169c58180d9008a 0x2464004800b01b2 0x4002803f0022 0x26c6a84003801a) (w 0x1740078d0d09ae 0x16145fa8003009a 0x1bc031800b0c9a 0x249c09780f2800b)) (q (w 0x24640028b071522 0x3400189030016 0x8c48140058002 0x34000800b0006) (w 0x2c00e8a328013 0x246400189030012 0x162007c00d0002 0x1a6404080691a3e))) (q (q (w 0x1a0c33e82c112a6 0xa406d800505ae 0x190a008c00b0d62 0x1ac4008864b017e) (w 0x3c06d8a91124e 0xc0048b070016 0x4600680010052 0x249c00c801b11c9)) (q (w 0x3c454837d1522 0x2c1c00288d3125e 0xc00885891122 0x16000800d0012) (w 0x24645dc87c111e9 0xc48180050016 0x1a000c0010b4e 0x3400080050006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h107 h114 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456790 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u50 Z860 50),Z1552,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 Z293 7),Z4017,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1034,Z1775,(R Z2751 u125 125)⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,(R u57 Z1225 57),(R u70 Z1951 70),Z3326⟩,⟨(R u70 Z664 70),Z1385,(R u107 Z2251 107),Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3955,(R u65 Z33 65),(R u65 Z33 65)⟩,Z905,(R u128 (R u96 Z1626 96) 128),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z315,Z4039,Z315,Z315⟩,(R u6 Z1069 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2818⟩,⟨⟨Z528,(R Z4155 u124 124),Z528,Z528⟩,Z1263,(R u71 Z1999 71),Z3388⟩,⟨(R u7 Z703 7),(R Z1425 u124 124),Z2317,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3977 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z942,(R u65 Z1673 65),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z386 1),(R Z4061 u126 126),(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),Z1869,(R u128 (R u120 Z2890 120) 128)⟩,⟨Z574,Z1312,(R u57 Z2070 57),Z3488⟩,⟨Z752,Z1466,Z2342,Z3897⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3997,(R u6 Z261 6),(R u6 Z261 6)⟩,Z984,Z1721,Z2713⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,(R u71 Z1156 71),(R u6 Z1914 6),Z3178⟩,⟨Z622,(R (R Z1348 u59 59) u155 155),Z2156,Z3581⟩,⟨(R u65 Z824 65),(R Z1502 u32 32),(R Z2404 u43 43),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,Z873,(R u96 Z1561 96),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z297 7),Z4023,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1041,(R u107 Z1783 107),(R u50 Z2759 50)⟩,⟨⟨Z501,(R Z4132 u112 112),Z501,Z501⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z3352⟩,⟨(R u70 Z673 70),Z1395,(R (R Z2275 u112 112) u124 124),Z3663⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3961,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z919,(R u128 (R u96 Z1631 96) 128),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4045 u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1832,Z2823⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4160 u126 126),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1274,(R u71 Z2004 71),Z3417⟩,⟨(R u71 Z717 71),Z1439,(R (R Z2327 u105 105) u125 125),Z3816⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,Z950,(R Z1687 u105 105),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z405 65),Z4066,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),Z1881,(R u128 (R u120 Z2896 120) 128)⟩,⟨Z578,(R Z1319 u122 122),(R u57 Z2083 57),Z3498⟩,⟨(R u96 Z771 96),(R Z1477 u125 125),Z2348,Z3901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4003,(R u70 Z271 70),(R u70 Z271 70)⟩,Z999,(R Z1742 u114 114),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z448,(R Z4089 u127 127),Z448,Z448⟩,(R u96 Z1191 96),(R u6 Z1921 6),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z630 u69 69),Z1365,(R Z2165 u105 105),Z3603⟩,⟨(R u65 Z832 65),(R u96 Z1510 96),Z2437,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z894 u114 114),(R u96 Z1566 96),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z303 71),(R Z4029 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1051 u69 69),Z1795,(R u50 Z2770 50)⟩,⟨⟨(R u107 Z507 107),(R Z4138 u126 126),(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1249 121),(R u7 Z1976 7),Z3375⟩,⟨(R u70 Z679 70),Z1404,(R (R Z2297 u61 61) u173 173),Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3967,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z926,(R u1 Z1644 1),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4049,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),Z1842,(R u120 Z2833 120)⟩,⟨⟨Z554,(R (R Z4167 u126 126) u127 127),Z554,Z554⟩,Z1286,Z2022,Z3427⟩,⟨(R u71 Z726 71),(R (R Z1453 u61 61) u157 157),Z2331,Z3823⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,(R (R Z974 u52 52) u148 148),(R u50 Z1699 50),Z2683⟩,⟨⟨Z421,Z4072,Z421,Z421⟩,(R u71 Z1139 71),Z1889,(R u128 (R u120 Z2903 120) 128)⟩,⟨(R Z602 u5 5),Z1327,Z2124,Z3517⟩,⟨(R u1 Z795 1),Z1481,(R (R Z2379 u112 112) u126 126),Z3905⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4009 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1003,Z1746,Z2733⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u120 (R u96 Z1198 96) 120),(R u70 Z1935 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z642 6),(R Z1373 u123 123),(R u107 Z2201 107),Z3610⟩,⟨Z840,(R u96 Z1519 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z898,(R u128 (R u96 Z1617 96) 128),(R u50 Z2547 50)⟩,⟨⟨(R u71 Z311 71),Z4033,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,Z1806,(R u120 Z2783 120)⟩,⟨⟨(R u107 Z516 107),(R (R Z4144 u112 112) u124 124),(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1257 121),(R u71 Z1991 71),Z3382⟩,⟨(R u7 Z695 7),(R u96 Z1412 96),(R (R Z2302 u61 61) u173 173),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3973 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z933,(R u1 Z1653 1),Z2624⟩,⟨⟨(R u1 Z376 1),(R Z4055 u112 112),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1849,(R u120 Z2839 120)⟩,⟨Z558,(R (R Z1294 u58 58) u154 154),(R u120 Z2040 120),Z3446⟩,⟨(R u71 Z732 71),Z1459,Z2337,Z3866⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3991,(R u6 Z255 6),(R u6 Z255 6)⟩,Z978,(R u50 Z1707 50),Z2703⟩,⟨⟨Z431,Z4078,Z431,Z431⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R u57 Z2928 57)⟩,⟨Z613,(R (R Z1344 u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545⟩,⟨(R u1 Z806 1),Z1490,Z2390,Z3909⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4013 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1025 u5 5),(R Z1768 u43 43),Z2745⟩,⟨⟨Z468,(R Z4112 u127 127),Z468,Z468⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1944 70),Z3320⟩,⟨(R u6 Z651 6),Z1378,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3635⟩,⟨(R u50 Z849 50),Z1546,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3933 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3938 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z863 50),Z1553,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z294 7),Z4018,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1035,(R u107 Z1777 107),(R Z2752 u125 125)⟩,⟨⟨Z480,(R Z4120 u124 124),Z480,Z480⟩,(R u57 Z1226 57),Z1952,Z3327⟩,⟨(R u70 Z667 70),Z1389,(R u107 Z2253 107),Z3647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z907,(R u96 Z1627 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4040 u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2819⟩,⟨⟨Z532,(R Z4156 u126 126),Z532,Z532⟩,Z1269,(R u71 Z2000 71),Z3390⟩,⟨(R u7 Z704 7),Z1428,(R (R Z2323 u105 105) u125 125),Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3978 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R u65 Z1676 65),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z396 65),(R Z4062 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R u120 Z2891 120)⟩,⟨Z575,Z1316,(R u57 Z2072 57),Z3489⟩,⟨(R Z760 u32 32),Z1468,Z2343,Z3898⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3998,(R u6 Z262 6),(R u6 Z262 6)⟩,Z986,Z1724,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z442,Z4085,Z442,Z442⟩,Z1158,(R u6 Z1915 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z625,Z1351,Z2158,Z3585⟩,⟨(R u65 Z826 65),(R Z1505 u32 32),(R u107 Z2419 107),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3942,(R u1 Z16 1),(R u1 Z16 1)⟩,Z876,(R u96 Z1562 96),(R u57 Z2505 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4024 u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1043,Z1784,(R u50 Z2760 50)⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u57 Z1234 57),(R u7 Z1968 7),Z3353⟩,⟨(R u70 Z674 70),(R Z1396 u32 32),Z2276,Z3670⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3962,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z921,(R u128 (R u96 Z1633 96) 128),Z2594⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4046 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1835,Z2824⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4161 u127 127),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1275,Z2005,Z3422⟩,⟨(R u71 Z720 71),Z1440,(R (R Z2328 u105 105) u125 125),Z3817⟩⟩,⟨⟨⟨Z162,Z3982,Z162,Z162⟩,Z951,Z1693,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z408 65),Z4068,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1127 7),Z1883,(R u128 (R u120 Z2899 120) 128)⟩,⟨Z579,(R Z1320 u122 122),(R Z2086 u43 43),Z3500⟩,⟨(R u96 Z777 96),(R Z1478 u125 125),Z2351,Z3902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4004,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1000,(R Z1743 u114 114),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,(R u120 Z1193 120),(R u6 Z1923 6),Z3231⟩,⟨Z633,(R Z1370 u123 123),(R (R Z2166 u105 105) u122 122),Z3606⟩,⟨(R u65 Z834 65),Z1512,Z2439,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z895 u114 114),Z1571,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z308 71),(R Z4030 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),Z1799,(R u50 Z2771 50)⟩,⟨⟨(R u107 Z510 107),(R Z4139 u127 127),(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1251 121),(R u7 Z1977 7),Z3376⟩,⟨Z682,(R u96 Z1406 96),(R (R Z2299 u61 61) u173 173),Z3697⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3968,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z928,(R u1 Z1647 1),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z368,Z4051,Z368,Z368⟩,(R u70 Z1095 70),Z1846,(R u120 Z2835 120)⟩,⟨Z555,(R (R Z1291 u58 58) u154 154),(R Z2034 u56 56),Z3441⟩,⟨(R u71 Z727 71),(R (R Z1454 u61 61) u157 157),Z2332,Z3824⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,(R (R Z975 u52 52) u148 148),(R u50 Z1701 50),(R u120 Z2692 120)⟩,⟨⟨Z424,(R Z4074 u124 124),Z424,Z424⟩,(R u71 Z1142 71),Z1890,(R u120 Z2908 120)⟩,⟨Z609,Z1333,Z2126,Z3519⟩,⟨(R u1 Z798 1),Z1486,(R (R Z2381 u112 112) u126 126),Z3906⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4010 u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1004,Z1749,Z2736⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,(R u96 Z1200 96),(R u70 Z1938 70),Z3317⟩,⟨(R u6 Z644 6),(R Z1374 u123 123),(R u107 Z2203 107),Z3611⟩,⟨Z845,(R Z1532 u126 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z900,(R u128 (R u96 Z1620 96) 128),(R u50 Z2548 50)⟩,⟨⟨(R u71 Z312 71),Z4034,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1812,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u107 Z519 107),(R (R Z4145 u112 112) u126 126),(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1258 121),(R u71 Z1993 71),Z3384⟩,⟨(R u7 Z697 7),(R u96 Z1413 96),Z2304,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,(R u1 Z1655 1),Z2630⟩,⟨⟨(R u1 Z377 1),Z4057,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,Z1850,Z2844⟩,⟨Z564,(R (R Z1295 u58 58) u154 154),(R u120 Z2043 120),Z3469⟩,⟨Z735,Z1460,Z2339,Z3868⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3992,(R u6 Z256 6),(R u6 Z256 6)⟩,Z979,(R u50 Z1710 50),Z2704⟩,⟨⟨Z433,Z4079,Z433,Z433⟩,(R u71 Z1152 71),(R Z1901 u69 69),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z616,(R (R Z1345 u59 59) u155 155),(R (R Z2142 u58 58) u170 170),Z3546⟩,⟨(R u1 Z811 1),Z1491,Z2392,Z3910⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4014 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1027 u5 5),(R Z1772 u43 43),(R Z2747 u125 125)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1216,(R u70 Z1946 70),Z3321⟩,⟨(R u6 Z653 6),Z1379,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3641⟩,⟨(R u50 Z854 50),Z1547,Z2488,(R Z3934 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,Z866,(R Z1555 u32 32),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1037,Z1778,Z2753⟩,⟨⟨(R Z496 u43 43),(R Z4121 u126 126),(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1229 57),Z1958,Z3328⟩,⟨(R u70 Z668 70),Z1390,(R u107 Z2258 107),Z3651⟩⟩,⟨⟨⟨Z35,Z3957,Z35,Z35⟩,Z913,(R u128 (R u96 Z1628 96) 128),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4042,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2820⟩,⟨⟨Z538,(R Z4157 u127 127),Z538,Z538⟩,Z1271,(R u71 Z2002 71),Z3413⟩,⟨(R u7 Z706 7),Z1431,(R (R Z2325 u105 105) u125 125),Z3811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u65 Z1679 65),Z2643⟩,⟨⟨(R u65 Z399 65),Z4063,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R u120 Z2892 120)⟩,⟨Z576,(R Z1317 u122 122),(R u57 Z2074 57),Z3491⟩,⟨(R Z763 u32 32),Z1471,Z2345,Z3899⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3999 u112 112),(R u6 Z263 6),(R u6 Z263 6)⟩,Z992,Z1730,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z443,(R Z4087 u124 124),Z443,Z443⟩,Z1163,(R u6 Z1918 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z627 u69 69),Z1356,Z2161,Z3598⟩,⟨(R u65 Z828 65),(R u96 Z1508 96),(R u107 Z2421 107),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3943,(R u1 Z17 1),(R u1 Z17 1)⟩,Z882,(R u96 Z1563 96),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z301 71),Z4026,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1045,(R u107 Z1786 107),Z2761⟩,⟨⟨(R u107 Z504 107),Z4135,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1235 57),(R u7 Z1973 7),Z3372⟩,⟨(R u70 Z676 70),(R u96 Z1402 96),Z2278,Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3963 u112 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z924,(R u96 Z1634 96),Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4047 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),Z1836,(R Z2829 u56 56)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R (R Z4165 u124 124) u126 126),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1277,Z2011,Z3424⟩,⟨(R u71 Z721 71),(R (R Z1450 u61 61) u157 157),Z2329,Z3818⟩⟩,⟨⟨⟨Z163,Z3983,Z163,Z163⟩,(R Z972 u148 148),(R u50 Z1696 50),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z411 65),(R Z4069 u112 112),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1129 7),Z1884,(R u128 (R u120 Z2900 120) 128)⟩,⟨Z580,(R Z1321 u122 122),Z2117,Z3501⟩,⟨(R Z787 u112 112),(R Z1479 u125 125),Z2360,Z3903⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4005,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1001,(R Z1744 u114 114),Z2729⟩,⟨⟨Z451,Z4104,Z451,Z451⟩,(R u96 Z1194 96),(R u6 Z1924 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z635 6),(R Z1371 u123 123),(R (R Z2167 u105 105) u122 122),Z3608⟩,⟨(R u65 Z835 65),Z1513,Z2444,(R Z3923 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z896 u114 114),Z1572,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z309 71),(R Z4031 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1055 u69 69),Z1800,(R Z2777 u56 56)⟩,⟨⟨Z512,(R Z4141 u112 112),Z512,Z512⟩,(R u121 Z1252 121),(R u7 Z1978 7),Z3378⟩,⟨Z686,(R u96 Z1407 96),(R (R Z2300 u61 61) u173 173),Z3701⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3969,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z929,(R u1 Z1649 1),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z370 1),Z4052,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),Z1847,(R u120 Z2836 120)⟩,⟨Z556,(R (R Z1292 u58 58) u154 154),(R Z2035 u56 56),Z3443⟩,⟨(R u71 Z729 71),Z1455,Z2333,Z3825⟩⟩,⟨⟨⟨Z189,Z3987,Z189,Z189⟩,(R (R Z976 u52 52) u148 148),Z1704,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z425,(R Z4075 u126 126),Z425,Z425⟩,(R u71 Z1144 71),Z1892,(R u57 Z2926 57)⟩,⟨Z610,Z1336,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521⟩,⟨(R u1 Z800 1),Z1487,Z2382,Z3907⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4011 u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1013,Z1752,Z2738⟩,⟨⟨Z463,(R Z4110 u124 124),Z463,Z463⟩,(R u120 Z1202 120),(R u70 Z1940 70),Z3318⟩,⟨(R u6 Z647 6),Z1375,(R u107 Z2214 107),Z3613⟩,⟨Z846,Z1534,(R (R Z2459 u64 64) u176 176),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u128 (R u96 Z1622 96) 128),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z313 71),Z4036,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2806⟩,⟨⟨Z521,(R (R Z4146 u112 112) u127 127),Z521,Z521⟩,(R u121 Z1260 121),(R u71 Z1994 71),Z3385⟩,⟨(R u7 Z700 7),Z1415,Z2306,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3975 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z937,(R u1 Z1658 1),Z2633⟩,⟨⟨(R u1 Z379 1),Z4058,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,Z1851,Z2845⟩,⟨Z566,Z1300,(R u120 Z2049 120),Z3470⟩,⟨Z739,Z1462,Z2340,Z3895⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3993,(R u6 Z257 6),(R u6 Z257 6)⟩,Z980,Z1715,Z2706⟩,⟨⟨Z434,Z4081,Z434,Z434⟩,(R u71 Z1153 71),Z1905,(R u121 Z2943 121)⟩,⟨Z618,(R (R Z1346 u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3547⟩,⟨(R Z814 u145 145),Z1499,Z2396,Z3911⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4015,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1028 u5 5),Z1773,(R Z2748 u125 125)⟩,⟨⟨Z472,(R Z4115 u112 112),Z472,Z472⟩,(R u57 Z1220 57),(R u70 Z1949 70),Z3322⟩,⟨(R Z656 u142 142),Z1383,(R (R u107 Z2221 107) u123 123),Z3642⟩,⟨Z856,Z1549,(R u57 (R u50 Z2490 50) 57),(R Z3935 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3940,(R u1 Z10 1),(R u1 Z10 1)⟩,Z872,(R Z1558 u32 32),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1039,(R u107 Z1780 107),(R u50 Z2758 50)⟩,⟨⟨(R Z500 u43 43),(R Z4122 u127 127),(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1231 57),(R u7 Z1965 7),Z3351⟩,⟨(R u70 Z670 70),Z1391,Z2264,Z3661⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3958,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z916,(R u128 (R u96 Z1629 96) 128),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4043,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),Z1828,Z2821⟩,⟨⟨Z544,(R Z4159 u124 124),Z544,Z544⟩,Z1272,(R u71 Z2003 71),Z3415⟩,⟨(R u71 Z714 71),Z1433,(R Z2326 u125 125),Z3813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,(R u65 Z1682 65),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z402 65),Z4065,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1124 7),Z1880,(R u128 (R u120 Z2893 120) 128)⟩,⟨Z577,(R Z1318 u122 122),(R u57 Z2081 57),Z3495⟩,⟨(R u96 Z768 96),(R Z1476 u125 125),Z2346,Z3900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4000 u112 112),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z998,Z1741,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z446,(R Z4088 u126 126),Z446,Z446⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1920 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z628 u69 69),Z1362,(R (R Z2164 u105 105) u122 122),Z3602⟩,⟨(R u65 Z830 65),(R u96 Z1509 96),(R (R Z2432 u112 112) u127 127),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z892,(R u96 Z1565 96),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z302 71),Z4027,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1048,(R u107 Z1789 107),Z2762⟩,⟨⟨Z506,(R Z4137 u124 124),Z506,Z506⟩,(R u121 Z1246 121),(R u7 Z1974 7),Z3373⟩,⟨(R u70 Z677 70),Z1403,Z2283,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3964 u112 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z925,Z1640,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4048,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1091 70),Z1839,(R Z2830 u56 56)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R Z4166 u124 124) u127 127),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1280,Z2016,Z3425⟩,⟨(R u71 Z723 71),(R (R Z1451 u61 61) u157 157),Z2330,Z3820⟩⟩,⟨⟨⟨Z164,Z3984,Z164,Z164⟩,(R (R Z973 u52 52) u148 148),Z1698,(R u120 Z2680 120)⟩,⟨⟨(R Z417 u105 105),Z4071,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1130 7),Z1886,(R u128 (R u120 Z2902 120) 128)⟩,⟨(R Z601 u5 5),Z1322,Z2122,Z3505⟩,⟨Z792,(R Z1480 u125 125),Z2362,Z3904⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4006,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1002,(R Z1745 u114 114),Z2732⟩,⟨⟨Z457,(R Z4105 u112 112),Z457,Z457⟩,(R u120 Z1196 120),(R u6 Z1925 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z641 6),(R Z1372 u123 123),(R (R Z2168 u105 105) u122 122),Z3609⟩,⟨(R u65 Z837 65),(R u96 Z1518 96),Z2450,(R Z3924 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z897 u114 114),(R Z1586 u127 127),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z310 71),Z4032,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1056 u69 69),Z1803,(R u120 Z2782 120)⟩,⟨⟨(R u107 Z513 107),(R Z4142 u112 112),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1255 121),(R u71 Z1988 71),Z3380⟩,⟨(R u7 Z694 7),Z1409,(R (R Z2301 u61 61) u173 173),Z3703⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,Z931,(R u1 Z1650 1),Z2623⟩,⟨⟨(R u1 Z373 1),Z4054,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1848,(R u120 Z2838 120)⟩,⟨Z557,(R (R Z1293 u58 58) u154 154),Z2038,Z3445⟩,⟨(R u71 Z730 71),Z1457,Z2335,Z3854⟩⟩,⟨⟨⟨Z190,Z3988,Z190,Z190⟩,(R (R Z977 u52 52) u148 148),(R u50 Z1705 50),Z2700⟩,⟨⟨Z428,(R Z4076 u127 127),Z428,Z428⟩,(R u71 Z1148 71),Z1895,(R u57 Z2927 57)⟩,⟨Z612,Z1339,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524⟩,⟨(R u1 Z804 1),Z1488,Z2385,Z3908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4012 u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1022,Z1758,Z2742⟩,⟨⟨Z466,(R Z4111 u126 126),Z466,Z466⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1941 70),Z3319⟩,⟨(R u6 Z650 6),Z1377,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3632⟩,⟨Z847,Z1545,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u128 (R u96 Z1623 96) 128),(R u50 Z2560 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4037,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),(R (R Z1821 u44 44) u164 164),Z2817⟩,⟨⟨Z527,Z4153,Z527,Z527⟩,(R u121 Z1261 121),(R u71 Z1997 71),Z3386⟩,⟨(R u7 Z701 7),(R u96 Z1418 96),Z2311,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3976 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z939,(R u65 Z1670 65),Z2639⟩,⟨⟨(R u1 Z383 1),(R Z4060 u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),Z1852,(R u128 (R u120 Z2887 120) 128)⟩,⟨Z571,Z1303,(R Z2059 u112 112),Z3472⟩,⟨Z746,Z1465,Z2341,Z3896⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3994,(R u6 Z258 6),(R u6 Z258 6)⟩,Z981,Z1720,Z2707⟩,⟨⟨Z437,(R Z4082 u112 112),Z437,Z437⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z619,(R (R Z1347 u59 59) u155 155),Z2154,Z3550⟩,⟨(R u65 Z821 65),Z1500,Z2398,Z3912⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4016,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1032,(R u107 Z1774 107),(R Z2750 u125 125)⟩,⟨⟨Z474,Z4117,Z474,Z474⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z3323⟩,⟨(R u70 Z661 70),Z1384,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3644⟩,⟨(R u50 Z858 50),Z1550,(R u57 (R u50 Z2493 50) 57),(R Z3936 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
