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
private def s2462489 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 139273) (lf 117659824472116) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 118761685926086) (lf 3219847)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 8523341883) (lf 16980353229) (lf 3359043)) (node (lf 10805829789) (lf 127007486189767) (lf 16712016073) (lf 3375481))) (node (node (node (lf 303109) (lf 16912539772) (lf 303109) (lf 303109)) (lf 1433647) (lf 14027432137) (lf 811091)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 991287) (lf 14564368585) (lf 3195149)) (node (lf 50031738707987) (lf 1144019321196298398) (lf 17248755921) (lf 3342673)) (node (lf 15235080355) (lf 114912455614601) (lf 925803) (lf 3441023))) (node (node (node (lf 13490135177) (lf 14362484822) (lf 13490135177) (lf 13490135177)) (lf 16040583343) (lf 14698602707) (lf 141304224522429)) (node (node (lf 83417800140907063963435012) (lf 126457259802696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916399583387) (lf 12765570287405265141786) (lf 3277079)) (node (lf 1286173) (lf 14161633475) (lf 15772475619) (lf 3342685)) (node (lf 10846928735012479320070) (lf 12175328519692063703115) (lf 1957999) (lf 13422362629))) (node (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (lf 3959840803) (lf 121510599237781) (lf 140754603065534)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810909) (lf 68725718556749) (lf 3277107)) (node (lf 14832607389) (lf 954875284410613892) (lf 128108608643271) (lf 3244397)) (node (lf 127555161342116) (lf 630853) (lf 132507192090831) (lf 16912449541)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 16040730831) (lf 7584211025)) (node (node (lf 1187977) (lf 131953475846196) (lf 1187977) (lf 1187977)) (lf 30239992635415) (lf 118761685827734) (lf 3326211)) (node (node (lf 119307280507017) (lf 136355548954736) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705591) (lf 9298154428528259072156) (lf 3227975)) (node (lf 1335331) (lf 127008023109831) (lf 7181459531) (lf 3473785))) (node (node (node (lf 1351813) (lf 10201735192) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 1728595) (lf 1859795)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (lf 8120606745) (lf 119311307448473) (lf 3326221)) (node (lf 120407194837147) (lf 516145) (lf 140752254009504) (lf 3473749)) (node (lf 3557072931) (lf 128107668906181) (lf 876621) (lf 1089543))) (node (node (node (lf 630801) (lf 15436226662) (lf 630801) (lf 630801)) (lf 7583703085) (lf 14698569875) (lf 16980345020)) (node (node (lf 117108525670547) (lf 138551887888456) (lf 117108525670547) (lf 117108525670547)) (lf 855787295844155546) (lf 120410684874907) (lf 3277083)) (node (lf 2214830101) (lf 4899512387) (lf 15772442787) (lf 3375461)) (node (lf 12282355879) (lf 129206375243971) (lf 62129856897103) (lf 14362001413))) (node (node (node (lf 9961593105864873607174) (lf 117657945423896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187621) (lf 8117540287063797563540) (lf 17249067261)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 139100906021037) (lf 14832853205) (lf 3424565)) (node (lf 4228112407) (lf 56629748359235) (lf 1071984270166999206) (lf 3285391)) (node (lf 1400875) (lf 14832738507) (lf 132507192058031) (lf 139271)))) (node (node (node (node (lf 1597575) (lf 15436144742) (lf 1597575) (lf 1597575)) (lf 499757) (lf 1071971074416656582) (lf 132507192074449)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 12752183446) (lf 136903762043093) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911309487) (lf 69825364451407) (lf 3457353)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 131407411962059) (lf 3375485))) (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 11879702695) (lf 5704933395) (lf 141303956185305)) (node (node (lf 945840594210685075) (lf 128655343566906) (lf 945840594210685075) (lf 945840594210685075)) (lf 34638576115739) (lf 16711884953) (lf 3260687)) (node (lf 102815008776339) (lf 97322144410151951708749891) (lf 876643) (lf 3424599)) (node (lf 12148056227) (lf 7969930299079227113608) (lf 1024113) (lf 1187973))) (node (node (node (lf 1417361) (lf 16107315312) (lf 1417361) (lf 1417361)) (lf 1080961229026328720) (lf 51132995510293) (lf 210015244632126)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 4094124085) (lf 990912328639266970) (lf 3309861)) (node (lf 10805813403) (lf 5704851525) (lf 565285) (lf 3539301)) (node (lf 127005338427555) (lf 129207314800843) (lf 69826438324327) (lf 15435874309))) (node (node (node (lf 1302663) (lf 131951596797976) (lf 1302663) (lf 1302663)) (lf 3557072917) (lf 990910679573102740) (lf 141304224751857)) (node (node (lf 118208171548823) (lf 136354072559706) (lf 118208171548823) (lf 118208171548823)) (lf 851282596235411612) (lf 121510733455565) (lf 3391803)) (node (lf 10805829783) (lf 56630687883331) (lf 136905372803303) (lf 3457393)) (node (lf 10994736874783114616866) (lf 1695823) (lf 131407411994831) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 16107233392) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 114912858317001) (lf 1085498367650955440)) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (lf 450613) (lf 14564384921) (lf 3178761)) (node (lf 972865490711117960) (lf 140200551866527) (lf 12913148743045081579550) (lf 3244363)) (node (lf 11208532131) (lf 1477224663142154248) (lf 130857656139946) (lf 3506557))) (node (node (node (lf 1237127) (lf 13422960712) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 14430150867) (lf 16712007896)) (node (node (lf 46732801122323) (lf 139650460008506) (lf 46732801122323) (lf 46732801122323)) (lf 11584825526706189451290) (lf 51133398278171) (lf 3195157)) (node (lf 837756402579759250) (lf 15235326147) (lf 6913024067) (lf 3391835)) (node (lf 1368103) (lf 8560262142083443753096) (lf 8389533741) (lf 12214255621))) (node (node (node (lf 1679517) (lf 16912621692) (lf 1679517) (lf 1679517)) (lf 3557187603) (lf 12544200348022960848916) (lf 141304358887615)) (node (node (lf 7822230220957885309060) (lf 138552693194836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723570860061) (lf 68725718605909) (lf 3162411)) (node (lf 10805813397) (lf 117111747289283) (lf 1612349146651181094) (lf 3457383)) (node (lf 15637733541) (lf 630859) (lf 69826438291503) (lf 16107044869))) (node (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 12617949348) (lf 1540278906820018198) (lf 1157564759124410608)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 1135011022027194524) (lf 139103053766813) (lf 3350935)) (node (lf 12819095703) (lf 98531217821735768159698950) (lf 16712016103) (lf 3424627)) (node (lf 129204227498147) (lf 5302214727) (lf 140203773452495) (lf 12214919222))))) (node (node (node (node (node (lf 548883) (lf 14227767303) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 270353) (lf 119858847760436) (lf 270353) (lf 270353)) (lf 1499191) (lf 972895731106496662) (lf 3227907)) (node (node (lf 1677910025) (lf 136355146301546) (lf 1677910025) (lf 1677910025)) (lf 8523341879) (lf 16980353181) (lf 3391811)) (node (lf 10805829785) (lf 127008023060679) (lf 1117024664621465800) (lf 3408249))) (node (node (node (lf 565253) (lf 17046683655) (lf 565253) (lf 565253)) (lf 3154468903) (lf 16174948557) (lf 811059)) (node (node (lf 5570256915) (lf 138550679928886) (lf 5570256915) (lf 5570256915)) (lf 8120623129) (lf 16711885013) (lf 3244301)) (node (lf 10404224882845128286226) (lf 1144019321196232862) (lf 140752254075088) (lf 3375445)) (node (lf 15235113123) (lf 128107668906183) (lf 8389533803) (lf 3473791))) (node (node (node (lf 7379382255801213173892) (lf 14630469649) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8781505959783715651750) (lf 14430134467) (lf 17181941980)) (node (node (lf 83418980732527781374738436) (lf 128656283091016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015911211163) (lf 121510733439179) (lf 3162395)) (node (lf 1946378261) (lf 15235375299) (lf 15504007363) (lf 3318163)) (node (lf 11745419427) (lf 120410416455883) (lf 62129856929895) (lf 13422862408))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 3959840787) (lf 119311307415701) (lf 140754603065534)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 103916399665325) (lf 68725718556701) (lf 3309875)) (node (lf 1302559) (lf 954875284611965060) (lf 131407277777095) (lf 3309933)) (node (lf 127554490237064) (lf 761933) (lf 132507192090799) (lf 16912523388)))) (node (node (node (node (lf 1597573) (lf 14630469639) (lf 1597573) (lf 1597573)) (lf 3020251173) (lf 13893198023) (lf 62129856716849)) (node (node (lf 1319057) (lf 136351522422836) (lf 1319057) (lf 1319057)) (lf 11437260579116744491030) (lf 118211594469526) (lf 3350935)) (node (node (lf 88520954912905) (lf 138554572243056) (lf 88520954912905) (lf 88520954912905)) (lf 69823216705583) (lf 52232909938767) (lf 3342663)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 7181459499) (lf 3539321))) (node (node (node (lf 1613957) (lf 12080021521) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 5839167571) (lf 1851602)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 991257) (lf 136903762026649) (lf 3162383)) (node (lf 102814874558611) (lf 1441185969645944864) (lf 140751985574048) (lf 3490133)) (node (lf 3557138469) (lf 128106595131529) (lf 876589) (lf 139269))) (node (node (node (lf 630813) (lf 15704342545) (lf 630813) (lf 630813)) (lf 11879702701) (lf 8043744303020015894674) (lf 2089087)) (node (node (lf 117110136283283) (lf 139651399532616) (lf 117110136283283) (lf 117110136283283)) (lf 103366643761306) (lf 120960977617098) (lf 3178785)) (node (lf 4093878293) (lf 5704818755) (lf 1053968771877191842) (lf 3391845)) (node (lf 15503581351) (lf 129207314784459) (lf 62129856897071) (lf 14362386518))) (node (node (node (lf 1302673) (lf 119856968712216) (lf 1302673) (lf 1302673)) (lf 3557187605) (lf 990910679573217428) (lf 141304358969585)) (node (node (lf 100615582834835) (lf 126458467762266) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021021) (lf 14832853197) (lf 3522869)) (node (lf 6375596055) (lf 47834058006599) (lf 1044962122311188646) (lf 3309935)) (node (lf 32438747504683) (lf 14027432133) (lf 140203907735759) (lf 1187847)))) (node (node (node (node (lf 1335443) (lf 15704342535) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 1712209) (lf 141303419314385)) (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 12282282134) (lf 119311441764505) (lf 3514795)) (node (node (lf 972865490711134356) (lf 139654889193596) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015911309471) (lf 69825364451359) (lf 3490121)) (node (lf 3422871587) (lf 1646665) (lf 131407411962027) (lf 3391869))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 12819243183) (lf 6107619411) (lf 140754200363224)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 11584834534455804051498) (lf 136903761928345) (lf 3293455)) (node (lf 120407194820755) (lf 13356277955) (lf 811075) (lf 3473751)) (node (lf 99517413499043) (lf 8560226109437932765320) (lf 925773) (lf 10201636888))) (node (node (node (lf 1679505) (lf 16643981329) (lf 1679505) (lf 1679505)) (lf 3691421747) (lf 1531274456545771588) (lf 210015244501054)) (node (node (lf 117110136348821) (lf 128657088397396) (lf 117110136348821) (lf 117110136348821)) (lf 8389107771) (lf 120410617757850) (lf 3211559)) (node (lf 10537361557) (lf 5704884293) (lf 195719646969892) (lf 3359079)) (node (lf 127005875298467) (lf 129207314768067) (lf 69826438324303) (lf 15436128358))) (node (node (node (lf 1433735) (lf 136349643374616) (lf 1433735) (lf 1433735)) (lf 33538661720085) (lf 1761367) (lf 17249050873)) (node (node (lf 118209782161559) (lf 138553095848026) (lf 118209782161559) (lf 118209782161559)) (lf 1135011022429913260) (lf 139103053766869) (lf 3440955)) (node (lf 12819112095) (lf 56630687948871) (lf 132506789404873) (lf 3482023)) (node (lf 102816082665643) (lf 5436465223) (lf 131407411994799) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 14027448521) (lf 1153054011731607728)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 3691421721) (lf 136903762043081) (lf 3211529)) (node (lf 1269787) (lf 140200551833775) (lf 17248788697) (lf 3342667)) (node (lf 11476967587) (lf 1477224663142137864) (lf 130857655943338) (lf 3359103))) (node (node (node (lf 1368199) (lf 14227767313) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 14698586323) (lf 2072701)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 3227925)) (node (lf 981871590655615122) (lf 13624729795) (lf 6913024035) (lf 3490139)) (node (lf 56628003266595) (lf 1663051) (lf 1024077) (lf 12214902838))) (node (node (node (lf 1679533) (lf 17046683665) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 1531274456545656852) (lf 17181958382)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 8389107765) (lf 51133398294557) (lf 3195179)) (node (lf 12684894365) (lf 117111747322053) (lf 1612345298024710182) (lf 3506535)) (node (lf 15637733513) (lf 5436448837) (lf 110620845065368920025317422) (lf 16107217008))) (node (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 12617949332) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 136354877866086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564735) (lf 14832804045) (lf 3440961)) (node (lf 855771900802187414) (lf 118210990497987) (lf 15638257865) (lf 3473779)) (node (lf 129205167038635) (lf 6375989323) (lf 140203773452463) (lf 12482723847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228185172) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 401425) (lf 126455917625396) (lf 401425) (lf 401425)) (lf 3691405351) (lf 118761685926038) (lf 3260675)) (node (node (lf 2214797333) (lf 138554169589866) (lf 2214797333) (lf 2214797333)) (lf 8523341871) (lf 139103053717709) (lf 3457347)) (node (lf 10805813401) (lf 118211393151171) (lf 1925227) (lf 3424633))) (node (node (node (lf 1122437) (lf 17046757502) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 16174948553) (lf 679987)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 434201) (lf 14564368537) (lf 3260685)) (node (lf 10404368998033204142098) (lf 1144019320927797406) (lf 120960776274080) (lf 3391829)) (node (lf 1017906985415508131) (lf 128106595147913) (lf 7584178221) (lf 3539327))) (node (node (node (lf 237585) (lf 14630920282) (lf 237585) (lf 237585)) (lf 1450033) (lf 14430134419) (lf 17181941948)) (node (node (lf 99516071190675) (lf 131954818023496) (lf 99516071190675) (lf 99516071190675)) (lf 104466222637226) (lf 121510733439131) (lf 3195163)) (node (lf 4093878299) (lf 8338874188302428700867) (lf 15504007331) (lf 3342687)) (node (lf 12282290339) (lf 129206509478091) (lf 69826572574827) (lf 14227767301))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 92484965266054652776169490) (lf 121510330671253) (lf 17114710206)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665309) (lf 12839352759550854397980) (lf 3375413)) (node (lf 4228112411) (lf 1630279) (lf 131407143297191) (lf 3342701)) (node (lf 127555161342088) (lf 14027432139) (lf 140203907735783) (lf 17046683653)))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (lf 368683) (lf 16040714443) (lf 1657386792661942320)) (node (node (lf 1450129) (lf 138550545711156) (lf 1450129) (lf 1450129)) (lf 105015642742935) (lf 14564384981) (lf 3416479)) (node (node (lf 119307817394325) (lf 139654083887216) (lf 119307817394325) (lf 119307817394325)) (lf 69823216705567) (lf 69825364451415) (lf 3375433)) (node (lf 2885984291) (lf 8486430125394151096454) (lf 61030076801099) (lf 3187075))) (node (node (node (lf 1105927) (lf 12080783412) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 6107603027) (lf 2039929)) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 16711885001) (lf 3211535)) (node (lf 120407060603027) (lf 5033730115) (lf 1859683) (lf 3359063)) (node (lf 10773132750418740527108) (lf 128107668971721) (lf 8389484621) (lf 1187845))) (node (node (node (lf 9887797121271134814212) (lf 15704662122) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16174686383) (lf 1744981) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 117661971955796) (lf 99516339658901) (lf 99516339658901)) (lf 104466155389082) (lf 120960977617050) (lf 3178789)) (node (lf 6241361941) (lf 46734412161093) (lf 811077) (lf 3424613)) (node (lf 15503646887) (lf 120410416439491) (lf 69826572574799) (lf 14630469637))) (node (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 33538661834773) (lf 972894631594852500) (lf 17249067257)) (node (node (lf 118207768879251) (lf 128657491050586) (lf 118207768879251) (lf 118207768879251)) (lf 139100905971885) (lf 16980353243) (lf 3424567)) (node (lf 6375858207) (lf 56630151028807) (lf 1071984270166769830) (lf 3342703)) (node (lf 58827831894059) (lf 14832738501) (lf 140203907735727) (lf 1105937)))) (node (node (node (node (lf 1597587) (lf 15704580202) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 12396576851988690042896) (lf 1153054011731804368)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 104465886920854) (lf 14564384969) (lf 3547567)) (node (lf 972861642219094152) (lf 140200551866551) (lf 69825364418639) (lf 3162443)) (node (lf 3422904355) (lf 1477224663142154308) (lf 129207851638955) (lf 3416479))) (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 16040468655) (lf 5839151171) (lf 17181909224)) (node (node (lf 29138736029715) (lf 136351925076026) (lf 29138736029715) (lf 29138736029715)) (lf 11584834534455804051482) (lf 9150562459341049888920) (lf 3326223)) (node (lf 120409073901723) (lf 13624713411) (lf 811043) (lf 3490135)) (node (lf 12148121765) (lf 8560262138234951729288) (lf 925741) (lf 12080021509))) (node (node (node (lf 1417349) (lf 16644186232) (lf 1417349) (lf 1417349)) (lf 3959857203) (lf 1531274456545771540) (lf 1720444884026638398)) (node (node (lf 6641530511650192507012) (lf 131955623329876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570860085) (lf 1810525) (lf 3227943)) (node (lf 12684861595) (lf 112713432342723) (lf 1892455) (lf 3408231)) (node (lf 127005875364007) (lf 981897982156300482) (lf 69826438324271) (lf 15704342533))) (node (node (node (lf 1695879) (lf 138548666662936) (lf 1695879) (lf 1695879)) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 17249050865)) (node (node (lf 100615985488019) (lf 139652607492186) (lf 100615985488019) (lf 100615985488019)) (lf 1135011022429913244) (lf 121510733455517) (lf 3506491)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 16175145191) (lf 3359091)) (node (lf 129204361732267) (lf 6376005711) (lf 140203773485263) (lf 12080021511)))) (node (node (node (node (lf 73733) (lf 16644104312) (lf 73733) (lf 73733)) (lf 12684992677) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 8120623157) (lf 119311441666201) (lf 3227913)) (node (lf 50031738724379) (lf 140200551833759) (lf 17248788689) (lf 3178833)) (node (lf 15235063971) (lf 128106595147973) (lf 129207784521898) (lf 3383707))) (node (node (node (lf 1630343) (lf 14228267092) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 14295916739) (lf 8389369917)) (node (node (lf 46732801155093) (lf 117661166649416) (lf 46732801155093) (lf 46732801155093)) (lf 105016045559979) (lf 12765570287955625000986) (lf 3277077)) (node (lf 981886983952629915) (lf 14161600707) (lf 7181459523) (lf 3178845)) (node (lf 56628540137507) (lf 12175256455500821782594) (lf 1024045) (lf 12482723845))) (node (node (node (lf 918828892453732484) (lf 17046839422) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405347) (lf 119311307530437) (lf 140754603065534)) (node (node (lf 47830433718291) (lf 119861129461846) (lf 47830433718291) (lf 47830433718291)) (lf 8389107757) (lf 68725718605901) (lf 3244331)) (node (lf 14832378013) (lf 918844288368394372) (lf 1612349146650951718) (lf 3391851)) (node (lf 15637815461) (lf 6241787981) (lf 132507192090855) (lf 16643981317))) (node (node (node (lf 927837191354318982) (lf 109963242962996) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148048020) (lf 12617996332616565440534) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341815) (lf 16980353237) (lf 3522881)) (node (lf 1318945) (lf 127007083520195) (lf 16712081641) (lf 3506547)) (node (lf 102816082649251) (lf 7449731147) (lf 9372026984762366017742) (lf 12483354682))))) (node (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 14027448519) (lf 1974385)) (node (node (lf 663569) (lf 128654940913716) (lf 663569) (lf 663569)) (lf 34638307680295) (lf 972895731106496662) (lf 3293443)) (node (node (lf 119307280507029) (lf 139653681234026) (lf 119307280507029) (lf 119307280507029)) (lf 8523341855) (lf 139103053717661) (lf 3211591)) (node (lf 725166411895472272) (lf 127008023044291) (lf 7449960491) (lf 3449251))) (node (node (node (lf 1220741) (lf 10200743953) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 8855378520966094717072) (lf 203416228479026)) (node (node (lf 10403094675) (lf 109963645616186) (lf 10403094675) (lf 10403094675)) (lf 991285) (lf 136903762026697) (lf 3293453)) (node (lf 102815008792731) (lf 516157) (lf 140752254075040) (lf 3424597)) (node (lf 1351717) (lf 128107132035269) (lf 1024107) (lf 1105925))) (node (node (node (lf 368657) (lf 15435874321) (lf 368657) (lf 368657)) (lf 7583703087) (lf 14698569923) (lf 140754468700348)) (node (node (lf 117108257235091) (lf 136352864600136) (lf 117108257235091) (lf 117108257235091)) (lf 104466222637210) (lf 121510733373595) (lf 3244315)) (node (lf 6241361947) (lf 1613893) (lf 15772442819) (lf 3514795)) (node (lf 15503515811) (lf 120410282221763) (lf 69826572574823) (lf 14228168788))) (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 1482805) (lf 990910679573217476) (lf 141304359002353)) (node (node (lf 84022336846697872777953286) (lf 138552827412566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100906021045) (lf 12839492372788972978204) (lf 3391797)) (node (lf 6375596059) (lf 47833655337027) (lf 1071984270166999238) (lf 3162479)) (node (lf 127555161325704) (lf 13758980293) (lf 132507192058063) (lf 17046741118)))) (node (node (node (node (lf 1335431) (lf 15435874311) (lf 1335431) (lf 1335431)) (lf 368677) (lf 16040714439) (lf 141303419363561)) (node (node (lf 1712273) (lf 139650057355316) (lf 1712273) (lf 1712273)) (lf 12752183462) (lf 119311441764553) (lf 3449251)) (node (node (lf 720660063086346376) (lf 138555109113976) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216672815) (lf 52232909938719) (lf 3408201)) (node (lf 3422855203) (lf 8486466157489772093574) (lf 13355938164155175485482) (lf 3219847))) (node (node (node (lf 73735) (lf 12214255633) (lf 73735) (lf 73735)) (lf 11879702699) (lf 5704933443) (lf 3080313)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 34638710399027) (lf 14564270233) (lf 3244303)) (node (lf 120409073885339) (lf 5033746499) (lf 843875) (lf 3408215)) (node (lf 11611185315) (lf 128107132035209) (lf 8389484589) (lf 1089553))) (node (node (node (lf 1286289) (lf 16107044881) (lf 1286289) (lf 1286289)) (lf 16174686381) (lf 51132995624981) (lf 210015244632158)) (node (node (lf 117108525703317) (lf 119860995244116) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 120960977551514) (lf 3227941)) (node (lf 6241624093) (lf 5167980613) (lf 811045) (lf 3457381)) (node (lf 100617059360931) (lf 129206509461699) (lf 69826572574767) (lf 14630821978))) (node (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 29140480991253) (lf 990909030104334484) (lf 17249067249)) (node (node (lf 100615985504407) (lf 131956025983066) (lf 100615985504407) (lf 100615985504407)) (lf 139100905971869) (lf 14832853149) (lf 3359035)) (node (lf 10805829787) (lf 56630687899719) (lf 1071983720075411622) (lf 3375473)) (node (lf 10994520702001000833058) (lf 990906280989769924) (lf 140203773485287) (lf 1187975)))) (node (node (node (node (lf 1597603) (lf 16107044871) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 12396716465226540220432) (lf 1153054011731804336)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 104465886920854) (lf 16711885015) (lf 3383707)) (node (lf 972865490711134344) (lf 140200551866543) (lf 69825364418591) (lf 3195211)) (node (lf 6644129827) (lf 1477220814650114056) (lf 130857656139978) (lf 3441021))) (node (node (node (lf 1122439) (lf 13422362641) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 5839151123) (lf 17181909208)) (node (node (lf 46730922074131) (lf 138550948364346) (lf 46730922074131) (lf 46730922074131)) (lf 11584834534455803985946) (lf 1794139) (lf 3178773)) (node (lf 120409073868947) (lf 14161584323) (lf 7181492323) (lf 3359067)) (node (lf 810742502000967812) (lf 8560262142083443769480) (lf 8389533773) (lf 12080685108))) (node (node (node (lf 1417373) (lf 16912449553) (lf 1417373) (lf 1417373)) (lf 3557187619) (lf 1531270608053633044) (lf 1720444884026638398)) (node (node (lf 7822122132367603810436) (lf 136353669906516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860077) (lf 51133398294605) (lf 3309863)) (node (lf 14832345243) (lf 117111478853827) (lf 1612349146651181126) (lf 3424615)) (node (lf 8486322024707295297670) (lf 1053955576194228418) (lf 69826438291535) (lf 15704563818))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 1540282755446358038) (lf 17249018097)) (node (node (lf 118209782145171) (lf 128658296356966) (lf 118209782145171) (lf 118209782145171)) (lf 1135011022429847708) (lf 139103053766861) (lf 3522875)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3391859)) (node (lf 102815948431523) (lf 7449747535) (lf 140203773485231) (lf 12080701492)))) (node (node (node (node (lf 172037) (lf 16912449543) (lf 172037) (lf 172037)) (lf 846773498580123812) (lf 16174948559) (lf 1153054011328954544)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 450585) (lf 136903762043033) (lf 3178765)) (node (lf 50031738740763) (lf 1144019321196298414) (lf 17248788641) (lf 3211601)) (node (lf 11476983971) (lf 128107132035271) (lf 1071985919098699946) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 14362001425) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452263) (lf 14295916691) (lf 208915598639164)) (node (node (lf 46732801187861) (lf 119860189937736) (lf 46732801187861) (lf 46732801187861)) (lf 105016045559963) (lf 12765561280206010400794) (lf 3227927)) (node (lf 981886983818403986) (lf 15235342531) (lf 7181459491) (lf 3277149)) (node (lf 56628540203047) (lf 12175328513094859710530) (lf 13429788193594112835628) (lf 12483338298))) (node (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (lf 3691405331) (lf 117112149942421) (lf 17181958334)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 8389107741) (lf 68725718605853) (lf 3309867)) (node (lf 12684861589) (lf 954873085387358340) (lf 131407277777123) (lf 3178861)) (node (lf 96768164659336) (lf 663629) (lf 140203907735787) (lf 16644087928))) (node (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 103366241058964) (lf 119311441748167) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 139653412798566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228341791) (lf 14832803997) (lf 3547567)) (node (lf 10625473221738958618640) (lf 118211393167559) (lf 16175145161) (lf 3252619)) (node (lf 129204361715875) (lf 6375989319) (lf 9372026984762366017710) (lf 13422362631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245615082a710f1 0x9f248bc0d104f9 0x32c23649198362 0x247607984869237) (w 0x1e5a48fc1c70ad5 0x1ab403449218d1e 0x19fc3c786ac9247 0x6fc492c00500d2)) (q (w 0xe0c24041bd837a 0x24a61e884ca924f 0x18ba495c78d0e39 0x24be34b892d8f02) (w 0x1a7a495c92b0d55 0x14026867b0f1a 0x62499c0bf1263 0x167249ac5470a92))) (q (q (w 0x1249bc54707a6 0x1a04350467b8cf6 0x1a863568681809a 0x1c8a356c4f700b9) (w 0x150431549398d2e 0x24f649c872c9277 0x133249fc6910e9d 0xc643324941826e)) (q (w 0x25163b987589287 0x6f607280e30379 0x251e3a587950f05 0x25262f586670cb5) (w 0x252e1e982030031 0x196a4a6c5450031 0x90403e494f8cd6 0x71c2bc856a92a3)))) (q (q (q (w 0x2556101859e92a7 0x255e2fd840f00f9 0x12124a8c40f12a1 0x190a4acc4390922) (w 0x10b4313495b87d2 0x257e258863692bb 0xd442a949618cda 0x25963ce875292c7)) (q (w 0x15c44b3c6770c65 0x25ae216845692d3 0x1e82384c77f0e11 0x25be398896d8f0e) (w 0xdcc23a84030aad 0x1c4e349871292e3 0x1b52377c6970ddd 0x14bc2a946d58efe))) (q (q (w 0x25d61b6855692e7 0x155c4bbc9650f01 0x25ee3ce879a92f3 0x25fe328897d8f02) (w 0x1ca24c0c7950e49 0x260e22b874f0ee6 0x19cc31b49858aa6 0x1a4e349872a930f)) (q (w 0x1a54375472b88ae 0x10ec27484cc8dd7 0x262e34687549313 0x25aa24dc49b0c65) (w 0x18da4b5c023003e 0x1e543c9498d8922 0x119a4c8c783131f 0xb4c31f499386b2))))) (q (q (q (q (w 0x7c2158456932b 0xb9c16349978046 0x266e2e6864e9333 0x267623a84010c9d) (w 0x1942362c78f0d89 0x18e24cfc6530806 0x1e3436149a18b02 0x1a3e34787848d87)) (q (w 0x12224d1c35b08cd 0x171c32849a58706 0x1d2e3ca874a934f 0x193a373c7950dcd) (w 0x125c31b49a987ee 0x8f611e807c9357 0x1e6a4d6c1cd0525 0x26c632889af925e))) (q (q (w 0x196a4d9c3830acd 0x7342b449b58bf2 0x14bc2e38558936f 0x26ee297855a9373) (w 0x171c4dec52f0aad 0x1c9a4e0c36f137f 0x844b949219242 0x260c4b149738046)) (q (w 0x1a5c3a485529307 0x175c32749c38f36 0x271e1dd84be938b 0x12124e4c9730fa1) (w 0xb5415a49cb8882 0x1a434586b4939b 0x26a235ac7450d17 0xdbc2ab43f587ea)))) (q (q (q (w 0x1d224d4c5370e8b 0x12c431c49cf92ca 0x274e3ce872c93a3 0x11d2398c7870e61) (w 0xc0c32949d592de 0x253e2ef894e93af 0x1f224ecc97b0f21 0x1d3c2a947c9932e)) (q (w 0x19424edc7290d22 0x26043c149dd8606 0x27862d387d493bf 0x12224f1c1d30525) (w 0x1e2431749e586fe 0x1c424f3c7110d22 0x1a3c31747118ee6 0x27ae4d7865293d3))) (q (q (w 0x27b634687830c5d 0x27c622b89ef8e4a 0xa4a4cbc9ef132d 0x70c0f149ef838a) (w 0x265e4cb87c493e7 0x193a4fac9470c5d 0x12bc29549f78b82 0x198e2f6866293f3)) (q (w 0x4e2356c4f90d59 0x132c24580ab09f2 0x14aa4fdc44109a6 0x22c0478841092e) (w 0x27fe1f6836093fb 0x28062f481d10ad1 0x1332501c1cd03c9 0x15c1794a058876)))))) (q (q (q (q (q (w 0xf9c1b042f385ea 0x1e3438a42f5866a 0x1acc3a1876a8e2b 0x1e4a3b5c0690bb6) (w 0xb6c31f49ed93da 0x1e643498454940f 0x28261b784748f33 0x96433dc67d0cf5)) (q (w 0x10ac05e84548cfb 0x7940e688309417 0x283e3178854941b 0x20c234fc69f0099) (w 0x24bc3a94a118542 0x284e0dc8559125f 0x17042be885503be 0x234044861b0c3e))) (q (q (w 0x69c4268531011e 0x1744337885c942b 0x1e0434b87530ab2 0x6e431888550c5e) (w 0x23404481df03ce 0xf641de4a178a62 0x285c50a43bd8b1e 0x77a2c7c1a7109a)) (q (w 0x16844284a158372 0x163e426858f142f 0x1a250cc0e108f1 0x1e3c33f46a18d42) (w 0x79c2ba8a168cff 0x69c426808d0112 0x189a2c7c58f1092 0x19c43214a1b84b6)))) (q (q (q (w 0xf5c1a1862a943b 0x2dc05d8930943f 0x2de3f587ad00fe 0x2da510c0b304f9) (w 0x19d432140b7885e 0x28962e885589447 0x257422b89390ee9 0x125c4204939885a)) (q (w 0x289e2d3885892bb 0x17442ab4a29909a 0x1a5634a86fc9457 0x2a437ec54b0c55) (w 0x118406b8013002a 0x19c430f8a1d0ae2 0x1ec451485a110a2 0x2134047808d009e))) (q (q (w 0xaac42a44618202 0x190a230c4610ce3 0xf5c2694a1d8cce 0x191e27686469453) (w 0x2832516c1d30add 0xa8e04680890546 0x258a506c42b08a9 0xd444c149f593ea)) (q (w 0x12bc42088390856 0x20f405985310932 0x163c2308829094a 0x170432d4461909a) (w 0x28c619c862a945f 0x193a519c4490271 0x2245014a358b8a 0x17042ab4a37811a))))) (q (q (q (q (w 0x28ee21584529473 0x186251ec4d50a51 0x19cc5134a3f8b82 0x1ca422984d50a52) (w 0xd444b1874f0d22 0x128c41c883d0856 0x14c4047808b095a 0x114a2c7c58f109a)) (q (w 0x177c30d469186a2 0x3f23a7c08f011a 0x2b603587ef015a 0x4ea513c0e108ed) (w 0x2906035804f015e 0x3f2521c9d30f01 0x22403587ef0232 0xb3c31f4a458116))) (q (q (w 0xaac08b8828948f 0x2532524c08b0112 0x25363f787b10a86 0xd4423a893d08a5) (w 0x1dda49ec42b06de 0x292e50d872f0f2a 0x293600980150a95 0x1a5e34b87750c4d)) (q (w 0x35a527c2d10569 0x13c3d880f301ee 0x17042cb884c94a3 0x193c1dd852d0b1a) (w 0x1dd43cd84bb0c4e 0x1e1c3ab458d8e6e 0x1bb2529c7a10eaf 0x262c3bb46ed8f0e)))) (q (q (q (w 0x1a3439286909317 0x295616388348d1b 0xb3252bc9af0c9d 0x29343154a598b26) (w 0x3cc249811694b7 0xa8415588311052 0x28e252ec08b0112 0x15244aa4a3986ca)) (q (w 0x297e2e38a5692ab 0x1dba530c9d90c7d 0x21323b7c79b0f3a 0x17942ef88490a6e) (w 0x2996251863294c7 0x20a407580d11489 0xa841558a491062 0x299e16a863e948b))) (q (q (w 0x81a534c4a30c6d 0x24d430045938b26 0x1b43f787b1129a 0x16c4428494d80de) (w 0x29b6337885914d7 0x25343154a6f8c82 0x18aa262c4c5026e 0x4ec52080130b26)) (q (w 0x199416282c7098a 0x1b40358051009e 0x28a2262c66f14de 0x21322c9c015026e) (w 0xa8442a494d8b4e 0x131418a88310cda 0xd1c0d38552898b 0x1dcc3ac85569453))))))) (q (q (q (q (q (q (w 0x29be23a87331483 0x36c0874a7186de 0x1cb450684770166 0x1e043ca879d0e4a) (w 0xaac414862f0f06 0x22426a84fd107a 0xaac4144a738116 0x142453bc4a514eb)) (q (w 0x10cc027805314e6 0x25e43174a73908a 0x298c424836f12f3 0x11e253cc5c10bca) (w 0x29e430d4a7b86de 0x20e4047808d14d6 0x146c25084fd10b2 0x2114539850d10ba))) (q (q (w 0x1abe357806894e7 0x1e0a53cc5a11099 0x20e4346c62f0d1a 0x20f41558829095e) (w 0x211421984d514e6 0x4c00b844a94e7 0x29f64ea864e8897 0x214253fc5c706de)) (q (w 0x2a062f285ef14f2 0x2124541c36f1379 0x2a0632d85c11502 0x163c2a085790acd) (w 0x24f41b2884913ee 0x2a0442e850d08ea 0x1e7439687530f36 0x20e41a884530e46)))) (q (q (q (w 0x215425184ad107a 0x211426a843314e6 0xc04328472d8a36 0x126453a88548f37) (w 0x146c396884113fa 0x27de21c84808e5b 0x20b24fec6690a55 0x277c2294a45948a)) (q (w 0x19cc29549df8c5e 0x1dc63b9877094e7 0x46c17d82b114a9 0x1e842c684bd0ca6) (w 0x1e543c3879d0e72 0x10cc3c187850f02 0x15a2158c62f0a1a 0x1774426458d838e))) (q (q (w 0x23c04685a70c32 0xa9c52e8a4494ab 0x14ac535867710aa 0x1cb4047808b10b2) (w 0x193c4b68778948b 0x25b629785c70c4e 0xedc1dc83570721 0x23c04487ef00de)) (q (w 0x2a164a287329503 0x2a1e33385e50cb5 0x20c2522c4fd1489 0xa84524811914a2) (w 0xac442082ab1052 0x29cc320885d10aa 0x2914284852b13fa 0x14c26a88450e5a))))) (q (q (q (q (w 0x23c0458089009e 0x1942158c4ed009f 0xd441ca472d85f6 0x29161a8845a93fb) (w 0x2162528c5c10b31 0x2a261588a738b62 0x2a2e41480f31061 0x196c4ca84c51069)) (q (w 0x1e0c3ca879309aa 0x2532262c8590c5e 0x2a2442884c50bbe 0x287c4fd44c590b2) (w 0x155c1b28a11062a 0x18bc3c487730eb2 0x196c42485c114c6 0x199c3a78a870cbe))) (q (q (w 0x1ac0378053098a 0x2a24428804f0882 0x1d3e065827a898b 0x26f24fdc4e9009d) (w 0x166250fc8490b82 0x213449a85971296 0x1fbc50f85570ba2 0x2124297885d0f62)) (q (w 0x2dc22d493586ca 0x6241a885bb13be 0xe1c1c180191072 0x26544148835126a) (w 0x121424080f701e6 0x1fbc274851b107a 0x1c9402784410f62 0x8443c487730eb2)))) (q (q (q (w 0x1e0c3ca87930c7e 0x194205bc4c509aa 0x2dc30d85c1064e 0x1e1c3c987a10c7e) (w 0x13543c187850f2a 0x2a24428808f011a 0x2844262885d10b2 0x2de42082b10c5e)) (q (w 0x14ac193c67714d5 0x215442c808f0116 0x165426944c5816e 0x2dc4ae88548c37) (w 0x29043d140b7898a 0x13c27680b6898b 0x1d322c7c58f016f 0x168c42847258f0e))) (q (q (w 0x19dc42682b110b2 0x285a2c7c58f0c66 0x163e426858f0ae2 0x1d362b88a8910a1) (w 0xe2c3acc3d30b2d 0x1c9a3c2c5410ace 0x177453547278f0e 0x1fbc03783930f0a)) (q (w 0x13b442c874d08e6 0x163e05b858f009e 0xedc1dc837d06c1 0x13a42c78839095a) (w 0x23c04487b100a6 0x18722c7c74d009e 0x16c42e088510afa 0x1c8c3ce87530aae)))))) (q (q (q (q (q (w 0x234297835108a6 0x12b441c836f011e 0x20f421583270a56 0x2124047808b09aa) (w 0xc9e42c80b70b1e 0xc9a2c7c4d51329 0xc9e158804f09d2 0x114a3a6c315052d)) (q (w 0x1da4360475393b6 0x1b0603480e70d62 0x29523b3c78d0ecd 0x20e42d888510ae6) (w 0x20f421589df06a2 0x2dc02784d509d2 0xac442c832710aa 0xf5a3c9c8490f0b))) (q (q (w 0x1e343554935866a 0x189c4c585568d57 0x257612a894b86de 0x262e297853111ed) (w 0x1334267834107ad 0x954129889093b7 0x290624b8632943f 0x1d4a52ac31d0cbd)) (q (w 0x17b430e475386a2 0xc5c32e461d849a 0xec11e4a638bda 0x1e743ba8a1a847b) (w 0x1dde3bb86268eeb 0x22c250dc57d0c69 0x57c06b4a6b85a6 0xbc2543c27d04f2)))) (q (q (q (w 0x172544c05900b6 0x172546c5010a06 0x1942283c5070a0a 0x194a547c623098a) (w 0x290c23d4a918a2e 0xc7a549c36f0c5e 0xa5a18fc32100ee 0xc2415a432183a6)) (q (w 0x7341474a9584b6 0x2a662978558952f 0x235254dc433119d 0x11043154a9d8b62) (w 0x2a8610182c4953f 0x126a495c92b00d1 0x111409d449b8b02 0x1992551c9cb090a))) (q (q (w 0x8541624aa58bde 0x2aa602083b8954f 0xb12555c0e110cd 0x66c0db4aad833e) (w 0x2ac62d088d2955f 0x12559c2010589 0x10cc23a467f8cfe 0x1d0c3534ab58a1a)) (q (w 0x15042b746a7809a 0x2ae61e28596956f 0xb12355c6ab00d1 0x10cc4664abb83f6) (w 0x1d763ca875c957b 0x462374c7870dd1 0x11042404abf8082 0x2b0e1e884109583))))) (q (q (q (q (w 0x165a562c041076d 0xe242b74ac787a2 0x2b2e02d82f89593 0xbd2109c21304a1) (w 0xf9c49a42f58056 0x6de01481b6926b 0xd721b1c02b06c5 0xac1b0435d8056)) (q (w 0x75e01d81d686c3 0x362128c08d04a1 0xe407f40d9804e 0x3f601c80fc81ff) (w 0x254207dc03901f5 0xdc0214951807a 0x61e04581868087 0x35206bc02701ad))) (q (q (w 0x23c21340d5804e 0xd7e015835e884f 0xe3a1c6c03d0719 0xf41c5438f807a) (w 0xe4601e83908717 0x84a4ffc02b13fd 0x8545574213811a 0x30600f80c0955f)) (q (w 0xfa20bc087082d 0x15144a9401d803a 0x10560438414807f 0xde21bbc03506ed) (w 0xd41ba4379806a 0x70601981c086eb 0x6b2073c03101cd 0x7c06141ad8042)))) (q (q (q (w 0x20e041817e8187 0x28020bfc03d12ad 0x170c4d449538a8a 0x164e224859292af) (w 0x120dec0310379 0x1a1400246838d06 0x1a1e34380048d0b 0x132002c6890009)) (q (w 0x1a8c02646898d4a 0x136354804c8d47 0x1a2352c6b100d1 0x1b8c13240698d66) (w 0x99637082648d53 0xcc2358c7010661 0x1c1419846b38e06 0x1b863bd86268663))) (q (q (w 0x189a371c7790c4d 0x1dcc19846278efa 0x1c063a387348663 0x1bda381c7470e75) (w 0x1e7439b46f78dfe 0x1ac63ce86b08dff 0x1ce2378c7950de1 0x1e5435947058f2a)) (q (w 0x1cd63ca87768d67 0x1b62371c7870dc5 0x1e3c35c46d98f1a 0x1b6e3c786da8d73) (w 0x1a7238bc78f0e2d 0x1dfc35d469d8efe 0x1afe3bf86be8d77 0x1a0a367c77f0d9d)))))))) (q (q (q (q (q (q (q (w 0x1da434246838efe 0x1a263b486888d0b 0x1a1a352c7690d49 0x1d0c03446878e86) (w 0x1637c800480d3 0x62026c6f90099 0x1d400c40398072 0x1be63d3801880eb)) (q (w 0x62016c02d0031 0xec00c4037806e 0xf601e80188077 0x62038c0710031) (w 0x1fb400c407380e6 0x1ce63f780188e6f 0x6239dc80d0031 0x204400c47438ffa))) (q (q (w 0x1da63f980188e8f 0x623b9c7f70031 0x205400c47779002 0x1dee41280188ef3) (w 0x623bec81d0031 0x1fe400c477f9042 0x1e3640280188f0f 0x623c7c8090031)) (q (w 0x3403e40199032 0x3e007807c801b 0x72008c01100f9 0x10a00ec081005e) (w 0x8bc1094043804a 0x84e0148aae80fb 0xb200dc01b0df1 0x9401b402d8f52)))) (q (q (q (w 0x8be3d78736806f 0x1cea37cc7b10e71 0x1efc3a147378f9e 0x1cee3e987468e73) (w 0x1dca3a1c7b30ed1 0x1f0c3bb47478f6e 0x1dce3eb87788ed3 0x1df23bbc7e70ef5)) (q (w 0x1f8c3bf47798fbe 0x1df63dd87868ef7 0x1e3a3bfc7c70f19 0x1f6c00c47878f96) (w 0x1e361e983448033 0x1e3e01e803b0add 0xa423cac0590271 0x10fc315479d81ee))) (q (q (w 0x151c2a480188f4f 0x1ebe2a185668f53 0x1ec621e85470c55 0x18aa3dfc60f0b2d) (w 0x9c13e47c78a92 0xc2432947cf8052 0x16c42d389008fa7 0x1f8e4eb88908faf)) (q (w 0x194a3f6c5a7120d 0x1f8e3f187ef8602 0x16623f9c5371449 0x7442b747f78406) (w 0x8ec11f81a483a3 0x1ff62d3889c8ff3 0x11da400c1f50b35 0x1b1449148058866))))) (q (q (q (q (w 0x1e0c29787349013 0x20461a98452901b 0x1f4c40ac7350f3d 0x20663cf87ee8fa7) (w 0x1cd2404c8090245 0x3c39b481d84aa 0x1cde4228011001a 0x24c217ec2fd1149)) (q (w 0x12ac31b48218242 0xc3418586a0904b 0x2806207838a908b 0x1212512c0f30521) (w 0x10e42498aaf81e6 0x211c40786a0959b 0x2b461868652959f 0x1d962df804d0ec9))) (q (q (w 0x2b4e21784310cf5 0x204237bc6f70f49 0x13cc321481189ae 0x44006803a95ab) (w 0x2b6621586e295af 0x166256dc42b08ed 0x1b8a56ec54903f2 0x115a29ec42f0a7a)) (q (w 0x46c2664adf8172 0x2b8e298890295c3 0x2b960e9838915ad 0x23a2573c3651379) (w 0x67c1024ae98856 0x10bc218867e95d7 0x2bbe297896295db 0xe5a4d9c5731365)))) (q (q (q (w 0x17144444af186a2 0x171c4424af3910e 0x27544e24af59112 0x100423a4af78a2a) (w 0x267628a899c95f3 0x115257dc9450dc1 0x49257ec4310172 0x26c23b4aff8d92)) (q (w 0x162c0f8409b886e 0x24c21b84769603 0x11d404f80e69607 0x3c3bc409f88f6) (w 0x1394344873e960b 0x23442e388d489cb 0x2c1e4ec86528e7f 0x34008800f0e8d))) (q (q (w 0xc2c4914b09905a 0xc1bc430d861a 0x54c05380d486f3 0x2c360ea856e9617) (w 0x2c3e199839d06b9 0x1c32588c52f0dc5 0x1cc423e4b1393a6 0x10d621a8474962b)) (q (w 0x175c1b684c51389 0x2c060cb8b00898b 0x114a21ac3670869 0x2c4c1ca4b17885a) (w 0xcd41f3835c9627 0x18fa58dc4671633 0x188423a4b1d85b2 0x12544934b1f8aae)))))) (q (q (q (q (q (w 0x2c861e58426924f 0x1942591c04d0e41 0xc423c4b258b8a 0x23c2954b27806a) (w 0x10e42354b298116 0xc2c2e786509657 0x23c05b8528965b 0x2143064b2f8116)) (q (w 0x102c1c54b31810e 0x1ad428c4b338676 0x10ec274846a8a33 0x1a4e34986268d6b) (w 0x4740614b3588ae 0xdac53e4b378242 0x82c0f8436b8b9a 0xa94061420b831a))) (q (q (w 0x35605280d494fb 0x193a59cc42d0979 0xe6c41b4b3b8a22 0x11c259ec0870102) (w 0x15a259fc0270056 0x4401c4b418bba 0x7340f14b43801e 0xffc0b68922968b)) (q (w 0x2d260ba80fa968f 0x2d1a5a5c48d08cd 0x1cd25a6c0350d02 0x1b8a5a7c53504ae) (w 0x190a5a8c53504ae 0x6440f74b5389fa 0x5bc29241ef8446 0xb1c10b82cc8447)))) (q (q (q (w 0x2d5e199839096ab 0x2d6617682ef00b9 0x2d6e1b883731249 0x2a1623c8a850ab5) (w 0x2caa5aec0d104f5 0x14dc5374b2b891a 0x2d7e34b879094df 0x24c25b0c5b10031)) (q (w 0x275a5b1c3530696 0x18c42924b658a1a 0xa943a14b678a52 0x1eee14c87ba96d3) (w 0x78c0f3823104a1 0x8c602a80250052 0x2dae29985350cf5 0x1b3656986cd0359))) (q (q (w 0x1d1a5b6c497130d 0x15342294b6f854e 0x26ca5b8c9810e6a 0x8042cc49b38bba) (w 0x1a040b5892296e7 0xdae28a836a96eb 0x53e0a7814b1419 0x19525bbc6690cb5)) (q (w 0x1e025bcc5cd0a2a 0xdbc50c4b7b8d2e 0x2dfe4f6863e96fb 0x10ec2374b81859e) (w 0x290e52184789707 0xd3e1a783dd0729 0x1aaa1eec0950245 0x135431f45d38ba6))))) (q (q (q (q (w 0x267c28c4b85859e 0x15e431c4b878ca6 0x2e2e337865a9713 0x13642868b07140d) (w 0x80418b82cc960f 0x2e3e1208324971b 0xb325c8c3ff0aad 0x72c2b64b938402)) (q (w 0x10b426c84548397 0x2e5e26c863e972b 0x1eee3dd87cf0f6d 0x9fa5ccc34b08a5) (w 0xfcc20b4b9b85ce 0x1cd21f9c39b072e 0x199212fc25f0862 0x12644e54b9d862a))) (q (q (w 0x183c32f4b9f81e6 0x8cc1284ba18cca 0xa9c13e87b69747 0x77a3dbc0270052) (w 0x2e960e68a971746 0x121a5d3c42b08f1 0x2d12243c0f30932 0x940148b458af2)) (q (w 0x19cc3214ba98f76 0x1d1c138845b09aa 0xd444b1877b0f9e 0x160400c87c30b62) (w 0x14bc4c0874b0afa 0x1c0048ba90e76 0x19dc31a47c38016 0x197c33582309757)))) (q (q (q (w 0x1da425683b48cd7 0x1c23c836506de 0xac012800b0012 0x17842cb402b8856) (w 0x2eac1184bad87a2 0x8c63db87df0f86 0x1f0e14684b10229 0x10ac5d7c36f1509)) (q (w 0x36c07981b90f96 0x14bc3dd8291051e 0x78c2be8ba29763 0x154012802903be) (w 0x1eec01380250f86 0x2ec42c087688053 0x2ea439d80290cd6 0x1f3c3a382a50f66))) (q (q (w 0x1c00587b70fbe 0x15f43ed40558012 0x2ea439d802b1372 0x36c07981b90f96) (w 0x2c3dd8291051e 0x1f7c0148009000e 0x8c43aa872f0f6e 0x1d1c5b480550fce)) (q (w 0x2c00480070f9e 0x46428f8b3e8053 0x9c01288250956 0x1c3e7874716d2) (w 0x2dba012c00b0012 0x1dfc01287790f9e 0x2c00480070052 0x26333865e800f))))))) (q (q (q (q (q (q (w 0x1a82005c50d0ca5 0x19b431b4025860e 0x72014c4a3004f 0xfd420b402b8d32) (w 0x8c6286847680ab 0x19421fac1b903c5 0x10cc118466b8ba2 0x1d1e28a89c48463)) (q (w 0x18fa3d9c0f9052d 0xaca3dbc2df09be 0xe3424547bb84c6 0x1f2e2ba89b68f87) (w 0x3f23e7c50d1469 0x3e414847db82ea 0x1df43a687388fbf 0xec01c825304aa))) (q (q (w 0x1a435447e7800e 0xffc0c98229050e 0x25c15785570ab2 0x2dc4136816d0c46) (w 0x25ec31f864f0ca2 0x1e243c0898f128a 0x19a432142878f06 0x145c1838654855f)) (q (w 0x15042f7856e8cab 0x28d62a08a9e8d53 0x4e210ac2150409 0x86c1284b3f82aa) (w 0x2ea61f383d496d3 0x193a5bdcb7b0c5d 0x24bc4ab4bb18a1a 0x5840ab82c8925f)))) (q (q (q (w 0x23c04585288593 0x176003805c92af 0x2a1a356c0070d59 0x1c5464a87800e) (w 0x141e0038506951b 0xf23c7c0070f1d 0x1c01d403d800e 0x1d600380748077)) (q (w 0x1c201cc0070071 0x1c0394071800e 0x2b5e0038ad680e7 0x2d0a572c00715c9) (w 0x1c5ac4b43800e 0x23404481de800f 0x9f40548a8696b3 0xa4c0bc80fc8153))) (q (q (w 0x343a14bb3851e 0x1d0e414800f0022 0x2ed612f825d0d05 0x3c00680110ef9) (w 0x12842914bb79062 0x51c4044bb9884a 0x202626084bb02ca 0x190c54682e90c89)) (q (w 0x2ef60a881389777 0x2c7e4b289d3163d 0x18fc2db82d90d3d 0x52408280828b6f) (w 0x17dc33241058656 0xb9402e4149862e 0x2f0613c8bbf85c6 0x35a5e1c2030b39))))) (q (q (q (q (w 0xac42924bc5802a 0x165a5e3c08f0116 0x2f261c8833f0676 0x2d5e1db8b570771) (w 0x170441c8bc90761 0x114c143834706a2 0x20f4426842b08aa 0x135402784e90b4e)) (q (w 0x23c044807f00de 0x26042aa84730fd6 0x2f1c42c85250f06 0x13e317808f0116) (w 0x792143c0d108d5 0x29407f86f903a6 0xa8c41481170232 0x234045808900d6))) (q (q (w 0x23c04585248547 0x13e0278793178f 0x46408b80a501fd 0x99634282648f27) (w 0x266a342c0db0521 0x10fc37c4bc992f6 0x2a5e5c7b10c56 0xd725e6c433102a)) (q (w 0x4dc2684bcf8672 0x2f4e19c836097a3 0xc9c4ab867314e5 0x23433b861e97ab) (w 0x187e5ea8851011e 0x187a5ebc42b14e1 0x187e5ea88510afa 0x13325eac9d71061)))) (q (q (q (w 0x3dc2454bd9814e 0xe342ad836f1082 0x15fc0dc81d71072 0x1b403781e703be) (w 0x18a4296808d0112 0x16c442888490df2 0x151c2a48051036e 0x15043178789128a)) (q (w 0x1cda028c61f10aa 0x32c266883d172a 0x1ac03780b3014e 0x18620ebc62900da) (w 0x20e42bf83b31472 0x11bc41e896317b7 0x16c42a98851068e 0x1440eb827d034e))) (q (q (w 0x14b4047808d0112 0x151c2a486f90c52 0x25143c189810e96 0x1504424862f0f12) (w 0x2142028c61f10aa 0x2242d8896317b6 0x1d2c296808f011a 0x18bc3c489450f06)) (q (w 0x2f3a046c61f10aa 0x1444a641d78942 0x253609b82ca80a3 0x2324fdc9fb00a1) (w 0x14c4ef8bd30aa2 0x20f426a842b1092 0x14405b878513f6 0x1be2028c61f10aa)))))) (q (q (q (q (q (w 0x11842a4854717b2 0xac4314846f08ce 0x20c2046c05110b2 0x156c50c81b90526) (w 0x20e4420836f0866 0x29429684a1091a 0x151c37c80c71052 0x274c3c489450a92)) (q (w 0x1504424862f0f02 0xac4233846f08c2 0x2154314805110b2 0x1bc04687370c3e) (w 0x75c046c06b00da 0x251c2a941d780a6 0xa8c54044618c5e 0x14c0468bcf0672))) (q (q (w 0x187c42a81d708e6 0x2f3c2b98a168547 0xa8e1518053011a 0x152c0ce81a116b1) (w 0x213404683390546 0x187c52e88548547 0x2c22151c2a31082 0x31c06588290552)) (q (w 0x11ac15185490df2 0x1bc046833903ae 0xac4314806d00d6 0x187c42a805110b2) (w 0x43e062810e811b 0x75e30f8a1110a9 0xa9c414810f1059 0x29e42a386f90556)))) (q (q (q (w 0xa4c0d0857f10a2 0x2154045808903ae 0xcfc1c8410f8c3e 0x21641588a2283af) (w 0x19a429442a380a2 0x23c045823110ba 0x1e1602888590562 0x1be439b80ab0999)) (q (w 0x29e42a487850a8e 0x43c06d82a310a2 0x224036806b0766 0x21641588629011e) (w 0x274c0298bd300a2 0x234420862f0f02 0x15540eb861f10aa 0x8ac5ba405380de))) (q (q (w 0x156c23c834f029a 0x83c51d84570aae 0x258c1a8836f1412 0x274c4b880531072) (w 0x1d2c4c08711128a 0x18bc3c187890f02 0x1fc3d688410856 0x23441e852d0fd6)) (q (w 0x2f1a029c61f10aa 0x14442c82b1092a 0xcfc1c6408980a6 0x120424c8a74811b) (w 0x18a40378089011a 0x14c30f88550aaa 0x9f40528a8680a7 0x168451188508113))))) (q (q (q (q (w 0x213402888590562 0x14602988490a82 0x29241558a8b1081 0x29e2029c04f0542) (w 0x16d4340410f8b0a 0x173405d84d71246 0x10b4327845713be 0x26043f5807f0f5a)) (q (w 0x18bc3c0897b0f06 0x2a7c39b41d786a2 0x1bc182830703ae 0x194c028806d00d6) (w 0x12344148839107a 0x1e044bd8499092a 0x19220ebc0530c5e 0x1a1456d42a385ce))) (q (q (w 0x1e044e984a1107a 0xc821a7c2fb0c5e 0x1443158bcb015a 0x1444e0884880a3) (w 0x18b41a78839096a 0x1e244a2810f109a 0x14617d88410c5e 0x115c35f8b0301cd)) (q (w 0x10ac56d83510d5e 0x129441c883d1792 0xc1c0288101095e 0x75c4208653060a) (w 0x26043f5807f0506 0x1e044e9897b0f06 0x2f5442880530c5e 0x2174317878112f6)))) (q (q (q (w 0x414305839a80a3 0x115c34c86cb003a 0x145c1a8842b0d56 0x12944208839107a) (w 0x29d40808499095e 0x26043f5807f059e 0x1a543c487110f06 0x23c292862f0f16)) (q (w 0x1934201808b0562 0x2b615886490b9e 0x18d2073c2b10c91 0xac44ab41058af2) (w 0x75e1538b08821f 0x75a158c3d30995 0x2b43cd883505ce 0x18bc3c0897b01ce))) (q (q (w 0x1b4037885d10a2 0x19a433a805100d6 0x146087867310aa 0x9fa035c5c50f35) (w 0x1942036c44501ae 0x248c037c3050bb2 0x2b63f5807f0e8e 0x1fc18283071245)) (q (w 0x11244a040e78fd6 0x274c4bd899c821f 0xece2018af8869f 0x37e06f851708ed) (w 0x19dc428805114e5 0x1be653a860b90aa 0xc923c2c4470c55 0xc9c294478b8526))))))))) (q (q (q (q (q (q (q (q (w 0x19c437c808f0116 0xc5414843279052 0x23c0458a3c8ce3 0x20e4215868c8df3) (w 0x2ca42588855095e 0x1be637c8b2f064e 0x20a625d83bb0b2d 0x23c04580b70a49)) (q (w 0x23e21589de8117 0x22e42084990115 0x1be405bc05114d9 0x20c16e832a8df3) (w 0x1fc3d686cb0d3e 0x22a041c05110b2 0x1be442e83270a2e 0xc1c30f885513d6))) (q (q (w 0x2152045c6f910ba 0x1be442e861f00a6 0x13841a6845280a7 0xe642dc8054869b) (w 0x1e243c0871112f6 0x20a365c36f0c5e 0x15d442882490df6 0x2a5c51b868f05f6)) (q (w 0x20c436588490c5e 0x1c7434f82a1003a 0x40403f87ad0d32 0x2154045805110b2) (w 0x210437c885d0c3e 0x14c25788390932 0x187c5074083864e 0x20c42ba8a368493)))) (q (q (q (w 0x21242e788510542 0x1aac07380ad0ca2 0x1eb404185bd0d02 0x25ec04587eb00fe) (w 0x187c42a8781069e 0x1be442e805110b2 0x14c24c88410856 0x18fa03fc249064e)) (q (w 0x22e16f808389c6 0x22c4c0834d00fd 0x10ac1248783131e 0x126425788411072) (w 0x14442c832700a6 0x194c0b4847680a3 0x128c53b885480a7 0x1fe028883d1652))) (q (q (w 0x2b6219850d1411 0x13a073ca5d1081 0x39c028883d14ee 0x1fc3058051107a) (w 0x13c05b885c809f 0xcec1c6404f80fe 0x1fe2da869e80a3 0x277a05bc3070ca5)) (q (w 0x298432840e786a6 0x19441148a988493 0x71414743278bb2 0x182e220848a869b) (w 0xa4a30fc0b30501 0xc5414746cb81e6 0x1bee396828e8df3 0x8f2396c00f15ad))))) (q (q (q (q (w 0x73447d423d809e 0x44007878e8f5b 0x1f6a3c7c04f001a 0x4439d47db8156) (w 0x1fae027800f001a 0x20b61da84070771 0x852418c0ab1691 0x102c02842158336)) (q (w 0x20d611b8aea80a3 0x2f0a106c20d1601 0x15140e848398a92 0x20f601a8b4683a3) (w 0x2b3a420c5371455 0xd45ad48498fa2 0x21463118bb4909b 0x17f62fe807b0bfd))) (q (q (w 0x17fe027815300b9 0x1cb2036c43900d9 0x3e4242472d809e 0x8fe11f872c90ab) (w 0x254242cc66d0cb5 0xfac1b0485d82f2 0x1dea4a0c3b5076e 0x13c0078011001a)) (q (w 0x255e1208600928f 0x196a4cec5f70cb9 0xc6c4ce49c18bea 0x27ee0e4828e933b) (w 0x283e21781a91265 0x2846027800d1685 0x222250bc5b11111 0x217432d4a2b940e)))) (q (q (q (w 0x4e251bc04f0cbe 0x16c44594a3d8156 0x132c0ab81389493 0xfa41eb4a5d89a6) (w 0x21ec12d887894db 0x29d63f7887a94e7 0x12ec11683fd0ed5 0x25ec37f86530c9e)) (q (w 0x1dae4ec87ee87fb 0x145c329816908f9 0x29e624b848094ef 0x78a540c3651081) (w 0x2ac5de4a8b838e 0x3a40384acf82ea 0xc2412d828a81d3 0x104e20986148517))) (q (q (w 0x28ea56bc1790161 0x196a575c7970e4e 0x59c1ee4af98bd6 0x2c221eec4bf0976) (w 0x18ba580c31d0636 0x5dc266480d901a 0x2cbe1bf84809653 0x221a5a3c2330c31)) (q (w 0x5640c34b498b46 0x28f60ba8a3c82b3 0x3f25acc5fb0cc9 0x13325adc38b002a) (w 0xf2c02e84ef0252 0xf3c1034b75809e 0x1c32243cf802e 0x8125dac04f09ee)))))) (q (q (q (q (q (w 0x165c2cd85490472 0x340088738977b 0x8125e1c04f001e 0x2f1e2ce85970476) (w 0x2a625e5c4f109a1 0x13fc02e4bd594a6 0xd725ecc04f09f6 0x2f6e235846f0942)) (q (w 0x1992589cb1308f1 0x2f7618b82c50476 0x35a052c0a501f5 0x2942428439088a) (w 0x2f7e0ab8a3c814b 0x1104269860b0996 0x15a25f1c40d17c3 0x13c149856b10ba))) (q (q (w 0x8740b082f690bb 0x2efe0278bbe97cb 0xa5a5f3c3031219 0x445824be9847e) (w 0x6c401c4b05809e 0x2fae21e843f04fa 0x10e45f6c49308d9 0x13d4278805c97df)) (q (w 0xf42b644f5809e 0x1cb40068011001e 0xe042b64bf1809e 0x2fd62b985e717e7) (w 0x254202ec04f00b9 0x13c0214951809e 0x5fe027817e8087 0x2a32356c04f0d59)))) (q (q (q (w 0x13c2834a8d809e 0x4602780108a0f 0x3a006c04f0019 0x13c572400f809e) (w 0x2d0e0278b4295cb 0x2eea003c04f000d 0x13c5e04bbb809e 0x17842f1800c809f)) (q (w 0x2fde4be879a9783 0x2faa538c50d14e1 0x7141498bb301a2 0x10e421f843d0f0e) (w 0x2fe6153888097d7 0x225a5f5c43917d6 0x2fae21c8beb0542 0x16625fdc6751775))) (q (q (w 0xba402e4bfd8c52 0x149a600c2eb17ff 0x13f41574c038c26 0x7fe0ff800e980b) (w 0x28062b48a010ad5 0x2382603c1b104f1 0x171c46f4c098b42 0xb5c4984c0b91c6)) (q (w 0xadc130826305b2 0x141400342d78576 0xea16cc6450c86 0x21ba282cbb3038a) (w 0xa8443049318556 0x129c31c4c0d8556 0xba455d4c0f8b02 0x304624889f69577))))) (q (q (q (q (w 0x132c09783cb00b9 0x305621d8a051827 0x12fa609cc130999 0x33413d4c1789b2) (w 0x10ac521862e9833 0x174e2ea85d29487 0x178c60dc24d0c31 0x307e221848a983b)) (q (w 0x30862fc85fb1421 0x2652611c31b051d 0x2f6423549919322 0x150c01c4c25894a) (w 0x109c2924c278a8a 0xbdc02c815b02c2 0x78c10c825082b7 0x2b94245425183ca))) (q (q (w 0x18a4245442783aa 0x30a65f8878f0ac2 0x44006800f0f0d 0xe24006803c9857) (w 0xf4c5e34c2d870e 0x122c2228070985f 0xc741908565183e 0x1b3c3514c1f81f2)) (q (w 0x17cc2f88a109863 0x3dc222848a9867 0x340088776986b 0x309e07b8c26986f) (w 0x1eca61cc3870add 0x17e45f947b3863a 0x11bc083846697e7 0x30ee0e48294820f)))) (q (q (q (w 0x30f618d831d0021 0x1992247c48f165d 0x199c16c4b2f863a 0x2fac0688bec85b3) (w 0x2fb61a38351112a 0x21e2410c11d1041 0x2fb61538c0d17da 0xa025f7c0d117dd)) (q (w 0x141c0038281836a 0x2fbc068846b07da 0x98c34b4c3f8926 0x27e621289f89883) (w 0x2372545c1b11515 0x310e51d8453085a 0x114a622c2ed0c89 0x258c57e845b141e))) (q (q (w 0x2bf60078c36941f 0x189a158c4470561 0xdbc21583950e26 0x23f426c88ea986f) (w 0x5e40ba82cc988f 0x17f41e888389893 0x148c0b98659001e 0xd82625c2410a4a)) (q (w 0x160433c4c4d8876 0x313426682bf0c92 0x243a626c3c3002e 0x21e2627c9090b62) (w 0x24546274c518542 0x1ad4292815901a2 0x101417a835d0942 0xc5403c80170786))))))) (q (q (q (q (q (q (w 0xfac1ce841082b3 0x132c21d836106be 0x5c32c815918a7 0x3146628888a82b3) (w 0x31561d383a90a45 0x5660ac89b50b06 0x315e26782bf0c91 0xf0c62ccc010c91)) (q (w 0x15dc6254c5b98ae 0xd7c1f58c530752 0x316c0ac836105ea 0x16045e74c4b802e) (w 0x10ec265862b0786 0x56662d81591896 0x1182604cc0911c5 0x16844824c4b8a62))) (q (q (w 0x316c33c852298bb 0xd7c1b083a907d6 0x18aa62dc159002e 0x10ec2654c5f8a8a) (w 0x31342914c5b98b6 0xf0c202835d0752 0x10160ac801718b6 0x15dc41c85fd0821)) (q (w 0xbd41af83eb073a 0x10140ac801706c2 0x23e41b788c482b3 0x31342e88a6e989b) (w 0x238c48688f91202 0xf0c2c0835c94df 0x56421d80170996 0x183c2914159880a)))) (q (q (q (w 0xfac1af83a918a6 0x5c0ac82f506c2 0x314e3378522880b 0x316e48185a7121d) (w 0xf0c630c57f06b9 0x101421d80170996 0x4e4267415982b2 0xd8417a8059080b)) (q (w 0x56403c80170026 0xea41ce848098c7 0x22ac21588a898cb 0x235421588e298cf) (w 0x31ae00b835c98d3 0x242a636c2551399 0x31be3eb8c5d98ba 0x31ac638c3a908d5))) (q (q (w 0x28141e1813902a6 0x56403c80130996 0x4e20accc630876 0x1ec1914c6382a6) (w 0xc6c0074c6b80f2 0x5dc2674c73863a 0x1016009840498eb 0x31de4c5846118b5)) (q (w 0xbd463a80590809 0x1662202c01706c2 0x218a63cc2410472 0x31da63dc8b50552) (w 0x6940e881a70b02 0x18a4007823d0482 0x133c26581350586 0x22920e8c83918ae))))) (q (q (q (q (w 0xa7c4394c778542 0x242a63ecc0d1142 0xe740e84c7f8b42 0x5c1a382f506be) (w 0x3a0e8c40502b2 0x692202c3170632 0x31c41ae4c8183fa 0x32162a48c789907)) (q (w 0x242a643c1771409 0x241447e88e7125e 0xa84451492f9192 0x10ec49a84ca9913) (w 0x3c642815903a2 0x5660ac81d1190e 0x7461ce833306bd 0x321602c805b05ed))) (q (q (w 0x322e1d383eb06c5 0x2422646c7ed1225 0x11240394c8f8b62 0x29c6314c91888e) (w 0x56464884ca9927 0x55451e4c9185ea 0x343ca8360992b 0x112403a47958022)) (q (w 0x32662658c97888e 0xbd464c8795099d 0x56464882f518ea 0x327614c88a09937) (w 0x169c3b94c9f854e 0x4400689471943 0xbd463a8c991947 0x329e2bf835e994b)))) (q (q (q (w 0x3292518c4471461 0x62648c1591922 0x315c6484ca5801a 0x320a62bcc9b05ea) (w 0x10ec26583e7066a 0x320e50281771926 0x174447e4c9198ae 0x2ac07e4c9b920a)) (q (w 0x32ae199838a9953 0x284407b83850079 0x2422656c48513ee 0x32c64878caf8b46) (w 0x12346564cb39206 0x32d658c84ca995b 0x132c49a833500e9 0x5645028137196f))) (q (q (w 0x315e62b843b1922 0x324629b88150cd5 0xa4a527c255149d 0x313423e4cb98112) (w 0x95415a4cbb91c6 0x22ca65ec8b51116 0x223a65fc8af0b8e 0x127c4184af395e6)) (q (w 0x2f42660c48b0902 0x43c65b4bd18892 0x330e529866a996f 0x200612088011779) (w 0xd84314805b178d 0xbd43ca801109a2 0xbd463a88011932 0x2006149831e8f2b)))))) (q (q (q (q (q (w 0x133458c8c9318e1 0x1e525dec43b0996 0x1e560ac8c571906 0x5dc03884490999) (w 0x18a4161859c98e3 0x315c17a84cb099e 0x15fc00c4c838f2a 0x2c6432489470b62)) (q (w 0x132c0398075057e 0x564158810f140a 0x321c21d879518ae 0x327444541599906) (w 0x315e14c88888f2b 0x4e2641cbbf04fd 0x243a643c15702ee 0x326646c88e7011e))) (q (q (w 0x3282643cc8709a5 0x3276008800f001a 0x1224650ca3d09a5 0x331e3e38070998b) (w 0x5e40bb80b100e1 0x332e0d280729993 0x33364548c6713bd 0x239a667c2410cb5)) (q (w 0x172668c8d90856 0xf4c6434cd389de 0x222a643c447002a 0x284266ac8b514ce) (w 0xb0c2694cd782f2 0x336e1e8860499b3 0x2b0a66ec9ff02b1 0x13a466e4ac38bea)))) (q (q (q (w 0x254432d415982b2 0x7ec2ce4cdd9582 0x566518815899bf 0x23c48185a11211) (w 0x2ac446a4ce19812 0xd82670cce119c7 0x2402672c3ed09d2 0x23da673c8f90ba2)) (q (w 0x339e67385c70b8a 0x29ae31f85a714d5 0x27fa674c00d0271 0xc044584ceb89e6) (w 0x33be18088b699db 0x2c641ae83ed0995 0x33ce24689ca99e3 0x33d61508c9f10f1))) (q (q (w 0x345a1872d052d 0x133c111813899ef 0x329e21d8ca68447 0x232250fca1f14e5) (w 0x29ce47388fd1412 0xe267ccadd00e1 0x33ee31580f70a92 0x17267eca530f35)) (q (w 0x33e6094813319f2 0x167267fc57f19e1 0x1662680c54903f2 0xae2681c54903fe) (w 0xc0c4484d0585aa 0x342620689349a0f 0x227a628cc9f18a1 0x5bc0c34d0b8b62))))) (q (q (q (q (w 0x9e2686c6790a52 0x27ec67b4d0f836a 0x1641d4822299ef 0xd841af8c8b05ea) (w 0x88e21d844913fe 0x2222688c13300e1 0x1812689c8b314ce 0x6bc0d24d1580ee)) (q (w 0x34660078b609a2f 0x340c0394d1b928e 0x347e0068d1a9a3b 0x7d403981c30349) (w 0x14940b78bbc9a43 0x13341d483a705ea 0x33966728cf10996 0x348e14e82a910c1))) (q (q (w 0x8ee2cb823b0b39 0xd7a111c22319c9 0x96c39a4ce58af6 0x349e12d88a09a4b) (w 0x34a64f8814d13bd 0x27c2618cc310359 0x73c14b4d2b817a 0x224c504889a839f)) (q (w 0xad411281f09a5b 0x313450c42258572 0x21b2697c871113e 0x1812513c8df144e) (w 0x332e2cc823f1996 0x11042668c950911 0x34c6153888e992b 0x34ce30786110a51)))) (q (q (q (w 0x34d65028cf902de 0x22ba574cae911b5 0xbf445c4d378602 0x2d265a4888885fb) (w 0xa1a69cc0ab0071 0xc044534d3b894a 0x17444bb87449a7b 0x350622084ca9a7f)) (q (w 0x21ea39ec73d09cd 0x350e31f82d3140e 0x1e6a4c8c9910c5d 0x27643cd4d458b8e) (w 0x1dac4ca49d9932a 0x351e336865e8ed7 0xa3a6a4c58106bd 0x1c468f4d4b83aa))) (q (q (w 0x353e03980751a9b 0x35462cb823b0c09 0x3a6a9c83900ea 0x2cc4f84c819902) (w 0x2d0c582877f022a 0x31bc561823b1072 0x18a42148135030e 0xa8c26584cf0a4a)) (q (w 0x70c68f4b4397a2 0x4d42674d559902 0x355431484ca9aaf 0x20e40d885fd0822) (w 0x2f441a38b431a9e 0x16415181d11916 0x355c1af83ab06c2 0x22825a1c22305ea)))))))) (q (q (q (q (q (q (q (w 0xc9c3504bd18606 0xd7c2bf8b429aab 0xd7c2c0835f0af6 0x3c0e18c809687) (w 0x18bc29b8d3e9903 0x23f447389051192 0xd7a69fc90f1226 0xd7e4ff8b430752)) (q (w 0xb140fd81f7196d 0x34c1ad8bbf00ba 0x10ec678843b08d6 0x2d0e0ac822306be) (w 0x10ec5a183a919e1 0x2a9c6414b4386be 0x119427a8aa7977e 0x5641af8b4307da))) (q (q (w 0x80c166435f8446 0x2d0e3148c8088cb 0x226a160c2c1099d 0x2f9c44f4c818606) (w 0x320e21d8ce497cf 0x3532672c5a71205 0x31bc41c823b1586 0x10ec17a84490c52)) (q (w 0x70c0ee82428477 0x104468f8b4303fa 0x353c6a985fd1aae 0x18a411181590476) (w 0x74417a8c8b0892 0x70e6538c830876 0x70a0fecb6f0ef1 0x764121423b855e)))) (q (q (q (w 0x2d0c007821303ba 0x8ec2fe8d570822 0x11241af815903fa 0x10ec0e882f51916) (w 0x16720e8cc830446 0xbd431481d10582 0x88c0e186490876 0x352411181c317f6)) (q (w 0x317c65b41c38876 0x18aa0e8c1c30446 0x7460e885410386 0x88c60982e90c91) (w 0x4bc02e41fd8386 0x8ee26584cd07ce 0xb060e18cb70445 0xeac31581a103bd))) (q (q (w 0xb1410d81af0b06 0x193a11dc23b03ee 0x8ec16043ab99ce 0x88c0e1815903a2) (w 0x8ec0e18cfe8477 0xb0609782f88477 0x4d40a481d71609 0x332c2a48d4e8293)) (q (w 0x4d4087821d0292 0x7ec63082c503f6 0x304c0fe83e707a2 0xd7c0ac84cb099a) (w 0x8ec0e881c30446 0x70c2c08cf08293 0x275c44e41498292 0x52651881488387))))) (q (q (q (q (w 0x90a0e8c42b1411 0xd645ff41d78392 0x300c29241fd8c92 0xbe629889048477) (w 0x70e32785d10385 0x29aa1afc4e90291 0x15dc1b14a31931e 0xf401c84888aef)) (q (w 0x198430984109587 0x146c56046138bd6 0x264466646618cbe 0xbf25a1cc991323) (w 0xb6c4454bff8602 0xfb42bf836285b7 0x337c637835f0292 0x13bc02e82f517a6))) (q (q (w 0x300e0a483ed06be 0x35425a1cb4318b5 0x5bc2958b430f7e 0x300c09c8cc500f2) (w 0x2f4c58784d5068e 0x541b183a91916 0x111c27782f509a6 0x5241f6835f06c2)) (q (w 0x19bc33180108f7f 0x4d466f8c6f0c26 0x17417a84d317a6 0x111c58787bf09de) (w 0x5241f6835f06c2 0x2644627461382b2 0x14ac33786639932 0x1984309813902de)))) (q (q (q (w 0xd1c26984ef0f7e 0xbd458784d502b2 0x541b183a91916 0x5241f68361088e) (w 0xfb41b1858106be 0x524276835f0292 0xea433c852a86bf 0x15d42748c8b06c6)) (q (w 0x134c0ab813902de 0x88c00a8447066a 0xd7c0a483ed1806 0x134a0abc14909da) (w 0x88e2238011026a 0x134c09a8c9d128d 0xd8611189ff0876 0x2f8427483470cc5))) (q (q (w 0x2d640a484d506c2 0x34242fc85631742 0xd7c0ab8aa50cca 0x3194670436182b2) (w 0x13cc6758363088e 0x55c5528ba106c2 0xfb426a8159068e 0x15da0abc35f0292)) (q (w 0x55c0a483ed09d2 0xe14111414986be 0x4dc0fb81f3007a 0x420abc44109a6) (w 0x13a42334159879a 0x4450887c283e7 0xe16028848a86c3 0x2aca1d4c4eb19a5)))))) (q (q (q (q (q (w 0x178c5b9456398f2 0xbec2e0897e8aef 0x19862158a7a8c27 0x149a331c00d1609) (w 0xea21d6c529075a 0x1efe09b810f16aa 0x132c09783c700b9 0x25fe22387c3899a)) (q (w 0x11ba4c8c37b0689 0x4d40074ab389ea 0x3a582c2cd0486 0x239a5a1c3130622) (w 0x28125b9c8c906de 0x2f444884bd389ea 0x148c2578d0c97a3 0x339c3284be18cf2))) (q (q (w 0x2f865f084ce9807 0x318621d84e91a75 0xe5c1cc83db082d 0xb5412a82b287b7) (w 0x19440f48a5098f3 0x294637987a10566 0xf6e345872107b5 0x2aca641c12d0999)) (q (w 0x2942559c43b01a6 0x1212645c68f05aa 0x155a1d1c48b0746 0x3ac01c45398a72) (w 0x110424a84829933 0x138c270869e8907 0x329e03c89da993b 0x22a265bc79b10f5)))) (q (q (q (w 0x32c5c14cc58f36 0xffc0b685189997 0x2ee62748bb8999b 0x5bc669c151030d) (w 0x33ae2768a2299bf 0x53e271814f0c7d 0x33fe28b89230d02 0x7ca012c08b0049)) (q (w 0x20a0f9c43b0942 0xf2c1f7408385c2 0x342667f851885c3 0x2a642ab803307fe) (w 0x263c4c0864d02da 0x1e244a2832712e6 0x1d2c2dd878112f6 0x156a686c52f0f06))) (q (q (w 0xfba69dc0350066 0x1726a4c3cb09d6 0x151c3c64d4d83f6 0x263c2dd80248f1b) (w 0xb140978d4c9aa3 0x2c726a6cbbf058e 0x1c3244b1d89c6 0x2e0c67c8c629ab3)) (q (w 0x318e50282b11996 0x2642665cab300b9 0x30524c8c54707a6 0xc443314c1589ea) (w 0x6e41474cf98626 0x155a6aeca991ab7 0x926afc5d706e6 0x9644994025860a))))) (q (q (q (q (w 0x35862a487f69267 0x166a6b1c14903e5 0x198c1e885e119b2 0x1d6266cc3130622) (w 0x1d666b087790a8e 0x198c09a8b5517a5 0x1efc3ac85e10bc6 0x87a66cc43b19b2)) (q (w 0x1e2a6b2c1fb036a 0x8e463880390076 0xac408782cb0406 0x359402e83a9025e) (w 0x35923c5cd4d177e 0x13a6b2c2e3049e 0x35220eec78b03ba 0x5240ee878b8846))) (q (q (w 0x6bc4fa876883bb 0x2e0410f894d034e 0x3526153887e9703 0xf7c1cd4d679702) (w 0xa9c4464d69803a 0x7ec49b84d51ace 0x15242bb800e9acf 0x6940e28cf49ad7)) (q (w 0x43c5b78549035e 0x7ec12789371ace 0x184c2cc4d678a5e 0x33fa309c20308ca) (w 0x16f42dd8327069e 0x8bc3bd877f0f0e 0x25ec4b98d3b0c26 0x1d2c4c0898f128a)))) (q (q (q (w 0x18bc3c187890f02 0x4bc31484290882 0x174158810f1826 0x14bc0ee8d670752) (w 0x359e0a4878b0afe 0x135422986211701 0x24dc31787831302 0x3204328462183f6)) (q (w 0x2b7468b85c1038a 0x1884087873b0a92 0xd440fd824f126e 0x18bc3c0897b11fa) (w 0x184a310c8d11182 0x304c097873b0c52 0xea402e82b1021e 0x1e2c6b3862f0c42))) (q (q (w 0x88a309c1490afe 0x151c1e98bad0aee 0x1efc56b800c8aef 0x35946b58b6e8c43) (w 0x24a40878c13026a 0x10ec2bb84e91312 0x265439c46138c26 0x2e06053827e95af)) (q (w 0x267a6b3c995114d 0xd4459e8d091a1a 0x25cc38889810b76 0x25ec19387830e96) (w 0x25142978d3b0f02 0x22a2684cd670f12 0x22ba684cd09132a 0x34243174d67932a))))))) (q (q (q (q (q (q (w 0x34684c1631ace 0x11245c084d307a2 0x87c0fc81f515ae 0x93c10484b7148e) (w 0x59c28c4ad7836a 0x193420185d90576 0x1b340c5818d1532 0x1e2431286f1128a)) (q (w 0x18bc04789df0f06 0x22dc297835113ea 0x215c47e88c911b2 0x425c0c7e1103e) (w 0x151c0fa8bad1a12 0x93c5238ad7043e 0x8241338b81036a 0x291e25b857f0c26))) (q (q (w 0x2b5e56180ed0909 0x350a523c9ed148d 0x2f46b44d0989aa 0x1d8434c845b0b7e) (w 0x1a0c56989810e22 0x1e0c3c48431085e 0x27d431789df0352 0x2364446852f06a2)) (q (w 0x1f8440f88fd1192 0x1a644f68d088d33 0x15fc30384d5148e 0x1d8610486130b0a) (w 0xde01b803b03bd 0x112426680a704f9 0x2a6469b49ed836a 0x345c2e081b90ca2)))) (q (q (q (w 0xdc2a481f915ba 0x6d4158824f13da 0x1e044bd8789128a 0x7e410f40378c5e) (w 0x93c1798b6f035e 0x20041214a478562 0x7d4179821f03b2 0x28f40998ce91782)) (q (w 0x291c22484cd1252 0x184c01b824f00ae 0x324c5ed40378ec2 0x13a44c482b11a6a) (w 0x165a0fac43b00b6 0x151c1e983451472 0x184c0fa8036843f 0x11046418738806f))) (q (q (w 0x33fc0d688ab0312 0x3434353899f0da2 0x16ec1938461041e 0x20cc45783510a5e) (w 0x229c45487bd0ff6 0x1e0c4c78981096e 0x1e044bd8789128a 0x178c68147618282)) (q (w 0x8bc00d86a69003 0x6540f88d030dbe 0xadc15a85c1044e 0xb4c2de879b0b76) (w 0x13345ba811b0602 0x16142208d411252 0x1e044bd87830de2 0x6560a083a90562))))) (q (q (q (q (w 0x1454230820f19fd 0xd4429785bb064e 0x8bc00d878703e3 0x1dfc39d802d0ed2) (w 0x25143c1898f1302 0x6e3c0897b0f12 0xb625a80cd04f9 0x15fc68181810476)) (q (w 0x8be2a48bad0362 0x14a439dc1850969 0x8bc30786110a46 0x1742bf81950036) (w 0xea415881490f16 0x6562248c828037 0x17415887610036 0x5242bf878b0752))) (q (q (w 0x151c617401b84ce 0x34a4353422f802e 0x1e1e400800e8ec3 0x6a400c549175a) (w 0x1aaa00dc0370c26 0x1a7c6868163133e 0x16f42dd83271002 0x1fec41988af0e72)) (q (w 0x251425b88a90f7a 0x1ce63c0897b0f12 0x1ed43fa81f11101 0x221443e887f1056) (w 0x34da0f8c98f1302 0x95434b8c8b0a5e 0x1334214844103e2 0x2dbc2a488010252)))) (q (q (q (w 0x1e244a287830e72 0x6540a0878112f6 0x5243c583a900ba 0x16f434f41f1845e) (w 0x15fc00d81f08e73 0x6e3178613006e 0x132c1e585ff1705 0x7c621d84f517a6)) (q (w 0x1741f181410ec9 0x181c25b878b1702 0x83c42b87e10b0a 0x232447e852f13ea) (w 0x51457f476591b2 0x176415d82b30d4a 0x62c0c68a990c9a 0x51631284310d9a))) (q (q (w 0x2b4c1f1875f0b7d 0x9540d486990d2e 0x1e04107876504ce 0x22dc29789f50c5e) (w 0x207c47e88c911b2 0x181c0f8801b0fc2 0x52430985850afe 0x1104016401b806e)) (q (w 0x604094823b099a 0xb62bf81b11002 0x234c1a8861f08b5 0xde4c085a71186) (w 0x116a0c0c2e31a1d 0x221c4b1835104e6 0x169c31f88c311a6 0x9ce3a58981131e)))))) (q (q (q (q (q (w 0x21fc4158d0d0cd5 0x1e044bd8885110e 0x1c7c00e83f288b7 0xaa434083f38d36) (w 0x230c469835109c6 0x169c2dd884b0faa 0x9cc388845b0c27 0x116e31787830f12)) (q (w 0x8244c584b70302 0x1c7e1148ccc8d37 0x25ec3f988410cd6 0x1e243c08473128a) (w 0x23f4482862f1a7e 0x12dc34d881f10ae 0x1d965768d288d37 0x8a40c58b4d107a))) (q (q (w 0x6b413082b29473 0x258c36c86cf0416 0x1a7c3518d0d064e 0x1f5447b88c31162) (w 0x1bc42d3863d1096 0x1e044bd8789128a 0x138c3c1874b0b76 0x291e2d388d28c7b)) (q (w 0x262c3c18a310c7a 0x12dc317863d84ce 0x181c25b845b0412 0xc3222dc2091316) (w 0x62c1ff8b4d0eca 0x2104335830d8452 0x25144bd85a90fe6 0xd4431787890f02)))) (q (q (q (w 0x232446c88b713ea 0x207c42b88fd120a 0x82434d845b0fc2 0xda22dc98b0c0e) (w 0x230c16789f5034e 0xde4c785a70c7e 0x23843b984410f85 0x267c0d68cff0312)) (q (w 0x83c3518d0d0d9e 0x23dc461832713ea 0x12dc42588130faa 0x1e244a2898f1302) (w 0xea4087878112f6 0x138c2d387830b76 0x291c1338783006e 0x221c2de8612806f))) (q (q (w 0xdc139c2730b4e 0xde3c187890e22 0xd442d485ab1471 0x1fcc420866b13ea) (w 0x23f448288c911b2 0x25ec3f0881f10ae 0x1e243c08037128a 0x262c2bf86070c5e)) (q (w 0x83c31e40378036 0x291c4c588c313ea 0x1e2438882730b4e 0x9ce4c586070f06) (w 0xd442d485ab0619 0x1fcc420866b13ea 0x241446488d9116e 0x1f8440f885711fa))))) (q (q (q (q (w 0x1e04139894512f6 0x116c01b862f0f12 0x6c4c5857f096e 0x9ce1538886806f) (w 0x23841b78a151375 0x13a40218467091a 0x1e244a2843b18c2 0x6d42d388c311ee)) (q (w 0x116e2d38272861b 0x15fc1af824f061a 0x2e0c0688930861b 0xc3422d84f50b4e) (w 0xdc00d862f06be 0xc242d581ee806f 0x1b541de81910382 0x5b435786db0e2e))) (q (q (w 0x8a41ff883d06d2 0x25ec3f988410cd6 0x1e243c0875d128a 0x232464d862f0f06) (w 0x207c42b88fd120a 0x262c2bf84b7006e 0xfec1e0401b8036 0x96433d83690d62)) (q (w 0x1a7c56987150d2e 0xd4429780830352 0xb40ca8778806f 0x2d52016c78b00ba) (w 0x184409a852902e6 0x1de456e88010c1e 0x5b62bb84d5021e 0x1c9439385bb141d)))) (q (q (q (w 0x8240b68a070f2e 0x14bc429881b0fba 0x15fc463835111f6 0x34cc2cc416d9116) (w 0x1194101880102e6 0x43c09786290ef2 0x1e2c1d4805d1826 0x19420c8c5770292)) (q (w 0x5b40c841958452 0x6c46b890f03ba 0x6b44e1879a82db 0x62456e86d10b82) (w 0x22c3bc85bb0d4e 0x1f742c782b113da 0x231c46b835110a6 0x82413388b50afe))) (q (q (w 0xb5c0b3814483bb 0x63454c864d0806 0x516366842f0316 0x1b8c27182611861) (w 0x16ec4b1814508a6 0x1c9439387570dde 0x12dc0ee87970f22 0x14bc429881b0fba)) (q (w 0x231c46b835111f6 0x82413388b50afe 0x51600d816d121e 0x8bc0a483a90059) (w 0x6c0b68145005b 0x59c56f8124828b 0x2b4c37186f3044a 0x12dc01b81a90e46)))))))))) (q (q (q (w 0xd442c2852f1036 0x1b64361825505aa 0x214c04187dd0d3e 0x1bac2278274806f) (w 0x154c3a487510d2e 0x14bc31f84e1006e 0x22d412a82d506a2 0x138c05f8a44806f)) (q (w 0x10bc0d486830d46 0x1b8c2dd89630862 0xdc3cb87250e4e 0x214c45a82550a5e) (w 0x222c2de87dd1036 0x231c46b816d028a 0x6c48788fb0afe 0x7d46b28c14806f))) (q (q (w 0xf2c6654145806e 0x13d415884cb19e2 0xdc21d857f028a 0x222c66c8c9e828b) (w 0x4b4400877882db 0x132c1e5805d0252 0x7d427a8bd30562 0xdc21d814502da)) (q (w 0x6c4878ce50036 0xde2de8d508037 0x35340a2c1490f15 0x1e044bd865305f6) (w 0xb6c01b0c5e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,139101912670389),(4,140204713058494),(5,1720444882751512638),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,5152356036069617315556859533320287),(14,17716936713),(18,517250301749771223843806740208948506312708),(19,17114800344),(20,17114800341),(21,26038435849),(22,41210956511949118586340241180781281400),(27,69288585455819106010242491477825470468),(28,106663500767378),(29,106663836401810),(30,109414427410578),(31,136904701427875),(33,13423018121),(38,15089778950057228369924),(39,112162736873636),(40,126457461932231),(41,115465033918152339079446559),(42,14094825751615399141452),(46,13691617436),(52,14942214005766452543494),(53,1720444884228071483),(54,64987548177061670326337688),(55,210015244574767),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,16107577515),(63,14315182349739825954820),(65,1711436583582212125),(68,954862637811957911),(69,208915598581789),(70,1035952722691031239),(71,544986138285875268),(77,1540282755445907475),(79,846835010684043062270151082008),(82,65289927178883674611581077),(84,954879131627323544),(86,12618144960200965808201),(91,210015244501023),(96,10182836931263069331474),(97,10182981046451145187346),(106,810733705035440277),(107,954848893111279762),(108,954862087519273109),(111,12618144951404268347417),(115,544986138151632973),(116,873787398823288983),(125,819742003801809042),(126,963857191877664914),(127,963870386419851410),(130,17181909223),(131,8117526774614708134039),(135,120960977428627),(162,1085496718450712781),(164,15638159557),(167,14021056788617881100317),(171,66196621633689181108936875),(172,986399931912011934),(173,623994323318929827629253476524),(182,2832537686050201956895326294430769683155116153),(191,1148549312122773662),(192,12550840493),(195,88521290514584),(200,614091105937199571523482255480),(202,1720444884026253351),(214,1315079681447600162),(219,98967590576290),(222,2089303614319446410256819423412228),(224,1324087980348203042),(225,14094366414690983927902),(229,1071984270166769839),(231,855784546259722390),(232,12618036868861838139465),(235,8781505963632073498794),(238,284372414522038801326994598760569650936265464425152610),(247,1342104577746755623),(248,1058466323251101868),(249,120410819076292),(250,72846451650955175261585581),(254,76472675617392763115888796),(255,1058459173606678686),(261,1342130966160039973),(262,163833876693035),(265,12080996517),(266,102266259726501),(271,886436100600854404263544938594),(273,8080601756871784095918),(274,6369414459848786694579663816376346),(280,1540300897656692758),(285,1085495618066645152),(286,113262516822174),(287,131405465313438),(292,4686036005154961473596),(296,1080991465596043400),(303,1878054926387961875),(306,1338782651207984607975840436764676),(313,128654941036650),(320,103366241132692),(323,8117540287063797440665),(325,11437553315291882373142),(337,139102986395829),(343,17114833116),(344,129207382008003),(352,76170407160909068781322395),(356,995399983804268701),(364,1148557009375371445),(365,1116991672023973949),(368,8670960626971994333380),(377,138551150198964),(378,14228742341),(380,138554169589859),(382,1144016572148334655),(399,139650796044470),(400,1040435979809480854),(403,1720571878760570927),(408,128451984265228652957433923),(422,12752183459),(423,1860056470931521615),(430,112163609419970),(431,128108541468869),(432,69521167673662057521463454),(433,116561924391109),(437,4685981949314378358857),(442,12027664488512367419458),(443,12027736546106405347394),(444,12027736550504854511635),(450,8486470663288624054422),(453,963883583378350274),(454,1035941177416278210),(455,1035945575865450695),(456,1035945575865442498),(465,1049456924771819670),(468,14832853164),(469,14094393464882962882654),(470,1153049612477079712),(473,1540292101295194191),(478,7343049350197241128486661276581930),(487,7637866384454172639403),(493,54500619650197871383622213826284421126),(494,7018411948854286449054533474811925),(505,118486831890790957193920536),(506,127554355789863),(510,4605276765550311644441555680910001317462802438),(514,1148531167496462499),(521,1153054011731804241),(522,1513254010252525640),(523,1513271052884099148),(531,69823399128553068216696982),(538,1540282755446284355),(549,981902380739748003),(560,66527030706212),(562,1058450378587398298),(577,986406529384628374),(579,968389381894627481),(583,968391031967572169),(589,140754200223945),(610,4685936919366223913033),(626,230284051237417362433687814148),(642,963876985167347858),(643,139103053717676),(652,235235811468354868127023104006),(668,1612349146650951747),(670,1896074272699867186),(689,1058470169864003759),(699,1085496717510992059),(710,1071984270166999203),(713,8634062628077853696147),(731,7870515798429806254981881165643780),(745,117572721930475793989894150),(766,1144046262788374758),(767,112161730027669),(773,120410953269398),(781,8670992152169519866010),(782,9445881516150992011439),(783,103366241058837),(784,542281213413427155603989627027),(787,235302065684530),(803,140754468692156),(810,1720444884026581023),(816,12618036865013413126166),(817,1117005968963780728),(821,1720444883825385534),(824,140200283398294),(829,14351864145614343290884),(830,117570471166459236979884036),(831,14499438098204019703812),(832,14499483139698522718212),(833,14647012050793696116740),(834,12752183319),(835,14942159955973048942596),(836,14794631044877875544068),(837,15089787958356128956422),(838,544986138151632969),(839,3449209),(840,1531274456545771593),(841,187473309876274),(842,3547457),(843,227055728476210),(844,343042845461550853898533090916709847236652),(846,3252489),(847,14315015698961427202052),(848,1582216129875072045039775274549252),(849,14610163604140780027908),(850,14794640053176776130566),(851,14942204997467551956996),(852,1148547113099509926),(853,14351918195407746891782),(854,139103053766828),(855,14610172612439680614406),(856,124825206806384765433315395),(857,126034132625999394608021571),(858,120411020501140),(860,3219733),(861,3252501),(863,3252503),(864,1582161660512826952449269436645382),(865,3186971),(866,3219739),(869,118209782268057),(871,3252517),(874,3252519),(876,3186987),(880,233103042428978),(881,231453774987314),(883,3416373),(884,3449141),(886,3449143),(887,3383611),(888,3416379),(891,3137851),(892,140200283398310),(893,1720475674110582894),(894,1053968770736341154),(895,3383643),(896,3514711),(897,3514715),(898,3416411),(900,3252551),(904,3481929),(905,3514697),(906,3187019),(907,3219787),(911,235235811468323352276084326406),(914,3449189),(915,3449173),(917,1932090974889607188),(918,113261375971486),(920,3449175),(922,229254751731762),(923,981897980142665818),(924,14315236392935354400772),(925,74961407666921880690106525),(926,14315231898685737107484),(927,8855473099851636269140),(929,927837191354384408),(930,13208364209366475923529),(931,1720444883556819023),(933,3416421),(934,1148520721598955670),(935,117110606307475),(937,3615976216347537907748),(939,3449191),(940,74962182524752416084213880),(942,3416427),(944,8214675496661132858875078716293124),(947,3187055),(948,900826588974825544),(949,572025878461775931),(951,3137905),(952,3481969),(953,1053948976305422442),(954,1860040527677186103),(955,1144020968852832382),(956,1116999371088609400),(957,1135013769598091388),(958,873798394140835894),(959,954869784503271508),(962,15168397507),(963,1085496716638314654),(966,8670956118423893475523),(967,8781690634858308944030),(969,65289890285396626838331528),(970,136351657132152),(972,1715922041267961876),(973,210015244632123),(974,118210252169363),(979,15168348307),(980,1080993118420090992),(982,1116993324109987942),(983,1071984270166769859),(984,15772328131),(985,1148536114761744543),(987,208915598630941),(989,11584834534455803985939),(991,120409275457683),(993,8117553796212405526700),(995,15772303523),(996,186931338715141),(997,1085498367583994039),(999,14093884491596361850967),(1001,38387010757986372278476850),(1003,16108044413),(1005,117658147291287),(1007,118210252169375),(1009,1720477324451766366),(1011,9408713264989821378611),(1013,1035941175671111782),(1014,139653681234045),(1015,210015244501051),(1017,1612358492768493606),(1019,1071985919098577059),(1020,1076484567500882083),(1022,128655075287094),(1024,1085496717510729886),(1026,1540282755714834454),(1028,3858156880637391879129872562009310750438457350),(1030,66527366365234),(1032,1531273906789957709),(1034,210563054059570),(1036,228706942173243),(1038,1878054926186668085),(1040,15121510078609214046209153087049875460),(1042,140754200207513),(1044,856726446942737800508585238610),(1046,8560262141533687939208),(1048,100065961246871),(1050,102266125508775),(1052,129206173786275),(1054,14462675234789779685392),(1056,1612358492768493638),(1058,21103076649220553042591711637287256068),(1060,569483248557709473859642834972),(1062,2089303612203088261587729672962052),(1064,1032561981787847661557481783300),(1066,972895731106373791),(1068,17114800366),(1070,8560329705972787765414),(1162,12215287929),(1163,117110136406169),(1164,12148039828),(1165,7969952822025031950483),(1166,7969961829224420925593),(1167,1044962122311188643),(1168,3121493),(1169,14462598659850004201478),(1170,1582191371073917402547305542893572),(1171,127008023134409),(1172,1058466873409683663),(1173,12433456811741953523718),(1174,3375225),(1175,623994323983120708371173310585),(1176,128653061988458),(1177,115708633757849305178942117682473441738756),(1178,128656686538949),(1179,129207314702506),(1180,3615971712746970824724),(1181,15772475602),(1182,3800452668132514504777),(1183,3481957),(1184,70125667485961969869537416),(1185,140203705983135),(1186,3481959),(1187,1135020367473262716),(1188,140204713058511),(1189,33249260510082084213694514),(1190,986391685037899923),(1191,140204444623083),(1192,131404995747998),(1193,1085495069048692899),(1194,1071985917487964323),(1195,8855513644349823500479),(1196,136903627808918),(1197,140754468577483),(1198,272377942098592433878585532469),(1199,17181909145),(1200,17114800281),(1201,1603335349118509092),(1202,3383655),(1203,136905372795096),(1204,136905372786904),(1205,186923084324869),(1206,4685981958111276711986),(1207,3137879),(1208,108211478892380371997573199),(1209,23891599365),(1210,13208364209366475857993),(1211,3088743),(1212,544996034964373574),(1213,3383679),(1214,3137913),(1215,990912327632511148),(1216,3416405),(1217,29621818896386251586568212),(1218,3615944689499939045396),(1219,16980582616),(1220,14698586266),(1221,15705358435),(1222,140754200223957),(1223,3416445),(1224,71032472544653130893656259),(1225,8117540287063797637315),(1226,208915598639163),(1227,116556353429509),(1228,1139515171880214682),(1229,1720444884227965007),(1230,1153061708111470767),(1231,210015244378174),(1232,16711876809),(1233,8117540287063797637321),(1234,1040450275608436886),(1235,1720444884228038718),(1236,13208364211565834723401),(1237,17181909207),(1238,15503646870),(1239,3137657),(1240,69827109437502),(1241,8892389116449197318345),(1242,140754603008207),(1243,1071984270166999223),(1244,1612358493171146790),(1245,196819494158374),(1246,196819964190790),(1247,1612358493171146822),(1248,140754603040975),(1250,1720444883556876367),(1251,12766061180315008385050),(1252,23892639749),(1253,120411020517526),(1254,94905288805022433649508378),(1255,2941285),(1256,16712007833),(1257,3383639),(1258,1724930340168548422),(1259,210015244501047),(1260,572025879535517755),(1261,8634067138824441004186),(1262,210015244632119),(1263,544986138151632964),(1264,15704498181),(1265,127005875265686),(1266,972895730905194646),(1267,2695289),(1268,3448953),(1269,69827109306430),(1271,12282257558),(1272,544982289659494420),(1273,1044931331824574600),(1274,544989436686442532),(1275,118761685950662),(1276,1153054009248186521),(1277,12752183471),(1278,1477227412391010374),(1279,121510263562434),(1280,70126220951341722899071142),(1281,1044962119425327240),(1282,120960977641626),(1283,208915598639157),(1284,12618036868861838114889),(1285,12544200349122673680409),(1286,1531274456680013844),(1288,113261375897751),(1289,752167665607172194),(1290,96768030212135),(1291,131953475952692),(1292,12617964804669589348377),(1293,17181909233),(1294,140204713058524),(1295,102266796671027),(1296,12148047893),(1297,16980517084),(1298,118210252169369),(1299,846820508001719015980996902967),(1300,195726291542114),(1301,14020606458894264172636),(1302,8781690634857772146851),(1303,17181958255),(1305,8080624266071344644251),(1306,129208120205527),(1307,140754602746007),(1309,1531274456680013892),(1310,102265051635863),(1311,1085495067505197167),(1312,140754200363223),(1313,544983389372465174),(1315,128657088553044),(1316,131953878605882),(1317,1544788553761251383),(1318,128658297348243),(1319,1414164371814653978),(1320,1039940665730122102937559195698),(1321,3137895),(1322,140754602614943),(1323,69827109437534),(1324,8818602137952919707802),(1325,128658297208979),(1326,8080619771269689360530),(1327,572023680713678942),(1328,210564866080828),(1329,1153061708514156719),(1330,140754200363221),(1331,1711436584052023349),(1332,17181909205),(1333,1711496513744511068),(1334,1053963822665654466),(1335,5152326321277028183824545457356882),(1336,314470019238996674107950121033),(1337,846827157684301983855143534674),(1338,14094150240809358442548),(1339,115465033918148490453106719),(1340,136903627784390),(1341,12618036865013211799574),(1342,10182981060195308970002),(1343,38387564200847579160395849),(1344,1612398076529303655),(1345,1612349146651091017),(1346,31133455808773400576704534),(1347,954862637811957906),(1348,112712626946228),(1349,1044962119291003016),(1350,16980353196),(1351,4685968447310783823923),(1352,1720444882482872351),(1353,4464575988282216226838),(1354,11585127268431583174682),(1355,15503704247),(1356,196819964190758),(1357,981901272838471763),(1358,131955623436372),(1359,15168397527),(1360,1058450378654703779),(1361,7969961800634299801750),(1362,140203505017022),(1363,7527127368819182772372),(1364,8560262142083443753113),(1365,7822104082230603603991),(1366,855787295844130979),(1367,972895731106373785),(1368,128657088454740),(1369,8080633278769701159069),(1370,1540300897656692806),(1371,1071985919434211494),(1372,1071985919098740941),(1373,1139539911093215405),(1374,963886874597425235),(1375,972888031169290388),(1376,120411020517574),(1377,972895730032459922),(1378,8560262142083443769497),(1379,1071985919098839247),(1380,8781690634858913194150),(1381,1135019818724262044),(1382,118211795673241),(1383,102265387180183),(1384,1720444882952609823),(1385,14351949740946371952644),(1386,140754468692181),(1387,7969961829224152318105),(1388,1896069325031907378),(1389,1540282755446382614),(1390,130857655705763),(1392,120960977616923),(1393,136355146301539),(1394,69823399079013472785457310),(1395,196825936937063),(1396,1144031967324389459),(1397,1715922041402204228),(1399,1603338097897578532),(1400,1477227411921223688),(1401,9372026982009962094644),(1402,8855473082259450224692),(1403,4685936913318104653894),(1404,140754603090127),(1405,197368914526258),(1406,1144027566728003710),(1408,9408767324130752495668),(1409,1540282755445858323),(1410,4827755765672994872631162500858019),(1411,38388006868658304236109877),(1412,927840490963058740),(1413,98966449619093),(1414,8781690634857772146863),(1415,128106796474565),(1416,231454110531634),(1417,26297162202974379978555414),(1418,15532581896262674595862),(1419,1531274456948449348),(1420,13624737989),(1421,8117540287063797620936),(1422,1711436583582261277),(1423,15237506057474258165830),(1424,72544220132995625156960456),(1425,12433447803443052937220),(1426,1720444884228071486),(1427,188022327492615),(1428,990912328639176863),(1429,120960709206164),(1430,1720444884227678255),(1431,140203705950367),(1432,202317723713553),(1433,117661368910023),(1434,3615944689499939160084),(1435,83419239239165634297397269),(1436,12765570287955625025562),(1437,1720444884026613839),(1438,180333329285137),(1439,851282594758877330),(1440,8892389116999288766630),(1441,927846539149631651),(1442,1121523313090527368),(1443,8892402627796627087535),(1444,1080992565509988404),(1445,990910129817403588),(1447,229253677752355),(1448,231452701007907),(1449,17181941973),(1450,104466155413658),(1451,574473699433001613256558190728),(1452,140203236245679),(1453,64685132308770366667554967),(1454,117110606307481),(1455,209463542431794),(1456,1080970574069645437),(1457,1724175665335251888982071854546948),(1458,1720444882751512631),(1459,1121524415085543584),(1460,131954080358574),(1461,1751954682080706564),(1462,16980582615),(1464,1878051627853299762),(1465,9298122893429356421191),(1466,8670956118424228823199),(1467,17114833134),(1468,14093884491595019575358),(1469,66527030820914),(1470,103366957998188231062380569),(1471,68727597662268),(1473,990912328840544404),(1474,208922041884797),(1475,7748194932568920649095976520384518),(1476,16711999704),(1477,17114734830),(1478,1148547110146531482),(1479,1144045709810909342),(1480,13208364209366475989071),(1481,1058450378587496602),(1482,1531292598890307604),(1483,1711436583985127484),(1484,1531274456545771587),(1485,1139513522209980564),(1486,140203705983159),(1487,120410953146521),(1488,140203907686590),(1489,131954214576300),(1490,8855477587511365369992),(1491,1540278907021344790),(1492,981897982089142466),(1493,16712081640),(1495,31133455808773400778031126),(1496,1720444884026613847),(1497,963870936712544402),(1498,1153060607660613813),(1499,927841590474686518),(1500,1153054010456580297),(1501,17181941947),(1502,70428046546350011233812638),(1503,112162871140533),(1505,927843789497942074),(1506,954870333856481429),(1507,8670987639222433054882),(1508,1860056472676450383),(1509,8080633286467893411994),(1510,4685914397519326462002),(1511,124808261599429),(1512,1144050657008746559),(1514,210563859537958),(1515,33249260510085932840034377),(1516,14832804012),(1517,8117526774615245340820),(1518,140200350539951),(1519,121508518387863),(1520,42208100647482002337921998085036777628),(1521,8818530073762952954042),(1522,1135028614817333413),(1523,1144046258962169919),(1524,8818471513222290849942),(1525,117112149319766),(1526,64986477964111987228581942),(1527,968391031027835033),(1528,8781695141206715383966),(1529,9408884439712907468966),(1530,1085494517682479270),(1531,207266465562683),(1532,117659824758870),(1533,16980517051),(1534,130857656017066),(1535,1144016572147818555),(1536,139101912670395),(1537,14094393464882962882622),(1538,17114833109),(1539,12617949347),(1540,131957100560470),(1541,8855473100951147896918),(1542,12215058553),(1543,16711852233),(1544,136903627808966),(1547,104576695492558151838416922),(1548,103366241001625),(1549,1085498367650955439),(1550,1085496718383513775),(1551,77077839584549566758051999),(1552,1148549312122437783),(1553,140200014897318),(1554,959382180894810260),(1555,1040456322922242199),(1556,71939609631219670968418454),(1557,963883581633183830),(1558,8523364145386782736542),(1560,188182603630512922330168164356),(1561,1076489519061254295),(1562,118210789040275),(1563,255045269985485213823152980018),(1564,8781690634858913095846),(1565,104465886994582),(1566,1148531167764930743),(1567,9335020892329000476825),(1568,1860040527677186067),(1569,12544767872495180750916),(1570,140754468380845),(1571,9298194960917522522197),(1572,102815747006615),(1573,66527634685988),(1574,8855473093253559672903),(1575,138555110064248),(1576,16644489396),(1577,1148550410896343248),(1578,1153049612477079749),(1579,131953475846199),(1580,139102986535099),(1581,138555110015096),(1582,138554573144188),(1583,15503868067),(1584,120410818912409),(1585,4827795383986562401716421757714613),(1586,1049456924771819717),(1587,963886880972759098),(1588,1080981572541087827),(1589,139651869827258),(1590,11585118262331840045082),(1591,16913400042),(1592,8117553787416043864223),(1593,1148531167496429731),(1594,990912328102305951),(1595,139650191573113),(1596,11585118262331840045098),(1597,1116994972370288693),(1598,16644489368),(1599,138554572243051),(1600,1035927978377003071),(1602,138552223965370),(1603,8670965130570749173946),(1604,138550679928953),(1606,139654890078334),(1607,136355548995704),(1608,4685954936512707018802),(1609,102265185853589),(1610,66499000725604619693564090),(1611,120410684907682),(1612,873798943896707223),(1613,9298212981914779746415),(1614,117270416607518954876960772),(1615,16644489269),(1616,8080619771269689344151),(1617,9298212968723794641054),(1618,72543150109230114912059504),(1619,8634067138824306417818),(1620,963857192078999703),(1621,963883583378350277),(1622,64987622063118257149460638),(1623,1117024657372807275),(1624,1135043461646319723),(1625,1135043461647253624),(1626,990912328639250629),(1627,14094150240809358573620),(1628,7822243745501602414744),(1629,6937178365188859002608141187301398),(1630,777501304935034428973220593690),(1631,8855473085557985108026),(1632,9187446938089251324059),(1633,1616862092395864126),(1634,14094267337698205089876),(1635,1058461374173405330),(1636,7748506314299954946196),(1639,140754602680495),(1640,1135024768069632083),(1641,88521290506392),(1642,114857103286218826661691484),(1643,113262516879511),(1645,628946084324752197003370913966),(1646,77380661281220939132428446),(1647,10805797016),(1648,74962256307222364193259588),(1649,131957100544084),(1650,136355146342520),(1651,1080992568865448047),(1652,7600896323567142273179),(1653,16980517083),(1654,1053944575909773375),(1655,1135009369202589759),(1656,986403780538441922),(1657,120410953392278),(1658,136351657132153),(1659,113262449844382),(1660,9150512907099087233144),(1661,8670938104025115451543),(1662,197370860912699),(1663,284380816885161230529223018130002265104325994352787460),(1664,129206173671587),(1665,1071985917756203166),(1666,94905288791508336031121434),(1667,837769594772381754),(1669,131953610170422),(1671,12617949357),(1672,986394981894971547),(1673,114856808138313647308800092),(1674,9372026984762097385631),(1675,1017908634951401635),(1676,72543150109230114643525757),(1677,76171182000725206135718034),(1678,71939757164633266995839122),(1679,9298239990322901139614),(1680,71032730704475327319802002),(1681,100065759666229),(1682,1878054926186668087),(1683,1116992771199557683),(1684,544982289659494429),(1685,4464494916890578559001),(1686,846820507485345285507434299446),(1687,6937178365188342412731275467743314),(1688,139650057355385),(1690,4888642616726563247250501851955359),(1691,1035930177400258623),(1692,106663500800151),(1693,196819494387719),(1694,900822188578897983),(1695,628949711434247930617704022140),(1696,120960977658058),(1697,1711470125062791260),(1698,1720444884228038715),(1699,17114800318),(1700,116560313131092),(1701,127006345191599),(1703,1135039060513144978),(1704,567612092054070116435906490201740087967748),(1705,5152326321579259692772503294795922),(1706,4259929638372363518329334689455885696635027460),(1707,990912328102273183),(1708,139102986535093),(1709,12752183335),(1710,1612393132485099623),(1711,13208440770560141221967),(1712,130857655820451),(1713,128107803222217),(1714,1085496715363393709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462489,get4 s2462489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc45389af0fdd 0xb5e0b6801b045f 0x20cc3178d510f05 0xc2645487bd0ff6) (w 0x193c32985d90fde 0x26bc104852f098a 0x16f44228308861b 0x1c444a28b3d1a76)) (q (w 0x18bc01087890b76 0xc26297835113ea 0x176418487ef1151 0x14bc262864f0ca6) (w 0xc3402e8141135e 0x5b400d857f028a 0x34dc32942d785ae 0xb5c317878112f6))) (q (q (w 0x194a16bc16d0036 0x18bc3c0897b19de 0x5b600d816d05ae 0x20dc3ff87c1006d) (w 0x9bc22b42d79176 0x1a7c56986970613 0x3542186c0830352 0xd444fa8b3d041e)) (q (w 0x35243a589730a5e 0x271432982d71a76 0x1c444a2897b064e 0x18bc3c187890f02) (w 0x1d8216bc52f0afe 0x16fc3af876315a6 0x6ac0d4869907c6 0x2364446835113ea)))) (q (q (q (w 0x1f8440f88571192 0x15fc303852f05ae 0xfdc4fe41ab8b0a 0x1a7c3b385db0802) (w 0x193c329822d0b76 0x1c444bd85bd0106 0x1e0c3c48781131e 0x234447e88850c5e)) (q (w 0x6ac42387d11182 0x6c2bf860702da 0x35940c8416d8b0a 0xbec3df87588323) (w 0x263c0ee802c8357 0x64445a88190a5e 0xda4359402d921e 0xf0439a82590d06))) (q (q (w 0x1a7c351871515a6 0x16ec2de80830352 0x14bc3a5898f12c6 0x1fbc45a419186a2) (w 0x193c32985c10356 0xb444581910f3e 0x243c46b852f098a 0x206c42988fb118e)) (q (w 0x15fc25b816d0fba 0x2aca016c5850036 0x5140b6c05d06be 0x10ec23341919aca) (w 0x6ae153887c8353 0x8bc01681910afe 0x35940b641918036 0x5a408183da82db))))) (q (q (q (q (w 0x220442f836f1526 0x40e2978d3b1056 0x348c10f8d3519ed 0x13a421d8929028a) (w 0xdbc1cc41dd85f6 0x2060438081107e 0x14bc4e281dd0205 0x193c329822d0c0e)) (q (w 0x2214154886c8207 0x1c444a2810303bb 0x1234252862f0f12 0x40e274835f0352) (w 0x87e274843b1695 0x5140b689af0205 0x40e0c8802d0036 0x13a46a08b19043d))) (q (q (w 0x87e2748c628323 0xd7c10f82a714e9 0xb40a2864f0b82 0x40e4d781030036) (w 0x1294117c2a510e5 0x5b444584e90352 0x40c016814506be 0x273417d829482db)) (q (w 0x6f427288a1028e 0x222c66a862501b6 0x87c504843508f6 0x1d140dc85c10b7a) (w 0x1bc41af85bb1376 0x1e7c3988757131e 0x5b445a87ef0f42 0x5140c888e506de)))) (q (q (q (w 0x1f74016844d096e 0x23ec29784c510a6 0x40c463801b121e 0xdc3c1402d8afe) (w 0x204c3ea88d30c5e 0x27142e885d91096 0xde4d7864f0ca6 0x23da081cc9b14ad)) (q (w 0x40c01b81458b4e 0xb400d857f0322 0x40e2d388c2806f 0x22720b6c5a711c1) (w 0x6f40dc82fb052a 0x21044dd8653086a 0x25ec4e989730102 0x1e043a58711128a))) (q (q (w 0x18bc06d87830f12 0x13140b6836f1526 0x34fc0a2898b0206 0x15fc00d802d006e) (w 0x6e675802d18b6 0x35a016c1ef0779 0x10ac44a40378026 0x132c51984ce8323)) (q (w 0x6f612a86968353 0x1dda0f7c239058d 0x7ec2bb8add129a 0x2bf409a82ca843f) (w 0x87c0fd85e10bc6 0x27a4488421f8752 0x87c45c42958036 0x244c26a8c8d132a)))))) (q (q (q (q (q (w 0xb2c0bb8800843f 0xac43bb82031542 0xaac43b42d7821e 0xb5c00d8c8c8733) (w 0x6c14a8797043e 0xae417f8124843f 0x4130818d0566 0xae418681ac8573)) (q (w 0x18bc3c187811302 0x15fc465835113ea 0x1a7c35186c30d9e 0x216c25b88db0116) (w 0x14bc48888230fca 0x16ec16986f311fe 0xa543cb88b90b7a 0x7c215cc01b1226))) (q (q (w 0x1fb415c814903ea 0x7c600d8913043e 0x14a20facb851225 0x183c30882cd02e6) (w 0x15244008599026a 0xac408787770406 0x7d448985a7120e 0x2e0c068839883eb)) (q (w 0xbcc31f84d50292 0x7c416781f50572 0x244448982950f2e 0x19ea00dcceb0036) (w 0x239a0f8cad31882 0x23620fac8e30b62 0x148a10fc8d50b62 0x353a14ac4eb0842)))) (q (q (q (w 0x6c41d487c3021e 0xa5402742b9836a 0xa5622084950572 0x2efc15cc1b50c3d) (w 0x135427583a9141a 0xac46038d4e85af 0x31ba179cc6f021e 0xb942108be10796)) (q (w 0x7d416b82f3177e 0x1e0c4c0821f052a 0x313c2c186790c5e 0x265443a42958036) (w 0x348466d42d790c6 0x4c2a48d0115ba 0x6d4220899115ae 0x120c56784cc85cb))) (q (q (w 0x11041d68523073e 0x351445b42f3892a 0xbcc0fa42ff9216 0x26542eb84d519fe) (w 0x22cc3f785bd0f36 0x16c42dd8327109e 0x25ec4b98d3b05fe 0x1d2c4c0898f128a)) (q (w 0x14bc3c187890f02 0x313c2c1821f0c5e 0xa5614a801b0cf2 0xbce47c85b111f9) (w 0x28aa14ac01b052a 0x1c7c32742ff8b62 0x171c4df89b90ca2 0x34ec17f890b10ae))))) (q (q (q (q (w 0x1e044c7894512f6 0x14bc25b87830f12 0xa9c42f430d88e6 0x313c186862e87ef) (w 0x223412b8932861b 0x14bc17f873510ae 0x25145068d3b131e 0x8c1a9834b1302)) (q (w 0x18bc04787830f12 0x82418681f50856 0x14bc62784d50752 0x148c1cf8ac08413) (w 0x160c1048679092a 0xa9c44442098036 0x20f2186c5b105ff 0x193c1b8867f060a))) (q (q (w 0x26fc5a782590ca2 0x242c42b888d0b8e 0x25ec2158735061a 0x1e0c3a589730f02) (w 0x18bc3c489451a76 0x87c10481f50a5e 0x82614a801b189e 0x824186c2a71109)) (q (w 0x82600d8c4f052a 0x10ec23383a70a45 0x160c10484a109d2 0x692104c01b0cf2) (w 0x112428242958a92 0x1d04273439f888e 0x297c47e43ff809a 0x100e2d889128803)))) (q (q (q (w 0x82600d8209121a 0x1c17285ff04f5 0x13b42668d410796 0x227a172c441092a) (w 0xa8444e442f8542 0xb9421785a10863 0xaac43842e5973e 0x35041e58d5888b7)) (q (w 0x674543447b89da 0x2b04526833f0a96 0xbd4172847b153e 0x67624a84ed1a82) (w 0x12540f9839d1581 0x2ed4321419d833a 0x6c0ce858285cb 0x1084170419d8412))) (q (q (w 0x11ee2768007073b 0x12bc0668185157d 0x52423d86488907 0x13b4324447b89da) (w 0xf0c1e38390898b 0x12bc27683b107de 0xd7c00384210082 0x11ec10444c5898a)) (q (w 0x33b2272c01b0b06 0x192417386510b42 0x25ec2728ce708b6 0x160c262862f0f02) (w 0x824276819d0036 0x13162768208833b 0x11ec273c5a11205 0x160c0ce89090412))))))) (q (q (q (q (q (q (w 0x954528419d8036 0x224223dc30105a2 0x82227ac79b13ba 0x2b82282c4c50c92) (w 0xc0412a82b50c52 0xe7460088b308f6 0x6c17f447b859e 0x28544dc454b833a)) (q (w 0x86c10e8789128a 0x57c08c45778c5e 0xc342bb82f1030a 0x8240a4839d1802) (w 0x14142628041033a 0x6c2c184af0a96 0x87410d81de8233 0xd9464a88e48a97))) (q (q (w 0x1d5c37189bf0856 0x22d412a879b0f42 0xe740f98c0111ae 0x13b42e3852f0292) (w 0x24244458505095e 0x6c2c1811911f6 0x9ca08cc19d0412 0x464282c2ff0b42)) (q (w 0x139a2bbc01b033a 0x6c2bb89090232 0x15de09b80748233 0x13de27b8c010c89) (w 0x31ea23dc47b1111 0x11ec2e38cb70f36 0x1bc44bd86491802 0x18bc3c187810d1e)))) (q (q (q (w 0x4640a484c5073a 0x6c2c18209033a 0x77608c819d03ba 0x82644485a1110d) (w 0x67400d81dd0a09 0x222c08c822e83bb 0x34c208cc1dd033a 0x67608c891109ca)) (q (w 0x24320eec5a1120d 0x772117c9070b42 0x46400d890d033a 0x4662ef8b8a8037) (w 0x3b41d1419d8036 0x1e320eec49d1586 0x19bc00d439d888e 0x4dc30d894c88f7))) (q (q (w 0x177c32d44c58c52 0x163e276864289cb 0x1ca2dfcc931705 0xe8c1c245d19ac2) (w 0x324c0bb8ba0870b 0x134a2ffca051706 0xe160bc8177070a 0x1972307c31d128d)) (q (w 0x17fa309c5ed0636 0x13a45dc84cb1632 0x17fe00d847b0876 0x2be42f6849506c1) (w 0x197c32d838519ba 0x31b45e1461b8882 0x17b417d81771612 0x46c57c865b1742))))) (q (q (q (q (w 0x31cc3f3461f8de2 0x2be45d08a1f1602 0x10a422384490d2e 0x13543c0861f099a) (w 0x187e3c1898f14d6 0x14a4006873b0271 0x18442f6817718a6 0x135457c865b1742)) (q (w 0x18bc3c1898f14d6 0x67423d85ff0c36 0x43413d463d8036 0x32146298529096a) (w 0x196c57c83d70c22 0x18f426684cf088e 0x262c53584d50c3e 0x18bc3c1898f033a))) (q (q (w 0x17fc00d847b0c36 0x6765178a82821b 0x43447e88c911ce 0x186c3178789128a) (w 0x4362bf801b08f6 0x446158a830ed1 0x17b43f5800f001a 0x13b450e45ff8b82)) (q (w 0x1a5a086c01b021a 0x196a144c55b0512 0x2e8418c8af90bfe 0x4343178789128a) (w 0x15fc00d847b0c36 0x211c0408836821b 0xc6c57c866288f7 0x139467245ff863a)))) (q (q (q (w 0x6c337810d121e 0x1ab462287948c23 0x6c33385ff143a 0x6c5d0810d0c22) (w 0x16fe2df8a04821b 0x28145c181771925 0x186e1f484d28c23 0x33a230fc15505ed)) (q (w 0x24a231ec16f02a2 0x344a32ec43b09d2 0x282c446468f8b62 0xb5c34788d911ce) (w 0x18bc3c18981131e 0xe8c13f83a50222 0x324c208851b0a3e 0x15c26a851d147a))) (q (q (w 0x81410b892909a6 0x166c3148549042a 0x1ec03c85830b2e 0x19741e8801b0bea) (w 0x324c2344205821a 0x13a44c484a1042b 0x10ac3ba42d78876 0x22dc46c88e71146)) (q (w 0x4341028c6e8823 0x11a65de85be840b 0x14760868d630b05 0x19766348d25113d) (w 0x2922347c00d1a31 0x77a34cc63f05a6 0x303467a81dd0362 0x28441d282330636)))))) (q (q (q (q (q (w 0xe141d18ac1047a 0x110463284951322 0x77608685830036 0xe9652485b10cb9) (w 0xe9234dc52f063a 0xac434d868f0636 0x263c297869909aa 0x77431786650f06)) (q (w 0x1474102810d0cca 0x14bc1d241dd8036 0x2b9c56043a58f06 0x1a6e3c48945092a) (w 0x1a6c1d285c11ab9 0x1a6e2e08789128a 0x18ba361c0ef0521 0x160c0ee86590d36))) (q (q (w 0x77600d851d021a 0x31ba28ec5b111f1 0x776086851d03ba 0x3224597831b128d) (w 0xa3c451469b8cca 0x19642ac81b90542 0x23f4297869b0b82 0x6c1028789128a)) (q (w 0x28420eec62f03ba 0xe141d1895117c6 0x6a102c2410882 0x183a1d1c1dd0cb6) (w 0x31ba307c65f0482 0x81432f469b8bea 0xeb40b782d6840b 0xb5e274898918aa)))) (q (q (q (w 0x90461e831d0d1d 0xe9428e43ad8cbe 0x18bc10282d7075a 0x160c0ee83a30d36) (w 0x1e021d1c01b021a 0x183c20843a58822 0x81431787810d36 0xe8c47e852f0cb6)) (q (w 0x6c2c181dd05ae 0x103c5f141dd821a 0x6160c28524840b 0xb5e1d48b750995) (w 0x13321d1c5f5158d 0x1dc30043ad8752 0xd1403a441180f2 0x18021a2c40f081a))) (q (q (w 0x19046874601881a 0x328414846418d5a 0xd3401c468f8b22 0x190c32c86cd8522) (w 0x1b4627682ae8cb3 0x134a0eec1dd0036 0x1e400a83cd0272 0xf3618d86648273)) (q (w 0x197a36dc2ed1a1d 0x1bae265840d12ae 0x1baa38ac40d099d 0x1bae5bb84ed0cd2) (w 0x197c59f871512ad 0x104437584490c8e 0x104633484ed16ee 0x2392375c40d07ad))))) (q (q (q (q (w 0x130c2cb471595b2 0x434627471f8c52 0x2ddc00d473b83ba 0x1a3c31547418e76) (w 0x17dc2fa8663063a 0x133227ccc9f09f2 0x327a347c2b11a22 0x133459481750522)) (q (w 0x222c2fb85f50cc6 0x1d0400d888b09f2 0x1a3a27cc73b03ba 0x13e417287c70c82) (w 0x6c2fb85f50cc6 0xb9639d81dd0e82 0x130e35684c31a01 0x13e64458659193d))) (q (q (w 0x16741d7819f03bd 0x35645b483cb05c2 0x13e40d882790292 0x111c22487790986) (w 0x17dc39d82e50c52 0x1d0408685830036 0x77448484e703ba 0x2f7c269410d821a)) (q (w 0x8144ab41dd8996 0xb960a683fe85c3 0xb8632d82e10cbd 0x7721d7c57d0219) (w 0x11044e5848100a2 0x115a273c4970987 0x356c54242e585ca 0x26041728a3a89f3)))) (q (q (q (w 0x6e417d828e85cb 0x66401d46418cd6 0x2cc0d389828333 0x19661a8827b04f2) (w 0x2882347c6e314a1 0xb5c0d4473b834e 0x16402d83cb09d6 0xa4406d84f88353)) (q (w 0x152c65483ac85af 0xe7c19181c90526 0x28344908698875b 0x332463880b309aa) (w 0x1f1c3158547075a 0x56a1cfc043073e 0x56e2cc8ac7042e 0x31414981d904f9))) (q (q (w 0x17040ad43ad81d6 0xeb43d4868f151e 0xc0416b839f0962 0x2314626865905a6) (w 0x238c48688d518d2 0x292408685810a5e 0x1764495415b875e 0x2a0c53b85bb082e)) (q (w 0x1cbc3aa879f186e 0x2bdc44f865d04b6 0x2314626815b06a2 0x205c42788d518d2) (w 0x29242d888e3121a 0x4342c0852f075e 0x8fc508829282b7 0x197439742d7863a)))))))) (q (q (q (q (q (q (q (w 0x3134438889f1432 0x16c445988e318d2 0x17dc2fa82d7073f 0x351c33689610cb6) (w 0xebc297858102b6 0xebc3eb415b821a 0x12b431b415b82b6 0x16d42d982e4875b)) (q (w 0x10ac1a88a830eaa 0xb942c088c885cb 0x43425b89130b8e 0xebc48588570fc2) (w 0xb941d688c8882f 0x105c336865b0b82 0x215c48588d911ce 0x43425b815b0fc2))) (q (q (w 0xd44465415b875e 0x9041b0441791b6 0xb8432d83851382 0x160426186310cbe) (w 0x4342c084e685c3 0x3c652415b82b6 0x13a4251846686c3 0x130e0a483858876)) (q (w 0x196c4ce85f505ad 0x241a27cc65f05af 0xe3a318cce70b86 0x56a09cc39d0272) (w 0x345a0adc10d0986 0x111c6a781c503f2 0x45a32ec6290892 0x12c4149851f03b6)))) (q (q (q (w 0xc8a0edc0eb12be 0xa4414981330392 0x2ba2347c1dd09a6 0x9543718c69134e) (w 0x1e5c3c8897b142e 0xb9234cca491a86 0x232448988e70b8e 0x1f8442b890b11b2)) (q (w 0x90c17d86990e83 0x3d468f81c90496 0x131c2c885950162 0x76c06c868f07a2) (w 0x18ac29685491a9e 0x139c277865d0272 0x56c1d784b70752 0x3d6086858109aa))) (q (q (w 0x236446482e511cd 0x4e63f088571216 0x24320edc0791a29 0x25ec3cd82438b62) (w 0x4e45248d430f22 0x92e297839e8273 0xe7e48585c71225 0xe7c2d88be70d31)) (q (w 0x3d427381390a5e 0xebc08684b70b02 0xb9207ac4d502b6 0x242c46488e7073e) (w 0x31ba09cc7e110ae 0xe207ac0f5075e 0x1442a4848b186a 0xac422084cb0c56))))) (q (q (q (q (w 0x138c5918054898f 0x30dc3cf85bd07be 0xc0412a881d0d32 0x2314444852f06a2) (w 0x1f6442788d518d2 0x16c452488e3121a 0x131c273c74100ab 0x16040ad83af096e)) (q (w 0x14466044c7821a 0x139c22084cd0996 0x56c1d7810d096e 0x3d61b180f489cf) (w 0x4342c084c70352 0x6a432e83a88353 0xebc63783af098e 0x139c27580f48353))) (q (q (w 0x3d60d4810d0b02 0x31a4462895d1111 0x6a629788b311c6 0x16c40d485c110b1) (w 0x3d4086815b075e 0x19b451782e482b7 0x242c46c88c911ce 0x12dc0ad87e110ae)) (q (w 0x160407a810d075e 0x19b451b415b821a 0x56c22082e08353 0x3d61d7810d01ea) (w 0x10ec2748cb50709 0xb8607a810d02b7 0x2d9c4c4816f08d1 0xb8427481f3074e)))) (q (q (q (w 0xebc179810d01ea 0xb8614c889a81eb 0x163a179c6730759 0x3d408683a78ce6) (w 0x436349845281eb 0x18e21d7c52f06a2 0x54c06b4469893e 0x170420940d7814e)) (q (w 0x14bc1a88a83186e 0x2ecc0cc8a8682a7 0x187a209c449088e 0x35c13e827b036a) (w 0x104e20984c7899a 0x139e3f7881d0f3d 0xfd22c8c0f51755 0x2bec0a943f5834e))) (q (q (w 0x15462a8827482a7 0x227a30fc171030d 0x18e232ec871053e 0x1a4e256868f81ea) (w 0x92a34cc4ad0c71 0x1a4c2c880f513a2 0x1d0607a86348497 0x18e428d84b10825)) (q (w 0x92c3a0866d00aa 0x1474349859101ea 0x125c34740558b22 0x6a453c405580aa) (w 0x6a62208497090a 0x3d4125c66d0c69 0x10ac29781528827 0x2eac34c813882a7)))))) (q (q (q (q (q (w 0x23f407a84b70826 0x26fa209c05511b2 0x244c485839f19fa 0x23f445b80f512ce) (w 0x110453c8365092e 0x15602a84130352 0xa640d4c29f10bd 0x14a466984ce8827)) (q (w 0x164655588cc8a3b 0x22922c7c58f00a9 0x289c44d468f853e 0x1d064c587348d27) (w 0xc043cd86f7149d 0x154339858e8def 0x163e04a822480ab 0x15623a8c42b1019))) (q (q (w 0x9420ddc5cb0376 0x172e1a681c50636 0xf3a19ac3351751 0xab45ff43cf80f6) (w 0x1d7e0ea8ae48eb3 0x123a3b0c43b1795 0x1514516448f8872 0x1d9664382b08ec7)) (q (w 0x34123b3c48d13ed 0x1554318477584aa 0x17462fb85d08c63 0x2a9a3bbc439187d) (w 0x14ec0dd477980b6 0x1e2e1018bfc8377 0x347a3c6ca111851 0x10e465647958022)))) (q (q (q (w 0x1f0e1b98af68f83 0x225a3e8c5151791 0x4dc31047e797da 0x311454686428c43) (w 0x18c23fdc6750fdb 0x10b460b46318c0e 0x20363398b529003 0x197a2dbc5b90b6d)) (q (w 0x109456245ff8bfe 0x3c3bf4823895e 0x20f615288609067 0x34008800f0ed1) (w 0x3400888328ed3 0x211652488b69067 0x21a2423c6731435 0x25bc0e84859854a))) (q (q (w 0x24ae18d89fa90c3 0x199c62286ad1439 0x1f4e12d87d28d5b 0x2682499c6771435) (w 0x16cc20a4957895a 0x14bc3e9495d8c1a 0x25ce68588a28fa7 0x35823c2c5470f09)) (q (w 0x167a4c1c64f0b82 0x8042e8854707a6 0xf4c11145d18bee 0x12ce25989a08447) (w 0x17462e881371719 0x2a1227bc4f70c85 0x264601a80310066 0x14e24d3c3190cbd))))) (q (q (q (q (w 0x2d54103453986e2 0x28443a68bb69387 0x2be44a3474d8e5a 0x134c1e58bbe939b) (w 0x131609b8629098a 0x27ba4eec52f0cb1 0x8d40f249e981e6 0x120402884ca846b)) (q (w 0xc4c3ca49ed8882 0x330c4204a0b8622 0x27ee18889fa941f 0x28562698a6d0999) (w 0xa42396c72d04a1 0x11a250dc293047a 0x32043294a1d8b02 0x169c44341c38386))) (q (q (w 0x7be0f782ca943f 0x23f2510c57d08d1 0x7240f24a2795de 0xe42454a2b849a) (w 0x212c3504a2d807a 0x2232350c7d51026 0x19cc27b4813942e 0x1c40cf828e89ef)) (q (w 0x2d543df83a912fe 0x25fe09a8313059a 0x88e03b80790445 0x4d43df846500e1) (w 0x4e447e4a2f8446 0x28c614c8a168273 0x1e463a8b210a49 0x3145184a3382e6)))) (q (q (q (w 0x1c7c3e38d4f0c42 0x1dc30284b11466 0x4e44bf897300f2 0x28bc11184b7043e) (w 0x1e2c638497f89ee 0x28ce1118135099a 0x25343108bbf01b1 0xea43e381fb1a9e)) (q (w 0x28cc38f84eb09de 0x13dc1118a2f12fe 0x1f5c03c80770c0a 0x13dc25b821f0272) (w 0x134c1e88a0a81b3 0x1f1c6a781370f7e 0xd346a742238f0a 0xf446a946058892))) (q (q (w 0x18a422486051416 0x31bc27b87850446 0xd141c7460589ee 0x13ac1b18597073a) (w 0x353c2a383d30562 0x18ac2628a30868b 0x87c09c87c7068a 0x13246a94139896e)) (q (w 0x1124223862908ca 0xd145c7878a868b 0x4e422384491a9e 0x13dc3028c6f12e6) (w 0x16c443840d981b2 0x6460c888968273 0x36649980d900a9 0x2f5a1a2c57d12cd))))))) (q (q (q (q (q (q (w 0x255c06c43639936 0xe3e09c887481b3 0x13dc3e389371a9d 0x125c4f683a902ae) (w 0x29e402884d3026e 0x31bc06c80550882 0x25ca0abc05509ee 0x88e22082230532)) (q (w 0xb14166821b0581 0x287407d421b960a 0x3124508821b0622 0xf431581a30342) (w 0xdec11185fd14b6 0x29e4409815706fe 0x13dc2208497090a 0xd1207dc0d900aa))) (q (q (w 0x6cc01e4157892e 0x134c5df813704f2 0x27b402884eb0752 0x1542208a79092e) (w 0x3ec315833f1342 0x110424b8a7902ae 0x284450d40d981b2 0x1d3414d874281f7)) (q (w 0x55e18c83171612 0x55a0d0c4131079 0x251a0abc65b0d36 0x1014008800d16c2) (w 0x13a0d1c319062e 0x147427583a9036a 0x55c0d1840d0812 0x196c6a3831912be)))) (q (q (q (w 0x36402a84f70cda 0x253c2028ca2809f 0xc6418b804f15f2 0x15427b866d1a8e) (w 0xec2b5404f81b2 0x103c2b540558716 0x102c2b340d98ad2 0xfc02a4157881a)) (q (w 0x159a01fc5790716 0x28b202ac56b047e 0x15aa0d1c011001e 0x112401dc03b007a) (w 0x186c2c9421b888e 0xb060fb82ca8447 0xcfe206840b0ec5 0x43a1cec0591595))) (q (q (w 0x18aa111c1370446 0x13c2bc804f0436 0x86c62f804e8437 0x1a6401f804e8813) (w 0x102422080170026 0xfe02785790436 0x2eaa204c1fb0b31 0x71c06c44c58ae2)) (q (w 0x86c027803f01b3 0x18e201fc04f0af2 0x43c2bc86350a36 0xfc2a2854300ea) (w 0x15e45f8421b809e 0x88c03980710c06 0x15142a186290436 0x1314027803f0a82))))) (q (q (q (q (w 0x270c166403f809e 0x88e18188a28437 0x3a264ca610c9d 0x1dc10d44f792a6) (w 0x15e4125803e8a3b 0xc5c5ac424b809e 0x164e2f9859e8ae3 0x1560ab833b00a9)) (q (w 0x18ca2fec29f10c5 0x217454b46058ce6 0x2c642cd461b839a 0x18ce063846c8c43) (w 0x8d6396823f0469 0x2b1c26985470aed 0x1a6e0e682508aef 0x197a38fc33b0f5d))) (q (q (w 0x16451e46118c22 0x1cb60ee83d7142a 0x2b523c2c5e51715 0x1e14637878b8cd2) (w 0x150c2a280708f0b 0xe2c11e86a88f5f 0x24a41588aa502ee 0x10ec3c284e91312)) (q (w 0x1cb420286648d53 0xe241c3817f007a 0x26243b380ab02ea 0x2ae354843b19e6) (w 0x15c456389430f19 0x8520bfc5ef0a82 0x33cc4c4848d02f2 0x1d9421d8cf109d2)))) (q (q (q (w 0x2ac3548aa502fe 0x103411f828e8157 0x4d448a8b9d062a 0x10ec27489890996) (w 0x14a42528cde82ff 0x19bc4c484e918a6 0xf5c5318158842b 0x19bc10a8423083e)) (q (w 0x4d421d84e90996 0xaac43a44059312 0x2e7418a8be88a53 0x132c02e83c3181a) (w 0x4bc09a843b09d2 0x5fc63089890fb6 0x2e745ee86008787 0x132c1e182e3181a))) (q (q (w 0x5fc630843b09d2 0x2d220bfc0ab080a 0x1e2c055892f054e 0x5640bb865e8787) (w 0x107c1eb865b0bda 0xf0c33782150846 0x10ec27484cb1312 0xf0e155886c82b3)) (q (w 0x108e29485a308b5 0x24c2294c2ab10c9 0x24d430844238846 0x108c3378215083e) (w 0x1e2c0bf815918c2 0x56621d84e90996 0x149c14f84a510e5 0x228432d85ed0c7a)))))) (q (q (q (q (q (w 0x85420285ff083e 0x243c2d189090cde 0x1e2c01481591206 0x1443b384e91312) (w 0x2ac21d84e90996 0xac467885be8157 0xa843a641598876 0x24a40ac85d102ff)) (q (w 0x56621d80ab09d2 0x26240ac8133198d 0x10ec05584e90562 0x4cc3c58c4e8267) (w 0xa605581190052 0x2ae2a1854500e5 0x4ce205833b1429 0x1ad20acc1f30051))) (q (q (w 0xedc0a881870216 0x1e420d840b0a4a 0x132c0ac89350292 0x10ec27484a11312) (w 0xf4c68e410b8052 0x26f447e41498b2e 0x5660208b5682a3 0x17dc03985490291)) (q (w 0x1f1c085414980ee 0x52468d80710876 0x10ec27489290562 0x1ad2085c10b0f16) (w 0x2624250810b014e 0x9340eb410b8052 0x75e0208a2a8293 0x134a0e7c31b039d)))) (q (q (q (w 0x7345f941338266 0x8560e2829683e7 0xa4085866f1771 0x42e2bd81ca8053) (w 0x18ba0dec5310379 0xc436041cb874a 0xe961508894849b 0x72e48285370395)) (q (w 0x27c2202c351118d 0x151406c440b86a2 0x69c0598b9a81b3 0x14c41a889f513e2) (w 0x6f43b9441f918a 0x3c5e18b090856 0x6f6615800d0022 0xd40188ba7100d))) (q (q (w 0xef40f681c08847 0x19fc00286d30e36 0x1634b826304c2 0xaac18e86c310d9) (w 0xc7436143bd8fd6 0x96c17c8b7a8a4f 0x72c47e4571916e 0x150418e878e8397)) (q (w 0x16da2dfcaa50bde 0x68a2dbc5b9193a 0x4cc30541a3801a 0x4ce220817902ee) (w 0x11e22dccc1f0f65 0xcec1c545d18e02 0x19a43378c6e8677 0x17be3fe88a28bdb))))) (q (q (q (q (w 0x32cc33485ff8542 0x180649586690cde 0x1804308cccf0cbd 0x10ac2b888a28c03) (w 0x1b7438c802c8ae3 0x10ac3ae873510a2 0x14dc2ac837106e6 0xb437c88a2805b)) (q (w 0x207c3f084b7055a 0x1e0c47388d912f2 0x25142ac81b90b4a 0x14dc014862f0f12) (w 0x242c48288fd0b86 0x22dc1508004805b 0x1d744a28559005a 0x1e243c0837306e2))) (q (q (w 0x18bc21589790f06 0xa446c84b711ce 0x170c29b881f0fc2 0x16485890511fa) (w 0x26d430089a702fd 0x31d44ad8ca6805b 0xdc632f84ed02ee 0x2cfc267895b13b5)) (q (w 0x26d4016800d0c8e 0xb61b884ed0c02 0x103426782bf0c8d 0x14de32f84ed16ee) (w 0x5fe1b8860102fe 0x1ab441981bd1259 0xb40bf84111292 0xb61b886010052)))) (q (q (q (w 0x182c6a0840d1421 0x197c1b88951005a 0xb63008b7709da 0x251c30783190ae1) (w 0x23644da865b0cbe 0x140bfc02911ce 0x6f44d389cc837b 0x6f630085ed005a)) (q (w 0x72c52a89cd0009 0xb4014817f037a 0x20c2002c6010bda 0x182c2698499062a) (w 0x25442068cdd040a 0x197c32d81330346 0x18042f680050882 0x1433787d6800b))) (q (q (w 0x16b42d786a2805b 0x6f615087fc82ff 0x6f40e5ca5501f5 0x6f6002802d0c02) (w 0x816431829b10f5 0x18ec14dcaf918dd 0x1601681bd000a 0x32c2016c5a3121d)) (q (w 0x14481866f0cd2 0x196c2f28cae837b 0x6f41b8890f1206 0x134e00286010cc6) (w 0x198c0de83711965 0x231a1b8c0050c02 0x21cc0c189f902a6 0x134c47d80f5053e))))))))) (q (q (q (q (q (q (q (q (w 0x96c01488d711ca 0x269c45a8a551142 0x143008663037a 0x4cc32f40f586e2) (w 0x180433181bd01ea 0x14dc20840f5800a 0x6f4303802d136a 0xb6002890301ea)) (q (w 0x140168af91211 0x3222002c1bd01ea 0x10bc334802d8b62 0xac41c640f58cde) (w 0x272c30584950a36 0x2a9418d85be8267 0x6f62fb83cc82a7 0xdc60de81530779))) (q (q (w 0xc7415586c310cd 0xef60de80291066 0x1d44615852710d1 0xef61de81bd0556) (w 0xc742e08a13051d 0xef431180fb165e 0x1407a81bd06e2 0x4cc07c81a286e3)) (q (w 0xdc40de81530882 0xd8207ac00501ea 0x325c2bb41338022 0x54e1e885f512aa) (w 0x31428f851b0225 0x18a452e81dd0996 0xaac4468875158e 0x1e42fa83d1054e)))) (q (q (q (w 0x3d42d8866902a6 0x106c5544113800a 0xe8c314892883bb 0x1e0c4c7899509aa) (w 0x44c459890b0c5e 0x19bc33480f502a6 0x26740e540f5800a 0x1407a86d1005a)) (q (w 0x44e272842e805b 0x295432d85df0265 0x3d40168113133a 0x1407a89c1000a) (w 0x243c3378c8e805b 0x313a07ac02d0cd2 0x1432d85df0da2 0x13a002c02d01ea))) (q (q (w 0xa4002866d020a 0xa620288d6800b 0xb624280f10345 0x1fb207ac501000d) (w 0x10b447a41138ce6 0x6c40e281e28267 0x3fe01c80ff02a7 0x3c07f837f1281)) (q (w 0x3fe00b81b113e6 0x68e216842b11b9 0x26ea00dc0050035 0x115a0e5c62f12ee) (w 0xdda1b0c8db15d2 0x2b6c23a86c10006 0xdc6345870b0856 0x115a1bbc15707ad))))) (q (q (q (q (w 0x15e430d43a38e76 0x2eea1e6c541077b 0x66413c43d78ce6 0xdb449241998886) (w 0x19cc4af436d86d2 0x1fe2d9807e8823 0x134e255843f0c65 0x2632272cd0f00b9)) (q (w 0x118c664451f8ce6 0x19dc520445d88ba 0x14de0d18a9a8a4f 0x115c2b8c3511191) (w 0x169c4764577972a 0x1d6468345a591e6 0x68c46642fd85fa 0x5dc5c745378a6e))) (q (q (w 0x14da2d6c2cb058a 0x28022d7cae9000a 0x111c224803b038e 0x1d45f8403b8c52) (w 0x16fe2a287af0156 0x11aa2e1cbf51421 0xfec1df45df87da 0x2544008b3907f7)) (q (w 0x25c5b840038006 0x9b45b58734812f 0x1a2435e80970182 0x8440a583e10d3e) (w 0x26042168b9708a6 0x2fac2354097931e 0x14ac0ae81868297 0x309c30d41878a46)))) (q (q (q (w 0x281a108c579135a 0x13dc01c426d9242 0x23ca01cc0f101da 0xf22f6c571162e) (w 0x10407880ed01fe 0x1f40ef40ff893a 0x12544d242138426 0x182e27e846a8c03)) (q (w 0x1222307c67714c9 0x44006803d1422 0x29fa01ec497001e 0x13c39b86238a1a) (w 0x1da449980190fd6 0x128c3bf842b095a 0x30ac0078011001a 0x10cc3114633807a))) (q (q (w 0x251430487448c47 0xd4450c8b130e66 0x4143f5852f06de 0x3400889330032) (w 0x286c5db80e1001e 0x19b401e8c2b1422 0x30ac00287370866 0x34251877f007a)) (q (w 0x12c43a1800f0022 0xf601384ad0ed2 0x18f631d89330f29 0xf457e86330c6d) (w 0x3431e877b0ce6 0x19cc0828011001e 0x34008863d0ef6 0x15fc1db403d801e)))))) (q (q (q (q (q (w 0xa843314633884a 0xcbc1df463d807a 0x10cc286880908ea 0x18f407d877c88eb) (w 0x36008800f001a 0x19a415780f50c89 0x462d088c2801f 0x3d6432829f1125)) (q (w 0x3ee500833d0ad5 0xc922b5c4430909 0xc74006463d80f6 0x198e2168a708c8f) (w 0x194a354c9c10019 0x32116c64f045a 0x7ce18d831d03e6 0x1ab60c085070545))) (q (q (w 0x1e8207fc37b01fd 0x33417b46b59622 0x14344ea800a819b 0x2c4b782308d83) (w 0x1b4e252860a8da3 0x104319471981a2 0x96c44b4633895e 0x424021472d9156)) (q (w 0x243c26489108213 0x226c14f886c8e67 0x1d0e2a08b408e6f 0x323a6c50d11e5) (w 0x1d0a3a8c5e90bce 0x310a3a1c1cd0aea 0xf942cb475989b2 0x1d4039800c8ebb)))) (q (q (q (w 0x10cc360407180e2 0x1d62e2890880e7 0x1c2360c2fb13d5 0x11aa223c449088e) (w 0x1c23b2c0d309fe 0x12023b3c35d1236 0x276445a4769870e 0x8d23b9c90f1222)) (q (w 0x2be211ac25100ee 0xc2c328477b8cde 0x80c165430b8bb2 0x18ac1a085968efb) (w 0xa4407580710a8e 0x193c4c182fb0b82 0x3ae33b83ab0ca6 0x1c2087c10f00e1))) (q (q (w 0x2d3c34140c98192 0x1e162e38bb08eff 0xb2c16281770649 0x258c13784588f17) (w 0x1e3639287270dc6 0x1e3e46285b11191 0x1c9c2a9873b08b1 0x28944b9473b8e4a)) (q (w 0x1e5632882fb0606 0xd443c6873b1025 0x1fc33e8c308e77 0x16cc1b4873b09b6) (w 0x154c0a8818f0b6a 0x1e8439287570dc6 0x23f42e3852f0f2a 0x1f8442b881f10ea))))) (q (q (q (q (w 0x19b4339891303ea 0x2e2421683510c0e 0x1cee14f88648cfb 0x154c0c982691861) (w 0x135c26d85b516c6 0x11aa3c6c1930a5e 0x2e4a0b0c0cf02c2 0x110c03847958622)) (q (w 0x35c13d47af888a 0x1ece2f88ac881af 0x1efe2cc840d0b39 0x1e431e47eb8c52) (w 0x13642d888ee8c7b 0x15ec34c47ed8492 0x17842f1800c8d33 0x5c2a28a008bc7))) (q (q (w 0x200615389108ffb 0x189a1d0c3a10c31 0x1c0c37a45d18ba2 0x5c1a08bc68deb) (w 0x20c62bc84688683 0xaee15d86f5097d 0x238c37ac50d0fdd 0x20ce48688b311de)) (q (w 0x14ec39a81930ab5 0x258c13884568a77 0x20f634b87490e46 0x21ee42f829f10f1) (w 0x223a099c13311b5 0x224248ac8b904aa 0x2c40384205840a 0x246e18088ac8163)))) (q (q (q (w 0x252400486130c8d 0x184e12a86268013 0x8e4586833b0b25 0x168444445938a82) (w 0x31cc1c487629243 0x17d42fb800c9253 0x1ebc0ff8bfc8bef 0x104c0d0887883ff)) (q (w 0x204c152838e8343 0x26ac33b84138ce6 0xef631483bc9257 0x20c444289e905c1) (w 0x1942170c92b0f5e 0x94c2e383030d6a 0x18dc33688130806 0x10a4495849f0c0e))) (q (q (w 0x1044495425385c2 0x19cc4b9425384a6 0x127c3d7863713d2 0x94e495860704a6) (w 0xb8649589e90f5d 0xb844958a21113d 0x3c424446b584a6 0x1dec308838d001a)) (q (w 0x288449546118886 0x94e35a825318ae 0x2b5235ac3190019 0x9dc178492b8ce6) (w 0x15213bc15f043a 0x180c37580770156 0x16fc1bb4055881a 0x1c202ac0550e3e))))))) (q (q (q (q (q (q (w 0x131a055c5430a8a 0xfc1d384490a36 0x2e242bc8635000a 0xf1c02a403f809e) (w 0x2a2c03884cb000a 0x146c24b80430076 0x15e431a84c5095a 0xee01f804f1712)) (q (w 0x228a01fc3a718dd 0x25a202ac875053e 0xdde01f804f095a 0x6da224c2a510cd) (w 0x280c3fe81b78432 0x10c0d081cd168a 0xec027857906ee 0x2d140db8a028077))) (q (q (w 0xfc2bc8526836f 0x2e2201dc04f0076 0xec027803f8962 0x6de2bc81b68077) (w 0x2aa1bbc7510ad9 0x128c5c440ab8e9e 0x149e2518638898f 0x16fe01d84c30076)) (q (w 0x1eba301c49f155d 0x1bae079860313c6 0x8c238fc299113d 0x10e4557474f81b6) (w 0x36c58a87a08ffb 0x71417d82930016 0x18ac21e8019069a 0x238c1b7850d0866)))) (q (q (q (w 0x134c47787a90ffa 0x12ac46288f9070a 0xfc4af866d121a 0x4ec3be492d8966) (w 0x283c0778a491202 0x222417d829309ce 0x1641ce834d038a 0x6448c836f0a1a)) (q (w 0x117c47188ef06ba 0x10e421f843b087a 0x14bc25988c50852 0x2434485803f11f2) (w 0x2f3c06385de88bf 0x12ac22f862b0f52 0x10444b08c6f0966 0xfc075883288bf))) (q (q (w 0x24b448044e7921a 0x139c3d087571082 0x20941c288ef0a1a 0x23e41b7847308be) (w 0x243425988c5007e 0x1ff4471445f92c2 0x1d9a22fc4ab08be 0x10fc269828707da)) (q (w 0x134e2558013002a 0xcdc1ac816100b9 0x2d7448c81b500e2 0x134c06884ab122e) (w 0x246400c41618966 0x134c0b0846d087a 0x6625584b301a2 0x64444845f0e3d))))) (q (q (q (q (w 0x238c1708aae8033 0xa6444f8267160e 0x235401f804f11de 0x586485890d0032) (w 0x36c471850d1975 0x58417d8291144a 0x1e5c3988299113e 0x136421684b3140e)) (q (w 0x13c47788d51216 0x586486803f0032 0x143423e896f01d5 0x36c07988e306de) (w 0x2f9c14888b30c6e 0x231447c82fb0602 0x13c477842d0966 0x243400c88d5007e))) (q (q (w 0x1434430800a81d7 0x283c2cf890088bf 0x1441c6840f033e 0x122431487af06ca) (w 0x3cc3658aaf0ad6 0x2434075845f11c6 0x6446a804f11de 0xfc47c84b3118a)) (q (w 0x1fb43f58ce6881f 0x13c0cf8199059e 0x6920ccc4450f5e 0x9e2222c6290362) (w 0x66c101827d019a 0x5fa066c44503f2 0x1e7c1b482df10a2 0x300c5078c910492)))) (q (q (q (w 0x205c3ec890119ce 0x5fe48688f9109e 0x3363d781990199 0x340ff81b10ff1) (w 0x3341c6848901e2 0x33631484430f5e 0x121407687a90c55 0x238c0b08889019a)) (q (w 0x5fc47c890d08be 0x1364075840f113e 0x13c477842d1216 0x12cc462801911aa) (w 0x12c44c38961007e 0x33624a89e48033 0x1c2075c42b069d 0x1e7436640ed825a))) (q (q (w 0x244c1cf89b0825b 0x5fe62388d082c3 0x6663d387b100e1 0x351c18c83170d51) (w 0x384432419b8cda 0x1a4c69684771412 0x222415288708493 0x88c489434f8032)) (q (w 0xe3600c88708447 0x103e32787ef197d 0x23cc464862311cd 0x1116485891311fa) (w 0x244c1cf82230ca1 0x3f600980fc88ef 0x4fa255c0130275 0x5409d40138026)))))) (q (q (q (q (q (w 0x2460488070802b 0x1c2053c0a700e1 0x2bc038413b887e 0x4de09b8070815f) (w 0x1c2062c0c500e1 0x3dc03840c7818e 0x4c6098807081ef 0x1c2095c12b00e1)) (q (w 0x10f409d40718196 0x4ee22187688197 0x122a09fc1310a39 0x11cc124443f8f5e) (w 0x110e065862a8493 0x232259c499155d 0x211c459408d8ac2 0x139e33484f889a7))) (q (q (w 0x25e4c080971729 0x13e62e783050ca1 0x355228ec3071521 0x19c1df45618b76) (w 0x12f425d80030246 0x1ebc2594003885a 0x15ae26a864280cf 0x22da073c3e301cd)) (q (w 0x2f5c26c85c709a6 0x134e286852f127a 0x22dc2d3894f1161 0x44c102459f908e) (w 0x25842d088b109ce 0x167c4598a49116e 0x292417988b6840b 0x22da2cfc4ad068a)))) (q (q (q (w 0x125c1a28a49130e 0x167c45384d31156 0x22e445788ad1152 0x2034102c04f040a) (w 0x149a269ca49116e 0xd1426945278afa 0x351a102c2050946 0x36c23e42d785ae)) (q (w 0x167e28a899a89a7 0x1c2195c2cf0655 0x5e407e45df8f8e 0x81207ec28f0526) (w 0x27442fe4693898a 0x22c22fec2050af2 0x22cc10285a1079a 0x8162fe88910d26))) (q (q (w 0x2a05bc513016d 0x17f617d862f12fa 0x2d4a349c5d712e9 0x175c5c846a98cea) (w 0xfb41ae46cd938a 0x34e40ba801486bb 0x1c7c0ba84aa8e3f 0x1c7e2d3886e82eb)) (q (w 0x23da029c51700a5 0x169c2de884b0ac2 0x169c2de86a08ecf 0xe1c1c480388d43) (w 0x18a448f87ae8073 0x3da3cec4810ed3 0xe1c1c480f909ee 0x25e26c80968f4f))))) (q (q (q (q (w 0x1ea626c842d0d19 0x5c41f284b50a49 0xc846ab89db01de 0x2d5410d89890752) (w 0xaac38f4171826a 0x28ac1d0810a8753 0x5e400687510466 0x2fd42b98a97135a)) (q (w 0xe863eb810b839a 0x1fb63a88b470019 0x8f63a8823d0ad9 0x26b21d0c3a10205) (w 0x1c7c3fcc5431932 0x179c15580d90f96 0x36631d8c5b0fae 0xbec2d2817119d9))) (q (q (w 0x1e044bd86511762 0xe4c62d85a70c5e 0x17a42f385c10742 0x179464684730ea2) (w 0x1f5c262863b0fae 0x179626287d682e3 0x5b407c85650525 0x179e3eb875102e2)) (q (w 0x3e424484990751 0x5b431d85e518b6 0x179c3eb875102e2 0x12260e6856c82e3) (w 0x1f5c0b8856d8aea 0xa342a1856e8bcf 0x12122f4c76301ee 0x1fb430b86290a42)))) (q (q (q (w 0x15a61c485690f4e 0x8cc2b485750fad 0x5c43eb807703aa 0x3e414945698bce) (w 0x179c1c48569001a 0x185e3ef8569839a 0x179c30b875f051d 0x131406c45698ad2)) (q (w 0x1f2c2b685430716 0xe841c987d70aea 0x18ec2ff856902e2 0x3642f28c5a81b3) (w 0x1ea42d240d98c76 0x5120b8c1030c76 0x27843b3414581b2 0x3644c581451a76))) (q (q (w 0x15a606381148743 0x5c4523849313ed 0x1f5a0b8c71f000a 0xaac62d44939266) (w 0x1c7a2f2c63b0926 0x124c62d82ab155e 0x17fc62d45e78c76 0x722ffc63b0926)) (q (w 0x1abc1ed869d0556 0x323411586930a3a 0x20469d87450ab6 0x1c444a2897b000a) (w 0x10cc3c487810b4a 0x181c0b6862f06de 0x316c0a2898b0fae 0x185e06c863b0926)))))))) (q (q (q (q (q (q (q (w 0x17fc2f284b30e3d 0x155a2ffc6170852 0x1212115c55b0456 0x5c424c8611146e) (w 0x18ec2498c5b0e3e 0x1f5c337839301b2 0x18ec2498c5b0556 0x143c155824c82e3)) (q (w 0x29ec5048289013a 0x274c04089710456 0x1e045bd8711128a 0x5b4317836f0f12) (w 0x262c00285a502e2 0x18ec2498c5b028a 0x1ac20b8c5ff01b2 0x1c5c33f83c10692))) (q (q (w 0x29ec55a8923013a 0x14ec11588410a3a 0x25144bd89d30102 0x1e045bd87c30e22) (w 0xdbc4c887830f12 0x27842dd816d0c5e 0x124c62d81451316 0x18ec64685ff01b2)) (q (w 0x179c0e1408182e2 0x137c21c8519091a 0xb7c045863f148e 0x11cc2dd86a1008a) (w 0x34ec3c1898f0102 0x262c3c489450d26 0x1e044bd806f01b2 0x51431d8171191a)))) (q (q (q (w 0x1c7c5cf843082db 0x194c28985a50bca 0x25ec0b683070cd6 0x316c0a2862f0f02) (w 0x5c431d8c8d0926 0x326408a40818102 0x208c1dc8333018a 0x1040a98425095e)) (q (w 0xa9c2f78a1f02db 0x40c3eb863b0542 0x5c6155871f0102 0x169405b87b70741) (w 0x25ec0b8801b0d9a 0x1e243c0898f128a 0x262c31d862f0f06 0x366316814501b2))) (q (q (w 0x3429581830751 0x109430e86150bd6 0x204081857f0cde 0x18ec06c8c8d0fae) (w 0x36425783a881b3 0x316a040c0810206 0x36631d80810926 0x2ec2081c6b50cbd)) (q (w 0x15e44db41458ede 0x70e152886c82e3 0x230c4378b7d1139 0x2be05786fc8513) (w 0x31ba1a4cd2f11c5 0x19b432d85eb07ae 0x351c18c8317001a 0x14bc525419b8336))))) (q (q (q (q (w 0xc5e47c889f0692 0xc6654186090729 0x228a1a4c35106de 0x26042d88c430ad6) (w 0x1d5418c439586a2 0xd441b783950e1e 0x1cea18cc8951126 0xc5c18c8755033a)) (q (w 0x12c4256864b0b5e 0x1433684970946 0x96c39a819b040a 0xc5c336852f0632) (w 0x192c2d7819b040a 0x125c25884ad0946 0x6762588737000a 0x96c086894f1315))) (q (q (w 0x234444d817f06a2 0x192c2d780051182 0x720bfc847040a 0x228a18bc36f1432) (w 0xf6c34e83170b4e 0x11ec4b8816b0d5e 0x14bc1b784790456 0xa2407a8b270492)) (q (w 0x1c3c3978755129e 0x211c303864b0b5e 0x926692889281eb 0x16bc12d894f0e81) (w 0x6740bf80f50c96 0x12c4256819b040a 0x1d62144c4970946 0x225444c88a306a2)))) (q (q (q (w 0x3d44c082490512 0x674423817f0a5e 0x16bc25684b1000a 0x66c102864b0946) (w 0xb5c14d40f5892e 0xc6c18e800d0cda 0x21f20bfcd4701ea 0x23e20cec865054a)) (q (w 0x252c47b82498b42 0x674104898b04aa 0x211c32d85c10226 0x19b407a82d702fe) (w 0x128c2d784ad0962 0x66c102864b092e 0x44c152888081eb 0x125c07a84b110d2))) (q (q (w 0x5fc24988e682ff 0x125c07a866d05ae 0x237c26c83ae82ff 0x44c473419d8e5a) (w 0x22f432585af033a 0x233400288dd095a 0x3d40cd817f0946 0x1cac309417f892e)) (q (w 0x67605e852f06a2 0x21a446f817f1102 0x12c407a88bd119a 0x125c25185af095a) (w 0x3d60cd82050c96 0x9c07a866d0209 0x3d61208cd6804f 0x94c14c84b312e5)))))) (q (q (q (q (q (w 0x41624b89871026 0x125c239867d11e5 0x27a4033417f8ce6 0x1e3c2d8817e80cf) (w 0x87c02780190202 0x20c424b86370ce6 0x66e2d8801882ff 0x8263158d610f5d)) (q (w 0x2fbc27d8b0f1821 0x11a40bf8439050e 0x2d9a082c497020a 0x10e43b289590c3e) (w 0x2c3c27d83eb092e 0x10e4315417f820a 0x1d940528079011a 0x1f02046c4970872))) (q (q (w 0x152c052c1c9038a 0x2f6404688551a1e 0x10c0bf846d08ce 0x18e424b8439020a) (w 0x23621c8a79092e 0x41404684131355 0x5fe2bd89b6811b 0x94e3c28a531371)) (q (w 0xa1e285850f0d5d 0x30e06180010b1d 0x2dc35585d31675 0xa6e2bd8a028513) (w 0x23f216bc0cf08e1 0x130c31c4317873e 0x23fa1cac4a30633 0x9c486439f804e)))) (q (q (q (w 0x18c21d4cce70743 0x339c1cf43eb804e 0xe7e2bc83a907d6 0x1d2c4c083a30aa5) (w 0x36c17d86d08747 0x19cc1cf86348753 0x14744b780de87d7 0xfac2d889048827)) (q (w 0xa941c643eb8b8a 0x17042a1817088d3 0x1ec34d417199ce 0x18e425680430716) (w 0x646738171073e 0x339c2e0848907d6 0xe7c31c8497073e 0x11ee00c865c82e3))) (q (q (w 0x18d20b8c3eb02e2 0x5c41d043eb8ce6 0xd761ae846c8743 0x2a5a236c07104f5) (w 0xfac48941f383e6 0x168c0b88027073e 0x5c41d08027120e 0xc4c188800c82e3)) (q (w 0x2b54027439f858a 0x5160a2860c8743 0x122626c850d0991 0x16642ce840d07a9) (w 0x6663fb81988927 0x23fa261c1770955 0x33c0fe44c99506 0x10f621e846b08ce))))) (q (q (q (q (w 0x143427dc5b111e5 0x1524249450b83ea 0x4d45024017802e 0x98434b450f89d2) (w 0x1dfa2a5c5350a77 0x1cd43f487ab0a66 0x8343ba455784aa 0x155c36386dd024a)) (q (w 0x18402f80450de2 0x9d22abc2550e6a 0x1cd42ab80b90a9e 0x95416a84d90dce) (w 0x2e7c14e882e8aaf 0x209c2ab842b107e 0xa7626c88430552 0x16fc1e68299105d))) (q (q (w 0xa74429844d009e 0x263c53384d91086 0xa9c2938852853b 0x216a14ec29d1076) (w 0x16c44274557804e 0xe3214ec29d0ad7 0xe3649982a50b62 0x24922c7c0650249)) (q (w 0x3622d1c81b0fba 0xe3464745a58232 0x82c63c45c58b4a 0x171615385c48417) (w 0x31e4636858f0419 0x2e439a812502ca 0x18fc3788255089e 0x13644c7808305aa)))) (q (q (q (w 0x1af436f80c3044a 0x2d3c34486a70d92 0xa7437882550b7a 0x18fc0a683e3003e) (w 0xb5413a898f05aa 0x95406c85850dce 0x206c5b587388187 0x1cd406182a9016a)) (q (w 0xf8c00f838d053a 0x9d44c7863f029a 0x2d6373825505aa 0xa7435e85bd0d11) (w 0x263c16a863f07c6 0x2d4227809914fa 0x263c31f814d003e 0x1b9c12a82d504ea))) (q (q (w 0x1940b2820a8133 0x169c11280a3024a 0x1a2436486f104aa 0xa7401086a70dbe) (w 0x83c16a863f07c6 0x1cd425c8099131e 0x31b40c681470a9e 0x1bc412a830118f2)) (q (w 0x263c16a863f0132 0x1941c6880080cb 0x149c12140658b8a 0x26653486731226) (w 0x21da051c6730805 0x257c45c888f033a 0x16c448983d70226 0x13c099890d0146))))))) (q (q (q (q (w 0x23fc465809911b6 0x28e01f80999266 0x181c11783cd0d1d 0x26605188770132) (w 0x255c04c89331219 0x1745ec89a28133 0x2d62a089b28147 0x15042b78c330525)) (q (w 0x49607c8c328187 0x2cf2099c2171519 0x51e41b835113ce 0x5120b2c35708cd) (w 0x2162e38085010e 0x34448b81b51849 0xec41b28a42810f 0x36c64c842106aa))) (q (q (w 0x104241811500ba 0x5160da81b1095e 0x9f20a3c1471075 0x19c41f8147028a) (w 0x356442b41459076 0xee442784210b62 0x636257804102da 0x82e42d84e71095)) (q (w 0x2cc42e385a110ae 0x15ec42788490b62 0x283426a818d0afe 0x1e241a389810ee2) (w 0x11c31789f10f06 0x18402f8049008a 0x20fc41d842b00c6 0x21c0a280b300ce)))) (w 0xc6c087028e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,258938084672289295428763177134649706772803397490016277),(2,2089179),(3,139101912670389),(4,1153061709319905463),(5,1720444882751512638),(6,13825851550),(7,17114833077),(8,128656283148360),(9,981886984288174235),(10,981891931754954907),(11,1058465772891095203),(12,136905305038960),(13,136355080093915),(14,17716936713),(18,517250301749771223843806740208948506312708),(19,2089209),(20,1117009269243183173),(21,26038435849),(22,7969961829224957722777),(27,954852741670437013),(28,72846340961481333786484887),(29,136904902926548),(30,136903023509662),(31,16711999641),(33,13423018121),(38,15089778950057228369924),(39,136904634491092),(40,126457461932231),(41,14094852773211485650975),(42,138550680158332),(46,13691617436),(50,229256563482677),(51,14429905049),(52,14942214005766452543494),(53,1720444884228071483),(54,64987548177061670326337688),(55,210015244574767),(56,959373385405841557),(57,572007186294161470),(58,9150665994297548857451),(62,16107577515),(63,1747458779705901060),(64,15704498297),(65,1711436583582212125),(66,4685981958111075426321),(67,117112082702489),(68,954862637811957911),(69,208915598581789),(70,1121528263040737480),(71,544986138285875268),(72,13020446739),(75,1032479775053560347006257381380),(76,17047691390),(77,1540282755445907475),(79,846835010684043062270151082008),(81,7969952822025367421084),(82,968391030155305118),(83,106663500800149),(84,954879131627323544),(85,1040456322788065461),(86,12618144960200965808201),(87,1053968769662337179),(88,7748506298356499398804),(90,1085496718316462281),(91,210015244476447),(96,10182836931263069331474),(97,8671010155021345276062),(98,873797844385079445),(99,959373384130699413),(100,959373384130732181),(101,14295916706),(102,118211393167510),(106,810733705035440277),(107,954866487243530392),(108,1917053),(111,12618144951404268347417),(115,66526158405709),(116,873787398823288983),(117,1860056470931546191),(118,986394981894955163),(122,131405465510039),(123,968380584794800279),(125,70126220951341723637317798),(126,963870936712634520),(127,574469165813545554062840373399),(129,1153061706165346478),(130,1121528263040630937),(131,8117526774614708134039),(132,119310434623625),(133,132506654941367),(134,3615976216347537866802),(135,990912327565402274),(137,16980582581),(140,17114734827),(146,8818602140153620652183),(149,873801142919995547),(150,118210520662199),(152,873801142920011931),(153,139103053521067),(155,986394983572717723),(156,131951596904472),(157,127008090284227),(159,8633950029289935356063),(162,64079820763141979082006545),(163,116561655308305),(164,8892402604705205051562),(165,8117540287059636199510),(167,14021056788617881100317),(168,13209003790334295916614),(169,1044935731011936392),(171,1044962122311262411),(172,574473699433001613256558190745),(173,136903896244424),(176,76776087785474190618714174),(178,8117540287063797604547),(182,8892375589154754830489),(184,136905305702511),(186,119857237680279),(191,1071983720075436215),(192,12550840493),(194,990910679237238937),(195,1153040265822584984),(198,7748456769205891440657),(200,963886880704323638),(202,1720444884026253351),(204,1071985919098790075),(205,136905305038973),(206,31132976170904537451110425),(208,12215287960),(209,119861129420883),(212,98966247497780),(213,109963243364424),(214,1315079681447600162),(219,9187518980838674153608),(221,1612350795918204963),(222,140203504623791),(224,1324087980348203042),(225,126454038577205),(229,66527366266918),(231,1148518522038804630),(232,12618036868861838139465),(235,8892375589154754781337),(237,1144046262788341919),(238,8560262141533687939225),(247,103366643802266),(248,8377598313280522735265044985069572),(249,1148545463832092855),(250,138554572980310),(254,76472675617392763115888796),(255,8781708643209840279710),(258,16711630906),(260,1071985919098806459),(261,1139511319495262225),(264,136904701567159),(265,1080962878092394632),(266,104465886896278),(269,8633932013241286017178),(271,138554572963924),(273,1144052856032034879),(274,6369414459848786694579663816376346),(277,1612345298024710191),(278,210015244501039),(279,139654084771966),(280,1540300897656692758),(282,8855513643248700932232),(285,1085495618066645152),(286,72846340961476385917362334),(287,131405465313438),(289,139654083887229),(292,131956831248486),(293,136903896236219),(294,193134968324319696343904960528),(296,1080991465596043400),(297,4685981958111075426342),(303,1878054926387961875),(306,1338782651207984607975840436764676),(310,187475121897525),(313,128654941036650),(315,103916332425365),(320,103366241132692),(323,119687161433097691044380678),(324,963232807665753980870924042246),(325,11437553315291882373142),(330,1058439382061842595),(333,1040442027123540104),(337,139102986395829),(343,17114833116),(344,129207382008003),(348,103366241132565),(349,1866207013408813317691601699815450),(352,846779545894019226),(356,995399983804268701),(363,8117540287062857719961),(364,1148557009375371445),(365,1116991672023973949),(368,1121514518876709044),(370,20605326119329350472211445822240456708),(377,16980582601),(378,14228742341),(380,138554169589859),(382,139650460467263),(383,131953475919984),(388,102761830983068566870712357),(389,1720444883556589615),(390,126455917781094),(395,9372081028507380973679),(396,136903896269013),(399,139650796044470),(400,1040435979809480854),(403,1720571878760570927),(405,1441255788768526368),(408,128451984265228652957433923),(410,119860593516741),(413,963883583579685063),(415,1040445327000658083),(416,8670987644170839474348),(418,16712081624),(420,108210962428585053182926921),(422,12752183459),(423,136905305260144),(430,66801121486530287203008660),(431,128108541468869),(432,102768066577119801248350228),(433,343043510440451363050727603482562682069065),(437,4685981949314378358857),(438,17115291237433247915540746219387142148),(440,31240734963913801979308961562466849871471302541318),(442,12027664488512367419458),(443,8892375605648435757214),(444,12027736550504854511635),(450,136903896244420),(453,963883583378350274),(454,16711131189),(455,138554572472344),(456,1035945575865442498),(458,16711901397),(460,139648178307193),(462,138552223965364),(463,927844889882189994),(464,1153060609539752155),(465,15385399762888094793796),(466,116560447348820),(467,16980582619),(468,860270550479233111),(469,14094393464882962882654),(470,17181909193),(471,3800443657084633423922),(473,1540292101295194191),(478,136904701534391),(481,126454038732902),(486,136904970133687),(487,932356736383549611),(491,16980582587),(493,54500619650197871383622213826284421126),(494,7018411948854286449054533474811925),(501,16980582632),(505,118486831890790957193920536),(506,127552475947045),(507,98966248038424),(509,12175328522440708546626),(510,4605276765550311644441555680910001317462802438),(511,307037240588836579333829165060),(512,76170812710020874918305886),(514,1117002666804420677),(516,1071985919098577069),(517,544982289659535380),(519,14094393462680986837086),(520,16980582553),(521,572004986935042073),(522,1513254010252525640),(523,1144030867007455301),(527,42041703640235380555970091312843759698),(529,188030850342919),(531,69823399128553068216696982),(535,131953610137712),(536,128655075254378),(538,1540282755446284355),(542,76472675630912358091022489),(543,118210788868246),(545,15168348322),(546,628949711139082004442771947644),(547,14698569890),(548,116558433779765),(549,981902380739748003),(557,131951596871792),(558,65592084914384825035800735),(559,38387195211919061015928894),(560,66527030706212),(562,1058450378587398298),(564,136905304703029),(566,959373385875759266),(570,2121229773485980881957366113818202117297943456858970914822),(571,115461787854225590344188007),(573,136905305276528),(577,110513066582169),(579,968389381894627481),(580,38388006954228896313811004),(583,118211795869897),(585,8670987648019734216874),(589,140754200223945),(597,981874339568910491),(601,118211594346649),(609,981889733067243675),(610,16712081639),(611,16711999701),(612,108208232837395946498875465),(617,12618253041643951898694),(626,112162803982492),(627,140204713009335),(634,1720477324451766382),(635,8892375605648972603550),(636,210015244656687),(637,138553095757914),(642,131957100281977),(643,139103053717676),(645,76171182054779393625956447),(647,120410818961567),(652,235235811468354868127023104006),(654,210015244443679),(655,139104932782293),(659,16712081621),(660,109961364316232),(667,119861130461267),(668,1612349146651091011),(669,1860040527677186083),(670,1896074272699867186),(677,227054654545955),(680,11363505130768278372372),(683,16711139345),(688,4259929638372809793238221453384033595706884100),(689,1058470169864003759),(692,65289853445952774123733128),(693,16107151377),(694,1085498367583764663),(696,1135017065582338117),(699,102767992727026588422127636),(710,1071984270166999203),(712,7896161310237211942935),(713,4827795387310923906688518142222511),(719,1720444884227907663),(721,5030334710891531416292169246457872),(722,17114734717),(726,9372022453122037629098),(727,117661972283475),(731,960756323050513455011801989124),(732,9408915964910835785887),(735,16712024283),(737,72846303932862655343345815),(741,9408920469058071322760),(744,3615953696699328118806),(751,8670929096825860694165),(753,132507192090782),(756,71939609631215274062962839),(758,102767992808151307715838037),(763,140203773485214),(766,860257355937046615),(768,127008023060630),(769,1121514518809600153),(770,139104932921560),(773,1139529467276443796),(775,136905372795093),(781,127558852821175),(784,1071985917353828522),(785,4685981958111075426377),(787,235302065684530),(793,132504641650841),(798,139651869827254),(800,14094136700872076091431),(803,1148531167496429742),(810,1720444884026581023),(812,6936790977129120153673),(816,12618036865013413126166),(817,314470019238996674107950145609),(821,1720444883825385534),(824,140200283398294),(829,14351864145614343290884),(831,14499438098204019703812),(832,14499483139698522718212),(833,14647012050793696116740),(834,12752183319),(835,14942159955973048942596),(836,14794631044877875544068),(837,15089787958356128956422),(838,544986138151632969),(840,1531274456545771593),(841,13208440770560141156425),(842,3547457),(843,227055728476210),(844,16711999689),(846,3252489),(847,14315015698961427202052),(849,14610163604140780027908),(850,14794640053176776130566),(852,16980517077),(853,14351918195407746891782),(854,139102516633781),(855,14610172612439680614406),(857,126034132625999394608021571),(860,3219733),(861,3252501),(863,3252503),(864,105011884269662),(865,104465886863513),(866,3219739),(869,118209782268057),(870,14094924830806597451855),(871,3252517),(872,572007186294095894),(873,1139527817807208596),(874,3252519),(876,3186987),(877,16980025517),(880,233103042428978),(881,231453774987314),(884,3449141),(885,1121523315238166681),(886,3449143),(887,3383611),(888,3416379),(890,1720444882751512635),(891,572017629775437850),(892,140200283398310),(893,1720475674110582894),(894,1053968770736341154),(895,3383643),(896,3514711),(897,3514715),(898,3416411),(900,3252551),(904,3481929),(905,3514697),(906,127248593063336578107744306),(907,3219787),(908,1139527817807437977),(914,3449189),(915,3449173),(920,3449175),(921,628949711433734454281432170556),(922,229254751731762),(926,14315231898685737107484),(927,8855473099851636269140),(928,1878129702909657138),(929,132506923622583),(931,1720444883556819023),(933,3416421),(934,9298140867695691423831),(935,1540314094212178007),(936,132507192058014),(937,3615976216347537907748),(939,3449191),(942,1071985919098757325),(944,986405430141468826),(945,1071983718196240547),(946,972894631594729629),(948,1044962121573097670),(949,572025878461775931),(952,3481969),(953,76776087821537072431087708),(955,1139528917520392345),(956,855786745685713044),(957,17114734799),(958,1058449279075770522),(962,14093884491596093415511),(963,1085496716638314654),(965,9371792768990950310058),(966,3969686470083996118533553472189477204898398212),(967,138554572865608),(969,65289890285396626838331528),(970,1058448729051619482),(972,1715922041267961876),(973,210015244632123),(974,1044962121640239302),(982,1116993324109987942),(983,14430134434),(984,15772328131),(985,8671010170416655884454),(989,11584834534455803985939),(991,129207784562858),(993,572013783364026447),(995,15772303523),(996,186931338715141),(997,1085498367583994039),(999,14093884491596361850967),(1000,1860056472676393039),(1001,4685936917166395187255),(1003,16108044413),(1005,117658147291287),(1007,118210252169375),(1009,1720477324451766366),(1011,6715159825669088124982),(1013,129206777929898),(1015,210015244501051),(1017,1612358492768493606),(1020,1040456320774586521),(1021,16980517045),(1026,1540282755714834454),(1028,3858156880637391879129872562009310750438457350),(1030,16980582613),(1032,1531273906789957709),(1033,138554572701748),(1034,210563054059570),(1036,228706942173243),(1038,1878054926186668085),(1040,15121510078609214046209153087049875460),(1044,856726446942737800508585238610),(1046,8560262141533687939208),(1050,102266125508775),(1052,129206173786275),(1054,29621818896386251586707506),(1056,1612358492768493638),(1058,138554572750906),(1059,16980582641),(1060,569483248557709473859642834972),(1062,2089303612203088261587729672962052),(1066,972895731106373791),(1068,117657945423925),(1070,8560329705972787765414),(1072,14130669882906021371977),(1085,100067638968372),(1162,1144016572014116915),(1163,117110136406169),(1164,12148039828),(1165,981886981871714367),(1166,7969961829224420925593),(1168,131953475805236),(1169,14462598659850004201478),(1171,127008023134409),(1172,77077802691061419875950755),(1173,139104932815061),(1176,128653061988458),(1177,2040049),(1180,3615971712746970824724),(1181,15772475602),(1182,3800452668132514504777),(1183,3481957),(1186,3481959),(1194,1071985917487964323),(1195,2040009),(1198,111233572125530653159129136),(1199,17181909145),(1201,1603335349118509092),(1202,3383655),(1205,186923084324869),(1206,4685981958111276711986),(1208,108211478892380371997573199),(1209,138554572718134),(1210,13208364209366475857993),(1213,3383679),(1216,3416405),(1217,14094370921041806483550),(1218,3615944689499939045396),(1219,16980582616),(1221,15705358435),(1222,140754200223957),(1223,3416445),(1225,8117540287063797637315),(1226,208915598639163),(1227,116556353429509),(1228,1139515171880214682),(1231,210015244378174),(1236,13208364211565834723401),(1237,17181909207),(1238,15503646870),(1239,3137657),(1240,69827109437502),(1244,1612358493171146790),(1245,196819494158374),(1246,196819964190790),(1247,1612358493171146822),(1251,12766061180315008385050),(1252,23892639749),(1255,2941285),(1257,3383639),(1259,210015244501047),(1262,6936790979877899223113),(1263,544986138151632964),(1269,69827109306430),(1271,12282257558),(1274,544989436686442532),(1275,118761685950662),(1277,12550856879),(1278,1477227412391010374),(1279,121510263562434),(1283,208915598639157),(1284,12618036868861838114889),(1286,1531274456680013844),(1287,572015983460925502),(1291,131953475952692),(1293,113261979877526),(1297,16980517084),(1298,118210252169369),(1299,107603696140611235883851812),(1300,195726291542114),(1301,1085495065827467400),(1306,129208120205527),(1309,1531274456680013892),(1310,102265051635863),(1311,1085495067505197167),(1313,544983389372465174),(1319,1414164371814653978),(1321,3137895),(1324,8818602137952919707802),(1329,1153061708514156719),(1332,17181909205),(1335,5152326321277028183824545457356882),(1337,846827157684301983855143534674),(1338,14094150240809358442548),(1340,136903627784390),(1344,1612398076529303655),(1345,1612349146651091017),(1346,31133455808773400576704534),(1348,112712626946228),(1349,1044962119291003016),(1350,16980353196),(1353,4464575988282216226838),(1354,11585127268431583174682),(1355,15503704247),(1356,196819964190758),(1358,131955623436372),(1360,1058450378654703779),(1361,7969961800634299801750),(1366,855787295844130979),(1367,972895731106373785),(1368,128657088454740),(1370,1540300897656692806),(1371,1071985919434211494),(1372,1071985919098740941),(1373,1139539911093215405),(1374,963886874597425235),(1382,118211795673241),(1384,1720444882952609823),(1385,14351949740946371952644),(1387,7969961829224152318105),(1389,1540282755446382614),(1393,136355146301539),(1397,1715922041402204228),(1400,1477227411921223688),(1401,9372026982009962094644),(1402,8855473082259450224692),(1409,1540282755445858323),(1413,98966449619093),(1419,1531274456948449348),(1420,13624737989),(1421,8117540287063797620936),(1422,1711436583582261277),(1423,15237506057474258165830),(1426,1720444884228071486),(1429,120960709206164),(1430,1720444884227678255),(1433,117661368910023),(1434,3615944689499939160084),(1435,83419239239165634297397269),(1436,12765570287955625025562),(1441,927846539149631651),(1445,990910129817403588),(1447,229253677752355),(1448,231452701007907),(1451,574473699433001613256558190728),(1453,64685132308770366667554967),(1454,117110606307481),(1455,209463542431794),(1457,1724175665335251888982071854546948),(1458,1720444882751512631),(1460,131954080358574),(1461,1751954682080706564),(1462,16980582615),(1465,9298122893429356421191),(1467,17114833134),(1468,14093884491595019575358),(1469,66527030820914),(1471,68727597662268),(1475,7748194932568920649095976520384518),(1476,16711999704),(1477,17114734830),(1479,1144045709810909342),(1482,1531292598890307604),(1483,1711436583985127484),(1484,1531274456545771587),(1485,1139513522209980564),(1489,131954214576300),(1490,8855477587511365369992),(1495,31133455808773400778031126),(1496,1720444884026613847),(1501,17181941947),(1503,112162871140533),(1506,954870333856481429),(1507,8670987639222433054882),(1510,4685914397519326462002),(1511,124808261599429),(1512,1144050657008746559),(1514,210563859537958),(1516,14832804012),(1517,8117526774615245340820),(1522,1135028614817333413),(1525,117112149319766),(1531,207266465562683),(1532,117659824758870),(1533,16980517051),(1536,139101912670395),(1537,14094393464882962882622),(1538,17114833109),(1539,12617949347),(1540,131957100560470),(1541,8855473100951147896918),(1542,12215058553),(1543,16711852233),(1548,103366241001625),(1549,1085498367650955439),(1550,1085496718383513775),(1552,1148549312122437783),(1553,140200014897318),(1558,8523364145386782736542),(1560,188182603630512922330168164356),(1564,8781690634858913095846),(1565,104465886994582),(1569,12544767872495180750916),(1573,66527634685988),(1574,8855473093253559672903),(1576,16644489396),(1580,139102986535099),(1581,138555110015096),(1582,138554573144188),(1583,15503868067),(1587,963886880972759098),(1588,1080981572541087827),(1589,139651869827258),(1591,16913400042),(1595,139650191573113),(1598,16644489368),(1599,138554572243051),(1600,1035927978377003071),(1609,102265185853589),(1612,873798943896707223),(1613,9298212981914779746415),(1615,16644489269),(1621,963883583378350277),(1628,7822243745501602414744),(1630,777501304935034428973220593690),(1634,14094267337698205089876),(1640,1135024768069632083),(1647,10805797016),(1648,74962256307222364193259588),(1649,131957100544084),(1651,1080992568865448047),(1654,1053944575909773375),(1660,9150512907099087233144),(1661,8670938104025115451543),(1665,1071985917756203166),(1669,131953610170422),(1671,12617949357),(1672,986394981894971547),(1683,1116992771199557683),(1684,544982289659494429),(1685,4464494916890578559001),(1688,139650057355385),(1691,1035930177400258623),(1692,106663500800151),(1693,196819494387719),(1694,900822188578897983),(1700,116560313131092),(1701,127006345191599),(1708,139102986535093),(1711,13208440770560141221967),(1712,130857655820451),(1714,1085496715363393709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83648b81b10195 0x31419b833d0769 0x82a0a9c04102a6 0x25ec42b85a10f0a) (w 0x6c3c085b11086 0x15ec317884f1092 0x51c25781530afe 0x11c0c6820d028a)) (q (w 0x18402f8049008a 0x19c41f862d00c6 0x514153882a828b 0x5141558826828b) (w 0x514150882e828b 0x21e1068086828b 0x22424081b10f5d 0x136451d414786fe))) (q (q (w 0x4ae095805c82a7 0x2e2c53185eb0205 0x18a407d41038cde 0x6362bc83ea81f7) (w 0x215a105c14510a6 0x213c105829d8b62 0x82e0a28853098a 0x214a14ec29d109d)) (q (w 0xa7216ac1451356 0x51442986730cee 0xeb441b429d85aa 0x9c339885b0c46) (w 0x18c02280491092 0x20fc02f8061008e 0x210c14e8847109e 0x514429820b009e)))) (q (q (q (w 0x82c042884885ab 0x11c03180450092 0xa7441f805f00c2 0x5144298847109e) (w 0x1160a288530aae 0x114421892b05a9 0x15aa022c14510a6 0x215c0a288531266)) (q (w 0x303c3c74045808a 0x1262b28234808f 0x23c202fc74d11cd 0x1e2a030c8ef108e) (w 0x18e03b8079073e 0x4c409383c900b9 0x164a042c20303f6 0x49e63583230482))) (q (q (w 0xcb438b85a7077d 0xd42978a848263 0x202c21980330062 0x1554316801b028b) (w 0x82e23984228037 0x11f428680270131 0x1d6c38080310866 0x206c01a80331376)) (q (w 0xd7c1c240318036 0x82c40180311016 0x206c4dd875b0e02 0x155401980350036) (w 0xc62d8881e8037 0xe8211ac60f009d 0x205c018829d8ce6 0x6e00d8555046a))))) (q (q (q (q (w 0x206c01980350395 0x6e0a2801b0063 0x205c2d88673103d 0x18bc40d40338cee) (w 0xce0198030828b 0x1ffc4c68af11005 0xcc01780350936 0x1c4c00d88070062)) (q (w 0x6e2978d3b0eb6 0x125c00d8b89101d 0x1c344e9820a8063 0xbc01a8351072e) (w 0xc601888071006 0xc400d84c7101d 0xc434c87fe8063 0x1e72018c01b101e))) (q (q (w 0xce2bd8383093a 0xe0c2bd8769124d 0xbc01a8af08397 0xd60188144805f) (w 0x108c019802f0ffd 0x1e243c0871113a6 0xd4401801b101e 0x6c15587f08037)) (q (w 0x206a00dc0311036 0x1fd2017c0310556 0xbc3f882a7010e 0x6e00d80311036) (w 0xbe47784d911a9 0x22d447d87d31141 0x349c45a40319222 0x5165ec8b2a806b)))) (q (q (q (w 0x82e41c83e9002d 0x2a0a11ac01b04c9 0x1a7a132c7a10eae 0x11434042d5808a) (w 0xd5602286a2866f 0x1a22026c0450099 0x114034435f808a 0x11435240698036)) (q (w 0x11434543858036 0x6c35543a18036 0x11435743ad808a 0x11449143bf8036) (w 0x6c33d43e38036 0x108e00d86828807 0x1a1a227c01b0cfd 0x6c569447d8036))) (q (q (w 0x1276022884c8937 0x12e600d80451011 0xff600d804507f9 0x20822a7c01b16d5) (w 0xf6a2abc01b008a 0x921edc0450036 0x1462012c01b008a 0xffa28cc0450036)) (q (w 0x6c0f843ff808a 0xb9602282e483e3 0x16da126c0450499 0x1146184565808a) (w 0x6c0228b628ad7 0x6c02283708b1f 0x11400d847486e3 0x6c022836c88eb)))))) (q (q (q (q (q (w 0x1fe022807e86db 0x164e00d80450f19 0x1586022801b0ac1 0xa2600d80450511) (w 0x16de00d8045170d 0x25e00d8045012d 0x6e00d8045050d 0x23ba022c0450b45)) (q (w 0xa1e0fa850d0a16 0x26e2172c7cd05c9 0x83c2b5450b8b26 0x164436845a392c6) (w 0x171620182d48b23 0x1a5a2e9c423077d 0x80c14a45e5806a 0x1d603a8902852b))) (q (q (w 0x1d20f7cbbf03dd 0x29d4447407582e2 0xc6e18d86468bcf 0x17ae15981e90b39) (w 0xc8a2f7c07108d5 0x80c22145ff83b6 0x17fc2fa831a8c1f 0x60c07481108beb)) (q (w 0xefc36a81c081d3 0x17fe5ea86508223 0x23ba308c93311dd 0x29a433b867309f6) (w 0x23cc2d8861089f7 0x23742e382e48c23 0x9c24b809905cb 0x18431d84fb119e)))) (q (q (q (w 0x160445f862d0c22 0x16044c386108b03 0xb9445f458191d6 0x181425684970132) (w 0x233c4758581004e 0x1844030863b09f6 0xfac30840618c5a 0xf8a030c0610af2)) (q (w 0x2bac4ca42e58b9a 0x5b62bf816c87d7 0x10661ad84190771 0x8660f1821903c9) (w 0x8640e28c990ad1 0x106402e882d06ae 0x10741db44198082 0x1afc1df43818702))) (q (q (w 0x13ee64c8292876f 0x2ec22b4c62908d5 0x18244fe458195ea 0x2e405f85c48c0b) (w 0x2fe0aa81748173 0x11120a8c75502a1 0xe561ca8027011a 0xe54222c393008d)) (q (w 0x10540268720872b 0x128c5c483948b8b 0x24e403043958a4e 0x236447e804f0a5e) (w 0x142c2f64611872a 0x1c9c3ab86e304be 0x11dc3d0879f0e4a 0x244c45187e11216))))) (q (q (q (q (w 0x18421688fd0a5e 0xe5446c8027009e 0x1542588b89068a 0x13c1e6803a80ab) (w 0x11de1ca80550077 0x1bf2285c06700a9 0x57c0548037178a 0x29e22f6c27d04f2)) (q (w 0x1d543d789bd06ca 0x142c2f683a30362 0x244c10888fd1936 0x2364030842d0ae2) (w 0x9c23b82f9072a 0x2f4308450b80aa 0x23642b888750422 0x542108c055072a))) (q (q (w 0x247464d874106ca 0x95410886eb093e 0x244c285888d05c2 0x11dc030842d00aa) (w 0x5461ca88d9004e 0x31fa108c36311f9 0x239c02f8211098a 0x2324013891302a2)) (q (w 0x241423b839511b2 0x10c128405f85f2 0x13140e68579007e 0x190454c403f80aa) (w 0x326c1d187550f3e 0x15c4489803f11fa 0x9c23b8061085a 0xbe4482839511b2)))) (q (q (q (w 0x15402f88b713f6 0x2a641fa8a26807f 0x1ca42be8965127e 0x2f422b8c6f0e46) (w 0x10b42b888750086 0xe5446c847700c2 0x244c64d803f111a 0x180c46488fd004e)) (q (w 0x326c33188e705c2 0xe5446c891311fa 0x9c23b80611192 0x17e01f805505f2) (w 0x26b462f8109036d 0xfc02f8b89077a 0xc5c37d403f80aa 0x125c31c834503b2))) (q (q (w 0x1cbc05688e70f3e 0x15c4216852f0746 0xe5446c88fd00aa 0x11dc03089131192) (w 0xd9421f405f804e 0x57c01b81b91376 0x17c13e8cb90112 0x1cbc3aa80ad11ce)) (q (w 0x23f429789dd0746 0x18421685711226 0xe5446c802708ee 0x1541e680551192) (w 0x71414a405f807e 0x18441348a268113 0x115c394893f079a 0x21d402f888d017a))))))) (q (q (q (q (q (q (w 0x10b402a85711192 0xe5446c847700c2 0x414473405f807e 0x14bc49983170cc6) (w 0x236448983cd11fa 0x11dc03088c9072a 0x15402f803f004e 0x11540a184bc807f)) (q (w 0x1c143d0872709b6 0x135c51d40558f3e 0x255c01f405f86a6 0xfa082c2f3007f) (w 0x211c234410987ae 0x10442244151807e 0x99c20881a0836f 0x2f3429781c28343))) (q (q (w 0x21a40ce88de8387 0x1840d181c3117a 0x2641808411053a 0x6841e68255004e) (w 0x6761028b6d036e 0x1e84371842d1561 0x6344c582550f36 0x6740b883a700c2)) (q (w 0x8140138099108e 0xfc0828151101a 0x44c44441098212 0x546084803f108e) (w 0x168444283cd110d 0xe9c030887b0c46 0x10440898b6d1102 0x21f20c6c0270132)))) (q (q (q (w 0x4240a8818d0226 0x48a082c03f020a 0x122a04ac0950286 0xe24084c7af0bd2) (w 0x32089c31b1252 0x50e2fc85fb0b72 0x44e0a181130cc9 0x21e40d484b10689)) (q (w 0x50c2d8834e8287 0x19dc0cd4143871a 0x9b42bb415192be 0x204c21684d9017a) (w 0x18ec01d80610272 0x255c0a88143089a 0x3bc08b40bd9266 0x18a424241178306))) (q (q (w 0x16c4499847a8273 0x50c226803a8287 0x24f42c283fc8077 0x310c286872301b2) (w 0xd4401d8061005e 0x6443888c50826 0x9c04c842b0b62 0x664998957089a)) (q (w 0x24cc00c85b111c5 0x18ac60387ae8033 0x2f400c8b97059e 0x18ec348878e805f) (w 0x24cc21684d90077 0xbc3cb872712ae 0x13c51a87d6805f 0x113400c802f00c2))))) (q (q (q (q (w 0x1c9c01d40199266 0xb3c32c402f8f2e 0x1e3c00c852d172e 0x10b449989570c76) (w 0x11340278061017a 0x18426c842d005e 0x24cc4ab844d009e 0xbc2a080d8805f)) (q (w 0x55c19d40198032 0xee499821e805f 0x7d405ecc0f0119 0xeac05e82868287) (w 0x2f62df80270132 0x80c550839d002d 0x10640eb800c802f 0x55e1c6810482a3))) (q (q (w 0x4120c6c7051051 0x67644a819b8032 0x41425183451a15 0x13cc158419d833a) (w 0x26ec11581108343 0x68408741a98a5e 0x32c2f7410f89e6 0xd6c064805c8343)) (q (w 0x326065846708d6 0x16640ed840d047d 0xa3442e41b78b3a 0x115c69480c08387) (w 0x2633380088183 0x75e03082a711e1 0x23c20ecc0bf0589 0x5420edc0610542)))) (q (q (q (w 0x220a0a8c4a90afe 0x84603088f1054e 0x8fe29786cd0ac1 0x2262136c2ab10d5) (w 0xcdc1f9428d8542 0x1e2427087110b7a 0xd44317808f1a52 0x16c4477816d117e)) (q (w 0x1f3403388dd0a6e 0x844226806111e2 0x184478828d0202 0xa3603088f104da) (w 0xa7659683ad0ac9 0x23c4155808710d5 0x264c0d042b180c2 0xac446742e18196))) (q (q (w 0x422108c211051a 0x16ec19b41098ec6 0xf141e7812a851b 0x8040fd8085001a) (w 0x4ae21b8734810b 0x9e40da8a8d0c91 0x23cc44182f385ce 0x1844788211054e)) (q (w 0xcee3fd888285f3 0xe7c05fc0bf0599 0xd4e21e80c6869f 0x682158c2b11105) (w 0x3221b1c0cb02ca 0xcea064c0cb02ca 0x2d0c1a6416583ae 0x24ec0658839067e)))))) (q (q (q (q (q (w 0xeb401583da8677 0xac219fc36f0057 0x233c03088f1054e 0x23cc0b288ee8563) (w 0x197c47a41658422 0xe5617d82f91236 0x19a447a82f91235 0xe561ca821111e6)) (q (w 0x1664475807d0535 0x1e6c47685c10b8e 0xe5415788f5164a 0xbe4456821111e6) (w 0x59430382a11132 0x23c4155886b0082 0xbb415c43a780c2 0xae626a8a8d141a))) (q (q (w 0xeb40478d290e79 0x2de4596851d06a2 0xabc1d388f5117e 0x68c17c88ad0572) (w 0x23cc0eb8883072a 0x25ec3c189810422 0x23740b2862f0f02 0x23e03088f10562)) (q (w 0x1cd41df82630845 0x2de4596851d0a96 0xabc1a588ad11ea 0x14b415c83a305f2) (w 0xe540d187cd011e 0x84447981d71106 0x1e044bd87831302 0xac446e81650c5e)))) (q (q (q (w 0x592047c06111e2 0xa8a047c08f0b66 0x7ec5464165951a 0x2264033826c8347) (w 0x23c03088f103b6 0x80c3d9839e80c3 0x150449d87af03a6 0x75e06d8320811f)) (q (w 0xdda0edc2030fd5 0x96421142118712 0x163c35d80c084db 0x306427242b186aa) (w 0x109c14b42b9800e 0x15142a1813f01ee 0x4aa09fc62b1276 0xe7a095c49d04b2))) (q (q (w 0x16742cc878b081a 0xd4c0a542f98ac6 0xc8604c89108297 0x87a1a9c2051169) (w 0xdde499803f0032 0xddc1cac63b0209 0xe9e55c805c86ef 0xa3c50d8237069d)) (q (w 0x234247803d0622 0xddc251843910aa 0x22201ec3770a4e 0x1ec40d080898362) (w 0x10cc0c08a6f17b2 0x55c14381f51026 0x1846078b89068a 0x16c41bb84a30132))))) (q (q (q (q (w 0x2c201ec63b007a 0x1ec467d4157857e 0x260c1d541818872 0xf601e8104850f) (w 0x2fe0cf80bf1559 0x56c01ec0270079 0x129c18c419f86ee 0xf601e8377033e)) (q (w 0x128c1c683451025 0x1f1c087803f807e 0xf2c3b0410f8876 0x43c11c82cb177e) (w 0xf4002850f064a 0xfa41f3846e821f 0x67e2ca82cb177e 0x9ea11cc5f7171d))) (q (q (w 0x67c11c859b057a 0x18ac2ef80b102f2 0x67e3d8803d0f8e 0x20e41f284a30a49) (w 0x66411c81730416 0x32c307877d177e 0x43c01e819f0c52 0x82a087c80d007e)) (q (w 0x16424941738406 0x10ec3d885490986 0x66608782c30f8e 0xf5419a83e908dd) (w 0x29c0bb82390b36 0x1ec40cc80cb026e 0x43e01e810f0586 0x66623784a70c41)))) (q (q (q (w 0xf408780270c79 0x1de455d803e821f 0x11aa0cfc10f00ba 0x6666b080cb0332) (w 0x43c0cc82c9033d 0x67c1f4859a833f 0x29c16641998332 0x43c6b081990f62)) (q (w 0x29c25185688333 0x358422187b1033f 0x82e0cc81fb17b2 0x8e60cc81fb17b1) (w 0x3245e7880d0739 0x8e425181a108ce 0x1ec4221820b058e 0x35840cc81fb0196))) (q (q (w 0x296431540c9821e 0x18aa064c0c9021e 0x1f1c06487b1033e 0x2f643bc803e8333) (w 0x1ec40538199101a 0xfe08787c70192 0x5c5df83e51071 0x5cc251880d0a4a)) (q (w 0x2a840aa84ab02de 0xfc06584650876 0x16444664017821e 0x5c01d403f8962) (w 0x5e082801907ae 0x41400c8497007d 0xee01380990606 0x67412580611712)))))))) (q (q (q (q (q (q (q (w 0x87a01fc4c7007a 0x125c053c63b068a 0x232064c19b020a 0x147c2488345088a) (w 0x149c124408d8192 0x32600b803f11ee 0x2f40fa8265008d 0x23400b8171101a)) (q (w 0x5e29380c9007e 0xf40ce803b0689 0x87c00b824b00c2 0x5e0cd8395002e) (w 0xc0403985b11899 0x128c5c48c0f00c2 0x81408280270132 0xee607815b002e))) (q (q (w 0xec082863b0285 0xf61b780728077 0xee25183450075 0xfe0828019014d) (w 0x12b4466803d1175 0x2344030803f092e 0x640138099009e 0x131454e403f820a)) (q (w 0x81401d8301007e 0x640138099002e 0x7ac1df4017820a 0xacc0cb84230aae) (w 0x18200cc25b152a 0x444624027800a 0xee03288188023 0x5741f681510a11)))) (q (q (q (w 0x45c29585230772 0x15fc0028425095e 0xc440a4403f8082 0xe843b640478402) (w 0x16640428596809f 0x81c02b8174810b 0x15e10d81d90436 0x19c402b80bf0df1)) (q (w 0x1be202bc005062a 0x1ec18a834f046e 0x5203dc057000a 0xb1416680af02aa) (w 0xa5c0e7823703aa 0x1402b807700f6 0x5c63e4005862a 0x1042578b56802b))) (q (q (w 0x15fc0ac40578afe 0xbe017856680ef 0x32c038835d0341 0x189c38184bc80f7) (w 0x2014219809d0136 0x26600b8582811b 0x21ca04dc01711f5 0x5c44540a7802e)) (q (w 0x2f600b88d6815f 0x239205fc0170969 0x5c46340c9802e 0x43e00b890e820b) (w 0x22820a1c0171211 0x5c4814149802e 0x56600b87dc82a3 0x1eb20adc0170cf1))))) (q (q (q (q (w 0x5c65e415d802e 0x5c600b8ce082df 0xb6a0b9c017193d 0x5c5e84175802e) (w 0x66600b8714832f 0x316a0cdc01719f1 0x5c202419d802e 0xa600b8028833f)) (q (w 0x1dca0d0c0170e65 0x5c57141cf802e 0xc600b803083ab 0xd2022c0170089) (w 0x5c2f24035802e 0x5e00b8c5083b3 0x7ae4858401021d 0x80644682a7021d))) (q (q (w 0x80201fc66f007d 0x46450b40818102 0x2a5a100c0810402 0x73414d82191746) (w 0x175c2ec83b6840b 0x1e044e98b1f013e 0x170a04fc62f06de 0x15ec4d682051456)) (q (w 0x82e2678060840f 0x81210dc4cb00c1 0x26b2102c0410af6 0x104103423781e6) (w 0x1042578117039a 0x8e64988150840f 0x542124cd310641 0xc3404d424b8862)))) (q (q (q (w 0x9964cb815884b7 0x1eca147c42f0285 0x150c61c42978a82 0x7ce2bd81f28537) (w 0x43a15ec5730701 0x12bc0ee42bf8c5e 0x86010856a83bb 0xd02161c0230b1d)) (q (w 0xf8409842c98c52 0x2e600f80b88263 0x522051c4a10145 0x9042fa42cd8fce) (w 0xc66254841885b7 0x43a02ac42d00a9 0x1364001416182c2 0xcd621d80608007))) (q (q (w 0x1821a0c44100c1 0xf2c0304345888e 0xd761e98060869f 0x1821bbc3d100c1) (w 0x13ac030438189d2 0xe562768060871b 0x1821cec4ef00c1 0x13cc03043ab878e)) (q (w 0x4d609a8060876f 0x182097c12f00c1 0x13c403041298252 0x3b60768060877b) (w 0x18209bc13700c1 0x133403043c79a22 0x18626880608797 0x112a09ec4b70279)))))) (q (q (q (q (q (w 0x12dc25543cd896e 0x4e25b8012879f 0x3562042cd610109 0x30041cf43d180b6) (w 0xec4210841b0426 0x86a1cfc4af0082 0x294c3c243d38702 0x412643d5937e)) (q (w 0x62ad822b0222 0xac2ec81950ab9 0x12540a3800c832b 0x15d40e68210828f) (w 0x9361ef860c8423 0xf5e2168b5f172d 0x63626c842d0319 0xaac42f8067002d))) (q (q (w 0x80405743db815e 0xf7e04080ae8403 0x5c04080091241 0x5a040c887015e) (w 0x206100808109ce 0x1c2c22781bb0741 0x1fa0ddc3750e0e 0x15143fc4201875a)) (q (w 0x5442d0814286eb 0xfa63ef800c87cb 0xfb62a28543018d 0x3d427b829b01ed) (w 0x15d40e68c6b01f2 0x266214dca97135a 0x18206bc2e701ae 0xd1410d43f3826e)))) (q (q (q (w 0xff608d83ca87eb 0xb5432b85110759 0x47c08e858703da 0xf920f6c2b50566) (w 0x100600b819d0ff6 0x7b637987a103d9 0x162c2c485570575 0x10b429e86e30a7e)) (q (w 0x10161ca82a28577 0x172206c4fd0339 0x7b21cec38d073a 0xb3c18082550576) (w 0x1fec3228353015e 0x16a42d5832117f6 0x6740048675072a 0x1354200815102b2))) (q (q (w 0xa22004c40d017a 0x14ec0f841ed845a 0xaee21a810483e3 0xffa0e8c50d03a1) (w 0x24511414d829a 0x100623f85248013 0x197a004c0090339 0x676337877b0636)) (q (w 0xfa218dc1370795 0xe541fa43e99a96 0x2600483e487eb 0x86a09dc4990275) (w 0xbc2cb440d86ee 0x3940718044805f 0x12040e387ae81c7 0x12120e3c389052e))))) (q (q (q (q (w 0x2a5201cc79d0072 0xd3c02e429787fa 0x173c17243fd8b2e 0x1ebc09d8ad685cb) (w 0x1264016413b8932 0x10664b6809a8823 0x17fa213c5450b19 0x6fe18785d9037e)) (q (w 0xc3e1ae85470b2d 0x10be1878d61026d 0x11b2218c34f0b39 0x1c221ac5490a8e) (w 0x15fc0214437980e 0x11ba0f0c1df03c2 0xedc324443b9632 0x11bc1f3821a887f))) (q (q (w 0x2c2c1e54441866a 0x111619a84410887 0x111e29785c912e9 0x1c62224c2670491) (w 0x86a225c015041a 0x1a232c46f1632 0x544234c649069e 0x1fec0a1821b0b42)) (q (w 0xd4a236c3b7066a 0x11b436883010d5a 0x4f405844778642 0x246409680f708ba) (w 0x141c235846f06b2 0x874173800705de 0x4f621c827d04f6 0x77c0bc82330645)))) (q (q (q (w 0x4b40e2821d8526 0x8ce231835905c2 0x8760e2821d0699 0x1c13b82331695) (w 0x8ce225813d0872 0x9f602e848d05c1 0x8cc13c8d0f0362 0x1ab4225813d01a6)) (q (w 0x34402186db0a0e 0x2d2a119c44b027a 0x18ac13d84370672 0xeac03843398872) (w 0x119413b821b043a 0x10c19c82e7000e 0xedc21c844b0eee 0x11dc119c0c90466))) (q (q (w 0x3f60e280fc8673 0x83621c80cb041a 0x94404c855f16ed 0x83431582d91846) (w 0x572128c44b0086 0x10cc12881b9175e 0x14b401381050192 0x576225820d0c56)) (q (w 0x26406985cb04f9 0x10c0ae8113027a 0x1b6c28382d9004e 0x44e043844b0672) (w 0x9ec237835b000d 0x4f406980a2827b 0x44c36d8507041a 0xf423641138896))))))) (q (q (q (q (q (q (w 0x44c06d89ad0136 0x8cc19081050896 0x18aa01ec3210602 0xfba0aec44b041a) (w 0x71403883430a42 0x36c0ae82930c86 0x141c10684670226 0x79a038c44b0db6)) (q (w 0xb820aec0430132 0x36c038846313de 0x112c36d85070226 0xd4c602803c80e3) (w 0x1c413d813d05ce 0x112c10686db0a0e 0x174069827a807b 0xf636d803d000e))) (q (q (w 0x9e406981b500b9 0x1922038c00704f6 0x24ec43640d389fa 0x168429782390227) (w 0x9dc237834708c2 0x34c17384fd034e 0x1fec438844b041a 0x7245b4413d807a)) (q (w 0x10c04c815d03c6 0x10c06987fb174a 0x16c225820d0146 0x4f202cc07100b2) (w 0x21c01e80590556 0x16618086d0807b 0x22ca02dc2e100b9 0x2c3f78ced0f9e)))) (q (q (q (w 0x1ac45540718a1a 0x1ae03888e111c6 0x12fa038c38713ed 0x18c1e740998c4a) (w 0x238a031c1f70582 0x21da069c90d0016 0x22ca09ec8690016 0x11d20aec90d0602)) (q (w 0x1bd443b40dd81ba 0x820f1c86910c6 0x111460041f7831e 0xcd41e5423389fa) (w 0x86c585843a84a3 0xb0601e801684fb 0x13f419a84430c15 0xce641c80c685b3))) (q (q (w 0x52a1a1c34f0882 0x13f42528beb0f8e 0x32c06386d28297 0xd0c0a5850d1306) (w 0x13f421e86491802 0x2c6c10d414b894a 0x2f3c2ce4359866a 0xbc410b83879632)) (q (w 0x22221d5c6491512 0xede44788870f9e 0x8c417d81d7050d 0xedc224800b0a1a) (w 0x75e19a80cb17d6 0xa1e15383b71101 0x25ec27e86490466 0xede01e862f0f02))))) (q (q (q (q (w 0x13f401e827d04a1 0x9f6035824884a3 0xf3e317878112f6 0xedc1e7833504a1) (w 0x8cc3244251807a 0x1604440423389fa 0xaa409e43b7911e 0xaa63ed8290827b)) (q (w 0x2c406d823110b1 0x274c09e82fb0552 0x18bc3c0897b076e 0x11bc0fe8b191072) (w 0x13f4324824905d6 0xb0412882331276 0x35414840b1807a 0xbac09e82fb0162))) (q (q (w 0x13f449d83b70c92 0x18bc3c0897b0582 0x2c601e82510466 0x16642e08bb10491) (w 0x18a40658beb0406 0x1e044bd82330162 0x2c6128803d0c5e 0x5542378b1900c1)) (q (w 0x110c23740d582be 0x2a241788217070e 0x13f401e843f01aa 0x4f642c888081ab) (w 0x24ec69e836f1a6d 0x274c4bd800b156a 0x94406a862f0f02 0x92401e80b1027a)))) (q (q (q (w 0xc0445540d5807a 0x103a0aacbb10ca2 0x14342e083650ec6 0x9240aac155156a) (w 0x35419a80cb17d6 0x1e044bd89d30162 0x2c601e82c10c5e 0x13f405884a506b1)) (q (w 0x57e1f6862a81ab 0xce210bc9af050d 0xf406a8217087a 0x12942338b190da6) (w 0xf3a06ac4fd0162 0x2c6406a821b0756 0xf43698467019e 0x35605884a509fa))) (q (q (w 0x232c19d85c10991 0x75c101814b0b32 0x52e5f580cb0c52 0x49a0ebc27d0669) (w 0xd34149821781de 0x2dec29781c511fe 0x52c0eb8155122a 0x1e044a2897b13a6)) (q (w 0x32c5f5862f0f12 0x2c406a8429066a 0x22058c2c1007a 0x8cc311809b1276) (w 0x3240a18321020a 0x7f41a18c0081ab 0xdbc00483d50c92 0x119c067815f0136)))))) (q (q (q (q (q (w 0x13f406a84a50da6 0x3240a18321020a 0x52e15280a681ab 0x57e01e8155815e) (w 0x14b40ea86f10bd5 0x86c0058bcd0f3e 0x57c25284671632 0xb4412a80c909fa)) (q (w 0xd4c180803d015e 0xf4058832101aa 0x2ec44c1807481ab 0x1d3c4d640758a1a) (w 0x32c03a87a10e62 0x188c04d415f866a 0x3240a1810502be 0x2cda0afc2c1066a))) (q (q (w 0x9d42a782a50d6e 0x7a40d281a7179a 0x7140b782b30242 0x1e843cf86e90de2) (w 0x95416883010fde 0x32c286815f06a6 0x32406a8629066a 0x2c40ac8321015e)) (q (w 0x2c6160803d089a 0x1284233835b18b1 0x26bc20740d589fa 0x5be01e82d882bf) (w 0x24ec09e850d02bd 0x4f601e816f0a0a 0x6920afc03d0a09 0x15240fc8277036e)))) (q (q (q (w 0x28c0af893b0c92 0x92409e80cf018e 0x128423383570c16 0xf405880d509fa) (w 0x28c0d7821c827b 0x55406780c70082 0x119c1ab80d5027a 0x2c4250803d0c16)) (q (w 0xb02067c4fd0582 0x35606780cb01fa 0x45c4fd87eb0019 0xb0428282030082) (w 0x35401e80cb0942 0x340a07ec0cf0162 0xd3408b8c6b05b6 0x128428282050082))) (q (q (w 0x2c416080fd01aa 0x3f601e80cf0196 0x6e414a8a29073d 0xf54129852f06ca) (w 0x1c9400482050136 0x50c16080750f42 0x81420c4075807a 0x35403a835304aa)) (q (w 0x50c05780c90a1a 0xb0401e80fd0642 0x32c19a84290162 0xaac1fb4075819e) (w 0xf40aa803d0163 0xf61608075159a 0x1d6440850d0bcd 0x13f415786a90079))))) (q (q (q (q (w 0x10bc09a85e2807b 0x3dc616848a8197 0x4fc2a183110626 0x33e31585450c56) (w 0xc6a06ac25704d9 0x6c41a240fd868a 0x27d4137840a827b 0x22008cb7b0022)) (q (w 0x37c053413f8a0a 0x55620282fe81bf 0x554216841f1201 0x420afc03d11aa) (w 0x222446a89010a62 0x23540aa842d02be 0x19c4334011807a 0x35a0afc2ab02ab))) (q (q (w 0x19c29440d7944a 0x462d0801082df 0x1924546850300c5 0x1a3426a82a280c7) (w 0x230c202842d034b 0x9cc01e801111a6 0xd0410d40118022 0x220dbc395035f)) (q (w 0x34a41ff40118022 0x50c0358c6902e2 0x9fa035c8d50fb2 0x293c15b8af3059e) (w 0xf2c0b181671926 0x1e6c1ca83410b6e 0x34a416a417188e6 0x1ac0b8842d0512)))) (q (q (q (w 0x1e6c2d585870baa 0x1bc44bd81a70b52 0xd443c187811896 0x23540ae862f13d6) (w 0x24343ec88c51166 0x4401e863b0286 0x34a410041718b42 0x13e4215851d03ab)) (q (w 0x8e20ebc351133e 0x75c12588e1046e 0x18bc3c0897b0faa 0x1e044bd8c0302a2) (w 0x24044698ced0c5e 0x5c40a889071186 0x176a008c03d0022 0x25541fa404f809e))) (q (q (w 0xae4280864882e3 0xa9c438888905ce 0x14b42cb41f98556 0x31a4069834f0746) (w 0x21c444480670572 0x170414782ab054e 0x1e041a8897b0f36 0x2354008862f0f06)) (q (w 0x57445988c5007a 0x4bc3be41f983f2 0xd74600805d01fa 0x3f61ca8171069e) (w 0x73455b41718812 0x17042a085971666 0x219a0fec5c711a2 0x57c0fe421d8556))))))))) (q (q (q (q (q (q (q (q (w 0x5c20afc2a1112a 0x2dc28e88df0a82 0x8ce150889283fb 0xa8444b87b903ad) (w 0x18bc3c0897b0466 0x1504151825a8467 0x2202128c39502e2 0x10b400588bd034a)) (q (w 0x1e044bd82a704a2 0x5e409341a58c5e 0x2304128ca97135a 0xd44304839a84a7) (w 0x694155801d04a6 0x171c2e083bf0d3a 0x1e2438885cf0b9a 0x7f20d2c2330c5e))) (q (q (w 0x7f6317878112f6 0x147446f8127152d 0x17040d2816303fa 0x18bc3c0897b0b8e) (w 0x7e401e815f0466 0xde406041278022 0x2604388842d072e 0x18bc3c187890b6e)) (q (w 0xa8400e8893059a 0x11cc2e382ab054e 0x1c2434e82e50d72 0x762e685cf077e) (w 0x1fa060c42d1021 0xd442058d29003e 0x742db816f085a 0x173c2e683ad08e6)))) (q (q (q (w 0xe546ac8016803b 0x25ec05b81b7069e 0xaac089401f8f02 0x2dc1a0801f0966) (w 0x18bc3c0897b003a 0xf40af81270b8e 0x316200ec1f90022 0x3409a820b069e)) (q (w 0x15040b885f30be2 0x1714306401f872a 0x7600e89b08227 0x15040b886850461) (w 0x2334454889511a2 0x57e694807e824f 0x254205416f86a2 0x10b42cb83bb0982))) (q (q (w 0xdc406e8ada834b 0x69445e80dd8182 0x57a0b8c58502e2 0x237c46083510856) (w 0x5ba0d2c5411392 0x5c43de88a718ce 0x1b1438b8127034a 0x173432682e5075a)) (q (w 0x1d2c17d85c10b8e 0x274c3c187051302 0x2342093c62f0f02 0x33145418bb1003e) (w 0x5be01e88bb119a 0x8020b8c7d103a9 0x25ac3278d290a22 0xd4407e81a5885a))))) (q (q (q (q (w 0x7f63ca800c83ab 0x5c61a8842b02e1 0x5c428c844711bd 0x694327801f1392) (w 0x1e244a2897b06a2 0x1e043c1874b1302 0xe5415181aa8467 0x25ec11988bd1762)) (q (w 0x5c445342338f02 0x5bc11988ab0f7a 0x1e044a2897b024e 0xc1c01e862f0f12) (w 0x49e18183050602 0x35842a087af0c55 0x57a0b7c8a911a2 0x2aec07e842d12d6))) (q (q (w 0xc1c1d682fb06a2 0x18bc3c18981060a 0x3f449d88c081fb 0x17340b78d610f5e) (w 0xc0409385c10b8e 0xf400881f9003a 0x5c61a0893a81fb 0xd440b8842d02bd)) (q (w 0x3f43de88a7115e 0x171c2e683ad02de 0xc04183803d0b82 0x7e400e8127060a) (w 0x17c41f440fd8022 0x2a341518d4882bf 0x1a4a0b7c03d1576 0x193c64085190a5e)))) (q (q (q (w 0x224c1a881a5003e 0x11cc1818305060e 0x1e0c4c081d48467 0x2aec317878112f6) (w 0x69428c864e83ab 0x172129c351088e 0x6dc1e5834f025e 0xc32097ca8d0682)) (q (w 0x11cc0ea815f04a6 0x1e244a287831302 0xa8c317878112f6 0xa8c0d58abb151a) (w 0x25ec1198abb151a 0x1e243c08981128a 0x49c0b7862f0f06 0x57e17d8307060a))) (q (q (w 0x94c0d28171115d 0x1e044c0894512f6 0x18bc1a887830f12 0x3f40af88a9114e) (w 0x4401e812708e6 0xc14180830703f2 0xb9c13d401d803a 0x105c1b080b30492)) (q (w 0xf431787831302 0x23e173808e81fb 0xd943d784870731 0x31dc07e86051ac2) (w 0x18bc3c487110b82 0x49e465803d11b6 0x34a4447842d0809 0x19c43b415f854e)))))) (q (q (q (q (q (w 0x23c4478d2b02df 0x236c00f842d18ee 0x2e6c44741a5807a 0x126c20580b30172) (w 0x57c16a81a70316 0x16d42d989f506d2 0x23fc29789bd1532 0x18bc3c489450fca)) (q (w 0x3f205cc90d1196 0x2e401e8417034a 0x236c4868011024e 0x2e601e801d082e) (w 0x223c49d89190689 0xd9c35940fd854e 0x2441dd84230a9e 0x1fc1648bc706aa))) (q (q (w 0x24ec1e883cd0b6a 0x23a42a087e5111e 0x30434684d51a52 0x16bc2a587831302) (w 0x236c31787811172 0xd8405980fd054e 0x232c31787831302 0x24601e8417121a)) (q (w 0x34c449d89190f5d 0x5c4216840b0166 0x236c46580110122 0x24600e80b9007a) (w 0x3f61ca8469036d 0x10b469481f100fd 0xa9c1b4888f01fa 0x1e043f28605024f)))) (q (q (q (w 0x25141a488e90a5e 0x57e31787890e22 0x23a40af81271379 0x24447f852f0692) (w 0x1c443c087e50022 0x232c3178789128a 0xf420b88db121a 0x7600e80b91172)) (q (w 0x1c9c51d84d50c91 0xb9c00f800b0f42 0x2c0c201807e8123 0x1c9c3988b5108ae) (w 0x1cc3d0805506ce 0x2bc00f800b0a1a 0x15621581590122 0x24613c813d1275))) (q (q (w 0x82c378811b056d 0x7a42e0879b0f3e 0xbb41a7843107fa 0x244167800705de) (w 0x32402a83530a82 0x4140a180bd033e 0x29a003c395007a 0x5cc4d68a97042e)) (q (w 0x15400380af054a 0x50c05e819f0192 0xf400881050642 0x39400c4007803a) (w 0x56401a8149179a 0x2c3cf86f106a6 0x36c32482cf135a 0x1354060807306ce))))) (q (q (q (q (w 0x1c9c22b80931476 0x164215800b0f42 0x1c1a980c9017a 0xc84008805506d6) (w 0x324215819f0286 0xf400e80bd020a 0x28ec0a68456800f 0x1d542da85b31302)) (q (w 0x26c2e3845f1506 0xc840ac863b000e 0x324215819f0286 0xf400e80bd020a) (w 0x661848962800f 0x1d543a589810e6a 0x26c2e3852f1506 0x2a3415180af152e))) (q (q (w 0x65c18083531576 0x324215800705f6 0x50c19081050022 0x7401e80bd033e) (w 0x1ebc10185ac800f 0xb9c047862b0412 0xe2408440558a82 0x16654b819b0be2)) (q (w 0x1c00e8055002e 0x4844e340558022 0x2dc2e080450b2e 0x1bfc328899f09f2) (w 0x1c8c29a853312f6 0x10b426a8453021a 0x7fc0c1840080e7 0x1d7441a856f0c56)))) (q (q (q (w 0x5ea047c5410b32 0x60c07887af0026 0x23c2f9800d005a 0xbb400a8499038e) (w 0x1cc3248d5905de 0xf405e8035063e 0x3f41a983210a82 0x140c0d9806c8027)) (q (w 0xb63d78649151a 0xb417780371231 0x24ec3d781d30d96 0x67c0a180110026) (w 0x1c00e803d017a 0x19c0a5401380aa 0xde0578017005b 0x4e003801d0026))) (q (q (w 0xbe42a38d390271 0x2a3428d81fb0596 0x2eec20282a300c6 0x1b2c65c405585ce) (w 0x3f421686e3006a 0x258c54c81a70372 0x19443d087250eae 0x2f4082801100aa)) (q (w 0xc842e38007007a 0x4c04d852f0286 0x9046814055803a 0x4d40068137058a) (w 0x10341ae82e903f6 0xd040db812f0796 0x164c22c4063872a 0x258c54c825904de))))))) (q (q (q (q (q (q (w 0x1c9439387570dc6 0x171c21686510f42 0x18c1a9406d8a5e 0xd041e5811b0dee) (w 0x154057806d072a 0x44009809b0b8e 0x50c190810502b2 0x7401e80bd033e)) (q (w 0x260400c4013800e 0xdb44de87550e96 0x66297825704b2 0xebc28884db0401) (w 0x171c216801912da 0xa8c05780590136 0xd4c55d8a8d025e 0x65c1838301060a))) (q (q (w 0x67c003801305f6 0xc8408281590022 0xf400e80bd0286 0xa8c0d182f8800f) (w 0x26bc5d8401185ce 0x14340f6401391c6 0x4fa00cc2d507fe 0x1ebc493401d85e6)) (q (w 0x16615383da80ab 0x19c4524037806e 0x18e15582a110ee 0x1b61a585d50ba5) (w 0x1ce12582050471 0x1aa047c34b0ba5 0x98c4bd879b00da 0x1e0428b851504c2)))) (q (q (q (w 0x10ac31789eb16f6 0x240429888b30fb2 0x24040ae85ab0b52 0xf4671801d0c76) (w 0x1684039406b9812 0x1ae1f2800700d6 0x22cc036cbf70c5d 0x24667385a100e7)) (q (w 0x339c048806d1161 0x8bc00e806b0012 0xaac033887080d7 0x300a048c2a1113e) (w 0x18bc3c0897b0396 0x18c04885a119da 0x1c00e806b0012 0x13c18280d2803b))) (q (q (w 0x18e2c28555003e 0x34c02f808d08e9 0xa8c20284d50a1a 0xf8c38b88e3055a) (w 0x18c47c85d90a5e 0x1c144c085850a3a 0x274c1d9897b0f06 0x74471862f0f02)) (q (w 0x17e01e8c6911aa 0xbfc02f80130809 0x2aec2fe88de8027 0xa8c0088a8d0a82) (w 0x4c2e3801d080a 0x18e01e8d4880bf 0x260438289d301b9 0x14343c187810606))))) (q (q (q (q (w 0x1ae05b862f0016 0x2dc172871717f2 0xab42c28393003e 0x96c2e785cd0b8e) (w 0x18bc3c0897b0b8e 0x74003805f00c6 0xbcc6a4405f8026 0x2aec0b24063807a)) (q (w 0x26bc046c65105f6 0x702049c05f003a 0x26e444240b78326 0x153439a80b701aa) (w 0x1b5c03f8d290696 0xc0c03483ad077e 0x10ac075865109f2 0xfba05cc97b0caa))) (q (q (w 0x2e2060c421069e 0xf41328bb1003e 0x1e044a28bf912f6 0x7431787830f12) (w 0x24c031805f0026 0x17e14f81488027 0x26c2a0840902c9 0x4c2e081430b8e)) (q (w 0x5fc0b94063803a 0x150403180af0127 0x1c2e085c70136 0x18e0098143003a) (w 0x8c2008c5410021 0x64c1428235013a 0x26c4dc853912da 0x1e8439887570022)))) (q (q (q (w 0x99c202808d0a1a 0x50c0ac82ad003a 0x4c05e80c90856 0xf02008c063007a) (w 0x2361a586b307b2 0x2d3c39a812b01aa 0x1c5c1df852f0856 0x934089409d87c6)) (q (w 0x27627c809c8173 0xddc20681db07e9 0x34e1ca8221001a 0x19545d885850139) (w 0x62417a83f4813b 0xd940dc8111073e 0x2743aa89bd1372 0x34c14c8655007a))) (q (q (w 0x5cc2578041022e 0x276003801d1762 0x1d6c61d870109a5 0x357c1b9819b001a) (w 0x45c04e83f10a2a 0x5cc05384af0082 0x7c04d852f054a 0x56400e80071762)) (q (w 0xf405e842b0286 0x814053401f815e 0x2bc00382a502e6 0x37a04ec0130022) (w 0x34e05e80c90856 0xa542ce854709f5 0xd1c17a8553034e 0x29c020839f0426)))))) (q (q (q (q (q (w 0x524057803d054a 0x26e41b281b90532 0x27404d852f137a 0x7c3d087250eae) (w 0x3240318011015e 0x7400380130286 0xa840bf889e8023 0xff2009c5410b82)) (q (w 0x81400b401f87a2 0x8040a0801f0162 0xe5413285410b82 0x7400985cf0b9a) (w 0x4e28e803d000e 0x1734172871700d5 0x1fbc116815d1152 0xf4009850d0016))) (q (q (w 0x742c280070726 0x4e4d7851d0aaa 0x4c150817f112d 0x4400e80070a82) (w 0x23422740138b82 0x1cd438b8263093a 0x152c2ec852f07c6 0x18e21588b311f2)) (q (w 0x34a415c83470181 0x96c155820110da 0xe5403185c70b9e 0x1474207850d0a2a) (w 0x1e0421582650b0a 0xf439f862f0f06 0x302c317878112f6 0x4400e80070026)))) (q (q (q (w 0x1054194860c8027 0x1e243b8807f0096 0xc141d6862f0e3a 0x194445987bd0a2a) (w 0xe4c3cd851d0c9e 0x81c44b404b935e 0x12c15582a110d2 0x156405b87348097)) (q (w 0x1e2429786d7128a 0x22bc18180690f06 0x13e42cf842b0c5e 0x33143cd851d0ca2) (w 0x22aa031c03d135e 0x12c039806300da 0x4e00880070026 0x7c0bf84830029))) (q (q (w 0x2c1ca8093015e 0x17041a98301000e 0x50c2e3809b0a82 0x6e4145401f803a) (w 0x14cc03e80e303ca 0x1042bd85990a6a 0xd40a480150dc6 0xf405e842b06a6)) (q (w 0x1e840bf85410dda 0x173c04d8541003e 0x1c2e085c70b9a 0x3240a18011003a) (w 0x6d441a401f8026 0x12e03e81e503ce 0xbd41da87bf0091 0x15ec02585990b3a))))) (q (q (q (q (w 0x104296852f0136 0x5c00a86e3095e 0x186a024c03d006a 0x2572025c5410af6) (w 0x1c7436b81c1048e 0x984131840308fa 0x26e429c8d5f0e6a 0xe4c025809b0a5e)) (q (w 0x1e843ab879f02b2 0x50c3cd87a30ee2 0x1e6c3d080490506 0x3241a9842b003e) (w 0xf40088013017a 0xe42008c01d000e 0xfbc1d883c9078a 0x108429783a3068e))) (q (q (w 0x10415c88ff0a02 0x21dc45284af040a 0x1e0c12482ab0542 0xc8446d85af0c5e) (w 0x74003803d0022 0x152009c0910023 0x51a00fc3830ec6 0xc4400680cd01e6)) (q (w 0x1802024c0d70626 0x33ea00fc01f024a 0xd040db848506ba 0x18e1a0848080ab) (w 0xcbc05c811d0131 0x98408881bb048e 0xfe425d406984c6 0x47c59c406b8a22)))) (q (q (q (w 0x16d403580690a26 0x26fc4dc82630b26 0x1b8c382877100d3 0x1e7c3d187250eae) (w 0x13d4448806b8f42 0x171c297842d05e6 0x1ee4019889b01fa 0x229400b8015112a)) (q (w 0x1c2398393007a 0xa8400e80110026 0x1ce033886c80db 0x218a03ec0670161) (w 0x2724034408d80ce 0x1d5c37187050ee2 0x1e843cf87a30e4a 0x171c024808d0f36))) (q (q (w 0x1cc29784730726 0x5bc0aa842d003e 0xa84036807d00aa 0x125400e803d0556) (w 0x4e00980070022 0x10b401a881509e9 0x3f417985c70a5e 0x5c00a80330136)) (q (w 0xc84008801d000e 0x4c01e80bd0286 0xd4c035879a8067 0x2bc02a8049085a) (w 0x26c2e3852f005a 0x2f40198283003e 0x4c0ac83210286 0x740088473092a)))))))) (q (q (q (q (q (q (w 0x1e0038393007a 0x2fec00340118ff6 0x4600880168027 0x190a00ec1350795) (w 0x191200fc675072a 0x166433a86430266 0x1852019c5dd0a82 0x4142e084250afe)) (q (w 0x12628681d10cae 0x155c26d801b1671 0x6e1a582c30846 0x15600387fb0491) (w 0x1d2015c16b0055 0x25ec00f82a700fa 0x2fec3fd862f0f02 0x15602a80070022))) (q (q (w 0x22034c4b30295 0x12400f406b80aa 0x10ac3d0881d0e5e 0x14bc33a80c90332) (w 0xd4c12a83010136 0x4c01687fb015e 0x1ac3fd80af0066 0x4402a8321017a)) (q (w 0x2ce2003c03d000e 0x26043828455012a 0x3c0034011885a 0x4e1538080801f) (w 0x5a00fc007001e 0x139c004400f801e 0x1e003801f001e 0x2202007c42d1579)))) (q (q (q (w 0x3200fc87f0856 0xb620683cb026a 0x1212019c00707bd 0x25c3c1403d8682) (w 0xce15380328093 0xcc02ac743002d 0x15d4213813a8067 0xcc004406b8bba)) (q (w 0x16f42b0403380aa 0x25ec4e9814f00a6 0x1e044c0898f128a 0x18bc3e187830f12) (w 0x22343da8881003e 0x83c0fb401f800e 0x124317405588c2 0x221402c801e8093))) (q (q (w 0x4c153888f0066 0x5a454940139a92 0x127200fc51713d6 0x21043f9866b0452) (w 0x20c271879880b3 0x1c312826b021e 0x1b42de82c280db 0x14bc05e810f130a)) (q (w 0x9a412c82570c4a 0x1b604d800704d6 0x9c42a98451140d 0x1ce003852f021e) (w 0x1cc59a81750aa1 0x1b943c88749015e 0x43c05e852f0d2e 0x2abc0a54073800e))))) (q (q (q (q (w 0x10a421580c9092a 0x2bc00b806d00e6 0xcc009809b017a 0x9a4135898480db) (w 0x1ce29780bd0c4a 0x10a421580690191 0xa40398017107a 0x2f4057806d020a)) (q (w 0x4c019809b0a5e 0xa9c00388130027 0x1c153881280d3 0x1c2d8810e80db) (w 0x4c2d8814280e7 0x4e0038069021e 0x11c2034c0730285 0x2ccc1f94073818e))) (q (q (w 0x1f2c2b684270a86 0x150401740758aea 0x113c1e08330805f 0xe841f18ab50e36) (w 0x18941318053093a 0x11e2f1804680fb 0xf4a041c0c70ad1 0x16f4146408d866a)) (q (w 0x24e00388b68123 0x239a04ac00705ed 0x1c4644099800e 0x2e60038912813b) (w 0x242a060c00711f9 0x1c46c40c7800e 0x35e003887481ab 0x228a06ec007021d)))) (q (q (q (w 0x1c48240df800e 0x396003815a81c7 0x31ba078c0070fc1 0x1c53940f3800e) (w 0x42600382be81fb 0x87a086c0071935 0x1c4b9410f800e 0x44e0038c5c8223)) (q (w 0x334208ec00703e9 0x1c2b8411f800e 0x49600381a08243 0x88a093c007039d) (w 0x1c0b0412b800e 0x4ce003838e825f 0x2f9209ac007062d 0x1c5b94137800e))) (q (q (w 0x4ee00388448273 0xfa09ec00703d5 0x10340fe4007800e 0xcd41c0801d0196) (w 0x1dc0c28318807f 0xe9a03bc4250afe 0x151c041413f8812 0x4fc58c82d68107)) (q (w 0x358400680830b2e 0x1b0a023c5e3008e 0x11e00980470626 0xeec12c84b90ca5) (w 0x166c371897b0dfe 0x1e442e085d70bb2 0x18fc09281fb0f2e 0xc8406e84d517b2)))))) (q (q (q (q (q (w 0x26a4071408386a6 0x30404e8099021a 0x3e43c380f6821b 0x86c028835d0916) (w 0x1354092c341081a 0x15e2128056827f 0x3e418982150f5d 0xc4c3ef414190aa)) (q (w 0x27e00f809e8287 0x15fc18c84ff00ed 0x65203bc4a500ae 0x1454388894512f6) (w 0x7c04f87890f02 0x1dc43e862f06de 0x5c14186070026 0x223c01b8881110a))) (q (q (w 0x2c60588101054e 0x2c641ae818900e5 0x14541c0808d0352 0xec5e687550a2e) (w 0x1294180825500ca 0x20c023403b8a5e 0xd4c01f84330a1a 0x5d419082830076)) (q (w 0xdbc29784a501ba 0x2bc0098077020a 0x26c01b80c9002e 0x169c0a840138162) (w 0x52c05880dd0026 0x22009c0b1015e 0x4c08c8081054e 0x145c56840138066)))) (q (q (q (w 0xce1a084b2802f 0xa01bc9fb0059 0x1b64112400387f6 0x1a4009806c8077) (w 0x155c01d40138026 0xee26e84df05aa 0xa4433280ef0bed 0x99c009403f862a)) (q (w 0x6c45ec805a808f 0x3da02dc013036a 0x178c1bf837b1a06 0x125442a8063007a) (w 0x12841b1403d8682 0x23c03e40658026 0x14c073830b00b2 0x14bc4a28d5f04c6))) (q (q (w 0x25ec4e980538a96 0x98c20140598e6a 0xd3c2ef8bda80db 0xcd41c0808d06ba) (w 0x1f243e240738026 0x1f6024886680ef 0x2063ec804911a9 0x20e3a88c1b0019)) (q (w 0xdf404180c501d1 0x1043198a8b057a 0x4c2128573095e 0xd140d880a88107) (w 0x15d4017408d8026 0x340c076402f8bba 0x23a2047c30f0252 0x2a646d841702a6))))) (q (q (q (q (w 0x137416a806d0075 0x1c403d403b89be 0x4c21c8c5f091a 0x1c64c78b1c80db) (w 0x11e41b28ab70225 0x26b418e80db1842 0x9c21981cd152e 0x10742f0861880f7)) (q (w 0x2c62de823e815f 0x33600981470199 0x234446680ad1175 0x26044e980770092) (w 0x36e31787830f02 0x782029c05316f5 0x9e404a824f014a 0x123442a876500b6))) (q (q (w 0x16e009820d010e 0x6c4051824f03c1 0x12841b18765038a 0x256009820d010e) (w 0x21a400b8747067d 0x181c155806f10c6 0x1e044bd87890e22 0xe0404a85290c5e)) (q (w 0x28e009805b010e 0x1e044bd82ab03c5 0xf0c02d80a30c5e 0x28e00980870732) (w 0x125411c8a8100c5 0x59c15a40a5807a 0x22c34980550a32 0x16ec3f7830105a6)))) (q (q (w 0x218c0aa852f06a2 0x29429482ab00de 0x263c378894512f6 0x18bc3c187890f02) (w 0x11c03383c308e6 0x2724155807c814b 0x1f631787830e96 0x19c1cc80a3014a)) (w 0x14b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7261357683376951388025321393684503),(1,31608652914097814383386512764910200312833371242517),(2,140203437547703),(3,1148550409621004441),(4,1917048),(5,1720444882751512638),(6,13825851550),(7,117661971996755),(8,1032527225502692247679283970078),(9,180),(10,1491096),(11,1720444882482847775),(12,63473212971790868633235880596658683908),(13,3858152796584435672251392558029353611125997572),(14,990907379293085786),(15,4686017986907825840159),(16,2804139310576214229020),(18,7707630123939681408462028804554756),(19,2089050),(20,116561655300165),(21,6652907677281414060960476207185943),(22,8670960622022782468186),(23,1085496718316454088),(24,76775275885572453290459218),(25,118209782161498),(26,102266796179507),(27,8670960622022782541914),(28,72846340961481884616507545),(29,427415424190298551760394411288117201092612),(30,8892389107651426312282),(31,1148547110146597017),(33,13423018121),(34,36270652577777240387076114),(35,53),(36,4612231004015783247876),(37,129208120058039),(38,1842014031989407748),(39,33854018603831621241389086),(40,126457461932231),(41,38825742865493889066643515107177622146707655974916),(42,36573621947491938172559388),(43,8892366589103869337753),(44,4739476014299752990961965705456655373521346564),(45,1085485721991987383),(46,13691617436),(47,12214796313),(48,990907380299677786),(49,118761685827674),(50,120960574890146),(51,14429905049),(52,1966200),(53,1085496718316462233),(54,127008023158984),(55,210015244574767),(56,1878069769794969629),(57,15772328026),(58,40047821158501056734864908177905213530),(59,186931339755525),(61,103372566497519302752567383),(62,8486457120598669598811),(63,213312839319556),(64,72543371159381484723986456),(65,132506654941337),(66,1071985919098577051),(67,14295670937),(68,1058448729051668643),(69,208915598581789),(70,116562393759834),(71,8781708638258413658202),(72,216062423695364),(73,12483264570),(74,1085488470771179703),(75,15385147557460670873604),(76,14362312790),(77,15436021862),(78,13422788680),(79,314473343784982597739708071960),(81,76775681912117505365041273),(82,628946386224075611149672882297),(83,10201530392),(84,841876001399765452512308469851),(85,1040456322788065461),(86,12618144960200965808201),(87,8892389116997677949104),(88,945894393560922040636576858116),(90,1085496718316462281),(91,1324087980683804711),(92,17046683772),(94,14228062292),(95,977398781112287384),(96,15436054630),(97,8671010155021345276062),(98,873797844385079445),(99,16107143280),(100,14362280022),(101,1085496715363180634),(102,64987585156129206452863128),(103,1040449725516964023),(105,103371053738361034535534623),(106,14228095060),(107,10201563160),(108,1917053),(109,4665484111257146049496234974732312),(110,1015928),(111,12214829110),(113,15704490090),(114,17249059056),(117,1860056470931546191),(120,1015813),(121,1966314),(122,131405465510039),(125,8560329699377060315302),(126,103371644043204980573454418),(127,574469165813545554062840373399),(129,17114734779),(130,13422755912),(131,8117526774614708134039),(132,3080316),(133,132506654941367),(134,108207494967681382668558460),(135,16107864148),(136,16107618358),(139,972878135497531528),(140,17114734827),(142,16107880534),(143,117661972267091),(144,109959484973125),(146,596758131813948836000730374234),(147,1144016567987454044),(149,139650191556671),(150,118210520662199),(151,1144046255069782078),(152,1769983378268446789),(153,16107372568),(154,1144046262183493743),(155,121508719968421),(156,963880279742406727),(157,16107651130),(158,1080990362929954910),(159,596758131813926309755114725466),(160,972895729562869919),(161,118210050842783),(162,118211795583124),(164,12214796342),(167,14021056788617881100317),(168,15704457322),(171,519993456449618544274437226644),(172,983045),(182,1085478023397286041),(192,1058464124227739799),(195,1153040265822584984),(198,1032513932521261816586825326677),(200,963886880704323638),(203,139650191523903),(204,15533122346360974778418),(205,927846539149631608),(206,17114734775),(212,108202661236107752769863710),(214,1315079681447600162),(215,120960709115994),(222,140203504623791),(223,69825901027375),(225,8560329705972787765399),(235,7748194941939091987900766987206660),(236,15237848374478392541266),(238,1044948926493917337),(247,918837140468916378),(249,140203236335799),(258,1080990917652308121),(262,117112149827765),(264,8892371093253319483550),(266,104465886896278),(268,127554960015496),(269,120960373571674),(270,116558434082900),(277,1612345298024710191),(283,127008022913177),(285,1085495618066645152),(286,72846340961476385917362334),(287,7748766872051073356902534337495044),(289,139654083887229),(296,76775460555692771173154999),(303,1878054926387961875),(306,14227791877),(320,103366241132692),(327,16107618416),(331,777492843339502134833996849207),(333,9372031483962671448247),(334,63478344428853673645614443581560569860),(344,3791291394540506469262222596737340354397880324),(349,12618473732319814017091),(353,3136257265096450080786),(368,8117540287063461896354),(378,14228742341),(382,139650460467263),(391,130857655885914),(397,8117513255019129094234),(400,17046683768),(403,1720571878760570927),(405,1441255788768526368),(410,14295916634),(411,1769956437951479812),(415,6652907679699597764102708732870680),(416,14430134362),(418,14161297498),(420,108210962428585053182926921),(423,129206375243866),(425,12483231802),(430,129206240960602),(431,1805985234970443780),(433,8117540287063193460898),(442,127008828219545),(450,220457316237342),(451,1058458076041486506),(453,963883583378350274),(454,14832738394),(460,139648178307193),(462,14832468058),(465,15385399762888094793796),(466,116560447348820),(468,860270550479233111),(470,213860246470686),(471,3800443657084633423922),(478,121510330736730),(479,217708537167902),(481,126454038732902),(483,873787398823305306),(485,120960373178458),(491,4612127421224354021426),(494,7018411948854286449054533474811925),(497,215509513912350),(501,4612100397427566608443),(518,1058466872805679194),(520,968389382431424665),(521,572004986935042073),(531,130857454854307),(536,1058470171004715098),(538,1058470721297547445),(557,131951596871792),(580,38388006954228896313811004),(634,1720477324451766382),(636,210015244656687),(652,3505286745255513014302),(654,210015244443679),(660,109961364316232),(677,227054654545955),(721,7220780480840172506160537882820612),(722,17114734717),(727,117661972283475),(731,115457101651563058035015710),(744,3615953696699328118806),(751,8670929096825860694165),(756,71939609631215274062962839),(793,132504641650841),(798,139651869827254),(816,12618036865013413126166),(821,1720444883825385534),(838,544986138151632969),(842,3547457),(843,227055728476210),(864,105011884269662),(870,14094924830806597451855),(871,3252517),(872,572007186294095894),(874,3252519),(880,233103042428978),(881,231453774987314),(887,3383611),(888,3416379),(895,3383643),(898,3416411),(904,3481929),(914,3449189),(915,3449173),(920,3449175),(929,132506923622583),(933,3416421),(936,132507192058014),(937,3615976216347537907748),(939,3449191),(946,972894631594729629),(949,572025878461775931),(958,1058449279075770522),(969,65289890285396626838331528),(973,210015244632123),(983,14430134434),(989,11584834534455803985939),(993,572013783364026447),(1003,16108044413),(1005,117658147291287),(1009,1720477324451766366),(1015,210015244501051),(1052,129206173786275),(1060,569483248557709473859642834972),(1070,8560329705972787765414),(1072,14130669882906021371977),(1163,117110136406169),(1181,15772475602),(1182,3800452668132514504777),(1186,3481959),(1201,1603335349118509092),(1208,108211478892380371997573199),(1213,3383679),(1216,3416405),(1217,14094370921041806483550),(1223,3416445),(1226,208915598639163),(1238,15503646870),(1252,23892639749),(1255,2941285),(1257,3383639),(1259,210015244501047),(1263,544986138151632964),(1277,12550856879),(1279,121510263562434),(1284,12618036868861838114889),(1286,1531274456680013844),(1287,572015983460925502),(1293,113261979877526),(1298,118210252169369),(1301,1085495065827467400),(1310,102265051635863),(1311,1085495067505197167),(1313,544983389372465174),(1345,1612349146651091017),(1354,11585127268431583174682),(1355,15503704247),(1356,196819964190758),(1358,131955623436372),(1361,7969961800634299801750),(1419,1531274456948449348),(1422,1711436583582261277),(1436,12765570287955625025562),(1453,64685132308770366667554967),(1454,117110606307481),(1458,1720444882751512631),(1469,66527030820914),(1471,68727597662268),(1482,1531292598890307604),(1483,1711436583985127484),(1484,1531274456545771587),(1496,1720444884026613847),(1503,112162871140533),(1510,4685914397519326462002),(1516,14832804012),(1542,12215058553),(1550,1085496718383513775),(1583,15503868067),(1587,963886880972759098),(1589,139651869827258),(1595,139650191573113),(1621,963883583378350277),(1647,10805797016),(1684,544982289659494429),(1691,1035930177400258623),(1712,130857655820451),(1714,1085496715363393709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x319c45383510745 0x8fa073c0131152 0x22f4074c14f0a3a 0x16f44c080771176) (w 0x147419f40ed931e 0x59c02a82b481df 0x23342db808b06a2 0xb4c3f780ed01de)) (q (w 0x16ec36680e70602 0x1bc378898f0a5e 0x1e244a28711008e 0x18bc3c1878112f6) (w 0x25c4115802a80ab 0xdbc330852f1412 0x23a446585af11b6 0x1e244a2871100aa))) (q (q (w 0xae317878113a6 0x152c15882270f75 0x3ac0a7851d1092 0x1e6c2de85bb0856) (w 0x234446f8d3705a6 0x1bc44c788af11fe 0x260403b878112f6 0x156023862f0f06)) (q (w 0x15401580db0151 0x5b431787831302 0x29405186070202 0x16f4074402b8026) (w 0x1dc4c7886910ce 0x25144bd82ab1302 0x18bc3c187890f02 0x29401583c30732)))) (q (q (q (w 0x2514000402b8146 0x290c29787890003 0x4e431787c3003e 0x35408f809d0132) (w 0x35c043816d00ce 0xac06080b90556 0x37a00fc0130506 0x21c009402b8542)) (q (w 0x23c51e8aa280ab 0x17040b1840d0796 0xc9c3cd85b709aa 0x25ec4ca80d90682) (w 0x1e044c78097128a 0x1ee444a87830f12 0xa8431788911136 0x15424c84730556))) (q (q (w 0x52037c0150056 0x162047c013010e 0x1e0c3c487810a5e 0x1ee444b8191112a) (w 0xa8431788911136 0xbf463b806f011e 0x16614d801f803e 0x5e411e837516b5)) (q (w 0x2a5c4d68c6b10ba 0x1be2ba810b039a 0x1eba02cc01f00b2 0x362051c039084e) (w 0x1ae00a802b00d6 0xac041802f01b1 0x16400f806b002a 0xa7405888f8803f))))) (q (q (q (q (w 0x25ec4c780eb002e 0x90c00bc74b1392 0x263c4c08781029e 0x18bc3c489450f06) (w 0x14e297805280b3 0x5e4c78b1d002d 0x10ac00b80530181 0x25ec3c489450f06)) (q (w 0x5e317878113a6 0x99400b80590171 0x4ec0878067023a 0x41a00bc055003e) (w 0x4c48b8b5d026e 0x16612880d880a7 0x26405c81d7018d 0x1dc02c80d5013a))) (q (q (w 0x1e0c3c0898112f6 0x32ac19e80530c5e 0x31ac07a856f0716 0x73454b89ad05f6) (w 0x5c1ba8237040a 0x16c41474017803e 0x5e00b802b003e 0x7c029c2ab0265)) (q (w 0x8c0244017802e 0x16c4040401f93be 0x404035c02700b3 0x4c00b8007010e) (w 0xec41b2822a80ef 0x34a420d83470036 0x16d40de82b1001a 0x98c01385b301e6)))) (q (q (q (w 0x152c023852f16f6 0x1e044c08705128a 0x26406087830f12 0x24c06a8109018e) (w 0x12bc08b807701e2 0x4040f98041000e 0x5c0138067001e 0x5a003c013010e)) (q (w 0x1ac00b400f833a 0xd2403d80c08037 0x354063809d0132 0x1c444a289d30036) (w 0x3c31787890f02 0x5c0438067000e 0x5a003c0130202 0x1c015800f8b4a))) (q (q (w 0x5c02a801a802f 0x1e08080070056 0x1c00bc2ab01ad 0x3c2d8845a8037) (w 0x2efa003c01b000e 0x80c3be85490862 0x6e0448012801f 0x3e00980cb001d)) (q (w 0x7600e875100e9 0x2a5c4d683750385 0xd3c0f7406b8aea 0xe741a28061005a) (w 0x4c6b280cb001e 0xd0424c8038801f 0x3c06c402d8aea 0xd945074039800e)))))) (q (q (q (q (q (w 0x20c319812b0182 0x18600980b902da 0x3c019806b0219 0x34a400c4075800e) (w 0xb408f80990d1a 0x1d4095866b0182 0x25144bd85a90b56 0x48431787890f02)) (q (w 0x3540718061013a 0x3c405c8087001e 0x6600980070072 0xe9200fc42d003d) (w 0x1e0c3a589c9012e 0x5b401cc1010c5e 0x18600980870106 0x1263f2804911b5))) (q (q (w 0x36a030c0610031 0x21c080806700d6 0x126405140758026 0x2c32888cd0b82) (w 0x15d404388950606 0x136400f40778026 0x1e044bd803900ee 0x21c08080750c5e)) (q (w 0x21c03080490026 0x7e00980190202 0x4c00f816d0055 0x26428680fc8073) (w 0x354216806700d6 0x274c0158013010e 0x2e401c862f0f02 0x33a00cc019003e)))) (q (q (q (w 0x40c003401f8682 0x6d400940198032 0x12617180128073 0x6b2030c27b0025) (w 0x344009406b808e 0x1de5df801280eb 0x8203dcd650025 0x3fc0094021808e)) (q (w 0x21e3b280128103 0x4a044c0ab0025 0x5b40094093818a 0x28e5ae8012813b) (w 0x4a023c0470b45 0x177c00940a58502 0x2ae1b180128153 0x4a058c2e10025))) (q (q (w 0x10d400940c5841a 0x32e41c80928027 0x1d40a280490145 0xa840884049800e) (w 0xce00c803300eb 0x16600c810100b1 0xda019c0490066 0x29201bc01b068a)) (q (w 0xe7450680770166 0x260401b84d5071a 0x1c08e862f0f06 0x3cc02c80330032) (w 0xce00c8055153a 0xce019801900e9 0x2a5a01bc03f0009 0xbec097403f8d82))))) (q (q (q (q (w 0x1c00f8a250182 0x7e01380330032 0x4d406080b71531 0x4842a682050d2e) (w 0xeb436a807f1a52 0x3ac28e84f9077e 0x1e243c0894512f6 0x7c04c811f0212)) (q (w 0x35414180c701e2 0x9c05c801900aa 0xfc09e401f8066 0x2e403380990a1a) (w 0xcc0038019006e 0x66019802b003e 0x14c00fc00f000d 0x55a015c0d90032))) (q (q (w 0x151c00982910152 0x10e400d862b0302 0xce5ec80948027 0x6400380130029) (w 0x27c01985288027 0xa0c15588690a1a 0x4c1cc80150786 0x36400c800700f6)) (q (w 0x4e00c80530056 0x64009811908b5 0x52009c5b101b2 0x6403e402b8032) (w 0x64029801f0026 0xcb4001401381b2 0xd7c38d86c907ba 0x1c145ca83e1009a)))) (q (q (q (w 0xb7c16e80231302 0x18bc5bf89df0f06 0x10b426c8007055a 0x1740fd83868007) (w 0x5200fc0b10156 0x36400980190e86 0x317c2a1831a8047 0x24ea019c3350c56)) (q (w 0x4c00c8c0d018a 0x2241de8076806f 0x362019c0330c56 0x19441cc4037806e) (w 0x341c485e90b82 0x2a5c4fd814305f6 0x1e044bd8007135a 0xac00980190c5e))) (q (q (w 0x2fc20381868057 0x27ec006804b0186 0x1c00c8a970626 0x39400a87d7039a) (w 0x4c01180370056 0xc10e40138032 0xdc00980270b0a 0x1460640038032)) (q (w 0x6400380130006 0x32001c019002e 0xc06e4005819a 0x4e0018158800f) (w 0x41200bc0030011 0x6600180bd075e 0x52011c073002d 0xea015c05500b6))))))) (q (q (q (q (q (q (w 0x1cc437880950576 0x1e843cf85bd09aa 0x2c3b5803104c2 0x324219850d179a) (w 0x26c29780230056 0x1614190830105a6 0x1c0018353002e 0x27fc10d40238026)) (q (w 0x1041dc833305ea 0xae212857f0c66 0x1e7c26a86f1052d 0xd4c16987e30ed6) (w 0xde00180070292 0x12640d7805100c5 0x1bbc0b38a948077 0x26542eb87910a32))) (q (q (w 0xdc01d84d5024e 0xf5c1a0802b037e 0x19c24c8149006a 0x26c297832108e6) (w 0x8c05e835305a6 0x1fba015c003000e 0x273c0d4403790c2 0xee009852f008e)) (q (w 0x14bc37080010ba1 0xec03887548003 0x145c00082610352 0xdbc2dd87c3006e) (w 0x404141809d020a 0x600180070856 0x13d4048822707c5 0x1bcc3d0808b0566)))) (q (q (q (w 0x6643c885170a2a 0x401a81d90062 0x14bc01580c90856 0xd4c18082d30136) (w 0x4c01180bd0642 0x112000c003000e 0x176428987271732 0x49c3b587970bae)) (q (w 0x10b45cb826304c2 0xb4c29783d709b2 0xc05e832106a6 0x4fc3b5402b800e) (w 0xd4c00b803d0642 0x1c04d80230056 0xf409240318006 0x4b40b18322806b))) (q (q (w 0x77c18785190392 0x93c2e085d70bb2 0x13541ce81270072 0xf40218031006a) (w 0xac00b832108e6 0xc00080230136 0x5dc10a83c68063 0xd743ed8a1b006b)) (q (w 0x234206821b0796 0x49c1278a3e806f 0x15fc01b84d5073a 0x3201bc003084a) (w 0x1f6c11d80351456 0x86c1e5835d19be 0x13541f5400d881a 0xa402180bf001a))))) (q (q (q (q (w 0x23401880c9006e 0xac05e8353002e 0x1c04d80230002 0x600080150006) (w 0x36001800f0011 0x22c01082c30aa5 0x1b8c4c7825f04ba 0x1e7c2de85bb0e4a)) (q (w 0x52429789d70f42 0xc05e842d00ce 0x32c08a400f800e 0xee4040837b05ea) (w 0x10942bf86330082 0x258a011c0550932 0xf5c392825d00d6 0x24404582df0f2e))) (q (q (w 0x1b3c00980070b7a 0x4140df83bf07c6 0xae00180bd0a5e 0x25c0a8879f0cd5) (w 0x144c288802b0046 0x5240cb800d001e 0xc8402a8067017a 0xc08080010136)) (q (w 0x2007c0070026 0x20e400f400d801a 0x21c233805d07ce 0x7e246843917b2) (w 0x63c3cb808b0041 0x1d4c2de85bb0e4e 0x4140148019162e 0x2f426c842d0a5e)))) (q (q (q (w 0x1200cc003000e 0x5424a814113f6 0x1ec00f40058032 0x404d80050012) (w 0x16001800d001e 0x2ec22c81310975 0x1e4404887270dfe 0x10b401283e30f2e)) (q (w 0x4c003830709b2 0x6620983e2801f 0x4c05380c90122 0x6200fc003000e) (w 0xc05380c90866 0x19405681048033 0x1e44398897b1306 0xc064850d0f2e))) (q (q (w 0x137419b80188043 0x66003801309be 0x6431f82df003d 0x32421985d70bb2) (w 0xc00380210b7a 0x19400d80148033 0x1e843ab8a83020a 0x1545ec80191762)) (q (w 0xc064832100f6 0x34000809b0012 0xcaa00cc003000a 0x5f412280610d2a) (w 0x1e4c05780930f4a 0x7741998d6113ae 0x12bc0a4819700f2 0x27402b86330082)))))) (q (q (q (q (w 0x4142bf80170002 0x6405e84d9127a 0xc84006850d0136 0x1c00180050192) (w 0x2c2de800e8037 0x1b2400885bb0f3e 0x6c0538413070a 0x26c2e085d70bb2)) (q (w 0x13642198001055a 0x342868019017a 0x1c00280c90642 0x274192400b8006) (w 0xb1c091816301a6 0x1b2459c811b0142 0x1cc40cc8705183a 0x1e843cf85bb06be))) (q (q (w 0x2ec416782dd05be 0x14bc2bf800b0912 0x4142128001055a 0x136400b809b127a) (w 0xc84006850d017a 0xc00c80050192 0x22000c0070026 0x600180010232)) (q (w 0x16000829b00dd 0xc02a80a700be 0x419a80328017 0x42c000400b8016) (w 0x340368000801b 0x26b41d48a96801b 0xc84005800d0192 0x67404780030002)))) (q (q (q (w 0xb4000400b811e 0x3e0418000801b 0xc00487430001 0x5c01780008023) (w 0x66a006c00d001e 0x2a5c14d80f90422 0x9c0018001135a 0x72007c00d002a)) (q (w 0x3ec0218219073a 0x15d408581cd000a 0x3400780270002 0x1e7a002c00d002a) (w 0x1c05e89d7031a 0x104400a400d8006 0x2143d782c70c7a 0xd4c16782211ac2))) (q (q (w 0x19444ca863f009e 0x1c8c393897b0f2e 0xa42888513162e 0x15042ee80b5001a) (w 0x155430380090b4e 0x2c05e800509b2 0x440cb83210292 0x600380030002)) (q (w 0x1b443cf80e1012d 0x65c00080c916ca 0x1400580bd0642 0x1c00980110292) (w 0x600385a50006 0x800300d1 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h54 h58 h59 h61 h64 h84 h89 h111 h112 h114 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462489 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,(R u7 Z1977 7),Z2855⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4053,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2217 u111 111) u123 123),Z3320⟩,⟨⟨Z527,Z4158,Z527,Z527⟩,(R u32 Z1538 32),(R u112 Z2369 112),Z3621⟩,⟨(R u112 Z769 112),Z1778,(R u84 Z2693 84),Z3858⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3976,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u112 Z2048 112),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z385 1),Z4074,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 (R u28 Z1382 28) 32),(R u112 Z2260 112),Z3373⟩,⟨Z599,(R Z1583 u96 96),(R u112 Z2478 112),Z3696⟩,⟨(R u65 Z834 65),Z1832,(R u54 (R u50 Z2754 50) 54),Z3883⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3996,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1156 71),(R u121 Z2102 121),Z3200⟩,⟨⟨Z442,Z4107,Z442,Z442⟩,Z1462,(R Z2302 u61 61),Z3427⟩,⟨Z633,(R u65 Z1684 65),(R u121 Z2525 121),Z3749⟩,⟨(R Z919 u20 20),(R Z1876 u5 5),Z2806,Z3915⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4017,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),Z2156,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z484,Z4127,Z484,Z484⟩,Z1500,Z2346,Z3559⟩,⟨(R u70 Z679 70),(R Z1744 u114 114),Z2623,Z3813⟩,⟨(R (R u84 Z999 84) u92 92),(R u54 (R u6 Z1924 6) 54),Z2835,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R u71 Z1994 71),(R u54 Z2862 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4059,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1336,(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨⟨Z562,Z4162,Z562,Z562⟩,Z1547,Z2380,Z3645⟩,⟨Z792,Z1789,(R u54 Z2706 54),Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3980,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),Z2064,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z403 65),Z4079,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u28 Z1391 28),Z2264,Z3380⟩,⟨Z610,(R u32 (R u28 Z1592 28) 32),(R u112 (R Z2485 u111 111) 112),Z3712⟩,⟨(R u50 Z854 50),Z1839,(R u54 (R u50 Z2759 50) 54),Z3897⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4004,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1178 32),(R u121 Z2109 121),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z454,Z4111,Z454,Z454⟩,(R Z1478 u125 125),Z2320,Z3446⟩,⟨(R u6 Z644 6),(R u50 Z1696 50),(R u121 Z2532 121),Z3775⟩,⟨(R u84 Z929 84),Z1884,Z2812,Z3919⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4022,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1271 28),Z2165,(R u112 Z3293 112)⟩,⟨⟨Z501,Z4131,Z501,Z501⟩,Z1516,(R u112 Z2356 112),Z3566⟩,⟨(R u7 Z703 7),Z1749,(R Z2642 u123 123),Z3823⟩,⟨Z1004,(R u70 Z1940 70),Z2839,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u54 (R u6 Z1077 6) 54),(R Z2005 u111 111),Z2891⟩,⟨⟨Z368,Z4063,Z368,Z368⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2252,Z3335⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,Z1571,Z2396,Z3656⟩,⟨(R u1 Z804 1),Z1798,Z2738,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R u57 Z2074 57),Z3095⟩,⟨⟨(R Z417 u89 89),Z4085,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1440,(R u112 Z2268 112),Z3386⟩,⟨Z618,Z1661,(R u57 (R u50 Z2493 50) 57),Z3719⟩,⟨(R u84 Z873 84),Z1847,(R u54 (R u50 Z2764 50) 54),Z3902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4008,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1213 u96 96),Z2135,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z463,Z4117,Z463,Z463⟩,(R u32 Z1482 32),(R Z2327 u125 125),Z3495⟩,⟨(R u70 Z661 70),(R u50 Z1707 50),(R u54 (R u50 Z2560 50) 54),Z3783⟩,⟨Z937,Z1892,Z2817,Z3927⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4028,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1283 28),(R Z2169 u122 122),Z3301⟩,⟨⟨Z507,Z4137,Z507,Z507⟩,(R Z1528 u96 96),Z2360,Z3591⟩,⟨(R u71 Z717 71),Z1760,Z2678,Z3829⟩,⟨(R Z1027 u5 5),Z1958,Z2844,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),Z2038,(R Z2908 u118 118)⟩,⟨⟨(R u1 Z377 1),Z4068,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 (R u28 Z1376 28) 32),(R u112 Z2256 112),Z3351⟩,⟨(R Z579 u92 92),Z1576,(R Z2404 u48 48),Z3665⟩,⟨(R u65 Z821 65),(R (R Z1824 u44 44) u52 52),(R (R Z2748 u118 118) u125 125),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3992,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R u121 Z2093 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z431,Z4089,Z431,Z431⟩,(R Z1453 u61 61),Z2283,Z3413⟩,⟨(R Z627 u69 69),(R u65 Z1676 65),(R u57 Z2502 57),Z3735⟩,⟨Z898,Z1851,(R u54 Z2768 54),Z3909⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4012,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1226 57),(R Z2142 u58 58),Z3246⟩,⟨⟨Z473,Z4121,Z473,Z473⟩,Z1491,Z2335,Z3517⟩,⟨(R u70 Z670 70),Z1724,(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R u84 Z981 84),(R u54 (R u6 Z1915 6) 54),Z2824,Z3931⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4048,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R Z2194 u44 44) u59 59),(R Z3312 u96 96)⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,(R Z1533 u96 96),Z2365,Z3613⟩,⟨(R u71 Z729 71),Z1772,(R u84 Z2682 84),Z3837⟩,⟨Z1037,(R u7 Z1971 7),Z2849,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3957,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,(R u7 Z1978 7),Z2856⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4054,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,(R Z2218 u111 111),Z3321⟩,⟨⟨(R u28 Z535 28),Z4159,(R u28 Z535 28),(R u28 Z535 28)⟩,(R u32 Z1541 32),(R u112 Z2371 112),Z3623⟩,⟨(R u112 Z772 112),Z1780,(R Z2694 u114 114),Z3859⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3977,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R u112 Z2051 112),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z386 1),Z4075,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u28 Z1385 28),(R u112 Z2261 112),Z3375⟩,⟨(R Z601 u5 5),(R Z1584 u96 96),(R u112 (R Z2482 u111 111) 112),Z3707⟩,⟨(R u65 Z837 65),Z1833,(R u54 Z2755 54),Z3884⟩⟩,⟨⟨⟨Z189,Z3997,Z189,Z189⟩,Z1158,(R u121 Z2104 121),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z443,Z4108,Z443,Z443⟩,Z1468,Z2307,Z3441⟩,⟨(R u6 Z638 6),(R u65 Z1685 65),(R u121 Z2528 121),Z3756⟩,⟨(R u84 Z925 84),Z1880,Z2807,Z3916⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4018,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),Z2158,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z490,Z4128,Z490,Z490⟩,Z1512,Z2348,Z3560⟩,⟨Z686,(R Z1745 u114 114),Z2626,Z3816⟩,⟨(R (R u84 Z1001 84) u92 92),(R u54 (R u6 Z1925 6) 54),Z2836,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3961,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1063 6),(R u71 Z1997 71),Z2869⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4060,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1348 u59 59),(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,Z1549,Z2393,Z3651⟩,⟨(R u1 Z795 1),Z1794,(R u54 Z2707 54),Z3864⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3983,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u57 Z2067 57),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4080,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u28 Z1394 28) 32),Z2265,Z3382⟩,⟨Z612,(R (R u32 Z1611 32) u64 64),(R u112 (R Z2486 u111 111) 112),Z3713⟩,⟨(R u50 Z863 50),Z1841,(R u54 (R u50 Z2760 50) 54),Z3899⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4005,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u84 Z1190 84),Z2112,Z3211⟩,⟨⟨Z457,Z4112,Z457,Z457⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2323 u111 111) u125 125),Z3469⟩,⟨(R u6 Z650 6),(R u50 Z1701 50),(R Z2537 u114 114),Z3776⟩,⟨(R u84 Z931 84),Z1886,Z2813,Z3920⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4023,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1272 28),(R Z2166 u122 122),Z3295⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,Z1517,(R u112 Z2357 112),Z3570⟩,⟨(R u7 Z704 7),Z1751,(R Z2644 u123 123),Z3824⟩,⟨Z1006,(R u70 Z1944 70),Z2840,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),Z2011,Z2902⟩,⟨⟨(R u1 Z370 1),Z4065,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2253,Z3337⟩,⟨⟨(R Z576 u92 92),Z4167,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1572,Z2398,Z3658⟩,⟨(R u1 Z806 1),Z1799,Z2739,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),(R u57 Z2076 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z421,Z4086,Z421,Z421⟩,(R Z1450 u61 61),Z2269,Z3388⟩,⟨Z619,(R u65 Z1670 65),(R u57 (R u50 Z2496 50) 57),Z3721⟩,⟨Z876,Z1848,(R u54 (R u50 Z2765 50) 54),Z3904⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4009,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1220 57),(R (R Z2138 u44 44) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z466,Z4118,Z466,Z466⟩,(R u32 Z1485 32),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R u70 Z664 70),(R u50 Z1710 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3784⟩,⟨Z939,Z1895,Z2820,Z3928⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4029,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1286,Z2170,(R u112 Z3302 112)⟩,⟨⟨Z510,Z4138,Z510,Z510⟩,(R Z1529 u96 96),Z2361,Z3593⟩,⟨(R u71 Z720 71),Z1763,Z2679,Z3830⟩,⟨Z1032,(R u7 Z1965 7),Z2845,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,(R u70 Z1097 70),(R u112 Z2042 112),(R Z2909 u118 118)⟩,⟨⟨(R u1 Z379 1),Z4071,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u28 Z1378 28),Z2257,Z3352⟩,⟨Z580,Z1578,(R u112 Z2473 112),Z3670⟩,⟨(R u65 Z824 65),(R (R Z1825 u44 44) u52 52),(R (R Z2750 u118 118) u125 125),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3993,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),(R u121 Z2096 121),Z3158⟩,⟨⟨Z434,Z4102,Z434,Z434⟩,(R Z1454 u61 61),(R Z2297 u61 61),Z3415⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),(R u57 Z2503 57),Z3739⟩,⟨Z911,Z1852,(R u54 (R u50 Z2770 50) 54),Z3910⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4013,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R (R Z2143 u44 44) u58 58),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R u32 Z1494 32),Z2336,Z3519⟩,⟨(R u70 Z673 70),Z1730,(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨(R u84 Z987 84),(R u6 Z1918 6),Z2829,Z3932⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4049,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨⟨Z521,Z4155,Z521,Z521⟩,Z1534,(R u112 Z2366 112),Z3616⟩,⟨(R Z735 u111 111),Z1774,(R u84 Z2683 84),Z3839⟩,⟨Z1039,(R u7 Z1973 7),Z2850,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),(R u71 Z1988 71),Z2857⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4057,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1324 28),(R (R Z2219 u111 111) u123 123),Z3323⟩,⟨⟨(R u28 Z539 28),Z4160,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u32 Z1543 32),Z2372,Z3627⟩,⟨(R u112 Z778 112),Z1783,Z2700,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3978,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),(R u112 Z2054 112),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z396 65),Z4076,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u28 Z1387 28) 32),(R u112 Z2262 112),Z3376⟩,⟨(R Z602 u5 5),(R Z1585 u96 96),(R u112 (R Z2483 u111 111) 112),Z3708⟩,⟨(R Z840 u89 89),Z1835,(R u54 Z2757 54),Z3886⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3998,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R u121 Z2106 121),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z450,Z4109,Z450,Z450⟩,(R (R Z1476 u89 89) u125 125),Z2309,Z3443⟩,⟨(R u6 Z641 6),Z1687,(R u121 Z2529 121),Z3757⟩,⟨(R u84 Z926 84),Z1881,Z2808,Z3917⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1237,Z2161,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z493,Z4129,Z493,Z493⟩,Z1513,(R Z2351 u48 48),Z3563⟩,⟨(R u7 Z700 7),Z1746,Z2639,Z3817⟩,⟨(R (R u84 Z1002 84) u92 92),(R u70 Z1935 70),Z2837,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u54 (R u6 Z1067 6) 54),(R u71 Z2000 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4061,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1365,(R u112 Z2250 112),Z3331⟩,⟨⟨Z566,Z4164,Z566,Z566⟩,Z1550,Z2394,Z3652⟩,⟨(R u1 Z798 1),Z1795,Z2712,Z3866⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u7 Z1130 7),(R u57 Z2070 57),Z3052⟩,⟨⟨(R u65 Z409 65),Z4081,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1428,(R u112 Z2266 112),Z3384⟩,⟨Z613,(R u1 Z1647 1),Z2488,Z3716⟩,⟨(R Z866 u20 20),Z1842,(R u54 Z2761 54),Z3900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4006,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u84 Z1196 84),Z2117,Z3231⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2325 u111 111) u125 125),Z3488⟩,⟨(R u6 Z651 6),Z1704,(R u54 (R u50 Z2547 50) 54),Z3778⟩,⟨(R u84 Z933 84),Z1889,Z2814,Z3921⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1275,(R Z2167 u122 122),(R u112 Z3296 112)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,Z1525,(R u112 Z2358 112),Z3575⟩,⟨(R u7 Z706 7),Z1752,(R Z2645 u123 123),Z3825⟩,⟨Z1019,(R u70 Z1949 70),Z2841,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R Z2033 u48 48),(R Z2906 u118 118)⟩,⟨⟨(R u1 Z373 1),Z4066,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1373 u92 92) u123 123),(R u112 Z2254 112),Z3339⟩,⟨(R Z577 u92 92),Z1573,Z2399,Z3661⟩,⟨(R u1 Z809 1),(R (R Z1820 u44 44) u52 52),Z2745,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),(R u57 Z2078 57),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z424,Z4087,Z424,Z424⟩,(R Z1451 u61 61),Z2273,Z3390⟩,⟨Z622,(R u65 Z1673 65),(R u57 (R u50 Z2497 50) 57),Z3722⟩,⟨(R u84 Z882 84),Z1849,(R u54 (R u50 Z2766 50) 54),Z3907⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4010,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1223 57),(R (R Z2140 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z468,Z4119,Z468,Z468⟩,Z1488,Z2329,Z3501⟩,⟨(R u70 Z667 70),Z1720,Z2594,Z3786⟩,⟨Z942,(R Z1900 u69 69),Z2821,Z3929⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4030,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1294 u58 58),(R (R Z2191 u44 44) u59 59),(R u112 Z3304 112)⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R Z1530 u96 96),Z2362,Z3595⟩,⟨(R u71 Z723 71),Z1768,(R u84 Z2680 84),Z3833⟩,⟨Z1034,(R u7 Z1967 7),Z2846,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3974,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),Z2043,Z2910⟩,⟨⟨(R u1 Z382 1),Z4072,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u28 Z1379 28),Z2258,Z3353⟩,⟨Z590,Z1579,(R u112 Z2475 112),Z3689⟩,⟨(R u65 Z828 65),Z1828,(R (R Z2751 u118 118) u125 125),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3994,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R u121 Z2098 121),(R u54 Z3178 54)⟩,⟨⟨Z437,Z4103,Z437,Z437⟩,Z1456,(R Z2299 u61 61),Z3417⟩,⟨(R Z630 u69 69),(R u65 Z1681 65),(R u57 Z2505 57),Z3742⟩,⟨Z913,(R Z1874 u5 5),(R u54 (R u50 Z2771 50) 54),Z3911⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4014,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1231 57),Z2145,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,(R u32 Z1496 32),Z2337,Z3521⟩,⟨(R u70 Z674 70),(R Z1742 u114 114),(R (R Z2619 u52 52) u59 59),Z3803⟩,⟨(R u84 Z990 84),(R u6 Z1920 6),Z2833,Z3933⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4051,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2196 u59 59),Z3318⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R u32 Z1535 32),(R u112 Z2367 112),Z3619⟩,⟨Z739,Z1775,(R u84 Z2691 84),Z3840⟩,⟨Z1041,(R u7 Z1974 7),Z2853,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1053 u69 69),(R u71 Z1991 71),Z2859⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4058,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1333,(R Z2220 u123 123),Z3325⟩,⟨⟨Z557,Z4161,Z557,Z557⟩,(R u32 Z1544 32),Z2374,Z3644⟩,⟨(R Z786 u96 96),Z1786,(R u54 Z2704 54),Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3979,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),Z2060,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z399 65),Z4078,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 (R u28 Z1388 28) 32),Z2263,Z3378⟩,⟨Z609,(R u32 (R u28 Z1588 28) 32),(R u112 (R Z2484 u111 111) 112),Z3710⟩,⟨Z845,Z1837,(R u54 (R u50 Z2758 50) 54),Z3896⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4003,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1172 32),(R u121 Z2107 121),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z451,Z4110,Z451,Z451⟩,(R (R Z1477 u89 89) u125 125),Z2311,Z3445⟩,⟨(R u6 Z642 6),Z1693,(R u121 Z2531 121),Z3763⟩,⟨(R u84 Z928 84),Z1883,Z2811,Z3918⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1269,(R Z2164 u122 122),Z3292⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,Z1514,(R Z2353 u48 48),Z3564⟩,⟨(R u7 Z701 7),Z1748,(R Z2641 u123 123),Z3818⟩,⟨(R (R u84 Z1003 84) u92 92),(R u70 Z1938 70),Z2838,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u54 (R u6 Z1076 6) 54),(R u71 Z2003 71),Z2890⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4062,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2251,Z3333⟩,⟨⟨(R Z574 u92 92),Z4165,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1552,Z2395,Z3653⟩,⟨(R u1 Z800 1),Z1797,(R Z2726 u61 61),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u57 Z2072 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4084,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1429,(R u112 Z2267 112),Z3385⟩,⟨Z616,(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57),Z3718⟩,⟨(R u84 Z872 84),Z1844,(R u54 Z2762 54),Z3901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4007,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u84 Z1202 84),Z2124,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,Z1481,(R (R Z2326 u111 111) u125 125),Z3491⟩,⟨(R u6 Z653 6),(R u50 Z1705 50),(R u54 (R u50 Z2548 50) 54),Z3780⟩,⟨Z935,Z1890,Z2815,Z3922⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1277,(R Z2168 u122 122),(R u112 Z3298 112)⟩,⟨⟨Z506,Z4136,Z506,Z506⟩,Z1526,(R u112 Z2359 112),Z3589⟩,⟨(R u71 Z714 71),Z1754,(R Z2646 u123 123),Z3826⟩,⟨(R Z1025 u5 5),(R Z1952 u118 118),Z2843,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R Z2035 u48 48),(R Z2907 u118 118)⟩,⟨⟨(R u1 Z376 1),Z4067,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1374 u89 89) u123 123),(R u112 Z2255 112),Z3341⟩,⟨(R Z578 u92 92),Z1575,Z2401,Z3663⟩,⟨(R u1 Z811 1),(R (R Z1823 u44 44) u52 52),(R (R Z2747 u118 118) u125 125),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3991,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R u57 Z2080 57),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z425,Z4088,Z425,Z425⟩,(R Z1452 u61 61),Z2276,Z3412⟩,⟨Z625,(R u65 Z1675 65),(R u57 Z2499 57),Z3733⟩,⟨(R Z896 u114 114),Z1850,(R u54 Z2767 54),Z3908⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4011,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1225 57),(R (R Z2141 u44 44) u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,Z1490,Z2334,Z3505⟩,⟨(R u70 Z668 70),Z1721,(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨Z950,(R Z1901 u69 69),Z2823,Z3930⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4031,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,(R (R Z2193 u44 44) u59 59),(R u112 Z3307 112)⟩,⟨⟨Z516,Z4153,Z516,Z516⟩,(R Z1531 u96 96),Z2363,Z3596⟩,⟨(R u71 Z726 71),Z1769,Z2681,Z3835⟩,⟨Z1035,(R u7 Z1968 7),Z2847,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3975,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1105 u118 118),(R u112 Z2045 112),(R Z2911 u118 118)⟩,⟨⟨(R u1 Z383 1),Z4073,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 (R u28 Z1381 28) 32),Z2259,Z3372⟩,⟨Z596,(R Z1582 u96 96),(R u112 Z2477 112),Z3690⟩,⟨(R u65 Z830 65),Z1831,(R Z2752 u125 125),Z3882⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3995,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1155 71),(R u121 Z2100 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,Z1457,(R Z2301 u61 61),Z3425⟩,⟨(R Z631 u69 69),(R u65 Z1682 65),(R u57 Z2506 57),Z3746⟩,⟨Z916,(R Z1875 u5 5),(R u54 Z2777 54),Z3912⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4016,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1232 57),Z2152,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z481,Z4126,Z481,Z481⟩,(R u32 Z1497 32),Z2339,Z3524⟩,⟨(R u70 Z676 70),(R Z1743 u114 114),Z2621,Z3810⟩,⟨(R (R u84 Z998 84) u92 92),(R u54 (R u6 Z1921 6) 54),Z2834,Z3934⟩⟩,⟨⟨⟨Z315,Z4052,Z315,Z315⟩,(R (R Z1320 u89 89) u122 122),Z2198,Z3319⟩,⟨⟨Z526,Z4157,Z526,Z526⟩,(R u32 Z1537 32),(R u112 Z2368 112),Z3620⟩,⟨(R Z761 u48 48),Z1777,(R u84 Z2692 84),Z3854⟩,⟨Z1043,(R u7 Z1976 7),Z2854,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
