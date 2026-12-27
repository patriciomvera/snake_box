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
private def s2474881 : Store4 := (node (node (node (node (node (lf 286739) (lf 1053937981860438178) (lf 132505178595529) (lf 3178785)) (node (lf 1302663) (lf 30239992635415) (lf 17114603727) (lf 14362386518)) (node (lf 7969822186296669536392) (lf 69823216705567) (lf 130857655943338) (lf 16107044881)) (node (lf 11476967587) (lf 43985364631620) (lf 62129655382064) (lf 131955757547606))) (node (node (lf 172037) (lf 15906218149) (lf 6241689621) (lf 3162419)) (node (lf 1543675923) (lf 3825655833) (lf 17248821457) (lf 17046741118)) (node (lf 837756402579759250) (lf 4094107697) (lf 110016824881924623630434348) (lf 131951596797976)) (node (lf 56628540153895) (lf 12175256455500821782594) (lf 68726792364093) (lf 17047486590))) (node (node (lf 40134926082057) (lf 11745452199) (lf 123709622395033) (lf 3211601)) (node (lf 10537345173) (lf 103916399583387) (lf 6577225764) (lf 1835015)) (node (lf 14832607389) (lf 5167947843) (lf 61030076833839) (lf 109963377180726)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 17249059040) (lf 6715398561535624495238))) (node (node (lf 1679505) (lf 132503030849709) (lf 68725718605901) (lf 3219847)) (node (lf 118209782210711) (lf 12685107357) (lf 128108608430249) (lf 12214255633)) (node (lf 1318945) (lf 56630151028807) (lf 140203907735727) (lf 131953878499386)) (node (lf 6789194545579406164104) (lf 5302214727) (lf 3244301) (lf 6789194545579406164104)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 132506252353737) (lf 3309861)) (node (lf 1695903) (lf 279253966913847318) (lf 14698602655) (lf 1835141)) (node (lf 50031738724379) (lf 105015911309487) (lf 8389501035) (lf 1015825)) (node (lf 2751766563) (lf 128106595147973) (lf 141303419347121) (lf 15034171482))) (node (node (lf 1220741) (lf 3288719403) (lf 6174572564) (lf 3309875)) (node (lf 5570224147) (lf 8120639529) (lf 811075) (lf 10201653272)) (node (lf 6241361947) (lf 34088618950688) (lf 131957301805228) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 129206375243971) (lf 68726725247036) (lf 15436054630))) (node (node (lf 110512261243017) (lf 16040452263) (lf 1794139) (lf 3195229)) (node (lf 47830836387863) (lf 103366643761306) (lf 60480052543558) (lf 15704342535)) (node (lf 4228128799) (lf 5167980613) (lf 69826438291503) (lf 126456051843126)) (node (lf 22542605918217) (lf 14027432139) (lf 3195139) (lf 22542605918217))) (node (node (lf 1679517) (lf 1080961229026328720) (lf 12839492372788972978204) (lf 1187845)) (node (lf 18143619768341) (lf 4228341807) (lf 128108541313192) (lf 13422362641)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 140203773485263) (lf 117661166649416)) (node (lf 1400875) (lf 1712335) (lf 3162383) (lf 1400875)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 680003) (lf 3309863)) (node (lf 139273) (lf 855785096552431766) (lf 17114521759) (lf 15704563818)) (node (lf 102815008792731) (lf 140200551866527) (lf 68726792478765) (lf 92369177608216)) (node (lf 11342749859) (lf 7969930299079227113608) (lf 9445818464107210014896) (lf 14630715482))) (node (node (lf 73735) (lf 7449468971) (lf 5839142934) (lf 3162439)) (node (lf 10403111059) (lf 12416639129) (lf 6913024035) (lf 12214919222)) (node (lf 4093878293) (lf 5033746499) (lf 62129856929871) (lf 15033761832)) (node (lf 127004935774371) (lf 129207314768067) (lf 8523726910) (lf 15704490090))) (node (node (lf 237585) (lf 3288719401) (lf 14832853195) (lf 3162479)) (node (lf 84022336846697872777953286) (lf 4094124061) (lf 131407143297191) (lf 1106040)) (node (lf 279240771163602966) (lf 918844288368394372) (lf 132507192090855) (lf 12214829110)) (node (lf 252224121671548936) (lf 15906513101) (lf 3293443) (lf 252224121671548936))) (node (node (lf 385041) (lf 3959840803) (lf 123160135041180) (lf 11274616837)) (node (lf 18143619751945) (lf 4228309023) (lf 495455339820105802) (lf 14630469649)) (node (lf 1008894837821472912) (lf 127008023060679) (lf 9372026984762365821102) (lf 128656283091016)) (node (lf 129204361732267) (lf 1695943) (lf 3293455) (lf 129204361732267)))) (node (node (node (lf 1597603) (lf 15906218155) (lf 5839151123) (lf 3309867)) (node (lf 1187977) (lf 855785096552431766) (lf 15101305049) (lf 1089656)) (node (lf 120409073885339) (lf 1144019321196232862) (lf 68727060930637) (lf 119856968712216)) (node (lf 30239321546787) (lf 8560262142083443753096) (lf 811091) (lf 15705309290))) (node (node (lf 1122439) (lf 4058562945784431853606) (lf 118761685827734) (lf 3162443)) (node (lf 1946361877) (lf 1531963) (lf 6644342821) (lf 13422878792)) (node (lf 10537361557) (lf 13624729795) (lf 62129856897071) (lf 11275272232)) (node (lf 100617059360931) (lf 5167996997) (lf 17114718399) (lf 139654083887216))) (node (node (lf 368669) (lf 62125695672361) (lf 1810525) (lf 3309935)) (node (lf 100615985504407) (lf 8389107757) (lf 1071984270166769830) (lf 10200743953)) (node (lf 1302683) (lf 1630279) (lf 140203907735783) (lf 119859250413626)) (node (lf 128104447402149) (lf 8707854109071898132676) (lf 3227913) (lf 128104447402149))) (node (node (lf 9961593105864873607174) (lf 1548453) (lf 15101288607) (lf 12482723845)) (node (lf 252219172996677640) (lf 34638576148527) (lf 130857723322570) (lf 15435874321)) (node (lf 6644080675) (lf 8486466157489704943750) (lf 62129856946257) (lf 119861129461846)) (node (lf 129204361715875) (lf 62127843418185) (lf 3277079) (lf 129204361715875))))) (node (node (node (node (lf 548883) (lf 1053944578930204834) (lf 132506252353743) (lf 3211553)) (node (lf 1433735) (lf 279253966913945638) (lf 17114603679) (lf 14630469637)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 1941613) (lf 16107315312)) (node (lf 11476983971) (lf 40136872591368) (lf 141303419363561) (lf 14362280022))) (node (node (lf 303109) (lf 15906349229) (lf 6174687300) (lf 3195187)) (node (lf 1812111379) (lf 8120639543) (lf 9445746396616225063072) (lf 1187847)) (node (lf 981871590655615122) (lf 34088887451696) (lf 132507057873101) (lf 10201530392)) (node (lf 56628540137507) (lf 12175328513094859710530) (lf 8389492828) (lf 128658296356966))) (node (node (lf 79790579942186610048679940) (lf 12819226795) (lf 123159866687688) (lf 3244369)) (node (lf 702645114753925252) (lf 105015911211163) (lf 7248314404) (lf 1835143)) (node (lf 8117414157133615939732) (lf 5167947843) (lf 69826438324303) (lf 117659958689846)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 17248944352) (lf 8486285992611741450374))) (node (node (lf 1286277) (lf 132503030849705) (lf 68725718605853) (lf 1105925)) (node (lf 7895918115861830975622) (lf 103916332482716) (lf 132506789159081) (lf 12215001142)) (node (lf 2214846489) (lf 56630687899719) (lf 140203773485287) (lf 12483231802)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 3260685) (lf 8560118005452542083208)))) (node (node (node (lf 1335429) (lf 7315267629) (lf 8265082710607389065360) (lf 3162407)) (node (lf 1695919) (lf 105015777091751) (lf 17114554575) (lf 15435874309)) (node (lf 50031738707987) (lf 105015911309471) (lf 7315742797) (lf 1187964)) (node (lf 3020202019) (lf 128107132035269) (lf 141303419314353) (lf 126458467762266))) (node (node (lf 1351813) (lf 3288719399) (lf 1761367) (lf 3277117)) (node (lf 3422773267) (lf 8120639513) (lf 811043) (lf 11274616839)) (node (lf 2214830101) (lf 32989107322912) (lf 1957999) (lf 102265856147496)) (node (lf 88859811120685952352403462) (lf 129207314784459) (lf 68726725247036) (lf 139653412798566))) (node (node (lf 6198790635083801870468) (lf 16040583343) (lf 50583642456138) (lf 3318163)) (node (lf 47832447000599) (lf 104466155389082) (lf 60480052543526) (lf 15704580202)) (node (lf 2080595991) (lf 598085) (lf 110620845065368920025317422) (lf 128655075131446)) (node (lf 26940786663433) (lf 13758980293) (lf 3219847) (lf 26940786663433))) (node (node (lf 1679533) (lf 3959873587) (lf 123709890977997) (lf 1089553)) (node (lf 13745439023113) (lf 4228341791) (lf 131957033337000) (lf 13422960712)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 140203773485231) (lf 119860189937736)) (node (lf 10994520702001000833058) (lf 13893198023) (lf 3211535) (lf 10994520702001000833058)))) (node (node (node (lf 1597575) (lf 11879686315) (lf 679955) (lf 3326247)) (node (lf 270353) (lf 104465954168998) (lf 1008926177661403294) (lf 16107044869)) (node (lf 120407194837147) (lf 140200551833775) (lf 8389533805) (lf 100065759117336)) (node (lf 11611218085) (lf 8560226109437932765320) (lf 8892402629997261095088) (lf 14630748250))) (node (node (lf 188423) (lf 4228243495) (lf 47834259308566) (lf 3211591)) (node (lf 84672462880915) (lf 101717107875993) (lf 7181459491) (lf 12482723847)) (node (lf 6241361941) (lf 3615931174303144902723) (lf 62129856929839) (lf 126455112319016)) (node (lf 100617059377319) (lf 981897982156300482) (lf 1040446) (lf 139653681234026))) (node (node (lf 368657) (lf 62125695688745) (lf 14832853147) (lf 3211631)) (node (lf 87421443301523) (lf 8389107771) (lf 130857454854342) (lf 1106044)) (node (lf 1319071) (lf 109964384813188) (lf 140203907735787) (lf 139650191573046)) (node (lf 252227970163589128) (lf 14832738501) (lf 3326211) (lf 252227970163589128))) (node (node (lf 647185) (lf 3959840787) (lf 15101288663) (lf 11275378728)) (node (lf 252219172996694036) (lf 8523341879) (lf 495455339820105770) (lf 14630920282)) (node (lf 2617548835) (lf 127008023044291) (lf 9372026984762097385646) (lf 13422755912)) (node (lf 129204227498147) (lf 16040714439) (lf 3326223) (lf 129204227498147)))) (node (node (node (lf 873787397950718084) (lf 11879686309) (lf 6241804357) (lf 3178801)) (node (lf 1319057) (lf 104465886920854) (lf 15101305041) (lf 1015813)) (node (lf 102815008776339) (lf 1144019320927797406) (lf 68727060930605) (lf 15033630744)) (node (lf 56627600613411) (lf 1663051) (lf 811059) (lf 16107962480))) (node (node (lf 1237127) (lf 11879702699) (lf 123709622509769) (lf 3195211)) (node (lf 10182728842672787832836) (lf 279256166205636650) (lf 7315431461) (lf 14362001415)) (node (lf 12684861595) (lf 111063963566275) (lf 69826572574799) (lf 11275305000)) (node (lf 127005338427555) (lf 7315497035) (lf 140754603065534) (lf 1015928))) (node (node (lf 630829) (lf 7583703085) (lf 6241869901) (lf 3342703)) (node (lf 118208171548823) (lf 8389107741) (lf 130857387475110) (lf 10201735192)) (node (lf 12819095703) (lf 47833655337027) (lf 132507192058063) (lf 15033909306)) (node (lf 101716705222823) (lf 1695823) (lf 3326217) (lf 101716705222823))) (node (node (lf 1302673) (lf 1548437) (lf 15101255887) (lf 12483338298)) (node (lf 6789122479188201341064) (lf 34638576148511) (lf 130857723322538) (lf 15436226662)) (node (lf 2886000675) (lf 1646665) (lf 62129789829200) (lf 15034138710)) (node (lf 129205167055019) (lf 12396576851988690042896) (lf 3195163) (lf 129205167055019))))) (node (node (node (node (lf 548899) (lf 1417261) (lf 132505178579145) (lf 3277089)) (node (lf 1695879) (lf 279253966913945622) (lf 14698602703) (lf 14630821978)) (node (lf 7969822190145161560200) (lf 69823216672799) (lf 7584194667) (lf 983057)) (node (lf 93469629776035) (lf 43985364631560) (lf 141303419347177) (lf 14362312790))) (node (node (lf 565253) (lf 8707709976289488486564) (lf 6174687252) (lf 3227955)) (node (lf 3422724115) (lf 66524279136297) (lf 843875) (lf 1105937)) (node (lf 1286173) (lf 34088887451680) (lf 132507057873069) (lf 10201563160)) (node (lf 56628540203047) (lf 12175328519692063703115) (lf 8389492796) (lf 131956831289446))) (node (node (lf 79791760533807327459983364) (lf 16040452267) (lf 123159866687640) (lf 3342673)) (node (lf 1237015) (lf 104466222637226) (lf 1892455) (lf 15435874311)) (node (lf 1302559) (lf 565315) (lf 69826438324271) (lf 119858981978166)) (node (lf 1384489) (lf 7315497029) (lf 3162371) (lf 1384489))) (node (node (lf 1417349) (lf 132503030833321) (lf 8389369933) (lf 1089543)) (node (lf 7896026205551422750854) (lf 1564735) (lf 131957033582792) (lf 12482723857)) (node (lf 2214830105) (lf 56630687883331) (lf 131407411994831) (lf 12483264570)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 3293453) (lf 8560118009301034123400)))) (node (node (node (lf 1597573) (lf 4094009381) (lf 712787) (lf 3211559)) (node (lf 927837191354318982) (lf 101717107859607) (lf 17114554527) (lf 15436128358)) (node (lf 10404224882845128286226) (lf 140200551866551) (lf 7315742765) (lf 17046683665)) (node (lf 3020234789) (lf 128107668906181) (lf 141303419117745) (lf 128657491050586))) (node (node (lf 1613957) (lf 4228259887) (lf 47834326425623) (lf 3309887)) (node (lf 10134659219) (lf 66524279021593) (lf 7181492323) (lf 11275395112)) (node (lf 4093911069) (lf 4765294659) (lf 62129856929895) (lf 117659019165736)) (node (lf 96218610196643) (lf 129206509461699) (lf 2089087) (lf 131957099724906))) (node (node (lf 7379382255801213173892) (lf 8781505959783715651750) (lf 50583642456090) (lf 3178861)) (node (lf 47832446984211) (lf 1548349) (lf 56631426072614) (lf 16107233392)) (node (lf 4228112411) (lf 630853) (lf 110621361578709332567638062) (lf 131953610063926)) (node (lf 26940786647049) (lf 15906480331) (lf 3227907) (lf 26940786647049))) (node (node (lf 918828892453732484) (lf 3691405347) (lf 123709890977949) (lf 1187973)) (node (lf 31337759301653) (lf 8523341883) (lf 1925227) (lf 14362001425)) (node (lf 123705863938201) (lf 127007083520195) (lf 140203773452495) (lf 15034024008)) (node (lf 10994736874783114616866) (lf 1695947) (lf 3244303) (lf 10994736874783114616866)))) (node (node (node (lf 1335443) (lf 11611234469) (lf 6107619411) (lf 3162411)) (node (lf 401425) (lf 104465954168982) (lf 1144037465017401502) (lf 16107217008)) (node (lf 102814874558611) (lf 140200551833759) (lf 7584194637) (lf 102264782405656)) (node (lf 774711505958748292) (lf 8560262138234951729288) (lf 9445818464107209818288) (lf 139652607492186))) (node (node (lf 319495) (lf 7449468967) (lf 5839044630) (lf 3227975)) (node (lf 1220629) (lf 12416524441) (lf 7315677253) (lf 12483354682)) (node (lf 6241624093) (lf 13356277955) (lf 69826572574823) (lf 128654135607336)) (node (lf 127005338443943) (lf 1053955576194228418) (lf 17249067247) (lf 16107110512))) (node (node (lf 630801) (lf 7583703087) (lf 14698504347) (lf 3244399)) (node (lf 100615582834835) (lf 68723570860077) (lf 130857454854310) (lf 17046683655)) (node (lf 10671579287) (lf 112163408068740) (lf 132507192090831) (lf 109963645616186)) (node (lf 252227970163572744) (lf 15906480325) (lf 3350935) (lf 252227970163572744))) (node (node (lf 385055) (lf 11289668611578869858322) (lf 15101288655) (lf 12214255621)) (node (lf 252215324504653832) (lf 8523341871) (lf 486447590205374506) (lf 1835025)) (node (lf 2885984291) (lf 127008023109831) (lf 9372022478413690945710) (lf 13422788680)) (node (lf 129205167038635) (lf 1958095) (lf 3227925) (lf 129205167038635)))) (node (node (node (lf 1089541) (lf 12685025453) (lf 6241804309) (lf 3211569)) (node (lf 1450129) (lf 1515577) (lf 17248821469) (lf 1089660)) (node (lf 120409073901723) (lf 4228358193) (lf 8389501005) (lf 126454038577176)) (node (lf 30239724216359) (lf 50033081278531) (lf 679987) (lf 1835128))) (node (node (lf 1368199) (lf 11879702695) (lf 123709622509721) (lf 3342667)) (node (lf 10268876947) (lf 279256166205636634) (lf 7248560196) (lf 14362402902)) (node (lf 10805813397) (lf 1613893) (lf 69826572574767) (lf 139649252048936)) (node (lf 127005875298467) (lf 5436448837) (lf 141304358904033) (lf 17046683768))) (node (node (lf 9887797121271134814212) (lf 7583703081) (lf 8389369947) (lf 3252619)) (node (lf 118209782161559) (lf 11658900734477227884572) (lf 132506789404873) (lf 11274616849)) (node (lf 1302679) (lf 56629748359235) (lf 132507192058031) (lf 126456320278586)) (node (lf 97318121824393) (lf 5436465223) (lf 3178765) (lf 97318121824393))) (node (node (lf 1433745) (lf 103366442385556) (lf 17114603735) (lf 13422862408)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 1071986469458493610) (lf 15704342545)) (node (lf 3422871587) (lf 44535120453641) (lf 62129789829168) (lf 126458199326806)) (node (lf 129205167022243) (lf 12396716465226540220432) (lf 3244315) (lf 129205167022243))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703019) (lf 132506252353741) (lf 3227941)) (node (lf 1433759) (lf 252231819058266134) (lf 17114554583) (lf 1835013)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 68727060930667) (lf 1187960)) (node (lf 1351717) (lf 43985364615176) (lf 132507057856721) (lf 139652339056726))) (node (node (lf 1122437) (lf 1433647) (lf 5503483924) (lf 3277107)) (node (lf 3422740499) (lf 3825541145) (lf 876643) (lf 10200743943)) (node (lf 1946378261) (lf 34088887386144) (lf 130307833036972) (lf 139648178307096)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 8389361724) (lf 15436021862))) (node (node (lf 79791760605864921497911300) (lf 12819226791) (lf 119311374549144) (lf 3178845)) (node (lf 47830433718291) (lf 104466222637210) (lf 61029808136231) (lf 15436144742)) (node (lf 2214846487) (lf 5167980613) (lf 69826438291535) (lf 15033876534)) (node (lf 26940786663461) (lf 7315628109) (lf 3187075) (lf 26940786663461))) (node (node (lf 1417373) (lf 797232803100295312) (lf 8389369885) (lf 1106053)) (node (lf 1253401) (lf 4228341815) (lf 131957033582760) (lf 12483436602)) (node (lf 10625473221738958618640) (lf 56630687948871) (lf 131407411994799) (lf 139650460008506)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 3326221) (lf 8560118009301034107016)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 745555) (lf 3227943)) (node (lf 1187857) (lf 105015642742935) (lf 17114521807) (lf 15704342533)) (node (lf 10404369013426366930962) (lf 140200551866543) (lf 68726792478797) (lf 17046839422)) (node (lf 10773096719422698307588) (lf 128106595131529) (lf 9445818464107210014928) (lf 131956025983066))) (node (node (lf 1105927) (lf 7449485359) (lf 5839142982) (lf 3350935)) (node (lf 10403094675) (lf 12416639145) (lf 6913024067) (lf 12214255623)) (node (lf 6241394717) (lf 5033730115) (lf 69826572574827) (lf 119858042454056)) (node (lf 100616656707747) (lf 129207314800843) (lf 1040494) (lf 15704457322))) (node (node (lf 7379454313395251101828) (lf 1450033) (lf 50033282596890) (lf 3342701)) (node (lf 47832447049751) (lf 4094124077) (lf 128108608413863) (lf 983047)) (node (lf 4228112407) (lf 112713432342723) (lf 110621361574202983892762670) (lf 12214796342)) (node (lf 252227970163589156) (lf 14027432133) (lf 3260675) (lf 252227970163589156))) (node (node (lf 253969) (lf 3691405331) (lf 121510666272924) (lf 10201636888)) (node (lf 18143619768329) (lf 4228309039) (lf 61030211084363) (lf 14362484822)) (node (lf 1008894837821505680) (lf 127007486189767) (lf 140203773452463) (lf 126457259802696)) (node (lf 102816082665643) (lf 16040714443) (lf 3260687) (lf 102816082665643)))) (node (node (node (lf 1597587) (lf 12684992683) (lf 5839151171) (lf 3195179)) (node (lf 663569) (lf 101167352037526) (lf 1144034166482518174) (lf 983045)) (node (lf 120407060603027) (lf 860289795624386718) (lf 7584194605) (lf 117657945423896)) (node (lf 1368103) (lf 8560262142083443769480) (lf 9445818464106941382832) (lf 15436873830))) (node (node (lf 581639) (lf 7449600047) (lf 14430036119) (lf 3342663)) (node (lf 1677893651) (lf 101717040758936) (lf 7315677221) (lf 13422362631)) (node (lf 3394471143134332141588) (lf 13624713411) (lf 62129856897103) (lf 131952670539816)) (node (lf 127005875314855) (lf 1679437) (lf 17249067199) (lf 16107143280))) (node (node (lf 368645) (lf 3288703017) (lf 120960977551514) (lf 3285391)) (node (lf 118207768879251) (lf 68723570860061) (lf 127558852591782) (lf 17046757502)) (node (lf 12819095707) (lf 112163609419908) (lf 132507192090799) (lf 117660227125306)) (node (lf 97318121824421) (lf 15906611405) (lf 3178761) (lf 97318121824421))) (node (node (lf 647199) (lf 1548473) (lf 17114603739) (lf 12214902838)) (node (lf 252219172996694024) (lf 8523341855) (lf 495454789460115498) (lf 1835153)) (node (lf 3422855203) (lf 7896134315035445444742) (lf 1974385) (lf 139651399532616)) (node (lf 102816082649251) (lf 1712209) (lf 3277077) (lf 102816082649251)))) (node (node (node (lf 73733) (lf 15906250925) (lf 5570600981) (lf 3309873)) (node (lf 1712273) (lf 3825655849) (lf 17248821465) (lf 17046683653)) (node (lf 120409073868947) (lf 4228259873) (lf 8389500973) (lf 128653061865496)) (node (lf 56628003282983) (lf 58829979607107) (lf 6577340466) (lf 1835132))) (node (node (lf 1630343) (lf 12819243183) (lf 119311441666201) (lf 3178833)) (node (lf 10537312403) (lf 105016045559979) (lf 7248560164) (lf 14630838362)) (node (lf 12684894365) (lf 4899512387) (lf 69826438324327) (lf 102266795671606)) (node (lf 127005875364007) (lf 6241787981) (lf 17249059056) (lf 17046683772))) (node (node (lf 1286289) (lf 91882494582086001678942224) (lf 6241869853) (lf 3187075)) (node (lf 118209782145171) (lf 12685107373) (lf 132506789404841) (lf 11275477032)) (node (lf 1564831) (lf 47834058006599) (lf 140203907735759) (lf 128655343566906)) (node (lf 128104447385737) (lf 7449747535) (lf 3195149) (lf 128104447385737))) (node (node (lf 1695889) (lf 1499191) (lf 15101255839) (lf 14362001413)) (node (lf 7969822190145161576596) (lf 69823216705583) (lf 129758144315562) (lf 15704662122)) (node (lf 11208532131) (lf 44535120437257) (lf 62129789599792) (lf 128657222615126)) (node (lf 837765199746654370) (lf 12396716465226405969936) (lf 3277083) (lf 837765199746654370))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2394c2a90e51 0x17ac03c47c1866e 0x172433085ea8f87 0x6943e2c00700f2) (w 0xd2c3b647c78346 0x171432f85dc8f93 0x13fa3e5c00700ba 0x171400347cd8762)) (q (w 0x1f3e29684ca8b8b 0x1f4602e85cb0bbd 0x198430145eb8bd6 0x177e02e81670bbe) (w 0x140411183cd00d9 0x68414147d389f6 0x1f5e06582848fab 0x1f6606780cd0f8d))) (q (q (w 0x2323edc4a709ed 0x142427847dd8496 0xfcc3ee47df894e 0x8a611481ea87e7) (w 0x172c2e484a9000d 0x1f76207859e8b97 0x13023f0c4a5097d 0x103c21347e38696)) (q (w 0x1f9e1b3842e8fcb 0x197431a47e9882a 0x183e32e860e8c6b 0x8c3f5c4a50981) (w 0xd8426447ed804a 0x1fbe29a85b086c3 0xa423f8c2af052d 0x843f24291855e)))) (q (q (q (w 0x6dc14b47e5804a 0x1fd62ac85ba8fe7 0x109a3fbc2d30b4d 0x1fe60128021081a) (w 0x16ba3fdc53b0b5d 0x1ffe21787fd87ca 0x17ea400c5130fc1 0x57c18d45fb8cc2)) (q (w 0x1f9423986829007 0x20161ef85ae8fcb 0x1fc2403c2470119 0xdc42694809836e) (w 0x203618682c69017 0x132a407c1b709a9 0x1332408c4a50a6a 0x20561b18813894a))) (q (q (w 0x1a2a40bc4a50991 0x151c2d748198fda 0x207608f82ca9037 0x1a1a40fc5130b45) (w 0x1a1e3fc867f0fca 0x17ca3f2c2f30b65 0x16922eac0790baa 0x208616985f38a26)) (q (w 0x12b4411c3630991 0x209e0cb8296904b 0x1a3a414c22f0651 0xd6426d482b8a12) (w 0x20be29585ae905b 0x19fa418c1af052d 0x137426a48338ff2 0x20de1b88438906b))))) (q (q (q (q (w 0x134a41cc5990fc5 0x10407c483b86de 0x20fe2ae8596907b 0x1352420c3d306a9) (w 0x792421c55d0376 0xf2c1aa4845836e 0x197c31c4847866e 0x21261a584bc8c73)) (q (w 0x168a425c5070b45 0xd8c217484d8a12 0x17162e385c4909f 0x1722e3c23103d5) (w 0x138437545dd8bba 0x141442448518696 0x215629f85ae90a7 0x13dc27983bb0741))) (q (q (w 0x834104832289ef 0x17ae2f5807890af 0x12f22e4c6610b91 0x216e25388598a0a) (w 0x167a42ec2f30511 0x14242d2485f84d6 0x142c1a684bc90c3 0x104c3e5450b894e)) (q (w 0x9cc2cf48638822 0x219e20b85c490cb 0x132a1a4c3490979 0x9ac14248698a7e) (w 0x21b629f84c890d7 0x135a437c4a7097d 0x6f426d4871837a 0x21d6206859e90e7)))) (q (q (q (w 0x16ca43bc40d0849 0xd641c9487985ca 0x21f629785ae90f7 0x108a43fc40d0845) (w 0x9742be48818696 0x221606584309107 0x10c2429c4a710a5 0xd2c3754887881a)) (q (w 0x108c1ac833d0722 0x27c04c8499085e 0x1266377840d08b2 0x1bda444c40d109d) (w 0xd6421744998932 0x12940d184ca9117 0x11c4239846e911b 0x11be24c806100be))) (q (q (w 0x132a24cc0dd0205 0x140c25e488f8342 0x14b425684c89123 0x225629a85ae9127) (w 0x225e26e84a50df5 0x12f244cc5130b55 0xe44375489b8a26 0x12ce259859e913b)) (q (w 0x1c0a44fc3630865 0x17b403c48a1903e 0xa143ec82828bdb 0x21be282886e9147) (w 0x16c2452c363102d 0x103c44048a785da 0x22ae29585b09153 0x14242c985510dfd)))))) (q (q (q (q (q (w 0x22b604f809d0a06 0x16c2457c4a50b3d 0xd2c1c048b185ca 0x22d640f870a9167) (w 0x22de25285131091 0x168a45cc5130af5 0x103444048bb88b2 0x226e252889a917b)) (q (w 0x2641ac83631139 0x9742c0489d813e 0x2306186829a917f 0x3442f786570bf1) (w 0x197c32848c380f2 0x22b626e88ac8ca3 0x17a21dac3370769 0x129c3d145e98cbe))) (q (q (w 0x15842cb48c5894a 0xc3c2dd48c784c6 0xf440348c98ac2 0x232e1738282900f) (w 0x129442448cd84d6 0x2346169875e919f 0x10ba469c15f0631 0xc142d948d587ba)) (q (w 0x23661b1843491af 0xa4a46dc1bd0535 0x197c31848dd836e 0xb1409d87d28c63) (w 0x31414c47d38596 0x237e25284ca8533 0x1692470c5130af9 0x60c16248e3859a)))) (q (q (q (w 0x238e28988e291cb 0x2212473c04901f5 0x172400348e98b3a 0x16441e885968b93) (w 0x23ae2cc84bc87a3 0x1792476c415085d 0xa0a2f2c05d0c96 0x13e2477c237046a)) (q (w 0x17a403c48f1874e 0x148c292806c8bd3 0x23d60ac82c691e7 0x41247bc11d058d) (w 0x1241cb48f98092 0xebc2b284f891f7 0x9b40c784be91fb 0xb442348ff8b36))) (q (q (w 0xed61e583b4908f 0xd5a0cac02b0329 0xb41a84357805a 0xd56016835486a3) (w 0x5ba0e1c03d0385 0x274134416f8136 0x39601d80e484d3 0x38a0e0c03d0381)) (q (w 0xfc1f940e38076 0x81e103822887e7 0x12a026c0390099 0x26c0b8404b8072) (w 0x8a604e826682e3 0x102a061c0290185 0xe40274267813e 0x13e01683528073))))) (q (q (q (q (w 0xde21a9c03f06ed 0xb44204377807e 0x2ee01080ba86f3 0xffa023c01f008d) (w 0x25c1fe43ff812e 0x10e00f804287fb 0xfea022c01f0089 0xdc1b543fb812e)) (q (w 0xda601b836886d7 0x69a0d5c0350355 0xd40d441a7806a 0x34601980d08353) (w 0x59a0c7c023031d 0x25412f41678126 0x102e296882484bf 0x1f623e3c0350f8d))) (q (q (w 0x173400347d98066 0x173e2e780068b9b 0x1a2e8c5d1000d 0x178c02e40078ba6) (w 0x17862f0805c8ba7 0x1e202ec5e700b9 0x17c403c45e38bde 0x179e314827480f3)) (q (w 0x9d22f7c62504e9 0x188c13a45f18c42 0x9d631382748c43 0x1852305c65f0c15) (w 0x197c2f846158cbe 0x185e33086168be3 0x1922311c6610c75 0x198431046258cc2)))) (q (q (q (w 0x176632e85d88c43 0x181a2fac65d0be9 0x19742e646078cba 0x17be32e85ee8b9b) (w 0x174a2e7c6570b9d 0x195c2f145d38cae 0x174632585d08bc7 0x176a03cc64b00f1)) (q (w 0x18bc30945db8c5e 0x1e31780068c27 0x6a02ec62f00b9 0x21400d403b8076) (w 0x189e331801a810b 0x6a017c02f0035 0xfc00d403d807a 0x206040801a807f))) (q (q (w 0x6a041c0830035 0x1afc00d46298d4a 0x18ee35a801a8c5f 0x6a324c6ad0035) (w 0x1aa400d464b8d8e 0x197635c801a8caf 0x6a32fc6cb0035 0x1b4400d46618dae)) (q (w 0x1a96361801a8cc7 0x6a354c6d30035 0x1af400d46ad8d62 0x6e366801a8d63) (w 0x232007c00f0119 0x4c04640118022 0x236333808c8027 0x10a023c031008d))))))) (q (q (q (q (q (q (w 0xc402240438062 0x11e0488046808b 0x112021c0910085 0x9c02640458122) (w 0x12e013804a809b 0x189a01cc0270071 0x19940174627803a 0x18a63358628805f)) (q (w 0x18ba046c66d0119 0x19ec31d462f8d0a 0x192633986488c77 0x195a325c68d0c95) (w 0x19f432e46578cde 0x197e348865e8cbb 0x198a330c6a10cc1 0x1a2435246638d32))) (q (q (w 0x19b634e86a88ccf 0x1ac2342c6770d59 0x1a5400d469d8d02 0x1a960c687e08037) (w 0x9ac173829f0fa9 0x13e410c85008d53 0x14a627c85290433 0x167c266842d050d)) (q (w 0x1ab625281a1085b 0x1ac601f803d09b5 0x13ea35ac0690241 0x26401c46b98426) (w 0x1af60ae80e28073 0x1afe2c1858509f1 0xfd42b980870929 0x144c28487ac8ae7)))) (q (q (q (w 0x1b1e25384bc8d87 0x1f9439f46cb8cbe 0x1b4616988608d9b 0x2314369c5090979) (w 0x209636387b28daf 0x13c2420c1590241 0x14243d949018a5a 0x16ca412c8251207)) (q (w 0x1b36366890585da 0xdda434c4ad10d1 0x1374269490787e2 0x140410c81fe9213) (w 0x13e210cc08b07da 0x23cc27d490b91e6 0x6ec26d490d83fa 0x9141248184921f))) (q (q (w 0xab402081d49223 0x24560ac81229227 0x197a48bc5090e95 0x7f43e9491990c2) (w 0x247616983229237 0x1244009491f85ce 0x7c427e4921891e 0x249613582829247)) (q (w 0x1f0a493c4150861 0xd3421145fb8bf6 0x24ae1a2836a9253 0x1e822fdc5fb0219) (w 0x44317492d8b66 0x1bce3798013001e 0x1f2a497c2e70ea5 0x31414a410b8216))))) (q (q (q (q (w 0x24ce253859e9263 0x24d618082ff0bd5 0x167a49bc2530afd 0x9742bf4939895a) (w 0x24f60d088689277 0x7540e981730355 0x24fe06e82948357 0x1f124a0c25d0645)) (q (w 0x220a4a1c19f0336 0x1b142f549458a5a 0xc042d949478df2 0x148402e864e8603) (w 0x104420985c48c9f 0x166420f84c09293 0x1e5c29a879a883f 0x25362a884d29297))) (q (q (w 0xe1a4a7c45b1251 0x1040e949518082 0x4c007803c92a7 0x7ce0f984fa92ab) (w 0x108a4abc34b0985 0x73a1a0c4110682 0x108a4acc22f046a 0x75241cc34b1072)) (q (w 0x25524adc091012a 0x20da4aec1bd06ea 0x10343c34837887e 0x25860c181fe92bf) (w 0x258e20884130b91 0x172a4b2c53f0f31 0xdc426d45cb8956 0x17741a085c892cf)))) (q (q (q (w 0x202a1a0c0b9016e 0xd2c1c1480b89ba 0x25ae05c80f892d3 0x10ba4b6c34d0bd5) (w 0x1064218496f87ca 0x2a406849718142 0x198a054c435085e 0x4432440d18022)) (q (w 0x53c0a480f692e7 0x624431842292eb 0x20e641c834b0a3a 0x16924bbc3c904cd) (w 0x1a924bcc2d50a3e 0x14f449b497b8a3e 0x25f60218384926f 0x12ac25483c70f95))) (q (q (w 0x26060d0892492ff 0x115a4c1c1bf09b5 0x1041c1498582b2 0x26261d1844e930f) (w 0x7b24c5c2fd0fad 0x103421741ed8c2a 0x96428d857c931b 0xd6c20b842e931f)) (q (w 0x2646207842286b7 0x264e19b83cb06a1 0x2656258819b0995 0x265e117823503a5) (w 0xb544ccc51b0b49 0x266e16b85a685ab 0x26762648599085d 0xfec4cfc05d0c89)))))) (q (q (q (q (q (w 0xdc01984329343 0x27c23784a29347 0x14f42d8446f8136 0x15fa4d3c2ff134b) (w 0x25524d4c097012a 0x1e8a4d5c47f08f6 0xd4a4d6c87d0a6a 0x25a24d7c33907d6)) (q (w 0x119449a49b18082 0x144c2c049b388ce 0x26de207844c936b 0x25c04883870dd1) (w 0x26ee2a884d49373 0x26f600880130075 0xfea3e7c4ad0f9d 0x3c33349bf877a))) (q (q (w 0x26824e0c6f70022 0x168c16d82d9077e 0x59419549a18b4a 0x85c16549c385b6) (w 0x32c39349c5858e 0x272619a8376938f 0x272e1b283670f89 0x12bc14380cd0b99)) (q (w 0xb642d542878342 0x54c0b749cd8a3e 0xd341a287ca939f 0x1334064894293a3) (w 0x27562b185ba93a7 0x109a4ebc40d1109 0xd2c33e49d98b32 0x135411e822893b7)))) (q (q (q (w 0x277e443868093bb 0x2324f0c16101f5 0x12d421149e38906 0x154440549e58b3e) (w 0x27a625c842693cf 0x130428f818910c5 0x1194233841b097a 0x16643358665003a)) (q (w 0x27964f285a290c7 0x19724f5c4150b3d 0xbcc14149ed8726 0x27c60fd84fa93df) (w 0x12f24f9c2d30b49 0x23bc2be49f58842 0x4c443b49f784aa 0x4ac43b49f9826a))) (q (q (w 0x27e419289fb825e 0xef41df887e93fb 0xca4096832293ff 0x280e19783a09403) (w 0x11942d14a0587c6 0x18ae2e9862a940f 0x9c204843b0731 0xf0c2d14a09805a)) (q (w 0x28362a185e89417 0x1a44365c5090d95 0x283e006800b0012 0x1034508c4730d39) (w 0x130c4bf84c09427 0x19ac332801d10fe 0x28561af842e92ff 0xb1c48ac4771229))))) (q (q (q (q (w 0x7ec18782ca942f 0x286e125831a9433 0x13ea50ec60f0351 0x7ec1654a1f8482) (w 0x288e263842e9443 0x2896207845d0849 0x1a7451284730c5d 0x3f432b80cb01d2)) (q (w 0x34005800902c2 0x3a60628029004e 0x586207845d13c9 0x6640e389d112fd) (w 0x33433782b50c92 0x18bc23986810196 0xb6c16c827d02c2 0x3a41928329059a))) (q (q (w 0x1994014801d0056 0x19dc14282830cd6 0x24005800d0cda 0x11742d340e98d12) (w 0xf1c4b1842282c3 0xd343f584bd0312 0x132c1f287c30fa2 0x19ac332801d099a)) (q (w 0x19dc151869892c7 0x278e24089e2944f 0x18ba074ca2701d1 0x2c004847702c2) (w 0xb3450b4a29801a 0xbcc35082e500c6 0x2c33b82e70c76 0x28a450bc009001a)))) (q (q (q (w 0x24006800b0cda 0x19dc07482f30d42 0xd1421140e98d12 0xc44240808c9457) (w 0x16f446485530b76 0x207c28486950cbe 0x9ac31d86890b46 0x34005867701d2)) (q (w 0x11dc31740e98012 0x19b4074845d0d12 0x3a6004800b001a 0x19dc07487e50d41) (w 0x28a6514868881d3 0x3400580091231 0x278c48a8a189233 0x1a8403189190d12))) (q (q (w 0xb9c31d866d05e6 0x24005800d0cee 0x212248ac689142e 0x144c4ecc34b13b2) (w 0x119405087ca942f 0x207c14282db05b2 0x166c25584a90b4a 0x199400e8a171092)) (q (w 0x19dc48a8a270cd6 0x2c006866d0a26 0x275c32b4a178012 0x197421d84410d02) (w 0x240748689142e 0x285e33b800d0016 0x32c271887b0865 0x1a0432b82b7081a)))))))) (q (q (q (q (q (q (q (w 0x9c21d84410812 0x1a5433b80e9005a 0x2c006827d142e 0x21ee014802b0012) (w 0x12a414280a10b99 0x2764424859b0956 0x1a242f0887b0cfa 0x19ac332801d08ca)) (q (w 0xb6c33b8a27122a 0x34166866d05b2 0x19b42d180090016 0x28b6004800b001a) (w 0xb3432e887b0d11 0x21ee004800b001a 0x107c4a481730505 0xd2c21484230b3a))) (q (q (w 0x168428e85dd10f6 0x19b416d82d9145a 0x24543358665003a 0x340058009144e) (w 0x169c336487b8cee 0x21ec006800b0012 0xe0c1ee83fc945b 0x72c1a58387145f)) (q (w 0x187450b822b04be 0xc9409787d10c82 0x245443d83230416 0x28b41e3801d144e) (w 0xf742f44a178cd6 0x73412883870706 0x173419f84c1031e 0x51c2cd826f04da)))) (q (q (q (w 0x181c50b82890506 0x4bc1e385e10bba 0x199400e820b145a 0x21ec19283230cd6) (w 0x245651389150cee 0x2c00485a50cd9 0x21ec48a8a17801a 0x9bc209859e90f7)) (q (w 0x3a421d8688922b 0x10344428676944f 0x19bc22086888cef 0x197451386810cee) (w 0x2c00480e910f6 0x8ac19140e9801a 0x70c14d46778466 0x289e12381c290f7))) (q (q (w 0x16ca134c23f04d1 0xfd427c4a2d8292 0xebc2d285031463 0x238e471866c9467) (w 0xb3444a8a290d41 0x24015827d0cda 0xa74014800d0016 0x237413481e09453)) (q (w 0xac1548673036e 0xa740748065004e 0x28de2068432946b 0x15dc5148a350d19) (w 0x137c0db81e29453 0x9c01582a90ce6 0xc9a51ac29d01d2 0x9c172828f13c2))))) (q (q (q (q (w 0x27b2147c0e90052 0x1a0404683630806 0xa3c14a80dd01b2 0x98c0cb84cd06b2) (w 0xac0f381e3049e 0x9c006800b0012 0xa3e25280e9005a 0x1a7406e843d0871)) (q (w 0x2c004835906c6 0x19124f0c0e9001a 0xf7c1fe80430bb6 0x278426483810706) (w 0x19f4424834b0a3a 0x19b4166828f09c6 0xaac339866f04fa 0x2c004802b0552))) (q (q (w 0x1a5414e8029001a 0x1a5451a864b094a 0x3400580091452 0x155427c428f8d12) (w 0xa3c34c45db875e 0x19ce17b85ea851f 0x16ea34cc5b30d41 0x9244f149e1861a)) (q (w 0x3a418685bb0526 0x27b61ae838293c7 0x16ae28e84650b55 0x167c05281770be1) (w 0x284c213441d883a 0x18bc28f85dd083a 0x169c22e84670d12 0x241a585a5096e)))) (q (q (q (w 0x19ac006800b003a 0x16ac15c80e904fe 0x218c2134a13859a 0x1774271841d0c92) (w 0x12dc25d84670d2a 0x16942d385130a3e 0x34005801d0012 0x16ac074827f0cd6)) (q (w 0xb8c15c8a130cba 0xb34336806300ca 0x24015802904fa 0x278a25bc00d0016) (w 0x70c14949e38b7a 0x3a400582bf03f6 0x284c41784fa9427 0x232509c4e309ba))) (q (q (w 0xafc0fd829501b2 0x2dc2a8866f09f6 0x129421385c50d1a 0x1f8c2cc84ab0952) (w 0x1a84509867d0696 0x18bc2ee8a3313c6 0x117423386950d12 0x169c28185130a3e)) (q (w 0x197c2d584b70b4a 0xb34171866d10c2 0xa400e802b04fa 0x19ac332806500c6) (w 0x34005800901d2 0x284e40283fc896f 0x253432583631421 0x1a84509838106b2)))))) (q (q (q (q (q (w 0x18bc02e89e30c8a 0x169c22e84670d12 0xd2c2d585a50a3e 0x2c004866b003a) (w 0x16ae2bb84b7001a 0x31427d82bf0529 0xddc20684330aa2 0x28cc1c9868106b2)) (q (w 0x1a2431784091412 0x169428185a708ba 0x12dc074802d004e 0xb3433685ab0cba) (w 0x246400680090016 0x3400580090cda 0x102434444b7859a 0xac25b827c8b57))) (q (q (w 0xb8c13e44b78052 0x19403180290056 0x238c13e42e3896e 0x2401582e30036) (w 0xa6014800d0016 0xfdc015c24f0b25 0x12de29f85b085c7 0x238e0e18249143d)) (q (w 0x272a48cc8950035 0xa6a4f1c0c9018e 0x38443d4a1181c2 0x21ee074800b010e) (w 0x19b416382cd02c1 0x24006800b0c5e 0x18c262887b0246 0x118c2d340638012)))) (q (q (q (w 0x1a6250fc2db10f7 0x3a403182e5061a 0x59405c813680c7 0x17342f0845f0212) (w 0xd341a2859f04e6 0x19ac332801d081e 0x24169866c826f 0x285c34cc00d0016)) (q (w 0xac409b8656942f 0xa4006800b0012 0x4de33d80e9094a 0x129409b82710fb9) (w 0x1044f641378cf6 0x1f0c175832293db 0xccc0cf81c7073a 0x129433586651026))) (q (q (w 0xe5420484e6873b 0x10ec1ce83590722 0x1a242e289ed0cba 0x2dc1e387d10bba) (w 0x103c21384230172 0xac432b87eb0312 0x19940168027003a 0xa414780e90cd6)) (q (w 0x4dc33d8a17098a 0x24324862f00c6 0x19b209bc00d0016 0x19ec50b81370a3e) (w 0x34005800900c6 0x18e031867b0d32 0x18e03184730d11 0x258a09bc3631361))))) (q (q (q (q (w 0x7440e9818d04a2 0x32406381651286 0x199400e80f501f2 0x109c1a284a50cd6) (w 0x13bc1d2439d881a 0xccc31184bd0776 0x67c4a187c3068a 0x204c26480c9018e)) (q (w 0x19ac332801d0866 0x2432484a50fce 0x1a04206800d0016 0x744f143bb80c6) (w 0x221c277c66b0cca 0x24324819f0336 0x18c340800d0016 0x25b44bf467b8776))) (q (q (w 0x7412b8251039a 0x73a4b1c66b0cca 0x277a4b6c257031a 0x11dc350497f80c6) (w 0x119c33646a18a92 0x73c075896310ee 0x1a84277818903a2 0x132c4bf80c9018e)) (q (w 0x195c3f383bb0cf6 0x2432484a5051e 0x1034224800d0016 0x3a415880630d02) (w 0xac407443bb8052 0x3ac44344ef8052 0x324443467b83a2 0x258e512866c8d43)))) (q (q (q (w 0x199400e8943016e 0x2432487e70cd6 0x1a8420a800d0016 0x1f424bfc0630d02) (w 0x256443b87c308be 0x25fc265896d0cf6 0x199400e87e70d42 0x1a0420a828f0cd6)) (q (w 0x1294277865700c6 0x19243f58345069a 0x19ee006800b0012 0x1f424bfc0c70865) (w 0xe7405c834108b6 0x67c0e487c30bd2 0x6343358665003a 0x3c419443418312))) (q (q (w 0x272c128823703a6 0x19ac332801d016e 0x26c613982ba873b 0x204c265839d12c5) (w 0x6243f386a10682 0xa3c27786570cf6 0x2c0048649094a 0x18c3408415001a)) (q (w 0x2c00483bb0c5e 0xa6a031c689001a 0xabc0314341818a 0x203a031c02901d2) (w 0x554071439d89be 0x147c16c85a48777 0x2c004866d09df 0x65c41a467b801a))))))) (q (q (q (q (q (q (w 0x2448981cf0cba 0x19f2407c00d0016 0x13541ac84dd0706 0x72e0cb81cb09b6) (w 0x197426e84090b25 0x1a240e581d10082 0x203c1278503096a 0x169428986950aa2)) (q (w 0xabc32488610cbe 0x2401480e90cc6 0x18c346800d0016 0x16ac2c941cb851e) (w 0x16ae031868d09ba 0x93c0e584c113b6 0x144c34a8551101e 0x218432f85a50a06))) (q (q (w 0xa3c33182af0c92 0x24336802901d2 0x18c346800d0016 0x119c4cf83fc8397) (w 0x19ec335801d0b4e 0x25441c183dd0a3a 0x9740e581cd0976 0xa407482af0c92)) (q (w 0x3400580090cda 0x198c2d5865c8cc7 0x1a542a885a50a06 0x18c346824f04ba) (w 0xabc32488610cbe 0x24336802901d2 0x16aa331c00d0016 0x1a542a884dd13ba)))) (q (q (q (w 0xabc03285030a26 0x18c34680e90052 0x104517895080cb 0x1f4433e86410b57) (w 0x144c28e84bb00ca 0x72c33189c30b4a 0x19ac00e88610cbe 0xa407482af0c92)) (q (w 0x34336867b051e 0x19720e5c0090016 0x168432f883900ca 0x19ac332801d0a12) (w 0xb6c33d82af0c92 0x34336802901d2 0x1960e580090016 0x2dc2d183bf0f95))) (q (q (w 0x276425584a912a2 0x199400e88490696 0x19ec15786490cd6 0x19b401480e905b6) (w 0x72c004800b001a 0xf7c441428f80ca 0x19ac00e83ff1342 0x6fc47b808c87ff)) (q (w 0x242426a836f0516 0x22fc34a855109ba 0x18bc3e8864107fe 0x19ac00e845d08ca) (w 0xabc32480630d1a 0x18ec33682db0cf6 0xb3401480e90d32 0xa3c32e80650396))))) (q (q (q (q (w 0x23600680090016 0x2c00685a30cd9 0x25fa317c0650012 0x28241c9868106b2) (w 0x1a542e284dd0812 0xffc25f88bf0312 0x283c32084a7068a 0x1a243e885dd0d22)) (q (w 0x18bc4318465011a 0xb6c032828f0cba 0x9c00e866d0396 0x1a343358665005a) (w 0x3a4157864900c6 0x3400580090052 0x31421a40098cf6 0x65c4b6400b86b2))) (q (q (w 0x762b389f0801b 0xa400482b10cdd 0x38414a400981d2 0xa60c487ca804f) (w 0x324218402d831a 0x67c4ac84ca80c7 0x1f84352802880cb 0x102426e83928053)) (q (w 0x3a61d28332811b 0x136a0e5c7e706ca 0xf2c1d9428f8ac6 0xffe20a888a8727) (w 0x23ca036c00900d9 0x243e9462f8012 0x199600486b08cc7 0xf201fc009007d)))) (q (q (q (w 0x24042403d8012 0xee004803a810b 0x242a040c0090101 0x24041466b8012) (w 0x19be004891a8107 0x255233dc0091219 0x244ae467d8012 0x1a2600489bc8d03)) (q (w 0x17aa004c0091355 0x3c32b468d84b6 0x195e36d80110026 0x1a4648a826d0b99) (w 0x1a5601280230985 0x1a663b288cb0ea1 0x4400780130d09 0x14741a446b18dc6))) (q (q (w 0x1f4e0da84d48693 0x4a42fd480f89be 0x113e227844b029a 0x4342fdc2710b3d) (w 0x1f0c2ff85cd0b96 0x49c11b85e30bda 0x16cc1f1814d0146 0x1b20a6c44b136e)) (q (w 0x274a1ebc3d70282 0x151c2cc84170832 0xf8e4ce842f086a 0x169c28c82d70bb9) (w 0x8b44d248398b46 0x222e2ea865a90c7 0x232e16f82e100d9 0x13c2479c1fd09fd)))))) (q (q (q (q (q (w 0xb4c39f48f78a0a 0xddc19c84f89217 0xe443e08354921b 0x1fc0308585121a) (w 0x1314215809f0132 0xe5c4e48398921b 0x26403f890d1237 0x2436262842b013e)) (q (w 0x3140cb82910dbd 0x236426680a907c6 0x17e448686eb06c6 0x14ac29f85e30dfe) (w 0x16bc17282f705ea 0x1a8c04786690b66 0x206c2d685bf094a 0x1bdc23787e50dc6))) (q (q (w 0xe6419a83548153 0x27c04c8061072e 0x14ec0c487c480c3 0x105c2d784c10a7a) (w 0x1a8c04786690b32 0x12f4289870a87c7 0x14f429d87c30b96 0x16bc351808f0cd2)) (q (w 0x16fe26e8703067a 0x17e626788790535 0x1b8c2fc85bf0721 0x26406580c9018e) (w 0x16fe06286fb013e 0x26404d82b10205 0x2d41f184268bf3 0xe441ac898c87c7)))) (q (q (q (w 0x33c06683e3067a 0x1b6c07e85f90dc6 0x27c04d80990b7e 0x137438184e10dbe) (w 0x2a403080c50df6 0x13040c485c887c7 0xe441b5833d0c66 0x166420c84170a76)) (q (w 0x10d421885af06b2 0x137436f870307c6 0x19a41bd806109c2 0x1bec351809f0132) (w 0x14ac26940618152 0x16fe281859287c7 0x41408180ad01c9 0x40e2e78274815b))) (q (q (w 0x6dc3e8896d0dbd 0x8dc14d87c3032e 0x19a42d985af05ca 0xe1c1df86a3011e) (w 0x32c06480eb0dc6 0x4cc07e86db01da 0x28542118427016a 0x26c04c840d0696)) (q (w 0x1843758887018a 0x8e2030c0a90df6 0xc0c29e8253033a 0x6dc15981e48153) (w 0x2b2075c09d0132 0x2b604d809900f6 0x3b6215827f056a 0x48c05e80b101f9))))) (q (q (q (q (w 0x17c2db8477058e 0x11bc04d809900f6 0x97448f86e704ee 0x1c3c23785bd0e06) (w 0x3b436f829d00c2 0x1bdc215827f015a 0x141c37f405f8e16 0x2b629585630afa)) (q (w 0x115a076c47d0ddd 0x11742d1419d823e 0x94e23b86f28473 0x1ec03f845d0dee) (w 0x1fdc373427580fa 0x1b9e28484be8bf3 0xc8a37fc11f0591 0xbdc50647c58416))) (q (q (w 0x16cc2d785dd05ea 0x11cc03086ee921b 0x2576417859492ab 0xc8a4b1c2f30fad) (w 0x11744c8496d85b2 0x16bc1a2814c92ff 0x103c0a6c4250846 0x11cc38786f308ba)) (q (w 0x1ec334807f08fa 0x1c2c351808f00fa 0x19a40a6499d8dde 0x267420686a3011e) (w 0x1c3c2de88a0829b 0x5420a6c70b029a 0x5460648a2d05ee 0xbd4450c5490b61)))) (q (q (q (w 0x23c40d87c3133f 0x22b437d49ab8d46 0x17fc08781511356 0xf1410885d30fa2) (w 0x108c2d385a30fee 0x111c21280b70172 0x1c0c2de870f00c2 0x1c2c0478669116a)) (q (w 0x267420686db0856 0x1174129410f829a 0x1ec03e807f0e16 0x1f0a087c10f029b) (w 0x1a8c04782f505ee 0x1c3c24f806082a3 0x2662030c99d021e 0xc0c2d8410f85b2))) (q (q (w 0x14f42d742538a7a 0x12a42f3859e8607 0x1e431a836b000a 0xbd429a80c70bda) (w 0x2214218842f05da 0x1a8c04785b30b5e 0x111c3ff806306f6 0x11bc20686db0856)) (q (w 0x179a24fc99d00c2 0x6244d98079018e 0x168c03188850862 0x167c3ff84bf12f6) (w 0x225c27186fb0dbe 0x165c281844709ba 0x16bc29582370b2a 0x19a424f87030b66))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c04f809d011e 0x103436d842b0e16 0x186030846f133a 0x41c166880d0bf1) (w 0x9d437989b702c2 0x1f403d807f08ee 0x1b8c030870f0e16 0x267420686db110a)) (q (w 0x110445e86ea80c3 0x3b4030846f013b 0x175c4be409f829a 0x2d406280fc829b) (w 0x26444e88770866 0x27407644478136 0x20b4219409d80c2 0x2b4062828d08df))) (q (q (w 0x109405a80fd020a 0x103404d809904ba 0x3aa056c05f0dc6 0x1b8c05686df10a2) (w 0x111c37d405f80be 0x21fc19e809d00be 0x10342de87030e16 0x17e04f806101da)) (q (w 0xc9a04ec2550d19 0x18042ee816705b2 0x27e385808f0cd2 0x17a056c2a30511) (w 0x16ca02fc70b04ea 0x17c38780ed85ee 0x41405a842484eb 0x1b8a04cc09b0132)))) (q (q (q (w 0x2643f2809b8562 0x2554379845d081e 0x18403e807b00fe 0x1ee02f870f0e16) (w 0x108a03ec09b00c1 0x177a03fc465068e 0x25641948323041a 0x266047866904a2)) (q (w 0x17a43e88257013d 0x1b7c03f80990f86 0xbcc2d889fd056a 0x19a414e87ff00fa) (w 0x1c2c07386a3011e 0x1bac02f870f04ea 0x10f4377840d0882 0xcaa03ec06100f6))) (q (q (w 0x26616c85a50416 0x16941c2851b1425 0x96c04f409b86c6 0x3ac17284df0e06) (w 0x1b8c04d86fb11ba 0xaa415186df0086 0x17740b382d90132 0x19a42eb86010c7e)) (q (w 0x9d438580e7011e 0x1bbc02f870f0e0e 0x1ec22086eb087a 0x3aa03ec07d00c2) (w 0xa8c36f86e309be 0x8bc38183290552 0x59c2d886fb0a7a 0x17a430281511356))))) (q (q (q (q (w 0x1f427785d30fa2 0x39c351808f0cd2 0x1c2c38387ff04ea 0x1bbc206805f0e1e) (w 0x17e030807b087a 0x1f616d84670b4d 0x103403e807f00bd 0x10f422086ef0dd6)) (q (w 0x17e385806100f6 0x16cc030c14f0861 0x23e097832480f7 0x220a04cc2e50535) (w 0x1294447409b8a5e 0x3ae28b85dc813f 0x108a02fc05f0ded 0x129425e410591d6))) (q (q (w 0x82e2ac883482a3 0x12fa13ac88b0a9d 0x97a146c4ab02e6 0x8b6192832b045a) (w 0xa4a193c2e710d5 0x7f427d4347835e 0xb7631582dc888f 0xa5a0c0c1810329)) (q (w 0xa4a24fc0dd0562 0x4433e45e7861a 0x18ae02f88068bf3 0x3c00980110cc9) (w 0x2c41dd466580be 0x19a641d86648777 0x4400780130c95 0x9044b0467d80be)))) (q (q (q (w 0x1a8e2ae880e8d1b 0x86236dc4ad10d9 0x129c47b421987ea 0x1b8e34589468dbf) (w 0x272a375c0351285 0x8c01646ef806e 0x1a462cd8690805b 0x258a36bc4ed0dad)) (q (w 0xec14d46f78542 0x4400786b1007a 0x1bee02f84911242 0x9242fcc05f0bf1) (w 0xfce0ad83f28493 0x44009800f0cd9 0x15ac2dd470380be 0x7ec33147078626))) (q (q (w 0x124080470b80be 0x4f60b78171027a 0x1e22387c1b30525 0x3c344480788ba) (w 0x2c4090468980be 0x20b62898760901f 0x1b6a369c4a70da5 0x6fc26a483586c6)) (q (w 0x21461ac86da9077 0x8a2435c1b103c5 0x57c14a486d8426 0x20244bc15d1117) (w 0xf9c4bb40d381a6 0xbfe17f88a087cf 0x7b244ec40d10bd 0x141c2ee867702f6)))))) (q (q (q (q (q (w 0xaf415d83c70252 0x1fdc4f982d5124a 0x27da094c2d304d6 0x17842f4860711fe) (w 0x96c191417b8bba 0x46416441ed85b2 0x19de0aa880e857b 0x22c1a9801701c5)) (q (w 0x37c14d480f810e 0x641d682009143 0xfac19c83b2875b 0x22d612181fe915b) (w 0x228e17382a31145 0x4400780130c75 0x9140ff48bd80be 0x23d2475c4ff09f2))) (q (q (w 0xfcc26a48f582be 0xfce02f829709ae 0x23de02f801312e5 0x886111822104f9) (w 0x4a2465c05f1195 0xbcc3dc41298546 0x16ec124829a91ff 0x17c00980d09243)) (q (w 0x1b9e25386e681a3 0x136224cc2b30931 0x13742ad894386de 0x7d408c806c928f) (w 0x255602f82c5058e 0x132036c05f00d9 0x17c025404d80be 0x18be02f862e8097)))) (q (q (q (w 0x4a331c05f0cc5 0x17c007401380be 0x4602f8010801f 0x19ba335c05f0cd5) (w 0x17c33d466f80be 0x1a0602f86808cf7 0xf5a004c05f0011 0x155447b405f80be)) (q (w 0xf5e27c84ff048a 0x25862aa8557001d 0xa7c136819913dd 0x1f1610887c492c7) (w 0x16ea4b9c2a90e59 0x7e400849778ade 0x4a6173812892fb 0x1c4a4ccc04b0721))) (q (q (w 0x1a22389c2ab0546 0x157e46485bb0abe 0x164a4cec5451419 0x65413e49ab84c6) (w 0x3ec09f816e832b 0x15bc344413f84fa 0x138426c416f8ada 0x13540df86689367)) (q (w 0xab402080f4937b 0x1dd4430877081eb 0x2726157870e9387 0x4c00780110d39) (w 0x274e15788dc9397 0x17824edc3b111d5 0x87c11449dd8c0e 0x1a2210fc5970b1e))))) (q (q (q (q (w 0x1a224efc55b0aba 0x25aa4f1c5670aca 0x4c330496b82ca 0x8fc2ca49ed801e) (w 0x28261b984da93e3 0xea506c3151421 0xa6c450816f1412 0x15b44a148a1941a)) (q (w 0xc4c18a80129287 0x283e0d9829a941b 0x243a30fc61f0459 0x6fc14d88a1086e) (w 0x23d410b82009423 0x26ca10bc1590596 0xaa44a049b386e2 0x426084810a942b))) (q (q (w 0x21aa085c62d060d 0x103c3bc43078322 0x1a22316c87f0846 0x12fa435c5550aae) (w 0x444f64a178a26 0x67c2a084ca93db 0x55405880e48997 0x28a6123831a8a83)) (q (w 0x19aa15ec8cb0579 0xa0a335c06d0756 0x216c3d847c78f8e 0x216c3bf4a2f8f6e) (w 0x6f45144a338f02 0x129c2604a35830a 0x28d40bf84da9473 0x6140d78a2882ff)))) (q (q (q (w 0x5fc27381910112 0x22422b83f50586 0xb0e43787b082ff 0x211c027838902fd) (w 0x1ea20bfc48b0032 0x21be3df87b110d2 0x28d611485c10b29 0x28d251dc1870981)) (q (w 0x11d42458a3d87ea 0x1ac1e784e30116 0x5fc00c8355009e 0x28fe41287be82ff) (w 0x22c044848b0631 0x10343ab417f82fe 0x290e20687809483 0x291651786c30979))) (q (q (w 0x1d82523c1390241 0x29263b3875d112a 0x292e044808b0631 0x293618a83130021) (w 0x57c00a812108ad 0x28ee4628a3a949f 0xd544238069149d 0x90c27d4a4f8032)) (q (w 0x252c2d84a518496 0x16cc51c87b29297 0x28e60fb8185030e 0x294e3d9885b0f71) (w 0x1b0c3d885050f6d 0x295e2d98a3e94ab 0x44315830f1471 0xcf442388f302be))))))) (q (q (q (q (q (q (w 0x5fe527817f05ca 0x28e618783110021 0x13a527c1f70309 0x165252cc389066a) (w 0xf3c1ab4a5b879e 0x22543da4a5d8716 0x298636185a494bf 0x21663d888590f6d)) (q (w 0x165417285b714ad 0x8fc1258a5d067a 0x299652c84da94c7 0x2994533c8c51489) (w 0x2996123824b067a 0x2992523c0af148d 0x1ad41aa4a6394c6 0x270235ac013001e))) (q (q (w 0xc64245801308ee 0x295a531ca6302be 0xb941878a65867a 0x1b2c32f4a6394c6) (w 0x4c00787030d97 0x29a60af833d0916 0x29ae32f885b0035 0x298c53482e514c9)) (q (w 0xf3c1334a6382fe 0x14fc3d442678716 0xd4a534c7b114cb 0x29be1c48a6d866a) (w 0x1e1c3bb88a50f55 0xc5e045831694e3 0x1ef2539c9050ec9 0x199253ac763120a)))) (q (q (q (w 0x24f439d4a778ae2 0x29e63d887510f52 0x29ee00783ed0339 0x13e253ec5b30cc1) (w 0x1ad422b4a7f8496 0x57c53f8219108e 0x297c3d346b5908e 0x4c4e04a5f8f7a)) (q (w 0x298c0bf86b494ff 0x92c3e080828d6b 0xfd40098a7c9503 0x67454084f90b72) (w 0x5fc172884702be 0x21620bfc6b514c6 0x23142ca8a550b46 0x18ac00984db047e))) (q (q (w 0x57c2db85b90916 0x21fc3c245b988b2 0xcf42dc8a568d6b 0xde452e8a5905ca) (w 0x3c36545b982fe 0x1b2e38180130022 0x1cea42cc24b13e1 0x1d943a887a91302)) (q (w 0x27c61fa80129303 0x298e3ab80cb0e29 0x1f5253ec40d0f09 0x56c34447d5854a) (w 0x5fe1bc817e9503 0x4a541c4e306a1 0x28ca542c30f0916 0x57c4f84a3390fe))))) (q (q (q (q (w 0x5fc2dc8a510f82 0x1e9429f87ac82ff 0x213446845b9935a 0x137402747ad8b4e) (w 0x27c636b8798935b 0xcf423b8a878f3e 0xb9c4c049ad935a 0x1eec39d8751054a)) (q (w 0x3c09049818eca 0x122c24686ca8243 0x2a26176875e8d97 0x1b1a545c2ed0ec9) (w 0x1d7a546c74b122e 0x1b4e54682fd0da6 0xbf63b282fd0ea1 0x2a2429f86d70f51))) (q (q (w 0x22c51e4a898b5e 0x56421c8495147b 0x115c034806b0cee 0x2a3e1bc8355108e) (w 0x2a3a544ca8914ad 0xe341c4838b09c6 0xa6a1c5c9ad009e 0x19dc0908a8f837e)) (q (w 0x16bc5384a9188ae 0x6cc101824d0a56 0x2104090801504c6 0x11e454884e908ae) (w 0x80e2398475076a 0xbf652b86d305f9 0x1a40358203147e 0xde40bf833d06a2)))) (q (q (q (w 0x16ba101c9ad0716 0xe2e36b835194ca 0xed619e8a89147d 0x80e4d6820309ba) (w 0x1a22369c159148d 0xa54149803b0372 0x1ea44278774935b 0x211c27c4a478f0a)) (q (w 0x13a42a884f894cb 0x1b4c22b49939326 0xa6c04f86b08da7 0x92443588f70cfa) (w 0x14ac2ab89610aaa 0x211c4c2486b94ca 0x5fc4c984dd10d6 0x54475486b8406))) (q (q (w 0x1ac1e584571082 0x80c4358a8300d2 0x25f427d420386f2 0x2586179873e90d7) (w 0x16ba4c9c5c30b75 0x299652985b98b72 0x28fa538c8950e99 0x136c2958a838b5e)) (q (w 0x11cc53b8a6f036a 0x139419e847908ea 0x11dc363879894ef 0x1d6a548ca55067a) (w 0x28bc52a8a9393e6 0x48454782fc952b 0x19dc5298a9508ea 0x211c0348457130a)))))) (q (q (q (q (q (w 0x5fc548833d06aa 0x136a090c20309ce 0x29bc533856f036a 0xcf424584870d96) (w 0x1b2e19e8a94836b 0x1b2c53b84e114c9 0xcf41bc8121036a 0x25f447541218406)) (q (w 0x211c03584ff130a 0x6d647e837906aa 0xa3c27d82410cc9 0x23f44ea848d0b6a) (w 0x15ac0f884fa8b6b 0x4444d801a83e3 0x1b2e00787030cfa 0x264a44dc1ad0309))) (q (q (w 0x122c24686cb0ad6 0x4840da817f067a 0x22c0ff48eb8406 0x10e42b9849509fa) (w 0x261433b8841002a 0x211c034806b08ae 0x27b22b9c37906aa 0x3c33e80111232)) (q (w 0xe2447585728cef 0x80c0da84e5071a 0x90426d41b58242 0xe362b384fb0713) (w 0xe3445e890513d9 0x11dc239847514de 0x13fa1c6c121036a 0x211c2b9c4f9048a)))) (q (q (q (w 0x11dc23a838d0cee 0x11e41018121036a 0x9ac3a74121836a 0x109c0998422836b) (w 0xe364ee818e8407 0x19c08b808303fd 0x24660dc829a91d7 0x6124eec3af1461)) (q (w 0x263c2f5418592fa 0x29be176875c9463 0xea497c92f0ecd 0x14fc3cb40b18162) (w 0xcaa53bc5af0f32 0x3643444a95825e 0x2a660df8292952f 0x20c04280810ced))) (q (q (w 0x2a762a9866a9537 0x19da527ca4f0021 0x64423a8a4f035a 0x67427384771536) (w 0x6b6090884708f2 0x18f420e81cb0d21 0x178402e85dd0b3e 0x13042338427031a)) (q (w 0x1a74252887f081a 0xbc31386290cda 0x13b447983d70c96 0x1d3a1ebc2b90892) (w 0x24f43a1441d85e6 0x192e3be872d0efe 0x235c33bc99f0bd5 0x268c37e87a30a3e))))) (q (q (q (q (w 0x8c36b84bd151a 0x130410187ff14f2 0x192c20688c50c96 0x192e0088a4f0372) (w 0x192c32f86d70cd9 0x11cc0ce8a3f08ea 0x138c1eb847708f2 0x11cc23c81ad009e)) (q (w 0x211c0ce8355076e 0x1af2325c33d0242 0x1a764d6829b0562 0x138c1eb8a3b0c95) (w 0xcf42398479035a 0x4840278847033a 0x1b2a0d6c355076e 0xf5e04180850102))) (q (q (w 0xcf41eb88f314cd 0xf5e0908847033a 0x192e21481310b4d 0x1d443c289d70e49) (w 0x4fc35ec79910c2 0x6e4072827b04ee 0x61c1668011149e 0x440fb82c50982)) (q (w 0xe3c245848d090e 0x13c33388f3118a 0x211c19e819d035a 0x28d2072c17f0242) (w 0x4fe04480870aea 0x293c488823d0b29 0x4fc2e08a3d0022 0x23cc0358a3b11e6)))) (q (q (q (w 0xcf40ce83550cce 0x6b41eb84e301ca 0x48452e804f108e 0x2a446b8a3081cb) (w 0x1a7410186850ffe 0x19b4206852b03d2 0xbc31386290036 0x13e427f803d0c92)) (q (w 0x23cc00e89cb0cc2 0x67419e88fd0b6a 0x13741aa83b714b2 0x11e4239804f09c2) (w 0x2a6090817f108e 0x7dc52782790589 0x11d453580110376 0x11e405484dd067a))) (q (q (w 0x4840bf8847033a 0x1e62054c04f01ca 0x23cc09fca45094e 0x39426e80a90cce) (w 0x484423819d067a 0x20d43ba404f809e 0x1efc3d487850f62 0x13e1bc804e8153)) (q (w 0x1d22072c2f31519 0x23fc3a6412185e6 0x293c0dd8010835b 0xfc41fa84da8373) (w 0x7de179874a8377 0x9e623a8a770f41 0x1efa09fc475027d 0x1e621bcc7b30dae)))))))) (q (q (q (q (q (q (q (w 0xede2d2838f8a12 0x26144ee85730025 0x91452d806c87af 0x1f943a544ff83de) (w 0xfa41fa85948aeb 0x16d410982c48b6b 0xde41e7895c8c93 0x98c27f82c51196)) (q (w 0xcf427482790026 0x16d4009437982fe 0x232c16281ef0426 0x5fc1bc834f00da) (w 0x115c4c283d70232 0x4a1bcc04f066e 0x8f426d46498c92 0x19862ae823d8b2a))) (q (q (w 0x192600c86490401 0xb14324823b09fd 0x4c11485b489ff 0x3943f287508b6b) (w 0xa8c39440e594ae 0x3960728a3e8c93 0xb7c1e786610b69 0xde426f84ff1196)) (q (w 0x4644c2833502fe 0x13c19b83d708ae 0x1e8c444877e86f3 0x11d42e043cf8ee2) (w 0x13fe03681ef0026 0x1704239838b079d 0xb1419e84ff069e 0xe2e0bf833d147e)))) (q (q (q (w 0x9340cb86d710dd 0x9e42398013079e 0xb04465834f0b82 0x4640bf833d0716) (w 0x80213cc58b0b06 0xb141ab806b0712 0x160c19a801902fe 0x3921c4c27909ba)) (q (w 0x11d4009824d037e 0xb044c2833d0b82 0x162c2c1833708ae 0x5fc1bc82790712) (w 0xcdc1eb898508ae 0xcf453240e5809e 0x394027833707ae 0x15d443e81ac84f3))) (q (q (w 0x232c16241ad8b66 0x4c0bf806d03de 0x294a09fc33d027e 0xd3c27589d3035a) (w 0xcf40728279027e 0x115c08c898502fe 0x396027833707ae 0x7bc13088cb0449)) (q (w 0x1b5c1e7413f80da 0x1e142068a4683df 0x61c09f834f03de 0x4fe19e88c50982) (w 0x9ec16680fd0d79 0x6fc2a08443058a 0x137c01c84db0482 0x15844e7813f09ba))))) (q (q (q (q (w 0x122c009833502fe 0x3942438477130a 0xcdc22b811907ae 0xf5c0728a91009e) (w 0xbf2072c04f066e 0x11d4009855d1306 0x1574133823c827f 0x4fc2e085b50116)) (q (w 0xcd41da84df147e 0x115c00b884100ce 0x39419b898507ae 0x234209fc33d009e) (w 0x28bc52a85a50d8e 0x3941eb813f067a 0x2a1a09fc04f066e 0x1a419e835709ba))) (q (q (w 0x39400b84571082 0x11dc027833707ae 0xf5c09f8a91027e 0x1d7a072c04f066e) (w 0x129c3d8413f8a12 0x11d423c801283df 0x99e441873a847b 0x4c24685af0f41)) (q (w 0x27742b9852b047a 0x13c07284510f82 0x29542d18a2e84f3 0x14ac23b8a8284f7) (w 0x9e419e82610b2a 0x126c24e804f047a 0x3941e9846d00da 0x116419e84731466)))) (q (q (q (w 0x1ad2027c27901ca 0xcf41ab84dd13e2 0xf4c027827908b2 0xb1c544423d81ca) (w 0x121c1ab8a3f09ba 0x114c0bf833d047a 0x13c238814104f2 0xcf413d80e507a6)) (q (w 0x13e13c80e508b2 0x6aa072c2ed125d 0x14443e541418c1e 0x8f62ab870a82ff) (w 0x42068c00f01a1 0x1e12130c30b0612 0x1ef213cc77506c6 0xef41fe427b883a))) (q (q (w 0x17543228383070a 0xbf625784c88583 0x17721a7c0d50075 0x1c421abc46708ca) (w 0x24321bcc2a90556 0x6341e18383826a 0x1b9c36b884d10c2 0x1ea434586c50df2)) (q (w 0x12f21c4c8550e66 0x169a1c5c34d0a3a 0x19ca1dac46713f2 0x25ec1c583cf80fa) (w 0x206c34786c90dfa 0x1ec42d985af0a92 0x85610a818087a7 0x1cd43d188c507a5)))))) (q (q (q (q (q (w 0xcf4448804e87a7 0xe261c483d287af 0x133212bc25712d9 0x5421e9c037006a) (w 0x169a1fec51d1416 0xf62047c2db011e 0x107629183ab08d6 0x2552229c3c70979)) (q (w 0xb9454584719196 0x67c2a488de8937 0x109c4958a36833f 0x1072078c0f101de) (w 0xf3a24ec523009e 0x16cc24d84ff87fa 0x12941e987ed1036 0x25ec24d4511833e))) (q (q (w 0x16ba24dc5b30a22 0x1bb40e9840d1446 0x11cc24d8091012a 0xe242748409093a) (w 0x8ec27e45118552 0xeac2028a350b2a 0x126c295806b0a46 0x13a437a85c10b5e)) (q (w 0x266a035c5110712 0x13fc2d9449b88ce 0x16bc2a3854909de 0x1b74355867109fb) (w 0xf62035c06b0e76 0x13221ecc3ab080a 0x3c47b451187ba 0x15ce17284708a83)))) (q (q (q (w 0x15d6482875d0b66 0x15d4202849d0f2d 0x1ae1c484e900d6 0xca21c4c7f70eb5) (w 0x3422bac093012a 0x13222c1c30b0612 0xf3a2c5c54706ce 0x16d62d983cf85ea)) (q (w 0x1a5c1c586619036 0x1eec25287050d9e 0x1ce43dd87a712f6 0x19ce42a87ae8ce3) (w 0x27ca035c06b0ce1 0x64c11246718a06 0x89616f826503ea 0x1b220ec4070839))) (q (q (w 0x233c3ba42bd857a 0x1fdc31d46978f52 0x1ad62ab886a8d3b 0x4235ec01913b5) (w 0x89235ac5db0d6a 0x10743b642258a4a 0xf5c2d982e508e2 0x1b2e03584e3094a)) (q (w 0x16cc388c51f09fd 0x8c424899f07a6 0x1ca6252881b0fc6 0xf5c2d9841d0ae5) (w 0xf5c37a872887af 0x1e5a2b9c4a50d96 0x11c4291804f083a 0x10762b985b305ca))))) (q (q (q (q (w 0x1ea425283d70f3d 0x101c24e43d7883a 0x138c4828754883b 0x13fa24ec3d700d6) (w 0x15ce33c86b30dca 0x16bc2d98549120a 0x15ca102c2051036 0x26e41e9851f126a)) (q (w 0x1f8c01183fd1092 0x16cc2a484a50696 0x1b4092881b0b5e 0x1ac271841d040a) (w 0x2122092c49d07ae 0x1bd42d984a50e22 0x4943f6899f07a6 0x496252849d1036))) (q (q (w 0x494102ca6f0b65 0x4961eb8a7307ae 0xf5e03c812f0c3d 0x1fe1a4859900fd) (w 0x24437683630709 0x8342d2449d812e 0x16ba2b9c51f097e 0x11cc3cb847312ca)) (q (w 0x21543b8461f824a 0x1bb642a877e8d97 0x65c17282910e95 0x204c2d9835b0fb2) (w 0x3143f6849d0db6 0x206c376836311b2 0xe0c43042918d96 0x1e8c1a48573109a)))) (q (q (q (w 0x1be4362868b0ede 0x187c05488c50522 0x1ae03584e3024a 0x248a054c34b1371) (w 0xb1a092c62f0aae 0x8ec2ca42918486 0xe0e0fa82c88693 0x167c13982710b89)) (q (w 0x171230fc3450836 0x72a365c94910ca 0x18e430f85c50dae 0x9cc1c584670bba) (w 0x72e252859f04e2 0xaf422a81190249 0x49620e81fb0592 0x1f42cf80a70051))) (q (q (w 0x1b5434f870d1206 0x492014c4a50716 0xd94014841d1196 0x1cf44af8887085e) (w 0x11e44f684730f0e 0x1eac3d087bf08ea 0x257c0e5402980d6 0x1b5434f870d0892)) (q (w 0x11cc3c387670f56 0x169c2d2851f0f42 0xa43b387bf05a6 0x257c427402980d6) (w 0x1ddc3d584730f0e 0x1e84014806b09c6 0x22543c0402980d6 0x160418e85b280d7))))))) (q (q (q (q (q (q (w 0x10343ff85a51342 0x144c34586f90efa 0x1edc2b984fe824b 0x16cc29a85490e02) (w 0x162c3f684a50b5e 0x72e252806b07a6 0x72c3d281250f51 0xa4272837b08e6)) (q (w 0x1e5c44a879a824b 0x63a092c029024a 0xb642f081770c0e 0xe2c2d2807d0b3e) (w 0x1c3427381c512be 0x200425285130d3e 0x1efc3d580290f72 0x4943d0812508e6))) (q (q (w 0x3040b688f88053 0x1bfa092c441056a 0x51c0b341cb83ea 0x237c115857c883b) (w 0x11dc014422b8a72 0x154c22884f889cb 0x1f3433344ff8052 0x7cc0fa82df0396)) (q (w 0x1b401484e50aa6 0x13fc02784e907b2 0x1b41d584f88397 0x8940e542df8aa6) (w 0x199a0e5c02905be 0x7f453d82df8762 0xaf450c831109f2 0x1a4033811908e2)))) (q (q (q (w 0x139401485530396 0x123400741cb89fe 0x13e40f883b10cce 0x2a742a981f30bb6) (w 0x1dea0f8c4e50052 0x121c05980c5110e 0x19c0ff88eb0106 0x7fe24686b483e7)) (q (w 0x7fc33380bf03e5 0x7c403386bd09f6 0x139401485530396 0x122c54289c08397) (w 0x4642388a190622 0x29020f8c5230c5e 0x1dec4c0843113e6 0x2cc06280d701aa))) (q (q (w 0x3560608667022e 0xec428088b50b75 0xdda06ac0d501af 0x35c1aa83910916) (w 0x121c06a804b088a 0x35e549898081ab 0x14041d785bb149a 0xac406b41178302)) (q (w 0x122c52640d784fa 0x45c06b41818b76 0x241c1c840d78182 0xb3406b804b088a) (w 0xd540c089810b4a 0x13a40f880d50032 0x149431785870a06 0x72c2c284870a46))))) (q (q (q (q (w 0x35601484e50aa6 0x272c33e88890cb9 0x121c2458a85001e 0xaf450c81fd0622) (w 0x35e271811908e2 0x22d208bc1df04f9 0x1234228850112fa 0x16142a985bb0916)) (q (w 0xb7c36941818a4a 0x45c08040bf817e 0x11542804117856a 0x31408b81710286) (w 0x16ec45a848d110e 0x2fe05f84870ef6 0x16ec246862b0309 0xb3405f81910916))) (q (q (w 0x35c0c086970b4a 0x140c06a84e30886 0x121c29185250c5e 0x13942a981cb0b0a) (w 0x29ec33340bf8052 0xc3c337808281ab 0x1d6c1c789f281af 0x50e05f879f022f)) (q (w 0x15840b8c3130b75 0xa423b81428303 0x1e64426879e8287 0x1334140859e830b) (w 0x13cc50284f48397 0xb142ee81e90c72 0xf0c1668135041a 0x218428486e7004a)))) (q (q (q (w 0x1e7c0efc84d0dae 0x1e620f8c6f50f32 0x157c49041f3817e 0x28e406a41ff861a) (w 0x77c22c830f150a 0x12342458449109a 0x23140f986f50f3e 0x11dc0148143017e)) (q (w 0x127437440bf8052 0x9ac21640d58df2 0x1eda0a1c2a50342 0x22743a841f38586) (w 0x20b215ec7650f0a 0xb0e2d185a705a6 0x240216fc26b1145 0x11144cc4355895a))) (q (q (w 0x38e15880e286ef 0x224a1c8c3c308a5 0x22418b43d986ce 0x10b61a58776862f) (w 0x110e3cd88950f41 0x11463db85350f7d 0x114e3cd88210eb5 0x1db204dc5050135)) (q (w 0x4e4061447190a6 0x110c3cb40af815e 0x9ac15087d68187 0x1064433413985ce) (w 0x1396206877a8887 0x1f0a274c8c50b3d 0x25419544ff8a6e 0x88c02f455f8126)))))) (q (q (q (q (q (w 0x88e19b839280bf 0xeb219bc3b91405 0xae407243938116 0xeb60df868081cb) (w 0x132a06bc56b01ad 0x123c37d43b9895a 0x85e04382168997 0x6b22c3c56f1421)) (q (w 0x25c4d041ad8b5a 0x5ee34a817a8bb7 0xa1406780cd0f8d 0x29441e688ac8c0f) (w 0x136c33282430a02 0x275424784910c56 0x85a30fc563090e 0xc4c2c3421782be))) (q (q (w 0x197616a88388b0f 0x23ea143c4b1050d 0x1ee2333c4410812 0x1f643e7466f8a26) (w 0xc3c2b5870a8d03 0x35c1d885008d2f 0x286206bc56b03f6 0x15f206bc0d7023e)) (q (w 0xd9417e425584aa 0x1ad64e2820085fb 0x17e434488c10d61 0x1e6404d87308d63) (w 0x99c3db46bd8f36 0x1e64284879e84cf 0x1b5e3f383a08da7 0xee01d803d052d)))) (q (q (q (w 0x1c3a01ec0dd1061 0x11c43cd46ed8612 0xbcc14244718f32 0x1be63f28746850b) (w 0xb22090c1210b65 0x1bf42f542918522 0x1d22364c68f0d92 0x1c8237dc75314e2)) (q (w 0x1df237fc71d112a 0x10343a1406b80d6 0x84c10e82c48e1f 0x14240fb42138452) (w 0x8760f4824c83ef 0x134a126c8170f51 0x134a1f5c3ef07d6 0x1dc2124c4d70492))) (q (q (w 0x1af43d043ef92ae 0x15c6125857089af 0x1e1235ec4d10b25 0x1b9c1f7471190ee) (w 0x7d429284fa87df 0x90412284d48e43 0x1ecc42987768e53 0x1ad416547c18f72)) (q (w 0x1f1e22a82ca8d6b 0x1f361f883f509a5 0x423e7c2f30ea1 0x21c35a47d79086) (w 0x1fb60df84d88fb3 0x15bc041836d09a5 0xd4c2b7890e902f 0x140200cc0190022))))) (q (q (q (w 0xfcc46e48318ace 0x1f4e2b387d2906b 0xa6a41cc5130f35 0xc4c54748418776) (w 0x1ebc28487ba908f 0x219e536824890cb 0x1d42435c8610ebd 0x90c4ea486f8272)) (q (w 0x13ea35fc8310d7e 0x18ac12089d50b0a 0x1afc1d88353051e 0x20543ba46bf8ac6) (w 0x64c0f348158f0a 0xac414a419384ca 0x21de1c4879e83cf 0x2462444c313141d))) (q (q (w 0x137405f48918626 0x224e0db8942817f 0x87244ac0f70db1 0x24843a8421d849e) (w 0xc3c4c9489d8b86 0x211c3a348a38ade 0x1d6c253859f04d6 0x228c44380c5081a)) (q (w 0x228e3cc84870ef6 0x2274340c7e70d01 0xc3c0ef80c50f52 0x2314246848b0892) (w 0x1df9146 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1013428125336658082),(5,13355901015),(6,91812979384361),(7,113261375897747),(8,113261375938718),(9,113262785314974),(12,77077544360078247078420638),(13,1080970574069645424),(14,1062978720179380399),(19,968378385838825631),(20,139653614977243),(21,8892402629997261094961),(22,188186834760201105790816354310),(23,106663500726279),(28,13423149193),(29,873799495061880978),(30,7932928714643200041113),(31,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(37,11275534473),(38,13423018121),(39,129758010237125),(46,15089778950057228369924),(47,15906611389),(48,47834259251231),(49,47834258989081),(50,3800470662737129971748),(53,1080990368768450646),(54,13691617436),(60,14942214005766452543494),(61,69824827506719),(62,1024029),(63,8389238857),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,72846304040963891955007624),(71,68723637944349),(76,100616455241791),(77,69826572541993),(78,2292105426830165765949484571869188),(79,60480052191273),(84,13422370833),(86,544969643463589910),(87,10403119253),(88,106663500800151),(93,1243008891927830546),(95,132506789306569),(97,139654084739296),(104,113261375897720),(105,873787398823288983),(106,126458200129553),(107,1148547112294113455),(113,7896039730094670012562),(114,139650191056955),(116,54832805004209218390840193327301165123),(117,117269973957713831009583108),(118,1040415),(120,6612318096855620969749511825203209),(122,4464440851152175808532),(129,163425616602532670644250787844),(130,7248511044),(132,15121510078609214046209153087049875460),(133,122106156644342787438133278),(135,8389533741),(139,128657894359165),(144,126456052047974),(146,1013420428419637401),(148,37783396483962196598063108),(155,463918595274252313),(156,47832715681817),(158,554662427010529426012456075414),(159,1053944575775580218),(160,982955220867270668340573839368),(161,36573806514022312900485161),(166,14315033729305674055704),(168,7248601156),(176,8389353532),(179,1297054836638056472),(183,1148549312122437783),(184,1153061708312797359),(189,1260139118661004613611700301475312683729420294),(191,170159296362317815635686259600300856885252),(192,1153061708514123951),(194,15705309276),(199,1315075283132653602),(201,8892375579808234807432),(202,6936804528615503184020),(206,990912328102273171),(207,69825900961833),(211,10846928735012546469922),(212,10847144907794660253730),(213,727939572774482331711354249224),(214,131957100298367),(218,100063611674675),(220,8523323606392395554974),(221,15503843494),(224,819750800968704162),(225,1035923583082487970),(229,3800470677032324751383),(239,1563325062381361284421221121851356055412625229344778878980),(243,104465886814358),(246,563012079989489709),(247,15704490083),(248,70730646958640495799844954),(249,131957099823140),(251,8633895951455629451327),(255,77380661380294631497326750),(257,5503483933),(258,126456320483430),(259,1342104578082299938),(261,1148550411634417830),(265,855786745417285800),(266,11476992165),(267,128655411134623),(268,129206509322402),(270,8781505959233354866731),(271,77380144857964063808143528),(272,130304477339796),(273,119860593516741),(274,1085496715363328169),(276,97318457409704),(277,62129655570479),(278,91882494631631095138156576),(284,8389492827),(286,1085496715564769455),(292,1044962120969011358),(294,126452159594566),(297,69826572116015),(298,62129789829167),(299,562984042040238121),(303,11216124826914795126824),(304,927846539149631651),(307,1080956277868052588),(308,131954214576300),(314,2555858464789129534723152861593606),(316,963880279742406727),(317,139650191523903),(322,571987942693027862),(323,65965028624154050296270066273388380164),(326,7248076835),(327,1148547113099509926),(328,103366643802266),(332,855785096552431639),(350,963872587053498466),(352,2271823016320594566124354790293510),(353,131953878605916),(362,68727060521005),(366,307032101584110996091390001156),(367,20106662739861172024098361800296284164),(369,8892402629997260054577),(382,60480052453443),(383,69825901060143),(384,8523309087),(385,8523751471),(387,8560329682881567023240),(395,113812272791734),(403,32439351566358),(411,1486237360290619461),(416,104465886920727),(419,855785096552456355),(420,77380144857966262831407275),(423,873798943896707223),(424,126452361035883),(425,963883583378350274),(426,508966138702258250),(427,14315236402282276978692),(429,5839069251),(432,495452590436900937),(436,12027664488512367419458),(437,12027736546106405347394),(443,554661822805950612868735238296),(444,92369178271801),(449,1058449279075852442),(452,123157785583708),(453,8389410893),(454,188180185631299740482142339076),(455,128657893859437),(456,6577430605),(457,932356736383549611),(462,1085498367583641769),(470,8523364145387386757278),(474,8389320733),(475,128657893859388),(476,58830784684073),(477,117658147291287),(487,2576175528250441160245465306939396),(488,9445818464106941358256),(489,6913015815),(491,1248968329119399527176746130041626525287186438),(492,508965588677877839),(497,127558852591727),(499,123159329726664),(501,127558852665547),(503,1053952272356966436),(505,8560329686730864517286),(509,1513254010252525640),(510,8389451853),(511,13355409495),(517,508965588677877833),(526,1297054836503805975),(527,5570330645),(534,139651399532613),(545,14351958748145626693636),(547,1071986469458370723),(551,15121631802781931071988749865056337926),(552,1144046255069847655),(553,131956429242493),(567,8781690601864973402134),(568,131957100642504),(588,65289927183393321821347976),(589,8389091357),(590,117654656983057),(591,118209782268057),(601,58829375422499),(603,69826169856062),(613,1148536115231572022),(619,1144046262452748456),(626,15034138707),(628,128658296160306),(631,1024045),(635,817073675336435017756311044138),(638,4686036001301570043908),(639,970579147049783329211019296774),(645,876621),(648,495452590436917327),(660,1080994768224878794),(672,927837192025522216),(687,4026990609),(696,9372026984762365821119),(697,8389410861),(698,4161208337),(705,927846539149631608),(707,1148544913002389679),(709,572013784102264911),(725,101553901260615070033190937),(730,314474551788383920246786932740),(732,131957100691583),(735,8892402627796626964589),(738,14351864145614343290884),(739,10994759399378321236002),(740,14499438098204019703812),(741,1769969080590188548),(742,14647012050793696116740),(743,14794586003383372529668),(744,14942159955973048942596),(745,14794631044877875544068),(746,15089787958356128956422),(748,3252489),(749,4612172451722599923716),(750,14315015698961427202052),(751,188180185373013794954013704196),(752,14610163604140780027908),(753,14794640053176776130566),(754,14942204997467551956996),(755,1148520721666203814),(756,14351918195407746891782),(757,1582216129875072045039775274549252),(758,14610172612439680614406),(759,14646976032994008252434),(760,14351828127814655426578),(761,8389533756),(762,3252501),(764,113261375971486),(765,53881573171235),(771,17115575208504905251154860536659836932),(773,3186983),(775,3252519),(777,3350823),(778,3186987),(779,3219755),(783,1153061708111864023),(784,14499402080404331839506),(785,3219787),(786,3219805),(787,106663500726277),(788,106663500726289),(789,113262516822174),(790,119861129478212),(791,132507057873052),(792,3187015),(794,3252551),(796,3187019),(797,873800593164091450),(804,100066833408057),(805,68725651308573),(807,2515296122368746694291070814126084),(808,3187055),(811,927837191354384408),(814,117270416697594796721700868),(815,1053948976305422442),(816,314474552710721123932264513540),(817,1071985916682657962),(818,1071983718733037726),(819,72846340934452039373889689),(820,8781695141206379839646),(821,8892402629446632571036),(822,106663500726396),(823,1144046255204180077),(824,15905824827),(825,128651384258663),(827,21103583714416332946942206356913963012),(829,8892402629444485013660),(830,1035941175671111782),(832,18777515913331472688429887798003236868),(834,873798394140835894),(835,5),(836,113261375897751),(838,102266125508775),(840,14647012062340782800900),(842,884741),(843,140203504656559),(844,6863008518725614059558),(846,7158174459200237707356),(848,5838725145),(849,132506654728361),(850,59380540481577),(852,56628808704041),(854,3800421123141765840937),(856,9408767321931125080118),(858,8633932013241286017178),(860,1071986469458288813),(862,596758434119240251700405469351),(863,347128062019673460063309584136504566210718),(865,131957099831405),(867,7248633924),(868,579387977797812130688010534940),(869,117571651816631147593515012),(870,12483739775),(872,8389484603),(873,15705309293),(875,817071559089011849655048822850),(877,69826169856070),(879,62129789821002),(881,569483248557709473859642834972),(883,8389484580),(885,2089281327771039405301756061679620),(886,842274297670394025),(887,2089303612203088261587729672962052),(889,981897980142665818),(891,572004985123258393),(892,15033876607),(893,1144046262183968822),(895,1080990364607701016),(897,113261375897724),(899,1153061708111470767),(901,1071985916682657967),(903,117659958665270),(904,117656066424852),(905,100065759666233),(912,1085498367852109997),(916,127558852403371),(982,128655343722588),(992,1144046262452551806),(993,14462598659850004201478),(994,59927544922157),(995,986399931576574122),(996,15034024005),(997,1541626551262151142884897198227460),(998,15571149007),(999,100064081969215),(1000,14499483139698522718212),(1001,1058473471284469929),(1002,4464575970687882510377),(1003,8892375605648972603550),(1004,8633932013240480686234),(1005,60480320782378),(1006,6577414194),(1007,68726859587658),(1008,7248601124),(1009,6577266724),(1010,1040439),(1011,56630687973455),(1012,56630956449871),(1013,6912770084),(1014,8781695141206178586799),(1015,69826572509246),(1016,100616656699542),(1017,1040432681274646678),(1018,1153061708514517182),(1019,8389361723),(1020,712709),(1021,8523751503),(1022,8523472967),(1023,69824827506767),(1024,68727060881444),(1025,139650796011694),(1026,8523489359),(1027,123159933067357),(1028,127005875314838),(1029,1085498367583903945),(1030,1148521271623344282),(1031,7896107292886314451095),(1032,69826572509222),(1033,6912786470),(1034,963880279742406694),(1035,77077581330124837706023058),(1036,1884165),(1037,8523669583),(1038,986392784549527699),(1039,8389533788),(1040,8389533755),(1041,495452590436966473),(1042,1144042956669296708),(1043,101167351906343),(1044,499933647257067552),(1045,128651249950725),(1046,1080966173539803194),(1047,1958015),(1048,1058472919582498986),(1049,1753093),(1050,8560329682882506596518),(1051,1040449724912705686),(1052,131956428742765),(1053,1071984270166646959),(1054,2693476858882863341588),(1055,77380144830941916288123055),(1056,7896062248093343768728),(1057,1085495069048692899),(1058,70126220762173494508462216),(1059,1148544910854840470),(1060,7248560201),(1061,68727060914268),(1062,8389484636),(1063,56630687973449),(1064,109409930666087),(1065,7584178249),(1066,8523702375),(1067,34088618926117),(1068,9445818463005819003055),(1069,7584178244),(1070,571987942692929558),(1071,53881573171255),(1072,8389484604),(1073,69826572066863),(1074,15704457325),(1075,70126220897294129324138654),(1076,69826169856038),(1077,1053944575775178810),(1078,97318457401512),(1079,819723307741306905),(1080,1044962120432017571),(1081,1071983718196240547),(1082,6577381426),(1083,15033909340),(1084,1564799),(1085,68725584134173),(1086,8523751531),(1087,6174728260),(1088,6174687305),(1089,62129789829161),(1090,47834259185689),(1091,712726),(1092,1148518522038853782),(1093,101167351980182),(1094,60480052191267),(1095,495452590436704297),(1096,1148518522038804630),(1097,77077581330128137985908905),(1098,5608062417580499017736),(1099,12349530271),(1100,68727060791356),(1101,788223404620939427),(1103,463918595878494230),(1104,77077544364573049471942818),(1105,77077876491557311904178351),(1106,60480052453449),(1107,8523726907),(1108,6174761033),(1109,16040058942),(1110,119860459299015),(1111,6912884786),(1112,12818833518),(1113,5369307206),(1115,68727060881481),(1116,68727060938832),(1117,14832083052),(1118,927843789497942074),(1119,62129655382057),(1121,1582161660512826952449269436645382),(1122,15705358435),(1123,77380661380308926557708457),(1124,1153061708514156719),(1125,13691756731),(1126,32439351566374),(1128,1053944575775555645),(1129,139650796044462),(1130,47834259398735),(1131,8523276319),(1132,56630687899670),(1133,1040435979809480854),(1134,1040435979876753577),(1135,7382818854),(1136,68727060938800),(1137,8707921675158453280930),(1138,855787295844130979),(1139,60755311598650549368701076),(1140,47832447213593),(1142,6107619398),(1143,499930348655099951),(1144,1071986469458534605),(1146,12617998495),(1150,1062978720179642575),(1151,1144046254264148023),(1153,1144042956669296749),(1154,1040443),(1156,1085498367583789254),(1157,837769594638147638),(1161,4464440855001540362265),(1162,6577119251),(1163,1053942376752324662),(1165,574473699433001613256558190728),(1166,562984042241654832),(1167,562982392772878384),(1168,77380661222659848177696918),(1170,279255616248537126),(1171,6107619350),(1172,6174687309),(1174,17047486526),(1175,1144016572148334655),(1176,104465954168855),(1177,7181320242),(1178,21103076649220553042591711637287256068),(1179,572019280452116521),(1180,58830784970802),(1181,62129789599785),(1183,968378385838825625),(1184,508940846780317737),(1186,508966138702258217),(1187,1085494517682479270),(1189,1080990369439539262),(1190,1085496718383702214),(1191,6107578445),(1192,360328106927792153),(1193,2693476862731758125081),(1195,7248355364),(1196,499930348118155300),(1197,30789077336081),(1199,139652339056723),(1200,837769594772381754),(1201,69822679687203),(1203,1071983719337238694),(1204,4899520520),(1205,30788271939592),(1207,61028734484559),(1208,5838643219),(1209,963862687354896441),(1210,283757564930498568),(1211,1153061707843092655),(1212,8389091373),(1213,68726389317673),(1215,8389353540),(1217,1071983718196240559),(1219,328801260268757017),(1220,817072465820247528577188773914),(1221,38386604771976469790736409),(1222,712774),(1223,563012083210625065),(1224,6174761028),(1226,60480052076579),(1227,499930348118155272),(1230,117572721930475793989894150),(1231,8523669551),(1233,5839142919),(1234,69826572173359),(1235,69826572148783),(1236,7584202769),(1237,72846562344937562890952873),(1239,117661368910023),(1240,279256166205571091),(1241,8781690628810659405990),(1242,68727060693040),(1243,6174760986),(1245,1085496718383702182),(1246,8781695141206379913374),(1247,1513254010252492869),(1249,128656282812476),(1251,9371630605862884007959),(1252,104465886994601),(1253,963883581633183830),(1254,8389361709),(1256,170849024859902946555495235588),(1257,127006345191593),(1258,1153061708111863998),(1260,7248355348),(1263,1085498917339250839),(1264,1153061708312830135),(1265,1076489519061254295),(1266,68725651423282),(1267,1085496718316462281),(1268,54431328804884),(1269,53882177380402),(1270,1144027566728003710),(1271,571987942693027878),(1273,8389492795),(1274,59380205330453),(1275,4169450580208131653679),(1276,5838970909),(1277,5838741533),(1278,47832917016605),(1279,5839134797),(1280,34088618950685),(1283,8389492813),(1284,1071983719337189542),(1286,1148531167764930743),(1289,1513279301301706828),(1290,544997681480040489),(1291,68727060840484),(1292,1148547110146531482),(1293,1144045709810909342),(1294,14647174186978827886626),(1295,8389353501),(1296,1058450378587496602),(1298,8389353492),(1299,1035932928931324066),(1300,1144019320927740062),(1301,6174687299),(1302,8523096095),(1303,131957099823172),(1307,5839044630),(1312,117660227100730),(1313,131955757547603),(1315,1035945575462174802),(1316,1144046262184001594),(1317,139651869827258),(1322,16108044397),(1327,139654084739192),(1328,131957099831356),(1329,7896044216645155479575),(1332,1053968765165731951),(1335,1035930177400258623),(1337,12483289212),(1338,17047175288),(1342,14362312787),(1343,123159128162462),(1344,113262516879511),(1353,123157785583724),(1354,418867754452779037),(1355,927842140230459543),(1356,1040435979876753583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a063ae86810e7d 0x1d2431e86d706a9 0x9cc1358271000e 0x1e4d186810b3e) (w 0x139c222804b0729 0xc4c14a88890562 0xcf41a281df000e 0x1124285850510b6)) (q (w 0x103423886f5118a 0x3144c683590ff2 0x1e6c4518487110e 0x1e243877b0f32) (w 0x136c19d82410f8d 0xd2c4e141df8106 0xb1c05a82cd084e 0xd640ef811f0166))) (q (q (w 0x1034443898d018a 0x15842c2804f0167 0xc3c464848d0032 0x13e243848b000e) (w 0x158402788670165 0x1c187848d0032 0x121c3bd84870916 0x31442382bc8033)) (q (w 0x1dec08b888703de 0x67200cc4870032 0x10142c9805f079a 0x2074163823b1196) (w 0x13e2b0830f023e 0x1dfc3ab86d10f09 0xd64484405f931a 0x26343bd405f80be)))) (q (q (q (w 0x17a0cec3590167 0x210c40b804f0ac2 0x121c0038019017e 0xc3c46281f0800f) (w 0x5fa00cc0070892 0x27cc138807d08ca 0x29c3ad879f0712 0xdc20684ad0b3e)) (q (w 0x1bd43cc83650ff2 0x640598797110e 0x121c3bd8007090e 0x91c0ce828e800f) (w 0x1c24385c313aa 0x253448486be8033 0x15ac246848b090e 0xd6424380b2809f))) (q (q (w 0x6600c8007009e 0x1fe437a82df0e8d 0x2cc01b836706ca 0x13e3bd875b0f2e) (w 0xa6a02fc5cd0ca9 0x27cc281888911c6 0x31444883130f3e 0x1e74027875b110e)) (q (w 0x121c00380d70032 0x230a003c4870ef6 0x14e446f40198066 0x2ce3f88540809f) (w 0x122c246800714fd 0xa4c071829a800f 0x10cc14084cc81af 0x5fe252885e81c7))))) (q (q (q (q (w 0x13d20cec34b0ee5 0x28dc35d41df83d6 0x10c20f8c0370066 0x79a138c5c5019a) (w 0x69446f41e781b2 0x15ec4ff809c834b 0xa064d487f90afa 0xc54506800f0075)) (q (w 0x9c613885dc8077 0x69215ec1830381 0xd5c32e41a58a72 0xce41a942d585aa) (w 0xcee437872485bf 0xd562bd83d90bb5 0xd5e283840b0a5a 0x21d425784b104e1))) (q (q (w 0x59c1944367881a 0xe562ed88be8713 0x1a442cd836501c5 0x1f420685e106ce) (w 0xd9e28c8a0681c7 0x197a1ecc8d50af5 0x1126009800f0022 0x38e087836701c5)) (q (w 0x11c61e283c710fd 0x2ce34485f90165 0x121e29286b90b21 0x1a245c2a10e45) (w 0x129c424400788ee 0x29409887ca88ef 0x6440d781e2891b 0x1ae0358786895f)))) (q (q (q (w 0x139e207840d0ef1 0x1252014c0070051 0x16fa249c493000e 0x125646f87e10a56) (w 0x11fc296c47b0c55 0x1e7a2c2c297052a 0x71c1c645bf900e 0x1f842be828d0412)) (q (w 0x3ae28a80ea838f 0x3640b480c101f5 0x5a617987448183 0x109c32ac34b0ee9) (w 0x14243c6465d944a 0x240c3df465f8f26 0x1afe48b87508d03 0x2582368c86b0ec9))) (q (q (w 0x286a072c92f01ca 0x1b5e16482c502ae 0x1d423e3c45d0eb1 0x1c27348079216) (w 0x23a437b481792be 0x207617282c68def 0x25342a888ad09f1 0x211e05189b69087)) (q (w 0x17dc05d80a513c9 0x84409883c50ba6 0x103c0b085a30846 0x1bc4003870c90cf) (w 0x202c06d89de90d7 0x2e421240db906e 0x9240ae84389017 0x1d941358750906f)))))) (q (q (q (q (q (w 0x1f944f646998d32 0x2226458829a90df 0x17e414784a70891 0x44009800f007e) (w 0x102427183969123 0x228e45584d8913b 0x3c2d980990d09 0x1a2400980110bf2)) (q (w 0xcc41d148b58fca 0x230620a844f085e 0x167c44884a50cf9 0x272c23e8a7e9123) (w 0x233e20788ae9187 0x1c379840f1121 0x3da448c8b513da 0x2ec02381630296))) (q (q (w 0x17f42fb85d7021a 0xd2c34885cf0b8a 0x11342258127065e 0x9bc13684250846) (w 0x189c01782b91122 0x7140098011001e 0x27b400386f3081e 0x11e06882a3116a)) (q (w 0x11c31d826b1121 0x11e009800f0022 0x3c02380b30d09 0x11e0e280130022) (w 0x1bcc023845d0cd9 0x44009800f000e 0x112a023c8b513da 0xa1c2f640b3865e)))) (q (q (q (w 0xbec13587e90286 0xa940d0892505f2 0x18a4313802f1186 0x1c37980470a82) (w 0x3c008863b01a2 0x4434e41438026 0x17a20a5c013001e 0x9442ee865702c6)) (q (w 0xc8c19282570562 0xb4c06b82e50076 0x52c23084630552 0x29fc23e89cb0fd2) (w 0x17e431d81430d0a 0x3c3148627005e 0x11c2a080130022 0xee06880070de6))) (q (q (w 0xd1425d848d0b51 0x1174512838b0846 0xee358803a81af 0x189c017818901ad) (w 0x11c2a0897b0c52 0x1c37987030b3e 0x4c008800f094a 0xcb402f854c81af)) (q (w 0x9b4032881307ca 0xa940d0888f04de 0x1fac400803b094a 0x189c01780d70dce) (w 0x167c2d680470a82 0x3c06884a50e06 0x230a017c0130022 0x1c379802f082a))))) (q (q (q (q (w 0x27b201dc86f005f 0x1a1404c802f0b66 0x3c34485f90076 0x1f42017c0130022) (w 0x143c2d1403b86ce 0x14ac332405f88ca 0x19f42ac866480cb 0x26645a89ed005e)) (q (w 0x6c28280651105 0x27b414784490132 0xbc33e85f9116a 0x44009800f007e) (w 0x73a007c0470a82 0x16ea008c25d054e 0x3a009c31707ea 0x1204007401b862a))) (q (q (w 0x16bc11b85b2805f 0x12640a9813c807f 0x3a023c04901ba 0x19618983151126) (w 0x26622080491139 0x9bc2e6839f089d 0xac449f40d184da 0x1d5c135874281af)) (q (w 0x1d3404f8736827b 0xefc45f409f8f4a 0xff42a585a30287 0x17543e8865b0a3a) (w 0xdbc484414b8f86 0x15742ad800e839f 0xa9622e8794850f 0xa9e0db84df1375)))) (q (q (q (w 0x207217cc4791159 0x166c2d28283059a 0x1a3408882a31092 0x1d4c26a87bf032e) (w 0x3c3bb8525054e 0x140c31784090d46 0x15442cb84030b22 0xbe44a642fb89be)) (q (w 0xbec2a88501065b 0x165c20186a3001e 0x137c2a887bd07a2 0x163c1e4832c85f7) (w 0x23d21cfc55109f2 0x1d9c1cf862f05c2 0x1d4c15187bf123e 0xbec26f87bd049e))) (q (q (w 0x1f3400742e1854e 0x137c17d826305c2 0x1a426f884285c3 0xbee131800f11fa) (w 0x1a417d832d09f1 0x10ca034c4df0aa2 0x10541cc8441138e 0x241ac878706a6)) (q (w 0xf2c1d484d30112 0x137c0d881dd09f2 0x1b413182a70ea6 0x1544034866b0f2a) (w 0x154426f84d504ca 0x224478800e8113 0x9942a8806900da 0x9b44e8406984c6))))))) (q (q (q (q (q (q (w 0x16342c480688113 0x6c64f9876680d3 0x98e3df82390f29 0xbee2a884a10b25) (w 0xbe4131811308ad 0x3c23a82628227 0x18bc2a884d30226 0x1a435182fb0a06)) (q (w 0xbec28188bb09be 0xb8403487bf09be 0x148c20385928227 0x154417080690226) (w 0xf2427c406989be 0x44e2a885230b26 0x1d4a034c0690f41 0x20c00742638546))) (q (q (w 0x1ed2040c081010a 0x76426d40838a5e 0x159c007408589a6 0x11ec41b42e18aca) (w 0x3a17dc37305f3 0x123c4bb832d8922 0xc44187800e86a7 0xd4e2478353073f)) (q (w 0xb2416281570635 0x71e28b81c682af 0x71c4e8838d0981 0x5f4252845b08be) (w 0xf2e1848a208637 0xeca1e8c15f001d 0xece27d8501079a 0xd0e2e483430fa1)))) (q (q (q (w 0xee0f6807d0075 0xf3629b85110af5 0x100e2aa8557001d 0x8b62f4861b0459) (w 0x101e0db84df1069 0x11261f8815d001d 0x124a227c483001d 0x120422743f587ea)) (q (w 0x123c383832c889f 0x167c0be84cc891b 0x142439a44998962 0x12c60af85ba8943) (w 0x1d1225dc2ed0eb1 0x21ca282c743082a 0x124c009821907e2 0x4e4ea856302be))) (q (q (w 0x90c4c182df1061 0x15a42b5800e8433 0x144637f87268a1f 0x134a292c45d103d) (w 0x1b9c3d9452f86e6 0x155614384d88a83 0x1d343dc88ff0b65 0x49c19787ca8aaf)) (q (w 0x16122aec44d0896 0x106c25e456981ba 0x19a220dc5990b46 0x1ffa2bdc00f0aca) (w 0x1f4c2bd4585881a 0x1efc22885b08af7 0x1c1c18a802e8b13 0x16363e787be805f))))) (q (q (q (q (w 0x170a2d4c0cf110d 0x14ac2dd85cf88fa 0x5409145f788a2 0x5e00b8122802b) (w 0x20208fc11f0101 0x37c04040bd817a 0x46e08d808081bf 0x13e2040c1150101)) (q (w 0x46c3ec41158ac6 0x17e62b186688247 0xf322fec26b1315 0x16c0e343cd894a) (w 0x1576010855c838f 0x11a17cc43b05f1 0x16c2023c2b3087e 0x219c512443f9052))) (q (q (w 0x6060c0844e8c37 0x1d6a313c75b0e7e 0x3144434629889e 0x22c04383131242) (w 0x17aa314c73f0c52 0x1f42c2830301da 0x1acc3b2810f06ce 0x1d843b386790dca)) (q (w 0xff433b45eb8c52 0x101c27e875c8c77 0xa74154872b0eca 0x1d9c33c86e50d66) (w 0x13f627e87648caf 0x1d9c33c86e50d66 0xf5e1eb863a8ccb 0x16c2332c6290cc9)))) (q (q (q (w 0x17c2ee83cf133a 0xdac219466980fa 0x1042f780ef0006 0xca40e9818902ce) (w 0x16c4117823512b2 0xf3c31885e90c06 0xe2c2ee87d10bc2 0x1f4277858510ea)) (q (w 0x11942da463181da 0x1cac318859b13ca 0x3b4334875f054e 0x1d94520858509de) (w 0x10ac33c86e50d66 0x18a43b385eb0cae 0x19943ae873f0ec6 0x21fc1e285a28b6b))) (q (q (w 0x119c40545eb88ca 0x18c653188868c53 0x211c08680770745 0x1136207844d0896) (w 0x195e24f81b30011 0x231a332c3911251 0x3942d9466b89c6 0xca2336c0070ece)) (q (w 0x4a33bc2f102c6 0x117416140138c3e 0x1c2de87590587 0x1acc27783ce8c3f) (w 0x16142d986790dca 0x187c3b3467d8bd6 0x1d5c3ad85b50cfa 0x2dc04445b58eca)))))) (q (q (q (q (q (w 0x279431689cd0c36 0x1acc3ac845d144a 0x19b403e86790dca 0x16d4520876504fe) (w 0x1d6c1b882f88113 0x11f43ad40898112 0x1f4277814a85f3 0x1acc4e487650e56)) (q (w 0xb9417b86790dca 0x16cc2d7803f117a 0x11ec23f88551036 0x2243ae82f90ece) (w 0x9fc36645b58e7e 0x1d6c17c87670b6a 0x39c318862685f3 0x207c3b0861b0b7a))) (q (q (w 0x19e4372876508ba 0x16d600387590eae 0x1d6a30fc5bd0c4d 0x1d9a17cc2f90b6a) (w 0x1b9435982f909fa 0x226044875d0cf2 0x14ac27c839b0895 0x140c252840f111e)) (q (w 0x138c395884d0ebe 0x1d9422e85a3105a 0x22426280290eb2 0x187c330876685f3) (w 0x844416875b05f2 0x11740b0838b0b46 0x1b943598765094a 0x131401487590cf2)))) (q (q (q (w 0x16141ca42f98112 0x1d6c41685b50ece 0x1cac1bd86790eca 0x1d7426e876109c2) (w 0xe6e3ab808905f2 0x1d6c40f84730f8d 0x13743b0839b0eca 0x22604482f90eba)) (q (w 0x192a17cc54706c1 0x1d543b2834b08ce 0x27bc39f43618112 0x1d9c0b9829d055e) (w 0x1c2e6827d0e56 0x1d642f08187005a 0x147c05a841f059a 0x167420784110826))) (q (q (w 0x108c08284290b4e 0xd8433c86e50d66 0x1d543b2807f0696 0xac439f41058112) (w 0x28405b82850e2a 0x9f42f0829d0b9a 0x8340bc859b0952 0x16844ab84bd030e)) (q (w 0x19e437286b3059a 0x2243aa834b06c2 0x11743ac80070ece 0x1ff41e740a1816a) (w 0x191450988b30b66 0x1694289851f00ba 0x19e437286b30142 0x2243aa807f06c2))))) (q (q (q (q (w 0x11743ac80070ece 0x2902050c765020a 0x1d64050842708e6 0xd2c082875b08ba) (w 0x2263b280890eaa 0x16ea050c3f30525 0x267c1eb402f805e 0x2c40aa8016820b)) (q (w 0x5c0aa8014802f 0x2c6284871e802f 0x12840aac2a910c9 0x5cc0aa873a82e7) (w 0x5ce284877082ab 0x1e8a0bcc5090efd 0x142428f86fd0c76 0x142428f86c8850b))) (q (q (w 0xe6e13684b286c3 0xdd407087d701bd 0x14bc06f437386e6 0x117430d43d7850e) (w 0x104628487a287e7 0x1b0a209c45d1151 0x20bc340439d873a 0x1b0c1ce841f8ab2)) (q (w 0x10e421d838e873b 0x3841eb442986e2 0x13741b888710852 0xa1c48443d78d86) (w 0x5e4005815d0d86 0x2224340400b87ae 0x1b0c295855909a2 0x11e4007415d8016)))) (q (q (q (w 0x105414d865f037e 0x1a042d9842f05ca 0x140c0ae858f0b7a 0x2c1eb817909ba) (w 0xe3c361840906b2 0x2c445415d82e6 0xa2c45186808017 0xd82145c2e5062a)) (q (w 0x1b421ebc32304a2 0x10a63d685a1120a 0x10a43408483071d 0x21c4005828b0246) (w 0x3a005c6c309ba 0x57400582870fda 0x2e361817309ba 0xdb426e841f09a5))) (q (q (w 0x2e0b9800b0d86 0x2c091c55b039d 0x1b0a005c6c302e6 0x6dc26c415d883e) (w 0x260c004428b89be 0x5741c7887309b6 0x11ec23f800e883f 0xc4c2d986808853)) (q (w 0x107c1ba83d105ca 0x16841e383d687a3 0xd821ebc7ad011e 0x25d41e088050256) (w 0x10407a838501ee 0x137c05888650942 0x3141b980dd053a 0x3c14d8293044e)))))))) (q (q (q (q (q (q (q (w 0xd6400586c3075a 0x16cc1e8841f06ea 0x74c171838481eb 0x35c058412b8082) (w 0xa7436185030256 0x38414d8197052a 0x133c1ac815d0016 0x38414d81b70942)) (q (w 0x3d620f83d101ea 0x1a0413f85870995 0xe3a07ac3d101ea 0x4ae36187f50b7a) (w 0x1eb40a385a10649 0x12840aa83d70862 0xfc414542e3882a 0xc3400783db05c6))) (q (q (w 0x4ac17283150626 0x57436180070cbe 0xd82095c0f502f2 0x3b41e3858500fa) (w 0xd8416d85a682bb 0x1614076851d02ba 0x1a3c02085de82bb 0x95c11a854503a6)) (q (w 0xbd4194808f0b62 0x3b40ae807104a2 0x14741ce84a102aa 0x5e409586810016) (w 0x1f9435f400b81ea 0x97c19440f58016 0x576151808e8257 0x95e2de88c9089d)))) (q (q (q (w 0x1074065847d02f1 0x1eb42d08327064a 0x15d43e287d10c06 0x4fc151882b0a3a) (w 0x1b0c1c7815d04ae 0x3d4340800b0d7e 0x1a0412b813f05ce 0x1afc361838f01ea)) (q (w 0x1044005c8650016 0xf4c415828481eb 0x4fe00588c501ea 0xe3a0aec48f0659) (w 0x11cc1c7425f88fa 0xa2e20782858cbe 0x169c02182ab0209 0x17b416082db0bb2))) (q (q (w 0x3b428f86eb0c76 0x1334340823505f2 0x1c24e83d31046 0x105420b84190cbe) (w 0x1b0c2bb817906c6 0x219407a88c51056 0x8d426441058016 0xa2c08242c1899a)) (q (w 0x97c4278178820b 0xcca12fc10501ea 0x188c2e483a5067e 0x227c47687c3014e) (w 0x126416086db01da 0x268c2cf881b093a 0x20ac28e817906c6 0x41400580f5118a))))) (q (q (q (q (w 0xa12082c25f0d02 0xd8416d85a708c6 0x231417c81050a3a 0x97c340899f0016) (w 0x97c34080ed01ea 0x2f41a78100820b 0x11043338399066a 0x97e02484af0812)) (q (w 0x1b0c14e82a30d7e 0x16ca142c10502e6 0xe3a145c2b303ee 0x5cc36181f704be) (w 0x4aa0fbc28b020a 0x1f441b0861d145a 0x15dc2ba808f0f8a 0x267c415851d0d86))) (q (q (w 0x594116412b81ea 0x2c402c805105b6 0x4ac17b81f706c2 0x1b0c2bb83d31036) (w 0x267c00588c50a3a 0x2c2095c1c501ea 0xe3c09582ab050a 0x93c41785928163)) (q (w 0xb6c2d3812f0656 0x1b0c1c784090a06 0x2c40aa810502e6 0xca4295802a8257) (w 0x4fc17b8a2d0b62 0x2c40aa812b1036 0xe3c20480f50a06 0xae08281730d86)))) (q (q (q (w 0x197c0768a1f027d 0x2c01580291036 0x21ec32f400b81ea 0x2c340800705b6) (w 0x1c403983608053 0xfca015c51d00de 0x1a04003865f1056 0xae014802b0016)) (q (w 0x1fa41b0841500c5 0x11f42278179044e 0x197c07a851d071e 0xa40058681000e) (w 0x12f2005c8650056 0xd8c45283810af2 0x217c3a040298696 0x12c40b8800e8057))) (q (q (w 0x92c54040b18902 0x41622e874481eb 0x572095c53909fd 0x164a09fc5bb061e) (w 0x16ba0b8c72910da 0x21120b9c0ed133a 0x11443d4417989c2 0x8b606f843883ef)) (q (w 0x3a032c06513a5 0xa16162830b0612 0x1b5c0ab824709a9 0x5c427d4157858a) (w 0xa2e22e87f682e3 0x4b6096813101f1 0x4c654c8a970529 0x2ce2f080b30b99)))))) (q (q (q (q (q (w 0x1b7c27a853303d5 0x178430c85cd065e 0x17ea171c4a70bca 0xf8422542f98956) (w 0x74007432d86d2 0x127c513893e8667 0xcfe4da8700866b 0x3ec07f84410071)) (q (w 0xb6c28e85e481f7 0x17921a7c5a70b46 0xd3e1a7846308c2 0x66c40983e506d1) (w 0x278c14b419b932a 0xb342af436189b6 0x2a605486e886d3 0x1c2405484dd067d))) (q (q (w 0x8a21b9c095012e 0x13ec2c884870476 0x74c0cb89ba8477 0x1c14154809106e6) (w 0x25404b833f012a 0x25c4da433f8e12 0x2c2d14373812a 0x1174179886a86eb)) (q (w 0x9f415883750dc2 0xaa42af8575059a 0x27d21c0c33f0e12 0x3e40058375094e) (w 0xcfc36480910126 0x154038805100de 0x1b64156805300e6 0xa1a1c0c7090702)))) (q (q (q (w 0xaa40e9438f88f2 0x2fc1c784d5032e 0x276437886f50dd2 0x2441b98701144a) (w 0x2c1c080b5012a 0x2fe382833f0e12 0x2fc0c382a912b5 0x31444a40bf8e0a)) (q (w 0xb94149829b0562 0x65c0d086e10652 0x254048809303a6 0x14402a80bf0dc6) (w 0x1bc038805300e6 0x28da05fc7050552 0xdcc384429386b2 0x1b7412f833f8e02))) (q (q (w 0x138c19f4373817e 0x2a405f86dd06e6 0x1b621b9c29d0153 0x1b821b9c3730556) (w 0xdce37a83730546 0x3c4e482e50ae9 0xe061b980bf0dba 0x20241c7c0c501ed)) (q (w 0x1b74048809301aa 0x35636c8373017e 0x12521b4c37306d1 0x75c0ec87010812) (w 0x1fc43848a17032e 0x2d41b4827d030e 0x202437184a501f2 0x154049805100a6))))) (q (q (q (q (w 0x244039807100de 0x2fc36e82af06e6 0x24c1c780518db2 0x35436c83730122) (w 0x25c1a5838680a7 0x11ec1c040558122 0x154374805101c2 0x1bd2028c6f500a6)) (q (w 0x1b7415780510152 0x2040364051817e 0x1b9412b870c80a7 0x24c194891f05e6) (w 0x1443708373012a 0x1c1437a833f0e12 0x156232892880a3 0x46c08883a900d9))) (q (q (w 0x862037c1fd03ea 0x1c652583190496 0x137441f823f0fe9 0xf6159803c80e7) (w 0x7c2040c4a507a5 0x11f435d40918856 0x25a2048c6c10122 0x217201bc031006e)) (q (w 0xd404886d50066 0x3dc18f85b28127 0xcc43c80d70d4e 0xd40e980910daa) (w 0xaa404986af0062 0x26f2018c1f10d9e 0xbcc0564093850e 0x24436a80350066)))) (q (q (q (w 0xa1c2b840338d9e 0xdc44d9836108f6 0x274c07080370d6e 0x1abc0db82af1012) (w 0x1aac36081f10066 0x20436280910062 0xce270857a8063 0x1d8a01ac98d0ead)) (q (w 0x154c0174037836a 0x2060188102805f 0x1772048c0510dd5 0x1443e8409580a2) (w 0x2a602885e0812f 0x179202ec05100b9 0x1442e940ad80a2 0xc40288078817f))) (q (q (w 0xc402885e280f3 0xc402885d481ab 0x14401885e881ef 0xc402885ec81f3) (w 0xc402887c28207 0x46e01885c48223 0x17220dac0310b99 0xc42e841d38062)) (q (w 0x144018893483af 0x7c601885ca83b3 0xb20fec0510ddd 0x1a42016c03100a2) (w 0x14416e42198062 0x144018817a8497 0x4a6028812882f7 0xb7601880511339))))))) (q (q (q (q (q (q (w 0x42601880510211 0xc7e0188051079d 0x27219fc0310d95 0x193a04ec03100a2) (w 0xc4221436980a2 0x66028801886e7 0x38a1c0c0510c0d 0xb52071c0510062)) (q (w 0xc414042d580a2 0xc402882708503 0xe1e028838c84e3 0xe36018805113a1) (w 0xe3e02880311181 0x9d6028803104e9 0x52e01880510295 0xd0a01dc0510075))) (q (q (w 0x3aa1a1c0510062 0x14418d40eb80a2 0xc4068431b8062 0x1440e340d180a2) (w 0xc40288668838f 0xc4028855c873b 0x144018863a874b 0xc4028812a8753)) (q (w 0xc402881728257 0xeb602883f282e7 0x2ce01880510165 0xc6028803105c5) (w 0x252028c051069d 0x213c3b542e381f2 0x6d4081434f8f16 0xf1e0e584328783)))) (q (q (q (w 0x1eaa041c0830f5d 0x232c14843cf91be 0x6e189801a87a3 0xf4e18688411019) (w 0x3f60b580d301f9 0x69a1ebc59d078d 0x4420d3c1030c1e 0x1cc10f43f38a76)) (q (w 0x97a10fc4dd0ab2 0x86c0f2425f89c6 0x10041cb41e383c6 0x10141cc41e586de) (w 0xa8c3a6421b89c6 0x100609d8016872f 0x191215ec2410579 0x1812202c3fb00ba))) (q (q (w 0x2804076816701aa 0x116c43f44118652 0x49c0864417869a 0x161c0ae40a38146) (w 0x49e1d1844a821b 0x106627d886d0b29 0x3e216fc3eb05bd 0x1f821f5c0ed1036)) (q (w 0x1c6220ec7c510ae 0xbec116441f88ba 0x8b61b884dd10e2 0x25217dc2ad12a5) (w 0xf7c2d280f905b2 0x8d417d44398af2 0x110e12e81670872 0x2634228c47d0ef1))))) (q (q (q (q (w 0x14ec1f282a508b7 0x43c04a44618b7e 0x8dc22e846101f2 0x7c01181d488c7) (w 0x50e28c8142803f 0xaa412e88b70355 0x117406b877888ff 0x1041be841f086a)) (q (w 0xe5404a860b08fe 0x4142d082d9117e 0x53c0a482f10656 0x97400f846300ee) (w 0x8dc17282a90286 0xdf616d8a94820b 0x3e411982fb07f5 0x107c1ee845a883f))) (q (q (w 0x59c2d782a508ba 0x180c320832b0292 0x220c04a80970b42 0x16fc082898f1276) (w 0x9741be8143003e 0x221c22841058552 0x28b40a382a508ba 0x19041ef83fb0886)) (q (w 0x25c44188bf0c06 0xc8c0f683290b42 0x7c0a1837d020a 0x7e15485bf04ba) (w 0x41615481a10511 0xcaa0f6c43b0459 0x1cf20a4c3230292 0x69a116c72f000e)))) (q (q (q (w 0xa2625288130582 0x164a03cc0790215 0x17ac171410b8aa2 0x80c05d42a58ffe) (w 0x1c3c540bb884e 0x25bc1ec42e38f56 0x12e410c859e86fb 0x100416243d9868a)) (q (w 0x9bc1c684bc87bb 0x144c341859b02ee 0x106c2cf441f841a 0x6a2213c513094e) (w 0xa0c0a18435851a 0x196c17880970c26 0x27dc2a782750ca6 0x7c1c341438a26))) (q (q (w 0x9b425f8391003f 0xb6c28981430b36 0x207c15185f305b2 0x13d40ba81ea8287) (w 0x25430a8639066e 0x1b1c25385330786 0x7ae289884b0dce 0x10ee146826d0505)) (q (w 0x235c0a58a1d0205 0x12fa0a5c2a30506 0x10ec0a5859b083e 0x7ac0a1830302d2) (w 0x144c2f982db05b2 0x1a0c09482a304fe 0x4d420f41438f22 0x166c40f85a5097e)))))) (q (q (q (q (q (w 0xf7c0a1414b8a26 0x7ae2898883117e 0xbc42be84390b01 0x7ac0d48283063a) (w 0x25c306801f0fc2 0x207c09a814b13ee 0x144c2d282d90546 0x119400fc6830f22)) (q (w 0x113c2e1414b903e 0x198c4ea81fb0353 0xc74230889883d7 0xf7c2c0814b0876) (w 0x1e4415185130286 0x1e342b181ea8287 0xb9418e879510c2 0xa34136843b13de))) (q (q (w 0x7a146c7910546 0xa3445c881f077e 0x1d643c581430afa 0x1e4428986830252) (w 0xbc4088401f8aee 0x25c1de85808253 0x4ac2f982db063a 0x22340c5828305e2)) (q (w 0x68c13681510fc2 0x1a0c289801f0296 0xea200fc7910546 0x3e416a41439036) (w 0x147404b414b934e 0xe9c1c980528317 0x7ec0fa806f001e 0x141c205835480a7)))) (q (q (q (w 0x1e3c3c5878d0f26 0x1de42b0856f0ad6 0x20bc3ca847d089e 0x1e52037c52b0d06) (w 0xb94227828d8b66 0xc7643c879485ab 0x166402181c9097d 0x40c1af842f070a)) (q (w 0x10ec08d81b50bae 0x16442cb850307ee 0x59c192404386b6 0x18043c982d3011e) (w 0x233434181990236 0xc9c06680cf0272 0x6663c882a30eb2 0x68c1b983df0299))) (q (q (w 0xd3c45283630702 0x66439784df0f16 0xd6c06780cd0086 0xdec4668139064e) (w 0x8fc11382e50d06 0xc4c3a2826b0546 0x11f43bc830f0eb2 0x1bc16a831d0b6e)) (q (w 0x1f543c540438f22 0x102433580730e5e 0x1d6413580430ed6 0x16dc189830f0e8a) (w 0xb541728791063a 0x7e00f87928087 0x1e3c16a83130e8a 0x10e172828d0086))))) (q (q (q (q (w 0x1e3429f89830f15 0x12ec0378437047a 0x1e542d785b302d2 0x336021842908fa) (w 0xa5412082770509 0x12ec23d80cd0536 0x11f43ca85b302d2 0xb2a066c0430852)) (q (w 0x53614280cf8802 0x247c15d81970439 0x66613582d3119a 0x21f43ac870b0f19) (w 0x1e54066878f120a 0x10c037842908fa 0x23d413b8896819b 0x13ac1bd83948347))) (q (q (w 0x13e40db85030e5e 0x125c1f681bb0f9a 0x1e3c06686830346 0x5a429a878b00de) (w 0x16bc3fd87590f1a 0x1e3c482887d0b66 0x1e3a0b4c7930b5a 0x1e3200fc745003e)) (q (w 0x10c40fd859d084e 0x1d6414d80c5029a 0x3343bc87931042 0x113c0df84810f1e) (w 0x10c00f81690f2a 0x1a0c1ab878c803f 0x20843ac870b0f26 0x1bc00f878b0f26)))) (q (q (q (w 0x1e3c06687790086 0x7e0b48795089e 0x1d640b4c00b13e5 0x12040ff802f0f26) (w 0x68e00f85bd0906 0x1d620ccc2e70331 0x10c037819904ae 0x68c3a282a3089e)) (q (w 0x7e3c9801f0f22 0x1a0c273807d0549 0x13bc076803f0ef2 0x33400f87950f26) (w 0x10242de821e803f 0x1be0a788868087 0x12fc42488570809 0x6665168328819b))) (q (q (w 0x5200fc01f0f11 0x7ec0ae40158276 0xe342fa80ba8277 0x16644f440bb8152) (w 0x35c247801a8347 0x7fe4ac82748393 0x239210ec53304a9 0x2a2067c183019e)) (q (w 0x1c00f421f8432 0x109405c838c847b 0xaac39342558846 0xb5607b865a851b) (w 0x16ea173c1a913a9 0x14c27c41a98352 0x54165405389f6 0x16fc4db4015858a))))))))) (q (q (q (q (q (q (q (q (w 0x5a187c007003e 0x5e35a820100ce 0xa52033c2130b25 0xf72100c30d055e) (w 0x53200bc6b5002e 0x1c4f08921048a 0x84e043808b061a 0xa6c12082770589)) (q (w 0x70a122c30d052a 0x914186829b0402 0xb2c0ac80148387 0xa6c00381c30306) (w 0xfd40d44015861a 0x236c10b844f02ba 0x54186829b037e 0x56412b830e82b3))) (q (q (w 0x236c0df86b5020e 0x56186829b002a 0x1c12b85bf0309 0xf4a0acc2130b9e) (w 0x179c0ac82b104ee 0x1c045814d0482 0xf4a045c015061a 0x179c158827702ba)) (q (w 0x540458017019e 0xba00ac007061a 0x213c09e40178b7a 0x1cfc252859f0056) (w 0x1c4c245874e805f 0x1e0c20a88ae8117 0x141401740cf806e 0x5361b183c6805f)))) (q (q (q (w 0x1d520acc13d0b3d 0x205c0ac814d0056 0x1c2d6802f094a 0x110448d402b88fa) (w 0x169a017c4e30092 0x5360bf8751100e 0x5b4227862f10b1 0x10242de84410946)) (q (w 0x56422e833a82b3 0x7c20a814d08b2 0x12041cf802b000e 0x19ac227414d802e) (w 0x4f43ea872d02b3 0x102423e814d0e86 0xb94240839f0056 0x7a09ec0170b7a))) (q (q (w 0x4f43b2800708ba 0x4120a6c481073e 0x138c1b2872b0396 0x147404a858f0236) (w 0x5342d189cd0a06 0x23c2cf826d04de 0x1cfc20a82a3094a 0x4f433c87650eae)) (q (w 0x102423e8007003e 0xb94240839f0056 0x33c2a980170b7a 0x1c00f8481073e) (w 0xeca015c47d002e 0x90c14788310672 0x1c0af844f0c56 0x12a42558270819f))))) (q (q (q (q (w 0x147c28e859f020b 0xb4c15185a5011e 0x1e9c3d4868b05ca 0x10543ae874904d6) (w 0x5c18b80cf0efa 0x7c015855308fa 0x16ea00bc257000e 0x5e2a980170b7a)) (q (w 0x1d42015c2c10a99 0x168a067c7a902fe 0x140c003879f0b7e 0x16fc43b413d802e) (w 0x134a0a6c017000e 0x16fc2d3415f85be 0xa3c0e0880d059a 0x1c0af84df135e))) (q (q (w 0x111c029801d022a 0x5c09e8553029a 0x111405e88e680a7 0x54c0ee81db0436) (w 0x44c1e480670892 0xdb41cf8223115a 0x82c26e89090bf2 0x45400b8007039e)) (q (w 0x53400e8553088e 0x14c3cf4067827a 0x740ae8067002e 0xc3a029c13d029a) (w 0x12440078a19020e 0x19e0a68017091e 0xae1b2802b05f9 0x2543f38639024d)))) (q (q (q (w 0xb6c16c8345069a 0x1dec3cb85a710fe 0x9443f867e820f 0x44c083879e8227) (w 0x205c00385bf003e 0x5c02980670b5a 0x64444d400789da 0x78c13488dc802f)) (q (w 0x12427081b702f2 0x19e06e87f280a7 0x1ed2034c00700d1 0xacc0334107872e) (w 0xf601e865680cf 0x792032c4e100c9 0x8c1c3412789ba 0x4f6012838c8047))) (q (q (w 0x19da0a6c0250685 0xac412f41538542 0x57e158833482bb 0x66a0b6c2ad1079) (w 0x15c0e34179800a 0x3462ce80d080af 0x2ca0bfc45d0899 0xeac00f40218042)) (q (w 0x60e1d8801e8167 0x7a0c2c485003d 0x11ac00f419b875e 0x70e236801e8383) (w 0x7a0e3c473003d 0x11e400f41cb88ea 0x76e244801e839f 0x7a08ec11d003d)))))) (q (q (q (q (q (w 0x115400f41198232 0x47e08f801e83bb 0x30200fc457003d 0x103c32e40c18562) (w 0x7962cd83d683c7 0x15a100c59d0895 0x9ac068405780b2 0x4162cc810481a3)) (q (w 0x62105c1fb0509 0x133416081a70002 0x127c12380d68003 0x69e0de80a081af) (w 0x1ce2109c4dd0141 0x85e324874f053e 0xb9a10dc5250479 0x170c00942238fa6))) (q (q (w 0x170c4f04013800e 0x158c003844f0026 0xa2c4c687848027 0x7e44508359006a) (w 0x6fc189898303f6 0x8f42b184fb0026 0x16f436940138a06 0x1b4a01ac01314aa)) (q (w 0x2c600d856d0162 0xd405887f514a9 0x11f43cf40138026 0x2c6003800b006b) (w 0x2c452a85cf0919 0x7e6155871a8163 0x9060ed8185001d 0x3d43eb8a0901bd)))) (q (q (q (w 0x137c0db8a4b01c2 0x1b6a070c9d31012 0x129c3ed84f70662 0x12da121c1110c46) (w 0x4741634245863e 0x7040e1806c848f 0x3c143898284bf 0x6062de818084d3)) (q (w 0x8a138c19b09f1 0x12f426184ab041a 0x1c84059806c84ef 0x1594138406d89f2) (w 0xa5629e83f284e3 0x47a14fc18309f1 0xa8608c829f0cf6 0x13d427985430741))) (q (q (w 0x1ebc23b8772855b 0xbbc09442c590ca 0xb2e0b2809c8253 0xc6216fc2a30e8d) (w 0xa5c0f0815b047e 0x1cf20d7c1af068e 0xaa439842fd8552 0x6460c881ae861f)) (q (w 0x1d4c3b381390f0d 0x58c16541398e4e 0x1d820b1c323064a 0x14a0d7c7b905da) (w 0x47420140538566 0x2cc00f82a18542 0xb2e1bf86c68567 0x40a189c233079d))))) (q (q (q (q (w 0x6bc2d943178432 0x117c40541af8f72 0x51e0a38886863b 0x1c216ac2d50a95) (w 0xc964e9880902b6 0xc9e1fd809d0b01 0xc9a198c40f129d 0x10142bf433581d6)) (q (w 0xce6140809d0a2e 0x153a19dc3cb001d 0x3ac0a843438ca2 0xa62528028868f) (w 0xd3e3de87e50e9d 0x25219ac63f0669 0x26c39c417382e6 0xd561a283c08137))) (q (q (w 0x5421abc1cb001d 0x3e404b80eb069a 0x6dc050434d8222 0x51c19440a189c2) (w 0x16c19a406f80de 0xcaa0a3c0f9069a 0xa021adc2d113f6 0x101219cc3390a2a)) (q (w 0x11c445f435f93fe 0x28da1b1c09506be 0x75400880ef098e 0xc9c195820f02ce) (w 0x18fc1b1805b059e 0xd6c03780f90c02 0x4629c87e904ba 0x16aa02dc9050111)))) (q (q (q (w 0x117c4db406f8696 0x3be1a2813d0212 0x249c2d980a7071d 0x1e411b83128213) (w 0x21f43cc407980c2 0x16c20eac7a10f36 0xbd41a6420f84f6 0x63425f42f785ee)) (q (w 0x109405189b68627 0x129c28683128147 0x28e20780a28627 0xc9e2ce8a2b0431) (w 0x5e60bc81890fc5 0x1f821adc803058d 0x3321b1c02306d2 0xa8c17788ef0b36))) (q (q (w 0x9d40148146819b 0xa0404e8581019a 0xa0620785a906fa 0x40a1b4c9150279) (w 0x52419a437f87b2 0x4f408d825b059e 0x4449d411b868a 0x130428b835f0046)) (q (w 0x46252811b02a2 0x1204227801b1391 0x46e09d84fa8037 0x12f209dc23305f5) (w 0x76c124413d83e2 0x52609184dd06e2 0xe720edc5430b5d 0x1ec15241f18b0a))))))) (q (q (q (q (q (q (w 0x1ce039844e8493 0xa821b8c9750b65 0xeb208cc1190c5e 0x2362089c45d0226) (w 0x7f20a7c5b3029e 0x1b6c43484b70466 0xd7c49b82488467 0x5c2150c40d0b0a)) (q (w 0x15440b8c40909ba 0xe1616e85ae8703 0xb521c3c1e90509 0x16bc3ff807b007e) (w 0x60c280403f882a 0xf9c1a484188307 0x13ec27c823b09ba 0x8ee281800b0aa2))) (q (q (w 0x1e1216ac2710665 0xc44111433388fa 0x74a019c4e10066 0x444476863d01d2) (w 0x9cc03d81fd01ee 0x7642d940e98b3a 0x7664bc881b07fa 0x50a111c2d710f5)) (q (w 0x147c0c542d781da 0x10d418282828317 0x9a2141c53d052a 0x72c19d4269839e) (w 0xb1a182c1cf0232 0x1024017431190f2 0x9e1858026805f 0xd5a19dc58d0b65)))) (q (q (q (w 0x7d412f4349839e 0xd5e376834883eb 0xfe42d183c312a1 0x834489438d8a32) (w 0x96628d82590b4a 0xa521c7c3b50491 0x218c09d4393812e 0x25c14a81110b62)) (q (w 0x1fec020838d06e2 0x4bc099816c8277 0x10409d812d0b4e 0x20843b1412d84b2) (w 0x4ee18182488267 0x7643d0416d80fa 0x24b417687a083b3 0xc7c2d942598eb6))) (q (q (w 0x206c2b9881907fa 0x71a14ac205094a 0xa543b387f708ba 0x29cc3df425984b2) (w 0xe3a12cc259052b 0x3a21b8c77b09ca 0x199417f823306aa 0x12942c5827300f6)) (q (w 0xe3a074c59f05f2 0x267c48287571482 0x96425288190ae6 0xac19f4205840a) (w 0x1f9c0c580950ca6 0x15cc40b82f908ce 0xe4441089f310c2 0x1d9c25282d30fee))))) (q (q (q (q (w 0x8143d5869f0f0e 0x29f4074402b84b2 0x1d943df8785094a 0x964015869b0f52) (w 0x8161be835e8057 0x8f2119c4770ea9 0x2c01582598472 0x1e7c17fc02b000e)) (q (w 0x16f42048158867f 0x1d4413587dc82b3 0x12b43b2823d0036 0x1ea401580070f62) (w 0x1d421aac33f05fe 0xac3b281810d52 0x1ea41aa873b067e 0xbfe229818185fe))) (q (q (w 0x1e7a19fc6930759 0xb0c11e42ff85fe 0x1d821aac1810056 0x9ac467438d8516) (w 0x1d9411e81c90ea2 0x72601583550f52 0x4402c80ef0405 0x105c17c887504e6)) (q (w 0xdec3f48415094a 0x1d943db869b047a 0x1e140c0802b0f52 0x3be1aa81c90023) (w 0x33c40a82b1104d 0x8f43c284150f52 0x3bc3ba889f018a 0x8f40e48785082a)))) (q (q (q (w 0xd543d487650056 0xbfc23e802a819f 0x7f4048804e81df 0x5341a3404f86ca) (w 0xa6c172841d1402 0x314095819701f2 0x10cc12688130582 0x129434d825d009e)) (q (w 0x3bc008412b8f52 0x4ac144401186aa 0x1fa424c87510f52 0x227c06380c90196) (w 0x8f420a81810f6e 0x33c39287850056 0x1ea400882790eea 0x8a2008c0ef06aa))) (q (q (w 0xa9c41d85910d72 0x140c08b84dd0aa2 0xae2e080111526 0x15442c8824f1239) (w 0x3942e08011022e 0xac54985030eb6 0x45a015c01109ba 0x84a015c02b000e)) (q (w 0x24a063c1b7055e 0x5c2064c4dd039e 0x32422e85a30a06 0x7c2065c0c70aa2) (w 0x27cc3ab80ed09de 0x23440d880cf9066 0x7b4065800b0b4a 0x3a065c0110056)))))) (q (q (q (q (q (w 0x26ea077c2871356 0x9942a884fb0d1a 0x102400884dd0216 0x2f407e410b8056) (w 0xc1c093836d01de 0x110415a80490132 0x4e2077c40909ba 0x32c01581c7019e)) (q (w 0x169446887ad08ba 0x42c00580ef019f 0x1a207ec02b0022 0x32c07280110b66) (w 0xe641ea85268197 0x110415a80490326 0x32c06780498812 0x4426e80fd0a06))) (q (q (w 0x27cc04440cb8056 0xac1c0800b019f 0x33a065c0110196 0x32e06580cf8a06) (w 0x102406585bd00e5 0x114a015c0110056 0x32e0158073838e 0x144c07ec02b035d)) (q (w 0x2904087813a8217 0x169409a89f30eae 0x1a5407e81b10b46 0xb0a065c0cb0216) (w 0x32e065802b8056 0xae065802b0479 0x1a2065c2bd09b5 0x1a600882a70d9a)))) (q (q (q (w 0x8f42e0823b1525 0x4403481c701fb 0x1a413480fc8217 0xac27c89af04e2) (w 0x32c00885510216 0x154427c84fb135e 0x42c00880690056 0x20843dc4069819e)) (q (w 0x13bc0b640cb920a 0x1d9c3b087571482 0x8f403988330196 0x144c34a406980d2) (w 0x32e209875480e7 0x1a6034802b0516 0x2092065c8210195 0xb4c11940cf885a))) (q (q (w 0x3f600585a511a2 0x922015c0690056 0xac14a4069881a 0x1340c880de8217) (w 0x6dc40480671412 0x10c3cf40df855e 0x26fc42d404380ca 0xba407b82750c8a)) (q (w 0xd7a093c3df05d6 0x49c1918a01059e 0x99c12e88bf07be 0x4343c280430f6e) (w 0x13141bd80650e76 0x10e00985ad0d36 0x4c00381ef1091 0x502032c0430eea))))) (q (q (q (q (w 0x22fc13a81030596 0x1cec13382e904ba 0x1314172806113a6 0x1edc1be827f0b5a) (w 0x1e1411e841500ca 0x10c3ba8013021a 0x3140b7846e80c3 0x6dc4e98809062a)) (q (w 0x59a093c23d082a 0x1d603a823505f6 0x1d42a782cb0355 0x2b4302865b0c22) (w 0xca41fc80bf00ba 0x97445f82d1059e 0x49c39d8267142a 0x1943db837d00c2))) (q (q (w 0x1dd40868785082a 0x131413f80130086 0x4e11e85ad0d36 0xd601580350215) (w 0x1a640cb83ff051d 0xd43c289eb03de 0x44009875104d6 0x42c11e802b0eca)) (q (w 0x4e0ec87968023 0x4a015c9790285 0x902009c75b0446 0xd600881f901ae) (w 0x1d6c3bd84e501d1 0x1e5c3d08833094a 0x20640094035806a 0x1cea009c79f006a)))) (q (q (q (w 0xaac38e40358552 0xaac48287148087 0xf41468011007a 0xb5a030c0110026) (w 0x205c4274065876a 0x16e02d87870eee 0xbe405d82311361 0x16141da80ed0dc6)) (q (w 0x229c4bc807f081a 0x1dbc3be8a6f05a6 0x16c419875d0f56 0x18400980e702ba) (w 0x1c5c4bc806480b7 0x4415588330e2a 0x18402d8043051a 0x129400040438022))) (q (q (w 0x9e440d814f146e 0x57401e87750f0a 0x1ea43df82ab0e4a 0x9fc00881c50086) (w 0xed40c540018026 0x267c395811113e6 0x4440d82a901da 0x16e15487328087)) (q (w 0x4402d87f90085 0xbf42b48973006a 0xa74009800106f2 0xb7c00840018022) (w 0x10e15187508027 0xa8c33a83ad038d 0x4400980430556 0x16e25280e88027)))))))) (q (q (q (q (q (q (q (w 0x1d2433a87430e1e 0x4c00882a30e7e 0x6008800104c6 0x4e49f80d711a5) (w 0x4414e80e106f2 0x101c18740618002 0x196008829d0002 0x2f41b688ab09a5)) (q (w 0x5ac06c82e501fe 0x48c04981a70262 0x1d614e84dd0882 0x18bc0de829f0179) (w 0x364060829701f6 0x1c6098807102d6 0x44c07e85510396 0x39c17e80750072))) (q (q (w 0x101c0328379006a 0x4414e800100c2 0x2f406980fe8003 0x3bc317804880c3) (w 0x98a024c4df024a 0x4032c0e50b66 0xac3d240018022 0x20642c283010296)) (q (w 0x15cc17c80228057 0x1ee440084a500aa 0x10341da802b0f56 0xae24d802a80eb) (w 0x1034015805b0f51 0x1e84176894a8057 0x1efa02dc0011492 0x1ac3fc802b00ea)))) (q (q (q (w 0x4524805b007a 0xc9407e402b838a 0x16c2d987be80b7 0x19c02989d305ca) (w 0x4403280010056 0x14e15585108057 0x4029829d0141 0x196008802b0116)) (q (w 0x203c0c3836103e5 0x13406f81e100b6 0x56c18c823f00ca 0x274c4048a4b01ea) (w 0x414e8053036e 0xae008802b0116 0x222026c2a90e6d 0x10343ff807b0296))) (q (q (w 0x13401a89730ff2 0x44000802b05fa 0x19241bc829d0026 0x8e2000c0110056) (w 0x941d640138016 0x1b4c12c402b8846 0x14e3cf8001000e 0x14e02984530f3d)) (q (w 0x14e029801b0001 0x411e80cb067d 0x4408b804280b7 0x14c000800702b2) (w 0x194292810680cb 0x14c0218001047a 0x1c07e40658022 0x14c03280430002))))) (q (q (q (q (w 0x10c032805b0022 0x14e073801100a6 0x1c0aa82590069 0xb0c00880530002) (w 0x8f40088053006a 0x1fe41d640538002 0x19612c800080b7 0x19e00080070016)) (q (w 0x14c00882ab0e49 0xe3428980648023 0x44000823d00ce 0x24541ae802c8003) (w 0x68425287eb1026 0x1cc34940118696 0x148c22c82b2805b 0xb3446585a7076e))) (q (q (w 0x46418840538002 0x162c12240658002 0x11943cb877b0ae6 0x1941ba88c50f32) (w 0x31c3d0881900a6 0xa441ad4047808e 0x464023806780a6 0x8c37340738002)) (q (w 0x13bc15182f30876 0x119c23287470f32 0x1cc03ac00b06ea 0x11e3d08047038a) (w 0x1e62029c05300c9 0x14c005876d08ee 0x11e02380738f42 0x19e000811900cd)))) (q (q (q (w 0x1dc43b781771271 0x15cc424841b0046 0x4d4462838b097e 0x22600585a506ea) (w 0x224050c2b5080d 0x11c0e2815d060a 0x72c01740898002 0xbe0238049038e)) (q (w 0x7c1a480b307a1 0x89408c825f003f 0x1d0410f859e8167 0xd1421081a3041a) (w 0x9dc20d83ef0696 0x2f623285a5026a 0x2c0e2869506ea 0x22401780010166))) (q (q (w 0x21443d4402f808e 0x11e3df80490132 0x71c53e820302e5 0x195428584bd0a1a) (w 0x2cc3d881ef008e 0xbc34d87bf0f3e 0x103c015402f8002 0x11e22e80e70057)) (q (w 0x11740154089805e 0x26634f83ac8057 0xcea060c0890f3d 0x30404487bf02ba) (w 0xf40508a468197 0x304065833b081e 0xbe01780890f7e 0x24fc0af818504c1)))))) (q (q (q (q (q (w 0x67c124403d8562 0xb643bd8797081a 0x206401e807d0e62 0x23d4049403d8002) (w 0xedc166803d09ba 0x79a01ec00100a6 0x28604980898616 0xf6017803d0df1)) (q (w 0x50a050c4dd0141 0x11c01e40c185b6 0x39c01580730f42 0xf60fa82c88057) (w 0x2a00fc119003d 0x168c039c5030702 0x34e40d82448197 0xdaa06cc77f0efa))) (q (q (w 0x16140768a370286 0x18d404080a701b2 0x13a41a280a902ee 0x12fc20d84bd0ae6) (w 0x231440c80010572 0x169409a84650016 0x9fc00083050016 0xdd416680648103)) (q (w 0x77a032c0810b4e 0x12fc1dc83370312 0xae400587b3104a 0xc144bd84a50002) (w 0x2b43f3863d0c32 0x1f402a897b00ba 0x1cf440b87870f56 0x71c050881900ca)))) (q (q (q (w 0x41bd802b005e 0x1d24069874a8103 0x15cc23380a907b2 0x106c1c884bf097a) (w 0x116400f800b118a 0x7a056c8190002 0xdd41668119007a 0x4056803d8b4e)) (q (w 0x1614076839c815b 0x1f9406cc74b0e86 0x116400f84ef01bf 0x32c070c8330002) (w 0xda206dc0ad01b6 0x106c25383130736 0x39600587b3104a 0x70412f88cb0705))) (q (q (w 0x3be08c80e9803e 0x1cf43a9807d01ca 0xbc000808101b6 0x9c29640818056) (w 0x36e158849f127e 0x36c07ac0e70225 0x3ee040802b0002 0x3b416d81430241)) (q (w 0x168c40c85a70422 0x117406540fd88ba 0x20407d809901fa 0x206015802f01ce) (w 0xc1400588c51091 0xe72032c0650002 0x1da43b8858500f6 0x83413e80b513b2))))) (q (q (q (q (w 0xb3420d83ef030e 0x4182800b0b4a 0xc1406740999066 0xac00081c70132) (w 0x22065c2b10102 0x15a407a4009837a 0x32e01580cb0562 0x401e81c701c1)) (q (w 0x30607680c0807b 0x32c01580470079 0x18bc2a8806c807b 0x7c00881c30f56) (w 0x209403e83ad00fe 0x1cf43bb842d0ea6 0x204065803d0d3e 0xbc07380010056))) (q (q (w 0x1e12015c79f0023 0x40406280dd124e 0x81c121403d8562 0x1ec4534832b132a) (w 0x11a41828135025e 0x189430b80010572 0x1b63d4899f0222 0x2442f7817703a1)) (q (w 0x1c4443f80a5068a 0x6203fc7850d36 0x1fc0368927014e 0x19942cf85d7008a) (w 0x1ffc03d80f90206 0x29f43c2899f094a 0x9fc05080db0f52 0xdec07380010572)))) (q (q (q (w 0x142c1898172808b 0x422c801f0f62 0x11419d401f8d36 0xd439d87bf0056) (w 0x7a015c011005e 0x71c53e88810406 0xbd44b88018803f 0x1e142c285b3124e)) (q (w 0x78c05a803d087a 0x39c13f801f01da 0x1e7c19d87750caa 0x1cec3df802b0072) (w 0x8f2008c02f0022 0x4400380198026 0x4400082570f3e 0x4411e80c28023))) (q (q (w 0xae1e68394803f 0xc344f081e707e9 0x7e023801e805f 0x24fc172830d1259) (w 0x295201ac2b10002 0x92201ec50305aa 0x1394022c30305b2 0x168c3cd877b026a)) (q (w 0x1e84016803d0b4a 0xd400885c3005e 0x11c000801f0112 0x1b60088838805f) (w 0x5c0c1811f0591 0x16940fd8567059a 0x71403a80178482 0x1e84000802f003e))))))) (q (q (q (q (w 0x13aa03ac06d047a 0x1c2c0ab8a2912ce 0x90404381fb0ace 0x169443e82cd0f32) (w 0x4017801f00ea 0x1e6c036823d0f42 0xb641b8401f8022 0x1dec2d287f904a6)) (q (w 0xbc3cd8747003e 0x1b4008823d0f42 0xbe0e3801f808e 0x440738513067d) (w 0x11740174047805e 0x2017c0470b46 0x11e15a801f06ae 0xbc073805b00d5))) (q (q (w 0x11c00d805b8022 0x18141c4401b803e 0x1bec3f2866e803f 0x3d200dc01b0022) (w 0x6c11e806d805e 0x1e9428f83a88037 0x146c18182a480eb 0x161403e80ed00ea)) (q (w 0x1ac33787f9081a 0x1ee0178011047a 0x2804054405b80b6 0x153410c822f046e) (w 0x196426683e506ca 0x14435684a50342 0x1e0404f851f0a3a 0x13b439b87a50e9a)))) (w 0x1924289802d14aa 0x1ec00d802f0022 0x16c05b0b5a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523833),(3,17114734827),(4,8523409190179753541799),(5,15704498285),(6,91812979384361),(7,13825851550),(8,16174489721),(9,15704498267),(10,140203437547703),(11,581901641863153691779975184474),(12,17114677373),(13,8486263466364448481389),(14,1062978720179380399),(15,120894869609956026880327704),(16,15287967853845603419626262679966097426),(17,2804103279580172009500),(19,968376736571383967),(20,62129319895113),(21,37783101313563209505251332),(22,8486322013159604297837),(23,118207768666233),(24,153825576596613297182540045960594323554308),(25,77077876496060909987782825),(26,1008924526313152633),(27,102266796179507),(28,13423149193),(29,14499703854015697059844),(30,8855477589709448650842),(31,4685977456161453727831),(33,100063880618041),(34,314474553079705565896097628164),(35,6752269523435750629466),(36,8892371098750474854553),(37,11275534473),(38,1080956277666742329),(39,18777434744076256335580919139886317572),(41,72846451610372195174260826),(42,8389279821),(43,508967237944975399),(45,9371981901479776559213),(46,1842014031989407748),(47,8389484621),(48,65289152424641977356902553),(49,47834258989081),(50,4888630234908097231112739109150810),(51,628946386408583582080499130458),(52,38388006850621362986516484),(53,1144046262184230998),(54,84121029124187),(55,12396716462477425319961),(56,12756548230121341928908945313274862973610794689715999626821722),(57,72846304040963889941160045),(58,39881505142230869114222874415583166468),(60,5152301529829968983276754515214390),(62,1024029),(65,1080992561953177711),(66,1071983718196125861),(68,102816619421849),(69,12215058489),(70,72846304040963891955007624),(71,68723637944349),(73,8892375605648637223070),(74,1747438439814627332),(75,1769956437951479812),(76,40047557445080202191422112622346969178),(77,756674564440596587),(78,34155032438489284604035076),(80,8892371085555395911833),(81,1270065678560739358),(84,1783467236833591300),(86,596756620472035691807781101658),(87,10403119253),(88,140202162446445),(89,8892389113148044812378),(93,203045137656841659306320478212),(94,579416391391716552275092897796),(95,1805985234970443780),(96,4686036001304590254084),(97,139654084739296),(99,1085494517279678633),(100,8892371098750474969178),(102,20106825051132390024610854860725911556),(103,1144042961635360893),(104,8052381559324060601751216104783876),(105,38388006940724693762932740),(106,220457316237342),(107,118209782341785),(108,579420622632094220019690733572),(111,70730056473644313967165444),(113,4612194981815968522244),(114,76775423189277724880740380),(116,8892389113148044689498),(117,1747458785141817348),(118,1040415),(119,1085496717913579610),(120,6612318096855620969749511825203209),(123,224855362748446),(124,213860246470686),(126,1035927978377191515),(129,217708537167902),(130,29924124111234708738899972),(131,131953610063929),(132,54833230954618238120407525011547906094),(134,140203236450487),(135,8389533741),(136,215509513912350),(138,1148547663124029642),(140,1085496715363180634),(141,9408911464061329924283),(142,102815008776282),(143,873801142919979098),(148,215509514051639),(150,2576175541247758825206778463199236),(153,102262970974321),(155,463918595274252313),(158,1769974031748055044),(159,1153061708313059515),(163,279805581596367378791092420612),(164,1085494518219350106),(168,7248601156),(169,30239791243289),(176,8389353532),(177,279798025736162782765964795908),(179,1297054836638056472),(180,15704498235),(188,12027741060702088273955),(189,18777536133840748870547120295097122844),(191,54836374775153059241556182033932451861),(197,1769983380348436484),(199,1315075283132653602),(202,6936804528615503184020),(204,571991241295003679),(205,129206509461594),(206,13422755909),(210,62129319632943),(211,1044962119492493475),(212,1148549862348275886),(214,131957100298367),(218,1787965338231652356),(220,8523323606392395554974),(221,15503843494),(227,15101255770),(229,15101190234),(233,1769950939722170372),(234,139654084772064),(235,1823994135250616324),(237,8523702351),(238,13624369242),(241,13422518292),(242,463918595073040435),(243,104465886863513),(245,77077876509573909906440379),(247,15704490083),(249,131957099823140),(251,1144046262183493743),(254,255041944849009797557095907332),(255,2555858464789129534728651158093854),(256,50583642390579),(257,5503483933),(258,2292179706558286607522845711106052),(261,8670897559533371449519),(263,1144014369434042478),(266,11476992165),(267,12215189561),(268,1787965339641208836),(269,17113784433),(270,62129655603247),(272,130304477339796),(277,62129655570479),(278,92367433187368),(284,8389492827),(286,2089050),(288,14429831258),(291,855787295844065370),(293,37479504587904174327562244),(294,126452159594566),(298,27808319315341636364550148),(299,140203907621051),(305,1144014369366941753),(307,1080956277868052588),(308,72846304040966640733970522),(312,1062978720179544154),(314,38085258972482823352860702),(315,3984839030880432619548),(317,139650191523903),(320,171522419793768944739134791336856507351044),(321,533611603037022434033217689569738843635752),(322,927844889882189994),(328,103366643802266),(329,13355376662),(332,855785096552431639),(336,2576175538828947950775490519990276),(338,2576175530970745538746072739053572),(339,1085496718316200105),(342,6693509638619974900721425469423658),(354,15705112696),(362,8707921675709484089434),(366,1751970081485447198),(368,131407411994782),(369,126452293746778),(371,9408920470710560211118),(379,314470925933271297691234828292),(385,8523751471),(393,7181017129),(395,23576488700429018706722820),(397,18777576760562097364144412670617075716),(398,50033282228249),(399,38388006810105460289798148),(403,1787979633292369924),(406,807164714265613851773148651586),(408,745549),(409,140202833051734),(410,960675625517893595250708152324),(411,1486237360290619461),(412,279807697548620133610335469572),(413,139650191581308),(416,104465886920727),(417,117572685036987101647323182),(420,15100919898),(422,279805581596250284101269159940),(423,17047142520),(424,126452361035883),(425,1153061707843297467),(431,26297125300478481803739140),(433,20605305827016225989555466086323027972),(435,8389533773),(441,1751948089373245444),(442,15704498268),(443,554661822805950612868735238296),(444,92369178271801),(446,508966137359908943),(447,203045743042183255795037356036),(450,213863535304734),(451,927844889882189867),(456,6577430605),(457,314470926228410185225032925188),(463,140201558532283),(466,1866207013408887136184846518493202),(470,68725583839236),(474,8389320733),(476,58830784684073),(477,117658147291287),(485,1058448729051619482),(486,62129655570511),(492,14647084127631670812676),(497,127558852591727),(501,213863535271982),(503,1053952272356966436),(506,131406673658014),(509,1513254010252525640),(515,1085494516138827945),(520,38386272744093941431123992),(523,6107619405),(525,8389492819),(526,56629010038829),(532,15101255854),(540,2535581008456017508080296619376644),(543,571991241294995488),(547,1071986469458370723),(568,7315578957),(585,123159665295518),(591,118209782268057),(619,1144046262452748456),(631,1024045),(645,876621),(647,140203773485214),(648,1144046262183723032),(660,1080994768224878794),(672,1144042956669296676),(682,8892375605648435757214),(683,139654084345968),(697,8389410861),(705,927846539149631608),(706,8523538511),(708,1144046255069782078),(710,139650191556671),(724,5838921759),(725,101553901260615070033190937),(732,131957100691583),(739,10994759399378321236002),(743,141304358895831),(749,4612172451722599923716),(755,1148520721666203814),(757,8389320781),(760,14351828127814655426578),(763,8855405533762396479591),(766,4685864840329158909977),(778,3186987),(784,14499402080404331839506),(788,68724979900441),(794,3252551),(796,3187019),(804,100066833408057),(810,13422788677),(817,1071985916682657962),(823,1144046255204180077),(824,15905824827),(825,128651384258663),(835,5),(842,884741),(843,140203504656559),(848,5838725145),(850,59380540481577),(854,3800421123141765840937),(862,596758434119240251700405469351),(867,7248633924),(883,8389484580),(886,842274297670394025),(891,69824827285529),(893,1144046262183968822),(992,1144046262452551806),(994,59927544922157),(996,15034024005),(998,15571149007),(1007,68726859587658),(1008,7248601124),(1010,1040439),(1011,56630687973455),(1012,56630956449871),(1015,69826572509246),(1020,712709),(1021,8523751503),(1023,69824827506767),(1024,68727060881444),(1032,69826572509222),(1033,6912786470),(1035,14362329171),(1036,1884165),(1037,8523669583),(1039,8389533788),(1042,1144042956669296708),(1049,1753093),(1052,131956428742765),(1062,8389484636),(1065,7584178249),(1067,34088618926117),(1074,15704457325),(1082,6577381426),(1086,8523751531),(1088,6174687305),(1089,62129789829161),(1090,47834259185689),(1091,712726),(1095,495452590436704297),(1107,8523726907),(1112,12818833518),(1119,62129655382057),(1122,15705358435),(1131,8523276319),(1135,7382818854),(1136,68727060938800),(1137,8707921675158453280930),(1146,12617998495),(1151,1144046254264148023),(1162,6577119251),(1176,104465954168855),(1177,7181320242),(1183,968378385838825625),(1184,508940846780317737),(1186,508966138702258217),(1187,1085494517682479270),(1201,69822679687203),(1205,30788271939592),(1207,61028734484559),(1209,963862687354896441),(1213,68726389317673),(1215,8389353540),(1219,328801260268757017),(1220,817072465820247528577188773914),(1224,6174761028),(1227,499930348118155272),(1231,8523669551),(1234,69826572173359),(1239,117661368910023),(1257,127006345191593),(1260,7248355348),(1266,68725651423282),(1267,1085496718316462281),(1273,8389492795),(1276,5838970909),(1278,47832917016605),(1279,5839134797),(1280,34088618950685),(1290,544997681480040489),(1298,8389353492),(1303,131957099823172),(1313,131955757547603),(1322,16108044397),(1327,139654084739192),(1328,131957099831356),(1338,17047175288),(1342,14362312787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x79c287844711c5 0xb415885e7061a 0x452a801b00b6 0x30200dc5030022) (w 0x1a4c3d285a505b2 0xb600d80110f72 0x16944fc840d0089 0x8a028c01b008b)) (q (w 0x107443a805b82ee 0xb8c03c84a51002 0x415c837d00a2 0x6c2d289f9081a) (w 0x8f4017806b06ce 0xd7c2c040798022 0xa41e682d90642 0x27e403c805105c6))) (q (q (w 0x4403587f90b4a 0xb40e2801b005e 0x6c11c4079847a 0x14407182e280f7) (w 0x1e4016806b0ff2 0x8e40178011047a 0xa401540798036 0xb402882e3045a)) (q (w 0x4411e806b0ff2 0x1ec03c801b005e 0x143c34b81a88037 0xae00a830d03ce) (w 0x10fa016c3090691 0x62c152860302ce 0x1e04521808f0a3e 0x1a4c3a688ff020e)))) (q (q (q (w 0x19bc023802f01ce 0x6c01e8145047a 0x14628980010022 0x155a03cc3450431) (w 0x1ee023823d0022 0x9dc05480790505 0x169427785b10c1a 0x168c04784650076)) (q (w 0x19fc3a182a305e6 0xee00d84c5005e 0xec022c7f90089 0xdf42d4817a8077) (w 0x168c2328467021e 0x98c3a98787102e 0xbc028807b0076 0xee02381c5047a))) (q (q (w 0xc7c0768251003d 0xb642c28069017e 0x168c2f585a508ce 0x1cdc02686930f02) (w 0xbc00880e70f72 0x66200fc03b047a 0xc0c29d8439063e 0x119c2778883117e)) (q (w 0x1cb440f825d08ca 0x114017867f12e6 0x652022c01f0076 0x2d40d382d50442) (w 0xdec4ec84eb0f82 0x16941be85db059a 0x1a7c40b825d0b02 0x7c022822d0f0e))))) (q (q (q (q (w 0x8f40178011007a 0x6c04482b10076 0x245405d403d8002 0x1f1403e8963020a) (w 0x1e04521801f0bd6 0x1ee439b874d11fe 0x20cc324823d01ce 0xbc008803b007a)) (q (w 0x3342768342803f 0x22fc072809512de 0x205c23382d91106 0xd9c11687530f0e) (w 0x144c02285a30b4a 0x8f400d84c5003e 0xbc01d803d1066 0x2401a401b80da))) (q (q (w 0x35c17287ef0f52 0xac43db849f127e 0x4008802b0f7e 0x24c444340098036) (w 0x243c285b305ca 0x44000802b0f7e 0x1efa004c2b10036 0x2411e801f8676)) (q (w 0x6c00f402b8036 0x80c1d28424805f 0x167c13680bb08be 0x1d4434d80e7122a) (w 0x103c3db85170a2a 0x44004801b0056 0x1ea42b1811a806b 0x29542818035094a)))) (q (q (q (w 0x4400d802f0002 0x7f40f240358012 0x167c136826f0b52 0x1edc34d84a5034a) (w 0x105400880090ea2 0xee015801b0f0a 0x2d415f808504f9 0xb9c0f184fb135e)) (q (w 0x740198563022a 0xbc01a803b0f52 0x24000850314aa 0xac15a80110036) (w 0x6c004801e805f 0x4a442b818e806b 0x9b40eb81d30c12 0x5442cf8915068a))) (q (q (w 0xf625283cd0fc2 0xf43d485cf06a5 0x1a6c000840f006a 0x2402187510f6e) (w 0xac0e280110036 0x8741bf4035805e 0x1a6c3d881f3145e 0x80c140403d8f6e)) (q (w 0xf427680330caa 0x1efc20b85a906fa 0xec20a87e50f52 0xac01780350f0a) (w 0x1d443db869b0002 0xae008801b0012 0xae450a8a010495 0x1edc12e869b0002)))))) (q (q (q (q (q (w 0x223a017c01b0022 0xb9a019c4a50bee 0xc5c3564035803a 0x204c3c2853706ca) (w 0x12940d08033111e 0xbbc17880350f52 0x145c01782e50b1a 0x42818a550a2a)) (q (w 0x10c3a887b70d36 0xac39d80110012 0xef401740338036 0x4fa01ac6a502a2) (w 0x44000801f0b9e 0xc0c208401f8036 0x13a01dc7bf0b1a 0x204c0c482f104de))) (q (q (w 0x6843f080350d5a 0x7c3c287510d36 0x22fc133852b07be 0xac39d80330f6e) (w 0x6c00480110086 0x129c068859e806b 0xbbc17882750206 0x7fa022c23d0b5a)) (q (w 0xf401784ed031a 0xd402284170b52 0xec2d6823d082a 0x14ac1ef801f0f0a) (w 0x9740198267117e 0x1a6c073802b0e76 0x1d4402180110f6e 0x902004c01b0012)))) (q (q (q (w 0x46405980670796 0xe8c10040118002 0x17431e89e5068a 0x103c4c8807d078a) (w 0x117411c85a70422 0x1bb400783db1032 0x13b400082af004e 0x13343a4401b8022)) (q (w 0x5f431a826d065a 0x22044f284b5068a 0x2dc1e282550152 0xeb4512899100fa) (w 0x103c0b085a30422 0x4400d881908ba 0x1bb412040118856 0xc0c07c401b855e))) (q (q (w 0xf14076809500ea 0x264431482110cde 0x117420781610b46 0x1bb400783db0036) (w 0x144400082af004e 0x6e00480111032 0x4400fc1c70185 0x168c07e866e804f)) (q (w 0x4400d802708ba 0x6e02987a08023 0x5fa013c0010166 0x2fc002863d0bfe) (w 0x2dc1e2802100ba 0x1f416c84230b46 0x11745128161075a 0x206400082b9081e))))) (q (q (q (q (w 0xa62010c4ed004e 0xd2444383090366 0x9e00082af0186 0xc7c03489a500e9) (w 0x11c410880ed0ffe 0x20642d185a70cde 0x1bea015c3b5081a 0xac22e8027110a)) (q (w 0x84288806b081a 0x167a008c0090022 0x15cc010c4bf00b6 0x169409a841b00aa) (w 0x231400581c50b46 0x205c01040118022 0x112c197817e8043 0x17405f863d0bfe))) (q (q (w 0x9451285a3078a 0x169c21182db05b2 0x103c22e80010572 0x9e11e84ed004b) (w 0x4600880190022 0x408c80e90035 0x7c00dc4ed004a 0x267c2778068803f)) (q (w 0x4b4150402b876a 0xac3d28733021e 0x144400883b51032 0x81445f402b8012) (w 0x19bc3dc897b026e 0xde4015873d0f56 0x1ac40c840d076a 0x6c2888011003e)))) (q (q (q (w 0x7e27680250012 0xb643cc80d30f2d 0xae40c800b0b4a 0x23141c881c70f42) (w 0xbe00f800b0b46 0x7c3cc850b0055 0xac03280ac8057 0x18c088402b805e)) (q (w 0x11941dc87e7012e 0x1c9c3d988170f0e 0xbc015873d0f56 0x169416c81351032) (w 0x2c00880090b46 0x7c0058239003e 0x1ee44a287b28057 0xac2dc873d0f56))) (q (q (w 0x46008801f0016 0x4411e8013004e 0x6e41b6811e8023 0x47426e89470aaa) (w 0x140ba82ac803f 0xe4404a80230c72 0x1e8437384a7041a 0x4d400586950f32)) (q (w 0x1a5416c80de800b 0x82011c00b0b4a 0xb6401187b3094e 0x119409a81c7018e) (w 0x2c2d281c5000a 0x8600d801106ea 0x71c05e82af0131 0x7140028021019e))))))) (q (q (q (q (q (q (w 0x2c2d283750d2a 0x5243e440218036 0x1ffc19b84f08057 0x1dec076837305ba) (w 0xe4404a86390056 0x129c36383130312 0x1e643d080050dce 0x16941ba81350d2a)) (q (w 0xae00d800b0022 0x1c7c39a806f0ee1 0x1f7c0ba85c6805f 0xfbc01784a709ea) (w 0xce00480010572 0x265a01ac1c70055 0x9442d8832901e2 0x1dfc034858505ea))) (q (q (w 0xee004871f0e6a 0x234156836f070d 0x1f9419e834501b2 0x106c01d84a70d8e) (w 0x12c00082cd098a 0x18e404b86330012 0xdec2d282d9012a 0x119409a86950022)) (q (w 0xee00585a506ea 0x17c404680a70525 0x24cc373833d02ee 0x1ecc412881701ca) (w 0x12c01d873d0f0e 0x8416c809506f2 0x119409a80010572 0x1a541ba85a50056)))) (q (q (q (w 0x6c00580090022 0x76c19b402b806a 0x2401780330d8e 0x185431c802b019e) (w 0xb6404b80950c82 0x1a542bb802108ca 0x2c2d28375026a 0x6c1ba845d0036)) (q (w 0x860e388388037 0x940088001002e 0x1200bc01b09da 0xdd400d8a61038e) (w 0x71400b837508ba 0x1bb40dd800e800b 0x415789d30616 0xd2441c4017836e))) (q (q (w 0x6c00ec503003a 0x1c6a015c0010022 0x1e843bd87470dee 0xa440ee8500805f) (w 0xbc1a4803383f6 0xb34017c8f505c2 0x1400b802b0b4a 0x9400080110012)) (q (w 0xb640bd403589da 0x1ee43a9806306fa 0x106c01187270f0e 0x2c04581c508ca) (w 0xdd409a8005002e 0x4400d803514c2 0x159c01940058012 0x169416682410017))))) (q (q (q (q (w 0x44000801b0042 0x400e8010802f 0x14a41ea8376803b 0xb540cd83e907e2) (w 0x2447a849307ea 0x13ac3e640218002 0x447a84930042 0x72c10583488043)) (q (w 0x742d282cd0042 0xba00ec0010022 0x169416680010012 0x6c00b801d0056) (w 0x13b401280050022 0x760e381d4802f 0xa6a010c2910691 0xeec1a481bf0612))) (q (q (w 0x400481d50042 0x6b42a0401d803a 0x84057827d030e 0x400e84d7056e) (w 0x6c53082cd000a 0x11740048011002e 0x9c002c01706ea 0x16002823d0026)) (q (w 0x1632008c2570f3d 0x1e7a009c2e513a6 0x3ac09e4017800a 0x19540f18203016e) (w 0x103c00487250d36 0x1bb4214401b800a 0xd8a00ec001055e 0x9b4193841d08be)))) (q (q (q (w 0xaac34d87510b1a 0x8600487250662 0x8e00082b90211 0x13b40e2801d0041) (w 0x7600080ef0aee 0x103c00180ab1311 0x107429081508007 0x18840da82f3068a)) (q (w 0x7439d81790006 0x18dc31e80230f0a 0x40c088859f0c9a 0x267c40d83eb01ee) (w 0xaac34d82b9094a 0x1efc076857709da 0x40778331081e 0x140048725002e))) (q (q (w 0x1efc00985b28007 0x1400187a90027 0x136c0068096803b 0x261c2d583590c82) (w 0x1954101801d0e76 0x1e142a889e70eea 0xcc4001803f0f52 0x15dc00b80ef081e)) (q (w 0xaac3df869b0002 0x13b400280090e4a 0x2e41a080f28007 0xb942c682f702ca) (w 0x206c2c4819700ae 0x1a6c3d481f71022 0xcaa006c7b70f7e 0xcd200ec16513f2)))))) (q (q (q (q (q (w 0x22fc4ff84691102 0x3e4323801d01d6 0x1e1453e858501da 0x4c39d825d038e) (w 0x1efc3db83030d36 0xaac001800d002e 0x3600280090e4a 0xcd2010c45f0849)) (q (w 0x44400d837b063a 0x103c3fd833101f2 0x1edc181800d01da 0x1c943df869b0006) (w 0x1ec2001c0050012 0x143df800306a2 0x340028012801b 0x1407687be8027))) (q (q (w 0x140c35e829a8047 0x163419e84bf011a 0x80c12781cd05ca 0x1e1453e801d13fa) (w 0x31426e81c70812 0x2e402080f30eea 0x1c94155896b02ca 0x5c006800303de)) (q (w 0x4c02580050e76 0xe143d8400d8012 0x8c00287bf0006 0x342078020803b) (w 0xc4c00e80950172 0x142c34d80130e76 0x2439280030f62 0x21f43db400d800a)))) (q (q (q (w 0x1efc00187b1001a 0x40088003800a 0x1a84199400d800a 0x28a008c0090e4a) (w 0x3541a685ff08be 0x69405887508027 0xdec0a3401d8456 0x444009801b00b2)) (q (w 0x1a6c00082b901f2 0x343db801d047a 0x112a009c0050006 0xf840d089150636) (w 0x2c412688df0ea2 0x1a6c00983cd0a6e 0x12942cf80170022 0x1edc3d4823d081e))) (q (q (w 0x4e0028003001a 0x51a00dc40f0639 0x1fa401483390a72 0x5c00980110f0a) (w 0x1ea411e801b0d36 0x343db80090e4a 0x92a008c0050006 0xbc40a9816304b6)) (q (w 0x1a843c2810d0ea2 0x434d82b900ee 0x24392823d0036 0x89c17282e68027) (w 0x25412580f902c6 0xb9a00ec7b70d36 0x9d43a88227061a 0x7428b857d0502))))) (q (q (q (q (w 0xae404e847d0f0a 0x131400d85ad0d36 0x4009801709da 0x1c9411e83310022) (w 0xc00687b70012 0xe7c0f54013800a 0x42b1801307b6 0x46008800d0006)) (q (w 0x15f42c0853107f5 0x9bc01886430412 0x24cc3a8817707b2 0x29540f98a2f10a6) (w 0x6c00887b1002a 0x103c34d80010572 0x1c94198800d0f6e 0xc11e80050012))) (q (q (w 0x2400287250556 0xe07682dc8003 0x1eba002c0010f75 0x260008005109a) (w 0x29d2006c0010f39 0x71c00640118002 0x4077879c8027 0x1e9c3de80110ce6)) (q (w 0x17fc05140158002 0x151c2a480ed01aa 0x117400882b90f4e 0x400287bd002a) (w 0x4600087bd0b5e 0x4400380190009 0x4415784068023 0x229c1b683e2802b)))) (q (q (q (w 0x24c3b1816b00c2 0x110415880a1034e 0x5e000801109ba 0x1407789f30ec5) (w 0x5a43b140198002 0x1ef4001820e8037 0x13bc04a40038002 0x119c34380050006)) (q (w 0x1411e800388ca 0x5c00c87af0012 0x1ef4008804900e6 0x14000823d001a) (w 0x72c01c8070802f 0x8f42a882a701de 0x3416280110562 0x5e0008013002e))) (q (q (w 0x143d780030011 0xaea004c0010007 0x43b182d3006e 0x19c427d4019800a) (w 0x3bc3b1801903d2 0x5c13d80090aa2 0x14006823d0022 0x26bc13440098002)) (q (w 0x442a884f904e2 0x3bc06487630ce2 0x1400680130022 0x5a400240178002) (w 0x7c0df800e8033 0xa141638247042a 0x17c18f82cd07b6 0x21943d784ef0b4a)))))))) (q (q (q (q (w 0x5400b80190ec6 0xb9411e87bd0022 0x3e00080050d0e 0x25200ac2dd0b61) (w 0x1a1c277807d00be 0x1ebc0078015000a 0x8f43de80ed002e 0x400b82c50002)) (q (w 0x1d8c0778002801f 0x8f43de800d0bfa 0x1c8c007874f0116 0x400987830012) (w 0x674002897f0007 0x2194153879d00e6 0x2600280010022 0x2400182390009))) (q (q (w 0x6a001c001069e 0x34001800704ae 0x1ed2001c0050002 0x297a003c0030002) (w 0x1400380010436 0x4cc00340098006 0x12007c001000a 0xe4a008c0070a26)) (q (w 0x1f4277836711ae 0x1d3c0028687000e 0x42c189d28027 0x72c00980158012) (w 0x9ec2d880010f3a 0x3c3ce81cb002a 0x8e2009c0010f7a 0x1400980118022)))) (q (q (q (w 0x4c008823c8027 0x7ec1a44013800a 0x14ac47040158cc6 0x4c39c825d002a) (w 0x560008007000a 0xb341a4800b0011 0xb9401682171282 0x4c39c800d002a)) (q (w 0x8e40008007001e 0x2e00380050a26 0x3600580010f5d 0x1ef404188b113a5) (w 0x2c00180090002 0x3400387bd0136 0x20c10740078002 0x2c00180070f7a))) (q (w 0x12000c23d0002 0x10022 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1053 u69 69),Z2043,Z3469⟩,⟨(R u71 Z308 71),Z1336,(R u111 Z2416 111),Z3920⟩,⟨Z577,Z1550,(R (R Z2752 u113 113) u125 125),Z4007⟩,⟨(R u65 Z824 65),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u70 Z1102 70),(R u42 Z2135 42),Z3553⟩,⟨(R u1 Z370 1),(R u32 Z1381 32),(R u111 Z2469 111),Z3938⟩,⟨(R Z627 u69 69),(R u32 Z1598 32),Z2777,Z4028⟩,⟨Z907,(R Z1874 u5 5),Z3178,(R Z4146 u48 48)⟩⟩,⟨⟨Z161,(R u71 Z1148 71),Z2267,Z3690⟩,⟨(R u90 Z459 90),Z1462,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3963 u48 48)⟩,⟨(R u70 Z679 70),(R u42 Z1698 42),Z2819,Z4065⟩,⟨Z945,(R u6 Z1921 6),(R (R (R Z3313 u96 96) u124 124) u126 126),Z945⟩⟩,⟨⟨(R u70 Z273 70),Z1193,Z2337,Z3868⟩,⟨Z519,(R u90 Z1513 90),Z2683,Z3985⟩,⟨Z739,Z1752,Z2841,Z4086⟩,⟨Z998,(R u7 Z1971 7),Z3375,Z998⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u6 Z1069 6),Z2054,Z3495⟩,⟨(R u71 Z312 71),(R (R Z1347 u59 59) u155 155),(R u111 Z2421 111),(R Z3924 u48 48)⟩,⟨Z590,Z1571,(R u50 Z2758 50),(R Z4011 u126 126)⟩,⟨(R u50 Z849 50),Z1828,Z2900,(R Z4132 u48 48)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1113 7),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3560⟩,⟨(R u1 Z383 1),(R u32 Z1393 32),(R u57 (R u50 Z2496 50) 57),Z3944⟩,⟨(R u6 Z642 6),(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R Z2805 u114 114) u126 126),Z4033⟩,⟨Z921,Z1884,(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z4156 u126 126)⟩⟩,⟨⟨Z187,(R u71 Z1155 71),Z2276,Z3743⟩,⟨Z481,(R (R Z1479 u89 89) u125 125),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3969⟩,⟨(R u7 Z694 7),(R u50 Z1705 50),Z2824,Z4071⟩,⟨Z954,(R u70 Z1935 70),Z3319,Z954⟩⟩,⟨⟨(R u70 Z278 70),(R Z1213 u96 96),(R Z2353 u48 48),Z3900⟩,⟨Z528,(R u32 Z1536 32),(R (R Z2697 u114 114) u124 124),Z3991⟩,⟨Z766,Z1768,Z2846,Z4103⟩,⟨Z1004,(R u111 (R u71 Z1993 71) 111),Z3382,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u6 Z1077 6),(R u57 (R u42 Z2072 42) 57),Z3505⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1369 u89 89),(R u111 Z2427 111),Z3930⟩,⟨Z609,Z1576,Z2762,Z4015⟩,⟨(R u90 Z873 90),Z1847,Z2907,(R Z4137 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1126 7),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3642⟩,⟨(R u65 Z405 65),(R u90 Z1404 90),(R u57 Z2503 57),Z3950⟩,⟨(R u6 Z650 6),(R u1 Z1653 1),Z2809,(R Z4040 u48 48)⟩,⟨Z928,Z1895,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z4160 u126 126)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1168 32),(R u111 Z2304 111),Z3818⟩,⟨Z495,(R u32 Z1484 32),Z2639,(R Z3974 u124 124)⟩,⟨(R (R Z709 u47 47) u143 143),(R Z1742 u114 114),Z2833,(R Z4075 u126 126)⟩,⟨(R (R Z975 u52 52) u148 148),(R u70 Z1947 70),Z3325,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1234 57),(R (R Z2381 u106 106) u126 126),Z3905⟩,⟨Z538,(R u32 Z1540 32),(R (R Z2721 u61 61) u181 181),Z3997⟩,⟨(R Z790 u96 96),Z1780,Z2856,Z4108⟩,⟨Z1034,(R u111 (R u71 Z2002 71) 111),Z3388,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1093 70),(R u57 Z2080 57),Z3524⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1373 u123 123),(R u111 Z2462 111),(R Z3934 u124 124)⟩,⟨Z616,(R Z1584 u96 96),Z2767,Z4023⟩,⟨Z900,Z1851,(R u57 Z2926 57),(R Z4142 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1132 u151 151),(R (R Z2220 u105 105) u123 123),Z3661⟩,⟨(R u42 Z434 42),Z1428,(R u50 Z2551 50),Z3956⟩,⟨(R u70 Z664 70),(R u65 Z1679 65),Z2813,(R Z4045 u124 124)⟩,⟨Z935,(R u6 Z1912 6),(R u111 Z3257 111),Z4164⟩⟩,⟨⟨(R u6 Z261 6),Z1176,Z2329,Z3824⟩,⟨Z506,(R u32 Z1496 32),(R Z2645 u123 123),Z3979⟩,⟨(R u111 (R u71 Z727 71) 111),Z1746,Z2837,Z4081⟩,⟨Z981,Z1952,Z3353,Z981⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 (R u90 Z1313 90) 122),(R u111 Z2412 111),Z3911⟩,⟨(R (R Z553 u44 44) u140 140),Z1545,(R (R Z2747 u113 113) u125 125),Z4003⟩,⟨(R u1 Z802 1),Z1798,Z2862,Z4123⟩,⟨Z1043,Z2023,Z3427,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1055 u69 69),Z2045,Z3470⟩,⟨(R u71 Z309 71),(R (R Z1344 u59 59) u155 155),(R u111 Z2418 111),Z3921⟩,⟨Z578,Z1552,Z2753,Z4008⟩,⟨(R u65 Z830 65),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2890,(R Z4129 u124 124)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1103 70),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3555⟩,⟨(R u1 Z373 1),(R u32 Z1382 32),Z2487,Z3940⟩,⟨(R Z628 u69 69),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2782,(R Z4029 u124 124)⟩,⟨Z913,(R Z1875 u5 5),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4153⟩⟩,⟨⟨Z162,(R u71 Z1150 71),(R (R Z2270 u106 106) u124 124),Z3691⟩,⟨(R Z469 u106 106),Z1468,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z3964 u48 48)⟩,⟨Z682,(R u50 Z1699 50),Z2820,Z4067⟩,⟨Z947,(R u6 Z1923 6),(R (R (R Z3316 u96 96) u124 124) u126 126),Z947⟩⟩,⟨⟨(R u70 Z274 70),Z1196,Z2339,Z3896⟩,⟨Z522,(R (R Z1531 u96 96) u126 126),Z2692,Z3986⟩,⟨(R u32 Z745 32),Z1754,Z2843,(R Z4087 u124 124)⟩,⟨Z1001,(R u7 Z1974 7),Z3376,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u6 Z1073 6),Z2059,Z3498⟩,⟨(R u71 Z313 71),Z1353,(R u111 Z2422 111),Z3927⟩,⟨Z599,Z1572,(R u50 Z2759 50),(R Z4012 u126 126)⟩,⟨(R u50 Z852 50),Z1837,Z2903,Z4134⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1116 7),Z2170,Z3602⟩,⟨(R u1 Z385 1),(R u32 Z1394 32),(R u57 (R u50 Z2497 50) 57),Z3945⟩,⟨(R u6 Z644 6),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2806,Z4034⟩,⟨Z924,Z1886,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4157⟩⟩,⟨⟨Z188,(R u71 Z1156 71),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3756⟩,⟨Z484,(R (R Z1480 u89 89) u125 125),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3970⟩,⟨(R u7 Z697 7),(R u50 (R u42 Z1707 42) 50),Z2829,Z4072⟩,⟨Z957,(R u70 Z1938 70),Z3320,Z957⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1229 57),Z2357,Z3901⟩,⟨Z529,(R u32 Z1537 32),(R (R Z2699 u114 114) u124 124),Z3992⟩,⟨Z772,Z1769,Z2847,Z4104⟩,⟨(R Z1025 u5 5),(R u71 Z1997 71),Z3384,(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1086 70),(R u57 (R u42 Z2074 42) 57),Z3506⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1370 u89 89) u123 123),(R u111 Z2430 111),Z3931⟩,⟨Z610,Z1578,(R u50 Z2764 50),Z4017⟩,⟨(R u90 Z882 90),Z1848,Z2908,(R Z4138 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1127 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3644⟩,⟨(R (R Z417 u89 89) u105 105),Z1409,(R u57 Z2506 57),Z3951⟩,⟨(R u6 Z651 6),(R Z1661 u161 161),Z2810,Z4042⟩,⟨Z929,(R Z1900 u69 69),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191),Z4161⟩⟩,⟨⟨(R u6 Z256 6),Z1170,(R u111 Z2306 111),Z3820⟩,⟨Z501,(R u32 Z1485 32),(R (R Z2641 u113 113) u123 123),(R Z3976 u126 126)⟩,⟨(R u111 (R u71 Z721 71) 111),(R (R Z1743 u106 106) u114 114),Z2834,Z4076⟩,⟨(R (R Z976 u52 52) u148 148),(R u70 Z1949 70),Z3327,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1235 57),(R u111 Z2409 111),Z3906⟩,⟨(R (R Z550 u44 44) u140 140),(R u32 Z1541 32),(R (R Z2722 u61 61) u181 181),Z3998⟩,⟨(R u1 Z795 1),Z1786,Z2857,(R Z4110 u124 124)⟩,⟨Z1037,(R u71 Z2003 71),Z3390,Z1037⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1095 70),(R u42 Z2122 42),Z3545⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1374 u89 89) u123 123),(R u111 Z2463 111),(R Z3935 u126 126)⟩,⟨Z618,(R Z1585 u96 96),Z2768,(R Z4024 u48 48)⟩,⟨Z902,Z1852,(R u57 Z2927 57),(R Z4143 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1139 71),Z2254,Z3663⟩,⟨(R Z442 u26 26),(R (R Z1450 u61 61) u157 157),(R u50 Z2560 50),Z3959⟩,⟨(R u70 Z667 70),(R (R Z1687 u105 105) u113 113),Z2814,(R Z4046 u126 126)⟩,⟨Z937,(R u6 Z1915 6),(R (R Z3259 u123 123) u125 125),(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u6 Z263 6),(R u32 Z1178 32),(R u42 Z2334 42),Z3825⟩,⟨Z507,(R u32 Z1497 32),(R (R Z2646 u113 113) u123 123),Z3980⟩,⟨(R u71 Z729 71),Z1748,Z2838,(R Z4082 u48 48)⟩,⟨Z982,Z1958,Z3359,Z982⟩⟩,⟨⟨(R u71 Z301 71),(R u122 (R u90 Z1314 90) 122),(R u111 Z2413 111),Z3912⟩,⟨Z574,Z1546,(R (R Z2748 u113 113) u125 125),Z4004⟩,⟨(R u1 Z804 1),Z1799,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4124 u48 48)⟩,⟨Z1045,(R Z2033 u48 48),Z3443,Z1045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1057,Z2049,Z3472⟩,⟨(R u71 Z310 71),(R (R Z1345 u59 59) u155 155),(R u111 Z2419 111),Z3922⟩,⟨Z579,Z1553,(R u50 Z2754 50),(R Z4009 u124 124)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2896,(R Z4130 u126 126)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1105,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3557⟩,⟨(R u1 Z376 1),Z1384,(R u57 (R u50 Z2490 50) 57),Z3941⟩,⟨Z633,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2783,(R Z4030 u126 126)⟩,⟨Z916,(R Z1876 u5 5),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4154⟩⟩,⟨⟨Z163,(R u71 Z1152 71),(R (R Z2272 u106 106) u124 124),Z3696⟩,⟨Z474,(R (R Z1476 u89 89) u125 125),Z2594,Z3967⟩,⟨Z686,(R u50 (R u42 Z1701 42) 50),Z2821,Z4068⟩,⟨Z951,(R u6 Z1924 6),Z3317,Z951⟩⟩,⟨⟨(R u70 Z275 70),Z1202,(R u42 Z2346 42),Z3897⟩,⟨Z526,Z1534,(R (R Z2694 u114 114) u124 124),Z3987⟩,⟨(R u32 Z751 32),Z1760,Z2844,(R Z4088 u126 126)⟩,⟨Z1002,(R u7 Z1977 7),Z3378,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u6 Z1074 6),(R u57 (R u42 Z2067 42) 57),Z3500⟩,⟨(R u71 (R Z314 u69 69) 71),Z1356,(R u111 Z2424 111),Z3928⟩,⟨(R Z601 u5 5),Z1573,(R u50 Z2760 50),Z4013⟩,⟨(R u50 Z858 50),Z1839,Z2905,Z4135⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1118 7),Z2185,Z3611⟩,⟨(R u65 Z396 65),Z1395,(R u57 Z2499 57),Z3946⟩,⟨(R u6 Z647 6),(R u1 Z1644 1),Z2807,Z4038⟩,⟨Z925,Z1890,Z3211,Z4158⟩⟩,⟨⟨Z189,Z1158,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3810⟩,⟨Z490,Z1481,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3972⟩,⟨(R u7 Z700 7),(R u50 (R u42 Z1710 42) 50),Z2830,Z4073⟩,⟨Z963,(R u70 Z1941 70),Z3321,Z963⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1231 57),Z2359,Z3902⟩,⟨Z530,(R u32 Z1538 32),Z2700,Z3995⟩,⟨Z778,Z1775,Z2849,(R Z4105 u48 48)⟩,⟨(R Z1027 u5 5),(R u111 (R u71 Z1999 71) 111),Z3385,(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1089 70),(R u57 Z2076 57),Z3517⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1371 u89 89) u123 123),(R u111 Z2433 111),Z3932⟩,⟨Z612,Z1579,(R u50 Z2765 50),Z4018⟩,⟨(R Z894 u114 114),Z1849,Z2909,Z4139⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1129 7),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3645⟩,⟨Z421,(R u90 Z1415 90),(R u50 Z2547 50),Z3952⟩,⟨(R u6 Z653 6),(R u65 Z1670 65),Z2811,Z4043⟩,⟨Z931,(R Z1901 u69 69),(R u111 Z3245 111),(R Z4162 u124 124)⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1172 32),(R u111 Z2317 111),Z3821⟩,⟨Z503,Z1490,(R (R Z2642 u113 113) u123 123),Z3977⟩,⟨(R u71 Z723 71),(R (R Z1744 u106 106) u114 114),Z2835,Z4078⟩,⟨(R (R Z977 u52 52) u148 148),(R u70 Z1950 70),Z3328,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1237 u26 26),(R u111 Z2410 111),Z3909⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1543 32),(R (R Z2725 u61 61) u181 181),(R Z3999 u48 48)⟩,⟨(R u1 Z798 1),Z1789,Z2858,(R Z4111 u126 126)⟩,⟨Z1039,(R u111 (R u71 Z2004 71) 111),Z3415,Z1039⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1097 70),(R u42 Z2124 42),Z3546⟩,⟨(R u71 (R u70 Z344 70) 71),Z1375,(R u111 Z2464 111),(R Z3936 u126 126)⟩,⟨Z622,(R u32 Z1589 32),(R u50 Z2770 50),Z4026⟩,⟨Z903,Z1863,(R u57 Z2928 57),(R (R Z4144 u48 48) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1142 71),Z2256,Z3670⟩,⟨(R u90 Z450 90),(R (R Z1451 u61 61) u157 157),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3960⟩,⟨(R u70 Z670 70),Z1693,Z2815,Z4047⟩,⟨Z939,(R u6 Z1918 6),Z3298,(R Z4166 u124 124)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1181 32),(R u42 Z2335 42),Z3854⟩,⟨Z510,(R Z1506 u26 26),Z2679,Z3981⟩,⟨(R u111 (R u71 Z730 71) 111),Z1749,Z2839,Z4084⟩,⟨Z983,(R u7 Z1965 7),Z3372,Z983⟩⟩,⟨⟨(R u71 Z302 71),(R u90 (R Z1316 u89 89) 90),(R u111 Z2414 111),Z3916⟩,⟨Z575,Z1547,(R Z2750 u125 125),Z4005⟩,⟨(R u1 Z806 1),Z1806,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩,⟨Z1048,(R Z2035 u48 48),Z3445,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u6 Z1060 6),Z2051,Z3491⟩,⟨(R u71 Z311 71),(R (R Z1346 u59 59) u155 155),(R u111 Z2420 111),(R Z3923 u48 48)⟩,⟨Z580,Z1560,Z2755,(R Z4010 u124 124)⟩,⟨Z845,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2897,Z4131⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1110,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3559⟩,⟨(R u1 Z382 1),(R u32 Z1392 32),(R u57 (R u50 Z2493 50) 57),Z3943⟩,⟨(R u6 Z638 6),(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R Z2804 u114 114) u126 126),Z4031⟩,⟨Z919,Z1881,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z4155 u124 124)⟩⟩,⟨⟨Z164,(R u71 Z1153 71),(R (R Z2273 u106 106) u124 124),Z3742⟩,⟨Z478,(R (R Z1477 u89 89) u125 125),Z2613,Z3968⟩,⟨(R u7 Z691 7),(R u42 Z1704 42),Z2823,(R Z4069 u48 48)⟩,⟨Z952,(R u6 Z1925 6),Z3318,Z952⟩⟩,⟨⟨(R u70 Z277 70),(R Z1210 u96 96),(R u42 Z2348 42),Z3898⟩,⟨Z527,(R u32 Z1535 32),(R (R Z2695 u114 114) u124 124),Z3988⟩,⟨(R Z761 u48 48),Z1763,Z2845,Z4089⟩,⟨Z1003,(R u71 Z1988 71),Z3380,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u6 Z1076 6),(R u57 (R u42 Z2070 42) 57),Z3501⟩,⟨Z315,Z1365,(R u111 Z2425 111),Z3929⟩,⟨(R Z605 u5 5),Z1575,Z2761,Z4014⟩,⟨(R Z866 u26 26),Z1841,Z2906,Z4136⟩⟩,⟨⟨Z88,(R u7 Z1120 7),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3613⟩,⟨(R u65 Z399 65),(R u90 Z1403 90),(R u57 Z2502 57),Z3949⟩,⟨(R u6 Z648 6),(R u1 Z1647 1),Z2808,Z4039⟩,⟨Z926,Z1892,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191),(R Z4159 u124 124)⟩⟩,⟨⟨Z190,Z1163,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3817⟩,⟨Z493,(R u32 Z1483 32),Z2630,(R Z3973 u124 124)⟩,⟨(R u7 Z703 7),Z1720,Z2832,(R Z4074 u124 124)⟩,⟨(R (R Z973 u52 52) u148 148),(R u70 Z1944 70),Z3323,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1232 57),(R (R Z2380 u106 106) u126 126),Z3904⟩,⟨Z532,(R u32 Z1539 32),Z2703,Z3996⟩,⟨(R Z789 u96 96),Z1778,Z2850,Z4107⟩,⟨Z1032,(R u71 Z2000 71),Z3386,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1091 70),(R u57 Z2078 57),Z3519⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1372 u89 89) u123 123),(R u111 Z2434 111),(R Z3933 u124 124)⟩,⟨Z613,(R Z1581 u96 96),(R u50 Z2766 50),Z4022⟩,⟨Z898,Z1850,Z2910,(R Z4141 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1130 7),(R u111 Z2214 111),Z3651⟩,⟨(R u42 Z425 42),(R (R Z1426 u96 96) u124 124),(R u50 Z2548 50),Z3955⟩,⟨(R Z656 u142 142),(R u65 Z1673 65),Z2812,Z4044⟩,⟨Z933,Z1905,(R u111 Z3247 111),(R Z4163 u126 126)⟩⟩,⟨⟨(R u6 Z259 6),(R u32 Z1174 32),(R (R Z2327 u105 105) u125 125),Z3823⟩,⟨Z504,Z1491,(R (R Z2644 u113 113) u123 123),Z3978⟩,⟨(R u71 Z726 71),(R (R Z1745 u106 106) u114 114),Z2836,Z4080⟩,⟨Z978,(R u70 Z1951 70),Z3351,Z978⟩⟩,⟨⟨(R u7 Z296 7),(R u122 (R u90 Z1308 90) 122),(R u111 Z2411 111),Z3910⟩,⟨(R (R Z552 u44 44) u140 140),(R u32 Z1544 32),(R (R Z2726 u61 61) u181 181),(R Z4000 u48 48)⟩,⟨(R u1 Z800 1),Z1794,Z2859,Z4112⟩,⟨Z1041,Z2011,Z3417,Z1041⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1099 70),(R u42 Z2126 42),Z3550⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1380 32),(R u111 Z2467 111),Z3937⟩,⟨Z625,(R u32 Z1595 32),(R u50 Z2771 50),Z4027⟩,⟨Z905,Z1869,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R Z4145 u48 48) u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1144 71),Z2258,Z3689⟩,⟨(R u90 Z453 90),Z1456,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3962⟩,⟨(R u70 Z673 70),(R u50 Z1696 50),Z2817,Z4063⟩,⟨Z942,(R u6 Z1920 6),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z4167 u126 126)⟩⟩,⟨⟨(R u70 Z271 70),Z1186,(R u42 Z2336 42),Z3866⟩,⟨Z516,(R u90 Z1512 90),Z2680,Z3982⟩,⟨(R u111 (R u71 Z732 71) 111),Z1751,Z2840,Z4085⟩,⟨Z993,(R u7 Z1968 7),Z3373,Z993⟩⟩,⟨⟨(R u71 Z303 71),Z1322,(R u111 Z2415 111),Z3919⟩,⟨Z576,Z1549,(R (R Z2751 u113 113) u125 125),Z4006⟩,⟨(R u65 Z821 65),Z1812,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4127⟩,⟨(R Z1051 u69 69),(R Z2037 u48 48),Z3446,(R Z1051 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
