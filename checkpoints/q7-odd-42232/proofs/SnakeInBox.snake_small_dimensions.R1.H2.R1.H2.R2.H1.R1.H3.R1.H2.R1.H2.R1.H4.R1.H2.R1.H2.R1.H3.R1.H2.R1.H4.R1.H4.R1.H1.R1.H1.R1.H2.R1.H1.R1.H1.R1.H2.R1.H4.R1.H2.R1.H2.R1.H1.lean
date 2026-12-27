import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2188906 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 100617059360931) (lf 56629748359235) (lf 109411845445267746617638954)) (node (node (lf 1302673) (lf 10200743941) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 1679437) (lf 141303419314353)) (node (node (lf 6715326495144419672198) (lf 14362484822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 1761367) (lf 3350935)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 8523341883) (lf 1004422578034032798) (lf 3424565))) (node (node (node (lf 172037) (lf 3506535) (lf 172037) (lf 172037)) (lf 97318121824393) (lf 127008023044291) (lf 7315742797)) (node (node (lf 1319057) (lf 15704563818) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 15906480325) (lf 16712016089)) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 119311441666201) (lf 3162383)) (node (node (lf 270367) (lf 16644882534) (lf 270367) (lf 270367)) (lf 140200551866543) (lf 7181459523) (lf 3309887))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 114912455614601) (lf 1135039063399416012)) (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 14966989007) (lf 17249050813)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 122060556427418) (lf 3522841)) (node (lf 11476983971) (lf 1441185969646010400) (lf 1612349146650951718) (lf 3408201))) (node (node (node (lf 1286289) (lf 3473789) (lf 1286289) (lf 1286289)) (lf 3288703019) (lf 58829979607107) (lf 69826438324271)) (node (node (lf 47830836387863) (lf 2031623) (lf 47830836387863) (lf 47830836387863)) (lf 4094058533) (lf 1080978823360086160) (lf 141304359002361)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 499741) (lf 6376054815) (lf 3424553)) (node (lf 1368103) (lf 42336097181763) (lf 132506789159081) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 56630687883331) (lf 130307900137643)) (node (node (lf 1433735) (lf 12214255621) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 5436448837) (lf 1085497268139327664)) (node (node (lf 18143619768341) (lf 15436226662) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 23623090256) (lf 3359031))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 7584194605)) (node (node (lf 1543675923) (lf 2031749) (lf 1543675923) (lf 1543675923)) (lf 855780697969082534) (lf 5436465227) (lf 141303956185273)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 136354006106264) (lf 3293455)) (node (node (lf 88521290514576) (lf 16644915306) (lf 88521290514576) (lf 88521290514576)) (lf 860289795624386718) (lf 6644342821) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 3424627) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102815948431523) (lf 128107668906181) (lf 69826572574827)) (node (node (lf 1677893651) (lf 12483354682) (lf 1677893651) (lf 1677893651)) (lf 1080961228892078224) (lf 999913480378728646) (lf 2089087)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 139103053766861) (lf 3277083)) (node (lf 2751766563) (lf 1597507) (lf 15571148966) (lf 3539273))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 120410416455883) (lf 110621361574202983892762670)) (node (node (lf 84022336846697872777953286) (lf 17046683655) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674337452068) (lf 679955) (lf 141304291885304)) (node (node (lf 12684861589) (lf 128655343566906) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 69825364451415) (lf 3162411)) (node (lf 56628540153895) (lf 5167947843) (lf 1080992019110232232) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 113812943986883) (lf 129758144315562)) (node (node (lf 1695919) (lf 13422362629) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 14027432139) (lf 811059)) (node (node (lf 10330428900450345582600) (lf 16107315312) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 466999) (lf 122610110881943) (lf 3211529)) (node (node (lf 12819095707) (lf 126458467762266) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 23622975520) (lf 3506487))) (node (node (node (lf 73735) (lf 3178861) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 1477224663142154308) (lf 110016824881924623630434348)) (node (node (lf 1812127763) (lf 17046741118) (lf 1812127763) (lf 1812127763)) (lf 7583703087) (lf 5302214727) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 16644243480) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858360472) (lf 1558297154224275482) (lf 3211543)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 1144019320927797406) (lf 195719646969892) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361715875) (lf 8560226109437932765320) (lf 62129856897103)) (node (node (lf 204821) (lf 14362402902) (lf 204821) (lf 204821)) (lf 417811) (lf 5436448841) (lf 210015244501054)) (node (node (lf 1946378261) (lf 117659958689846) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 138553297830044) (lf 3359011)) (node (lf 3020234789) (lf 5570617411) (lf 136905372803303) (lf 3260747))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 129207314784459) (lf 62129856716849)) (node (node (lf 100615582834835) (lf 11274616849) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674337337364) (lf 6107586627) (lf 3162371)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (lf 103916332482716) (lf 69825364418591) (lf 3309867)) (node (lf 88858040197222780681601030) (lf 598085) (lf 61030211084363) (lf 3473751)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 10920724719606218145800) (lf 127007486189767) (lf 68727060930667)) (node (node (lf 270353) (lf 14630469637) (lf 270353) (lf 270353)) (lf 7449600047) (lf 14027432133) (lf 2064632)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655833) (lf 118761685827734) (lf 3244301)) (node (node (lf 14966841503) (lf 138553095848026) (lf 14966841503) (lf 14966841503)) (lf 96114251522628260181950494) (lf 811043) (lf 3440955))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 128106595147973) (lf 139104127639757)) (node (node (lf 5570256915) (lf 1187975) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 7449731143) (lf 208915598770236)) (node (node (lf 102815008792731) (lf 102265856147496) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 122610379350171) (lf 3408153)) (node (node (lf 6644129827) (lf 139654889193596) (lf 6644129827) (lf 6644129827)) (lf 4228259873) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 368669) (lf 3375485) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 1663051) (lf 69826438324327)) (node (node (lf 85772108734596) (lf 15436144742) (lf 85772108734596) (lf 85772108734596)) (lf 3959840803) (lf 132505178595529) (lf 17181958366)) (node (node (lf 10478020867438799962132) (lf 131953610063926) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4094124077) (lf 8523604059) (lf 3227943)) (node (lf 774711505958748292) (lf 13624713411) (lf 136904835915945) (lf 3178833))) (node (node (node (lf 647185) (lf 1106053) (lf 647185) (lf 647185)) (lf 11879686309) (lf 129207314768067) (lf 1657386792527724592)) (node (node (lf 118209782161559) (lf 12482723857) (lf 118209782161559) (lf 118209782161559)) (lf 11437233557518980268054) (lf 22817685524) (lf 3227907)) (node (node (lf 6375612447) (lf 128656283091016) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 140202699612367) (lf 3244337)) (node (lf 127004935774371) (lf 109964384813188) (lf 61030076801067) (lf 3391835))))) (node (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (lf 127005338427555) (lf 47834058006599) (lf 13355938164705535279146)) (node (node (lf 1433745) (lf 10201636888) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 5436448843) (lf 141303419117745)) (node (node (lf 7895918115861830975622) (lf 14630469649) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 6375596055) (lf 119861129461846) (lf 6375596055) (lf 6375596055)) (lf 4228309039) (lf 1144036915530023070) (lf 3473717))) (node (node (node (lf 303109) (lf 3539303) (lf 303109) (lf 303109)) (lf 101716168319113) (lf 127008023109831) (lf 7315742765)) (node (node (lf 1450129) (lf 16107044869) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 15906611405) (lf 16712016057)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825541145) (lf 136903762043033) (lf 3211535)) (node (node (lf 270365) (lf 138553901154406) (lf 270365) (lf 270365)) (lf 140200551866527) (lf 7181459491) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609451) (lf 128107668906183) (lf 1135039063399415980)) (node (node (lf 84672462880915) (lf 12214255623) (lf 84672462880915) (lf 84672462880915)) (lf 797232803100295312) (lf 13893198023) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 128654135607336) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 999920078253801626) (lf 3162395)) (node (lf 93469629776035) (lf 1441185969645944864) (lf 13208364209366475784230) (lf 3424585))) (node (node (node (lf 1417361) (lf 3506557) (lf 1417361) (lf 1417361)) (lf 3020251173) (lf 12175256455500821782594) (lf 69826438291535)) (node (node (lf 47832447000599) (lf 2031751) (lf 47832447000599) (lf 47832447000599)) (lf 4094058517) (lf 712787) (lf 141304359002353)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 1024061) (lf 8523604047) (lf 3457321)) (node (lf 30239321546787) (lf 4899512387) (lf 136904835670185) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 56630687948871) (lf 15839617226)) (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 7315529805) (lf 1153054011597390000)) (node (node (lf 31337759301653) (lf 15704342545) (lf 31337759301653) (lf 31337759301653)) (lf 855785096552431766) (lf 1540282755446259734) (lf 3547567)) (node (node (lf 12819112095) (lf 16644751446) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 23623090208) (lf 3408183))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (lf 8560081976655523119240) (lf 1646665) (lf 68727060930605)) (node (node (lf 1812111379) (lf 16912449541) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 5436465223) (lf 141303956054201)) (node (node (lf 50031738740763) (lf 126454038577176) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 1794139) (lf 3326223)) (node (node (lf 88521290481808) (lf 138554169589866) (lf 88521290481808) (lf 88521290481808)) (lf 1144019321196298414) (lf 7315431461) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 3473779) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 128106595131529) (lf 62129856929871)) (node (node (lf 172051) (lf 13422362631) (lf 172051) (lf 172051)) (lf 450611) (lf 1712209) (lf 69826438225983)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 139103053766813) (lf 3391773)) (node (lf 3020202019) (lf 4765294659) (lf 127558852591782) (lf 3162443))) (node (node (node (lf 1679493) (lf 3408255) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 129206509478091) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 17046757502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674337452052) (lf 6107619411) (lf 141304291885296)) (node (node (lf 14832345237) (lf 131953878499386) (lf 14832345237) (lf 14832345237)) (lf 8389107741) (lf 69825364451407) (lf 3195179)) (node (lf 56628003266595) (lf 565315) (lf 1117020816129196200) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 31339370061861) (lf 118210990497987) (lf 15772237994)) (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 13758980293) (lf 679987)) (node (node (lf 119307280507017) (lf 2031633) (lf 119307280507017) (lf 119307280507017)) (lf 3825655849) (lf 122609976533143) (lf 3227913)) (node (node (lf 14966579355) (lf 128657491050586) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 843875) (lf 3522871))) (node (node (node (lf 188423) (lf 3342701) (lf 188423) (lf 188423)) (lf 1400875) (lf 1477220814650114056) (lf 139104396091627)) (node (node (lf 3422740499) (lf 139271) (lf 3422740499) (lf 3422740499)) (lf 3288703017) (lf 6375989323) (lf 25502392428)) (node (node (lf 10404369013426501156891) (lf 138548666662936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 1558297154224209946) (lf 3227927)) (node (node (lf 3422871587) (lf 139654083887216) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 1603340847549022244) (lf 3391811))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 8560262138234951729288) (lf 62129856897071)) (node (node (lf 237589) (lf 14630469639) (lf 237589) (lf 237589)) (lf 3959873587) (lf 7583965261) (lf 1720444884026638398)) (node (node (lf 2214830101) (lf 119858981978166) (lf 2214830101) (lf 2214830101)) (lf 499771) (lf 1826911) (lf 3391779)) (node (lf 335909) (lf 6644392003) (lf 132506789404873) (lf 3342667))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 120410416439491) (lf 1657386792662171728)) (node (node (lf 118207768879251) (lf 11275477032) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 6107586579) (lf 3187075)) (node (node (lf 2214846491) (lf 117661166649416) (lf 2214846491) (lf 2214846491)) (lf 138551150198956) (lf 122610245099727) (lf 3457327)) (node (lf 88859811084653856798556166) (lf 630853) (lf 61030211084331) (lf 3490135)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920724719606218129416) (lf 127008023060679) (lf 62129722712141)) (node (node (lf 401425) (lf 14630821978) (lf 401425) (lf 401425)) (lf 91277957943850287122169894) (lf 14832771277) (lf 17249018089)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 999917878962077846) (lf 3260685)) (node (node (lf 8191210140627843104918) (lf 139652607492186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 7181492323) (lf 3473723))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (lf 58827831894059) (lf 110514274869385) (lf 139104127639725)) (node (node (lf 82814444134824463330082835) (lf 10200743943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524526761) (lf 7449862223) (lf 208915598770236)) (node (node (lf 120407194837147) (lf 109962437656616) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 121510733373595) (lf 3424537)) (node (lf 87650737709102135901454371) (lf 3825606689) (lf 1612349146651181126) (lf 3227975))) (node (node (node (lf 630813) (lf 3391869) (lf 630813) (lf 630813)) (lf 1053944578930204834) (lf 58829979623499) (lf 61030076833871)) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 132505178579145) (lf 17181958334)) (node (node (lf 10805813403) (lf 16644489270) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 6376087583) (lf 3309863)) (node (lf 92370051022980) (lf 13624729795) (lf 128108608430249) (lf 3211601))) (node (node (node (lf 385055) (lf 1187845) (lf 385055) (lf 385055)) (lf 12685025453) (lf 981897982156300482) (lf 141303419347177)) (node (node (lf 118208171532435) (lf 13422362641) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 186922480205844) (lf 3260675)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 140202699612319) (lf 3309873)) (node (lf 100617059377319) (lf 112163408068740) (lf 61030076604459) (lf 3440987))))) (node (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (lf 127005875298467) (lf 56630151028807) (lf 13355929156955920744490)) (node (node (lf 1695889) (lf 11274616837) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 5167996997) (lf 1153054011597586640)) (node (node (lf 7896026205551422750854) (lf 14630920282) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168998) (lf 12617996332616565440534) (lf 3449251)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (lf 4228309023) (lf 1144036915261587614) (lf 3506485))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (lf 128105521160357) (lf 7896134315035445444742) (lf 8389533805)) (node (node (lf 1712273) (lf 16107217008) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 8707854109071898132676) (lf 16711884985)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 136903761928345) (lf 3244303)) (node (node (lf 270361) (lf 139653412798566) (lf 270361) (lf 270361)) (lf 140200551833775) (lf 7315677253) (lf 3375425))) (node (node (node (lf 79790579942186610048679940) (lf 3359091) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082665643) (lf 128106595147913) (lf 1135039063399170220)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (lf 1080961229026328720) (lf 14966972619) (lf 16980353213)) (node (node (lf 120407194820755) (lf 131952670539816) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 120960977551514) (lf 3195163)) (node (lf 1351717) (lf 1441185969377509408) (lf 128108608413863) (lf 3457353))) (node (node (node (lf 1679505) (lf 3539325) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 12175328513094859710530) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 16912449543) (lf 47832446984211) (lf 47832446984211)) (lf 3422855189) (lf 745555) (lf 141304358969585)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 8523603999) (lf 3506473)) (node (lf 56627600613411) (lf 4899512387) (lf 1117024664621465800) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 98530627489893313900199942) (lf 15839617194)) (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 7315497029) (lf 1153054011328954544)) (node (node (lf 10330428900450345598996) (lf 15704662122) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465886920854) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 193520355377184) (lf 3424567))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (lf 8560118005452542083208) (lf 44535120453701) (lf 8389501005)) (node (node (lf 3422724115) (lf 16912523388) (lf 3422724115) (lf 3422724115)) (lf 3288719405) (lf 6376005711) (lf 136904835801273)) (node (node (lf 50031738707987) (lf 128653061865496) (lf 50031738707987) (lf 50031738707987)) (lf 136351858475176) (lf 52232909905995) (lf 3391763)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (lf 1144019321196298398) (lf 195720318304324) (lf 3506497))) (node (node (node (lf 6198790635083801870468) (lf 3506547) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 8560262142083443769540) (lf 62129856929839)) (node (node (lf 1946361877) (lf 13422878792) (lf 1946361877) (lf 1946361877)) (lf 483379) (lf 5436465225) (lf 210015244632158)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 138553297944780) (lf 3440925)) (node (lf 303139) (lf 5033730115) (lf 127558852591782) (lf 3195211))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 120410282221763) (lf 62129856946257)) (node (node (lf 84023517546408279781031942) (lf 10200743953) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387139474911428628) (lf 5839151171) (lf 141304291852528)) (node (node (lf 14832607389) (lf 16644522042) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 69825364451359) (lf 3244331)) (node (lf 56628540137507) (lf 5167980613) (lf 1117024664621220008) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 10920724719606218145828) (lf 127007083520195) (lf 1941613)) (node (node (lf 1187857) (lf 14362001413) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 14832738507) (lf 203416228479026)) (node (node (lf 119309428007063) (lf 2031761) (lf 119309428007063) (lf 119309428007063)) (lf 3825655833) (lf 122060287959238) (lf 3178765)) (node (node (lf 12819095703) (lf 131956025983066) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 876643) (lf 3359035))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 1477224663142154248) (lf 132507057873101)) (node (node (lf 5570224147) (lf 1187847) (lf 5570224147) (lf 5570224147)) (lf 7583703085) (lf 7449731147) (lf 208915598770236)) (node (node (lf 10404369013426501148690) (lf 139648178307096) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638710399019) (lf 12765570287405265141786) (lf 3277079)) (node (node (lf 6644097059) (lf 16913465468) (lf 6644097059) (lf 6644097059)) (lf 4228358177) (lf 195720318058532) (lf 3424579))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 8560262142083443769480) (lf 69826572574799)) (node (node (lf 86321931657363) (lf 14630838362) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 7583965257) (lf 1720444884026638398)) (node (node (lf 4093911069) (lf 126456051843126) (lf 4093911069) (lf 4093911069)) (lf 4094124077) (lf 6376087639) (lf 3522851)) (node (lf 368677) (lf 97322144410151951708749891) (lf 132506789404841) (lf 3440973))) (node (node (node (lf 253969) (lf 1105925) (lf 253969) (lf 253969)) (lf 12684992683) (lf 129206509461699) (lf 1657386792662171696)) (node (node (lf 100615985504407) (lf 12214255633) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 5570600981) (lf 3195139)) (node (node (lf 2214846487) (lf 119860189937736) (lf 2214846487) (lf 2214846487)) (lf 138551150198940) (lf 140202699612375) (lf 3178801)) (node (lf 96218610196643) (lf 112713432342723) (lf 59930565173323) (lf 3539287)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 118211393151171) (lf 62129722712109)) (node (node (lf 663569) (lf 15435874309) (lf 663569) (lf 663569)) (lf 11879702699) (lf 15906513101) (lf 17249018073)) (node (node (lf 7969822190145161576596) (lf 17046839422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 466985) (lf 122060220711062) (lf 3293453)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 6913024067) (lf 3522875))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 119311039013063) (lf 139104396091597)) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 14027448523) (lf 17249050861)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 122610245001371) (lf 3473689)) (node (lf 11208532131) (lf 11806195463340117327904) (lf 1612349146651181094) (lf 3342663))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (lf 1053944579064422562) (lf 58829174300739) (lf 61030076833839)) (node (node (lf 47830433718291) (lf 16107044871) (lf 47830433718291) (lf 47830433718291)) (lf 3825623077) (lf 941365585509941392) (lf 140754602934462)) (node (node (lf 10537361557) (lf 138550679928886) (lf 10537361557) (lf 10537361557)) (lf 8389107771) (lf 6376054863) (lf 3375401)) (node (lf 94569074278532) (lf 111063963566275) (lf 136905372803273) (lf 3342673))) (node (node (node (lf 647199) (lf 1089553) (lf 647199) (lf 647199)) (lf 15906250925) (lf 1053955576194228418) (lf 141303419347153)) (node (node (lf 118209782145171) (lf 13422960712) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 186922480205844) (lf 3293443)) (node (node (lf 4228112411) (lf 16644636744) (lf 4228112411) (lf 4228112411)) (lf 4228341807) (lf 140202699579599) (lf 3375413)) (node (lf 127005338443943) (lf 112163609419908) (lf 13355938164705535475786) (lf 3490139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 56630687899719) (lf 13355938164155175485482)) (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 7315497035) (lf 1153054011597586608)) (node (node (lf 1253401) (lf 15435874321) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 1540282755446358038) (lf 3482023)) (node (node (lf 10805829787) (lf 128657222615126) (lf 10805829787) (lf 10805829787)) (lf 8523341879) (lf 6376005665) (lf 3522869))) (node (node (node (lf 1122437) (lf 3391851) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 7584194637)) (node (node (lf 1204243) (lf 2031621) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 1695823) (lf 141303956185305)) (node (node (lf 32437673631771) (lf 117657945423896) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 136354006221000) (lf 3260687)) (node (node (lf 88521357631641) (lf 131957099724906) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 7315677221) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 3391859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361732267) (lf 128107132035269) (lf 62129856929895)) (node (node (lf 1677893651) (lf 12482723847) (lf 1677893651) (lf 1677893651)) (lf 1080961229026295952) (lf 14966972615) (lf 1153060608667254972)) (node (node (lf 120409073901723) (lf 16644374568) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 122060489179290) (lf 3244315)) (node (lf 2751766563) (lf 1441184869865881632) (lf 15571148998) (lf 3490121))) (node (node (node (lf 1286277) (lf 3359103) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 12175328519692063703115) (lf 110620845065368920025317422)) (node (node (lf 47832447049751) (lf 16912539772) (lf 47832447049751) (lf 47832447049751)) (lf 4093943829) (lf 680003) (lf 141304224751857)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 8389107741) (lf 52232909938767) (lf 3522857)) (node (lf 56628003282983) (lf 5167947843) (lf 1117024664621465768) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 98531217785703672605851654) (lf 129758144315562)) (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 12249124497688531386436) (lf 811091)) (node (node (lf 10330428896601853558792) (lf 16107044881) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515577) (lf 122610110881991) (lf 3178761)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 193520355377184) (lf 3473719))) (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 44535120437257) (lf 8389500973)) (node (node (lf 5570207763) (lf 17046683653) (lf 5570207763) (lf 5570207763)) (lf 3288719401) (lf 7449747535) (lf 1153058409375531192)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858475160) (lf 1558297154224275530) (lf 3162391)) (node (node (lf 2885984291) (lf 16644964464) (lf 2885984291) (lf 2885984291)) (lf 1144019321196232862) (lf 195720318304292) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 3539315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 7969930299079227113608) (lf 69826572574823)) (node (node (lf 1946361877) (lf 14362001415) (lf 1946361877) (lf 1946361877)) (lf 417827) (lf 7583965263) (lf 210015244632126)) (node (node (lf 2214830107) (lf 109963377180726) (lf 2214830107) (lf 2214830107)) (lf 104466155389082) (lf 138553297944732) (lf 3490077)) (node (lf 3020234789) (lf 5033746499) (lf 15503769766) (lf 3244363))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 129206375243971) (lf 62129856946225)) (node (node (lf 87421443301523) (lf 10201735192) (lf 87421443301523) (lf 87421443301523)) (lf 1387141673934684180) (lf 5839151123) (lf 141304157634800)) (node (node (lf 8117414157133615939732) (lf 138550948364346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 69825364418639) (lf 3260715)) (node (lf 56628540203047) (lf 5167980613) (lf 1925227) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 10920724715757726105608) (lf 118211393167559) (lf 7584194667)) (node (node (lf 139273) (lf 14362386518) (lf 139273) (lf 139273)) (lf 7449468967) (lf 15906480331) (lf 2072825)) (node (node (lf 119309428007061) (lf 16912449553) (lf 119309428007061) (lf 119309428007061)) (lf 3825655849) (lf 122060287959190) (lf 3195149)) (node (node (lf 14966579351) (lf 16644784218) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 811075) (lf 3391803))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (lf 58827026571307) (lf 1477224663142137864) (lf 132507057873069)) (node (node (lf 3422773267) (lf 1105937) (lf 3422773267) (lf 3422773267)) (lf 7583703081) (lf 6375989319) (lf 25502392380)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 94902964506261946789871642) (lf 122610379350219) (lf 3375385)) (node (node (lf 3422904355) (lf 17047683198) (lf 3422904355) (lf 3422904355)) (lf 4228325409) (lf 1892455) (lf 3490115))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 8560262142083443753096) (lf 69826572574767)) (node (node (lf 85771907383428) (lf 15435874311) (lf 85771907383428) (lf 85771907383428)) (lf 3691405331) (lf 101553901283135817486237712) (lf 141304358756543)) (node (node (lf 4093878293) (lf 128655075131446) (lf 4093878293) (lf 4093878293)) (lf 8389107771) (lf 6376087631) (lf 3211559)) (node (lf 95119098552483) (lf 13356277955) (lf 136904835915977) (lf 3457357))) (node (node (node (lf 385041) (lf 1089543) (lf 385041) (lf 385041)) (lf 15906218155) (lf 129207314800843) (lf 1657386792661942320)) (node (node (lf 118208171548823) (lf 12215001142) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947542) (lf 22817685572) (lf 3219847)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (lf 138551150084252) (lf 122610245099679) (lf 3211569)) (node (lf 100616656707747) (lf 918844288368394372) (lf 61030076801099) (lf 3359067)))) (node (node (node (node (lf 73733) (lf 3457383) (lf 73733) (lf 73733)) (lf 128104447402149) (lf 127007486173379) (lf 8389501035)) (node (node (lf 1187977) (lf 15436128358) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 14832738501) (lf 17249018041)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 466969) (lf 136903762043081) (lf 3326221)) (node (node (lf 2214846489) (lf 131956831289446) (lf 2214846489) (lf 2214846489)) (lf 140200551866551) (lf 6913024035) (lf 3277119))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 128107132035271) (lf 139104396091565)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 14027448519) (lf 17249050845)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 11584834533905444192282) (lf 122060556427466) (lf 3490073)) (node (lf 11476967587) (lf 1441185969646010416) (lf 1612345298024710182) (lf 3375433))) (node (node (node (lf 9887797121271134814212) (lf 3441021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 58829979639883) (lf 69826438324303)) (node (node (lf 30238650343447) (lf 16107233392) (lf 30238650343447) (lf 30238650343447)) (lf 3825623061) (lf 1080978823360118928) (lf 17114579134)) (node (node (lf 12684861595) (lf 139650191573046) (lf 12684861595) (lf 12684861595)) (lf 499757) (lf 8523604055) (lf 3408169)) (node (lf 94569275629700) (lf 1613893) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 9961593105864873607174) (lf 1187973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 1053962173398212802) (lf 141303419314385)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 22817570836) (lf 3326211)) (node (node (lf 6375596059) (lf 138551887888456) (lf 6375596059) (lf 6375596059)) (lf 4228341791) (lf 140202699579551) (lf 3391797)) (node (lf 127005875314855) (lf 1630279) (lf 13355938164705535475754) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x182a4ddc0f90a31 0x1c1442f49bd87b2 0x1fa4e0c6b3137f 0x215c39149c38e46) (w 0x2716003807f0dea 0xf724e3c1ed03de 0x104620889c988e6 0x1ad24e5c41b0a29)) (q (w 0x273e31289cd86c6 0x14fa4e8c3910d9d 0x275623b89d38af2 0x18e631d863900e5) (w 0x1c524ebc8690f11 0x276602f86f110aa 0x277606989db800e 0x1a4efc4790c21))) (q (q (w 0x1bcc06586f18de2 0x278e32385bc93c3 0x1c5e02f86f70e2d 0xa9c0e149e58e46) (w 0xa0c24b807293cf 0x18e24f4c60d0c26 0x152403949eb86de 0x1c0ea89d893db)) (q (w 0x27be38687de93b3 0xbaa4f8c6f5000d 0x1faa4f9c7030efe 0x38c17b49f593de) (w 0x27e6383881293ef 0x1b7a4fdc1490a81 0x207a4fec3a30afe 0x28063c789ff9086)))) (q (q (q (w 0x280e07380e5138d 0xd2a502c6e30db1 0x125c2a24a07848a 0x282e2ca86069413) (w 0x2092506c6e50db1 0x17f4507c85910d2 0x28462ca861f139a 0x284e2ca861f0bf9)) (q (w 0x28560fc85d90b95 0x285e2ca86170bfd 0x8fa50cc2550c25 0x165c0034a1b8512) (w 0x1a5250ec6f70dea 0x164c2d74a1f89ca 0x288e1f885b09443 0xba2512c8691031))) (q (q (w 0x1dba513c2cd06ba 0x28a63a4876f906a 0x28ae20d85d70b95 0x13ac2b3840b0a05) (w 0x1eee42887ba8acf 0x21b2516c41b0b95 0x28c63f78a2f90a6 0x102c28184bb0b75)) (q (w 0x1f1e38487c69467 0x28d6011802105d9 0x1d6251bc70d0f29 0x164c2d8475990a2) (w 0x28ee2ba851c9473 0x1e0a51ec86910cd 0x21743f04a3f93f2 0x1e12521c7c11483))))) (q (q (q (q (w 0x291e3f38a459016 0x210c3f24a4985da 0x293627d8a4b9026 0xce2527c7090fcd) (w 0x1df4386879506a6 0x1e1e38587868f2b 0x294638688670d9d 0x1b42529c5530a2d)) (q (w 0x1c0c40d4a558ab2 0x29662ba854094af 0x10da52dc9d70ef9 0x1d7410b4a5d8f82) (w 0x1ada52fc7890e1a 0x216a530c70310b6 0x11dc2a34a6390ba 0x21a44224a658ae6))) (q (q (w 0x1d8a533c6950efa 0xd5c35b47638e0e 0x8427184fa94d3 0x20ec33a4a6b804a) (w 0x1b42536c8670e1a 0x1df4537c70d10ce 0x29ce3128a2094e3 0x1c8c3a2c8570e89)) (q (w 0x1b3a391c07f0262 0xec253ac6d10976 0x21543a14a778332 0x1c344068a388e87) (w 0x21a43d24a7990ce 0x28bc3674a7b8f12 0x1cfe405873e94fb 0x203a53fc63f00e5)))) (q (q (q (w 0x21743bf480f90ba 0x12be25786cc8eff 0x16ea540c77f0f4d 0x27bc4334a8387fe) (w 0x1adc3848862950b 0x1c1440247098fce 0x24a543c7e30b22 0x6642638a89854e)) (q (w 0x145c28c8309060e 0x2a363bf87389517 0x171a547ca3d1001 0x15f436c4a918836) (w 0x2a562af86d09527 0x172254bc39f0691 0x193c2de4a9983fe 0x164c2df4a9b8b26))) (q (q (w 0x2a7e2c985ba953b 0x26fc3f14aa18c9e 0x2a963848a6a9547 0x29fa553c9bf0f01) (w 0x8c51c4a7f8c7a 0x20342d84aa9804a 0x1b3c555c8670e1a 0x1c143b0821a955b)) (q (w 0x2ac655386b6955f 0x28f44064ab385e2 0x1d864298760956b 0x1d9a55bc6630d99) (w 0x5241a747678e16 0x2aee1eb84269573 0x1ce438187e109fd 0x8400f81a50222)))))) (q (q (q (q (q (w 0x21744014abd804a 0x2a1c27f4abf8fc2 0x2af618f8abc950f 0x2a52560c35d0675) (w 0x1c043954ac386f2 0x8427f470180fe 0x12b4257472b804a 0x2b1631286b4895f)) (q (w 0x101c2dd4ac786ae 0x2032565c59b1593 0xadc10d4acd944a 0x2b4643487ea959f) (w 0x1fba569c9f50a05 0x28c428147ef90a6 0x101c2af8a9515ab 0x2b661c386d095af))) (q (q (w 0x2aca56dc3630d6d 0x22ac1b180230042 0x2b62559c8a70d2e 0x217c3594add8abe) (w 0x21d42918a8a95bf 0x2af444080db10f6 0x2a2e51e88589103 0x1a5c45583631549)) (q (w 0xc444448881112a 0x2a2c3594881861e 0x2acc44088a6954b 0x1c3443386d49103) (w 0x2af6406864f1567 0x1f9438388130b61 0x204e1c386ce8e0f 0xbd2570c28f0789)))) (q (q (q (w 0xffc2e74ae383c2 0x1f1642187c495cb 0xc22573c1f70611 0x174c2e44ae983fe) (w 0x2bb620d851895d7 0x171a577c68f1445 0x14b434a4af18832 0x1c3441288450bfa)) (q (w 0x27b2296c6b910b2 0x10f428e48258a96 0x10c088443d8a2e 0x127c1fd49ed8642) (w 0x2bd621185c695e7 0x8ba57bc2030b91 0x1b41b94af983fe 0x124c1fd437386ea))) (q (q (w 0x21543e5437587b2 0x2bee51f85ae8f97 0x4b4230845b13b5 0x8f4298852f0252) (w 0x1ffc41b4afd8472 0x199e03f86670e52 0x20de2d68a4b09ed 0x27044084aff87e2)) (q (w 0xfc4581c5ad1603 0x2c1e06882ea960b 0x2c264318a4f09f1 0x140a585c61f0d65) (w 0x1bcc3784b0d880e 0x1c0c42d89cc8de3 0x2c3e52685ac8de7 0x13e2588c3f10b59))))) (q (q (q (q (w 0x2c562718b1381a2 0x17a58bcb1111f9 0x176c2e347158e2a 0x2c6e30b8b109633) (w 0x245258ec1a50219 0xd4c1e04b1f8d2e 0x2c8e06682ea9643 0x2c960d083850789)) (q (w 0x181c2ff848708c5 0x2c9e16582f6890f 0x2ca61358265078d 0x9ac595c265077d) (w 0x27964f2807e84d7 0xfac4f84b2d8346 0x215c37a46f78dee 0x27c630b85ac8deb))) (q (q (w 0x29f43c64b2f8b2a 0x1a52599c2f51663 0x187c35a4b3585a6 0x1e244348736966f) (w 0x18841f985ac8f13 0x13a44ed4b398b2a 0xdec17b4b3b89ce 0x16b259fc0e3167b)) (q (w 0x19642de4b4187de 0x2d1626a86789687 0x21124dfc9bf1021 0x139450f84fb13de) (w 0x287e4df8b3693df 0x2d1e15b8b4511f9 0x138c27c8aa30d71 0x2d2e2af86cc9693)))) (q (q (q (w 0x19642dd4b4d8c92 0x2d4640685ae969f 0x1eba5a9c47d0a89 0x21cc1e0870b8e16) (w 0x2d560d283c08f5f 0x151a52ac38114a9 0x11f429f4b5788fa 0x2d6e2ca85ae96b3)) (q (w 0x173a5aec2050b95 0x138c27c4b5f840a 0x2d8e193830896c3 0x1df25b2c6490d99) (w 0xc9c57c4b6795a2 0x16225b4c0a3013e 0x2db626a8b6b8aaa 0x13da5b7c4e309ed))) (q (q (w 0xadc33a4b7187e2 0x2dd65b382ea96e7 0x162a5bbc0e30a0d 0x1c0c4018b79834a) (w 0x1f860688b610fc2 0x1fac38688010b15 0x38c0d285070fd7 0x2df615b821896f7)) (q (w 0xf7c5bfc1d31471 0x2b3e0e98ace9703 0x1542569cad316c1 0x1940308b838d2e) (w 0x13da5c3c915170b 0x101c1f8850313ea 0x7a447949f589c6 0x1fb442e88469713))))))) (q (q (q (q (q (q (w 0x1c3442286949717 0x1fcc40587908e1b 0x2e361a9833a908b 0x2e3e2c981ed0b79) (w 0x13da5c8c0f90241 0x288a5c9c871149e 0x2e560e982e9147e 0x21b45cbc8531039)) (q (w 0x1e36429878c9733 0xe1c56c82f510da 0x16f452b88469737 0x162252bc1e90d2a) (w 0x3441764b9d89aa 0x175c28f8454973f 0x2e86052809f0836 0x1b325d1c6150b59))) (q (q (w 0x20743828ba590da 0x2ea632786cc974f 0x1b9c5d5c5d10d19 0x28825d6c0a50146) (w 0xb2c1744baf83a6 0x191c2cd85ba9763 0x2ed62ec88f29767 0x4825dbc1d305d1)) (q (w 0x28404f80f90652 0x2eee53188029773 0x2efe2c58bbd8d6e 0x1ba43454bc186c6) (w 0x2f1654586cc9787 0x2a2c35b4bc78d66 0x2f2e31289109793 0x219c41dc8691075)))) (q (q (q (w 0xba25e6c67310cf 0x74c5e7c8650f0e 0x289442c4bd18d6e 0x2f561b18bc897a7) (w 0x1c0e381885b15b5 0x1c163828781176d 0xba242dc85f0d6d 0x18942d64ab19562)) (q (w 0x283e50785fe97af 0x2f6600b814916ad 0x20225edc6190d65 0x2a3c2c548099016) (w 0x13540d2859097bb 0x210c40f85ba97bf 0x2f8628187f1103f 0x1c9403f4be3880e))) (q (q (w 0xbdc50182f48e4b 0xe1c42282f697cb 0x2f9e071831916ee 0x2d6a5f4cad50d99) (w 0xe043674beb8c2e 0x1f9c52282ea97db 0x29165c485bc8fcf 0x140a420c8431081)) (q (w 0xde41824b8987fe 0x2fc60fc85c897df 0x29405186150d11 0x1b34517884897e7) (w 0x164c3278a2f8d2a 0x29162ef8a4497eb 0x196434586331219 0x1fc25fbc0a50146))))) (q (q (q (q (w 0xfc42184bf993fe 0xfc427f4bfb89aa 0x164c3128b1097fb 0x5c0608b569623) (w 0x1e4e3d8879297ff 0x300642f878d05ed 0x1f0a601c1550b15 0xc4460047c390a6)) (q (w 0xe1c600c2cb15b6 0x207e40f886e980b 0x204239dc8530e75 0x292c2d6481190a6) (w 0x3026379883c980f 0x270627b89c10fc5 0x214c3f14c0b87e2 0x302e3128c0a8fc7))) (q (q (w 0x1b62606c2b70cf1 0x4245b04c0f8dc2 0x10c452184f69823 0x13542038c1387e2) (w 0x305e1cf830c982b 0xba2383c70709ed 0xde436f4c19859a 0x1c9c41a87349837)) (q (w 0x1b6260ec07f01d2 0x1bbc36c4c1f8d7e 0x1a545c585029843 0x16ec56685ac9847) (w 0x30961ec847c959b 0x1c82613ca3f05d1 0x2e2c5bb472190aa 0x16544ce4b35966a)))) (q (q (q (w 0x65428e4b8b8b26 0x30ae47180929853 0x30b60e98c27175d 0x30be1d3857f0db9) (w 0x2532618c3111859 0x1c1a619c2cd0596 0x2dc261ac1d307e2 0xafc3464b7189ca)) (q (w 0x30e61d086da986f 0x1622544c03d1511 0x211c34a4c3b885a 0xfc42728836908f) (w 0x30f61bd82f4906f 0x310618b8c3f85a6 0x137257fc59315fd 0xd5c4b44c43893a))) (q (q (w 0x191c30c8672988b 0x1c41b84c4789aa 0x88c22b437180de 0x12fc3444223844a) (w 0x29f440e4c49884a 0x1ada2e0c5c1103b 0x29f642f88051806 0xeae1d6808d0755)) (q (w 0xcea1d6c2050619 0xc12601c2d30722 0x1c43214c4b83fe 0x1c8438746418c82) (w 0x57c4f4464380fe 0x20f24f4c34f068e 0x19d435a8c4d94c6 0x31462c985bc989f)))))) (q (q (q (q (q (w 0x313a40cc83b1031 0x15d436f483b8c4a 0x315612a834698a7 0x156462bc6590d99) (w 0x178c28f86ae98b3 0x12c292812098b7 0x317e0e0834698bb 0x772630c04b0231)) (q (w 0x57406b4c63837e 0x14943574c65817e 0xd441a34c678bc6 0x31ae129834698d3) (w 0x1fb237ac6f5000d 0x21142854c6d94c6 0xb2c071831505f2 0x13545e68b4a98df))) (q (q (w 0x31c630c86b4979b 0x140a639c68f0b59 0x31de2b48c7589d6 0x1c7602f87ff0e39) (w 0xe5c63cc5650da1 0xa6414b82f498f7 0xdae1b586b698fb 0x1fa63fc5530db9)) (q (w 0x9341a347218e42 0x18d431b80729903 0x32160c983489907 0x1e02413c85d104d) (w 0x18242a2478190a6 0x32260258122990f 0x27da415c8431055 0x11dc30549f7862a)))) (q (q (q (w 0x219e43386ce9917 0xdda646c4770a7d 0x5b42a88c8f80e2 0x69418f83c09923) (w 0x325613882c49927 0x30921bac02d06e9 0xa46324c258926 0x76601581d898cb)) (q (w 0x7720edc02b03b5 0xb41fe41dd8056 0xfde01683f687fb 0x82a1fdc02d07f5) (w 0xf4106420b807a 0x6a605081a8841b 0xb120efc02b03bd 0xa406c42c58146))) (q (q (w 0x41601d810481b3 0x40a104c03d0411 0xec08041038076 0x286e1308a1a8203) (w 0x132027c039009d 0x2840d5404d8072 0xb2605182c88357 0xb0a163c0a3058d)) (q (w 0xa406b42c38146 0x137e05284de81af 0x14226ec0a509b9 0xb41fc40518072) (w 0x109e01f842687f3 0x10a2212c03f0849 0x2942704429807e 0xb60168af289c3))))) (q (q (q (q (w 0x2aea579c5d916d1 0x148c5dc4abb807e 0x2ee60528c4296d3 0x318a621c0a31929) (w 0x7c0244c6384e6 0x135e04e84d68093 0x11a022c01f0089 0xdc2074047803e)) (q (w 0x103601b840c881f 0x7ca0f8c03503e1 0xcc07441f3806a 0x3b601980ec81d3) (w 0x3aa15cc09b0571 0xcac62e40eb8066 0x319e1958c6698bb 0x3122565c6471595))) (q (q (w 0xd44e34c49807e 0x280e0198a02938f 0x1a566c5931599 0x1bec00346f98df2) (w 0x1bf637e80068df7 0x17a003c6ff000d 0x1c6402f46ff8e36 0x17e38f805e8e33)) (q (w 0x1fa38dc72700fd 0x1cb405d407f8e52 0x1c7e3a681588177 0x562393c74f02b1) (w 0x1d440dd41598e96 0x1cb63aa81ba8e53 0xa6a0ddc7530375 0x1edc1ea429b8ee6)))) (q (q (q (w 0x1d363da83d48e97 0x123a1eac7b307a9 0x1f5c247474f8faa 0x1d464258694891f) (w 0x1a523a9c8490d29 0x213c34a4755909a 0xa6e421829a8d2b 0x1fca247c843091d)) (q (w 0x202c3fe47739016 0x1c9e40587268f67 0x1d023a5c80b0e95 0x1ec43ce47418f62) (w 0x1cb63d8872c8f3b 0x1ca23d8c8690fed 0x21743cb472990d2 0x1ed642e87f88f2f))) (q (q (w 0x56205dc85d0175 0x21740dd415990ba 0xf5642e83d48377 0x1d323dbc85d108d) (w 0x214c3a9474d90a6 0x1cbe42a872e8ea7 0x1daa3b4c8550ed1 0x215c3e6476b90ae)) (q (w 0x1c4e42887128f9b 0x1be2399c8510e65 0x20d43e846f990a2 0x1bee41a86fa8fa3) (w 0x1c6a37fc8350dfd 0x1ffc37e471b906a 0x1fe3ff807e8dfb 0x17a003c7a3000d)))))))) (q (q (q (q (q (q (q (w 0xec00d405f8f46 0x22e045801a8077 0x6a3d1c8750035 0xe400d402f805e) (w 0xf601e801a8073 0x6a01fc03f0035 0x22400d4087810e 0x1f5645b801a8113)) (q (w 0x6a3ebc8b90035 0x232400d47f391aa 0x1fe6460801a8fef 0x6a3fec8d90035) (w 0x233400d47ff917a 0x20d646d801a9017 0x6a421c8eb0035 0x239c00d484791c6))) (q (q (w 0x212e462801a9093 0x6a426c8d10035 0x3c049401b91be 0x460088092801f) (w 0x24a009c0130125 0xc4024409390f2 0x11601880448093 0x122023c031008d)) (q (w 0x25c0224049812e 0x11e04b8046808b 0x132027c027009d 0x9c028404d804e) (w 0x213e14e8c4280a3 0x1e8a428c02b18c5 0x21dc01747a3803a 0xe60138038805f)))) (q (q (q (w 0x1f5a3eac87d0fa9 0x21fc04947d790fe 0x1fce44d87f28127 0x1fe23fbc88f0fed) (w 0x227c3fe47f9910e 0x1ffe44187fe8ffb 0x20d2405c8931015 0x22c442148359142)) (q (w 0x211e45488469087 0x212a424c8ad1091 0x225c426484b9116 0x6e452801a909b) (w 0xefa429c1d11441 0x7a417a885594f6 0x215e169837b062e 0xf1a0ecc27303b1))) (q (q (w 0x184a42ec1a50646 0xf72434c60b04ee 0xc5c1df487588f2 0xc745db487986f6) (w 0x74c513487f859a 0x7660df81d89137 0x228630588690c89 0x22b601f803d0b9d)) (q (w 0x1ad245bc06f0295 0xd74312889b154e 0x22f6138860c9173 0x254a460c0fd060d) (w 0x2482462c92901c6 0x247a464c323062e 0x232646489370632 0x412028c09f00a1))))) (q (q (q (q (w 0x19ec30548cd832e 0x22c043858491a3 0x2366046858491ab 0x269a46dc3910da1) (w 0x16b246fc6250c3e 0x239e41a88e38b2a 0x16b2475cad91299 0x26b25dbcb8b0c3e)) (q (w 0x64c0a54c4391c6 0x325632385fc98c7 0x310c64bc61f1359 0x32661c086d09887) (w 0x40428c48eb91d6 0x2d0e2cd8b429937 0x146264ec4c70851 0x171a64fc03f0076))) (q (q (w 0x21a412b4ca18ba6 0x328e04884c50c26 0x1832652cc830c15 0x173a653c2551906) (w 0x187c4ab4ca98406 0x134c26789e49957 0x32be12a89e8995b 0x32c61bd8357077d)) (q (w 0x32ce26084c708a9 0x32d62be857f0025 0xbd265bc2470c1d 0x15544cd4cb985a6) (w 0x157c4c14cbb931e 0x21fa65dccbb0ab2 0x13ac283487f86a6 0x32fe3a289c2997b)))) (q (q (q (w 0x29c61c08a7110fd 0x2612660c7e30ff5 0xfcc27b4cc38b26 0x103c00387bc998b) (w 0x332601b84b1198f 0xb3434a878710fd 0xfc40658cc69997 0x164c01b84f716c2)) (q (w 0x21aa663c5990b2e 0x333e46d8ccd8f6e 0x1c92668c6971291 0x16646644cd38e66) (w 0x188c4294cd58b26 0x336637c874699af 0x1eda66dc6971319 0xadc42b4cdd859a))) (q (q (w 0x3c00887f290af 0x163a482c9050026 0x257a66fc09d0132 0x4b44ed4ce186f6) (w 0x1be43b6824099c7 0xe541c989e499cb 0x33a630e871699cf 0x28ba675c86b0d99)) (q (w 0xbda517c59b0cb2 0xc741df4ced8722 0xc5c17a4cef856e 0x2bf419c4cf185a6) (w 0x13da679c7990ff6 0x13544bc4cf5957e 0xadc33b4cf7934e 0x33ee0e782e899f3)))))) (q (q (q (q (q (w 0x3e4183435986b2 0x33fe15b83be99fb 0x34064a38cef135d 0x1622268c4d10b11) (w 0x7944e24d038996 0x3e428b4d0583ce 0x34263238b729a0f 0x21e449a832912bd)) (q (w 0x235c4f24d0b90ba 0x19243394d0d920e 0x15645384d0f89aa 0x20ca689c9991a23) (w 0x1be2419c63100be 0x1a5c4a344f389e6 0x2e744974d159292 0x139c27486f09a2f))) (q (q (w 0x346e3c0887e9a33 0x29245894d1d90da 0x296c43f4a4981a2 0x347e3a0882294b7) (w 0x1564690c697132d 0x344e6898d1d1932 0xbb434784f50b61 0xd6616683589a47)) (q (w 0x26da689cd131a29 0x344c4dc8d158d2e 0x34963ce88729a27 0x1c8a693c4c51849) (w 0x74c2da47238526 0x189c26986729a53 0x34b602184369a57 0xcf4697c0ab0261)))) (q (q (q (w 0x34c63a2876b0482 0x34ce009800f0079 0x2ac0988289197d 0xcec19c82eb077e) (w 0x1e04166838106a6 0x1c2c435879710da 0x34c1754cbf90e6 0x34de166835b1a6b)) (q (w 0x1d4a69cc1a30b15 0x6841e04d3b89c6 0x138c2834d3d86a6 0x3506125860c9a7f) (w 0x3446498a8105d5 0x139c2d087529a87 0x351e269858c9a8b 0x261a6a4c1e11685))) (q (q (w 0x28a41204d4b8b2a 0xfc42da4d4d8262 0x23bc5b489009a9f 0x35141204b6991ee) (w 0x1d1c3a486f90ede 0x32c09888e11aa3 0x306417582af035e 0x34f41df833b0672)) (q (w 0x21ac3cb838106a6 0xb3451a88730e16 0x21b43c083591a6e 0x354e2578588946b) (w 0x35562958a351931 0x1e5c19d87230671 0x31f466980ea9aaf 0x355c3c54cd385ee))))) (q (q (q (q (w 0x32c470891319a6 0x355e1668d3705d6 0xbdc66980b10675 0x355c3be89d7146e) (w 0x355e16688e11226 0x356634b81d3128d 0x120425e843d09b9 0x256c38a854701f2)) (q (w 0x262c6ab868b0e42 0x26bc45388e11262 0x26415582b70566 0xefc092814f0526) (w 0x1e9c19d83390782 0x30643be877f146e 0x158c2b285531ab2 0x28d43678d550abe))) (q (q (w 0x350c2958697128e 0x10f6166838106a6 0x494319863d16ad 0xcec68084210846) (w 0x3e451b87a70a3a 0x256c3be877f1342 0x30b4498898b1aae 0x350c21e861510fe)) (q (w 0xb341c083530d9e 0x15942a9852b146a 0x251c6aa855f0ac6 0xf9c27b443d8d2e) (w 0xfcc27f43e789ce 0x85231ec7210e2a 0x13da5abc28f052e 0x26a2577c3f115de)))) (q (q (q (w 0x26c10d4d018b2a 0x108c6994d55812e 0x14845764d59840a 0x10f618e843c95db) (w 0x251a576c0f915d9 0xcea21ec697087a 0x1c345a84d5b8262 0x35763f38b6096a3)) (q (w 0x350a6afc4e3131d 0x10f468a4d6186a6 0x36c529443d9a26 0x1e2c43582f70da2) (w 0x294c07c895c94a7 0x26342a985230a2e 0x1dfc51e8a950da2 0xe0443f8d138efa))) (q (q (w 0xc744a482cd136a 0x70412b4d159292 0x1be41f387149ac7 0x2bba1f3c7210e4a) (w 0x1e14527878313f2 0x2ea62af8ba89acb 0x359e27384e90de9 0xe046b04d699626)) (q (w 0x26e468a89330642 0x10f6166843d1292 0x287268ac55f1a7d 0x106c2e74a1d8b32) (w 0x35b62c98a229ad7 0x10ca6b7c5d31521 0x158c6a94d7187e2 0x22ec6b9c3e71aa7))))))) (q (q (q (q (q (q (w 0x23fc6b94d7591da 0x1e0444d4d73919e 0x359a44dca6910be 0x2b5455b4d77839a) (w 0x12e42814ad58ade 0x14942eb86ae8973 0x35ee4ff87509af3 0x35f627480cb09f1)) (q (w 0xbbc27c81c71acd 0x1d146be813101a6 0x1cac47089131386 0x1e043f182cd06ba) (w 0xbaa6bfca6910be 0x34be1668d371a5e 0x15944a3852b1afd 0x230c37c4d7f8ac6))) (q (q (w 0x294c28b8d4501f2 0x35cc3b785230482 0x3443a387491aea 0xd641758d2f038e) (w 0x14ac1668c191a6e 0x1b3c1498a950f02 0x35f436885650aa6 0x148c6834d738fc6)) (q (w 0x360606982ee9aeb 0x359a6b9c31d1ae5 0x34c17784f9035e 0x1c6c4e187490262) (w 0x35f46b988f1117e 0x1f8c531852b0e56 0x218c404885f0f02 0x28dc19c82930676)))) (q (q (q (w 0x1594367835d059a 0x216451e86d10ac6 0x1b441498d7f14d2 0x28f419d83390d9e) (w 0xd745348859146e 0x1d0c38a4d73859a 0x4c406582ee9aff 0x17e41208059039e)) (q (w 0x28dc19d83390372 0x217c42c87810ea6 0xe046b94059859a 0xc7444d41b9887a) (w 0x6e46c1c94b1ae7 0x2c428341b9887a 0x3e408f4d8589de 0x3626266858e9b0f))) (q (q (w 0x141a6c5c6591341 0x162a277c0a909de 0x211a6c6c8631012 0x443fc4d8f8022) (w 0x5ec05881309b23 0x17c45980069b27 0x1b42459c4650fa6 0x365e5348d959516)) (q (w 0x21945344d998ab2 0x226c21e4d9b8f0e 0x24fc1c08d989b3b 0x6e421e8d9d1b3f) (w 0x6e421e8d9f063a 0x2d520dcc43d1b06 0x124426e443d86ae 0x360e5318a6896ab))))) (q (q (q (q (w 0x33b26cec62f0d69 0x18bc4294ced85a6 0x34bc5238d7c9b3f 0x23844e187450262) (w 0xc741df833b055e 0x159429582cd06a6 0x36863d487990ac6 0xf6c261860d08f9)) (q (w 0x151c28e86c30a92 0x8cc09280f90a82 0xcec4da89311316 0x1e646d0835b0672) (w 0x346c2af8553059a 0x346e0dc83811226 0x32626d0c2330c19 0x358268dc9471a36))) (q (q (w 0xc841c08d61859a 0xb341ad8b229b47 0x346c6d189469647 0x27441a98d569a37) (w 0x14ac4ad83910626 0x355e2af85630aca 0xc844ad83911ac1 0x346c64c89471aae)) (q (w 0x355e2ac89969a37 0x1c8a68dcd1b1932 0xcec19c80cb02fe 0xc12391c2cd05d6) (w 0x11643054da58402 0x36a60c985449b4f 0x14c2286c40f0a19 0xd4c6494dab8252)))) (q (q (q (w 0x28d26d7c3811b5b 0x28d668d89470a56 0x251c51a8d5714e1 0x346e0698b60946b) (w 0x28d64a3831d1469 0x6e451a86b10dd1 0x355e6d4853e946b 0x36a61eb843907ed)) (q (w 0x19d26d8cd751319 0x157c6d84db38c52 0x318c2a24db18aa6 0x33be1a98cee9b6b) (w 0x147c4e54db78702 0x182c361853e9b73 0x1e5c69b87229b77 0x148c4ac8a530efe))) (q (q (w 0x29d42a989891aea 0xc743688a950d9e 0x243c497838106a6 0x36f629582cd11ba) (w 0x2ac0a881c71a99 0xbac60c833b0672 0x1e9c3c0879706b2 0xefc32b86490f52)) (q (w 0xd4c18e82b70d9e 0x36f464c85650702 0x34ba6dec52b059a 0xabc05581c71aa2) (w 0x306419d833906b2 0xc7469e83bf05d6 0x2374451838106a6 0x1c2c6db8781059a)))))) (q (q (q (q (q (w 0x21b443588730f2e 0xabe2958da31b7a 0x270a688cd111329 0x192446989031a62) (w 0x71c0bf85590cae 0x1b443678a7502a2 0xbac60c83590676 0x1e943c08797147a)) (q (w 0xadc1df87a90f4e 0x34441c08353063a 0xabe16686e7055e 0x140a688c5d71521) (w 0x34c61ff8d2f89c6 0x1c8a6a8c0db1a7d 0x32fc4e88a530f2e 0x36c42918d3712ba))) (q (q (w 0x158c2af898d1a26 0x24cc53885590aca 0xe041a9831d1ac2 0x6e415788e5122e) (w 0x28d46688a35059a 0x27460b181a8855f 0x1efa65fc31f1ac1 0x2746564cd195a2)) (q (w 0x29a45dd85889a27 0x8401182ee9ac3 0x36c627685029b47 0x198c202881f156d) (w 0x2194385843c903f 0x2a9e55382ea9b7b 0x23b447a8d7511fd 0x366c1908b069b7f)))) (q (q (q (w 0x4c40e38d809b37 0x1d2402c84e91ace 0x1fc38d89c30ee2 0xcec42f87811b46) (w 0x216451b83390526 0x35d44614059859a 0xd445d88cf05fa 0xb346cd41c78066)) (q (w 0x21e46df4d9b86ba 0x154c0e380590136 0x2a5453a86cf02fe 0x28f4385833b0da2) (w 0x2164432878d146e 0x36646cd8a6910be 0xd7451a82cd0702 0x135449d4059855e))) (q (q (w 0x28d6531878a838f 0x15440a68d7d0261 0x4942a08547092a 0x154c4e18745127e) (w 0x29d4367817f0526 0x366419d83390da2 0x1f8c51b8a3d0702 0x22fc534885f10b2)) (q (w 0x1ac41ae805911e2 0x47a02cc2cd055e 0x164c4d242af818a 0x368e05480ea9b37) (w 0x1be26dfc059136d 0x139427b45a18b42 0x16240bc85909b83 0x334666884309b87))))) (q (q (q (q (w 0x257a6e2c7130e31 0x342c1df81e117de 0x1d8c3d3821510f2 0x74c43f87830efe) (w 0x26cc15b831d06a6 0x26e46df894b0dce 0x29a20dcc0590372 0x226c4a54bef9b1a)) (q (w 0x36365dd858c9a17 0x252c0dc831d1a15 0x124c1fb41b980b2 0x7942de4d0b87b2) (w 0x6941e241e58b3e 0x189c33c4dbf8646 0x37265dd86b29b8f 0x1fbc3f18c111a7d))) (q (q (w 0x18ae31586b49823 0x84e1e082130785 0x33fa6cbc3811b2d 0x17b42e34cff86a6) (w 0xfcc3138d289b97 0x27864f087149b9b 0x3606166835b1b01 0x1eda3eec05f0fb9)) (q (w 0x1c3c0234dcf8b36 0xcc2844dd18e42 0x16543864dd3806e 0x35560e98d549bab) (w 0x1b3a6ebc3f1165d 0x19da6ecc3930cae 0x1d426edc09d0136 0x19bc10a4ddd93f2)))) (q (q (q (w 0x21b42ca87529bbf 0x378e55a8b649bc3 0x193c4ce4de5965e 0x13ea6f3c6cd16ca) (w 0xc845cf4de9948e 0x2fae0e98bea9bd7 0x37b61ed84c30849 0x2faa6f7c5951729)) (q (w 0x2c1a6f8c78313f2 0xac41df4b07863e 0x37d652787549be7 0x14ba6fbc79d10c9) (w 0x1c9a6fcc8590f62 0x294442c47278252 0x19542018be894a3 0x6bc131824097d3))) (q (q (w 0x37f627285309bf7 0x37fe00880130075 0x114a4f1c59b13c5 0xf944ed4e018096) (w 0x16bc2d8862d0c5e 0x3340638691059e 0x1e0440882f105d2 0xbaa1f2c363063e)) (q (w 0x8b2701c0c705a2 0xbe2702c1ff064e 0x270a703c2f7052a 0x402704c4b7030a) (w 0x15f436f4e0b831e 0xbac52384f89c1b 0x19d2707c35d148f 0xa541468a9b1032))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a708c64f0c4a 0x164c3128673085a 0x1c5c704442d8c9e 0x10b43128c089c27) (w 0x2a963128aa4885b 0x12dc1e5855f0819 0x376c38087bd1606 0x38440c285930c4a)) (q (w 0x12dc21680370d9e 0x6163278aa50d9a 0x612216c0371c25 0x19d20c2c6251812) (w 0x298c41f86b50766 0x6142dd881b172e 0x164c3278aa50d9e 0xb3c3db41858c4a))) (q (q (w 0xda46ce4aa58b32 0x27660e689d886d3 0x30262cc82cf0ea5 0x151c0b6849500e5) (w 0x37742d64d9d8a82 0x384e1cf83469c23 0x16bc70ac69105d1 0x2faa70bc8110f02)) (q (w 0x20f270cc5951bba 0x38765b98e1b901e 0x387e2ca86490b5a 0xd8c18e81d31c2d) (w 0xa440d8823e9c43 0x38961ab88569c47 0x389e16583631859 0x38a61a48275069d)))) (q (q (q (w 0x27ce17b89f30f15 0x16b2715c7b70f15 0x10a2716c85f1022 0x13945894e2f87ae) (w 0xdec71582f69c63 0x102420589c49c67 0x38de2ee84569c6b 0x2fe62848bf90b7d)) (q (w 0x23aa5adc1d516b5 0x6340d44e398abe 0x38f60c586dc9c77 0x2dea71fc1910751) (w 0x1c3442c4e4189c6 0x3916312801a9c87 0x391e1f983eb13b5 0x20245bc4e4981a6))) (q (q (w 0x2afc2c54e4b90c6 0x47c0c481a89c9b 0x1ea41df4e4f8246 0x39460e982b71c2e) (w 0x138c0688b7516ed 0x21e615b887896eb 0x276a382c7050f51 0x1ffa729c5970b32)) (q (w 0x9c6c34e55863e 0xadc10a4d878052 0xbb43478de89caf 0x37a60e983f11446) (w 0x8b4118829f0589 0x396603480270056 0x35960e98d6505d9 0x396e2cb85990de1))))) (q (q (q (q (w 0x48c08f80f70351 0x39760338029004e 0x397e06d819d0231 0x19c01480271c9d) (w 0x38ec71e81a89cc3 0x1edc2d284f69c7b 0x398e53186b31482 0x1832732c38705e9)) (q (w 0xd5c35a4e6784a6 0xaac26586789cd3 0x2fa62b78be89cd7 0x39b61588c7d0ce9) (w 0x2d82737c5210a2d 0x54c5b04e7182ae 0x2dba738ce710782 0x5541df4e738912))) (q (q (w 0xe5463c4155878a 0x34f61bf8d3c98f3 0x295e323859b14ad 0x141a707c0d11c1d) (w 0x13947074e7581ce 0x39de2e6889e9c1f 0x118a73cc7bb081d 0x1d4c6794e7b879a)) (q (w 0x39fe2c98c229cfb 0x15a43c8877316ed 0xde409283489d03 0x3a0e2ac86d10a62) (w 0x3a161cb80df05ed 0x3a1e1a382a304b1 0xe5c17b81830da1 0x3a2632f8720872f)))) (q (q (q (w 0xbe2745c2090b9d 0x3592087c10f0f12 0x1f9c58a478981a2 0x217c56d47e781a2) (w 0xbac746c7811acb 0x3a461b180d11d1f 0x2c00486971092 0x222c1658311001a)) (q (w 0x3a562aa8b769d27 0x2c0048e93108d 0x1bd47044e93801a 0x3a5e1f586f89c13) (w 0x47c09181890209 0x62601480270012 0x1fda74cc5530db1 0x6541bd8e9b8692))) (q (q (w 0x36c082818f05ee 0xc44006800b0012 0x3a7644585010596 0x2c86188837b1641) (w 0x140a74fc19d0235 0x34d2201c56f0806 0x39c17b456f86c2 0x34d61658311070a)) (q (w 0xefa750c2590699 0x15a45cd4ea386c6 0x3a9e1088ea29d4b 0x1e3438582e905ea) (w 0xc4443688730f02 0x3aa61b183870596 0xd3a382c3630e09 0x1e9a755c2530742)))))) (q (q (q (q (q (w 0x1a5c4234ead8e06 0x3abe006800b0012 0x112758c4b70b75 0x94c1a74eb39b8a) (w 0xb2c1888e329d6b 0x3ade37083769c67 0x2f443fc4eb98692 0x3974424832b06c6)) (q (w 0xc4445485230d2e 0x34005888b0596 0x397674988830012 0x3a6a75dc5d50b91) (w 0x241e08b2106a2 0x222c188800d0016 0xddc37088469d37 0x3400580090692))) (q (q (w 0x212275ec06900ce 0x276a75fc69714d2 0xce41f683e304c6 0x39c45b78c19036a) (w 0x1e043a98a370e16 0x217c42c88650fc6 0x21f443b801d14d2 0x21220dac4e306a6)) (q (w 0x3940da82638d2e 0x2c0048cb905ee 0xdec1658311001a 0x22a429288931116) (w 0x3a4c4418e5d112e 0x1e2c5318ebe836b 0x2c00488a9036a 0x3a7c59041b5801a)))) (q (q (q (w 0x2124600870501b6 0x22a419587f91d5e 0x2c00481b50312 0xc440148027001a) (w 0x397474988830596 0x3a6a0c4c88b06f6 0x6740d4818b030e 0x2c0048846836b)) (q (w 0x7f42e643e3801a 0x1cb41af824287db 0xd7c59582e88e0b 0x33ee1af8cfa9657) (w 0xbdc06d81b50235 0xc440338029004e 0x222c74988830596 0x61c75c8e3c836b))) (q (q (w 0x1a403381a90316 0x3a7475b86dc9c7b 0x19c08288cd032a 0x2472e889700d2) (w 0x1a9408c4e9d87c6 0x9c74e8e9f8236 0x38f474988830052 0x2c0c487f707c6)) (q (w 0x1b6a74ec009001a 0x41408d81190d56 0x3a4c4418029004e 0x1fdc1f18e3d1cba) (w 0x24006800b0312 0x63c75e86dc9d5f 0x6243fb8e5d119a 0x3abc004800d0016))))) (q (q (q (q (w 0x220c01480271d3e 0x1fdc1f18e3d1d26 0x24006800b0312 0x3abe26a86769d3f) (w 0x2c3473b4eb7856e 0x82436c8553098e 0xcac35586ad1126 0x41408d81190a4a)) (q (w 0x138c1d083a30126 0x3a743c887731d3e 0x6243fb83e31c7a 0x9c006800b0012) (w 0x225c74988830052 0x193c2e040939cba 0x1ff400d840703d2 0xcb435685cd0d1a))) (q (q (w 0x340058009041e 0x22c41c38e5d112e 0xf8a0c4c88b0126 0x13740c488870656) (w 0x34035842b084a 0x1ae72e8e931106 0x2c0048525108d 0x6267498883001a)) (q (w 0x1aac0c4806b1125 0xa84153806b87c6 0xec408d81190122 0x9c00481a9020a) (w 0x3a4c44180670052 0x1aa0c4ce5d0126 0x65408d8119011e 0x3a4c44180270052)))) (q (q (q (w 0x2b72035c1890316 0xcac42343e3947a 0x2403582c30b83 0x234034800d0016) (w 0x9c01481950232 0x6240c58e931106 0x1ac2e0820880d7 0x2340ca818b0232)) (q (w 0x3400580090312 0x3a4c4418029004e 0x6264368adc80d7 0x78417a85c18f1a) (w 0x222c1c382cb0622 0x397444b80931162 0x227c1ff85cc9c7b 0x1e443b98b0d0a06))) (q (q (w 0x3a763f18b6e9cef 0x172444f4e9f90da 0x138c73b82f503d2 0xcac35688930ff2) (w 0x3400580090a4a 0x3a4c44182cb0622 0x22c42af888b070e 0x38f472e88970126)) (q (w 0x340058009108e 0x24c56e88b0913f 0x38f64458e5d112e 0x38f4439870b1d35) (w 0x4640ce81a9030e 0xa401382f701b6 0x1ac1c3831100ce 0x220c44f80931162))))))) (q (q (q (q (q (q (w 0x1ae44582cb1d26 0x4644e1819d15c1 0x1b4c06d80e70e2e 0x34fc20184d11656) (w 0x20243d4886d1ce2 0x1e34520877f0ee6 0x138c035878b0f22 0x227c45485251126)) (q (w 0x21dc0148027003a 0x220c165831110fa 0x157c44583871d26 0x397444b80931162) (w 0x22c42e0888a80d7 0x100e72e88970126 0x38f4439870b0369 0x22c41c3806b0806))) (q (q (w 0x13e2035c88b0126 0x38c69f409389ca 0x164425684d6836b 0xb5c27487b68807) (w 0x222e14583be8b83 0x227e0d981ad05d1 0xc32445c2951115 0x7841864ae18416)) (q (w 0x397653187a69c7b 0xd8c6274e778d6a 0xa9c1054c4f856e 0x3a6e1cf86de9d27) (w 0x147275cc2a10589 0x5e43684ebd8606 0x15e436f417782ee 0x3afe271850882f3)))) (q (q (q (w 0x9c01585d91c09 0x31fc69f4e0580d6 0x3407c8e5498ff 0xc3c183800b0012) (w 0x1b9472c4ec180d6 0x36c760889718fe 0x31fe187806b060e 0x3434b8adb1091)) (q (w 0x3966454800b0012 0xc0c08c818b0351 0x138c2038bf89d83 0x36c07c81e1112e) (w 0x164c0358307060a 0x8b42ef8eb89d87 0x1a4013802b044e 0x3e468a88968057))) (q (q (w 0xc3c035830701b6 0x221c760802a80d3 0x19c0148027063a 0x361a015c30f00d6) (w 0x3472a40678a46 0x1aa6c3c00b0012 0x3b0c449406780ce 0x31fc70285e30ffa)) (q (w 0x1a418e88b1110e 0xc3c006800b0012 0x1fbc4548d870056 0x141a015ce5910be) (w 0xc1a034c4eb0aaa 0xe2c4f248a986f2 0x361e1cf86da98ff 0x220a454c0db1151))))) (q (q (q (q (w 0x2c5468a858b1cbe 0x9e01480270abe 0xa674886931625 0x9c42680670ffe) (w 0x218c3f187ef1012 0x340158adb10be 0x34131800b0012 0x223a013c00b0012)) (q (w 0x1ac1bc839f197e 0x98e0148262911f 0x36c08687391482 0x3440d2888f060e) (w 0x24006806b0056 0x223e01388b10016 0x1fdc702c6e51b0d 0x217c5628a69114a))) (q (q (w 0x21241b18b6f0fc6 0x225c44983f10d2e 0x220c0338e610a4a 0x1ac01388b1111e) (w 0x9e0058009001a 0x141a033c56f0e29 0x1a0c118488f8ad2 0x225e15583be9127)) (q (w 0x2c0048027108d 0xb3c3784027801a 0x21de43b801d05a2 0x288a452c6590d9d) (w 0x22c60e98de90d22 0x3452447c4eb111d 0x61400d4ac58fde 0xfac43b87149bd3)))) (q (q (q (w 0xd4c1668c2c90ef 0x38f671e85bc9cab 0x147272cc329108d 0x15dc28b4e5f884e) (w 0x13ac2aa85029cc3 0xbc2761c4071d83 0x211a762c35f03aa 0x240358027064e)) (q (w 0x221c763c00d0016 0x21de1f98876910f 0x34004800b04c5 0x9c083820f0662) (w 0x22c2131c02b110e 0x16c2526c3f1149a 0xbc4348836110ee 0x1fa44fc878705da))) (q (q (w 0x221c0e982630fca 0x344015887d003a 0x1fe4159885c803b 0x3b143bf87a71d8e) (w 0x2c004801d06be 0x76068802b001a 0x40a015c5d51531 0xde46494263831e)) (q (w 0x21f637186da90ef 0x9c00e8e591105 0x1ac006800b0012 0x2e0688a4c8013) (w 0xb3c176400d89c6 0x305c3fb401d839a 0xec16582cd1096 0x276a013c009007a)))))) (q (q (q (q (q (w 0x7460e8806b8392 0x220e0f38b570b79 0x270c10a82690e2d 0x214c03548879a0a) (w 0x12dc283406b9442 0x220c44348538a12 0x1ae2c981d100d6 0x220e1f983eb13b1)) (q (w 0x1b4a443c55f0b11 0x1ff24ecc5710716 0x1c1a5abc64f115a 0x245ab4e598b2a) (w 0x9ce139825696af 0x1b32763c15f0295 0xc4c7134ec98ad2 0x5b40b0834a9c4f))) (q (q (w 0x35a438880489d97 0x3440d2801d0222 0x3b3e45a887b1d9b 0x18e24f5c00913d5) (w 0x2403946398012 0x2096004882480e7 0x320a53fc00914fd 0x244f44c838012)) (q (w 0x22b600488ac93d3 0x327a01fc009007d 0x2401e4c9f8012 0x22e004808a807b) (w 0x21a01dc0090075 0x2465240878012 0x235600488d4994b 0x32ba044c0090111)))) (q (q (q (w 0x246534caf8012 0x34ce0048d32994f 0x37fa6acc0091ab1 0x246ce4dff8012) (w 0x36761e58db08013 0x221a6d8c2b513c9 0xc4417a4ed189a6 0x39fa76ac2cb1da7)) (q (w 0x3c3ff4e7f8596 0x1ffe47780110026 0x1f4623287d10e91 0x34c69c8abf16c1) (w 0x3b662d38e149daf 0x16d276dc415007d 0x25722dac0250046 0x212a76ec96f187a))) (q (q (w 0x23dc008800f0026 0x2d063168b409dbf 0x1754770c1fd0b91 0x1e0470a85b09dc7) (w 0xb643db4e159022 0x1d2437c8a1d025e 0xa6438d87251386 0x12d40be80ab02a2)) (q (w 0x1ed42978dfd0da2 0x13c627884f29dcb 0x13ce251816d00e5 0x276a773c7b310e1) (w 0x279c4f44ee985a2 0x1c0441c49e78502 0x3bae12a86109073 0x3a4e1848e93060d))))) (q (q (q (q (w 0x21fa776c6170bf9 0x41257dc1d315f6 0x3bbe0918121017a 0x3bc6050809f0102) (w 0x1a2a779c1050235 0x3bd605280a30c2a 0x16b2522c81d1489 0x13541f886731c36)) (q (w 0x20f45318bda9def 0x5242a24ef9988e 0x3bf672e83c09df7 0x3bfe4fc8861139d) (w 0x27025f1c4e317c5 0x189458149c18c32 0x3c0e3ed84d69e03 0x16ba3eec7dd09ad))) (q (q (w 0x5241a64f058c3e 0x3c2613483be9e0f 0x2d12785c0c10a81 0x11e429f43bb8776) (w 0x12b425d86729e1b 0x3c3e1b283be895b 0x141a25cc4bb0971 0x217a070c0e10ae2)) (q (w 0x3c4e4e68f119c42 0x2eae05280a31755 0x21ec6d8c2b11b61 0x35a78ac8b5012a) (w 0x1840918121017a 0x1fb2030c0a1013e 0x15c44e14f178de6 0x1b440c085069e33)))) (q (q (q (w 0x3c6e16582ea8303 0x171a78eca63139d 0x140c48483ff0bb2 0x3c7e2af8ad1161a) (w 0xfc478f87df09ed 0xcac778852511fa 0x622778c90109c6 0x23bc5bb81898fde)) (q (w 0x24042af84e31de2 0xb2c7424ef191ee 0xf1426984cf1e2a 0x20243858d390b1e) (w 0x21b443888730f1a 0xc640d2838715b2 0x1f8c1078ece9d0b 0x402767c7810e76))) (q (q (w 0x10c41ff851d1e16 0x1f0c76784d507e2 0xc640838b850102 0xd846564ecf91ee) (w 0xf1413382b10b22 0x3b3c3d488050782 0x154c2b28559120a 0x2140d283191d0a)) (q (w 0x254041808110f6 0x3bc447b8387116a 0xcac2918060995b 0x24547788cad11de) (w 0xcac5cf88ee995b 0x784115822f038a 0x27c18882cb1daa 0x3a163c687810146)))))))) (q (q (q (q (q (q (q (w 0x2b62767c3db084d 0x6f40ee4ef18ab2 0x18c34f8231045e 0x2b7a785c0a3013e) (w 0x185448c83871d0a 0x177c34686890dce 0x28c6568911122a 0x273256fc8f7014a)) (q (w 0x74c1658363179e 0x23cc30a8bcf862e 0x32b648c88f715be 0x246456f8bcf11e5) (w 0x219c5b94bcf91ee 0x291448448678c92 0x37c3924a458ba2 0x100409086f911de))) (q (q (w 0x16fc16a82d701b6 0x1e345cb8e6505f6 0x28404f809510f6 0x1452050c387116a) (w 0x24042a9853f1d9e 0x3bc456e8ad9120a 0x198c33280a110da 0x23f42c981e9148a)) (q (w 0x174435485dd1212 0x1a2c37486a7170a 0x2f3c31289110d12 0x2040428919195a) (w 0x1b2405280a30106 0x2b7c4798317070e 0x2fda040cb1f11ee 0x28632789110dce)))) (q (q (q (w 0x37e43687ef1a7d 0x164c0f4881d0b79 0x18a438a42fb870e 0x24442e88bf28dcf) (w 0x2b6c48c481d8c4a 0xc7c01448b58d2e 0x28f45a58b690053 0x246442f88590fc6)) (q (w 0x70a522c697116a 0xbcc5224adf83be 0x1b42522c9150102 0x2f3e2b28b858716) (w 0xae25f9c5631b11 0xd9438b426784ce 0x32b6245859097ef 0x11526c4c38b1529))) (q (q (w 0x14942ee8e371c5e 0x193c48889f511fa 0x29404f80850b6e 0x24542af8501148a) (w 0x138c78b85029c5f 0x18541ff8e858abe 0x2eb434485c71232 0x2eb605280a30ba2)) (q (w 0x23f478ac5d70b8d 0x20747428c0b07fe 0x24442718b1f1232 0x24547178909175a) (w 0x22d653188b4975b 0x2462717c1031d25 0x157c3f04e858d2e 0x2eb65d688ef1e2f))))) (q (q (q (q (w 0x86c69685ab1689 0x201c3b087c31082 0xadc26a858f100a 0x3c7e0218323034a) (w 0x22d648a88b50f81 0x2444790c5d10b8d 0x34b421984d507fe 0x23f402183f1116a)) (q (w 0x2eb45b489011a22 0x10ce04082f3122a 0x1854345869b0d11 0x164c05280a3160a) (w 0x28448c864f1222 0x245452284331212 0x11541eb83fa8143 0x23f428f85dd1c6e))) (q (q (w 0x242432789110142 0x29404f80650866 0x2eb44808915148a 0x3c2c34640a191e6) (w 0x242432789110bbe 0x291448a80a115e6 0x20605280a30102 0x1b4a050cc7309ed)) (q (w 0xb2c4fb44339732 0x27de52f82f8916b 0xa56367829518a1 0x78448a85d70b91) (w 0x106c2848900948b 0x204458d4a5f87fe 0x165430b8673107e 0x2ed448a4b1b89aa)))) (q (q (q (w 0x17243e184350086 0x13540f085cf07fe 0x23ca5b4ca4511fa 0x7842e485d9168e) (w 0x207640e8e84968f 0x2da441f8a45168e 0x20e43344a459222 0x20e652289148cd3)) (q (w 0x172441c85d11229 0x1b945d5483983c2 0x20448e8915148b 0x9bc14c842c968f) (w 0x19e433b815707de 0x34b421a885d1b7e 0x1f1c3d5883f0222 0x1d943b187610e7e))) (q (q (w 0x10c15b8f1f0432 0x135404a887b0646 0x52452c4095834a 0x358c21287d708f6) (w 0x17242e383db03f2 0x214032860d0c16 0x3c02041c08300c6 0x8662ca808587e2)) (q (w 0x24643228083121a 0x25447985d9163e 0x10ac5a38911122a 0x20448e806300ca) (w 0xbe2031c839170e 0x138c52440658596 0x205c3b38e568107 0x74c04186910b5e)))))) (q (q (q (q (q (w 0x240440e88390642 0x245452289111742 0x20448e806311fa 0xbe44228a5e8107) (w 0x23dc18c80e30596 0x138c04188f315e6 0x2e842eb89010b8e 0x18c47e8839122a)) (q (w 0x20e31280a080c7 0x23ca04ac5e308ad 0x24541f7c5e303a6 0x29cc052809f08ae) (w 0x2c1447e85ad07be 0x18c48486250b26 0x23ca3d5cb1f1232 0x1a941f78231175e))) (q (q (w 0x2c1447e87ab122a 0x18942c980a3013e 0x18c4848a73038a 0x1a3204fcb1f1232) (w 0x2c5a051c0a50146 0x1b9477a80a30bba 0x164c040891d122a 0x27c48880631212)) (q (w 0xf1c14682b880c7 0x14f41a4409f8782 0x1b944e78910814b 0x20448e8919122a) (w 0xfbe03189f910c2 0x24741f786e11229 0x189471343ef8102 0x189477a89108f57)))) (q (q (q (w 0x1f5c58080628faf 0x18e1f78b1f1232 0xc121f7c01501ad 0x203c050481d83ee) (w 0x95430640a19482 0x21ee541844e9073 0x246247bce5d10f1 0x247437086e51796)) (q (w 0x3a12486c9150102 0x1f5e48a890d0fae 0x23f4486c4e31815 0x23bc29185251202) (w 0x217a480c91500c6 0xd8c4e681d31c2e 0x184187832b11e6 0x24043eb806311de))) (q (q (w 0x2464488891500c3 0x1f5c5824063963e 0x28c2ee88fd1232 0x29144848593163e) (w 0x20448e891500c6 0x1b94030891080c7 0x245403186e11232 0x2c12030c081123a)) (q (w 0xe1c76a40638b26 0x28e2b18ab68103 0xbaa3ebc35710f1 0x52a477c0d1062a) (w 0xe7c18248f3802e 0x24065208b6e91fb 0x2ec2484c1a11659 0x24561b189118622))))) (q (q (q (q (w 0x140a48cc3911971 0x1d043f4491d8aba 0x26e468a898c948b 0x297e0088d3294b3) (w 0x2682541c0611511 0x256a544c94703fe 0x22b2579c95d0d2e 0x18400780130022)) (q (w 0x98e0608262960b 0x1ff2578caf11609 0x184008800f0026 0x2c7e0608e0a962f) (w 0x3b3a0dfc1bf04e5 0xa8c6b142738986 0x2d1e2cd8b4e965b 0x33221e9c3d319a9))) (q (q (w 0xc7467d4b4f879e 0x2e1e18f8e9096d3 0x3bb25d0c31d1ca9 0x22746864bab8b2a) (w 0xc5618a8b74975b 0x34125bac2cd1c1d 0x1b2402c4bb1806a 0x2ed601b8e3480b3)) (q (w 0x742441c0231105 0xc7472841d18046 0x1534037854e9797 0x153e3118b5a8a9b) (w 0xc525adc5ef176d 0x185c70f43158596 0x1e261908788976f 0x331a639c20f00b1)))) (q (q (q (w 0x38844a04cc789c6 0x33565d7893e9993 0x249a52fc06114bd 0x2e1c4904cfb970e) (w 0x3436025822e9a0b 0xd8c312831d1859 0x114a699c989127a 0x1a941844d6387be)) (q (w 0x4c0078c9f1bfe 0xe9c1d28a830022 0xa841174e0b80c2 0x387e291892a9c1f) (w 0x38d630a860b11bd 0x148c728ccbf1265 0x341c7284e558d2e 0x39562be86971caa))) (q (q (w 0x114c22a849907f5 0x4c00788489d0b 0x140a748c0610022 0x319c4bf4ecf976a) (w 0x3bd663389329ddb 0x15f4785c4170a29 0x3c9658989329e47 0x24cc6338c311291)) (q (w 0x25ba618c2cb062a 0x30c44bf4f2786a6 0x13546688b0c9e53 0x3cae271840707e2) (w 0x308a77acef51291 0xc4c77a4f2d8596 0x23944558be5116a 0x1b6a77ac2cb122e))))))) (q (q (q (q (q (q (w 0x1fd43c98ef506f2 0x74c6ef8bae9e5f 0x319c2de89490626 0x2ddc69f89331406) (w 0x27e43b189ff1e5e 0x138c2c989171156 0x1d442a98f2b12fe 0x154c796840b0812)) (q (w 0x1b6427182cb0b26 0x16ec33783be96ef 0x203c512870b0b5a 0x10c43e087bf0f92) (w 0x139471947c98b26 0x14642ba80db1332 0x13543e483ff0a2a 0x148c633897f07e2))) (q (q (w 0x164c1bd8cbf1266 0x15fc74847c98622 0x377e34b86dd1c1a 0xe8c3e4c7c912dd) (w 0x3cb634b8ddf1d22 0x2a4c7968c390f91 0x1f2634b8b77131a 0x3c9a796cc391e4d)) (q (w 0x377c7488f278746 0x377e54986971e5a 0x27fc10a866f0b79 0x30b417487830ec6) (w 0x25240f4831303a6 0x2ddc4c68ddf0f92 0x1f2634b85930596 0x2dde5498e0b0db5)))) (q (q (q (w 0x33fa6efc3a50db5 0xc7467fc87f1502 0x1b6c1bc839f12de 0x26c43e4895d1292) (w 0x3bb2796c6971346 0x32fc2a989331e56 0xde41cf896f0db2 0x1b6c34b8b77131a)) (q (w 0x26c43e4895d1e5a 0x184a3e4c6971346 0xce44d58b778466 0x1a543a9879d19e6) (w 0x15e426284e31332 0xb3436c898d0aa6 0x3a444b783531caa 0x22ac1d383a5073e))) (q (q (w 0xde434b891711ca 0xbac2728a669cab 0x24cc2ba80d11332 0x2ee46188c67131a) (w 0x30b44a485df186e 0x244152860d0c2a 0xb2c2c983110752 0x299e50681990aa6)) (q (w 0x182c30a89f51e51 0x1a5c54984c5131a 0x30e45334c318aa6 0x28340cc8c311d22) (w 0x1a5c2c98e5515e6 0x10243c98be494cf 0x138c61186950816 0x26642728e7c9863))))) (q (q (q (q (w 0xc44618898d0aea 0x23944558c3912de 0x154c1658379122e 0x102477a897e986f) (w 0x1a5473f89f50f26 0x129c2be898d09c6 0x154c0cc8c371d22 0x1b6416583790b26)) (q (w 0x39545798a671356 0x2632533c6970b26 0x1b642a9857d1862 0xd4c4b783a11d22) (w 0x245c47288ab0622 0x3c9c16583790b26 0x164c72a8af314ce 0x268c3e486db0d2e))) (q (q (w 0x1c1417447c98d2e 0x1dc462881cd0c8e 0x1fc0728a030df2 0xe0c1c28d3f0e4a) (w 0x1e1c4ff87ed06f6 0x1edc618840b0812 0x164c73f86950ea2 0x1c1618882cb09c6)) (q (w 0x27a2533c16906ed 0x47a61bc06104a6 0x6a40d581630096 0xc1c3828af29cab) (w 0x154c48b88e51156 0x2c7273ec6971362 0xc1258ec0d1063e 0x2d844c64eed83f6)))) (q (q (q (w 0x25240208ace9deb 0x3bd40628c890246 0x7ec6598e90959f 0x25744a483050096) (w 0x162a77ac311063a 0x24cc77a8acf033a 0x1d8c3a08805163a 0x1fc43fa87ef1482)) (q (w 0x36c0cb8d3f0fda 0x2634795897f1cfa 0x1d062a986971362 0x25fc4a483df1c01) (w 0x185c77b8a571c22 0x25bc61b89ab0c8e 0x33f457982cb1c66 0x2c72567c4e50b26))) (q (q (w 0x38064998b13148a 0x139406d8513159e 0x6947268b12959f 0x35ee6bd8bb29c9b) (w 0x2c844a4819d18b9 0x26ac61b896f10fe 0x1df45ce897f1af6 0x24cc38688010f4a)) (q (w 0x2bcc1ff82cb1c9a 0x139456783070a32 0x15d42bf8e911332 0x154c36b87410afa) (w 0x1a7434f869b0b26 0x1d0634b86e51362 0x145c4c685551845 0x2f92400c4e5032a)))))) (q (q (q (q (q (w 0x29043c98b6f07d6 0x140c32887ed0fea 0x2b3e272859317c2 0x3a445ce8f2312fd) (w 0x25bc3c883a11012 0x145c06d8e3305ee 0x23944558acf131a 0xde418884e5122e)) (q (w 0x2b3e2c982cb1002 0x194c6898c1312fd 0x15bc2dd8b2b1e46 0x1dfc4ff87a91d22) (w 0x1e2c3c7878d0742 0x36c71982f712de 0x15542ad898d0a2e 0x1b7c1bc8801159e))) (q (q (w 0x239445582cb0622 0x1e3e1ff84e50b26 0x145c68380db1c01 0x19b4510480189ca) (w 0x2dbc6be85891106 0x1fbc4078a41100a 0x3b5c5f085030fda 0x2574400898d0aaa)) (q (w 0x245c47283ff0f1e 0x20123c7c4e50b26 0x162415b831d155e 0x10402584cb1292) (w 0xf7c4418453089a 0x245c4728b6f1afa 0x20063f089331dae 0x31742268b811291)))) (q (q (q (w 0x162406d819d0996 0x27e440180690b16 0x1f7c3f28a4115a2 0x1f844bf89331002) (w 0x14544c6855513ea 0x15423c7c6970f1e 0x151c29f8161093e 0x138c60a480186ea)) (q (w 0x12f424884de955f 0x58424d8550959f 0x2e0656785470a7e 0x140c51985611761) (w 0x1d745128ad10b7e 0x252415b831d0436 0x24cc06988830096 0x2c4c5b08b6f1afa))) (q (q (w 0x164c48b88e51156 0x26aa020c4e30082 0x1f7c5128bb30c16 0x263421483c90082) (w 0xd1a5f2c3ff1346 0x38061d08d7b849e 0x3a440a58e338072 0x145c209818f0182)) (q (w 0x29040204be597ca 0x2ecc566881b07d6 0x26344d586470c2e 0x128c5f28f230c16) (w 0x14fc64881610aa2 0x1061ff89a30a8e 0x18340ca82a51d21 0x1b43228be58dbe))))) (q (q (q (q (w 0x1b9424a855108fa 0x39f634e85170d2e 0xe84322806d0295 0x30423e86df17ca) (w 0x38025f2c18f1d22 0x1bc038814b06ee 0x304748803917ca 0x145c73e8541031e)) (q (w 0x10426183db0852 0x2e04400844d08ae 0x1a744d8878f1332 0x1b944d187410d36) (w 0x2772020c6970f92 0x189c3c7c4e7039a 0x288c6be84ff0c52 0x203c52080a11826))) (q (q (w 0x14541ff84310f82 0xfc426a8aaf131a 0x26c43a0804112fe 0x164c3e486e50d3a) (w 0x268c45588e5122e 0x182c4bc40418d2e 0x273442f8b971766 0x1f262c980848e83)) (q (w 0x10c23a0c6250e82 0x13541f8885f0f86 0x18943a08977139a 0x2776031897a8e83) (w 0x1043a0c741133e 0x38cc6ff4be587fe 0x2f9422b84170826 0x15440a584a31c6a)))) (q (q (q (w 0x63c06081611922 0x20045c085470a7e 0x145c34d80410d2e 0xfe42524be580c2) (w 0x304e79184bf083a 0x13862708abb0949 0x129255dce0b1b49 0x48a21dc43b0882)) (q (w 0x402700c0f301ae 0x1846ff8c9f1576 0x139466a89909577 0x2e2c66acc330e1a) (w 0x1acc42f88591022 0x3ae4541860b044e 0x10434f86df0742 0x39f62c98f009c67))) (q (q (w 0x24aa77ac029125d 0x164c2d64f278052 0x3c0ee8e329e53 0x380455d801501fa) (w 0x1c428b869f0352 0x1b7a700c06100de 0x10ec7008e33832a 0x145c60984e10826)) (q (w 0x10ee5f286970a9a 0xde47058c0112ad 0x3c9c5d986df0c16 0x2e5c3f180411dea) (w 0x1b7c1d08cd489c3 0x74c4884c138b26 0x304c4aa894106c6 0x12c6ff86b310b2)))))))))) (q (q (q (q (w 0x138468380f701e6 0x145c06d88110f02 0x115c03080410e82 0x105c20984df07f6) (w 0x217c34d83ff0e82 0x10ec0208be50d66 0x1b7c15286128877 0x1840078dfe89c3)) (q (w 0x304e71985168e83 0x78411483f11275 0x2ebc2c985ad0b7e 0x267c5fd897699ab) (w 0x184c428884f19aa 0x138460987411e46 0x1f0c5cb843b0c82 0x1a5c359885f1022))) (q (q (w 0x145c34f869b07fe 0xa943a0443b8082 0x138636f860d032a 0x304e18c837b0879) (w 0x11fc23d849709c1 0x145c28a84c307b6 0x11fc71a843a88ff 0x52a21dc0410a2a)) (q (w 0x18944b5447f8182 0x37fe036855099ab 0x8a42a081dd092a 0x2aec0268b1f002a) (w 0x1b6434f869b0d2e 0x14541ed84c30a2e 0x138423e4abb80c2 0x70c0ef80710502)))) (q (q (q (w 0x2aec079804b193e 0x382c3a082a50542 0x115c36f81951506 0x2f94261827307b6) (w 0x1a6c21d88011702 0x1a5c28a85170db2 0x14fc0b0814a8877 0x6541d444e18a8e)) (q (w 0xc4418e89369577 0x38060e9893897cb 0x24e44b387ab1299 0x390c3594ef592d6) (w 0x2cf2796c4e31e47 0x272c21d4b3d8622 0x3cbe24a847c9397 0x2bfa798c2d31e45))) (q (q (w 0x2843e04f3389c6 0x3cde23c84249e6b 0x199a79cc2030385 0x1b342978299096a) (w 0x199e51e87b10da2 0x39a279dc65905f5 0x2a2c64c4f3d94c6 0x279c0444f3f9cd2)) (w 0x11c40a0814900e6 0x4f3c06108f2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,8191340760960827867280),(5,369335305377226777),(6,391853303514079257),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,169328549060628),(19,1148524568480202803),(20,22818037785),(21,132506654793897),(22,14832672962),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,140204444532860),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,13423149193),(44,11275329595),(47,15089778950057228369924),(48,145),(49,68726725337161),(50,1396146674501730326),(51,960734560577722748041900982276),(52,188022595969046),(53,2194800032385321308686015562851482927395126465505192361988),(57,112161730035856),(63,14942214005766452543494),(64,170432825581606),(65,1603468392710152260),(66,68727060840521),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,22817759252),(74,75263602201309745218134152),(79,792373507637275007030577659936),(80,27985281092),(81,210015244574799),(82,8228234256806036603067),(93,126033542186047456325828627),(107,10470203538),(108,10470228117),(111,210562785665046),(112,12618144951404268347417),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(128,819742003801809042),(129,963857191877664914),(130,963870386419851410),(135,138665908974827849842021269512),(170,1441185969377509405),(172,15384854791045540691988),(187,210015244001311),(188,140202431078590),(192,115465033918152339079446559),(194,69827377897575),(196,188574767702071),(212,10805821596),(213,10805821592),(218,1540282755446136857),(220,17047027771),(221,126034132481866612198375459),(223,102266259726501),(227,900812292034797608),(232,188186834760201105790816354310),(236,11476992165),(237,11275640994),(238,11544076450),(239,11544101029),(242,1612349146650714147),(248,10846928735012546469922),(249,10847144907794660253730),(260,819750800968704162),(261,1035923583082487970),(262,1035927981531652258),(265,11806195463339110604832),(268,68727060914249),(273,65289669010055928265121957),(305,117658147291287),(307,11216124833512066236456),(309,1441185969377484837),(313,126457461932231),(330,14094924830807067254831),(333,128452426897000134244384806),(343,7969822186296669437973),(348,11216124826914795126824),(353,97318457409704),(354,131953275027628),(355,131953275027624),(356,131953275011240),(381,572017632728244265),(394,423386197755617305),(428,1387141124581597225),(436,25502392365),(437,25502392349),(440,13758865594),(441,16912982202),(442,1663173),(459,115463853326510728799469599),(469,139650796044470),(470,1040435979809480854),(477,13577312604386650169377),(489,3652793136153727483908),(490,126034132625999394608021571),(497,227057674674231),(498,1042383294703539926719921176580),(499,462796979918535004008360628671263985942532),(502,1044962120431952041),(503,10940022933),(507,112163609419970),(508,13423386818),(509,13691822274),(510,13691846853),(513,106397868842560290361507872),(518,12027664488512367419458),(519,12027736546106405347394),(520,986402131338100931),(530,963883583378350274),(531,1035941177416278210),(532,1035945575865442498),(534,1927017100693637863179502787624964),(537,1616862092597116990),(541,77078208559971686550274263),(542,11806479191216354689049),(575,837756402579759255),(579,7343049350197241128486661276581930),(583,15680218895398507987012),(598,1657386792527847503),(599,210015244394575),(604,1540292101295194191),(616,193520355352649),(619,12396716465226540220488),(622,114912791199944),(623,131955422773452),(624,8191340768108593004690),(631,1540282755445858323),(632,14647124667723489001476),(633,1067474620406661264),(646,56831109137904124992277285376623132694),(662,2535573579910046760885642171220018),(678,16913244378),(679,23891632173),(691,1540287703517159503),(695,169328549183517),(720,119989835645858775448993796),(730,23891640325),(736,229254751510547),(789,1711436585461317677),(796,1139541013624488080),(798,56493771962711792333906370367485689860),(800,138554573168874),(801,9777125665127778091014),(819,562167573919715776909369585446283225726982),(820,2555858464789129534723152861593606),(842,237501088940082),(883,117269973957713831009583108),(888,14351864145614343290884),(889,27985420396),(890,14499438098204019703812),(891,14499451609002901815300),(892,14647012050793696116740),(893,14794586003383372529668),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(897,3416189),(898,279805582186730748091071250436),(899,53881573244964),(900,22885146684),(901,3547457),(902,227055728476210),(905,3252489),(906,14315015698961427202052),(907,14499483139698522718212),(908,14610163604140780027908),(909,14794640053176776130566),(910,14942204997467551956996),(911,15495535255487798001684),(912,14351918195407746891782),(913,28685404098480700806667736711743037053865964994566),(914,14610172612439680614406),(915,129660651731338809508601876),(916,124825206662251983023669283),(917,2785285),(918,130869835760325128897200163),(919,3186967),(921,3252503),(925,3449113),(927,3514649),(928,113261375897751),(929,3186971),(930,3219739),(933,129660910084843282132140099),(934,127243058445614023782727747),(935,15495751454661412470852),(936,233103042428978),(937,231453774987314),(938,235302065684530),(940,3252519),(944,3449129),(945,3481897),(947,3547433),(948,3186987),(949,3219755),(951,3285291),(953,3514711),(959,3416373),(960,3449141),(963,3547445),(964,40135530192921),(966,3449143),(967,1683628177288609192397270805430276),(969,3547447),(970,1391646373677776938),(971,3416379),(974,3547451),(977,106663500726277),(981,563012082740944937),(983,1724912746170351648),(984,3383643),(985,3514715),(986,3416411),(987,229254751731762),(989,3252551),(993,3449161),(994,3481929),(995,3514697),(996,68727060881481),(997,3187019),(998,3219787),(1000,10441334570166161858626),(1002,106663500726289),(1003,11806479219253901189161),(1006,2271830445472209030954462866440196),(1008,6308945945),(1009,3449173),(1011,391846156688572441),(1013,23019110432),(1015,3449175),(1017,981891382267494490),(1019,873800593164091450),(1020,873790697559441448),(1022,1035934577795940454),(1023,927837191354384408),(1024,138553365061829),(1028,3514721),(1029,900826588974825544),(1031,3416421),(1032,3449189),(1033,210015244632119),(1036,3023207),(1038,855785096552456355),(1039,4685936919366223913033),(1042,1139532216457855120),(1043,3416427),(1045,3481963),(1049,2515296122368746694291070814126084),(1050,1053948976305422442),(1051,59380205314121),(1052,129758144192675),(1053,563012083210747952),(1056,3481969),(1057,1144020968852832382),(1058,2810167),(1059,136352462291090),(1060,1135013769598091388),(1061,873798394140835894),(1062,963876983758012502),(1063,16107577515),(1064,1400997),(1065,1540278906820091926),(1066,1400653572999675952),(1067,4169428064409286533161),(1069,28186746940),(1070,1441184869328953369),(1075,4685981960860928032809),(1076,15772237997),(1082,1058466322244468931),(1083,175934678728729),(1084,11806425146921314607145),(1085,7261637491075828389910521844654178),(1086,140204713058494),(1087,20670013481),(1088,188421),(1089,2545817330752501710854),(1091,193522570027088),(1093,1441184869865873447),(1095,1540300897656692758),(1097,636374026533547846395690778760),(1099,1441249191698858040),(1101,68723436617769),(1103,1387141674337361955),(1104,1135039063264952522),(1106,1720444883825385534),(1108,101167351193623),(1110,127006613454994),(1112,1603321603276742676),(1113,17613853160288775911932482322849480708),(1114,1396163717401862169),(1115,923340188796805266),(1116,563012079788163113),(1118,129758144110765),(1120,968378385838825619),(1122,8043600154838470156311),(1124,100066833662009),(1126,1004420376862843026),(1128,1157557611157856458),(1130,9371950409822120460434),(1132,1144036915261587631),(1133,1720444882952609847),(1135,131957099831405),(1137,195720318378052),(1139,107603031895715890569510980),(1141,1720477324451766366),(1143,1387141674270343193),(1145,878304192523108507),(1147,14056927923913879904297),(1150,1148520721666203814),(1152,27985109060),(1154,981897980142665818),(1156,193141617416390632146481496068),(1158,68727060750409),(1160,169328817659940),(1162,169333179736100),(1164,11437553315291949621286),(1166,1540278906820091974),(1245,972895730301067417),(1246,129758144274627),(1247,3121509),(1248,563012083009601604),(1249,14462598659850004201478),(1250,1582191371073917402547305542893572),(1251,2089281327771555914135819929124868),(1252,986402131136774339),(1253,77078208559967288101101769),(1254,25502392428),(1255,25502392433),(1256,10805821589),(1257,1148538865957069002),(1258,1148547112361484495),(1259,3383607),(1260,1720444884026581023),(1261,1541626551262151142884897198227460),(1262,8855337944033052688487),(1263,1062978719374139562),(1264,1541626551262151142886546465669124),(1265,1612350796187099174),(1266,1582216129875072045039775274549252),(1267,586854611093760847591421329563),(1268,1058450378587455632),(1269,9335119983614021296272),(1270,10330505466592283009044),(1271,441402795825184788),(1272,1603343596932317252),(1273,18740564065547416412274708),(1274,56631157776457),(1275,138665908974841367788668502024),(1276,3481957),(1277,999920078253678739),(1278,140202162479263),(1279,3481959),(1280,2941239),(1281,2089303614319446410256819423412228),(1282,140204713058526),(1283,7010609527555657932954),(1284,1067474072664383642),(1285,1630363545428901930),(1286,140204444623070),(1287,14056914439506498437162),(1288,68726859587658),(1289,1630371791967707210),(1290,1121523314097201315),(1291,1630365194897940522),(1292,129206173786275),(1293,1342104578082299938),(1294,1769969080590188548),(1295,196271215042620),(1296,195720318345252),(1297,195719647010852),(1298,3383655),(1299,1387177408666730532),(1300,2449691),(1301,1121523315238314150),(1302,1044962121573015718),(1303,4685954936513512489010),(1304,3137879),(1305,108211478892380371997573199),(1306,3121463),(1307,3383611),(1308,195719982514212),(1309,1148538315932745878),(1310,3383679),(1311,2924853),(1312,3416405),(1313,2793801),(1314,2793753),(1315,369328158551719956),(1316,369325959125696537),(1317,2924885),(1318,369335305377226772),(1319,3514709),(1320,209465488818238),(1321,1030031402612367521627907743794),(1322,210015244476475),(1323,34156102471260893316792361),(1324,12618716999275512823830),(1325,20871340073),(1326,1873541430350741512),(1327,113261375971486),(1328,27985420348),(1329,3416445),(1330,1058466323385409690),(1331,138551150084245),(1332,25502392379),(1333,22817726469),(1334,1724940787072729136),(1335,227057674731582),(1336,69825297080361),(1337,1603350194404778020),(1338,210015244378174),(1339,1144036913717887150),(1340,210563389489188),(1341,2629943),(1342,230905831211037),(1343,1139543212781961360),(1344,2629941),(1345,113262516822174),(1346,3137877),(1347,43985028775956),(1348,1116993324109840424),(1349,3137917),(1350,2531609),(1351,3137889),(1352,127558852731081),(1353,140754602877135),(1354,210015244443710),(1355,1148521271623344282),(1356,127558852468905),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121493),(1362,27985068067),(1363,1715904447135498260),(1364,23891599365),(1365,210563053944868),(1366,4685968444561870536740),(1367,62129319895113),(1368,562982942528651300),(1369,1860056472475123774),(1370,3137893),(1371,1720444883556876367),(1372,986392784549527699),(1373,860289795624386711),(1374,13171547287910615859262),(1375,2892117),(1376,11585118262331840020506),(1377,210019539738711),(1378,231455721185302),(1379,208915598811195),(1380,13208364209366475923529),(1381,13208377722364716834889),(1382,495455339551440964),(1383,16107839691),(1384,3383639),(1385,423386199232135188),(1386,4685936913318104653894),(1387,4685936913318104604734),(1388,210015244501047),(1389,3113085),(1390,210015244443703),(1391,774712605671735459),(1392,69520245214843587771252886),(1393,11437733460926311882802),(1394,15503507527),(1395,828762948092846230),(1396,1040432681274646678),(1397,132506654941350),(1398,1040449724912951449),(1399,195735887355940),(1400,1044962120633270430),(1401,12214829110),(1402,127558852731087),(1403,127558852403363),(1404,70126220762173494508462216),(1405,59380205051945),(1406,57491281268285435705404506314727538692),(1407,59380540784713),(1408,23958888556),(1409,68726725296196),(1410,127007418859678),(1411,169328817618969),(1412,25569148948),(1413,25502392427),(1414,12618036868861838114889),(1415,486442641329258516),(1416,1603350194404778057),(1417,22817685529),(1418,22817726489),(1419,1035941175671111782),(1420,127007083511977),(1421,62129789821001),(1422,18790686742),(1423,100065961246871),(1424,175925820317728),(1425,1387141124581466137),(1426,1441182670775517215),(1427,1396149973103861782),(1428,1441182670104338464),(1429,11807303349947962114093),(1430,102266125508775),(1431,195720653922372),(1432,170982581846078),(1433,38387453335714659312222246),(1434,29622150960302523693850649),(1435,208915598762044),(1436,23891632205),(1437,205521017735412419855581757444),(1438,1396148323769270294),(1439,93694961019345754533543961),(1440,1603350193397932105),(1441,1612358492768493606),(1442,1657386792527667248),(1443,1612358492768493638),(1444,563009332888174612),(1445,210015244632151),(1446,1720444884228071511),(1447,30830375736082308503060484),(1448,486442641329111076),(1449,70730278001249820706619546),(1450,114912791191752),(1451,7158066364011812626543),(1452,70730351792736862132076738),(1453,1603407919570575428),(1454,1044962120432017571),(1455,127006882062499),(1456,22817726484),(1457,1121496923871953046),(1458,1720444884228071518),(1459,2810165),(1460,169328146489385),(1461,193520154107984),(1462,1585329197349003337),(1463,22817726532),(1464,22817759305),(1465,1657386792662171689),(1466,562999985160257561),(1467,15772237867),(1468,23623090201),(1469,423386199232012313),(1470,10920981429183024775176),(1471,195719982514217),(1472,1135039062392660177),(1473,136904030388380),(1474,210015244501023),(1475,8389017625),(1476,1540340480276619346),(1477,15705358435),(1478,1414164371814629402),(1479,1612349146650828835),(1480,65289927187904618030112904),(1481,25703366724),(1482,3615890634208977502249),(1483,3449191),(1484,3137895),(1485,4685896363877215911974),(1486,193521630560329),(1487,1387139474911428633),(1488,59380540596265),(1489,195728975347780),(1490,230905965559902),(1491,197370860912734),(1492,1720444884228038743),(1493,1630365194897940554),(1494,569483248557709473859642834972),(1495,195720318345257),(1496,2089281327771039405301756061679620),(1497,1612350796187099206),(1498,2089303612203088261587729672962052),(1499,572019282264227881),(1500,130306155331784),(1501,3121505),(1502,23690453052),(1503,68725785460768),(1504,8389378080),(1505,76776087821567316786282672),(1506,209465488818270),(1507,572025879535648862),(1508,25703718972),(1509,508966135682007081),(1510,4685981961960506974281),(1511,25636626463),(1512,562982942528651305),(1513,3121511),(1514,3137661),(1515,1603350194404737092),(1516,70730351788226115544768659),(1517,208915598811243),(1518,25703464992),(1519,193521630388249),(1520,33249260510085932840009798),(1521,4058747620860099223625),(1522,12215189561),(1523,38386863152508584941994009),(1524,4685981949314378358857),(1525,195720653922345),(1526,210015244632123),(1527,68725785452576),(1528,127558852354211),(1529,1585336893124976672),(1530,4685981958111276711986),(1531,118781573805462852466769924),(1532,31133455808773400576704534),(1533,180327490854982),(1534,22817611796),(1535,70730351788226115544473747),(1536,68723637936150),(1537,11585127268431583174682),(1538,69827377422358),(1539,187473981096004),(1540,28253503523),(1541,68727060709449),(1542,1657386792527724585),(1543,140204713124062),(1544,1896067126008225817),(1545,1441220604195168281),(1546,508963388580839497),(1547,1148520721598955670),(1548,1387141674538827812),(1549,17114579007),(1550,1582161660512826952449269436645382),(1551,140204712902877),(1552,1148556460089540830),(1553,3615985224646304251954),(1554,128656686538949),(1555,1607818056078606372),(1556,999917328065355935),(1557,1117005968963780752),(1558,3984960623671989649449),(1559,1153061706769293471),(1560,140212620121136935216862573005727053430788),(1561,12483739699),(1562,53881573285929),(1563,129205368479919),(1564,140754602647727),(1565,1585318750780448837),(1566,11437247068867953836070),(1567,1396148323836420134),(1568,1396148323769196582),(1569,13135225823437870047300),(1570,1053944575775555645),(1571,13577366650333239763017),(1572,596758434119163686108693807280),(1573,1040435979876753577),(1574,3121521),(1575,563012083211141161),(1576,196819964190758),(1577,140202431144126),(1578,1058450378654703779),(1579,1720444883825385566),(1580,1720444883825385563),(1581,9445854480257496055977),(1582,9187383865151929393302),(1583,855787295844130979),(1584,60755311598650549368701076),(1585,1004404981955256466),(1586,1269909),(1587,1153058407294771353),(1588,104466155388989),(1589,1058450378654703791),(1590,3121495),(1591,3468379737511575207961),(1592,1711436585461702716),(1593,8523309097),(1594,1540282755714834502),(1595,1540300897656692806),(1596,210015244214303),(1597,210015244181535),(1598,11437481256048577101871),(1599,21103076649220552562976365720838914052),(1600,1058450378654703789),(1601,1085497818096042128),(1602,1004407183126257823),(1603,8744815157811736830106),(1604,65289410679062857581273236),(1605,129758144454863),(1606,1058467972988494031),(1607,138552223965340),(1608,16913244349),(1609,175926021685273),(1610,109411956125732189210689610),(1611,1144042956669296749),(1612,210015244501051),(1613,65289927250954462923260050),(1614,1035950524204638402),(1615,972895730032459922),(1616,132506654941382),(1617,1058468521871622306),(1618,1085496716369821840),(1619,8892389092255713165456),(1620,127006881996963),(1621,1053942376752324662),(1622,193521361985568),(1623,1058450378587398288),(1624,11806479189566885912624),(1625,8560293671679284551816),(1626,9408843898519362584720),(1627,1062978718233125037),(1628,11437260581316170539046),(1629,139652608213087),(1630,1540282755714834454),(1631,4161232921),(1632,2842965),(1633,126458199302230),(1634,22817685581),(1635,12544231874319595659268),(1636,15533194430345103900774),(1637,53881573171241),(1638,210563054059570),(1639,38387010757986372278476850),(1640,1544778657552711748),(1641,28317832031714857941190544562782150670487830790150),(1642,1080966173539803194),(1643,1603340298128564265),(1644,10441154401987918348292),(1645,136903559970902),(1646,229254751731771),(1647,23623090193),(1648,1144014369366466619),(1649,123875410563966681466545386598760192196612),(1650,2150098839976533167854894152990724),(1651,21103076649220553042591711637287256068),(1652,973055027054585144357029019652),(1653,228706942304350),(1654,11437553315291949621270),(1655,1441214007326761001),(1656,11437260581316103315494),(1657,4683302148164747874172463977097869418901323780),(1658,23690100804),(1659,1080992566852010065),(1660,1657386792661942313),(1661,963853891530309682),(1662,968378385838825625),(1663,508940846713208873),(1664,16644915299),(1665,23624032350),(1666,819738703454191666),(1667,999917878961954969),(1668,13577312604388932247593),(1669,13624737989),(1670,70125113957525223174881433),(1671,13577375657532561645641),(1672,136904701567177),(1673,279798931323641768027426439172),(1674,188025011888150),(1675,12987588775371285798936),(1676,1751945887061426180),(1677,22817726493),(1678,25703178281),(1679,2941209),(1680,16980328538),(1681,13135468934799921922084),(1682,3137851),(1683,128657827389637),(1684,195720318058537),(1685,202317723713613),(1686,12101424440460393652249),(1687,188022797295686),(1688,188029843783767),(1689,72543445140014761958359090),(1690,170430141227039),(1691,169328750559261),(1692,23623090205),(1693,231453775028274),(1694,175925820325919),(1695,188022797295638),(1696,129758144077987),(1697,279256166004310041),(1698,231454378844210),(1699,1585329197550247968),(1700,1612380484343259239),(1701,128657222557782),(1702,17614096474918247351157474233877225490),(1703,195720318099492),(1704,188026622558295),(1705,210030344265807),(1706,162731479343121),(1707,120960977551519),(1708,571993285255278369058466283664),(1709,52177918696914125417981485187881730066),(1710,391846156688572436),(1711,139652339056723),(1712,68725785624635),(1713,8560262138234951237701),(1714,3440765),(1715,1769960285570908164),(1716,14500672084502388981764),(1717,127008023060646),(1718,195719982555172),(1719,132506655056073),(1720,180324806475784),(1721,8389091369),(1722,1121518367435841689),(1723,1769960285772234756),(1724,9445854489053589078169),(1725,855787295844196515),(1726,2785299),(1727,10441199443482421362692),(1728,169328750395421),(1729,27985420347),(1730,1540282755445907475),(1731,140754602647735),(1732,210015244443679),(1733,1117019159948812395),(1734,209463273979936),(1735,74961001748459372992938128),(1736,510089935508051612032952303656),(1737,1270064574820999191),(1738,209465488687166),(1739,69827377741883),(1740,572025878260203579),(1741,139653412798563),(1742,1540282755446251587),(1743,1603350193733214249),(1744,15839617067),(1745,10256777031044749778965),(1746,855785096552505507),(1747,15839617099),(1748,128106796474565),(1749,12765570287405265018909),(1750,175926021677081),(1751,175930383753241),(1752,2292105426830165765949484571869188),(1753,1657386792661680173),(1754,67405731997307390244651154),(1755,1441221707330707497),(1756,1121523315708190921),(1757,9482765993799950491850),(1758,14056981968208919986201),(1759,1441185968840581145),(1760,22817759300),(1761,23622975519),(1762,9777116656828877504516),(1763,1657386790648651824),(1764,23690453100),(1765,9150666051477522923688),(1766,195720653676585),(1767,1878059875398467634),(1768,193140408490507962174721302534),(1769,188022327492615),(1770,227056332455986),(1771,195720653922377),(1772,1720444884227678255),(1773,202317723713553),(1774,196269402898482),(1775,140754602614959),(1776,210563658039346),(1777,1607854893543809118),(1778,572019282264440900),(1779,14094366441079263076446),(1780,72542707243241762295095399),(1781,1387136175772565529),(1782,117661368910023),(1783,3947932027535749431337),(1784,169882130669609),(1785,11806425148020893351983),(1786,187473309876274),(1787,3121467),(1788,1715923141182242890),(1789,1342130966160039973),(1790,190221820583962),(1791,138553297830061),(1792,102265856147493),(1793,1387141674337247251),(1794,1148554810351902903),(1795,11437233557518980341782),(1796,15786022664454862723915522857144205316),(1797,9408960992110412554423),(1798,140202162643134),(1799,70124745022643199228035208),(1800,486442641329258546),(1801,1148521271623344298),(1802,1896052830545313828),(1803,1896074820777869348),(1804,508965587268288553),(1805,3023205),(1806,1607847196761096233),(1807,9187514495933092773912),(1808,231455587139625),(1809,1342104577746755623),(1810,4612194981814089474089),(1811,563009333961875497),(1812,104466155413658),(1813,170980635459634),(1814,209464213651524),(1815,4665484102794038307563252797866130),(1816,22817759257),(1817,140202632011927),(1818,131954952347757),(1819,75264524574546076341141640),(1820,1720477324451766359),(1821,14966595740),(1822,108205871442498523329519714),(1823,860289795624386715),(1824,51682885427225),(1825,209463542431794),(1826,8855310942778535420013),(1827,170849024859902946555495235588),(1828,170849024859871421358103642116),(1829,25569247257),(1830,6308904985),(1831,7969822187946138304648),(1832,1134990677303083067),(1833,245135098992517561557031370756),(1834,65289410679062857648423062),(1835,10920981429183024775204),(1836,58829375569956),(1837,1751954682080706564),(1838,3121473),(1839,69521425950597087592202390),(1840,986407080079646870),(1841,229256563671090),(1842,11437553313642615029798),(1843,129758144192687),(1844,208915598770235),(1845,1657439573716639852),(1846,911217564834510596294926811183),(1847,999917328266371222),(1848,12545227169836170674205),(1849,186922815856717),(1850,12617996332616565317663),(1851,176480005750844),(1852,14647174204573161676866),(1853,12175256455500821782597),(1854,68727060881476),(1855,3800452665383399768119),(1856,93998668357907540909416473),(1857,115465181766875636000579666),(1858,8560262138234951712904),(1859,70729171056983362176868514),(1860,963155738054457713162245505030),(1861,8523287574847268651170),(1862,2531453),(1863,562982942528651284),(1864,1135020367473262716),(1865,8486331036854419472534),(1866,12617982821817683206169),(1867,14647025561592578228228),(1868,17181958239),(1869,140202632241335),(1870,28253544516),(1871,25703407684),(1872,70729097265496320885670042),(1873,1441220604396503088),(1874,38386752472029849033523238),(1875,96718677534442727338729509),(1876,1724948484660322345),(1877,1148547110146531482),(1878,2629757),(1879,1657386792661884976),(1880,13208364209366475989071),(1881,188180185631259202587132502020),(1882,1058450378587496602),(1883,1657386792661884969),(1884,131954214576300),(1885,132506654679206),(1886,8191322751511396016295),(1887,188022327394326),(1888,188022595969094),(1889,1540287703517159497),(1890,169328549142548),(1891,851282594758877330),(1892,1720444884026613847),(1893,995399983804268701),(1894,6896781920933231694785630745706500),(1895,465523393665051477904529331194994664538116),(1896,1585336895406792781),(1897,1396149973036711974),(1898,170428463505446),(1899,6308945949),(1900,1387168615258095672),(1901,1040442028197167250),(1902,767598993546580010801077567526),(1903,927841590474686518),(1904,127558852403369),(1905,132506654728361),(1906,4650225346454036132294147587623336047145959428),(1907,3137883),(1908,1541626553378140289119067767357444),(1909,1062978718233223331),(1910,855785096552505513),(1911,534854781291855223646099546248),(1912,210015244476471),(1913,4381530367737603416552341305966728),(1914,72544035516921254400467002),(1915,508967238280953929),(1916,563012083009773641),(1917,990912328102273171),(1918,1715905546915610656),(1919,23958888561),(1920,68727060840516),(1921,14462751801482010001480),(1922,1603350194002083876),(1923,986391685037899923),(1924,11806407133622383869997),(1925,999917878962151625),(1926,1058467972988494019),(1927,11806479191216153296941),(1928,209465354584105),(1929,8389492777),(1930,136904701452486),(1931,8523538457),(1932,970583377699784130053646974982),(1933,1387141674337493012),(1934,27985420401),(1935,508958439838654489),(1936,136905372786886),(1937,563009333626552370),(1938,1531362421972631634),(1939,1531350327344734310),(1940,195720318345284),(1941,508963389050642505),(1942,563009333626593330),(1943,1053963822665654466),(1944,4612172461068717088823),(1945,59380540825673),(1946,22079701060),(1947,71032472540147332377280711),(1948,1040427732599865507),(1949,572015983460802601),(1950,229256563884091),(1951,572025879401316411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2188906,get4 s2188906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2188906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a7a0c6591599 0xddc1a34f4384fe 0x3d1e2638a829e8b 0x3d260cc85c90b8e) (w 0x270a4e5c51f1395 0x2f145854bf797ee 0x1edc43586d49e97 0x3d3e10385c89e9b)) (q (w 0x2c0a566c3f11599 0x2a2c7344f518b2a 0x147c1394f5397da 0x2e7405088029eab) (w 0x17447a44f5787e2 0x65c0cc83069eb3 0x3d761938c4a9eb7 0x302a077c0ef010d))) (q (q (w 0xfc47afcf010d1e 0x2e265c485c69ec3 0x1a145aac4bd16a9 0x3d961958c889ec7) (w 0x55c205862f0fb9 0x1acc35b888707e6 0x20245b78b610a06 0x21c43f187ef14c6)) (q (w 0x27d4271886d10d6 0x65406148878abe 0x3a7674e885e9ecf 0x1a2a7b4c0fb010d) (w 0x6442a04f6b857a 0x34362f08d0c9edb 0x3db27b7c1410699 0x63c23f4f6d8332)))) (q (q (q (w 0x3dc607e830c88ff 0x1722516c5db1459 0x11d412c4f738bb2 0xf6c23d4f758032) (w 0x21bc5d44f778986 0x4c3fb4ba993fe 0x3de60308011001e 0x2a6a6d9c2b51b65)) (q (w 0x3142219c64f0866 0xba27bdc6d31732 0x1e1c17a82150766 0x203440b89d70ece) (w 0x7a42c981d30b62 0x66464243b38626 0x3df60b0847e990b 0x3dfe2a38a3b0a7e))) (q (q (w 0x364603080131b21 0x145428e85210201 0x18431c860c9f03 0x1134292804c9f07) (w 0x3e1603085d708a2 0x1f762c48d390fb9 0x26ca7c3ce5d1cd1 0x32d44234f89870e)) (q (w 0x1842bf857d0022 0x3e2e30f8062996b 0x1bd438b82cf16d1 0x15fc2be800e9f1b) (w 0x30aa65ac061196a 0x30ae03085790af6 0x363e03080131b1d 0x33f2701c31f1c05))))) (q (q (q (q (w 0x9fc0ee4f8f864a 0x3c162ca8f049f23 0x3e4e38c81270e49 0x2a0a5c8c3251721) (w 0x3e5657585c70832 0x447cbc03f0b99 0x18452f800f0026 0x3e6e20c85cc9f33)) (q (w 0xd24126814100e5 0x271a7cec061068e 0x27aa7cfc4e709d2 0x18431c49eb80c2) (w 0x1ce03080728c73 0x132027c061009d 0x184412404d80c2 0x29fe0308a7e904b))) (q (q (w 0x27a2641c0611905 0x18400949e980c2 0x3e030800e8027 0x3292008c0610021) (w 0x1846574ca580c2 0x329e0308ca6995f 0x226acc0611ab1 0x184279400980c2)) (q (w 0x13ce124834680c3 0xec2784c26f1e11 0x116c4f24fa1840a 0xdbc1b6807293cb) (w 0x3e961bd8ed49f47 0x427d3c5db0849 0xadc6df425184a2 0x19645d38b429b7f)))) (q (q (q (w 0x2c965928d12974f 0x39a27d4c3a50dbd 0x2daa7d5cb45189a 0x320267ac3f119ea) (w 0xc9c0264c8186da 0x2a041744fad8652 0x11c40394a81877e 0x3ebe2a0853f0282)) (q (w 0x1a22744c6611d11 0x56c0d44fb1857e 0x149c08f4fb38232 0xe941824fb580a2) (w 0x12fc2124fb7840e 0x8b413c82c49f73 0x29843d34fbb845e 0x1227dec357087a))) (q (q (w 0x21327dfc7210e1e 0x3f06009800f0022 0x1084211800f007d 0x1a1413e82c29f87) (w 0x3f428e4fc58d1a 0x3c00988429f8f 0x3f2e150868a9f93 0x2c127e6c4210b9d)) (q (w 0x3f3e211839b073a 0x3f4619280510235 0xea7e9c3630781 0x3dc61868f711f9a) (w 0x182a7eac421007d 0x3d41854fd788f2 0x7fc5164fd9874e 0x3f762ed8f9a9fb7)))))) (q (q (q (q (q (w 0xc2a7ecc3251fb1 0xe9c0094fdf83f6 0x37dc19d4fe1874a 0x3f961ae8e691fc7) (w 0x32a27f3c3030b9d 0x81c1868f710a26 0x3fa672e8cee9ee3 0xd3c642827504b1)) (q (w 0x185c70e42758326 0x3c41984feb97d6 0x3fbe1ba84509fdb 0x338a7f8c2a70411) (w 0x1e841cc4ce38252 0x68c0d28eb28f43 0x108c07b87409d67 0x14727f9c5150a2e))) (q (q (w 0xb6c3864ff581f6 0x13dc27289829fef 0x1e3c27b4ff996de 0x1e3e5118d7d09fe) (w 0x16f27e4c0111f91 0x270a7fdc1e70cba 0x85a1c6c38d071e 0x41210bc1d3063a)) (q (w 0x32921c7c18f0182 0x182a7fec07308e2 0x271c17a4fff8946 0x5040b4834c938f) (w 0x400e1b78072a003 0x14fa802c8df0de5 0x40262bc900786ea 0x28f44fc86d11885)))) (q (q (q (w 0x26aa805c7df0fca 0x40364d889b91bca 0x228c4c488870da1 0x403e4d9890f133e) (w 0x1a64808c6ed0d8d 0x40241ba85450682 0x2f363248bcca027 0x262a80acab50b59)) (q (w 0x27044d450178abe 0x2dbc4c749c1935e 0x21ac8058de72033 0x268a805d005201e) (w 0x402c4dc89ab174e 0xde40e181e10d2e 0x15141a281df0aa6 0x2d32805c5731dd6))) (q (q (w 0x26ac30b85ad156a 0x403e4d889b9131a 0x175c2f1900b0991 0xfe403884990872) (w 0x641ef83fb06ea 0x25ea804d0132012 0x2b2a805c99f080e 0x26344d589a31752)) (q (w 0x157c4c44acb9372 0x1eac4af50139366 0x26123d5c94b134a 0x40760c2901b8abe) (w 0x407e4dc855f1319 0x25741d9c2cb0765 0x3d02810c9a31292 0x267c4d389892016))))) (q (q (q (q (w 0x311a7a0c8df1366 0x26b44d28c431c36 0x40546f34c479302 0x2e2c46f8f41188e) (w 0x25fc56589b0a017 0x20445ad89a89597 0x3dec32c89a8a02b 0xde40f089b71342)) (q (w 0xd142a9857915be 0x178477585450a7e 0xdd41fc80710ba6 0x408e804801907f6) (w 0x408c812c5dd07f1 0x26a2804d0090032 0x2e2c5568d8b9b16 0x229455a8b5a955b))) (q (q (w 0x2ad64d489a1136a 0x1b42811c9b706f2 0x15e42a1502790da 0x1bc0a583af2053) (w 0x6400a83fb06ea 0x40268048091011e 0x2622815c4e312c5 0x32fc497502d89c6)) (q (w 0x166c2de502f92d6 0x4840b180d6a063 0x2cbc4d55033823e 0x40de46f85aca06b) (w 0x40d681b90351361 0x25ba81bc1b912d9 0x5740a550398372 0x40ee0c2896a82bb)))) (q (q (q (w 0x40f60dc897112ce 0x52c2a2503fa072 0x6442a15041802a 0x410682090438332) (w 0x1c2c49b8dbf1241 0x16b4708881705a6 0x411e3858dbea08b 0x203451e86d1136d)) (q (w 0x2e2c2a985b12093 0x2ad655a89b6a097 0xadc32383571075 0x26944b889ad1366) (w 0x4102826c94b1372 0x641fd837500de 0x413e152860ca083 0x7a44068a2513c5))) (q (q (w 0x26b44d9895f1886 0x41464a589b9134a 0x26bc4a38bb71351 0x175c2ed89b7176f) (w 0x3bac81150538ba6 0x41561a08544a047 0x151437683410d8d 0x408c0e181df0bc2)) (q (w 0x441d0824f1506 0x185c4d850238332 0x40d282bc8df1356 0x40d6368886d1022) (w 0x154c82ccb8b20a2 0x408c2f18adea0b7 0x2a0c12783a120a6 0x3bac29f81990022))))))) (q (q (q (q (q (q (w 0xfec1ba83f900e2 0x4104804801907be 0xe841d18010a013 0x410612781c2a047) (w 0x1092829c8111e09 0x325c713505d8a1e 0x389e4af894b134a 0x3bfe4d98eff1885)) (q (w 0x417e21c83d707f1 0xff2830c4990d15 0x22da831c4470932 0x41961fc83fd002e) (w 0x18a833c185135d 0x26044dc89a5192e 0x41ae4df8e68a0d3 0x26c2836c8df0d69))) (q (q (w 0x41a2837c9ab13e2 0x1ba281acb8b206a 0x418c34585dd0dae 0x41c604690650542) (w 0x2702839d05f0b9d 0x27064da898b09c6 0x2184734507587be 0x38444fc902b20ef)) (q (w 0x30cc7f250798b5a 0x41ee09288df1dea 0x263416984e314ad 0x268c4d8895d1292) (w 0x178c83d896f1356 0xe942ba90750bae 0x295e046906506f2 0xde41ef85cf1569)))) (q (q (q (w 0x1644b74ab5a0be 0x175c2f1904d207a 0x23483282a7156a 0xdd42a2853f14ae) (w 0x2fe05f815c94af 0x41620aec4e31c31 0x41c452b4ab58bc6 0x295e1ba85450a7e)) (q (w 0xdc40af88f307f5 0xdc604686d70d8e 0x26ca479c5e1206d 0x41245db89ad165e) (w 0x26a44f889ae976f 0x26dc368886d1022 0x23cc8398b8b13e3 0x154c153837907be))) (q (q (w 0x295c29f837120ca 0x1a5c04683750a8a 0x2c2c4da437194ae 0x21ac52bca631352) (w 0x41662a989b70da2 0x26044dc82191365 0x16548075071935a 0x22dc1fd50739356)) (q (w 0x151445bc013001e 0x410c1d7837513a6 0x1ba21b8c37106ea 0x40d283ac68b0d36) (w 0x27c283dc5530b9e 0x41d483d507d9a02 0x17742e9904aa0eb 0x41ee2a9907ca097))))) (q (q (q (q (w 0x41ec2eb85e320b5 0x1cc14281c52096 0x417c1ef907507ea 0x2c9c4ad504ba0c6) (w 0x409e4db90270f1a 0x19a83ac31112b5 0x153c0f68d190f02 0x41245d38a2f10da)) (q (w 0x256c4d082cb114a 0x120448989b71352 0x220428c844907fa 0x161481380db0066) (w 0x173c83a855320be 0x504044904b0d2e 0x151429f81490682 0xe8415282a10736))) (q (q (w 0x40241bc8091054e 0xdc41ba904320be 0x409e0f489e29103 0x178c00d8d91162e) (w 0x28946c785dd0bae 0x20d430f88e7101a 0x4c0078e9107f2 0xf7c1cf89d31dbe)) (q (w 0x14fa824c3752086 0x41241ba837920b2 0x1a6c161868aa097 0x17742ef83fd00e2) (w 0xdc4440904b20c6 0xec749507ba012 0x178c2a281490d46 0x41f61ba83f90bae)))) (q (q (q (w 0x401477f886b0da1 0x41f4009857320e6 0xdd4821837907be 0x412482590070aa6) (w 0x3a2e2ec8e8a9dff 0x3bfc7458ab52069 0x412c83d90070aa6 0x40241bc83df2092)) (q (w 0x2ad6440837120be 0x235277fd0550d8d 0x15140a49005993e 0x41261ba83f90892) (w 0x24c4825c31d0019 0x46c4be89471316 0x17542e780510606 0x262c32c8be2a0ab))) (q (q (w 0x26dc4d089a912fa 0x149c82a907b9716 0x76c1425055a0be 0x178483fc07320fb) (w 0x31940d4905507ea 0x15cc1a283410282 0xec482480130a8a 0x220482190090d02)) (q (w 0x14fc77f86d70aa6 0x1a061b88375156a 0x14fc77f86d70dd9 0xdc41ba8ab50d02) (w 0xdc455a8eff0d36 0x126426e437186ea 0x19644d14447888e 0x30408146819356)))))) (q (q (q (q (q (w 0x10e41eb84249103 0x402620e803e956b 0x410e009800f193d 0x157c6f250498ae6) (w 0x41564b4896312d6 0x311e4dc8c471365 0x420661283d90115 0xea2841c6590da9)) (q (w 0xbfc09150858122 0xb345c650878236 0x26b430c89b2971b 0x422e02c8962a113) (w 0x42364b682cd0675 0x147428a8523163d 0x42461668fe4a11f 0x26044d98ef91349))) (q (q (w 0x3bea77cc9ad1372 0x14fa849c00f098a 0x2292840c9fb2102 0xdd43054b999732) (w 0x26d483389a0a12b 0x42541b85067936e 0x3236646800e86e3 0x25123d5c7ab1365)) (q (w 0x1ad431289591d52 0x52a754c86b14c6 0x34ca84bc1610322 0x30cc3f18f2716de) (w 0x411284cc6b310be 0x25bc4d8898d09c6 0x415c4e085e32132 0x59c5c5868b0236)))) (q (q (q (w 0x173c150810502d6 0x2a0c0098fe10aa2 0x66436b85750af2 0x5c84b83790a8e) (w 0x2c0e5c58b029fc3 0x425c2a35045a0ae 0xdd401680172133 0x2f0c46f509b86e2)) (q (w 0xa8415385cf1606 0x2af44d14bc3936a 0x2e2c82289b120de 0x17742f185d7209a) (w 0x2af62a983791786 0x17742eb904520e5 0x2af400990590ae6 0xf7c7f0909b0332))) (q (q (w 0x418c82f837506f2 0xff42258449005a 0x262a55ec371093e 0x2f0e40a8a4f16de) (w 0xa140e286970b62 0xa842e78b8b0d8a 0x15e40098a83054a 0x1b160cc88250aea)) (q (w 0x379a7f0c6bf0d15 0x71481789b71556 0x14645c882ff044e 0x2e2c15083790352) (w 0x66404885850b9e 0x179c1d58553054e 0xa9c15085cf1fc2 0x1b140cc83af0a96))))) (q (q (q (q (w 0x425c55e85470d2e 0xff400b84490896 0xdd482f9063005a 0xbfe1b8849f07be) (w 0x23c0c88c250a8d 0x26c442b89488d8b 0x215e4b7895d1346 0x2aae28d847f0a8d)) (q (w 0xd745348df70671 0x215e1a98856957b 0xdc484d85370c15 0xb346fa42ff85fe) (w 0x26842718b6f0b36 0x379e4b689a91316 0x24d26fbc4e31319 0x6e44b84fe19c9a))) (q (q (w 0x5c23c9098a08b 0x425e534896ca09b 0x4a84ccb4b12c5 0x648268ca30332) (w 0x18643238c4ea137 0x42761a28546989f 0xdc284fc24d0c19 0x15d428a50a1805a)) (q (w 0x257445a8932a147 0x15d436c50a5931a 0x42a60089048a14f 0x42ae1ce85150ae6) (w 0xec40ca81990a35 0x66436250ada156 0x42be2af89868d8b 0x2f5e4d98bd71371)))) (q (q (q (w 0xe8c00985790991 0xde482c50b18742 0x418c85889bd20b3 0xbfc85083d907ae) (w 0x3cec4ad50b39002 0x26dc4d489471342 0xcc471750b58736 0xe740d480d7210e)) (q (w 0x42b41d88019002e 0xf6436290b1216a 0x112483190a107ae 0xff42f085d30896) (w 0xbfc1b8854b093e 0x9343084e2fa166 0x42cc4128e2f210f 0x42841ec82ff06e2))) (q (q (w 0xe842bc80129c5f 0x1b144009059215b 0x26ba82cc2ff2142 0x2cbe5e189a9165e) (w 0x42ac59750b1a146 0x14e41a650ab8736 0xdb41d882a50a2a 0x42c48558b2f104a)) (q (w 0xbfc1ef86c520b2 0x112471790a107ae 0x26f41b8849f07fa 0xe6c7504e2fa142) (w 0xfde2ee83f69d43 0x5841a2834120fd 0xe8485682c70a8e 0x3a8482d41618032)))))))) (q (q (q (q (q (q (q (w 0x1cc0a0816d0a8e 0x2e0a1a0c379104a 0x175c0b0834100da 0xf7c1fe85dd0bc6) (w 0x647178371093e 0x42844de86c507b2 0x19644d3416185fe 0x19244ce42ff933e)) (q (w 0x311217fc2ff0c9e 0xfe21a0c6b71616 0x41dc4b643718ba6 0x26a430f8b5b13f2) (w 0xdc41ef89b50d8b 0x297c3a0830c9707 0x4166007814a9c5f 0x2e0e0b0887d1705))) (q (q (w 0x25ba82dc38112d1 0x16542d8507f8702 0x2bea850c9691c02 0x251c4da85950c3e) (w 0xc3257dc96d1352 0x64c05f50ab840e 0x16140488ae0a15b 0x540c9847f0a32)) (q (w 0x15141fd806f18c6 0x1462570c02d06ea 0xe4461850b188fe 0x26844c58c330626) (w 0x244c4b6894712b6 0x26dc85888a711c2 0x10e42a9816115c2 0x174c5c18b8b0bc2)))) (q (q (q (w 0xfec1ba854500de 0xb480383f90892 0x2e0e0e9893695c3 0xc1401d82010e81) (w 0x416c54a50b3860e 0x2c344bf50b5930e 0x21a85bc98d1346 0x3c6c750b99a82)) (q (w 0x14fc85685449b1f 0xc147f6803aa15b 0x42e40394fed861a 0x355a85cc13b028a) (w 0x94430650bb86ea 0xcf61ae833c84a3 0x253285ecd250671 0x425457050bf870e))) (q (q (w 0x43063cb833695c3 0x2702861c5e107f1 0xfe482f84492146 0x6144ac50c587be) (w 0x415c79f9054a18f 0x3cfe28c89b7201a 0x2202864c1fd0b9d 0x7ec182830d064a)) (q (w 0x432e01690069103 0x11242a2847f1e7d 0xfe41ba905f00de 0x154c01683df07f6) (w 0x38ba79fd0c52196 0x2b8479f48819102 0x18341518b049c5f 0x1b7c645857b0b9e))))) (q (q (q (q (w 0x5160a280869e7f 0x25aa123c2470c19 0x75c0e150c594d2 0x38be84a8e2ea197) (w 0x2c5c0088de91f91 0x366c5eb4de99d22 0x37a60078de897af 0x43364b388db12a9)) (q (w 0x193c4ac88db12d5 0x5744d750cfa19a 0x30cc4d489471316 0x32a412d82a9040e) (w 0x22dc03885db0592 0x151455a83fb07f2 0x5842bc8575184a 0x576016900715c2))) (q (q (w 0x5741fc85db206d 0x255c6f2895882bb 0x262c38289ae956b 0x238448989a115e6) (w 0xc544984705914e 0x22043588704862b 0x1c162a985790aea 0x2e5c55a8e3d1341)) (q (w 0x1b3482a886d0722 0x2e2c4db89f105fe 0x151423f87052162 0x10e41fd837500de) (w 0x5742f285e70892 0x154c570816107be 0x576717802d200e 0x57205ec0bd0075)))) (q (q (q (w 0xb4c5f3415da12a 0x42ec0ae470589c6 0x32a4456415d805a 0xb4c4ad49f1960a) (w 0x2b861bd8958956b 0x1b409f808904ad 0x2f9e100830c80db 0x3c09f824700e5)) (q (w 0x38f653489629c5f 0x101c5b78a430861 0x9a43394a4389aa 0x28dc3df42698cee) (w 0x15e46124337866e 0x3f22612c5410a8a 0x426282acf791932 0x433c366509597da))) (q (q (w 0x42c60c78542a133 0x42c285dd017136d 0xe044b350b1832e 0x33866708970a19f) (w 0x25a2868c0c10075 0x1644b550d380b2 0x435e32c90cea1ab 0xc2e52f87410615)) (q (w 0x416e36890d720b5 0x1acc62286192189 0x3d43a04c458d6e 0x31060f48c40a1af) (w 0x259c4b58a4312c5 0x18945d04a4392c2 0x261473e8988a1b3 0x2b6c42f87e316de)))))) (q (q (q (q (q (w 0x436e27187069cfb 0x26342c990dd83a6 0x39f673e89a31292 0x11242ee85e32146) (w 0x5741ef83f920be 0x438643f8940a1bf 0xfe2871c69702b9 0x438c86f90e58bae)) (q (w 0x38944af50df82ba 0x25c44d289b31296 0x178c2eb903e9c4b 0x5741fc85dd21c7) (w 0x43644a550dfa1be 0x439e1038304a1b3 0xbea712ce251371 0x25244ae90e98c9e))) (q (q (w 0x37a2875c9a31362 0x43b6044808b010e 0x2b2c7a0901d2015 0x24446c4acb988e) (w 0x40e858810291b3 0x5760ae869721bd 0x2562623d0410021 0xe1c4ad500b8c92)) (q (w 0x405442f8b36a03b 0x311a59bc9a9136a 0x2d2a80ac0110402 0x2d6a5a5c659110e) (w 0x301c5b74a1f943e 0x212442685930c4a 0x26aa3fec7fd0036 0x25244d189b11a12)))) (q (q (q (w 0x203c430883d20da 0x2e2c82b85ad13f2 0x342612a834e96b7 0x2562820c38712a9) (w 0x19244dc4f899f12 0x168439250b19362 0x437e1b18a1e8b43 0xaa2877c1d31291)) (q (w 0x38545d2421f843e 0x2e960e9831d0cb2 0x251c4d089a92176 0x283c63850f1936e) (w 0x2fac49b4a0f8c32 0x70a879c2cb12b2 0x15e44f850f58492 0x20d46f28842a1ef))) (q (q (w 0x80c00850f98036 0x37947c450fb988e 0x2d7c4d489b7176e 0x154c87b90f90aa6) (w 0x176c77d8d570a7e 0xf7c1fc837520be 0x131c2e74bb782ba 0x2d943248a6ca0bf)) (q (w 0xdc61b88bb694db 0x3cfc21c8c530849 0x3bea5dbcc8b02c2 0x3cfe0ae884706ea) (w 0xd3a87bcefb108d 0x95400890f9828e 0x3cfe6458e671e7e 0xdc60ae816106e2))))) (q (q (q (q (w 0x1ca87ec38712ad 0x14fc2a084930282 0x154c2b9907aa1ff 0x420469390f6a0f7) (w 0xc544c550f782ba 0xc561c7811b12b6 0xd440d480d71102 0x15e4008824f068e)) (q (w 0x10e485186df0aa6 0x179c2f284490896 0x43dc00a837102c2 0x5746128141028e) (w 0x428e0b086de871f 0x8048108a1f1351 0xd441bb82bd0552 0xf7c615824f068e))) (q (q (w 0x428c43e8c250282 0x57487b837102c2 0xafc15442bd871e 0x274c008824f03ea) (w 0xe3c15e85e11a16 0x5740b08c25028e 0xdb483342bda1ee 0xe3e87f8249068e)) (q (w 0x310c685c2ff0d99 0x217c42c8811147a 0x442b989c0a147 0x41b41a88347049e) (w 0x154c1ef900d2146 0xc1411281c2a01b 0x894623510183ee 0x4458f81f51912)))) (q (q (q (w 0x440418a85730a32 0x112c22485e70352 0xd0c1a885530872 0x542f28d5701ae) (w 0xe3c69385450282 0x5841b890f7057a 0x138c517422582ba 0x40341129010a203)) (q (w 0x5841c78d271aae 0xdc415e815d21ee 0x268432c8a10844b 0x16c21c7c9a9136a) (w 0xe3c4db500da1de 0x1164124834706da 0x43dc0b0853f21fe 0xe3e1b882bd02ba))) (q (q (w 0x287e4d68a1f1371 0x26a44a38ba51341 0x154c1ef8351136e 0xd7c63f8aac974b) (w 0x2e9c0e981e706c2 0x26a44a389a121e2 0x15cc45388e11226 0x26dc0ec8c47094e)) (q (w 0xfec1a38c5f0902 0x43dc0b083df174a 0x355c2a98371057a 0x430c0ae838f1a4e) (w 0x3aac84941d9844a 0x1842112c57b0292 0x342215ec5450686 0x3cfa1a1ceeb0a7a))))))) (q (q (q (q (q (q (w 0x7660ec815d02c2 0xfdc038806f1ff9 0x4394876437183b2 0x31540ec80a51df6) (w 0x2961b8816102ba 0x2edc2ba82250ff9 0x57462a83df014a 0x3e72052c37102c2)) (q (w 0x1a5c052853f0926 0x2960ec815d02c2 0x2940ae83750579 0x202c41e8d0e814b) (w 0x43b447385d7101e 0x212400d88430c32 0x349c77d83df106a 0x403c85186b2844b))) (q (q (w 0x15cc2e790571716 0xd1c1278011098e 0xf7c812822518be 0x8966938d570aa6) (w 0x239a15ec6e50db5 0xaf400d86191602 0x421b8c8351092 0x8942bc83711af6)) (q (w 0xf7c6938efb1aae 0x420427990fe844b 0x5740b08697044a 0xfda112c0a503b2) (w 0x349c2a28141191e 0x2940ae81d9044a 0x298c836906e82bb 0x1b34436886b1022)))) (q (q (q (w 0xdc65c58a1f05fe 0x43942a983df02ba 0x76411280a506a2 0x5763728c38814b) (w 0x294112c69b0db5 0x2b22052c1d902c2 0x261c4d382ff1752 0xe3e4ce89ad12f2)) (q (w 0x401c0ec86970149 0x2564720892e814b 0x418403941d99312 0x2b644ab43f7848a) (w 0x1a2a279ca3d0927 0xa741fb47fd8982 0x4c16187fc853b 0x91410f828487ef))) (q (q (w 0x25f47c589a0843f 0x20d64da89a90ffb 0xaa2421c4e31619 0x2d947c4484983f6) (w 0x238a473c6d10926 0x287e4d489af1bc6 0x1b32564c3510509 0x251c32c81d314f2)) (q (w 0x17844db89a91342 0x182c2a983df07fa 0x24b253cc0a507b2 0x17040f84ba5963a) (w 0x73438c87590df2 0x2024511854f1a72 0x21b443588711022 0x25f432c8ba70d9a))))) (q (q (q (q (w 0x244c4d489b71342 0x4c14388a711c2 0xfd42f5820f20f6 0xf245c58a790902) (w 0xf643058d570aa6 0x17062e983c9814a 0x26a44d78617143d 0x1b1c2e086ec943f)) (q (w 0x1a6403983fd06da 0x2941ec85450282 0x29e674385ce8b83 0x1a2a5dbc6c107ed) (w 0x2edc2e7829f0d82 0x5841e485d514f2 0x182c6ab83d70032 0x1c41ec869920c6))) (q (q (w 0x173a1e4c0a50b82 0x1b0612c868b8546 0x29e62ca86491ded 0x26dc4be89af0c2e) (w 0x17041fa83c91352 0xf2605283d90c16 0xdb410fc2bb043d 0x17942f383f500e6)) (q (w 0x2b2403942bb90fa 0x112422583f5062a 0x76c151829f040e 0x43242e78e3b0bda) (w 0x15d4009887d0576 0x640b083c90af2 0x35c6ab855307ae 0x15140a08699002e)))) (q (q (q (w 0x1b320edc0a507b2 0x287c4db42bba0b6 0x17061ef85530793 0x187c83b89f911c5) (w 0xf7c4b689b51352 0x2941ec860b03b6 0x23ce37188f28bdb 0x355c2a290650dda)) (q (w 0xc541a9896c9593 0x2ede2f38881062b 0x2edc2e782070629 0x2b242bc8575116e) (w 0x4194224844b11e6 0x318c763815b0d8e 0x17b42a28d57215a 0x5c0b0855303b6))) (q (q (w 0x76e05283d707b2 0x26aa18ac9ff1a91 0x76c29f444b8b2a 0x124a0edc0a507b2) (w 0x1512249c6cd0cb2 0x57400945eda0ca 0x1a6c1fb48b78af2 0xfde2ef85850122)) (q (w 0x4c34d829d1e89 0x5040b083f70ae6 0xf646ab88b70a8a 0x17741fe8071014a) (w 0xa760ed869703b6 0xfde1fe806f1b69 0x6e443688112141 0x5c1fb48b78576)))))) (q (q (q (q (q (w 0xf6414e81db0bba 0x34496429d814a 0x364bc8943130e 0xfde4718d291285) (w 0x415c43688f39022 0x415c5c585ac9593 0xf7c685886d1022 0x641ef8e8b20a2)) (q (w 0x23cc42f4bb787ae 0x178c2ec8aca91e7 0x26ac53c897e9597 0x48c2eb805094f3) (w 0xc1406b81030416 0x2edc35086a3060e 0x50471d8019002e 0x355c00985730a8a))) (q (q (w 0x15cc565855307b2 0xf646ab83df0026 0x40415183048207 0x35c1bb8123068e) (w 0x1c435086a30a32 0x31a2565c3fd00a2 0x175c0398b5b048a 0x5c1ef8acb07ea)) (q (w 0x2442c28e3b07ae 0x41040c28a7887af 0x41c482b90351f12 0xfd41938eec87eb) (w 0x40c1eb85e30bb2 0x182c0ed816107be 0x5046ab829d0aa6 0x40e05283d90a8a)))) (q (q (q (w 0x25fc4a487891265 0x584112810287af 0x2f344b0410383b6 0x6e484590d321aa) (w 0x4a1fad057208a 0x40f2565c5730aee 0xf7c83983f50bae 0xcd44138a1687eb)) (q (w 0x290c1c7903510d6 0xbfc6858f4106e2 0x178c2ec90711716 0xf7c565907307ea) (w 0x2342f643358aa6 0x415c53c89b086e3 0xcd48718370871f 0x2941ec860b03b6))) (q (q (w 0xff219ac103053a 0xdc66128c6300de 0xdc42f185d71cf9 0xf7c08183350aea) (w 0xf6430581db002e 0x1a5c29f829d014a 0x29605283d903b6 0x76e4de8103805a)) (q (w 0x174c4da83490d89 0x14e40b083df07fa 0x127c2a8816d03b6 0x15d41e4429d814a) (w 0x154c1ef829d1382 0xecc4ad429d83b6 0x174c7148de6866b 0x4a1b8c3df07fa))))) (q (q (q (q (w 0x15ec37184471ed6 0xa7441281030af2 0x5841b843c9814a 0x20940ed8539093e) (w 0x281a1b8c0a5053a 0x22dc4db43d986da 0xf7c1fe85d30bc2 0x2b2c1ec8553093e)) (q (w 0xa74412810306e2 0xf240b080a50a72 0xf7c597410383b6 0x170214ec10303b6) (w 0x76c14e85750206 0x127c2ee83fc8207 0x26320edc103014a 0x21841a48c4516de))) (q (q (w 0x16b440a89f9149e 0x175c3058b8b20ae 0xf7c2a8816d07fa 0x29429c8537093e) (w 0x1a5c0b0810303b6 0x127c1fe429d8206 0xd221e4c0a506e3 0x20921fac55102da)) (q (w 0x40fa1fac3f507b2 0x14643a083f50d2e 0x112421c85e30bae 0x15d42b985770792) (w 0x127c0b081db053a 0x40e08180a50a72 0x146a0edc5d707f9 0x425214ec03f0076)))) (q (q (q (w 0x40e48228adb1516 0xfd61c08ce08793 0x251a21cc1031001 0x2f0c223c9a116fe) (w 0x268419a89468a37 0x178428a851a866b 0xff42248da907be 0x146e052849f0206)) (q (w 0x179c264821f0025 0x5841b681470a36 0x151c41290631b52 0x127c1fd81030872) (w 0x379a10fc375014a 0x112455589bd07be 0x152c10f8da907fa 0x127c1fd81030872))) (q (q (w 0x10e434b8375014a 0xfee4088804843f 0x11242e98515165d 0x36a41ba83fd210e) (w 0x87c081849f07be 0x40dc0528439104a 0x29424f83fd0bb6 0x51c2a34439843e)) (q (w 0x1b7c21c44498026 0x87c0ed810302c2 0x26a2052c0a5093e 0x1122081c9a1168e) (w 0x924122803f083a 0xdda0b0c5470292 0x1c46ff41db84fe 0x10e62398012883b))))))))) (q (q (q (q (q (q (q (q (w 0x127e00987411cbd 0x145428e80f70a51 0x127c0a3854704e6 0x31aa28dcc8b1cce) (w 0x241a445c1a09e 0x12542a840099c52 0x27ec1a4854702da 0x11b403945ed8292)) (q (w 0x1b162a0853f0282 0x363a45bc41307b9 0x42ba4ded04f0332 0x28f4537901b114a) (w 0xe741cd80109383 0x29be2bc86d8940f 0x2b6a53cd09313f5 0x11f477d4a8b98da))) (q (q (w 0x2d6e80e89b69557 0x1b347c4864f2081 0xb3419c4b7f8da2 0x368419c4bb786ba) (w 0x4fc2a04bcd8f32 0x14742218516984b 0x20fc5cb8b468887 0x16ea25bc4ad096e)) (q (w 0x3c401d4c458b3a 0x3156415886e988f 0x318e07e8413007d 0x3c12634ca631615) (w 0xd841e04c6b83a6 0x12ce2598e7a98ff 0x16b2687c1a30b21 0x87a693c3f30c5a)))) (q (q (q (w 0x3c3a10fc3df1746 0x11c425242b38566 0x35264128fae9747 0x36a601b80350b7d) (w 0x31426dac24d00e5 0x16426f1c1e70cca 0x1f6426b4de789ae 0x3e7464090029bff)) (q (w 0xfcc24585ac9903 0x5dc39087d909ae 0x1292720c58b0b12 0x18cc23884db0a92) (w 0x397e25585ba89b7 0xf126c8c00f1b21 0x86a73ec0990136 0x11e445b4e87808e))) (q (q (w 0x26fe4df8368916f 0x2c046934ec79b3e 0x6842c64f0f8c5a 0x390279fc9c309ae) (w 0x1632720c8111012 0x5de4e184d702ee 0xd3c2bb8253001d 0x3d060a485ed14ca)) (q (w 0x363c23b909d0c1d 0x211a7a2c39d0736 0x2eba7b5ccaf1fae 0x26a430f89a11602) (w 0x3d2a801c947136a 0x401e4d089a90cb2 0x9347838d41108d 0x22dc81b8d4906da))))) (q (q (q (q (w 0x35062a990bb014a 0x1dfc4048b690fb9 0xfcc331878b0f22 0x7a416582fb1daa) (w 0x229c4ad8b5b066a 0xcd64a389a11226 0x19ac19a8f451901 0x29426d8d410856)) (q (w 0x363a3eec6990bd6 0x32040cc839b1916 0x10ac33587dd066a 0x1a646a080a509b6) (w 0x2de449843358bd6 0xcd4538896c89b7 0x17ac34c8d41128e 0xfac1688e08866b))) (q (q (w 0x740818ffb114a 0x27fc51e8447173e 0x1cf439b880f0efe 0x24c40688b1d0e72) (w 0x42ec22180db01f2 0xbec4ad81d3063a 0x244c47088a70bd6 0x26a432c8593128e)) (q (w 0x111e2a989a1066a 0x12ac3eec7db1e7d 0x29c669c85890e2e 0x229c215866b0a9e) (w 0x40c59c891311c2 0x21c44088b971012 0x2e9c36681e710da 0x19644a385eb088e)))) (q (q (q (w 0x40e4d083351352 0x26a432c8d1d17d9 0x79e4b689471342 0x1c5c5cb8de31385) (w 0x1acc7878ec710be 0x238445385630aca 0x53430a85931226 0x378c55b8176866b)) (q (w 0x2e5c51e88090fb6 0x217c42c88630e2e 0x10ac3598f0f1d8e 0x164c48988e1114e) (w 0x26d419a814d0c2a 0x320c2f589a1128e 0x5de80181030cd6 0x154c0f381410a81))) (q (q (w 0x18fc4128a7f0c66 0x2eba0f3c1770206 0x1b3443683359022 0x18cc4d4865903ce) (w 0x251c081861502ee 0x5042a341039342 0x322c733844882ef 0x3d9c00741e788f2)) (q (w 0x11c477544478bda 0x29fe53489608c7f 0xa12640ca6912cd 0x1452125c1d70496) (w 0x322c12842858a52 0x3506045847c9a3b 0x934783824b108d 0x154c28d90ba9bc7)))))) (q (q (q (q (q (w 0x18a28dc1030bc2 0x25f44d0851b0c2a 0x146e4da81030bc2 0x13fc27b80d31675) (w 0x203c520878e9677 0x21ac14a4e0987e2 0x1c843328e091036 0x164c1b4836b0e2a)) (q (w 0x20443f1878e852b 0xa54317885f0f1f 0x158c2b28f0f00c6 0x2ff214ac3f10b26) (w 0x73437c871901a6 0x2d0451184e909ce 0x217c40887e30ea6 0x25b41668593212e))) (q (q (w 0x2d0645388e11226 0x2d041b4862f1c59 0x17844be83f10a36 0x26d44d085930206) (w 0x26a47c589b48a37 0x26fc2a74b419342 0x25f428d8b40937f 0x13ea28dc1030bc2)) (q (w 0x10041ea4b4185ca 0x119c3db82d10df2 0x1c5438c87cb1a32 0x349c1b4836b039a) (w 0x164c4078a631446 0x3d047b5436b87e2 0x18c42186151316 0xf561bc89b512fa)))) (q (q (q (w 0xf54421cc9912d9 0xdac3f6886b0da2 0x25f44da8593103e 0x229c47089131342) (w 0x146c08185e10a56 0x401c4da436b8bde 0x2e321b5c51b06d6 0x2642c843d5824a)) (q (w 0x157c4b9451b813a 0x79c1b68de29c5b 0x16c20f3c2c10c66 0xdb640787b71aee) (w 0x2e341e181a30261 0x1e9c120800106a6 0xb341a9836d0672 0x238445385ef0a56))) (q (q (w 0x97c2f0897d07e2 0x13da120c1e712da 0x20443f185b11aee 0x1dec15c82410f32) (w 0x1fc4e187490ee2 0x19ac36586650e36 0x244c47088a7041e 0x158c12f859307e2)) (q (w 0x20942f0897d0aca 0x1d246ad42418aa6 0x6b437d82e701a6 0x3144057869309ce) (w 0x1e5c2d884ff09ee 0x21ac40887e3172e 0xe042c986cf10da 0x15940f3896d0482))))) (q (q (q (q (w 0x2384453852b104a 0x17844be855307e2 0x211c060851c815f 0x11c413990b91a3a) (w 0x2bc78685410a7e 0x154c31981030bc2 0x2be80b89a106d6 0x9064128537210d)) (q (w 0x20ca0f3c1e71a91 0x13fc268858b02a6 0x21c43f180a11012 0x97c64c886d10d6) (w 0x17bc358866b104a 0x54e1f88913114e 0x150409283811719 0x54c421886b0f2e))) (q (q (w 0x2bc1b581e712da 0x54e08185e112fa 0x3e8c7ce8c8b1379 0x3bfc7b541e78c66) (w 0x11c45d18efb0cfe 0x18cc052824103ce 0x18c2120c84303cf 0x1d4c68c883109a2)) (q (w 0x238445382cd039a 0xfc451185ad04da 0x21b443888091022 0x54c0f3896d0482) (w 0x2bc4d0897d0b26 0x40c2f0866b0bde 0x121a057c36b0d62 0x58428a41539c46)))) (q (q (q (w 0x38a41a385290a76 0x20941bc8b5b1f1e 0x38220b0c5491f46 0x21b443588111672) (w 0x262a0f3cb8b114a 0x363a120d01713ea 0x14e42b9857707b2 0x9041c0896d02c2)) (q (w 0x209412f81e706f2 0x268448988e1114e 0xa120b0c9a912fa 0x9061bc8b5b1f1e) (w 0x90455681d503cd 0x229c85d853f04e6 0x26a44d0891311c2 0x5864be816107e2))) (q (q (w 0x238c0d686231675 0x20443f18b391446 0x58462b8ba710da 0x244c47088a71716) (w 0x25f41f889a91342 0x40c2f0836b015e 0x23844538b3a82c3 0x238c0d686231226)) (q (w 0x20443f18b391446 0x154c62b8ba710da 0x25f45c583f102c2 0x26a44d081030bc2) (w 0x348c3db40af815e 0x2d82081c80f0efe 0xb343864161818a 0x79e1528348835b))))))) (q (q (q (q (q (q (w 0x206a120cf6f0282 0x13a4441426d8206 0x16c451f8910850b 0xdae126834c85cf) (w 0x379a057c0af136d 0x1c5c39087db0342 0x3fdc37843d98e2a 0x263229cc7151a32)) (q (w 0x419a318c989030a 0x2074876477b815e 0xb345e648319182 0x427a421c38106a6) (w 0x26f6412863b8c76 0x2532556c84f1f05 0x21ea409cbed1026 0x87e2c9864f043e))) (q (q (w 0x87a43dca3d16fd 0x3dba10fc6730996 0x87a5e6c141190e 0x21bc4088b971082) (w 0xa44672421f90da 0x2a841e883390362 0x1d4c05387971536 0x210c423886b172e)) (q (w 0xe041a982cd17da 0x2ab47eb896d0496 0x20942a589bd04be 0x17bc3bd85e70d8e) (w 0x193c2c988e1114e 0x92e05789af1342 0x1d4c51082850b59 0xb345f6886d1022)))) (q (q (q (w 0x5342a58bcd12da 0x1bb412586150c72 0x164c48988e10ef6 0x2bc4d789a10c9e) (w 0x10fc1ee88468497 0x11c431f8ba31df6 0xa160528fa30a92 0x1dc40f88dfb1221)) (q (w 0x6c414886fd0eb6 0xf4484683390172 0x1d4c3cb8a9b1542 0x21b44358781172e) (w 0x25b41c082cd17da 0x193c2c988e1114e 0x2e44f582848173 0x26844d7824b06a2))) (q (q (w 0x179c10785e50bde 0x2d6a05cc77b015e 0x22942a990bb1a0e 0x179c025821f18ae) (w 0x185c4d082ff0bca 0x2bc4d780b91352 0x92e69c8882843f 0x204440482d11442)) (q (w 0x138c4368871145e 0x405c4c58a1f1a16 0x26a430b821f0a42 0x238448989a1135e) (w 0x87e05785e50172 0x33aa142c1490115 0x10fe27183d199ba 0x164c51088830b59))))) (q (q (q (q (w 0x1b1e349856e8c7f 0x28845898d7d1106 0x203c520877f0142 0xa2c32146ed863e) (w 0x19d46a981830092 0x2c74088858b1536 0x200c40d883d10d6 0x238406886ed0e72)) (q (w 0x69418f864f1226 0x1dee3d788a48c87 0x185c4d0820f0c85 0x87c49880b91352) (w 0x179c2f2842b135e 0x32c44140af815e 0x2be05789b68173 0x194c3368dc31385))) (q (q (w 0x31441458674843f 0xa2e4ff88410ca6 0x26322f2c0f30075 0x1b40a545e79c7a) (w 0xe84657808880db 0x25cc27181ac8c87 0x210e00b847c8f5f 0xce44dec6151b41)) (q (w 0xd5c53187971cd2 0x287e5378d8e93d7 0x256a556c3a7074a 0x6bc29c4ba39882) (w 0x139c19d833902a2 0x13dc27f862f0d26 0x1f8c1f88a2300c6 0x20446938859146e)))) (q (q (q (w 0x14e62c986b710be 0x3c141ec81a30425 0x129c64589a91ff6 0x256c1d383a51b1e) (w 0x17844a38c411b3e 0x19ac1bc853912fa 0x1e3448988e1114e 0x1c2c4318809172e)) (q (w 0x217c4088d2710ca 0x164c4b683570d6e 0x1622109c67b136a 0xf6626b86df0aa6) (w 0x2b416c86f50fb6 0xfc41f5870d1466 0x262c5b784e316c2 0x229c335821318a6))) (q (q (w 0x1fbc3f1885911c2 0x349c4318809172e 0xd5c35b885f1022 0x84e4da859312da) (w 0x256c3ed8aad07b1 0x2b416c82d30dea 0xfc41f5870d1466 0x262c5b784e316c2)) (q (w 0x20246938213214e 0x20443f187ef172e 0x1adc42f885910c6 0x2384453866b015e) (w 0x26d41ab89a10b26 0x320c645421392da 0x1f6e50280ae87b3 0x30c25e6c633209d)))))) (q (q (q (q (q (w 0xb4c3ed85530622 0x229c1bc8aad12b6 0x26842c9891311c2 0x1b8c853898b12da) (w 0x84c43e80af0426 0x2ebc4a34213815e 0x217c4be88110bc2 0x26a430f8b0b00c6)) (q (w 0x26d44d0867b1916 0x84c1d083a31b1e 0xe8c6c78a6f015e 0x1b7c05782130742) (w 0x19ec61c47db815e 0x7244a34c419cce 0x20442f08bb51e0a 0x217c4be80b302ea))) (q (q (w 0x34fc281858b1e46 0x229c2718b0b13ea 0x187c4c585931226 0x268463488030fda) (w 0xa1c2ba8553136a 0x1f6c6158c411352 0x287a0e4c0af0426 0x1b8c36e83a10746)) (q (w 0x30ac1d0887c8fb7 0x2bc10981c90fb6 0x84e24a85468393 0x1f6e0c3815b20b1) (w 0x287e1d185ed010d 0x1b6a5d1cba31341 0x128c29f4aad955a 0x31a60e486ee9883)))) (q (q (q (w 0x267a643c4711ffd 0x447224ce5939e 0xd5c66a4ceb801e 0x482685c6b30d6e) (w 0x2ba691c18b032a 0x21a2634cc690db2 0x166c64a4d2788ee 0x151c24a8540992b)) (q (w 0x1b25ffc0c117fe 0x18342388e2f04a2 0x150478689d51eda 0x1b7c35f86bd1b76) (w 0x2482036c0af0db2 0x28a409842519626 0xa240b98d4c9453 0x151a144c3bf0782))) (q (q (w 0x23c00b84730296 0x3536047908488e7 0x20ea6adc1a51259 0x262a6bbc2b10ca6) (w 0xdec7f14d3b9a76 0x36ee16983571cd2 0x18fa6e1cc1f015d 0x1b46344bc39786)) (q (w 0x39406589f280db 0x49c1688fe493e7 0x17c380800706fe 0xf342548e7b0fa6) (w 0x8f43398c950912 0x35dc15a88411056 0x20ec4308b37141e 0x229c4da8e6906ae))))) (q (q (q (q (w 0x191c2c9891311c2 0x370c4d486171342 0x7244d7896d00da 0x1e745c6483b8a56) (w 0x49422c8c95105e 0x268441d85410a7e 0x1b460d89a90c2e 0x2bc0e4896d135e)) (q (w 0x2be06980b880db 0xdec65f483b89f2 0x2cde39c8b1c941f 0x31a629f8f7d0a8d) (w 0x370e4c78659130d 0x378e28a827318d1 0x310e80c8a4b1885 0x27d2581c61f1605))) (q (q (w 0x2c0c4c38de78abe 0x4252581c3f11886 0x145a32cd0b50cb2 0xf9442f4c439bc6) (w 0x2584700892315b6 0x6e444688f9118e 0x177c2ee8c430a46 0x24f21f2c06d141a)) (q (w 0x379c4b04de389c6 0x233c29c4de792c6 0x2b5c704c89511fe 0x365a56bc3570702) (w 0x6e46f34e2f9c5a 0x177c2ee83e51c8b 0x2e521f2c06d141a 0x24f4763c31d059a)))) (q (q (q (w 0x28342ef81b89dd7 0xf961f2806d12de 0xc4c4c78d7512bd 0x1e245ca90db126a) (w 0x252c166835d03a6 0x164c4dc89710bbe 0xf942ee898107e2 0x365a1f2c06d141a)) (q (w 0x3a348704b95a036 0x268c03685df12ce 0x404c4fa43e587ca 0x1b24318818512f6) (w 0xfc474e8d0a9d1b 0x41ac5884e9d92f6 0x26243e489729df7 0x25841f88a429dff))) (q (q (w 0x26c460a897e9487 0x25c260ac98d09c6 0x3bec4c04f0fa076 0x260277dc625030a) (w 0x6144ee4f3f87e2 0x1a9c36c49dd9df2 0x38b45e34f459886 0x3d167a2806c9ecf)) (q (w 0x3dae17f86471359 0x24d27bec3e5207d 0x263a3f3c98f0fce 0x26cc7cec981121a) (w 0x19127f1cc151d1a 0x41fc65f4fe58946 0x3ffe4dc89331fef 0x193c4dc500392de)))))))) (q (q (q (q (q (q (q (w 0x27741c750079362 0x26ca4eed0571df2 0x61486c4ef9a1aa 0x403e77c90391e1e) (w 0x150429f8273211d 0x405e1f88e10a023 0x178c3508c431fc5 0x3df61f2806d1efa)) (q (w 0x21644088b110f5d 0x18942c98e6910be 0x1ebc03189608f5f 0x305477f8e9d0c4a) (w 0x25ac6b989449fc7 0x40961668752a03b 0x34ca81ac59309c6 0x217c81a8d33859a))) (q (q (w 0x40d631285e31cd2 0x189481a8f131271 0x374281dc5e3203a 0xdf410d8a3310ba) (w 0x27fc56887a706fe 0x1df43bf8a810ec6 0xc7415b83530f06 0x164c27182cd10fe)) (q (w 0x26c44a4898d21de 0x40ec4b788e5122e 0x1d8e7f1842b0bc6 0xa7435483a51b49) (w 0x105c20986d90e82 0x147c07e80ff0a2a 0x36960368f450886 0x25ac8168ccb1289)))) (q (q (q (w 0x36943b14dd18b26 0x1d8e7be806d07ca 0x290a6d2ce9d1311 0x30541f28da50f5e) (w 0x40d46e847af87ca 0x290e03685e31dea 0xc4c0f48a5b1db9 0x290c4b7894912ba)) (q (w 0xf9403687af0bc6 0x24da3d7c7631866 0x20443c68baf167a 0x40743128e6910be) (w 0x25ba521cc331dea 0x110c06d8a4310ae 0x1d8c3d78f450bc6 0x1d8e1f2806d1efa))) (q (q (w 0x1ebe2038ba91541 0x40ca42bc1cd0511 0x3b52521c741001e 0xfc4041485590aa) (w 0x1f8c0dc85e312ee 0x1b4534885f1022 0x259c4d183e5133e 0x32c72940838ec6)) (q (w 0x305648689a29753 0x178c4bb8f45130a 0x29a442f878121c2 0x259c1f2899f00da) (w 0x20e3b180831346 0x219a1f2cb251819 0x34544c347638c2e 0x2c9630b8b7290cf))))) (q (q (q (q (w 0x30d26d2ce452089 0x37464c0894b1abe 0x13da665c5931995 0x6e44b34e459bea) (w 0x3a765428bfc9ca7 0x135406881a5150d 0x3b764c0893507e2 0x26044a587891269)) (q (w 0x394c8748ef89deb 0x3be60dc8939129a 0x3a4a7a2cf89205d 0x3fac4c34f7d81fa) (w 0xfc47224fe3927a 0x258c65f8926a03b 0x1b434b8082a06b 0x20e1ab853880db))) (q (q (w 0x390a81dc55f1b2d 0x357c534859305a6 0x221c56e503d92be 0x25c44b7894d207f) (w 0x268c5ca89a4a0a3 0x41444b14b9592ce 0x3822828c88d11f2 0xfc4722835709c6)) (q (w 0x4072704ce2f0b26 0x357c4c090598b26 0x25444438e38a0b7 0x10f271cc88911ea) (w 0x2194493870b0632 0x38e46cb8a690abe 0x1c14499443d8702 0x10f44ae898d203e)))) (q (q (q (w 0x1c1681e89b8887b 0x28a271ccf171245 0x289c3328dfb1a6e 0x31e436783390676) (w 0x28f451b84e9114a 0x217c42c87810ea6 0xe046198adb06ae 0x24d2513c3811ca2)) (q (w 0x36f46404a29997e 0x268c4d290cf1256 0x1f844914dbd92ce 0x258c2928e389e2f) (w 0x38e60dc90451b4a 0x25fa704c3811c11 0x38244c6901f13ea 0x138c67d4e09a0b6))) (q (q (w 0x33ee56d885f0ea6 0x263480f87e11265 0x164c82dccfb207b 0x41861668e0918ce) (w 0x379c2af8c671e2d 0x3c5e830896312e2 0xa546cb4e399c72 0x22ec49288ed126a)) (q (w 0x217c3f1872b170e 0xa567ff82cd15b6 0x2b6c7ffcaa30051 0x25bc831c92320c3) (w 0xa5628f8523052a 0x32fc70f4e399c72 0x259c4d290cf172a 0x221c7204e1f9c72)))))) (q (q (q (q (q (w 0x10ac42f88630abe 0x258c46386630cca 0x369456d888d11f2 0x6e482283c90b26) (w 0x369678b83c9a072 0x26e44af8ce11801 0xcac1938593144e 0xba2513c30f0372)) (q (w 0x35d41958c331c02 0x1f8c3c080291246 0x25bc56d836310be 0x36c187852b144e) (w 0x1abc6d28a278a2e 0xcac6de4da580da 0x1abc1878da51ca6 0x3696335806d1c3e))) (q (q (w 0x38ba70fcb871269 0xb3482d4ad795ae 0x38e61668b869c5f 0x164c7174e41926a) (w 0x8c400c81dc9e2f 0x114c26c86830852 0x1c12341c04b1c6e 0x382221ed051087a)) (q (w 0x1a0e0dc82cd0d06 0x1fbc6048d7d1d9d 0x217c332838b0fc6 0x221c56d86cd152a) (w 0x25c44b7902b0abe 0x1c1644688f912c6 0x200438286831e2d 0x19ac036869d0d3e)))) (q (q (q (w 0xbba341cda5083a 0x20443c085b309ea 0x2b6c1ab8f2310be 0x18546fd84f5859a) (w 0x19943a4860d0ede 0x31e45f68ac10262 0x1d4c51e8a3709d2 0x2af442f88590466)) (q (w 0xb342f7852b15b6 0xe0472883810b26 0x1dbc70f89b88edf 0x1dbe0dc82cd1912) (w 0x32244a68e011221 0x1e0401489231aea 0x2b6c1b1885f0fc6 0x5ac0b3876f12de))) (q (q (w 0x125423e8551029a 0x145c785841318d2 0x1a7434f8c430a2a 0x2552341cda50d06) (w 0x145c6ba80db1802 0x217c3f1869d1e4e 0x26948678b951902 0x1a0e6d286831346)) (q (w 0x379c704869315ad 0x164c71787049583 0x390a56bcac10a4a 0x357c1668adb0b26) (w 0x19f43064c0192e2 0xcf42148233089a 0x3c340928477059a 0x1504400853f0e0a))))) (q (q (q (q (w 0x216451e8a370cb2 0x2b5c3578adb1582 0x1a0c335806d1802 0x326466e886a867b) (w 0x164c560c4e30cb3 0x25bc4dc898d203e 0x248a19ecb95067a 0x115c01489390096)) (q (w 0x1dbc30a867d175e 0x5340ad847d1a3a 0xf6c261829d00de 0x3194060847f031e) (w 0x1504400853f1886 0xa5435785170a2a 0x2b6c42f88110fc6 0x30619e868300da))) (q (q (w 0x294c2a0879707a9 0x35d4291895d0622 0x41fc1668cbf1266 0x1a0c060896f1372) (w 0xc4452940c1867a 0x35d4291895507ab 0xb345c38a631256 0x268c4d290cf1902)) (q (w 0x30619e80c112ce 0xf24193832b0879 0xf263a98d64867b 0x304335833d1729) (w 0x30414a8a26867b 0xcac499443d867a 0x294c4aa4683997e 0x298c6ba85231866)))) (q (q (q (w 0x26948678c811b7a 0x10f43b7c30f1346 0x115a060c0c1067a 0x149402588011702) (w 0x2fbc608885e867b 0x6142af892f218a 0x3a3419e8f0f0c62 0x289e1668f2c887b)) (q (w 0x26cc4c786250b26 0x310a21ecf0f087a 0x2b5e0368523067a 0x26e44c6901f087d) (w 0x140c6a98cc6887f 0x261480d84e31e5a 0x35a25f7c9a5113a 0x354c17789c3039a))) (q (q (w 0x376456b892b01a2 0x235c44e8e5318f2 0xd743c089a5120e 0x20244b382cd17de) (w 0x1fbc42c8a3d10c6 0x1894672885f0fc6 0xbbe06089a3133e 0x304807806d0879)) (q (w 0x30437586af052a 0x148c499429580da 0x401c2c98cbf087e 0xa544b789b920fe) (w 0x1b406086eb0d5e 0x61470f429585de 0xc9c1958c331e8a 0x1a0c80742efa01e))))))) (q (q (q (w 0xbbc4b789b920fe 0xbbc3b78b9485df 0x2834060c0c1052a 0x3bfc19e8cfa852b) (w 0x1d4c81584e31a66 0x13e2177cadb10be 0xb344b58a7305ca 0x1f8c40882ef0d26)) (q (w 0xa540368adb10be 0xcf487042ef8b26 0x30543c0892b12ee 0x261442f82cd170e) (w 0xbbc4b3899f19ca 0x2492177c29500da 0x1f8c014892f1622 0x1f2453f443d9022))) (q (q (w 0x148c21e885f218a 0x30414a89cb1886 0x38e4495443d85de 0x148c21e843f92ce) (w 0x30417789cb1886 0x1040604295852a 0xc8400540c1852a 0xffc265844c8017)) (q (w 0xb4c18c8b3e852b 0xc860b3819a85df 0x357221ecd4d0dbd 0xd4c16680d1063e) (w 0x1dbe19586ae8d07 0x25c23e4c5251ec9 0x53fc9b91c82 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526551707802),(5,45084876021785),(6,70730056554731649060651064),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169328549060628),(19,1148524568480202803),(20,22818037785),(21,132506654793897),(22,14832672962),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,140204444532860),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(44,11275329595),(47,15089778950057228369924),(48,130306960498860),(49,68726725337161),(50,1396146674501730326),(51,960734560577722748041900982276),(52,188022595969046),(53,2194800032385321308686015562851482927395126465505192361988),(54,1049465171914481850),(57,13691617436),(63,14942214005766452543494),(64,170432825581606),(65,309516142354704035801188057092),(66,68727060840521),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,22817759252),(74,75263602201309745218134152),(79,792373507637275007030577659936),(80,27985281092),(81,210015244574799),(82,129758010237125),(87,310768716663095302),(92,2545817330752703037446),(93,126033542186047456325828627),(94,106663500767381),(95,102265185853589),(96,9298280535915566424250),(107,10470203538),(108,10470228117),(111,210562785665046),(112,12618144951404268347417),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(119,873787398823288983),(128,819742003801809042),(129,1878054924441763876),(130,963870386419851410),(135,138665908974827849842021269512),(162,986394981894971547),(169,4036884103174352600383045021661798129329340455),(170,1441185969377509405),(172,15384854791045540691988),(174,1148554810351902895),(176,22818234455),(187,999919527357014173),(188,140202431078590),(192,115465033918152339079446559),(194,69827377897575),(196,188574767702071),(212,10805821596),(213,10805821592),(214,227055728476219),(218,1540282755446136857),(220,17047027771),(221,126034132481866612198375459),(223,102266259726501),(227,900812292034797608),(228,1117025214377279707),(232,188186834760201105790816354310),(236,8855401025766601654366),(237,138551150026908),(238,11544076450),(239,11544101029),(242,1612349146650714147),(243,846779546028302490),(248,10846928735012546469922),(249,10847144907794660253730),(260,819750800968704162),(261,1035923583082487970),(262,1035927981531652258),(265,999920628009640090),(267,162730472685576),(268,68727060914249),(271,7951576108575361786147478660317190),(273,65289669010055928265121957),(274,140204444557502),(288,986391685037940893),(291,129758144094381),(293,106388940424741941231616006),(296,1531323939065315382),(305,117658147291287),(307,11216124833512066236456),(308,1657386792661942317),(309,1441185969377484837),(310,1616846146054275108),(313,126457461932231),(314,70730388551099426396192927),(322,8080606256072827879579),(324,3568263526443546791099684667418792828747341842),(325,1914091971288031279),(330,8560262138234816569415),(333,128452426897000134244384806),(334,8191327264457073377426),(343,7969822186296669437973),(345,11806479191216153272361),(348,11216124826914795126824),(349,14094366441083222614110),(350,140204444623038),(353,97318457409704),(354,131953275027628),(355,131953275027624),(356,131953275011240),(371,441390150904635428),(375,1396163717200535577),(381,572017632728244265),(383,1080992568865448047),(389,7600914343464887763102),(394,1914121659377082471),(400,67103537305263849730162838),(410,231454446247977),(411,99436436329816806195019802),(414,5111783786803894532259086092017817),(416,208922914275453),(417,71335294331400890976002211),(428,1387141124581597225),(436,25502392365),(437,1058449279075852442),(438,126045016277057177403834372),(440,14832697541),(441,16912982202),(442,1663173),(454,118477608298068373619736582),(455,9298240005716466196604),(459,115463853326510728799469599),(469,139650796044470),(470,1040435979809480854),(473,56629412683817),(477,13577312604386650169377),(484,68726054076466),(488,4685968444563615531067),(489,3652793136153727483908),(490,125736255201705019729961010),(491,9298059825444266410034),(492,1085496717511090332),(497,227057674674231),(498,33618105931668107580545804434749726726942244257796),(499,462796979918535004008360628671263985942532),(502,1044962120431952041),(503,10940022933),(506,1144016572147818555),(507,1603410121479520324),(508,13423386818),(509,2924897),(510,13691846853),(513,106397868842560290361507872),(518,12027664488512367419458),(519,12027736546106405347394),(520,986402131338100931),(526,16913244333),(530,963883583378350274),(531,1035941177416278210),(532,1035945575865442498),(534,1927017100693637863179502787624964),(537,4685981958111276548134),(540,986399931912011934),(541,77078208559971686550274263),(542,1148539964663218358),(543,1035930179078168678),(545,1049460773398061206),(547,5111716931693953180404876351537299),(548,67103463590368790980288686),(549,138554169589859),(569,8191340770857976283292),(575,102265051635863),(579,7343049350197241128486661276581930),(583,15680218895398507987012),(585,14094366414690983927902),(591,69521425950597087592038558),(598,1657386792527847503),(599,210015244394575),(601,12175278980096028401733),(603,38387564223372725196677199),(604,1540292101295194191),(616,193520355352649),(619,12396716465226540220488),(621,193530690732126),(622,114912791199944),(623,131955422773452),(624,8191340768108593004690),(631,1540282755445858323),(632,14647124667723489001476),(633,15238064547260976152670),(634,563009333626363940),(646,56831109137904124992277285376623132694),(653,2883601),(662,2535573579910046760885642171220018),(668,2535556238169735465810572362170372),(678,16913244378),(679,23891632173),(691,1540287703517159503),(695,169328549183517),(720,17780432595306561345418996226648489988),(730,23891640325),(736,1062978717293699247),(754,968380583385440407),(755,1711506411228708950),(758,9298158932676165722259),(789,1711436585461317677),(792,9298239994716450775126),(796,139104127639708),(797,139103993028781),(798,56493771962711792333906370367485689860),(799,107598382906308073802039302),(800,138554573168874),(801,9408897930169482076306),(812,572011035054719035),(819,562167573919715776909369585446283225726982),(820,2555858464789129534723152861593606),(832,9298212981914779746415),(833,5838954521),(837,127006881996971),(842,237501088940082),(864,8634116666873188016290),(866,8191345281054673428652),(867,169330361171997),(883,117269973957713831009583108),(886,15385071002860048744454),(888,14351864145614343290884),(889,27985420396),(890,14499438098204019703812),(891,14499451609002901815300),(892,14647012050793696116740),(893,14794586003383372529668),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(897,3416189),(898,76776087668414684563562554),(899,53881573244964),(900,22885146684),(901,3547457),(902,227055728476210),(905,3252489),(906,14315015698961427202052),(907,14499483139698522718212),(908,14610163604140780027908),(909,14794640053176776130566),(910,14942204997467551956996),(911,15495535255487798001684),(912,14351918195407746891782),(913,28685404098480700806667736711743037053865964994566),(914,14610172612439680614406),(915,129660651731338809508601876),(916,124825206662251983023669283),(917,2785285),(918,130869835760325128897200163),(919,3186967),(921,3252503),(925,3449113),(927,3514649),(928,113261375897751),(929,3186971),(930,3219739),(933,129660910084843282132140099),(934,127243058445614023782727747),(935,15495751454661412470852),(936,233103042428978),(937,231453774987314),(938,235302065684530),(940,3252519),(944,3449129),(945,572019282264178729),(947,3547433),(948,3186987),(949,3219755),(951,9445854489604351402137),(953,3514711),(957,38387342839901100647579680),(959,3416373),(960,3449141),(963,3547445),(964,40135530192921),(966,3449143),(967,8539137102357337286597353924509700),(969,3547447),(970,1391646373677776938),(971,3416379),(974,3547451),(976,122106156644342787438133278),(977,106663500726277),(981,76775645018612314307281021),(983,572019281995948105),(984,3383643),(985,3514715),(986,3416411),(987,229254751731762),(989,3252551),(993,3449161),(994,3481929),(995,3514697),(996,9187383865151929393300),(997,3187019),(998,3219787),(1000,10441334570166161858626),(1002,106663500726289),(1003,11806479219253901189161),(1005,927843789497966747),(1006,65139311478968344594996289405074931718),(1008,6308945945),(1009,3449173),(1011,76774685436608916901789746),(1013,23019110432),(1015,3449175),(1017,981891382267494490),(1019,873800593164091450),(1020,873790697559441448),(1022,1117019164847874155),(1023,927837191354384408),(1024,138553365061829),(1028,3514721),(1029,900826588974825544),(1031,3416421),(1032,3449189),(1033,1720477324451766382),(1036,3023207),(1038,855785096552456355),(1039,4685936919366223913033),(1042,139103053766828),(1043,3416427),(1045,3481963),(1048,42208100627671939210226836489121489065),(1049,2515296122368746694291070814126084),(1050,1135043461244567752),(1051,59380205314121),(1052,129758144192675),(1053,12544155303227573796870),(1056,3481969),(1057,1053955576194228371),(1058,2810167),(1059,136352462291090),(1060,7010587003510207103145),(1061,873798394140835894),(1062,963876983758012502),(1063,16107577515),(1064,1400997),(1065,1540278906820091926),(1066,2287666511907643588646),(1067,3568263526443546791099684667418794478014783506),(1069,28186746940),(1070,1441184869328953369),(1075,12618626906386405867542),(1076,15772237997),(1082,1058466322244468931),(1083,175934678728729),(1084,11806425146921314607145),(1085,124830962902190273361600606),(1086,140204713058494),(1087,20670013481),(1088,64685132263725575039074459),(1089,2545817330752501710854),(1091,948300458099564533265366908932),(1093,1441184869865873447),(1095,1540300897656692758),(1097,636374026533547846395690778760),(1099,1441249191698858040),(1101,68723436617769),(1103,1387141674337361955),(1104,1135039063264952522),(1106,1720444883825385534),(1108,101167351193623),(1110,127006613454994),(1112,1603321603276742676),(1113,17613853160288775911932482322849480708),(1114,1396163717401862169),(1115,8670956121172873871555),(1116,563012079788163113),(1118,129758144110765),(1120,968378385838825619),(1122,8043600154838470156311),(1124,100066833662009),(1126,1004420376862843026),(1128,1157557611157856458),(1130,9371950409822120460434),(1132,139652943757487),(1133,1720444882952609847),(1135,131957099831405),(1137,195720318378052),(1139,115461787800179096280883294),(1141,1720477324451766366),(1143,1387141674270343193),(1145,1716000112163782724),(1147,14056927923913879904297),(1150,1148520721666203814),(1152,27985109060),(1154,981897980142665818),(1156,193141617416390632146481496068),(1158,68727060750409),(1160,169328817659940),(1162,169333179736100),(1164,11437553315291949621286),(1166,1540278906820091974),(1245,972895730301067417),(1246,15771476011),(1247,8389484589),(1248,15238064573655093862462),(1249,14462598659850004201478),(1250,1582191371073917402547305542893572),(1251,3456755715068729765043245875887660757487321092),(1252,986402131136774339),(1253,9408961005855381840073),(1254,25502392428),(1255,25502392433),(1256,10805821589),(1257,1148538865957069002),(1258,1148547112361484495),(1259,3383607),(1260,1720444884026581023),(1261,1541626551262151142884897198227460),(1262,76776087785534671073902695),(1263,1062978719374139562),(1264,1541626551262151142886546465669124),(1265,1612350796187099174),(1266,145655974592827369775372087065332959723524),(1267,586854611093760847591421329563),(1268,129205368479914),(1269,15385642972109836083250),(1270,10330505466592283009044),(1271,441402795825184788),(1272,8523323612441722732690),(1273,26296424243130092193464339),(1274,56631157776457),(1275,138665908974841367788668502024),(1276,3481957),(1277,999920078253678739),(1278,140202162479263),(1279,3481959),(1280,2941239),(1281,2089303614319446410256819423412228),(1282,140204713058526),(1283,927846539149631651),(1284,1067474072664383642),(1285,1630363545428901930),(1286,140204444623070),(1287,3959873561),(1288,68726859587658),(1289,1630371791967707210),(1290,1121523314097201315),(1291,1630365194897940522),(1292,129206173786275),(1293,1342104578082299938),(1294,1769969080590188548),(1295,631425590553520425547173478559),(1296,195720318345252),(1297,195719647010852),(1298,3383655),(1299,563009333626593339),(1300,1143997876692041787),(1301,1121523315238314150),(1302,1040449724912836774),(1303,4685954936513512489010),(1304,3137879),(1305,108211478892380371997573199),(1306,3121463),(1307,3383611),(1308,195719982514212),(1309,1148538315932745878),(1310,3383679),(1311,2924853),(1312,3416405),(1313,65289595146506343321641096),(1314,2793753),(1315,369328158551719956),(1316,369325959125696537),(1317,2924885),(1318,369335305377226772),(1319,3514709),(1320,209465488818238),(1321,1030031402612367521627907743794),(1322,210015244476475),(1323,229265087856874),(1324,12618716999275512823830),(1325,20871340073),(1326,1873541430350741512),(1327,113261375971486),(1328,27985420348),(1329,3416445),(1330,1058466323385409690),(1331,138551150084245),(1332,25502392379),(1333,22817726469),(1334,4685981960860928294960),(1335,140754602909903),(1336,479136183723357036771164896127164944007172),(1337,1603350194404778020),(1338,210015244378174),(1339,1144036913717887150),(1340,8117553783566612283539),(1341,2629943),(1342,230905831211037),(1343,1144052856300699774),(1344,2287666511907308044324),(1345,113262516822174),(1346,3137877),(1347,43985028775956),(1348,1116993324109840424),(1349,2809981),(1350,2531609),(1351,3137889),(1352,127558852731081),(1353,140754602877135),(1354,210015244443710),(1355,1148521271623344282),(1356,127558852468905),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121493),(1362,27985068067),(1363,1715904447135498260),(1364,23891599365),(1365,579422437386238531228627591315),(1366,1153061708984180919),(1367,62129319895113),(1368,562982942528651300),(1369,1860056472475123774),(1370,136351656140851),(1371,1720444883556876367),(1372,986392784549527699),(1373,860289795624386711),(1374,562984042241605674),(1375,2892117),(1376,572011035054759995),(1377,210019539738711),(1378,231455721185302),(1379,208915598811195),(1380,14131340999524714086468),(1381,1004423127856865454),(1382,495455339551465542),(1383,16107839691),(1384,3383639),(1385,423386199232135188),(1386,4685936913318104653894),(1388,210015244501047),(1389,3113085),(1390,210015244443703),(1391,774712605671735459),(1392,1080963973643755579),(1393,11437733460926311882802),(1394,15503507527),(1395,828762948092846230),(1396,1040432681274646678),(1397,132506654941350),(1398,1040449724912951449),(1399,195735887355940),(1400,1044962120633270430),(1401,12214829110),(1402,127558852731087),(1403,127558852403363),(1404,70126220762173494508462216),(1405,1135043461244207272),(1406,57491281268285435705404506314727538692),(1407,59380540784713),(1408,23958888556),(1409,76775423657701019092836425),(1410,127007418859678),(1411,169328817618969),(1412,25569148948),(1413,25502392427),(1414,12618036868861838114889),(1415,486442641329258516),(1417,22817685529),(1418,22817726489),(1419,1035941175671111782),(1420,127007083511977),(1421,62129789821001),(1422,18790686742),(1423,100065961246871),(1424,175925820317728),(1425,1387141124581466137),(1426,1657386792662163497),(1427,1396149973103861782),(1428,1441182670104338464),(1429,11807303349947962114093),(1430,102266125508775),(1431,1117024664688443460),(1432,170982581846078),(1433,38387453335714659312222246),(1434,29622150960302523693850649),(1435,27917492246),(1436,23891632205),(1437,841822198813586635986598674436),(1438,1396148323769270294),(1440,1531268957846528037),(1441,1612358492768493606),(1442,1657386792527667248),(1443,1612358492768493638),(1444,563009332888174612),(1445,314474553042902161287842758660),(1446,1720444884228071511),(1447,30830375736082308503060484),(1448,486442641329111076),(1449,70730278001249820706619546),(1450,14027415752),(1451,7158066364011812626543),(1452,70730351792736862132076738),(1453,139654621216831),(1454,1044962120432017571),(1455,127006882062499),(1456,22817726484),(1457,1121496923871953046),(1458,1720444884228071518),(1459,2810165),(1460,169328146489385),(1461,193520154107984),(1462,1585329197349003337),(1463,22817726532),(1464,22817759305),(1465,1657386792662171689),(1466,562999985160257561),(1467,15772237867),(1468,23623090201),(1469,423386199232012313),(1470,10920981429183024775176),(1471,115461787800176897257627742),(1472,1135039062392660177),(1473,100066832859173),(1474,210015244501023),(1475,8389017625),(1476,12618617908530785214546),(1477,15705358435),(1478,172627486793754),(1479,1612349146650828835),(1480,65289927183393321821347976),(1481,25703366724),(1483,3449191),(1484,1616862092395864126),(1485,4685896363877215911974),(1486,193521630560329),(1487,1387139474911428633),(1488,59380540596265),(1489,11438098344863561375785),(1490,1261136548725604374),(1491,572015983461122086),(1492,245135098992517563206298812420),(1493,1630365194897940554),(1494,569483248557709473859642834972),(1495,195720318345257),(1496,2089281327771039405301756061679620),(1497,1612350796187099206),(1498,2089303612203088261587729672962052),(1499,1414199006632304682),(1500,130306155331784),(1501,3121505),(1502,23690453052),(1503,68725785460768),(1504,8389378080),(1505,5030567452687225873030916060872710),(1506,209465488818270),(1507,572025879535648862),(1508,25703718972),(1509,508966135682007081),(1510,1139543212648030383),(1511,25636626463),(1512,562982942528651305),(1513,3121511),(1514,3137661),(1515,107603770026730503929839684),(1516,70730351788226115544768659),(1517,208915598811243),(1518,25703464992),(1519,193521630388249),(1520,33249260510085932840009798),(1521,4058747620860099223625),(1522,12215189561),(1523,855784546259722390),(1524,4685981949314378358857),(1525,195720653922345),(1526,210015244632123),(1528,127558852354211),(1529,1585336893124976672),(1530,4685981958111276711986),(1531,20770769650273719131777556246398287876),(1532,31133455808773400576704534),(1533,180327490854982),(1534,22817611796),(1535,8634076146023695310995),(1537,11585127268431583174682),(1538,69827377422358),(1539,187473981096004),(1540,28253503523),(1541,68727060709449),(1542,1657386792527724585),(1543,140204713124062),(1544,1896067126008225817),(1545,1441220604195168281),(1546,9298194903193162014793),(1547,1148520721598955670),(1548,1387141674538827812),(1549,17114579007),(1550,1582161660512826952449269436645382),(1551,140204712902877),(1552,1148556460089540830),(1553,3615985224646304251954),(1554,999920078253432979),(1555,1607818056078606372),(1556,999917328065355935),(1557,1148554259388391598),(1558,3984960623671989649449),(1559,1153061706769293471),(1560,140212620121136935216862573005727053430788),(1561,12483739699),(1562,53881573285929),(1563,129205368479919),(1564,140754602647727),(1565,1585318750780448837),(1566,11437247068867953836070),(1567,1396148323836420134),(1568,1067475172176011466),(1570,1612349146650951747),(1571,873798943896707223),(1572,596758434119163686108693807280),(1573,1040435979876753577),(1574,3121521),(1575,563012083009773609),(1576,196819964190758),(1577,140202431144126),(1578,3137899),(1579,1720444883825385566),(1580,1720444883825385563),(1581,9445854480257496055977),(1582,9187383865151929393302),(1583,855787295844130979),(1584,60755311598650549368701076),(1585,7933005284633897877655),(1586,1269909),(1587,1153058407294771353),(1588,999919527357005975),(1589,195721459228713),(1590,3121495),(1591,3468379737511575207961),(1592,1711436585461702716),(1593,8523309097),(1594,1540282755714834502),(1595,1540300897656692806),(1596,210015244214303),(1597,210015244181535),(1598,11437481256048577101871),(1599,1441185969377378333),(1600,1711494314721255526),(1601,132507057873052),(1602,122608164495519),(1603,129207449116877),(1604,65289410679062857581273236),(1605,129758144454863),(1606,71032583247640517277892755),(1607,138552223965340),(1608,16913244349),(1609,175926021685273),(1610,13355951675504417628234),(1611,1144042956669296749),(1612,210015244501051),(1613,65289927250954462923260050),(1614,1035950524204638402),(1615,972895730032459922),(1616,132506654941382),(1617,1058468521871622306),(1618,132506923384988),(1619,1085496715363246236),(1620,127006881996963),(1621,1053942376752324662),(1622,193521361985568),(1623,129205368479907),(1624,11806479189566885912624),(1625,8560293671679284551816),(1626,1148554259388358830),(1627,1062978718233125037),(1628,11437260581316170539046),(1629,139652608213087),(1630,1540282755714834454),(1631,4161232921),(1632,2842965),(1633,126458199302230),(1634,22817685581),(1635,12544231874319595659268),(1636,15533194430345103900774),(1637,56630352240681),(1638,210563054059570),(1639,38387010757986372278476850),(1640,1544778657552711748),(1641,28317832031714857941190544562782150670487830790150),(1642,1080966173539803194),(1643,1603340298128564265),(1644,10441154401987918348292),(1645,136903559970902),(1647,23623090193),(1648,1144016572148334655),(1649,15121510078609214046209153087049875460),(1651,21103076649220553042591711637287256068),(1652,973055027054585144357029019652),(1653,72543150109230114643353709),(1654,11437553315291949621270),(1655,1441214007326761001),(1656,11437260581316103315494),(1657,4683302148164747874172463977097869418901323780),(1658,409875400350105673),(1659,1080992566852010065),(1660,1657386792661942313),(1661,963853891530407986),(1662,968378385838825625),(1663,508940846713208873),(1664,16644915299),(1665,23624032350),(1666,819738703454191666),(1667,999917878961954969),(1668,1058450378587398298),(1669,208923316928637),(1670,72845197051658138817970329),(1671,23622975517),(1672,136904701567177),(1673,279798931323641768027426439172),(1674,188025011888150),(1675,12987588775371285798936),(1676,1751945887061426180),(1677,22817726493),(1678,1062978719373877406),(1679,2941209),(1680,16980328538),(1681,7969853728537095381128),(1682,3137851),(1683,129207314800813),(1684,195720318058537),(1685,202317723713613),(1686,12101424440460393652249),(1687,188022797295686),(1688,188029843783767),(1690,170430141227039),(1691,169328750559261),(1692,23623090205),(1693,1896151796926922802),(1694,175925820325919),(1695,188022797295638),(1696,8633995072433504403602),(1697,279256166004310041),(1698,231454378844210),(1699,1585329197550247968),(1700,9335110969269954240684),(1701,128657222557782),(1702,113812272791734),(1703,195720318099492),(1704,188026622558295),(1705,210030344265807),(1706,162731479343121),(1707,120960977551519),(1708,69823399079013472785457310),(1709,128653061865505),(1710,391846156688572436),(1711,139652339056723),(1712,68725785624635),(1713,8560262138234951237701),(1714,3440765),(1715,1769960285570908164),(1717,127008023060646),(1718,195719982555172),(1719,132506655056073),(1720,180324806475784),(1721,8389091369),(1722,1121518367435841689),(1723,563012082740985903),(1724,9445854489053589078169),(1725,855787295844196515),(1726,2785299),(1727,10441199443482421362692),(1728,169328750395421),(1729,27985420347),(1730,1540282755445907475),(1731,140754602647735),(1732,210015244443679),(1733,1117021365884412015),(1734,209463273979936),(1735,136353267695774),(1736,927837192025522216),(1737,1270064574820999191),(1738,209465488687166),(1739,69827377741883),(1740,572025878260203579),(1741,139653412798563),(1742,1540282755446251587),(1743,1603350193733214249),(1744,15839617067),(1745,10256777031044749778965),(1747,15839617099),(1748,196819494387719),(1749,12765570287405265018909),(1750,175926021677081),(1751,175930383753241),(1752,2292105426830165765949484571869188),(1753,202317723713581),(1754,1058458075168858268),(1755,1441221707330707497),(1756,1121523315708190921),(1757,563009331009085466),(1759,1441214007326613529),(1760,22817759300),(1761,9371999949412451016790),(1762,9777116656828877504516),(1763,1657386790648651824),(1764,23690453100),(1765,9150666051477522923688),(1766,195720653676585),(1767,1878059875398467634),(1768,9371909869727147606114),(1769,188022327492615),(1770,227056332455986),(1771,195720653922377),(1773,202317723713553),(1774,196269402898482),(1775,140754602614959),(1776,210563658039346),(1777,117659019141160),(1778,572019282264440900),(1780,628949711139081997844359790750),(1781,1387136175772565529),(1782,117661368910023),(1783,3947932027535749431337),(1784,169882130669609),(1785,11806425148020893351983),(1786,187473309876274),(1787,138552827412563),(1788,1715923141182242890),(1790,190221820583962),(1791,14315177848892333588552),(1792,102265856147493),(1793,169328817414163),(1794,1148554810351902903),(1795,11437233557518980341782),(1797,9408960992110412554423),(1798,140202162643134),(1799,70124745022643199228035208),(1800,486442641329258546),(1801,1148521271623344298),(1802,1896052830545313828),(1803,1896074820777869348),(1804,508965587268288553),(1805,3023205),(1806,1607847196761096233),(1807,1143997876692557874),(1808,231455587139625),(1809,1342104577746755623),(1810,628949711139081986848438157438),(1811,76775423657683429792661629),(1812,104466155413658),(1813,170980635459634),(1814,963880279943667784),(1816,22817759257),(1817,140202632011927),(1818,131954952347757),(1819,75264524574546076341141640),(1820,8389091353),(1821,14966595740),(1822,1711485518628233302),(1823,860289795624386715),(1825,209463542431794),(1826,53881573244978),(1827,170849024859902946555495235588),(1828,170849024859871421358103642116),(1829,25569247257),(1830,6308904985),(1831,7969822187946138304648),(1834,65289410679062857648423062),(1835,10920981429183024775204),(1836,58829375569956),(1837,1751954682080706564),(1838,3121473),(1839,13208364209366475874383),(1840,986407080079646870),(1841,229256563671090),(1842,11437553313642615029798),(1843,129758144192687),(1844,208915598770235),(1845,1657439573716639852),(1846,911217564834510596294926811183),(1847,999917328266371222),(1848,12545227169836170674205),(1849,186922815856717),(1850,12617996332616565317663),(1851,176480005750844),(1852,14647174204573161676866),(1853,12175256455500821782597),(1854,175926021652497),(1855,3800452665383399768119),(1856,93998668357907540909416473),(1857,115465181766875636000579666),(1858,8560262138234951712904),(1859,732940295017623062850151153688),(1860,117572721930475793989894150),(1861,75264229494189392565485730),(1863,562982942528651284),(1864,1135020367473262716),(1865,8486331036854419472534),(1866,12617982821817683206169),(1867,14647025561592578228228),(1868,17181958239),(1869,140202632241335),(1870,25703292948),(1871,25703407684),(1872,579413671530262612657850040474),(1873,1441220604396503088),(1874,38386752472029849033523238),(1875,96718677534442727338729509),(1876,115763502485003623744905276),(1877,1148547110146531482),(1878,2629757),(1879,1657386792661884976),(1880,13208364209366475989071),(1881,22971214066318568870453252),(1882,1058450378587496602),(1883,1657386792661884969),(1884,131954214576300),(1885,132506654679206),(1886,8191322751511396016295),(1887,188022327394326),(1888,188022595969094),(1889,1540287703517159497),(1890,169328549142548),(1891,441392899683737641),(1892,1720444884026613847),(1893,995399983804268701),(1894,6896781920933231694785630745706500),(1895,465523393665051477904529331194994664538116),(1896,1585336895406792781),(1897,1396149973036711974),(1898,170428463505446),(1899,6308945949),(1900,1387168615258095672),(1901,1040442028197167250),(1902,1144024266716463217),(1903,927841590474686518),(1904,127558852403369),(1905,132506654728361),(1906,4650225346454036132294147587623336047145959428),(1907,3137883),(1908,1541626553378140289119067767357444),(1909,64683729896791474637865019),(1910,855785096552505513),(1911,534854781291855223646099546248),(1912,210015244476471),(1913,4381530367737603416552341305966728),(1914,9371846801739104632882),(1915,508967238280953929),(1916,76775645018614514270404735),(1917,9371846778096987201595),(1918,1715905546915610656),(1919,8855401035660394291286),(1920,68727060840516),(1921,14462751801482010001480),(1922,195721459228708),(1923,986391685037899923),(1924,1441211808303480877),(1925,999917878962151625),(1926,1058467972988494019),(1928,209465354584105),(1929,8389492777),(1930,136904701452486),(1932,970583377699784130053646974982),(1933,1387141674337493012),(1934,27985420401),(1935,508958439838654489),(1936,136905372786886),(1937,563009333626552370),(1938,1531362421972631634),(1939,1531350327344734310),(1940,195720318345284),(1941,508963389050642505),(1942,563009333626593330),(1943,1053963822665654466),(1944,4612172461068717088823),(1945,59380540825673),(1946,22079701060),(1947,71032472540147332377280711),(1948,1040427732599865507),(1949,572015983460802601),(1950,229256563884091),(1951,139651399532613),(1952,76170997591842810142089363),(1953,855786745148817573),(1954,9372026955621817581680),(1955,1004412131129745566),(1956,127558852796607),(1957,572025879535640670),(1958,38387453497865138430525490),(1959,127558852468911),(1960,68726725369924),(1961,572025879535648827),(1962,9187514495933093601479),(1963,62129655496777),(1964,1121528813870375103),(1965,122607896027295),(1966,1121523313560445097),(1967,68727060635716),(1968,8389533769),(1969,9445818463007429714120),(1971,64684910619038024203075656),(1972,968380583385489559),(1973,76775645036653097404719207),(1974,120960977461407),(1975,986391685037899933),(1976,8523400182980968636591),(1977,136904701190310),(1978,7637866384454172639403),(1979,119860459299015),(1980,927843789497942074),(1981,4685968447312394436646),(1982,69521167556555820678529171),(1983,77077212341207866380173498),(1984,67103315993896003271114898),(1985,139103992889500),(1986,75264155603631956639121576),(1987,176480005750843),(1988,1144046258962169919),(1989,68726658228297),(1990,65304572463278751731050665486145601540),(1991,968378385771602073),(1992,12684927138),(1993,65798368007487139863547262943834980356),(1994,8892375605648637288606),(1995,8560329688378923827346),(1996,1044962120968814750),(1997,1044962121036144806),(1998,9371909869724329025649),(1999,255040736181485135105280311300),(2000,76775312801574203954585758),(2001,139101912670395),(2002,170428262178854),(2003,70428452352197786550681769),(2004,140202632208559),(2005,4612194984563808100400),(2006,136901614297225),(2007,8670969634721742938284),(2008,8892393620597372215465),(2009,55616417571542299204288648),(2010,614082944396424383195314831508),(2011,1148544910922014895),(2012,963885232645791938),(2013,72544109294885952004866184),(2014,562984042241654809),(2015,193140408490553001469529890822),(2016,963883581633183830),(2017,8523364145386782736542),(2018,9445818460806795608232),(2019,999917328065290387),(2020,1144027566728003710),(2021,9445818463005819003055),(2022,127008023011494),(2023,8523364145387923792055),(2024,534850550088384564190698979476),(2025,1441220604396503072),(2026,1040449724778561682),(2027,129758144454851),(2028,9408663729243554046105),(2029,1040449724912951465),(2030,1040445326866325670),(2031,7010591510958125162646),(2032,1143997876692303954),(2033,8634040089182888378454),(2034,1135039063399309484),(2035,1040440378393026711),(2036,1715933584596361257),(2037,62129789820969),(2038,74960559008592153927794850),(2039,8560226110537645736072),(2040,860287595661549730),(2041,8523395679932774727833),(2042,999917328065093779),(2043,9297996752507615272985),(2044,186931608207428),(2045,13208350698567593484329),(2046,1085496717510803612),(2047,25569501209),(2048,986391134141128853),(2049,1144052856300699772),(2050,9371950410921632088210),(2051,9372081028500267327591),(2052,968387732694122642),(2053,8855256880339204530230),(2054,13135216779954597150788),(2055,9372081028504428544103),(2056,616563660990092499133325181110),(2057,1144046261109653599),(2058,7600900832114974679198),(2059,486442641329299506),(2060,1531363525645025348),(2061,1035945570563047519),(2062,53881573285938),(2063,1144052858179518559),(2064,9298194941130742661188),(2065,1148531167496462499),(2066,231453774987323),(2067,13208377722364716572713),(2068,9408830389920309264538),(2069,117660227100730),(2070,131955757547603),(2071,1080966175351767102),(2072,1612349146919657510),(2073,7969822186296669520008),(2074,963872585039921214),(2075,139654621249704),(2076,1144052856300830844),(2077,69827377684539),(2078,1144052858179747964),(2079,314474553042884138091092770820),(2080,1035927978377003071),(2081,7969961827023786885278),(2082,139650460352638),(2083,1950120765219479577),(2084,67405695090315589963759774),(2085,47833655091225),(2086,71032583252144118314819770),(2087,129758144225455),(2089,231455587131428),(2090,115461787647030320134602846),(2091,138554573144173),(2092,56630352355378),(2094,8228225251256720482498),(2095,127008559980710),(2096,1024025),(2097,102264782954554),(2100,9372081025208846712958),(2104,9372081028507650031742),(2106,16644489273),(2108,64684394101187414426419250),(2110,71333560125763489681965218),(2111,1135009369202589759),(2113,14093884488297558556734),(2115,1062978718233223341),(2116,9372026982006338330733),(2118,11585672273255928922138),(2119,9187478466035421986971),(2120,563009331210444826),(2123,208923853799549),(2124,115461271246282647860666462),(2125,71032546349635577232965806),(2130,93701049143017296670720062),(2131,140754602909911),(2132,67405695090315592111341726),(2133,1040435979809579158),(2134,990912328102264981),(2136,9372081028500267327595),(2137,62266837902639098355761298),(2138,14094366432287129591914),(2139,846827157684301983855143534674),(2140,71335294313378246397517979),(2141,139654621479007),(2142,14130485216627722174506),(2143,837769594772381754),(2144,126032804361338648038555674),(2147,8855256880340144021558),(2148,127006881996969),(2149,779216205366214819),(2150,115460902113240587350884446),(2151,1035930177400258623),(2152,106663500800151),(2154,1080966176425631856),(2155,927842140230459543),(2157,53881908789284),(2158,53881908789289),(2159,126452226678852),(2163,1040435979876753583),(2165,76171182108804999719936124),(2166,76776087785532469634416786),(2167,138549740404773),(2169,13135162744458602962995),(2170,842268249215500451),(2172,986392784549527711),(2173,8523323606392395554974),(2174,1053942376886517823),(2176,4685954936513512529970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2188906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d256bc7430261 0x3bda45acdad14f6 0x1e244a24b118c2e 0x26ca59fc92f12f6) (w 0xe048174b959dba 0x145c631851497df 0x3d5428e4c018a3e 0x34945c64c438a2e)) (q (w 0x25da631c38117da 0x33764cf899d1622 0x3025f7cbef12d5 0x164c69d40c18d2e) (w 0x26844da8a6910be 0x3044b680c1059a 0x34962af8c5699cb 0x34ce32e81ef2061))) (q (q (w 0x34e46c98d8519b1 0x34542ce859f211a 0x1fbc3a987971012 0x3264436886b10e2) (w 0x138c16683530702 0x26844c589b72176 0x14ac2cfc8a711c2 0x33660608ce5140a)) (q (w 0x35a61c486650da5 0x33660608cd912d9 0x244c47086170c7d 0x35f46c9c9af1342) (w 0x166c0d687df101a 0x1f7c68d84e31342 0x26844d4859b035a 0x346e060898b09c6)))) (q (q (q (w 0x2e5c3a68a3308cd 0x119a3a6c4090fde 0x1dcc3a585030aba 0x1d2e32889c288cf) (w 0x20842df85bb1116 0x1d343d48d3d08ce 0x1c5c3e586f10812 0x2f0a233c3530e2a)) (q (w 0x73405c84670c4e 0x138c1758c1903aa 0x16f205cc353059a 0x1c84233c6531116) (w 0x331469e86290e2a 0x293c3d3863f1466 0x1dfc4fc89ff15a2 0x2e43c1877d0f0a))) (q (q (w 0x18f205cc35309c6 0x1d360ea85ab0516 0x288431484670c79 0x28cc27d8d3d0e9a) (w 0x27fc5688a4f0f4e 0x1df43c2877f13f2 0x2e406582eb0f06 0x268448988e1114e)) (q (w 0xd4c166898b09c6 0x2e62f7852b135e 0x119e32981eb0b79 0x158431ec1a10b15) (w 0x6842c38ece8e9b 0x7dc1d28fba8f0b 0x1f6c63047cb903a 0x18e406b8473048e))))) (q (q (q (q (w 0x152c412854718d2 0x91e4238f0d08f2 0xe9c1d28c1f1919 0x1f2c12380f1060e) (w 0xc7483a89470096 0x34c6ae4247861e 0x11cc2c980b888e7 0x1a0c4988d1b048e)) (q (w 0x262c2cf82cd06a6 0x304036852b1342 0xf1a05cccd919ca 0x162204dc0990136) (w 0x390c5344247899e 0x119c37847cb859a 0x119e38b87151386 0x39ea030c28300c1))) (q (q (w 0x2447ba47db890a 0x2f0e263905c9467 0xfd2259c4850965 0x81c6ac43f58666) (w 0x32368268f0c983f 0x2cf266cc5b71ed5 0x174c7ca4b3d8596 0x346e2ba8f7e99cb)) (q (w 0x3fea6accfd10239 0x4c6754da58b36 0x182630489e699d7 0x3aca13ac08d04e9) (w 0x4c6f449e7803e 0x2b562058ad49b7b 0x215255ec2cd1579 0xc7c6a148558622)))) (q (q (q (w 0x33d62718cf49a87 0x239a223c149088d 0x2fc7d948e78d92 0x1e1604c87849bb3) (w 0x3b92391c4bb0e45 0xc7c7664de78042 0x39c07289c69bd3 0x125c7bb40e785ee)) (q (w 0x2c141528613209e 0x1b642bf8a830b9e 0x271e85386db1526 0x9d266cc66b19b1) (w 0xe947b842758332 0x279e04c89e69bf7 0x3df2704c5772091 0x13946f34e2f802a))) (q (q (w 0x25b4502859e9bcf 0x26ba720c52b0182 0x25f44da8e41155e 0x26844c5896d0172) (w 0x138c4b687cb0182 0x288205cc0c11316 0x13e2510c62903aa 0x288438b8aaf81a6)) (q (w 0x164c05c4e41998a 0x2e3205cc0c11342 0x10246114e5186fe 0xb3467d44ed89da) (w 0x21fc6338de299f7 0x217c29c878112e6 0x23fc71e8895119e 0xde41ab87cb09c6)))))) (q (q (q (q (q (w 0x225637286db19f6 0x1f2a67dcd97131d 0x154c44a8cfb09c6 0x24e430a8c2c912b) (w 0x25842ee8c670d0e 0x30cc4a6831113ea 0x3de436d82a1074a 0xd8c2bc857b0dca)) (q (w 0x1c142a987e11246 0x1ac4335889512c6 0x41e4404824a8e0b 0x233c431862509ea) (w 0x138c27488ff1c7a 0x154c16687cb205a 0x35f431f424b8e0a 0x217c40887e309eb))) (q (q (w 0x23e44638cd50d6e 0x92c4b18ed706c6 0x3baa125c5530e0a 0x102382c97306a6) (w 0x26e244ac0b90496 0x225434b898d1582 0x225605c824b0aa6 0x2254560c69712dd)) (q (w 0x2482125c0b90496 0x2cac4f34895863e 0x2d9e5b3850299f7 0x3c00980111015) (w 0x2c463238b109017 0x16140cb818d18b9 0x149402585e31966 0x138c3e580409bc7)))) (q (q (q (w 0x269271ec98512ce 0x259c2a98e3d0cb2 0x2e4125898509c6 0x1ffc5c38e908497) (w 0x1a345dc86868cb3 0x140c2558cc69773 0x217c6b087e30fde 0x259c44e868f15b6)) (q (w 0x164c4c285531346 0x92e05c824b0d2e 0x21f2663c5df0edd 0xdec6184bcd979a) (w 0x1b8c556895b20ea 0x238448988a70aa6 0x5ec8464aad859a 0x34fc72089c306fe))) (q (q (w 0x293c3b9880d0816 0x1d543868c230f32 0x238448988a71a76 0xb344c584e31342) (w 0x30ac143896d06a6 0x26d455689af0aa6 0x14ac2cf84e30f96 0x262c4b680b91342)) (q (w 0xc947ef40b98496 0x26842c980b88b3f 0xe9415e40b98496 0x2ab67258a688497) (w 0x32da562cac510d9 0x14de29b88250d86 0x8c4116829f0419 0x32de1698cce841b))))) (q (q (q (q (w 0x3a12667d0c712b9 0x27d440585dd0a4a 0xe40138659193a 0x2c5c00980111f82) (w 0x28342a9857b001e 0x2e40ae86e514de 0x95404340278d2e 0x6412c465988f2)) (q (w 0x111c32cc65908fa 0x10742a8834d02d6 0x15042a384951922 0x399a64ec08d028e) (w 0x389c6168d618c2a 0xb2c1b189a51296 0x902616c95f0622 0x18a0b2c1a902ca))) (q (q (w 0x1f244c090691ac2 0x1f9c0628c2d02ca 0xd8c16583111aba 0x263c7e489b912be) (w 0x1a5c01380b9134a 0x1e8c3ea903e8fcf 0x4c0088fc11dbe 0x3586748800f162e)) (q (w 0x90271ecb8b0791 0x18dc6418faf1922 0x2d2c4ab42419cce 0xb2c4aa888911ea) (w 0x29425a5c4e31c7a 0x254456d8dc3070e 0x30c2528cb4b130a 0x407c1c383110596)))) (q (q (q (w 0x257445588e5122e 0x2946528898d1346 0x1f9c6b082411716 0x1a5c64e80270cd6) (w 0xb9482947e78172 0x1adc5a48f2310be 0xd8c2c989ad192e 0x3f246af89b90482)) (q (w 0x2d2e64e89a5131e 0x1e8c3ea88871585 0x4c0088fc1061a 0x3c58b8a5f0e82) (w 0x1bdc3ee48879d22 0x2dbc5358dd319be 0x1f8c3f78809198a 0x138c56d885f10c6))) (q (q (w 0xb3c16886f78abe 0x1f762718ad50792 0x1bda561cb8b1606 0x1f8c60482d115de) (w 0x217c32f8f2d1022 0x2b6c7a5861f03a6 0x2b0c80d899d1282 0x3c4237bcb8b09c6)) (q (w 0x2c0e56d8ac38c3e 0x1bde37b8987127a 0x202459c8cd714e1 0x21c45f18be11022) (w 0x252427186cd10da 0x245c340901f1356 0x26344d188ab11ca 0x245c588810dee))))))) (q (q (q (q (q (q (w 0x221c143839b0482 0x2e464e87e71696 0x1bde34b80270cd6 0x1bc0b480c30cb1) (w 0xd3c714854506ee 0x64c0cb81991922 0x1bdc2c288d9190a 0x196601386970172)) (q (w 0x257c64b82cb1e45 0x294437bcd5f1372 0x240a083d91716 0x9c33580b90762) (w 0x1964048808f0d2e 0x252c0258e368fcf 0x204449a8baf0a4a 0x2d2426c885f01a2))) (q (q (w 0x269464b906915b6 0xf62440c9b906c6 0x263a0bbc47702ee 0xcac40e48819102) (w 0xe241f887dc903b 0x21643f189c109ee 0x138c5c58adb10be 0x204417285ae910f)) (q (w 0x187c42f8f2d1692 0x27064ce836315b6 0x21da443cb8b110e 0x1c64183893306be) (w 0x113437c8fad0a4a 0x36c1ff840908a2 0x296428185dd09b2 0x1fbc3858cc5216e)))) (q (q (q (w 0x21cc16782d10fc6 0x315c5178ed710da 0x245c80f89ab09c6 0x221c4d188ab11ca) (w 0x5dc44087e70cd6 0x9c32c80b91002 0x207442648778d2e 0x24f449383790292)) (q (w 0xa445285470822 0x28f422c8973175e 0x284403188110fc6 0x370c30f885f10b2) (w 0x26144c6898715b6 0x1f9c0bb888110ee 0x1a5c01380b91002 0xf7c86e44118cb2))) (q (q (w 0x17746f1844d1296 0x27d47f089810a4a 0x26944c78d5f0b26 0x28f46b447e78aa6) (w 0x2b6c4fa88590fba 0x17f23eecb8b1382 0x1f3c38c84630c46 0x331428184090df2)) (q (w 0xb443f187ef104e 0x28bc436886b059e 0x26ac76b84e30d9a 0x22ac47289170d02) (w 0x1f765c587dd1346 0x436a40ecd951399 0x378c22690ef07be 0x164c4bf85dd0a4a))))) (q (q (q (q (w 0x20744d1903d1e66 0x1514648834906f2 0xf6464581410c2a 0x19ac05c852b0fba) (w 0x1f9c2628553094e 0x104432c84c1098e 0x25ca1ecc697004e 0x82c30a8de300c6)) (q (w 0xca41828caf1916 0x249c4a88379130e 0xa456c86d118ae 0x217c42c87e3147a) (w 0xf644c2898d15b6 0x154c26084c70fce 0x9c32c80910822 0xba2013c0b90d2e))) (q (q (w 0x1e0480c820b815e 0x357448d88e90fc6 0x1e142c543d9931e 0x1cac6be8d690b12) (w 0x1fbc6048a3d1012 0x217c42c88630fc6 0x10462af84e315b6 0x32ba32cc2cb0791)) (q (w 0x334a3c2c6d106f2 0xbdc3678a75016a 0xe1c188865918f6 0x299c06140b58596) (w 0x32723eecc851c52 0x3f923f3c7410af6 0x29cc4ac484d883a 0x1d4c5b082cb05ca)))) (q (q (q (w 0x2b6c42f88110fc6 0x390a43bc59309c6 0x7ec3f348818596 0xca44a288fd060e) (w 0x29cc38c892f1b3e 0xb7c17286f90136 0x35f46628dd307d6 0xa43958aaf16c2)) (q (w 0x30243a9870b16de 0x219440887e30fde 0x164c2718adb10be 0x2e443b839f06c6) (w 0x214c20747e7804e 0x1ef439a80e90a12 0x2bc00386fb1222 0x20245b7874d07d6))) (q (q (w 0x1f8c3c087ef1812 0x217c43180cb01a2 0x2b6c48686251692 0x235c483899f06c6) (w 0x9c27187e7113a 0x8c473584568fcf 0x249c292804b0656 0x29cc01485e3038a)) (q (w 0x1f8c42083df127a 0x21847808e211022 0x2b6c2c9862510be 0x1f9c4c289891dfe) (w 0x3a6c43b47e7804e 0x142448880e890a7 0x214c483840f015e 0x1c37d87bd0e6a)))))) (q (q (q (q (q (w 0x374c3a683eb07e2 0xa439584f91afa 0x1fbc604880916de 0x217c43187e30f02) (w 0xd8c27184a715b6 0x249c2f1833c90a7 0x1f8c7108029127a 0x3bfc56d862510be)) (q (w 0x15e442989851312 0xcf601387e70172 0x1f8c5eb883b14e5 0x189435d885f1022) (w 0x246c6af89b306c6 0x18c235dc9a511d2 0x319c66444118822 0x3054495885f12ee))) (q (q (w 0x267c3f08adb0c4a 0x1aec20889852036 0xcf6013833d0dd6 0x1d4c5108cc51dd1) (w 0x21b440887e31812 0x1c52208c5930d9a 0x35a44ec87211b66 0x201441f886d1da2)) (q (w 0x164c2718be10816 0x2f8420484108d77 0x164c4dc901f1dae 0x10480389b109c6) (w 0x268c45588e5122e 0x9e013833d131a 0x10747f283450c1d 0x5e423b89d30a8e)))) (q (q (q (w 0x11e4309433d8af2 0x1122208c2530c86 0x15ec50f864388f2 0x1f9e0a38d09011a) (w 0x104620881491d55 0x278a3f3c3a30fcd 0x1f7c3008a251c46 0x3b5c5578b0f0966)) (q (w 0x344c3b587cd01a6 0x191c2c984e31386 0xac433a44b3899e 0x1cec3c08de88c03) (w 0x60c7df483b8fc6 0x162c39c8b1d0222 0x60e0d280d10dda 0x2eba013c697004d))) (q (q (w 0xac40c146ed9c3a 0x39020c1c31f0cea 0x1c5a429c80f1482 0x337c35d48779a1e) (w 0xee433b46bb900a 0x20fc402858f0da6 0x343c6d8488790da 0x19dc44385650ac6)) (q (w 0x1d4a443c805107e 0xe8c36e49078596 0x11c0e7821a8dbb 0x31120e7c70f0e2a) (w 0x36c433b49c18812 0x4ce3a481328cef 0xf1233bc4d50ced 0x26e24ecc3830562))))) (q (q (q (q (w 0x38a412c4a1195b6 0x29461b08716943f 0x3b7a538c0e50a11 0x2c3e52f8741182e) (w 0xa3c14c829710a9 0x2d2e29d834a852f 0x3364813881916e5 0x26b44af894b2112)) (q (w 0x29b240cc9b91366 0x3f945044bd7856e 0x321c0394a098c8a 0x305687589b897c7) (w 0x29e41a480611915 0x1860a483b1001e 0x26e44a482fb12b9 0x138c5694c179346))) (q (q (w 0x1b4e17f86d295a7 0x305a40cc8191349 0x3a5a60bc9b90d02 0x1d4c27b82d705aa) (w 0x37c62b4c318fc6 0x31161bc8f7a81bf 0x421a63dcdf51625 0x29942134b4b9696)) (q (w 0x332607981490a32 0x189c314878f110d 0x1e3e1f884d51dee 0x316c2c9900712fe) (w 0x26e448b88e51362 0x1a5c37589a31156 0xf418448878656 0x2a0c1844cd78076)))) (q (q (q (w 0xfc426a8a8699bf 0x350c7848a50950f 0xe1c4ec89c30306 0x2bcc2b285630596) (w 0x21b41938d2b16fe 0x316c3d48805107e 0x694543897f1076 0x24cc80380d1063e)) (q (w 0x26e448b88e51362 0x1a5c37589a31156 0x60e013820f110e 0x33f42b98a071d25) (w 0x221e6ba80f90652 0x3004704839b1e81 0x3f5c41c851f21da 0x2a1c4bf89d9804e))) (q (q (w 0x221c49980d1034a 0x252480386ed0c2a 0x1a5c4d189b1182a 0x38220c1c0270306) (w 0x148c6ba8cfd0736 0x294666490ec8ddb 0x144c43a84a107f9 0x2b2c6328165023a)) (q (w 0x213478685451aae 0x2b9a1fec4791fae 0x21ec42c487581f2 0x18c4c0487b8d66) (w 0x40442a9887b134a 0x21d441c8615109a 0x148c19583fd14a2 0xff60c186b1004e)))))))) (q (q (q (q (q (q (q (w 0x3c1c528c2831411 0x1d04543c253209e 0x109c28a85190aee 0x43b47a0814914ca) (w 0xa0e141837695cf 0x3c3456582530c25 0x1ac423c8fd7109a 0xe7452f8308982b)) (q (w 0x3c1a664c0fd0736 0x332410688511f22 0x52453286a50d42 0x343e8768ae71e82) (w 0x281c86585731f5d 0x954193883103ee 0x15dc2138c9a9abb 0x21346ae90110ae6))) (q (q (w 0x326e00a80271072 0x20c40fb839b1f75 0x154c43d8b949063 0x20e430a884d2022) (w 0x326c35286a11062 0xff40278c151a1e 0xff60c186b1004e 0x1d02418cbc916fd)) (q (w 0x2dfe648884d0b82 0x299428b89fb193a 0x2a1c0074b958292 0x5245328b950aee) (w 0x32740804a879e82 0xd0a5cac5171e16 0x12841114343a09e 0x70c1a18645093a)))) (q (q (q (w 0x15dc00881f52196 0x327c12a8b950ae6 0x316c1938c15150e 0x9c1fe851f18ce) (w 0x88e0c186b10dd6 0x9a1fec55310f5 0x404224ec183182a 0x14fa1fec7ab07fa)) (q (w 0x77a64dc51504e6 0x15dc80a8d0f8502 0xff464d8d5d8ae6 0x2b9c41c8615109a) (w 0x60c3588027093a 0x3fd45bf4ae78446 0x52453290110a3a 0xd8c4184b7f804e))) (q (q (w 0x33243d58b7f0aa6 0x52453286a5084e 0x305411186b11e82 0x20c6013818315ce) (w 0x51c23b8609093d 0x20e442685410a7e 0x281c8594b7f804e 0xd0c30a884d07fa)) (q (w 0x2dfc2b985770022 0x305441890ed0d4a 0x60c358802715ce 0x18243a043fd8446) (w 0x3c2c29f854101fe 0x27644268d5d0a2e 0x77a418c0270a3e 0x18242a0427f84fe))))) (q (q (q (q (w 0x1d0441c884d0a7e 0x145c7858b9501ee 0x18541a14609950e 0x15cc2bb887b0022) (w 0x20c43d586090aa6 0x147c543849d21da 0x60c358802707fa 0x2c7c2a341838446)) (q (w 0x88e28a851707b6 0x255c4ac8bd7126d 0x1b4c62b90fc8687 0x24821fec6d32082) (w 0x2a3458e449d963a 0xd240b480d88c13 0x221c07e839b0186 0x34408746d38292))) (q (q (w 0x163c5478c56821f 0x20c61888b268f57 0x36c41882ff1661 0x24da4ecc3870a2e) (w 0x2a1e4ab89591fd6 0x3faa4ecc2ff13b2 0x26cc4a589ad19b2 0xe6c7764a8d934a)) (q (w 0x15cc2bb90a8951f 0xb2613d82c895cf 0x24aa593c5bb19b9 0x2cc644e88d71bd2) (w 0xd44518de9125d 0x10ac59885c31542 0x2e5c17f8b8b164e 0x21b43f1873b0f02)))) (q (q (q (w 0x37a22e1c20f07fa 0x2084520877f0e7e 0x336458885bb1036 0x23a44d98935135a) (w 0x83c2e189a5115e 0x297c5b145c39716 0x14462b985770a22 0x1cfe6ad8cf70b1d)) (q (w 0x3372593c1a50f55 0x2e2c83889dd05fe 0x2cc61938c5a93bb 0x8041a382c90551) (w 0x3fc5038011049e 0x145428b8c01082e 0x26c47f589488403 0xbfc5e382c99356))) (q (q (w 0x8042a98a8d20ae 0x1bac01389dd1662 0x2e52100c1830d2e 0x2a3628b8f0b17fe) (w 0x24cc5bfc83b10d9 0x415c43d83fd1156 0x2e561658e1e87fb 0xff45e3c9b912be)) (q (w 0x2a342a985c3006e 0x1bac013820f18ce 0x1a5c4ee842b0402 0x276471343fd8306) (w 0x151c79785408b87 0x154c43d881893b3 0x415c1fe8c170b86 0x1a5c0c180270402)))))) (q (q (q (q (q (w 0x80428f89dc8403 0x60e01381830d2e 0x433c4958cbf12cd 0x24e478f89228403) (w 0xff65f781b912c2 0xff44b882cd1de9 0x170e52f8fba87fb 0x3e41948e2f2065)) (q (w 0xa0429e8a089033 0xa848278613044e 0x3e40278305054a 0x36f44ee81fb0612) (w 0x15dc2b983271662 0x1bac01381830182 0x20641fe487b8d2e 0x60c0608553004e))) (q (q (w 0xff2504c87b00a2 0x21ec0c180c10aa6 0xff60138a090a46 0x206428c84450d5d) (w 0x111628f80f90652 0x40e4222900f087d 0x1a5c375887b07fa 0x1e3a1fec183004e)) (q (w 0x23e44b0843f8b26 0x1116327888d118e 0x230c444843f129d 0x9ac144443f8c9e) (w 0x2e3c18881a30162 0x10fc5908b3d1222 0x193c1a98c630672 0x21043858ddb0702)))) (q (q (q (w 0x1e043c68b970f2e 0x21b4435886f10e6 0x30cc32784451932 0x34f444589c284d7) (w 0xdb43c6870b1daa 0x207c436886b10e6 0x32642c9831107e2 0x2374451895912f6)) (q (w 0x25ac5708353121e 0x33ea135cc3304d6 0x1c2c2c7843709a2 0x13543c087c31012) (w 0x21c4439831107e2 0x267c4aa897710da 0x30cc13590cd219e 0x134469c8db084d7))) (q (q (w 0x1ea44028d3d077e 0x3384514436d86a6 0x3bec4dc443f92e2 0x9ac4b889a51366) (w 0xff410789dd0bde 0x14ac0c180c10aa6 0x1a5c375426b8d2e 0xbda3c7cc67088b)) (q (w 0x146406d849d070e 0x30cc1008aa107fe 0xc3c2228c5a8403 0x1cec3c68b970402) (w 0x3d1421f909910da 0x9c135851f0f1e 0xff40c180c10aa6 0x9ae34b8e248403))))) (q (q (q (q (w 0x8041fe81831df1 0x8041fe818304d6 0x114c24c84de8307 0x8444f3420188aa) (w 0x288c13484370b1e 0x164c26a8eaf07e2 0xb2c5c342119a56 0x69456d893284d3)) (q (w 0xff60e2822a84d7 0x21ac531826b0b15 0x1b42135c8711012 0x1bb221fc4932082) (w 0xc1224cc32710ea 0x2c741bc873d062a 0x1a0449989ab0d9e 0x24947c5892c862b))) (q (q (w 0x224441d8d64893b 0x3e2c5d244df9196 0x137c56d885f0e76 0x144218ac315093a) (w 0x24ca26fc327151e 0x127a288cadb163a 0x2b9a0bbc177193a 0x127e1938a8f09be)) (q (w 0xe7454181492011 0x310c18381f70a8e 0x127c1938b630a3a 0x1cec531851083ef) (w 0x83c18a886d10d6 0x1a5c24f81770932 0x36c0c18327151e 0x2c2a18ac02703ee)))) (q (q (q (w 0x24ac4d1899d1ffe 0x1a5c24f8177062a 0x9c1938a8f0932 0x28d405a43158306) (w 0x23b445d892115b6 0x2b6205ac59320c2 0x5da135c95d04d6 0xd4417341778482)) (q (w 0x320c1148f6f038a 0x94c15f8e671506 0x3a442c983f1186e 0x30da173c95d12fe) (w 0x2b643688edf06f2 0x126656d8859147a 0xb9a26fc6151039 0x12644d142e78932))) (q (q (w 0xcac24c826a8a23 0x15cc2bb851105ce 0x1a5c01381770aa6 0x3a74367426b8bbe) (w 0x25fc34080d1070e 0x2d2173c93312ba 0x9c28082e717aa 0x24ac13489a2816b)) (q (w 0x19a05ac0b512aa 0x1dfc0ea8d191672 0x40c3db81ed101e 0xb2c1888b3314a6) (w 0x239434089ab070e 0x19e455895d122e 0x40e4a78cab00c5 0xe1c1888a6114a5))))))) (q (q (q (q (q (q (w 0x40c173c2cb06c6 0x268a081cb8b00ce 0x40e081895505ce 0x9c13580b50a46) (w 0x2d618a81830d2e 0x132c0d28fb10ffd 0x1acc2c4858b0c2a 0x21ac4388a631012)) (q (w 0x15dc7e4426b95b2 0x9c0bb8e671916 0x2604031861520d2 0x1a5c05a89b9134a) (w 0xa9478340b58306 0xa7407d8f4100c2 0x2de2030c5170446 0xd4403080fb8aa6))) (q (q (w 0xe1c41d8d43100a 0x24cc4ae88e50596 0x418449040619156 0x1d02135c26b0447) (w 0x7dc5478f0b01fe 0x7de28f8327093e 0x30dc15f8a831a19 0x12c2b985771486)) (q (w 0x3c2c64e8a42853b 0xcac025829d0482 0x1d0214ec6970a3e 0x9047858517193a) (w 0x320c1a88f6e8483 0xb2c12a8d1d1a86 0x24cc4ae8061070e 0x154c2b9857704d6)))) (q (q (q (w 0x1a5c0fb829d0482 0x2d428f842b041e 0x18601381830bbe 0x3432135c2e70445) (w 0x1d0464f82bf03ea 0xcac64e841301e6 0x2a3478585150a2e 0x35a0fac6970a3e)) (q (w 0x48c15180f32002 0xafc0b28d0d18ba 0x147c195804b1486 0x23945bf849281af) (w 0x9ac4d188ab1266 0x154c2b9857701ae 0x18434b81f703ea 0x2d428f842b041e))) (q (q (w 0x2f1a030c0270306 0x2d434b81f7053a 0x9ae03080270306 0x2e542b9857701ad) (w 0x7dc4dc895f03ea 0x2d4030826b0d2e 0x4082030c183004e 0x2a05ac97f07e2)) (q (w 0xf5c4a4897f0d26 0xb2c3c440d79266 0x247c79d892c83eb 0x18411190611256) (w 0x9ae1cd8c3683ef 0x4400786a519ad 0x15dc1358ae71596 0x1a5c01381770ae6))))) (q (q (q (q (w 0xc56830849c853b 0x3c9a1ebc61f175d 0x1adc42f87e3062a 0xa7434b80d706c6) (w 0x1840c18027110e 0xc5624c80b4853b 0xc54249cc2d1f91 0x5dc2a985730aee)) (q (w 0x148c0fb4177816a 0x2d40bb90690206 0x60c0138697053a 0x2da441940b580c2) (w 0x203c3bf8baf0ade 0x7a41f98e650f16 0x245c4ae90210596 0x40e4d188ab1292))) (q (q (w 0x200428b88b70bc9 0x79e0f3834c82ef 0x9020fbcbd5087d 0x77a135c26b15ce) (w 0x281c80a88511e86 0x147c6008f0b193a 0x144c5f3429d8d2e 0x24ca18ace85193e)) (q (w 0x12764d189ab164e 0x3c9c62b80291259 0x217c42c87e3147a 0x127624e8adb093f) (w 0x12744dc90df1359 0x114c22a83df0996 0xe6c36983150826 0x9ac14e855315ce)))) (q (q (q (w 0x147c0308887009a 0x60c05a85dd004e 0xf5c4ab426b8d2e 0x20441738955126e) (w 0x305c7138adb10be 0x147c03081830482 0x9ac34b8027016a 0x12645f28102816b)) (q (w 0x26e2081c5ef0cd6 0x154c08142418926 0x305a081c5770ae6 0x15dc120810303ee) (w 0x9ac05a85530ae6 0x60c01380610d2e 0x2d60dc906280c3 0x400c081cbd511d5))) (q (q (w 0x35b44d1424194fe 0x260404189b884d7 0x269445788e91236 0x268a041c97119c2) (w 0x337c67e429d9902 0xc2a1ebc0f9062b 0x137c827430b875e 0xc2c1eb8a7f2006)) (q (w 0x127c1a043af86f2 0xc2407c8a7f2006 0xc2c0fd8305075e 0x15dc2b98553064e) (w 0x1a5c01380610182 0x3e419483148617 0xc2c81c80b5062b 0x18406085770ae6)))))) (q (q (q (q (q (w 0xce205ac697004e 0x2cac185cb8d10ae 0x1e5c3858d371832 0x21ac43984e90f02) (w 0xd4c1888cb710da 0x25bc4ae88eb0b26 0x34321d7c9b920fe 0xf5e15f8ed503c2)) (q (w 0x4154670895f0106 0x1c0c3c5886b11d6 0xebc4d140838482 0x30cc29585ef0106) (w 0x19e03389b88107 0x338483483d712bd 0x1e3451e88eb20aa 0xa721d7c85f10b2))) (q (q (w 0x2e2c1d7834100ce 0x15cc0c1832b0106 0x2d412085230aee 0x18406085530d2e) (w 0xb9c4a64067804e 0x19c81c81b9208a 0x1a5c05a82410a46 0x9c03080c10aa6)) (q (w 0xfc01d851c80c3 0x36443c487fe80cf 0x23c64e40839016 0x10ec34e90a6816b) (w 0x1b9485340c18aea 0x9e01380610182 0x186046808f0c85 0x51c2f68d09010d)))) (q (q (q (w 0xc44747406180c2 0x333c4aa40c18596 0x614497418392be 0xb2c47742419256) (w 0xebe3188984853b 0x24421ebc4e312a1 0x1b14044443b8efa 0x9164fd824f048a)) (q (w 0xd1a229c28103b9 0x9ee161827104f6 0x25fc4a4904b1265 0x164c6034493931a) (w 0x12761658ccc8933 0x26c44a487631355 0x166c2ff449f9372 0x906120893289bf))) (q (q (w 0x2252288c327151d 0xf42e545e58622 0x130c2e34631884a 0x109450a86308c87) (w 0x165477b46318bb2 0x3962340c94f12ae 0x2d2a352c4e307e2 0x20942a58639049a)) (q (w 0x2b72362c5491f46 0x3f8c34084e31bc2 0x23240068ef5167e 0x3bd43248b3e8d03) (w 0x36464800c8da7 0x3e62340c6810da6 0x172410181c121f2 0xfc479a8bfa8407))))) (q (q (q (q (w 0x16546e846d392f2 0x1a92369c6d30c92 0x25144d3897b03a6 0x27c2352c6d31312) (w 0x32bc01f46d3884a 0x9c0308f0d13e2 0x17641f646ed8bda 0x399c00986d28ec7)) (q (w 0x1e262f6802700c2 0x1e3e34090f30019 0x14440cd0e71dde 0x171c3b186a10d46) (w 0x204487d88ad07b6 0x27341a3885f03b6 0x41c4582838f048a 0x9c376853f20ae))) (q (q (w 0x240a081a90bda 0x2062376c697193a 0x14435086a31022 0x1acc7b985c910be) (w 0x41c458282a3071e 0x32443c4834720ae 0x6a401386ed109a 0x1a5c64e80090282)) (q (w 0xd1c0ed8f388ddb 0x171c1228415007e 0x1a5c64e85ed160a 0x1bb42eb80090282) (w 0x93c76d4763804e 0x32441a38b050b8e 0x327437685d70ec6 0x1bb601386970bda)))) (q (q (q (w 0x27ec7868caf0115 0x25442af83428ec7 0x23c21c853e8687 0x2b2436747898122) (w 0xe3c7b383f1070e 0x25e240cd0570686 0x16542d4881d9a9e 0x217c47988110ea6)) (q (w 0x2d7c1a182cb139a 0xe3c82b8027142a 0xfc47164343a0e2 0x81451e88f311ce) (w 0x1adc87a885903f2 0x9241a3835103b6 0x12942a1814100e6 0x22c1a18fb90986))) (q (q (w 0x415c3c483f913f6 0x1d8c838838f0c82 0x2132124c0270dda 0x3bca1a1cc8b0d8a) (w 0x2d7c350868100a2 0x130c3218693142a 0x14fc12490570116 0x17b401387630f12)) (q (w 0x5040d48c650d2e 0x926376808f0012 0x14409183050f1d 0x20442ec86a10d46) (w 0x9640e0885f0b92 0x41c41a3838f0d66 0xd0c20e8c9120ae 0x50463281a90492))))))))) (q (q (q (q (q (q (q (q (w 0x23c01386970012 0x2152091c6ed0122 0x269c87e8943056e 0xd0e2eb8af08493) (w 0x24404780270246 0x1a842e341238dda 0x76c87d8fd50a2a 0x51c5828245068e)) (q (w 0x27ec2a086970282 0x423c5af806683b7 0x15040ed84230f12 0x4403341db93f6) (w 0x18473382458026 0x1b0476540618bda 0x3f541ee84950aa2 0x2c121c7c41d115a))) (q (q (w 0xe3c64e8c911af6 0x20040ed884d00c2 0x9c09186970bda 0x4043508b5c80c3) (w 0x145428e838f0a46 0x18404784231916 0x1a5c2f6884d1002 0x186013812303b6)) (q (w 0x2004080c41f1391 0xd2a091c027115a 0x3c8401341db9922 0x171c1ed803e871f) (w 0xf47cb43f98a7e 0x128c24d8688807b 0x5042e48551053e 0xe3c1ed84490a8e)))) (q (q (q (w 0x9c2e8803d07f2 0x221c7c6970bda 0x2bdc0088009828e 0x9c2e8838f871e) (w 0x25740c4850287f3 0x3122224d01f131a 0x5042e8827b0506 0x7e40e08c5f069e)) (q (w 0x2bc42e3841f0116 0xfe404780910b92 0x1a5c2f680270ba2 0x2bd41c7427b80c2) (w 0x9c03085d104f6 0x9ee15385ce80c3 0xa0e2fe8c550d9d 0x2a1a124c24912ad))) (q (q (w 0x2a0c2e4438fa016 0x9c05ac0b507f3 0x1b4a24dc69700c2 0x111c043806780ce) (w 0x21342a8904f02d6 0x151c2a0849508f2 0x9c2eb869700c2 0x3c3442689de888f)) (q (w 0x51c0a4834500ce 0x175c34b8061088e 0x9ec7454067804e 0x324423e8ea107b6) (w 0x151c2a08495083a 0x18424d80670d2e 0x1a9440c4447804e 0xe6c2e783ff1faa))))) (q (q (q (q (w 0x51c0a48b051506 0x415c03085d9088e 0x126c2eb806720e2 0x399a033c697004e) (w 0x327400890fb1a1e 0x17640338697004e 0x2d62223c0270936 0x43ec0ef8071083a)) (q (w 0x111c00c8027193a 0x9c24d85d900ce 0x84c5ec40678d2e 0x11dc426853e83bf) (w 0x324475042139916 0x48c0a489fb083a 0x24404783b10426 0x48e03080670d2e))) (q (q (w 0x2b7a223c4c316bd 0x14fc2a3841d068a 0x81422385c90bb2 0x23c03080270762) (w 0x1a5c09180670122 0x48e23b8a1880cf 0x154412c816d1e0d 0x165437b416d883a)) (q (w 0x174405a4495935a 0x19c34b8061004e 0x151c20f8284816b 0x174405a86430b8e) (w 0x323a142c02700ce 0x3e842e4449b80de 0xa1457b80b5011e 0x9c03385d100c2)))) (q (q (q (w 0x5240ef89fa80c3 0x252c3128bca80cf 0x3aa436740b59366 0x386449d40b5816a) (w 0xa161c3849e83bf 0x3e247ce86cb11cd 0x25ec3248978893f 0x26e4142895c8947)) (q (w 0x1296782881c850b 0x9261248ed5071d 0xfda0dec1bd0b91 0x1832124c2491e7e) (w 0x24921c7c24d0c6e 0xfdc1f88973162a 0x25ea1fbc8110fc6 0x40b449789450016))) (q (q (w 0x2a1c1c389808a87 0x2d47c48fe3121a 0x1ad442c8a3d093e 0x217c3c688110492) (w 0xd4482b82850d6a 0x3c1a05ac1e118be 0x92620e8c9104b2 0x29408088d514f2)) (q (w 0x15cc048808f0c82 0x29e4080900484b3 0x322c450884d0942 0x24404786a104b2) (w 0x18426385c7098a 0xec405a4259804e 0x23c12c8123040a 0x17642b9905f0122)))))) (q (q (q (q (q (w 0x18426385c70bae 0x172205ac697004e 0x375c4c042598546 0x28f447389b3135a) (w 0x127e42f88591022 0x184c55c8479007d 0x287c1a744a184a6 0x2c140a381990b53)) (q (w 0x17b601380b500c2 0x9641fc8ab91fa9 0x171c2f6808d11b2 0x17b605a8061004e) (w 0x1a060cb81990fb9 0x11e46ab8c910691 0x1a960cc8681007a 0x17b40138061028e))) (q (q (w 0xfe47a08fd48d83 0x17b436085850b8e 0x17b605a8061004e 0x1b062c28fd50b8d) (w 0xa1424f90571399 0x14f452881e6850b 0x127e73382530c26 0x2241ee853d069d)) (q (w 0x184345827b1572 0x48406c427b804e 0x1a8c0b281e702d2 0x3f5428981490186) (w 0x1614582827b0a1e 0x176402880b500c2 0x29413a80270bae 0x2962f680610c82)))) (q (q (q (w 0x11e46ab884d0c15 0x2c140a38681010e 0x2d403080a5093e 0x6f487d40a5804e) (w 0x5940cc820282cb 0xd1c503828482cb 0x43ec127849f04fe 0x175c2ec85530022)) (q (w 0x18405a80a502ca 0x34241424169804e 0x5a40a381991eb6 0x5942ec85d70d46) (w 0x1842a98027014a 0x40b428140a5816a 0x1a5c05240b59312 0x59626385c6814b))) (q (q (w 0x17440b280170d81 0x6f612c8ab882d3 0xfe40b4803d001e 0x29413a85d102ca) (w 0x3e620b4c02700c2 0x140a127c3f90942 0x257213ac95107ae 0x1a94127427b870e)) (q (w 0x171c1c78ffd0282 0x17440b2869702d2 0x5a60138061014a 0x3424648849b16a5) (w 0x440a38199190a 0x5940b4801915ee 0x9c05285d10d2e 0x2f24366406180c2))))) (q (q (q (q (w 0x5a657b8010814b 0x2f2a127c08d0b51 0x1e34418427f8c2e 0x126c6488aaa850b) (w 0x107e20f85c6869f 0x107c24fc3f90dbd 0x12860308027007a 0x124c35983f710bd)) (q (w 0x1a7434f903307ef 0x46a29ed05700a2 0x46e0a08c650352 0x1b6208cc6ab0231) (w 0x2bc460781230a7a 0x108c08285c903f2 0x4401380610b8e 0x411c49241238942))) (q (q (w 0x1acc60588651276 0x17b66268c0c8a7b 0x5b2340c3a10dbd 0x151c23b8469181e) (w 0x540a489fb001e 0x20020b6c0610d02 0x9c0458101181e 0x1843408b0500c2)) (q (w 0x1b62345c16d004e 0x1a040b681230d36 0x10542e3412380c2 0x4c01e46a58112) (w 0x15e401386a50d57 0xfda360c0610246 0x38ec08c43f7a0ae 0x4660a08c650236)))) (q (q (q (w 0xfda08dc1db0a89 0x7f4028811b0232 0x1b6c1ed85c904b2 0xe8420880890b8e) (w 0x4142bc80270d56 0x18409185750d82 0x1b8461c86aa8233 0x48c2bc80270232)) (q (w 0x408c101411980c2 0x3c1d081bc8237 0x15e4013811b0232 0x303208cc0610246) (w 0x46e30b8dd71c36 0x4c52f803f0b9d 0x12940e9893a837b 0x218458541db9bae))) (q (q (w 0x3482b81db13f2 0x1aa481981d90926 0x104436d86e10d4e 0x15e42a981bd0742) (w 0x4642eb85d900a2 0x48c2ba8105004e 0x109465441bd80c2 0x8920ecc0190022)) (q (w 0x7640de800f0742 0x15d42bc81190bae 0x46603080270246 0x12842bc8f4f161d) (w 0x4641798061004e 0x6f635486da8247 0x1a2c2bc8b0f1f6e 0xe7c17980270246))))))) (q (q (q (q (q (q (w 0x1722091c0610232 0xe7c10288fd037a 0x1b84208834e837b 0xd242bc86db161e) (w 0x48c00b814902da 0x464179839f037a 0x3e6208cc061004e 0x1744372815d14de)) (q (w 0x46603080270232 0x48e0a383a3049d 0x4642bd83a30011 0x24344bc400980c2) (w 0x190c2a34119930e 0x17447cc416d82ca 0x76e1b182e8837b 0x80e17b8a7b1fa5))) (q (q (w 0x257449988b51319 0x76e3c081da87ef 0x383a249cc3310be 0x12866a683a91506) (w 0x2a9a252c81114e5 0xd8c4e682cb0622 0x1aa61b180c08d17 0x15ec00946ab92b2)) (q (w 0xc7448f46c18af2 0x252467f896e8d8b 0x10e42238d408da7 0x97483e443989c2) (w 0x19cc5b981c684bb 0x641ed8e8a838f 0x1b7c0c889d90a8e 0xf6c2e34447811a)))) (q (q (q (w 0x1b7c0c889d90a8e 0x1bde0d183c08ddb 0x11f44ec806f08fd 0x37c443f447f98d2) (w 0x20440e985ae8ec7 0x26a430f89b48f1f 0x206676a895c8fbb 0x25ba080c1010025)) (q (w 0x21e449d481d971a 0x2eac4d5481f929e 0x3fac4a348259362 0x3b841d448759352) (w 0x3e6426185cc90f3 0x1b7c43c83a503fe 0x21ee04786ec90f3 0x221e36f843d07f1))) (q (q (w 0x184c46882a50db5 0x1b6c33d860c9113 0x10942e78a830546 0x10e2444c88908f2) (w 0x244211843d1f8e 0xe942cf44398aea 0x280c186895a8b3f 0x13b244ac0db03c2)) (q (w 0x320c85c44ed8b3a 0x14fc2a084710276 0x1f9c6c7413b9e1a 0x1f9e43f89468b3b) (w 0x1622114c5db0451 0x176c77048ad8912 0x22de25887da916b 0x1bc23680870295))))) (q (q (q (q (w 0x130c1ed89d88297 0x23c23b84e088db 0x23665e98a9c91ab 0x23c2424c2bf1091) (w 0x81c57548e79aaa 0x7262e981c891df 0x23ce0fe804b0455 0x151a4e4c3a30dbd)) (q (w 0x7fc7cd49dd88da 0x425c72e8dac940f 0x28264b689b51262 0x127e0468091093d) (w 0x22de30188b711c5 0x375a12dc27704b5 0x26a44d78b9d07f6 0x30ec05a427792fa))) (q (q (w 0x154c13b43fb92f6 0xfb62ed83ec84ef 0x7842718ae50a05 0x2b443b38215142b) (w 0xc7415b880d102e 0x251a50fcbeb03a6 0x26bc4c58a1f116a 0x9dc2ba85531352)) (q (w 0x287e2ca81ac84ef 0x1f4c3b8823f116d 0x2ce4000805f0e3a 0x203c4138d930a9e) (w 0x26843238913114e 0x278a000c9af0c2e 0x1fb440d8d3f112a 0x10242058913114e)))) (q (q (q (w 0x191c271859b17c2 0x14ac5f08001112b 0x262c76b84e3050e 0x191c2cd85530aea) (w 0xe8419989af1342 0x15d413b89a90172 0x22de2ec8ee084ef 0x24e408dc4d50235)) (q (w 0x138c30b90169453 0x30cc0ef85951866 0xadc4a441df89c6 0x218441e8e69168a) (w 0x28a46eb89f9101e 0x35cc4bf4a29a0ae 0x28a651489611276 0x77c4b18d4b0e09))) (q (q (w 0x22dc51486e11bbe 0x78469885cc83bf 0x205c5688767042a 0x16bc18e82b7101a) (w 0x185c45b8e011272 0x175c2a989630b2a 0x1e4c57185cc9453 0xc44611869507fe)) (q (w 0x1d8c49b4a3586f6 0x138c2ca8a349487 0x24f41a9827e94a3 0x30cc521837b14a2) (w 0x290e271850484ff 0x294649e88b91319 0x28a445b8f4f04fd 0x77e2a981df0bae)))))) (q (q (q (q (q (w 0x1e343f78a1505e9 0x15d400481de84ff 0x1b6a0efc277004e 0x26ac1bc8a158dc2) (w 0x74c18e88b91502 0x22e615b82cd06a6 0x25a445c88b71285 0x9dc004802703be)) (q (w 0x25141a98ec683bf 0x308a45cc97b116e 0x26242a983ed07fe 0x1b8482b85ae9453) (w 0x25643c18ddf13f2 0x251451a81d310fe 0x26242a982cd1452 0x22e42eb89a70b2a))) (q (q (w 0x40b44d3896b0b2a 0x24013857503be 0x21f434c41df84ee 0x210c46642778742) (w 0x1bc0b38fb50a8a 0x3bbc0d4815b02c6 0x15d4293857b0af2 0x2cd4498415b80a2)) (q (w 0x1654382895b09c6 0x154c196815b001a 0x2bea006c96d0aea 0x9dc00683a510fa) (w 0x79a006c1df1dc6 0xe840a4887d069e 0x1b5c343415b802e 0x21440ee82a90502)))) (q (q (q (w 0x212412d868882cf 0x8a41978441074a 0xfb40b388f30456 0x59e57b82bf03fa) (w 0x16542718a3512b5 0x30cc4b6898b1352 0x81c1d28fec83bb 0x5c0ad816703ba)) (q (w 0x340e48af70d4a 0x77c2bc85750aa6 0xfc47a889a8801b 0x56e4be89b50fba) (w 0x3405c827703bd 0x1d345fb400d8aea 0x3d6415e41679a72 0x360ef800d004e))) (q (q (w 0x7261f581d11e09 0x251a0e8c6bd0c19 0x173c86481e119e2 0x256c281837b07fe) (w 0x77656889d71316 0x25f20efc37b19dd 0x8a677085db17f6 0x96e20881df12d9)) (q (w 0x251c86483ff0451 0x7743d287bf04b6 0x10444b6855312b6 0x96e2ba898b09c6) (w 0x24c406d819d1ab1 0x2c1c521858f215a 0x2b4440384d508f2 0x10941a982cd0efe))))) (q (q (q (q (w 0x1efc3e2852712fa 0x154c11485db0f82 0x25b42ba898b0af2 0x173c1ff85c90822) (w 0x21fa13bc00d040e 0xffc13b894716ce 0x377c10385cf0a6e 0x10444b6855304b6)) (q (w 0x262c27189af001a 0x31b435a425b8aea 0x26d4271850306ae 0x18541ff898b12da) (w 0x1b6c153904f0b9e 0x10442a9825b0dde 0x172212dc00d0aea 0x77447782071112))) (q (q (w 0x26d42718a6910b2 0x96c5e6898b12da 0x10442bd85790aa6 0x15d405c8575001a) (w 0x18aa0eec00d0822 0x16244568d1302ce 0x25bc69c8b6f0e9a 0x3cda0b3ca6b12d6)) (q (w 0xfe42e786130bae 0x15e42ba82a7054a 0x1b4a12dc0270af6 0x1b844d888b70822) (w 0x96c15e80270db6 0x25744a4837b062e 0x1b6c370841112de 0x77401388b704b6)))) (q (q (q (w 0x3d5c4b04277801a 0x25ac2e38cd50bae 0x201412381668503 0x1fb43f78a4114c6) (w 0x258c14083ff1a5e 0x59e46388f912d6 0x3e12123c0331839 0xf7c40f84cb1a62)) (q (w 0x1c2c5b78b9d0b12 0x21943f187ef1012 0x22dc534885f10c6 0x217a140c357004e) (w 0x29a4169831704fe 0xa044ac894515c2 0x1b840b38027116e 0x9c12d82bd0db6))) (q (q (w 0xa1c006841103ba 0xa0613b85530aea 0x262449e835711ed 0x59c14085e712a2) (w 0xa1c2ba855304ee 0x1b6c37082bd0822 0x77401388b704b6 0x1a6c2e44167801a)) (q (w 0x9c12d86db040e 0x3600681dd02ce 0x173c01341679856 0x3c008803f02ce) (w 0x15ec00686c114be 0xf6c270400d8af2 0x3e0c3618c2482cf 0x165461141dd8c1a)))))))) (q (q (q (q (q (q (w 0x8a40ef894684b7 0x1fc43fa87c50e16 0x28144d784e30a06 0xe944ad868112da) (w 0x1b7c1538ae50dbe 0x59c2e741df801a 0xd541df4167802e 0x8a673e8db10e2e)) (q (w 0x71474342779ce2 0x1d843c681c305de 0x290466282770f52 0xadc47088a709c6) (w 0x371c11441c3862e 0x20f41e281550b0e 0xadc18b81c30f4e 0x76421588b5128e))) (q (q (w 0xa941bc808d0112 0xa9c1d2895b114e 0x1c4c4e180910a02 0xa1c47089130e4a) (w 0x251a0aac55d0ac2 0xc5c49881c398c2 0x9dc177897d061e 0x1e943c58dd7198a)) (q (w 0x1edc0d4880d0fbe 0x276405f813f0e1a 0x28740ee89a917fe 0x270c1698155014e) (w 0x244c4b689af12b6 0x15842ae88a711c2 0x1b64502828703be 0x138c1d282a506f2)))) (q (q (q (w 0xa9c046868102ce 0x2fe048800d0dbe 0x20aacacf1fdd 0x2f8444a8a41155e) (w 0x26bc323833309c6 0x20b2000c9a10b36 0x36c42598aaf149e 0x34ac3398675056a)) (q (w 0x15744e18853107a 0x138c30b80010ac2 0x244c47088a70666 0x26a44d089af0c8e) (w 0xa1c29584110742 0x9dc4e14001817e 0x405c41a994d6 0x3450280bf0a02))) (q (q (w 0x127c57588888003 0x1b7c153808d0122 0x138c2ca8f30817f 0x26a44da895b0fba) (w 0x1a041d280bf12da 0x140400686df1842 0x158473a40bf8002 0x1c945da891c83b3)) (q (w 0xb543f78c3103b2 0x2c2c796885f05ae 0x244c47088a70fba 0x26d44d4859b09c6) (w 0x10447d4895b03bb 0x405f89a10172 0x6143800d0a02 0x258205fc4131f01))))) (q (q (q (q (w 0xa940e841df97f6 0x19ec82741d18db2 0x343404277893e 0x28ec0b3847e8503) (w 0x24436f841b054e 0xffc5fd42a9811a 0x205451d87c7065b 0x25f40b38dd708fe)) (q (w 0x24436f82a9054e 0x2fa154c9a9011a 0x32fc49840bf802e 0x11fc28b8521065f) (w 0x2684588897d017e 0x23404885950552 0x26a44ad837b135e 0x2814000898b12da))) (q (q (w 0x314a140c281001a 0x44c5828103a2 0x7460068fa9001a 0x44c08a84a1128d) (w 0x28ec28a806d1746 0x2444ec846d02ce 0xe844b682a7011a 0x19f468e41138a8e)) (q (w 0x1484025817708ae 0x2e8c4a3853912fa 0x9dc016806d1342 0x24c42a08113191a) (w 0xb4c19d8c13024a 0x2384453808d12b6 0x262c36c83791226 0x217c3c683571842)))) (q (q (q (w 0x21943858859146e 0x1b7c1d0896d14d2 0x7444da800d0002 0x600686df074a) (w 0x1b641d2869b110d 0x34004808d0dbe 0x25f2000c001004e 0x3436f402d87e2)) (q (w 0x1e241b881008227 0x5de35f853e822b 0x22c0fc85cf0986 0x2cba08ac6d9022a) (w 0x7460068a05005a 0x2bc213bc9e7086d 0x1812140c0010bb6 0xd841f242a9847e))) (q (q (w 0x2f2c3d4883f06be 0xc5c47088a70f1e 0x185c4a382b712b6 0xde44d4864d0b2a) (w 0x44c1d181d10502 0xd3e0068a05135e 0xe8c0e8828110e9 0x28144d7834f0226)) (q (w 0x7460068e9b001a 0x255a140c5db10f5 0x6a21a7c96906f6 0xdec2718c7d0972) (w 0x1574697435585a6 0x8f45a781a906e3 0x3942ff85fd0476 0x1e4c1bd82f706aa)))))) (q (q (q (w 0x1dcc52786950e16 0x138c3a988290eaa 0xa044a341a985a6 0x375c4be81a9062e) (w 0x1d4452789f9198a 0xb4c2ca86170eaa 0x256c4b6817109c6 0x244c6c7898b1352)) (q (w 0x16dc00088a711c2 0x26bc0e8800d087a 0x3f720b8c00d140a 0x3afc46741a983fe) (w 0xdb2140c0370066 0x204451b87870e46 0x2c6c6eb880d102e 0x129c0d48c1b12fa))) (w 0xd4c48988e1114e 0x3f64341893085ef 0x11cc0ff82f71b1e 0x17bc353059a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114554543),(3,15089733908562725355524),(4,16711901371),(5,45084876021785),(6,17114587355),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169328549060628),(19,16711991515),(20,22818037785),(21,132506654793897),(22,16644636741),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,1044962120163410066),(31,109414427410578),(32,140204444532860),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(44,11275329595),(47,15089778950057228369924),(48,139654688628923),(49,68726725337161),(50,1396146674501730326),(51,8634076146023695605907),(52,188022595969046),(53,2194800032385321308686015562851482927395126465505192361988),(54,1049465171914481850),(57,13691617436),(63,14942214005766452543494),(64,170432825581606),(65,62267059191501591061659698),(66,68727060840521),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,22817759252),(74,75263602201309745218134152),(77,175925887434769),(79,792373507637275007030577659936),(80,27985281092),(81,210015244574799),(82,572025879535534140),(87,310768716663095302),(90,12618653927983163359302),(92,126458535788730),(93,126033542186047456325828627),(94,106663500767381),(95,8191322753160931885214),(96,68723503718420),(107,1135017068535677052),(108,10470228117),(111,4685954936513512529942),(112,12618144951404268347417),(115,421967250557172199599835668075929242042372),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(119,873787398823288983),(125,23624146969),(128,8523382158137434161310),(129,837769594772889694),(130,963870386419851410),(135,16926990841653790263918600),(137,17114554558),(138,347130055780510260714427736015612597747858),(140,8634040106775879753834),(141,62129588215849),(145,9408893440313749946527),(153,14757800614821955338267),(157,8892389111500992372895),(162,986394981894971547),(165,66196252703304158041825426),(169,4036884103174352600383045021661798129329340455),(170,8855482102108055453832),(172,15384854791045540691988),(173,138555110015176),(174,1148554810351902895),(176,22818234455),(178,127558852796623),(179,69823657423509095141654686),(180,1044962120968724638),(182,1044962121841500314),(184,631425893744273595374887420086),(187,1157564207355093194),(188,140202431078590),(192,115465033918152339079446559),(193,9372081028507381448758),(194,69827377897575),(196,188574767702071),(212,1040445326866440361),(213,10805821592),(214,227055728476219),(218,1540282755446136857),(220,17047027771),(221,126034132481866612198375459),(222,9187564043224971853982),(223,102266259726501),(225,614079014797106730654195941416),(227,13577704450542265024620),(228,59153181378571353346501809522629279750),(231,528167416438781947352371425273775267119108),(232,631425893744273595374887420091),(236,1540278906819895327),(237,1896084166358220836),(238,76171477274681141436538926),(239,12101964934541105217594),(242,1612349146650714147),(243,103366643802266),(248,10846928735012546469922),(249,10847144907794660253730),(250,40135865737241),(251,8634112154474447347806),(256,72544109439018734414512264),(257,37781219511454120752185366),(260,819750800968704162),(261,762591920384044119604603256838),(262,574473698252265855907775398024),(264,61151709215533953891821776364190113831),(265,9298240006267699159247),(267,162730472685576),(268,68727060914249),(271,7951576108575361786147478660317190),(273,100065759698998),(274,140204444557502),(276,4382532011717853905141649793682105619584172036),(288,9298240003514221715480),(290,8191322755908301471890),(291,193134968324319696343904960528),(292,623992510114726386069910339731),(293,1148554810351870127),(295,8633932013240480686234),(296,1531323939065315382),(300,127558852403371),(301,3948026617973076181042),(302,4787228079226556281432398798061730),(305,117658147291287),(307,11216124833512066236456),(308,8389058585),(309,13135216814039457407012),(310,1616846146054275108),(313,126457461932231),(314,12618536816799457525814),(315,812112847091835652280317968417),(317,1135007170179334207),(319,1042415332012752669413497823282),(320,22952984583),(321,38387453542908282603651134),(322,231451358846998),(324,3568263526443546791099684667418792828747341842),(325,1914091971288031279),(330,8560262138234816569415),(331,61026922324015),(333,128452426897000134244384806),(334,169328817659929),(340,60153611234756722313895573175625154594),(343,7969822186296669437973),(345,11806479191216153272361),(348,11216124826914795126824),(349,14094366441083222614110),(350,140204444623038),(353,97318457409704),(354,131953275027628),(355,131953275027624),(356,9298240005714318688366),(371,972895725535862839),(375,1396163717200535577),(379,23295447951823679880082760789325111666866634842168),(381,572017632728244265),(383,1080992568865448047),(389,29233534107908906318995372638975379340299344248850),(394,9187446935889221238937),(400,67103537305263849730162838),(406,180333262544969),(407,136349642899515),(410,231454446247977),(411,99436436329816806195019802),(414,77078319240438877385253051),(416,208922914275453),(417,1121523314298568862),(423,1053944579600760895),(428,1387141124581597225),(436,25502392365),(437,1058449279075852442),(438,571693153679356724009743515909310776393732),(440,188022327468102),(441,16912982202),(442,1663173),(454,118477608298068373619736582),(455,132506923262125),(459,115463853326510728799469599),(469,139650796044470),(470,1040435979809480854),(471,9298240003518382465110),(473,56629412683817),(477,13577312604386650169377),(484,68726054076466),(488,4685968444563615531067),(489,3652793136153727483908),(490,125736255201705019729961010),(491,117659958665270),(492,127248814424268758606872626),(497,227057674674231),(499,462796979918535004008360628671263985942532),(502,1040442028130164905),(503,10940022933),(506,139650191056955),(507,76170222661923889081729083),(508,1044962120968954014),(509,871613159669885799982942634053),(510,8560081976655522889765),(513,106397868842560290361507872),(518,12027664488512367419458),(519,12027736546106405347394),(526,16913244333),(527,127558852665539),(530,963883583378350274),(531,1035941177416278210),(532,1035945575865442498),(534,1927017100693637863179502787624964),(537,4685981958111276548134),(540,5172593874693108241112054520823966),(541,226503422304292),(542,1148539964663218358),(543,14094366441082954178654),(545,1049460773398061206),(546,141304291860720),(547,42374193265061869552690615295661228191),(548,628949710179635089793941651526),(549,138554169589859),(553,15906152610),(563,267897727120140612170597113742653769388235147372969988),(579,7343049350197241128486661276581930),(583,15680218895398507987012),(585,14057256753761316438052),(586,9372081025207772823678),(588,187473981136964),(589,16913113277),(590,210563054059575),(593,8855491107653075984456),(594,1896084170183860260),(598,1657386792527847503),(599,210015244394575),(603,38387564223372725196677199),(604,1540292101295194191),(616,193520355352649),(619,12396716465226540220488),(621,193530690732126),(622,114912791199944),(623,13355938164705535516714),(624,8191340768108593004690),(630,463922444504686642),(631,1540282755445858323),(632,14647124667723489001476),(633,15238064547260976152670),(634,107606942218117505527971846),(646,56831109137904124992277285376623132694),(648,1121499123834806441),(653,2883601),(662,2535573579910046760885642171220018),(670,495226796206949134875767750718),(673,8855401035663280373872),(678,16913244378),(679,23891632173),(691,1540287703517159503),(695,169328549183517),(718,631425591512823188719278710958),(719,9408663732542290206870),(720,17780432595306561345418996226648489988),(724,8633932013241286017178),(730,23891640325),(736,1062978717293699247),(737,594281344155407496812338331784),(754,12215058489),(755,1711506411228708950),(758,1715933587683541033),(768,1657386792662171695),(772,20736843798),(792,616563962926336436769712840850),(796,139104127639708),(797,139103993028781),(798,23623090207),(799,107598382906308073802039302),(800,138554573168874),(801,127558852665547),(812,68726054076471),(819,562167573919715776909369585446283225726982),(820,2555858464789129534723152861593606),(827,500914421684320078174888386807470143619076),(832,140202632241327),(837,68726724943892),(842,237501088940082),(852,8389058580),(853,1080963974516572180),(861,69787045924535445228581721774913273860),(866,92369177747480),(867,169330361171997),(878,1153061707239088287),(883,117269973957713831009583108),(886,631420150756321099780917411999),(888,14351864145614343290884),(889,27985420396),(890,14499438098204019703812),(891,1441185969646010397),(892,14647012050793696116740),(893,14794586003383372529668),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(897,3416189),(899,53881573244964),(900,22885146684),(901,3547457),(902,227055728476210),(905,3252489),(906,14315015698961427202052),(907,14499483139698522718212),(908,14610163604140780027908),(909,14794640053176776130566),(910,14942204997467551956996),(911,15495535255487798001684),(912,14351918195407746891782),(914,14610172612439680614406),(915,129660651731338809508601876),(916,124825206662251983023669283),(917,2785285),(918,130869835760325128897200163),(919,3186967),(921,3252503),(925,3449113),(927,106394327617195022127808606),(928,113261375897751),(929,3186971),(930,3219739),(933,970579147049783329211019296774),(934,23623032863),(935,15495751454661412470852),(936,233103042428978),(937,231453774987314),(938,235302065684530),(940,3252519),(944,3449129),(945,62129588101161),(947,3547433),(948,3186987),(949,3219755),(951,9445854489604351402137),(953,3514711),(957,38387342839901100647579680),(959,3416373),(960,3449141),(962,14094370921041806483550),(963,3547445),(966,3449143),(969,3547447),(970,1391646373677776938),(971,3416379),(974,3547451),(976,122106156644342787438133278),(977,106663500726277),(981,4685954936513512472608),(983,572019281995948105),(984,3383643),(985,3514715),(986,3416411),(987,229254751731762),(989,3252551),(993,3449161),(994,3481929),(995,3514697),(996,9187383865151929393300),(997,68726054076475),(998,3219787),(1000,10441334570166161858626),(1002,106663500726289),(1003,11806479219253901189161),(1005,1486237360290619461),(1006,138555110015085),(1008,6308945945),(1009,3449173),(1011,169341435052091),(1013,23019110432),(1015,3449175),(1017,981891382267494490),(1019,873800593164091450),(1020,873790697559441448),(1022,1117019164847874155),(1023,927837191354384408),(1024,138553365061829),(1028,3514721),(1029,927851486079336520),(1031,3416421),(1032,3449189),(1033,1720477324451766382),(1036,11438116332869899501606),(1038,11585690287658599170074),(1042,109417084915129651676692554),(1043,3416427),(1045,3481963),(1048,170428463505430),(1049,2515296122368746694291070814126084),(1050,1135043461244567752),(1051,59380205314121),(1052,129758144192675),(1053,15532482791228523462660),(1056,3481969),(1058,2810167),(1059,136352462291090),(1060,8892186428074263658665),(1061,873798394140835894),(1062,138554573168861),(1063,16107577515),(1064,1400997),(1066,279256165937184806),(1067,3568263526443546791099684667418794478014783506),(1069,28186746940),(1070,1441184869328953369),(1075,12618626906386405867542),(1076,15772237997),(1083,118789948645294962523635716),(1084,631419546256477261474689261726),(1086,140204713058494),(1087,20670013481),(1088,209463542431799),(1089,2545817330752501710854),(1093,1441184869865873447),(1095,1540300897656692758),(1097,636374026533547846395690778760),(1099,1441249191698858040),(1101,68723436617769),(1103,1387141674337361955),(1104,1135039063264952522),(1106,1720444883825385534),(1108,101167351193623),(1110,193520355352645),(1112,1603321603276742676),(1113,17613853160288775911932482322849480708),(1115,136904701239465),(1118,129758144110765),(1120,968378385838825619),(1122,8043600154838470156311),(1124,100066833662009),(1128,1157557611157856458),(1130,8670969634171181809810),(1132,209463877877798),(1133,1720444882952609847),(1135,131957099831405),(1137,195720318378052),(1139,162738995658769),(1141,1720477324451766366),(1150,1148520721666203814),(1152,27985109060),(1154,981897980142665818),(1155,231453774987319),(1156,193141617416390632146481496068),(1158,68727060750409),(1160,169328817659940),(1162,169333179736100),(1164,11437553315291949621286),(1245,972895730301067417),(1246,15771476011),(1247,8389484589),(1248,1612349146651091011),(1249,14462598659850004201478),(1250,1582191371073917402547305542893572),(1251,1153061708111864023),(1252,140202632241311),(1253,9408961005855381840073),(1254,25502392428),(1255,25502392433),(1256,10805821589),(1257,1148538865957069002),(1258,1148547112361484495),(1259,3383607),(1260,8634076146023695663258),(1261,1541626551262151142884897198227460),(1262,1053964373293850778),(1263,1062978719374139562),(1264,1541626551262151142886546465669124),(1265,1612350796187099174),(1266,145655974592827369775372087065332959723524),(1267,342297763620593673),(1268,129205368479914),(1269,15385642972109836083250),(1270,10330505466592283009044),(1271,441402795825184788),(1272,8523323612441722732690),(1273,26296424243130092193464339),(1274,56631157776457),(1275,138665908974841367788668502024),(1276,3481957),(1277,999920078253678739),(1278,140202162479263),(1279,3481959),(1280,2941239),(1281,2089303614319446410256819423412228),(1282,140204713058526),(1283,8560329695528098390185),(1284,1135043458022703166),(1285,1630363545428901930),(1286,140204444623070),(1287,3959873561),(1288,208924256993406),(1289,1630371791967707210),(1290,140204713124030),(1291,1630365194897940522),(1292,129206173786275),(1293,1342104578082299938),(1294,1769969080590188548),(1295,227056332455995),(1296,195720653889581),(1297,195719647010852),(1298,3383655),(1299,563009333626593339),(1301,1121523315238314150),(1302,1040449724912836774),(1303,4685954936513512489010),(1304,3137879),(1305,932356736383549611),(1307,3383611),(1308,195719982514212),(1309,1148538315932745878),(1310,3383679),(1311,2924853),(1312,3416405),(1314,2793753),(1315,369328158551719956),(1316,369325959125696537),(1317,2924885),(1318,369335305377226772),(1319,3514709),(1320,76170222598852051271639096),(1322,210015244476475),(1323,229265087856874),(1324,12618716999275512823830),(1325,20871340073),(1326,1873541430350741512),(1327,113261375971486),(1328,27985420348),(1329,3416445),(1330,1058466323385409690),(1331,138551150084245),(1332,25502392379),(1333,22817726469),(1334,4685981960860928294960),(1335,140754602909903),(1336,12617964804669589348371),(1337,1603350194404778020),(1338,210015244378174),(1339,1144036913717887150),(1342,230905831211037),(1343,1144052856300699774),(1344,2287666511907308044324),(1345,113262516822174),(1346,3137877),(1348,1116993324109840424),(1349,2809981),(1352,127558852731081),(1353,140754602877135),(1354,210015244443710),(1355,1148521271623344282),(1356,127558852468905),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121493),(1362,27985068067),(1364,23891599365),(1366,68725785452569),(1367,22817685533),(1368,562982942528651300),(1369,1860056472475123774),(1370,136351656140851),(1371,1720444883556876367),(1373,860289795624386711),(1374,68723637968938),(1375,2892117),(1376,136901680922682),(1377,209465354575913),(1378,210565000257558),(1379,208915598811195),(1382,495455339551465542),(1384,3383639),(1385,51682885550100),(1386,572013783364026447),(1387,14351972229807048187922),(1388,210015244501047),(1389,3113085),(1390,210015244443703),(1393,11437733460926311882802),(1396,1040432681274646678),(1397,132506654941350),(1398,1040449724912951449),(1399,195735887355940),(1400,1044962120633270430),(1401,12214829110),(1402,127558852731087),(1404,70126220762173494508462216),(1406,57491281268285435705404506314727538692),(1407,59380540784713),(1408,23958888556),(1409,8389484585),(1410,127007418859678),(1412,25569148948),(1413,25502392427),(1414,12618036868861838114889),(1416,508965588677967945),(1417,22817685529),(1419,1035941175671111782),(1420,127007083511977),(1421,62129789821001),(1422,18790686742),(1423,100065961246871),(1424,175925820317728),(1425,1387141124581466137),(1426,1657386792662163497),(1428,1441182670104338464),(1429,11807303349947962114093),(1430,102266125508775),(1431,1117024664688443460),(1433,38387453335714659312222246),(1435,27917492246),(1436,23891632205),(1437,841822198813586635986598674436),(1440,1531268957846528037),(1441,1612358492768493606),(1442,1657386792527667248),(1443,1612358492768493638),(1444,563009332888174612),(1446,1720444884228071511),(1447,30830375736082308503060484),(1448,486442641329111076),(1450,14027415752),(1451,7158066364011812626543),(1453,139654621216831),(1454,1044962120432017571),(1455,127006882062499),(1456,22817726484),(1457,1121496923871953046),(1458,1720444884228071518),(1461,193520154107984),(1462,1585329197349003337),(1463,22817726532),(1464,22817759305),(1466,562999985160257561),(1467,15772237867),(1468,23623090201),(1469,423386199232012313),(1470,10920981429183024775176),(1472,1135039062392660177),(1473,100066832859173),(1474,210015244501023),(1475,8389017625),(1476,12618617908530785214546),(1477,15705358435),(1478,172627486793754),(1479,1612349146650828835),(1480,65289927183393321821347976),(1481,25703366724),(1482,1143997876692557879),(1483,3449191),(1484,1616862092395864126),(1485,4685896363877215911974),(1486,193521630560329),(1487,1387139474911428633),(1488,59380540596265),(1489,11438098344863561375785),(1491,572015983461122086),(1492,245135098992517563206298812420),(1494,569483248557709473859642834972),(1495,195720318345257),(1496,2089281327771039405301756061679620),(1497,1612350796187099206),(1498,2089303612203088261587729672962052),(1499,1414199006632304682),(1500,9445818460806661603504),(1501,3121505),(1502,23690453052),(1503,68725785460768),(1504,8389378080),(1505,1004422027338637506),(1506,209465488818270),(1511,25636626463),(1512,562982942528651305),(1514,3137661),(1517,208915598811243),(1518,25703464992),(1519,193521630388249),(1520,33249260510085932840009798),(1521,1058467423165186204),(1524,4685981949314378358857),(1526,210015244632123),(1528,127558852354211),(1529,1585336893124976672),(1530,4685981958111276711986),(1532,31133455808773400576704534),(1533,180327490854982),(1534,22817611796),(1537,11585127268431583174682),(1538,69827377422358),(1540,28253503523),(1541,68727060709449),(1542,1657386792527724585),(1543,140204713124062),(1544,1896067126008225817),(1545,1441220604195168281),(1549,17114579007),(1550,1582161660512826952449269436645382),(1551,8523364145387386757278),(1553,3615985224646304251954),(1555,1607818056078606372),(1556,999917328065355935),(1559,1153061706769293471),(1560,127254089670632093171892228),(1561,12483739699),(1562,53881573285929),(1563,129205368479919),(1565,1585318750780448837),(1566,11437247068867953836070),(1567,1396148323836420134),(1568,1067475172176011466),(1570,7047228253789777281062),(1571,873798943896707223),(1573,1040435979876753577),(1574,3121521),(1575,563012083009773609),(1576,196819964190758),(1577,140202431144126),(1578,3137899),(1579,1720444883825385566),(1580,1720444883825385563),(1581,9445854480257496055977),(1582,9187383865151929393302),(1584,60755311598650549368701076),(1585,69826370822170),(1586,1269909),(1587,1153058407294771353),(1588,999919527357005975),(1589,195721459228713),(1591,3468379737511575207961),(1592,1711436585461702716),(1593,8523309097),(1594,1540282755714834502),(1595,1540300897656692806),(1596,210015244214303),(1597,53881573097497),(1598,11437481256048577101871),(1599,1441185969377378333),(1601,132507057873052),(1603,129207449116877),(1604,65289410679062857581273236),(1605,129758144454863),(1606,8670969634170376544442),(1609,175926021685273),(1610,13355951675504417628234),(1611,1144042956669296749),(1612,210015244501051),(1616,132506654941382),(1617,1058468521871622306),(1618,132506923384988),(1619,1085496715363246236),(1621,1053942376752324662),(1622,193521361985568),(1624,11806479189566885912624),(1625,8560293671679284551816),(1626,1148554259388358830),(1627,4685914399168258334775),(1628,11437260581316170539046),(1629,139652608213087),(1630,1540282755714834454),(1631,4161232921),(1632,2842965),(1633,126458199302230),(1634,22817685581),(1635,9445854494552153727129),(1637,56630352240681),(1640,1544778657552711748),(1641,28317832031714857941190544562782150670487830790150),(1642,1080966173539803194),(1643,873799495061880978),(1644,1144042955796766823),(1645,136903559970902),(1648,1144016572148334655),(1649,15121510078609214046209153087049875460),(1650,1085494517279744158),(1651,21103076649220553042591711637287256068),(1652,973055027054585144357029019652),(1653,8855364992571938938989),(1654,11437553315291949621270),(1655,1441214007326761001),(1657,4683302148164747874172463977097869418901323780),(1658,50033618190409),(1660,1657386792661942313),(1662,968378385838825625),(1664,16644915299),(1665,23624032350),(1666,819738703454191666),(1667,999917878961954969),(1669,208923316928637),(1672,136904701567177),(1673,279798931323641768027426439172),(1674,188025011888150),(1675,12987588775371285798936),(1676,1751945887061426180),(1677,9408825884121323061434),(1679,2941209),(1680,16980328538),(1681,7969853728537095381128),(1682,1720444883825385559),(1683,129207314800813),(1684,195720318058537),(1685,202317723713613),(1686,12101424440460393652249),(1687,188022797295686),(1689,1612347497383387183),(1690,170430141227039),(1691,169328750559261),(1692,23623090205),(1693,1896151796926922802),(1694,175925820325919),(1695,188022797295638),(1698,231454378844210),(1699,1585329197550247968),(1700,9335110969269954240684),(1702,113812272791734),(1703,195720318099492),(1704,188026622558295),(1705,210030344265807),(1711,139652339056723),(1713,8560262138234951237701),(1714,3440765),(1715,1769960285570908164),(1717,127008023060646),(1719,132506655056073),(1720,180324806475784),(1722,1121518367435841689),(1723,563012082740985903),(1724,9445854489053589078169),(1726,2785299),(1727,10441199443482421362692),(1728,169328750395421),(1729,27985420347),(1730,1540282755445907475),(1731,140754602647735),(1732,210015244443679),(1733,1117021365884412015),(1734,209463273979936),(1735,136353267695774),(1736,927837192025522216),(1737,107603548611752918073442322),(1739,69827377741883),(1740,572025878260203579),(1741,139653412798563),(1742,1540282755446251587),(1743,1603350193733214249),(1744,15839617067),(1745,10256777031044749778965),(1746,1612347497383321641),(1747,15839617099),(1748,196819494387719),(1749,12765570287405265018909),(1750,175926021677081),(1751,175930383753241),(1752,2292105426830165765949484571869188),(1754,1058458075168858268),(1755,1441221707330707497),(1756,1121523315708190921),(1757,563009331009085466),(1759,1441214007326613529),(1760,22817759300),(1762,9777116656828877504516),(1764,23690453100),(1765,9150666051477522923688),(1766,195720653676585),(1767,1878059875398467634),(1770,227056332455986),(1771,195720653922377),(1772,56221839725553345283408008),(1773,202317723713553),(1774,196269402898482),(1775,140754602614959),(1778,572019282264440900),(1779,69293757475227655951591536359859421190),(1780,841892324332669875820286754820),(1781,1387136175772565529),(1782,117661368910023),(1783,3947932027535749431337),(1785,11806425148020893351983),(1786,187473309876274),(1787,138552827412563),(1788,1715923141182242890),(1789,9408879931715770310831),(1790,190221820583962),(1791,14315177848892333588552),(1793,169328817414163),(1794,1148554810351902903),(1795,11437233557518980341782),(1797,9408960992110412554423),(1798,140202162643134),(1800,486442641329258546),(1801,1148521271623344298),(1802,1896052830545313828),(1803,1896074820777869348),(1804,508965587268288553),(1808,231455587139625),(1809,1342104577746755623),(1812,104466155413658),(1813,170980635459634),(1816,22817759257),(1817,140202632011927),(1818,131954952347757),(1820,8389091353),(1822,1053968765031170098),(1823,860289795624386715),(1826,53881573244978),(1827,170849024859902946555495235588),(1828,170849024859871421358103642116),(1830,6308904985),(1831,7969822187946138304648),(1832,172627285237786),(1834,65289410679062857648423062),(1835,10920981429183024775204),(1837,1751954682080706564),(1838,3121473),(1839,13208364209366475874383),(1840,986407080079646870),(1841,229256563671090),(1842,11437553313642615029798),(1843,129758144192687),(1844,208915598770235),(1846,911217564834510596294926811183),(1847,999917328266371222),(1849,186922815856717),(1851,176480005750844),(1852,14647174204573161676866),(1855,3800452665383399768119),(1856,93998668357907540909416473),(1857,115465181766875636000579666),(1858,8560262138234951712904),(1860,117572721930475793989894150),(1863,562982942528651284),(1864,1135020367473262716),(1866,12617982821817683206169),(1868,17181958239),(1869,140202632241335),(1871,25703407684),(1873,1441220604396503088),(1874,38386752472029849033523238),(1875,96718677534442727338729509),(1878,2629757),(1879,1657386792661884976),(1880,13208364209366475989071),(1882,1058450378587496602),(1883,1657386792661884969),(1884,131954214576300),(1885,132506654679206),(1886,8191322751511396016295),(1888,188022595969094),(1889,1540287703517159497),(1890,169328549142548),(1892,1720444884026613847),(1897,1396149973036711974),(1898,170428463505446),(1899,6308945949),(1900,1387168615258095672),(1903,927841590474686518),(1905,132506654728361),(1907,3137883),(1911,534854781291855223646099546248),(1912,210015244476471),(1918,1715905546915610656),(1920,68727060840516),(1921,14462751801482010001480),(1922,195721459228708),(1928,209465354584105),(1929,8389492777),(1930,136904701452486),(1932,970583377699784130053646974982),(1933,1387141674337493012),(1934,27985420401),(1936,136905372786886),(1937,563009333626552370),(1938,1531362421972631634),(1940,195720318345284),(1941,508963389050642505),(1950,229256563884091),(1951,139651399532613),(1955,1004412131129745566),(1956,127558852796607),(1958,38387453497865138430525490),(1959,127558852468911),(1961,572025879535648827),(1965,122607896027295),(1966,1121523313560445097),(1967,68727060635716),(1968,8389533769),(1969,9445818463007429714120),(1972,968380583385489559),(1974,120960977461407),(1977,136904701190310),(1979,119860459299015),(1980,927843789497942074),(1981,4685968447312394436646),(1984,67103315993896003271114898),(1986,75264155603631956639121576),(1987,176480005750843),(1990,65304572463278751731050665486145601540),(1991,968378385771602073),(1992,12684927138),(1993,65798368007487139863547262943834980356),(1996,1044962120968814750),(1999,255040736181485135105280311300),(2001,139101912670395),(2002,170428262178854),(2003,70428452352197786550681769),(2004,140202632208559),(2005,4612194984563808100400),(2013,72544109294885952004866184),(2014,562984042241654809),(2016,963883581633183830),(2017,8523364145386782736542),(2018,9445818460806795608232),(2020,1144027566728003710),(2021,9445818463005819003055),(2022,127008023011494),(2023,8523364145387923792055),(2025,1441220604396503072),(2026,1040449724778561682),(2028,9408663729243554046105),(2029,1040449724912951465),(2033,8634040089182888378454),(2035,1040440378393026711),(2036,1715933584596361257),(2037,62129789820969),(2040,860287595661549730),(2041,8523395679932774727833),(2043,9297996752507615272985),(2044,186931608207428),(2049,1144052856300699772),(2051,9372081028500267327591),(2054,13135216779954597150788),(2057,1144046261109653599),(2060,1531363525645025348),(2061,1035945570563047519),(2062,53881573285938),(2063,1144052858179518559),(2066,231453774987323),(2068,9408830389920309264538),(2069,117660227100730),(2071,1080966175351767102),(2072,1612349146919657510),(2073,7969822186296669520008),(2074,963872585039921214),(2075,139654621249704),(2077,69827377684539),(2080,1035927978377003071),(2081,7969961827023786885278),(2087,129758144225455),(2091,138554573144173),(2092,56630352355378),(2096,1024025),(2097,102264782954554),(2104,9372081028507650031742),(2106,16644489273),(2111,1135009369202589759),(2113,14093884488297558556734),(2115,1062978718233223341),(2118,11585672273255928922138),(2120,563009331210444826),(2125,71032546349635577232965806),(2130,93701049143017296670720062),(2131,140754602909911),(2133,1040435979809579158),(2136,9372081028500267327595),(2138,14094366432287129591914),(2141,139654621479007),(2142,14130485216627722174506),(2143,837769594772381754),(2144,126032804361338648038555674),(2149,779216205366214819),(2152,106663500800151),(2154,1080966176425631856),(2155,927842140230459543),(2163,1040435979876753583),(2167,138549740404773),(2176,4685954936513512529970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2188906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec3e3832d16bd 0x375c574881501e2 0x363c0d4816712fa 0xc3c18f89311fb2) (w 0x1d8c4a38a8905ee 0x16dc000800d0a56 0x7444c589a912da 0x3450289af02e2)) (q (w 0x59e0f78c508077 0x19d43398e731b61 0x33a20b8cddb14d6 0xe0c4e181710c36) (w 0x376c53584e303b2 0xad430e867482e3 0x74620583708353 0x2ea17bc9c91b1d))) (q (q (w 0x39406586ff0266 0x229c6c98a211672 0x19ac27189a11226 0x14ac0ec82cb101e) (w 0x290455780b90666 0x2ed205dc98b09c6 0x34cc5c78d351afa 0x1fd44ff87931766)) (q (w 0x244c45380bb0fe2 0x29044d086471316 0x2e5c41f81a88177 0x144e081ef07ce) (w 0x191c07382f50006 0xb2c0ec864702e2 0xefa002c4e3155e 0x129c00240e786be)))) (q (q (q (w 0x19cc30d8716800b 0x6a46998d131386 0x1fa43c3856f0c8e 0x238445382cb000a) (w 0x417b84a71226 0x268427181d9001a 0x1fb440d883d1352 0x256c4d480bb0f16)) (q (w 0x41d401d80b91316 0x1450289ae800b 0x3474d4005801a 0x16002803b0172) (w 0x1bbc01dc00d0db1 0x51c00c89d88177 0x21e44e941238246 0x335a099c6df074e))) (q (q (w 0x15741f34171801e 0x9fc595889f1116 0x41d41bc82cb1daa 0x229c74d86df12b6) (w 0x1e9c3c5891311c2 0x3452b88030e9a 0x138c557878106c6 0x217c3f18d7d1316)) (q (w 0x9fe00289b515b6 0x216413f8a1f12d9 0x26d44d484e315b6 0x284a13fc0051316) (w 0x20ac5b787cf0fb6 0x217c43087e31862 0x229c0ee8b0b0cba 0x166c4da84e311c2))))) (q (q (q (q (w 0x26840e8852b1352 0x144c58a570fda 0x3a6c4ad400584fe 0x3413f80b9000a) (w 0x35243619086800b 0x77636c847713a6 0x151c20e814117c5 0xbda13fc47713a6)) (q (w 0x9fc2ce41dd83ba 0x14000800d03ba 0x1b6435f8f6c84ff 0x1b7c1d38b04865b) (w 0xdc60e0820886ab 0x19ec212860d0b9e 0x59a1f2c5d30baa 0x31463041678ca6))) (q (q (w 0x234459685c887cf 0x104623b86131a4e 0x29043bf820b09ed 0x17247d385ce8417) (w 0x30f467781e1128e 0x104e169878b0f4e 0xbac48988e10415 0x41d420983530efe)) (q (w 0x256c169898b09c6 0xde44b68a05135e 0x104e1aa86df191a 0xc3c18b80c50385) (w 0x24c43f18c3d16c2 0xbbc42f81e1084a 0x1e2c53485c90b8e 0x26d437789eb07ca)))) (q (q (q (w 0x62c4ad82d30826 0x46c78355032a 0xde436c896d1316 0x3405c86df191a) (w 0x43020e1c00504fe 0x1f041668353024a 0x25b43618bfb2052 0x11dc309823306f2)) (q (w 0xffc20c897d0c8a 0x31044d78b2d0b9e 0x322c69384110c26 0x1b7c36c81c308ee) (w 0x34002827f0172 0x19c0918244800b 0x19e0028001001a 0x28ea05cc6bf0a81))) (q (q (w 0x48e0ca819113ba 0x39ba0e1c1df12d5 0x4546e541df81ee 0x281404780f30a42) (w 0x3ce21185151476 0x45626181770db1 0x3e044fd86bf214d 0x9166a68c5282ef)) (q (w 0x34045824913f5 0x320c4ef42498002 0x10e42348d1a84ff 0x2072177c08f0846) (w 0xf9653187970682 0x10846c7814713b1 0x105c4be41478846 0x51c4d082f71622)))))) (q (q (q (q (q (w 0x26bc0ee89a90b2a 0x3cc58f80b885ef 0x25f205ccd8f14de 0x2e44d08b1102ee) (w 0x26bc17b8a3b13fa 0x28140ee89a90b2a 0x2e60028001001a 0x3ce0a384171069)) (q (w 0x92400a8f8102b5 0x3cc04788010202 0x400280b900ce 0x541244147801a) (w 0x18c4be80bf1f02 0x23c07981471342 0x400687dd00ce 0x19e05c89b5000a))) (q (q (w 0x5241a2827f108d 0x5e419e8a190282 0x19c2ce847714ca 0x3a6c05c80050002) (w 0x48c6294067801a 0x14000800d1b1e 0x28ec07c832e8173 0x314c1bc8245022a)) (q (w 0x25b4002800d0172 0xcb462940bf80ce 0xe9c62940f39b1e 0x400680f2822b) (w 0xcdc5fd40f3800a 0xd4c166897d0466 0x1b0c1ff84170c1e 0x27541bc8d1b024a)))) (q (q (q (w 0x5e423b8a9314ca 0x2fc50289af01e6 0x19c4b68005001a 0x105c21187fc817f) (w 0x2e44d480bf136a 0x3e450440f3800a 0xde40798a3b048a 0x19c00280b918a6)) (q (w 0x78476a40b9817e 0x8cc306867b0b92 0x21643c68a370672 0x29a41ab82d310be) (w 0xde41aa86ef12b6 0x3436f89c70846 0x19c4b680050002 0x3ce05c80bf136a))) (q (q (w 0x24c205dc0bf0175 0x21940ef870b1826 0x1b7c84d8a69084e 0x344ad80bb0276) (w 0x26d4033896d000a 0x363c07980b9017e 0x45400240bb8002 0x2ee05d80011b1e)) (q (w 0x4fc2a88c410c15 0x11dc53289d511aa 0x2ec7198a3a81e7 0x403380f31b1e) (w 0x1400680bf0172 0x2582033c697000b 0x40ac4b5896f1816 0x14f42718a508173))))) (q (q (q (q (w 0xca4193854301ae 0x35a05dd057061e 0x2ba40288dd92122 0x19c0028009004e) (w 0x130c63480bb024a 0xea41bc842513ba 0x200408090570226 0x2e40138001001a)) (q (w 0x1400480670dca 0x3c0a5847c8173 0x2fe163825c8177 0x2401385d90265) (w 0x3cc1b980be81e7 0x22c234813f00e6 0x242a0853f0176 0x2ec27040bf8c82))) (q (q (w 0x14f205dc00f13b2 0x176481a80d709c6 0xc0c07885cd205e 0x14ec2a8816b0186) (w 0x2ec264808b08d2 0xde405c8b5f017e 0x415c00481130752 0x200408086e51702)) (q (w 0x9c0008067001a 0x9c0008343000a 0xbbc58240b9800a 0x9c000803b0172) (w 0x1bb201dc0050012 0xe9c0478027088e 0x1401d800d0dbe 0x2e62ec8a988077)))) (q (q (q (w 0x3c8a05dc3db0849 0x2421e40bf8b2a 0xd5c73b87d681af 0x3ce3c0891081e3) (w 0x35c212869b0b8d 0x1b6400486df191a 0x1400680270076 0x406109835481af)) (q (w 0x10744268b2d0c19 0x175c2e485410227 0x28340808e3f01ae 0x9c01d86df00ce) (w 0x140048001001a 0x44c35385c881af 0x2aec06b85410a2e 0x2400081011c7e))) (q (q (w 0x1b6436f8a0d00ce 0x1400680270076 0x1642f8bda8003 0x363b687cf02a5) (w 0x238a01dc4cb1819 0x19e30c8b390392 0x35e31b88bd0d0d 0x3a52080c1e10b99)) (q (w 0x39a44a6411389d6 0xba47538e64822b 0x21943c0878d0e16 0xd8c1c38adb1aca) (w 0xadc75683be8247 0x1a5c4dc413386c6 0xb2c49a8b87027f 0x51e193895f0656))))))) (q (q (q (q (q (q (w 0x2bd408e80f71f91 0x3b8c1ec80c5033a 0x1bac18880c11642 0x24d4432870b059a) (w 0x29a442f8781053a 0x257c35789b906ba 0x1844b886971532 0x16420a3c147004e)) (q (w 0x1f14401843713ce 0x266a0a5c7e51482 0xebc4c7415389ca 0x1394271898282b7) (w 0x16120bbc4f902d7 0x103a0bcc5810002 0x34fc2818c1d0006 0xe38087bd09c6))) (q (q (w 0x258a0e4c19702f1 0x1ada0eec9511b76 0x298c3db809305c6 0x164c69f87ed1482) (w 0x62c72a41df89d6 0x25ec06d852518ba 0x2e44cf89f503be 0xca42aa86971362)) (q (w 0x26c406d81de8427 0xcac1098697060e 0xffc6b141df8aaa 0xb2c73f8e450427) (w 0x27d44bd859309d6 0x149402581df12b2 0x267c4fa897b0bc6 0xd8438a41df8aaa)))) (q (q (q (w 0x2a9417882d10de2 0x1032122c77f0f6e 0x10144e242498796 0x189470b425d8802) (w 0x189409f427f83a6 0x13ec6628ba8858f 0xb1c2d6868f155e 0x246c47488af03aa)) (q (w 0x13ea163c7e31022 0x18a43478aaf1752 0xb1c6a78a230c4e 0x1f8c48d88e9115e) (w 0x10ac79f89b31022 0xbbe34784f6858f 0x3cfc17788111445 0x2ff2177c7e30856))) (q (q (w 0x51c291893501a2 0x13dc6af84e51336 0xbbc0e9894b0bbe 0x10ac79f87e3058e) (w 0xbbe31386e6858f 0x2532163c2c7136d 0x21b217bc9211b5e 0xa1656c8387050a)) (q (w 0xc0e7148a670691 0xcb64dc90070d99 0x32e2197ca450221 0x2de4493433787ea) (w 0xd561f8897e867b 0x264a1b9c8c51305 0x26e21d7c9990c3e 0x32ac4ae43d9992e))))) (q (q (q (q (w 0x33841fa90be87b7 0x357c000816a87eb 0x10465518a68880b 0x157c54a8a311a5d) (w 0x15645ee8ef08827 0x25744dc8999034a 0x187c0ee441d9266 0x28f477841dd930e)) (q (w 0x1adc1da86d0884b 0x109e48087ec876b 0x10e64dc85591331 0xeba21ec23b0671) (w 0xb0a220c3d90002 0x3aba223c4dd00e2 0x21045be84350b72 0x201440387610f86))) (q (q (w 0x135402181a50b22 0x44a94469856e 0x11b62af855512be 0x1eda056c0ad1cc5) (w 0x1c5405682e31cb6 0x13dc1378157091a 0x290427286b70d66 0x448d40ad94c6)) (q (w 0x196c2fe41579206 0x3e1c658447388be 0xfc47af899888fb 0x127e6f386cc88ff) (w 0x3734176859713c1 0x1e043a9835f06c2 0x21b454081e31022 0xe1c56c82cb1736)))) (q (q (q (w 0x128618e82b703a6 0x2b6a253c5130b8d 0x138671884b39546 0x111e5dc84471f89) (w 0x149e1aa8dc11331 0x5c6009801102e1 0x44007832919ad 0x2dd4020452b8026)) (q (w 0x1b946c389050fee 0x440078001037a 0x14ac3ff831f0026 0x24142b487e08a6f) (w 0xfc4f88fc9004e 0x3c29b852b0ffe 0x20a29cc0110026 0x28ac4058a4d0d26))) (q (q (w 0x36443ff80d114be 0x3644526880a8107 0x145229dc90509ca 0x9c29d851f0b06) (w 0xfc29c8fc10106 0x14ac3ff80d1063e 0x3c29b8171064e 0x3a12041c0110026)) (q (w 0x172c01341718a3e 0x4c007803f14be 0xb2c722452b8022 0x164c0418edf09ca) (w 0x24141f88f99162e 0x2e4c778452b8a56 0xecc76f453789ca 0x177c6c883f10106)))))) (q (q (q (q (q (w 0xece29585d1162e 0x38e07181891a29 0x3c01f803902e1 0x202c2ee80110026) (w 0x177474241718766 0xfc01c83b31016 0x6260088013001e 0x2414295c55516f5)) (q (w 0x1ffc0718fc90002 0x202c27181890a4a 0x20c76f8fc10766 0x44821408382e2) (w 0xa641b0842c81c7 0x36fc2c78cad04de 0x2d1475b843510ba 0x21043e287a9100a))) (q (q (w 0x10c4f6873d0e76 0xc9c6c881a5056e 0x202c26a87d50f46 0x344041801b0a3e) (w 0x1ffc0088013001e 0x3c66b80e30a46 0x38c2021c0110026 0x16440b8c8050fc6)) (q (w 0x6947cc8027120a 0x135429187ff0d5a 0x20c00d851f1016 0x38c008800f0026) (w 0x20c01c85c28313 0x44009800f0312 0x364418d84688313 0x6c7cc8b170312)))) (q (q (q (w 0x44009800f0106 0x148c3ff851f1016 0x1a840218edf01c6 0x210475b404381c6) (w 0x157c5ab86cd10de 0x33d43f980011f92 0x6c26a80431f82 0x4400780130106)) (q (w 0x38c31887f881c7 0x3c009842b0086 0x20142c440e38022 0x24142aa8ec30fde) (w 0x13540218fc10002 0x20c00d80e3162e 0x626008800f0026 0x2c5c0c487af1f91))) (q (q (w 0x4c041801b01c6 0x10c7e08011001e 0x91406687fe81c7 0xc3c194871503a6) (w 0x2d8c18486f11b22 0x2a9451087b70166 0x16f4501884b1a56 0x1fbc42085070b26)) (q (w 0x21b4435886f1022 0x1d0452f86cd15aa 0x6c3ea87a3005e 0x4400780130106) (w 0x10c7e089c10abe 0x10c2718fc0805f 0x6245cb802e8313 0x3f242af86cd10da))))) (q (q (q (q (w 0xf2017c0431f82 0xbc58b403d8bae 0x4c071880b007a 0x2c5c327800f0022) (w 0x20c00d8fc9007a 0x202c008800f0026 0x39343ff402f81c6 0x13ac071880b0a4a)) (q (w 0x10c7e089050aaa 0x113a01ec02f0002 0x21841ef88410076 0x36442c986b31e02) (w 0xf410085e319d6 0xfc01c8c0f1d22 0x3c00980830036 0x202c02181790022))) (q (q (w 0x80200dc02f01c6 0x6c58b85d7007a 0xfc01c80e31016 0x20c0088013001e) (w 0x460e98214801f 0x2922009c00f1b1d 0x9c4115401b89ca 0xe613e82c4805f)) (q (w 0x2ec439286650b79 0x1a4416782d10df2 0xf655f8b708077 0x1ec4741403f973a) (w 0x32cc1004043947a 0x25602580948107 0x2492071cb611305 0x2441d8418987e2)))) (q (q (q (w 0x9f66a686da84df 0x23ea1d9c3a70025 0x23b4478891318ce 0x1b3414c86d0885b) (w 0xd403288c2886b 0x15f400940658066 0x63472a44698afe 0x12c68380f91722)) (q (w 0x14e63d888588a0f 0x4a29dcb2d0c25 0x14f61d283a7140e 0x15fc20d83ed0025) (w 0x6945e043ed8afa 0x262449789b10aaa 0x17541044543932a 0x158620c8ca08abb))) (q (q (w 0x182a2bac5691331 0x15e631a86890922 0x4a2bdcf3f2031 0x21e043808b0112) (w 0x30a2044c649135d 0x106c294408b8332 0x149a2c0c51d0a2e 0x3ddc2e345858fc6)) (q (w 0x14ec2e7459d892e 0x75c01790ca8b73 0x75e6fc86b2805f 0x24a2e1c2550699) (w 0x186e35985cb9546 0xc0a30ec7e302ed 0xcb44d1430398ca 0x18ae5ef89b2865b)))))))) (q (q (q (q (q (q (q (w 0x18c61d183a10025 0x190654986358db6 0x13d64078a4109e9 0x3932322c2cb20b1) (w 0x12a43e8467d89ca 0x1a0e3a68589025e 0xec20efc1df1311 0x6461a683470322)) (q (w 0x26521d8cb7112f5 0x2144ba447f88fe 0x1a3c27289951332 0x285c57e8a1a8d1f) (w 0x1f3c232861714da 0x2dc25886f90eda 0x21046fe852f1bb6 0x21ac43787b5104e))) (q (q (w 0x1d4c6d486cd0366 0x139454d864f1542 0xfac1f98025172e 0x10a410046918b26) (w 0x317400b8e55011e 0x149402585e32066 0x1a961cd8eb4802f 0x11ea353c49d15b1)) (q (w 0x11ee3068613092e 0x32e224bc2c71301 0x1c5a356c2d31c56 0x9ba1f4c6f507d2) (w 0x397c339408f811e 0x1a4c122426f8ca2 0x3b14176848d07d6 0x203c3bf8baf0b62)))) (q (q (q (w 0x91618e81d30b26 0x4a246cbbb16d9 0x1a220cbc4c7032e 0x6640bc42c38586) (w 0x1afe77385308d7b 0x4a360cac51699 0x1b0e5498ddf185e 0xd2a369c61f1285)) (q (w 0x1adc2988351024a 0x420a1a5ca630f6a 0x66436c46e78722 0x30c04346ed8db6) (w 0x24fc0fa89288187 0x165480e41f592ea 0x254a377c9431276 0x332c4bb41f583ea))) (q (q (w 0x254a382c9611276 0x2642391c95109d6 0xdec356473d89ca 0x1d0616687548d5b) (w 0x9f465184c716bd 0x1b6c36c819902f2 0x117e22f89e48e9b 0x1e264b28e311245)) (q (w 0x28b23c7c6e10c81 0x38c44c947a383f2 0x2afc5ef47a5925a 0xec46eb89248f5f) (w 0x283c4b747bf9c62 0x25fa3e8c93312ba 0x1f564d8893317be 0x13e427b80d10311))))) (q (q (q (q (w 0x1f5e00589488313 0x25fa362c31f0d89 0x90449a47d78fae 0x1f5e3eb89328483) (w 0x29223f8c3911b31 0x2a8c58947f38596 0x2b6a3fac9351422 0x9fc42f45cb8b96)) (q (w 0x1fde18e89cf06c6 0x48e165831d0245 0x26cc4dc8c0b1301 0x1ff621085c68ff3) (w 0x29fa3ffce5d1d45 0x249a400c00100c2 0x187c8308923144e 0x216451e90b50b2a))) (q (q (w 0x403090030682 0x3dca400c6971002 0xbda10ec027043a 0x21943c6870b1da6) (w 0x29fc801834110be 0x87411682f783c2 0xfd461985d90d2e 0x403080270172)) (q (w 0x30cc34b82f6843b 0x18401380b907ea 0x124c1a042f78002 0x8ac18781c52006) (w 0x2e42ec8697045e 0xbdc0008061004e 0x1ffc1a0422b809e 0xaac10e830f2006)))) (q (q (q (w 0xfd434b804f0456 0x403080270172 0x9c40082f7145a 0x148c07b8e60843b) (w 0x2a540ee901e8457 0xfd41f2886b11d6 0x1e3476a41dd892a 0xd041e4885f07ae)) (q (w 0x42d44758595203e 0xbde24a8c3307ea 0x21ac53184130bcd 0x171c0f083ff05ee) (w 0x424a83f50b92 0x8ac2ec80610d2e 0x8760008027043a 0x2bd40b6812503b9))) (q (q (w 0x87400986970002 0x403080270bb2 0x9c2ec88b71532 0x5b6236895080c3) (w 0x33f20eec5b7004d 0x38c4497421d873e 0x13c479142f78a4a 0x267c3bc8593039a)) (q (w 0x2a441c182650572 0xb2c7e983c705d2 0x25640d283630a86 0xc3c1958327125e) (w 0x2374451820f0d62 0x219438587810bc6 0x44ca86b310be 0x18447bb815484cb)))))) (q (q (q (q (q (w 0xa7c162803900e2 0xe6118822d109e 0x55605c850703bd 0xe40e2891112b2) (w 0x37a41b1892f0096 0x2374451820f04ca 0xbdc3c0873b0bc6 0x25ec359885f0fc6)) (q (w 0x25620efc001132a 0x13944978155120e 0x228c10785951bd2 0xbdc3c0873b11ba) (w 0x25ec359885f0fc6 0x77c4d38001132a 0x73450d86048463 0x117c3ba87691cb6))) (q (q (w 0x2ca41c283830572 0x3340638fd3078e 0x6941b18c131222 0xc9c49789590d56) (w 0x269c118830f0656 0x1e04415870b03be 0x1acc42f886110ca 0x228c1078001132a)) (q (w 0x26c2063c90f11ba 0x6641fc40cd8d2e 0x3f5428983ac83bf 0x341c0cc83148463) (w 0x99629189bb0846 0x26ec13288c10461 0x8c619485231a0e 0x74c06681db1ac9)))) (q (q (q (w 0x1a5c17389b083b7 0x8c44ac89b30a46 0x217c3f183b084cb 0x44ca829f95b6) (w 0x1a5c4d88d1104ca 0x31c2d283c884cb 0x21fc4a28b7116de 0xb34132898909d6)) (q (w 0x2b6c42f87810fc6 0x265437089b112d6 0x2b40bb40c78002 0x243c46e88a31482) (w 0x35fa0bbc9951362 0x1adc241812f06ca 0x1ec442f852f0a62 0x3e1217bc7df0fc6))) (q (q (w 0x2dbc1ef83fb18ba 0xffc0ce84cb05ee 0x162c2c480db01ca 0x1a405a81d91a72) (w 0x228c0bb87ed1006 0x26242aa84eb121e 0x256413289951362 0xd8c1658bd0816b)) (q (w 0xbde19980b482ef 0x131456d8e351e21 0xc1c36f89450392 0xca447e839f03fe) (w 0x1b844d880c705ee 0xa7a063c00104ca 0x44ca86af0bae 0xa7a17bc0c70652))))) (q (q (q (q (w 0x44ca82f70a4a 0xec420880b485ef 0x46bc89950d62 0x251205ac2f7018e) (w 0x2d4187832b02ee 0x2d4205ac2f712b2 0x10ea063c2cb03a6 0xbde16581d30e1a)) (q (w 0x2b7205ac0b50199 0x2d44d989891d3e 0x25646bc897b07e2 0xb2c0ed431584ca) (w 0xc54187832b128a 0x12cc5b741db92b2 0xfc434b89b1062b 0x76c1948d7912f6))) (q (q (w 0x1baa0edc2651312 0x3340ed80b50d62 0x267c2728cca816b 0x26cc0008995016a) (w 0x76e4a2896b21aa 0x14bc0a883cd13b5 0x8744c442658a62 0x9942ac85551366)) (q (w 0x1ec46cf82f10c5a 0x20443c08e211c2a 0x216434982cf05a2 0x228c56d8ab110be) (w 0xc741b1890f11ba 0x9c4ca421d83a6 0x251405a899f043a 0x76e066832903b6)))) (q (q (q (w 0x5da10ece4905e1 0x1bac3574177862e 0x25140bb895884cb 0x1baa0edc1db019a) (w 0x319c06686b10002 0x1de404f42f183b6 0x1c2c3e484f1033a 0x3140ea81cd0ea6)) (q (w 0x304558885f10ca 0xd8c165831115b6 0x76c10788dd1146 0x164c06682f1132a) (w 0x2652060c0b5133e 0x3044ac802702aa 0x149405a81db0656 0x55600089948183))) (q (q (w 0x26544d880c1053d 0x2d634b80b5004e 0x404a0edc8690b71 0x556280855502aa) (w 0x2d1214fc5591251 0x1b7400742f1989a 0x9a44ac400f88d2 0x9a64d880b5125e)) (q (w 0x263213dc27b1371 0x257485289331d02 0x345a18bc16b1332 0x24ba14fc925053e) (w 0x13ac2954341816a 0xcb621c832c86cb 0x26321c2c0b50a85 0x2a0a1d8c9990aaa))))))) (q (q (q (q (q (q (w 0x5408243e5874e 0x29e0538086802b 0x21a082c149010d 0x3f404340d581aa) (w 0x50e0a1808681fb 0x21a09bc137010d 0x50c1274087827a 0x51e0008146827b)) (q (w 0x27ca0a4c59b08e5 0xbcc19b424f8596 0x4ce18e8132866f 0x80a137c59304dd) (w 0x1b2422442038596 0x10466d4846687f7 0x13e221dc4d51361 0x2144d1432f865e))) (q (q (w 0xe3421e444992ee 0xb4c37c86f50e4a 0x193432585a0871b 0xfa221ec6030c0a) (w 0x28742d785ad039a 0x119e3ad81f287d3 0xbb616880cb05d9 0x11b619285210a0d)) (q (w 0x11ce4b7869712d9 0x24a249c1c10c19 0x391a056ca41015a 0x35f45b7836914fa) (w 0x1fbc5208a63154a 0xc1c06d8d150fda 0xde483089230652 0x231c271855f152a)))) (q (q (q (w 0x12564b8888d11f2 0x341c26381990b05 0x3e467e80270a32 0x14ae19482310a46) (w 0x253424a896320c6 0x25aa24ac47312da 0x1f8c125885f139e 0x3e407f87891ef2)) (q (w 0x1a7c36d45438002 0x38342a18583860e 0x1f8c6ba87888a87 0x382c2be8adb10be) (w 0x11322a1c0010a86 0x29cc06085dd0a4a 0x25841ff8b4f0996 0x14bc2c483df1106))) (q (q (w 0x20245b78b711a5e 0x1f8c3f78c090f62 0x218c49180cb1022 0x3b5c2e5885f10b2) (w 0x23e44638adb0fc2 0x25942aa84e5111a 0x1254000854312c6 0x2f54239896d129a)) (q (w 0xe2436740c188e6 0x20f45a2444d8cae 0xfc431482b50142 0x12ec147872088e7) (w 0x20545278b6e851f 0x217c3f18b70892b 0x7841888e648977 0xac2e4894d1866))))) (q (q (q (q (w 0x150e2ec800112e2 0x1e342a184bb12c9 0x12ee4b0885f12da 0x12ec2e383ff0385) (w 0x217c4b687c30bb2 0x273a0e1c96f139a 0x1ebc27b454390be 0x25ba2d0c3f109ca)) (q (w 0x164c34b80c10cb2 0x259c013896509ca 0x15543f58ec28b4b 0x9f613e86bc8b73) (w 0x2dbc25d8a9112c5 0x24e442f80af0fc6 0x5dc56d86a91562 0x231c1b182cb0622))) (q (q (w 0x30434b896f11f2 0x70a25dc5a50ba2 0x258a0e1c5a51a22 0x2bc3f181c316de) (w 0x1a2c558885f1272 0xd8c18889cf0fee 0x23e446386b119aa 0x2b0416584bb12d6)) (q (w 0x169626286bc8387 0x3022f3c9c70e99 0xffc76040c18386 0x15b62b68b848387) (w 0x25b2301c1cd0b61 0x198c75846058182 0x21dc10f4611956e 0x242210fc6510cda)))) (q (q (q (w 0x122e2c4858b0916 0x19462e984d90d09 0x1b4a331c61f1259 0xc744a4466d863a) (w 0x187c4bc466d8cda 0x1af630f89868d57 0x3f20c0c5710301 0x108421180ff02d2)) (q (w 0x1b763fe80fc8ae3 0x2403081b90181 0x1b94295474d8002 0x344197475b998e) (w 0xe9c26081bc8ef3 0x377c50686db0d0a 0xf620dec5d10dca 0x331c1ed86e50fe2))) (q (q (w 0x237c35885230eb6 0x1e245ba86628f13 0xf6c1a788548f5f 0x1a1c01581e10556) (w 0x14bc5c585f51d76 0x185427585550ea6 0x21643d8885f11be 0x1ac400083af0d6e)) (q (w 0x1ebc18f86628beb 0x17d435e46878f12 0xd7416683330d0e 0xebc46f86e50bbe) (w 0xeba2fac6b10002 0x40ec35e868700c2 0x17d635885f507b2 0x1b4a343c61f1339)))))) (q (q (q (q (q (w 0x1ac42fa866d1136 0x15dc2b980128beb 0x1e2601588de8cdb 0x106c28c851f0fb9) (w 0x106c5ae86dd0d62 0x237a28cc8df0ba6 0x5a462346dd9942 0x2a2c28240f581ea)) (q (w 0x27641d7855509d6 0x36c35e86b10392 0x106420a80f504c6 0x237c2e986dd07fe) (w 0x12cc58940f58a32 0x2a2c281416989c6 0x5a435e426389d6 0x5a635586630a32))) (q (q (w 0x302282c6b10fb9 0xc1c2fa83f9073a 0x237c2e985050652 0x3d6355816901ea) (w 0x237c07a85610d55 0x5a6830866281eb 0x14662ea81ff0b99 0x237c3588f210fb9)) (q (w 0x1b762e887dc8b9b 0x1b7225dc5f50975 0x81c2e488df0d62 0x111c25d86e88beb) (w 0x10ac46f85c903fe 0x4c1d3839d01ea 0x173435884230bea 0x17d646f86b10dba)))) (q (q (q (w 0x237c282869f088d 0x23421180f50856 0xc342e281ff060e 0x3d62e685f501fe) (w 0x307c18686dd0ae1 0x173446f86b101ea 0x6f428240f58bea 0xeba223c8df0c2a)) (q (w 0x6e413180c10012 0x111c1ec83ff0abe 0x1e2407a86bd0d62 0x1f7446f85d10b8e) (w 0x130431a40f58d62 0x1a1425d86e50db2 0x1f742e886150dca 0x2162223c8df0d62))) (q (q (w 0x2b6c1d78425884a 0xf6c22383d90e9a 0x3d635887dd01ea 0x74c4fb44478d0e) (w 0x157c2aa84408977 0x1ac4223840704c6 0x101c0ee83ae880f 0x9a203c4470d62)) (q (w 0x6344e8444181ea 0x144282c121023e 0x1d6c683832901f2 0x1af421588df02d2) (w 0x13843314169880e 0xebc20386bd0a46 0x5a60b486b10882 0x1b940ae8a93001d))))) (q (q (q (q (w 0x57677e86b6801f 0xf6c16580f51c79 0xebc0b484e50d62 0x1ac43ee86b10882) (w 0x9c27083ae82d3 0x101e35887dd01ea 0xca41b182f707b5 0x331c35784e50da6)) (q (w 0x2e2c00086e5075e 0x149407a88df0bba 0x5a435584070cc6 0x91a0b4c6b10fba) (w 0x2f3c0518559086a 0x28f4295886705a2 0x217c42c87ef0ea6 0x242c5c583db15b6))) (q (q (w 0x111c20386630c3e 0xebc272816907b2 0x1ac43ee80f5004e 0x9c1d784e50cb2) (w 0x1ac407a87dd1716 0x5a6789893a81eb 0xfa41e68b230551 0x1ddc14687690de2)) (q (w 0x324c04f83c70eea 0x1c2c2d68e03039a 0x20443c08e171056 0x273442f886110ca) (w 0xd8c2ca81a5137e 0x75c2fb8f22813f 0x164060428d89d6 0x24fc5ba891e8553)))) (q (q (q (w 0x26445ba892a85ef 0xf667f48bda875f 0xd441ae83470181 0xf6e329874a868f) (w 0x26e44d987f71295 0x11063fb8942880f 0x29cc47180af0125 0x24fc42f88110fc6)) (q (w 0x313c63888f1117e 0x111e1b184410c32 0x15c64ca8e310681 0x2be22e2c0090181) (w 0x4ec00945cd8bb6 0x176445b8af50cda 0x1f8c34784f88277 0x26022fac6b110be))) (q (q (w 0xfc4471462b8c56 0x131626286128c6b 0x41c2329d0071345 0x26cc66c89a50bae) (w 0x176470c86ee8cc7 0xe1432385950892 0x112606082cd0002 0xe1422481191355)) (q (w 0xf2402041198002 0xb3408c85d71716 0xe7c23480c1080a 0x1a6c6ef86db0db2) (w 0x191c4d541198cc6 0x273a224c9a31362 0x178c32389411586 0x217a336c5d70892))))))))) (q (q (q (q (q (q (q (q (w 0x26744a189cf066a 0x175c22485e30cda 0xbfc08c4335a0ae 0x156c2c6466d8bae) (w 0x113c3de84cb0e02 0xffc1e5840d0a3e 0x44c54e83df1312 0x1fbc5cb88090b5a)) (q (w 0x69442f88631022 0x243c46e842b0d66 0x19b44ac81e90682 0x197432d8001132a) (w 0x26cc4a2899f009a 0x415c19a80b5134e 0x178c17f8b8b0892 0x415c04f41138bae))) (q (q (w 0x269c48788a311ba 0x27e1a089590632 0x112404f820f0bd1 0x27e17f81190226) (w 0x4664bb864712f1 0x2e2c08c80850891 0x2692042c113013e 0x13542f6409f99b2)) (q (w 0x20da19ac9cf03d3 0x11264bd89950b2a 0x5a4178c2f117b5 0x113c08d897e889f) (w 0x86449d444f856e 0x112410cc44f1292 0x21482b85d90226 0x25e419a89428893)))) (q (q (q (w 0x44c22489a71356 0xcd604290570bb2 0x44c4bc8f61134d 0x415c58041139356) (w 0x44c19a80012162 0x1764324894518d6 0xcd400081132162 0xcd40008663010a)) (q (w 0x19244c940858d2e 0x28c40704113932a 0x15a427943359b12 0x184359811310b2) (w 0xbfc4c380b920ae 0x112632486971356 0x11246888f610945 0x192434b89ab05fe))) (q (q (w 0x192434b89ab0882 0x139458486b68883 0xd8c4b580090226 0x11041a080d11c72) (w 0xd02066c441019a 0x41844d8411396f2 0x1632220c3410d2e 0x19c436f84498aa6)) (q (w 0x6947e983c706f2 0x2194404870b06c6 0x113e56d831f10c6 0x86449644a38882) (w 0xc0c82b8051023e 0x11042e4869f03fa 0xe842878513010a 0x108c20d80130d02))))) (q (q (q (q (w 0x171c4fe84a30c82 0x128c04f43a1810a 0x1104323892b019a 0x13ce3fb84408947) (w 0x3d84220450f9282 0xc1c0cb80828bd3 0x25541cf85111d36 0x1f2c79189670596)) (q (w 0x464292804b1716 0x143c195873d0bd2 0x33404f8001010a 0x128c220899d0c32) (w 0x141c4c34119933a 0xb2c17289571692 0x415c5c587530b5e 0xcac2f489790a4a))) (q (q (w 0x264c358844709ca 0x191c227892d06c6 0x456d885f1022 0x4640668441013e) (w 0x1104066809f0082 0x34442a9873e813f 0x3344d6809f181e 0x4644e789aa8233)) (q (w 0x1e9c3d68a631012 0x113c49641198882 0xde46d680c0832f 0x26ac50a878f0232) (w 0x3344d6892d032e 0xd3c09941198882 0x250c34b89ab0742 0x26b408c82310656)))) (q (q (q (w 0x46604f8441019a 0x24dc08a81e9129d 0x27a08ac0c106f6 0xf8424741978742) (w 0x4a46d88a37071a 0x17ec11e8173025a 0x57423e886110b2 0x13545ed8abd2122)) (q (w 0x22fc49f893b126e 0x4541ec888511e2 0xc3c0cb80c106c6 0x27c68882310c96) (w 0x110430c80010656 0x46c4a441158232 0x464220811512fe 0x101c04f8d110656))) (q (q (w 0x45634b832b019a 0x34445ed8bbb0c55 0x110406689351372 0x1a5c08a8119013e) (w 0x3c630c80f08237 0x1acc4cc8e311265 0x20544fc8a4f10c2 0x147c0418db88253)) (q (w 0x21402682190836 0x415c08c809f0882 0x36e2041c1150d2e 0x1acc3ea411987da) (w 0x29043f1880310be 0x7a63478188832f 0x415c0418119032e 0x1a5c0008115013e)))))) (q (q (q (q (q (w 0x1b6483840838236 0x3345e186970d3a 0x344404285c70ffa 0x6541fc4115813e) (w 0x171c21185170dbe 0x7d43df87a48233 0x141482b8129032e 0x129c60f81fd00a2)) (q (w 0x408c857f08d2 0x1a5c2e38d110b92 0x20c0428115013e 0x26e416380048107) (w 0x1a5c04189ad1302 0x27c22080cd1a22 0x20e2638c0e800b 0x1b6c08acf490db1))) (q (q (w 0x1a5c06690708237 0x34e405580668253 0x1ec44048b610a62 0x216443188110fc6) (w 0x25fc2aa8bdb10be 0x23ec4b9893b12ea 0xbc2033c9791196 0x17c460641978c32)) (q (w 0x201c3da88410a5e 0x26641d88b6d1006 0x135415b8197131a 0x25242468bda832f) (w 0x65e0cb893d127e 0x19c0cb8c0b1355 0x101409480010882 0x27c00280b9019a)))) (q (q (q (w 0x2d3c28140678d2e 0x217c16b82d50fde 0x1554359828d03ae 0x10f41ff8a70832f) (w 0x17dc2fc8d350b8e 0x1e343f7882b0b46 0xb2c42f88610ea6 0x26320fac61915b6)) (q (w 0x254a0fec9731816 0x2264469899303ea 0x22440cb894e83eb 0x146c0fa8b6d12f2) (w 0x16dc35988631012 0x266421d8cf4832f 0x7f40cb897f03eb 0x19c34b840520ae))) (q (q (w 0x33404281290002 0x19e002809f0882 0xffc00083b11845 0x10144dc844b0596) (w 0x4a634b8af30b8e 0x65e60781df1429 0x4a20efc4271a5d 0x214066809f000a)) (q (w 0x866066813e8253 0x8141d3813d0181 0x2bc44a48763082a 0x2e42e385c91e9e) (w 0x4a410c86971356 0x19c04f8441010a 0xe9c7ad86de8253 0x46c7a78af10d3e))))) (q (q (q (q (w 0x8162798128827b 0x155430c82cb0519 0x86409e89368433 0x250c4a58001127e) (w 0x11040668085040a 0x8160948067013e 0x115a10cc53d1eb9 0x149402583df0996)) (q (w 0x254c1288b6f16d6 0x19a42678b6a851b 0x26c2ca82971326 0xc4469a80650ea6) (w 0x2024385828d0596 0x218c43287e30f1a 0x16dc56d836310be 0x33400084050432))) (q (q (w 0x81409480050882 0xa36042809f00ce 0x257c3758c671729 0x1ac4102828d0172) (w 0x19c04f80cd0252 0x263c22789268253 0x105407782ae840b 0x171c57886a903f2)) (q (w 0xcac02588b71f76 0x27c04282050a4a 0x4a4066844100ce 0x13cc49e4205800a) (w 0x8160028129040a 0x214102813d12a1 0x3344c78067013e 0x4a466d8129000a)))) (q (q (q (w 0x241c4af4005800a 0x2d3c29740678a56 0xe741cd8012813f 0x3041ae8e8e819b) (w 0xd8c24b885a8253 0x1722102c6971372 0x129442f428d8ba2 0x1e0410e8e14852f)) (q (w 0x217c31782d1059e 0xd8c56d8f131562 0x273a10ec1d3063a 0x23a410e4297852e) (w 0x252c09f891b115e 0x162414a8d2e827f 0x265214acb6f07be 0x6144c842af8ab2))) (q (q (w 0xabe15785590872 0x3c0427e80ab1439 0xb5e1f5846485ab 0x270c3e682d5090a) (w 0x1b4421a865502fa 0x28f442f87e30d9a 0x14c431286b310b2 0xbc6292829485ab)) (q (w 0xd3e87390d7060d 0xd762cc82d90e19 0x16221bdc55b0c79 0x9a1c6c4cf0aae) (w 0x446943a18172 0xf865318ac687b3 0x101e47088a71389 0x149434b84050fe9))))))) (q (q (q (q (q (q (w 0x15ea102c2050a3e 0x2dac1ef84cb012a 0x51c4cd898f2032 0x1f8c102813f0bbe) (w 0x109e431880910be 0x26040338a911b35 0x2b6c42f8427058e 0x51c0a986971372)) (q (w 0x1fd4102813f0bbe 0x1a5c2ef814702a6 0x18aa213c205027e 0x178c4c082c7100a) (w 0x26e2163c427027e 0x38c434b87e30a86 0x81409f81471336 0xb1e16384271366))) (q (q (w 0x51e01385d9028d 0x17644c08f2b1349 0x109c4d9813f0bc6 0xb1e1638934887b) (w 0x263c220ccbb0529 0x2a443f187ef1012 0x273c3fc885f10c6 0x26cc2ec86971372)) (q (w 0x8140a38153084e 0x11143574447827e 0x109c4c78cbb087a 0xb1c1958205028e) (w 0x19c42f443d827e 0x51c0a989b9139e 0x4fc163843d0b26 0x26cc22389a5040a)))) (q (q (q (w 0x162a033c697084e 0x31dc4c6413f8806 0x1a5c48941479332 0x8166e4851a82a7) (w 0x239a163c697122d 0xd8c04d87a90ec2 0x26e163820f063a 0x25c04c84e50ef1)) (q (w 0x26e04d8912812f 0x2742ac8d8d0d6d 0x157c0ab44038132 0x21c03941578aaa) (w 0x243c3128204810f 0x109e372811a840b 0x26c47885d9040a 0x244c163891b1226))) (q (q (w 0xc441b1815c840b 0x26405c88f5070e 0x245c04d88f11226 0x80a0a9c20502a6) (w 0x52c5b842038622 0x15402b809b013a 0x9c481820587e2 0x26c4788c5b11f6)) (q (w 0x272a163c91302a6 0x246c40486e50892 0xd8c56d840310c6 0x26404e8697122e) (w 0x54c0138903058e 0x81447d42c79226 0x244c0138903058e 0x25c481420582a6))))) (q (q (q (q (w 0xc3c19588ed004e 0x244c04d88f1040a 0x354400b409782a6 0x23ec21687ef0dca) (w 0x55c5b585b9100a 0x25c47f8099013a 0x1e40298057175a 0xcac03a807700aa)) (q (w 0x9c481809b11e2 0x5e476891302a6 0x12c5b782131a5d 0x1f8c3f785e30a4a) (w 0x2dac2dc880511f6 0x26c4788099013a 0x1e40298057175a 0x15a403a807700aa))) (q (q (w 0x9c48180171236 0x23fc489815311da 0x5c42c64017812e 0x23fc04c809d02ae) (w 0x240a00bc017012e 0x244c0a98017004e 0x7c6e28048802f 0x12c01c4053802e)) (q (w 0x1562348ff28073 0x11a44e3869d0231 0x171c041819680af 0x1de2aa8c6e80eb) (w 0x24a4499855504c5 0x15c03a8001124e 0x17642e383ff116e 0x20e381880280f3)))) (q (q (q (w 0x2bc41d18fbd0181 0xde44c48bdf12e6 0xcf42a986df141a 0x22dc02b83650106) (w 0x20e03c83190bb2 0x116435986150c15 0x200c53187b50a5e 0x1c8c0b681a50b16)) (q (w 0x22dc02b80010106 0x20e03c85d90172 0x31bc10185531835 0x260c1b98953034a) (w 0x22dc02b80010106 0x171c1ff85c903c2 0x20e03c85d90172 0x26344cc807712b9))) (q (q (w 0xffc00080790106 0x172402b81e10b8e 0x176403a88b70172 0x348c42889e880ef) (w 0x1e60258af10072 0x20e2818f1d0fd9 0x36c284884505f9 0xd1434580c50186)) (q (w 0x4c321841f0c26 0xb2c31283790746 0x20c2a9816d0dbe 0x17240f085c707fe) (w 0x10140fe86c9080a 0x7d44c640978d92 0x1a7403c809712fe 0x7e402b80010236)))))) (q (q (q (q (q (w 0x1d445b80b90b92 0x176419584270682 0x77a03cc077020e 0x25e4c683b106aa) (w 0x1e2c0418fa502d9 0x404b8d8303fa 0x25e06086c9080a 0x26642884530c19)) (q (w 0xd0403c80970072 0x1dc083832b084e 0x7840fc805700ea 0x2e42e385c907fe) (w 0xe645b85d90002 0x183404a81bf1125 0x1bac6528c8306ea 0x317408f81a70606))) (q (q (w 0xe42e481f901de 0x2bc46918c670d2e 0xcac29285d9116e 0x99202bc4150096) (w 0xfea03ac6970a46 0xc4475240779bee 0x26644ae898d0596 0xac478c4079939e)) (q (w 0x93c5cd8be9143a 0xd4c18886ad10aa 0x25744bf898d1bee 0x2b1c00b88ab11ca) (w 0x2406083f51866 0x253a03cc69700f2 0x2560408951121a 0x1e3404a827b1031)))) (q (q (q (w 0x9a403a807910be 0x9d203ac69700ce 0x1e2c3f6808102da 0x1a5c03380770e06) (w 0x32942bc8f7680ef 0x30c09080d50442 0x3dc28b8193031a 0x1ff47e185230456)) (q (w 0x7840fc807500ee 0x176419580570b92 0xffc05c8039116e 0xc0c619812880af) (w 0x3d240c980c3018a 0x1ffc4e640758d2e 0x66c34283790c2a 0x364037816309ba))) (q (q (w 0x1be5dc82ab0186 0x4dc6528c831ec5 0x1d428b869d00de 0x3da454885e5083a) (w 0xc842a8406f8d2e 0x4ec0a283ab190e 0x3da403780090aee 0xe42ec85c903f2)) (q (w 0x22dc00980b90d2e 0x30c0628e8e80df 0x51461987d106c6 0x1d67b485e50012) (w 0x17d440480d1053d 0x1de20e89cf10c6 0xbc55882c507f9 0x30cc3e8836303f2))))) (q (q (q (q (w 0x22dc03b800900ea 0x2a4402785e500ce 0xe434b82690bb2 0x108c009806f0172) (w 0xbe02b88b70842 0x360c3c589191a09 0x3041fa8c3307ee 0x3442b48ad280df)) (q (w 0x1d64a8892112a6 0x1dfc3db8ed90d69 0xd8c040878b14c6 0x5ac03a82cb0bca) (w 0x1d413d831680eb 0x17240f0806f0012 0xffc02b85e5005e 0xe405c80670bb2))) (q (q (w 0xbe2ec85c70d2e 0x7f202bc7d308c9 0x15d44c6406f8106 0x1de7bb88a080eb) (w 0x50c09c846f00e5 0x1b6a03cc255049a 0x20e2e9868d0542 0xf343e6861f08c9)) (q (w 0xdc2c98bf8812b 0x234c27580350066 0x26e10b88be812f 0x25e04b81dd11c1) (w 0x239446e88d9139d 0xd401b86e10dca 0x22ec29588c2813b 0x239434e906105ce)))) (q (q (q (w 0x23a404b88cf0d2e 0x11a204ec8e1013a 0xdc6b840d99bbe 0xc9c03240ef8062) (w 0x3bc4654065861e 0x25c467806518b6 0x20843e388e1013a 0x26c6d488230f26)) (q (w 0xc46d488230ece 0x413c2344065806a 0x19204bc6db0db2 0x344446540658b26) (w 0x1acc4308841168a 0x189403288d7056e 0x3d84472409d91ca 0x3bc54888ca81df))) (q (q (w 0x235c04e88bf0bb2 0x2e404d409d80ca 0x85c381875e8137 0x230a077c0350062) (w 0x3bc45f80b9180a 0x27446e86e511d2 0x239403288d70066 0x17643b7409d8d2e)) (q (w 0x22fc18984ba81df 0x148c46182cb01de 0xd401880330462 0x27603288d7013a) (w 0x43a077c0d11161 0x2e446185e50596 0x235c01a80310066 0x3de04e88bb00ca)))))))) (q (q (q (q (q (q (w 0x85c3af880f01dd 0x344446580350062 0x22fc191806511ae 0x27604e88bb01ee) (w 0x26a077c3d911d1 0x19446b80350062 0x157c07740318eba 0xcc01b850b00d2)) (q (w 0xc4417c87910ee6 0xcc01888c30596 0xc604e88cf006a 0xc4568809d0501) (w 0xce2ed8a908063 0xb52018c03111c1 0x216451e87b116ca 0x139431281d70d66))) (q (q (w 0x25b201ac0170062 0xd542d84037956a 0x2542032cf050896 0x26e49e898d0246) (w 0x1c5a04ec0170e29 0x5c38c40ef802e 0x17e00b805e81ef 0x1bfa087c0170e39)) (q (w 0x5c03f4119802e 0x5c38d407f8062 0xc439041238062 0x5c3924129802e) (w 0x5c4e141378062 0xc437841398062 0x51601886f88277 0x54e00b803119e5)))) (q (q (q (w 0x1bea0abc0310de9 0xc400341638062 0x5ae01886fc800f 0x5c6018801719a5) (w 0x339a0c9c0311a25 0x34620cbc0170062 0xc46b3419b8062 0x5c018806a837f)) (q (w 0xc400b888280d7 0x7d601884f083bb 0x7e600b80311f19 0x7f601880170ccd) (w 0x3e4a101c0171f3d 0x3a22102c0170062 0x396a109c031002e 0x5c67142178062))) (q (q (w 0xc459d42218062 0xc46f4422b802e 0x5c018863e849f 0x5c01880ae84cb) (w 0xc400b8db0815f 0x9d60188c3084d3 0x73a140c0311075 0xc435d41cf802e)) (q (w 0xa8600b8832853f 0x19da155c0170821 0x91a162c031002e 0x5c1b64247802e) (w 0xc410542c78062 0xc4114420b802e 0x5c01884a08453 0xc400b8e4685ab))))) (q (q (q (q (w 0xc400b800285f3 0x5c01886688007 0x5c018803a862f 0xc400b849e8077) (w 0xc400b825c8633 0xc400b824484bb 0xc400b84f4848b 0xbbe00b82ee8643)) (q (w 0xa3e00b8031051d 0xd1600b803107d1 0xd9600b803108bd 0xdb6018801707b5) (w 0x87600b80310439 0xdce01880170915 0x87e00b8031043d 0xc601880170159))) (q (q (w 0x64200bc017080d 0x4a404e40ad8b82 0xdd609d809c8323 0x1d221d5c3610ded) (w 0x9a407343d982c6 0x15e02f805681cf 0x2721edc8090529 0xfa60d181a115ae)) (q (w 0x265a1fbcdab06c9 0x262c85d85550002 0xff601b870c87f7 0x100e07c859f1969) (w 0xc2418381e11889 0x10461658b82880f 0x1aca044c0891351 0x14044441d81ea)))) (q (q (q (w 0x16ec2588c948113 0x21b44358b97104e 0x166c32784b70d9a 0x10b60d08268883f) (w 0x30a1d2c3a50765 0x5544c440c38602 0xc0604882c282ab 0x4da1bfc37f06c9)) (q (w 0x3c44c343b38f76 0x3c64a8898d127a 0xd9611d823906c9 0x7c609b875903e1) (w 0xa6e0d981b70535 0x10f6048808d02f1 0x111636d85a50c15 0x111e34b90611331))) (q (q (w 0x254c4c982cb017d 0x189427180b9005e 0x25d205fcd211332 0x2fc4c180331ec2) (w 0x254a05fcd211332 0x2bc34580e308da 0x20443f18a731e52 0x18c4ba89cd10be)) (q (w 0x24a431280bf1322 0x2fe6908999088e 0x11b4071c2e712a5 0x1106220898285cf) (w 0x1f8c3f7880905ce 0x149456d885f10c6 0x177c4cc84471252 0x265437280671a42)))))) (q (q (q (q (q (w 0x73411542e7817e 0x217c40887e31446 0x18bc31683f115b6 0x164c173897500c6) (w 0xb9e69089991132 0x3fe4291823101c5 0x1f8c223892907e2 0xb9c4c88adb10be)) (q (w 0x2fc4ca86e500ce 0x1102071cd211332 0x38c4ba85250066 0x218c3f187ef1012) (w 0xb9c4c88adb10be 0x2fc4ca85df0dca 0x34844cc84471252 0x148c18a8982817f))) (q (q (w 0x34844cc847f198e 0x2fc633897507e2 0xf6a05fc4471252 0x218c071c7e30fde) (w 0x226410e42e790be 0x1a5c4cc80bf127e 0xc5632a8138817f 0x3f120afc15f0d49)) (q (w 0x4821edc5d30106 0x32cc0e48179031a 0x8b413c822e831b 0x8b61d9840c8393) (w 0x4860c3818f0241 0x61e20c84d908a9 0x26220c7c733026d 0x52117c98d139e)))) (q (q (q (w 0x12c644811f034e 0x32ec2e88026802b 0x2465d411f9d32 0x25cc15b8faa834f) (w 0x1b42ec85d7127a 0x32ec2a981a70182 0x18940aa80670abe 0x1b674c811f02aa)) (q (w 0x15540338001017d 0x18940aa411f8abe 0x9e608f8986834f 0x154c1d9c6d91975) (w 0x56a220c009081b 0x56e08f86b11d32 0x4033802f0551 0xecc0ad82790882))) (q (q (w 0x5ac233415b8aa6 0x3040d38f5282d7 0x56c2f780050882 0x47c49e415b80ce) (w 0xece08f8984834f 0x1820adce9902b5 0x69a206c40d0bde 0x3cf2206c40d1606)) (q (w 0x2464306878b0c2a 0x172406b81e1165a 0x304c6d140d78666 0x4dc3548733023e) (w 0x30fc1cb8a7503de 0x1e9c435901b19da 0xc446c180d70f16 0xe04036816d05a6))))) (q (w 0x103413c8a0d00ce 0x9a036c15b0aa6 0x32ec0dc80d78056 0x56c0368553141a) (w 0x56c5068cbb0b8a 0x6d8aa6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,56826565858343750437265468673963048984),(2,136905305702511),(3,1842008533760098308),(4,16711901371),(5,45084876021785),(6,539067419000905798761328439263165797466151),(7,1148554810352132283),(8,1333096279248805926),(9,13825851550),(10,35893496819555423121674699578866344084),(11,74956278805445373977673746),(13,409858355772031001),(14,169328549060628),(19,16711991515),(20,22818037785),(21,132506654793897),(22,16644636741),(23,136904970133673),(24,229256563744772),(25,127008023060649),(26,4686036006804363370500),(27,136351925583923),(28,1148554809949610153),(29,7261417106009994342780755981352964),(30,23690174537),(31,62128715948105),(32,140204444532860),(33,15237857384426896056402),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(41,2804229382568962916361),(42,9408879927867479539865),(43,262466865186226009010262474756),(44,11275329595),(47,1842014031989407748),(48,136904902926505),(49,68726725337161),(50,13135216816243581214756),(51,17047691390),(52,188022595969046),(53,32705069070835729072779648942522450199650622390276),(54,1153058408166826079),(55,623986464710441682775963222086),(57,13691617436),(58,9298140915524648796255),(59,9298240006267430600903),(60,8670884048183659585691),(63,222656339492894),(64,170432825581606),(65,77380661380308376802107567),(66,1121528264315969647),(67,7527145383217088184475),(68,131957099847791),(69,118210789105823),(71,139651869827254),(73,22817759252),(74,118781573954090989240541253),(75,1153061708179005655),(76,15771934882),(77,9298122883536704757846),(78,1747438439814627332),(79,57491179856237417447110948767997771780),(80,27985281092),(81,210015244574799),(82,572025879535534140),(83,13020446739),(86,76775497467181022578131114),(87,4630814741),(90,136905305038960),(92,136904701305001),(93,963883583579685063),(94,106663500767381),(95,16711893082),(96,16711630906),(97,58639728370867339409965204),(99,486442641329152041),(102,113262516986039),(106,873787398689071253),(107,1121528813064741033),(108,1153061707306426551),(111,4685954936513512529942),(112,12618144951404268347417),(113,129672827357132916725104727),(115,53171411936823465561650680749334167556),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(119,1769956437951479812),(120,623992509856305325402309181499),(121,231451224629284),(122,15704498285),(123,1783467236833591300),(125,23624146969),(126,968380584794800279),(128,127558852591655),(129,837769594772889694),(130,986394983572717723),(135,1823999633479925764),(137,1585403974139117662),(138,1153061707910537407),(140,1805985234970443780),(141,140754603016423),(144,7969822189595540005000),(145,220457316237342),(148,213860246470686),(153,68727060545577),(155,217708537167902),(156,215509513912350),(157,1751936541212688388),(158,9408961001457939194039),(159,12988021098944072843296),(161,873801142920011931),(162,1787965338231652356),(163,103372455717966319086174278),(164,13355929156956256428111),(165,103063877943512639090294824),(169,69786640229295907529778241769937715204),(170,131955757547615),(171,1769950939722170372),(172,15384854791045540691988),(174,562984042308763680),(175,8670820997789681836189),(176,22818234455),(177,1805979736741134340),(178,127558852796623),(179,1612350795918270511),(180,900812292840325192),(181,252559716987521837669936152580),(182,117659958763574),(184,421968579764885573702909716409178833223698),(187,8389058601),(188,122609909481630),(192,14094852773211485650975),(193,9372081028507381448758),(194,69827377897575),(195,72846340961481884079562888),(196,186930399739986),(198,574471583812817283805734969480),(199,153387106943006),(200,23576857594774246886965252),(201,34155142983842989261160452),(203,314460346836157933512206548996),(205,213860581916676),(211,1121513966234492968),(212,1657386792662163501),(213,10805821592),(214,227055728476219),(218,1540282755446136857),(220,17047027771),(221,126034132481866612198375459),(222,9408961006406077309111),(223,216059605172228),(225,188029843759191),(227,13577704450542265024620),(228,8560118007651766681736),(231,64473561576999749432662527499240144900),(232,188023401275471),(235,4612172458870298001482),(236,1540278906819895327),(237,1058472919582687418),(238,37935634415634),(239,51682885550148),(242,1612349146650714147),(243,103366643802266),(244,12544921009184619167896),(248,23576045938032805247467550),(249,10847144907794660253730),(250,1787979085415464964),(251,8634112154474447347806),(252,973113960970621581838289879044),(254,8376949636931952490052127621267486),(256,72544109439018734414512264),(257,31132902365903947156406276),(258,980472087971674499862600310788),(260,819750800968704162),(261,15384953885632317767701),(262,574473698252265855907775398024),(264,61151709215533953891821776364190113831),(265,1751970081485447198),(267,213861655527428),(268,77078208523943437877567657),(270,8388943876),(271,871543943906979960156022210564),(272,225328059175747842285173432324),(273,100065759698998),(274,140204444557502),(276,534977052211652088029986547080335158640644),(277,12544128281080523669508),(278,25994783138088236209258526),(279,1711506412973768790),(280,1121523315238166681),(288,9372081028507381202968),(290,1878057672213954564),(291,23576045938027306682605586),(292,12027664488512367419461),(293,1148554810351870127),(295,102770059122640365700718596),(296,1531323939065315382),(300,127558852403371),(301,3948026617973076181042),(302,255037713608641146354984435716),(305,563001636575436870),(306,1603340847884238866),(307,11216124833512066236456),(308,34155032438489284604035076),(309,13135216814039457407012),(310,1616846146054275108),(311,13578415989046484197455),(313,126457461932231),(314,15533946492997081686020),(315,812112847091835652280317968417),(316,1121524964437868639),(317,1144052856032034879),(318,77380661299234236519628982),(319,15532721522143297732649),(320,1896055028226138116),(321,38387453542908282603651134),(322,69825297047574),(324,3568263526443546791099684667418792828747341842),(325,1914091971288031279),(326,136905372786854),(327,1751961284318208030),(330,871613163359315688320211337303),(331,68727060881444),(333,128452426897001783578976291),(334,169328817659929),(335,8518926504459893216379604708851716),(336,307042983687591149205452980228),(340,136901681283199),(341,3991987215282628121533946897725072046939062276),(343,76776087785532471244742751),(345,11806479191216153272361),(348,11216124826914795126824),(349,14094366441083222614110),(350,140204444623038),(353,72846488539933673122005160),(354,7464206541841031285746222537867268),(355,8518891836395214855816118656237572),(356,9298240005714318688366),(362,38387564160308583296475140),(363,12175328513094859710533),(371,14057463938040973738071),(374,169328549068819),(375,1747458785141817348),(376,7140255034240141380075275397349463),(379,65892655959621923227762728),(380,2545848859249099292676),(381,572017632728244265),(383,1080992568865448047),(384,72846488539933675336597672),(385,138551217315989),(389,29233534107908906318995372638975379340299344248850),(394,14462819373070820950046),(395,38085258972482823352860702),(396,126044610579306241390559253),(400,229255422992412),(406,115461787854225593566183548),(407,3025518247261363142664),(410,572004986935042073),(411,11438125272444625674278),(414,1585384726779904086),(416,136905304703000),(417,1121523314298568862),(418,118790096345330748506652676),(419,1121500772229423165),(421,1032499423640286808381479149650),(423,8523323608043005337753),(426,138551887888453),(428,1387141124581597225),(430,227054654545955),(434,264946674236744958718098243588),(436,25502392365),(437,1058449279075852442),(438,1765473183786131486),(440,819750801170038951),(441,106389493939676685070073860),(442,22972025741072761161400324),(445,23623065631),(447,2170443155347562347837641692774404),(450,9298280541412856086640),(454,193521630535759),(455,132506923262125),(464,136903895998633),(466,140201558532279),(469,175926021652509),(470,1040435979809480854),(471,69521278092873184592748600),(472,1135026967227105375),(473,1121522765414580319),(474,14095023909999875964961),(477,13577312604386650169377),(484,68726054076466),(488,4685968444563615531067),(489,3652793136153727483908),(490,125736255201705019729961010),(491,117659958665270),(492,1274554980711415812),(493,77380661380308376802107560),(496,229256563925051),(497,227057674674231),(498,1148531167496429735),(499,60755311598650549368700949),(500,27203635044604887640981508),(502,9408879931715770458281),(503,10940022933),(506,139650460467263),(507,470968576149794289299264083614695965310980),(508,1044962120968954014),(509,16644751455),(510,15238127599858473517138),(513,77078171589914096511033497),(514,14362329171),(515,55617339886213690209132638),(519,12027736546106405347394),(520,100066832834597),(521,69824827408446),(526,25503285373),(527,4685981960860928368719),(530,209465488662583),(531,1148554810352271591),(532,1035945575865442498),(534,34155032438489284805361668),(537,4685981958111276548134),(538,210015244501039),(540,1144052858447954015),(541,1135039055814860873),(542,14967029935),(543,14094366441082954178654),(545,1049460773398061206),(546,9445881513402414391510),(549,138554169589859),(550,210015244656687),(553,15906152610),(564,140202699579566),(566,968384433085554841),(569,7583899693),(573,1058465773025509546),(579,7343049350197241128486661276581930),(585,129758144028835),(586,23958577220),(588,187473981136964),(589,16913113277),(590,210563054059575),(598,1657386792527847503),(599,210015244394575),(601,2793597),(604,1540292101295194191),(610,129207583236266),(616,193520355352649),(619,12396716465226540220488),(621,193530690732126),(623,13355938164705535516714),(624,8389353497),(630,463922444504686642),(631,1540282755445858323),(646,56831109137904124992277285376623132694),(652,1085494517078352041),(659,1531362426402439292),(661,1144051208979669145),(662,2535573579910046760885642171220018),(667,69825095827511),(668,3121499),(669,1058456975590129831),(678,16913244378),(679,23891632173),(686,72846377854951337586122914),(688,132506654990537),(691,1540287703517159503),(694,210015244476447),(695,169328549183517),(696,1531360778611540080),(704,9150625514134080520342),(705,1148554806929318038),(706,1896153996219449468),(718,1067480670539563211),(720,62128514474009),(724,8633932013241286017178),(730,23891640325),(737,1058449279075770522),(741,8389353492),(742,69822882502625414641688712),(754,12215058489),(755,1153061708111863994),(768,1657386792662171695),(769,195719646969891),(770,1523770),(772,20736843798),(776,14094924830806597451855),(781,68726725238804),(782,231461829132308),(792,140201558532283),(794,195720318378057),(796,139104127639708),(797,139103993028781),(800,140754602877115),(801,127558852665547),(802,56630352355383),(808,9445818463007362638025),(809,9372081028507380973679),(812,68726054076471),(830,6308978713),(833,479135186802387433974197980284826299883538),(840,127244128496397831914610757),(842,237501088940082),(850,1058448729051619482),(851,572011035054719031),(852,8389058580),(863,1724930340436983834),(864,572019282264383510),(865,140754602877111),(866,11275534393),(867,169330361171997),(883,115457101728133599696740407),(886,17181958303),(889,27985420396),(898,8486403096097724186696),(899,53881573244964),(900,22885146684),(901,3547457),(902,227055728476210),(905,3252489),(911,15495535255487798001684),(915,129660651731338809508601876),(916,124825206662251983023669283),(917,2785285),(918,130869835760325128897200163),(919,3186967),(921,3252503),(925,3449113),(928,235302065684539),(929,3186971),(930,3219739),(935,15495751454661412470852),(936,233103042428978),(937,231453774987314),(938,235302065684530),(944,3449129),(948,3186987),(949,3219755),(953,3514711),(957,38387342839901100647579680),(959,3416373),(960,3449141),(962,14094370921041806483550),(963,3547445),(966,3449143),(970,1391646373677776938),(971,3416379),(974,3547451),(976,122106156644342787438133278),(977,1040449724912836771),(981,4685954936513512472608),(984,3383643),(985,3514715),(986,3416411),(987,229254751731762),(993,3449161),(994,3481929),(996,9187383865151929393300),(997,68726054076475),(998,3219787),(1003,9298059825444266410066),(1005,1486237360290619461),(1006,138555110015085),(1008,6308945945),(1009,3449173),(1011,169341435052091),(1015,3449175),(1017,369325959461240857),(1019,8389533737),(1022,127558852731075),(1028,3514721),(1031,3416421),(1032,3449189),(1033,1720477324451766382),(1042,109417084915129651676692554),(1043,3416427),(1045,3481963),(1048,170428463505430),(1052,129758144192675),(1056,3481969),(1060,8892186428074263658665),(1064,1400997),(1067,3568263526443546791099684667418794478014783506),(1086,140204713058494),(1087,20670013481),(1088,209463542431799),(1093,1441184869865873447),(1095,1540300897656692758),(1099,1441249191698858040),(1104,1135039063264952522),(1106,1720444883825385534),(1108,101167351193623),(1110,193520355352645),(1113,17613853160288775911932482322849480708),(1115,136904701239465),(1124,100066833662009),(1133,1720444882952609847),(1137,195720318378052),(1141,1720477324451766366),(1150,1148520721666203814),(1155,231453774987319),(1160,169328817659940),(1162,169333179736100),(1164,11437553315291949621286),(1245,972895730301067417),(1246,15771476011),(1253,9408961005855381840073),(1255,25502392433),(1259,3383607),(1265,1612350796187099174),(1267,342297763620593673),(1271,441402795825184788),(1274,56631157776457),(1276,3481957),(1278,140202162479263),(1280,2941239),(1282,140204713058526),(1284,1135043458022703166),(1285,1630363545428901930),(1286,140204444623070),(1291,1630365194897940522),(1296,195720653889581),(1297,195719647010852),(1298,3383655),(1303,4685954936513512489010),(1305,932356736383549611),(1307,3383611),(1308,195719982514212),(1310,3383679),(1311,2924853),(1312,3416405),(1315,369328158551719956),(1317,2924885),(1318,369335305377226772),(1319,3514709),(1322,210015244476475),(1324,12618716999275512823830),(1325,20871340073),(1326,1873541430350741512),(1328,27985420348),(1329,3416445),(1332,25502392379),(1333,22817726469),(1334,4685981960860928294960),(1337,1603350194404778020),(1338,210015244378174),(1339,1144036913717887150),(1345,113262516822174),(1346,3137877),(1348,1116993324109840424),(1352,127558852731081),(1353,140754602877135),(1354,210015244443710),(1355,1148521271623344282),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1362,27985068067),(1364,23891599365),(1366,68725785452569),(1367,22817685533),(1368,562982942528651300),(1369,1860056472475123774),(1374,68723637968938),(1382,495455339551465542),(1384,3383639),(1385,51682885550100),(1386,572013783364026447),(1388,210015244501047),(1389,3113085),(1393,11437733460926311882802),(1396,1040432681274646678),(1397,132506654941350),(1398,1040449724912951449),(1399,195735887355940),(1400,1044962120633270430),(1402,127558852731087),(1407,59380540784713),(1414,12618036868861838114889),(1420,127007083511977),(1421,62129789821001),(1422,18790686742),(1426,1657386792662163497),(1428,1441182670104338464),(1429,11807303349947962114093),(1430,102266125508775),(1431,1117024664688443460),(1433,38387453335714659312222246),(1435,27917492246),(1436,23891632205),(1440,1531268957846528037),(1441,1612358492768493606),(1443,1612358492768493638),(1446,1720444884228071511),(1447,30830375736082308503060484),(1450,14027415752),(1453,139654621216831),(1461,193520154107984),(1462,1585329197349003337),(1463,22817726532),(1464,22817759305),(1467,15772237867),(1468,23623090201),(1475,8389017625),(1476,12618617908530785214546),(1477,15705358435),(1478,172627486793754),(1483,3449191),(1484,1616862092395864126),(1485,4685896363877215911974),(1486,193521630560329),(1487,1387139474911428633),(1488,59380540596265),(1489,11438098344863561375785),(1491,572015983461122086),(1495,195720318345257),(1497,1612350796187099206),(1499,1414199006632304682),(1500,9445818460806661603504),(1502,23690453052),(1503,68725785460768),(1504,8389378080),(1506,209465488818270),(1511,25636626463),(1514,3137661),(1520,33249260510085932840009798),(1526,210015244632123),(1528,127558852354211),(1529,1585336893124976672),(1530,4685981958111276711986),(1533,180327490854982),(1537,11585127268431583174682),(1540,28253503523),(1542,1657386792527724585),(1544,1896067126008225817),(1545,1441220604195168281),(1551,8523364145387386757278),(1555,1607818056078606372),(1561,12483739699),(1562,53881573285929),(1563,129205368479919),(1565,1585318750780448837),(1573,1040435979876753577),(1574,3121521),(1576,196819964190758),(1578,3137899),(1579,1720444883825385566),(1580,1720444883825385563),(1582,9187383865151929393302),(1585,69826370822170),(1587,1153058407294771353),(1593,8523309097),(1594,1540282755714834502),(1595,1540300897656692806),(1596,210015244214303),(1597,53881573097497),(1598,11437481256048577101871),(1599,1441185969377378333),(1601,132507057873052),(1610,13355951675504417628234),(1612,210015244501051),(1616,132506654941382),(1619,1085496715363246236),(1627,4685914399168258334775),(1629,139652608213087),(1630,1540282755714834454),(1631,4161232921),(1632,2842965),(1633,126458199302230),(1634,22817685581),(1635,9445854494552153727129),(1637,56630352240681),(1640,1544778657552711748),(1650,1085494517279744158),(1660,1657386792661942313),(1662,968378385838825625),(1664,16644915299),(1665,23624032350),(1667,999917878961954969),(1669,208923316928637),(1672,136904701567177),(1674,188025011888150),(1679,2941209),(1681,7969853728537095381128),(1682,1720444883825385559),(1684,195720318058537),(1685,202317723713613),(1686,12101424440460393652249),(1687,188022797295686),(1691,169328750559261),(1692,23623090205),(1693,1896151796926922802),(1694,175925820325919),(1695,188022797295638),(1698,231454378844210),(1699,1585329197550247968),(1705,210030344265807),(1717,127008023060646),(1719,132506655056073),(1723,563012082740985903),(1724,9445854489053589078169),(1726,2785299),(1728,169328750395421),(1729,27985420347),(1730,1540282755445907475),(1731,140754602647735),(1732,210015244443679),(1733,1117021365884412015),(1739,69827377741883),(1742,1540282755446251587),(1744,15839617067),(1746,1612347497383321641),(1747,15839617099),(1749,12765570287405265018909),(1754,1058458075168858268),(1755,1441221707330707497),(1756,1121523315708190921),(1767,1878059875398467634),(1770,227056332455986),(1771,195720653922377),(1774,196269402898482),(1775,140754602614959),(1778,572019282264440900),(1781,1387136175772565529),(1782,117661368910023),(1783,3947932027535749431337),(1785,11806425148020893351983),(1786,187473309876274),(1787,138552827412563),(1788,1715923141182242890),(1789,9408879931715770310831),(1790,190221820583962),(1791,14315177848892333588552),(1794,1148554810351902903),(1795,11437233557518980341782),(1798,140202162643134),(1800,486442641329258546),(1801,1148521271623344298),(1802,1896052830545313828),(1809,1342104577746755623),(1812,104466155413658),(1816,22817759257),(1826,53881573244978),(1830,6308904985),(1831,7969822187946138304648),(1832,172627285237786),(1835,10920981429183024775204),(1843,129758144192687),(1846,911217564834510596294926811183),(1852,14647174204573161676866),(1855,3800452665383399768119),(1857,115465181766875636000579666),(1858,8560262138234951712904),(1868,17181958239),(1869,140202632241335),(1879,1657386792661884976),(1883,1657386792661884969),(1884,131954214576300),(1886,8191322751511396016295),(1892,1720444884026613847),(1898,170428463505446),(1899,6308945949),(1905,132506654728361),(1911,534854781291855223646099546248),(1912,210015244476471),(1920,68727060840516),(1921,14462751801482010001480),(1930,136904701452486),(1933,1387141674337493012),(1936,136905372786886),(1937,563009333626552370),(1938,1531362421972631634),(1940,195720318345284),(1955,1004412131129745566),(1958,38387453497865138430525490),(1959,127558852468911),(1968,8389533769),(1979,119860459299015),(1981,4685968447312394436646),(1986,75264155603631956639121576),(1991,968378385771602073),(1992,12684927138),(2001,139101912670395),(2004,140202632208559),(2014,562984042241654809),(2017,8523364145386782736542),(2021,9445818463005819003055),(2022,127008023011494),(2023,8523364145387923792055),(2029,1040449724912951465),(2033,8634040089182888378454),(2035,1040440378393026711),(2037,62129789820969),(2040,860287595661549730),(2043,9297996752507615272985),(2044,186931608207428),(2051,9372081028500267327591),(2054,13135216779954597150788),(2063,1144052858179518559),(2066,231453774987323),(2072,1612349146919657510),(2075,139654621249704),(2080,1035927978377003071),(2087,129758144225455),(2092,56630352355378),(2096,1024025),(2106,16644489273),(2111,1135009369202589759),(2118,11585672273255928922138),(2133,1040435979809579158),(2142,14130485216627722174506),(2152,106663500800151),(2167,138549740404773),(2176,4685954936513512529970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2188906 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b435880d70dd5 0x2415440d78002 0x35c08fc00100ce 0x2040f085c881af) (w 0x177c0138d830f16 0x30406b816d023e 0x437580670012 0xdd2040c06d0d62)) (q (w 0x14b206bc0cb01a6 0x1b9400280bf0b2a 0x9e403680811976 0xe1430c83630596) (w 0xe413c86e50d62 0x20465d80b902da 0xb44386411f80da 0x16fa0adc3cb02ae))) (q (q (w 0x56c48383b303e2 0x156c09b813903ea 0x29cc55484ad039a 0x20445cb88411e52) (w 0x217c43088591aee 0xe1431289cf06c6 0x32ec37286b10b26 0x83c04080bf00da)) (q (w 0x55208fc11f0766 0x69c03686e50fee 0x1b60408cbb023e 0x2061f0883d038d) (w 0x3fc208fc5851009 0xffc2e786df0926 0x303421889ab0c2a 0x27e442087c51bae)))) (q (q (q (w 0x8c429383550fca 0x2db42c4898d0aa6 0x10ec05f820f023e 0x47e4bf80011362) (w 0xe44d580051635 0x26c44bf811f1292 0x210475b814a823f 0x2bfc23987e50c4e)) (q (w 0x10ec4bf852706aa 0x26c400080bf09ca 0x52e08f89a312fe 0x29043138803043d) (w 0x52c2938aff08e6 0x22ac08f89a309ca 0x26c44bf8001017e 0x26ac01c8948823f))) (q (q (w 0x27e43e28dd71a5a 0x429383550fca 0x25fc08f89330876 0x10208fc9a31362) (w 0x46a08fc11f0b6e 0x1040a5c6e50ba2 0x175c020411f823e 0x141644155823e)) (q (w 0x5b60aa811a82b7 0x2a441d887e11319 0x24cc0aa811f0002 0x7c61518370834f) (w 0x171c20c841508f6 0x4f40fac0010b92 0x5b4372815502b6 0x293c14a413d823e))))) (q (q (q (q (w 0x1edc3aa88050fda 0xec44c684eb0ea6 0x112c1658a910002 0x4f410c803912ba) (w 0x405f81a70a4a 0x1060208155023e 0x47e0048ff70181 0x26e209ec4391739)) (q (w 0x2a0a08fc041023e 0x4a46ff41558332 0x84c04e415b895e 0x164c4f780be82db) (w 0x26e20d3c9a3004e 0x9c05f83550a6e 0x4f2107c95d0082 0x784146403d807a))) (q (q (w 0x275c6db89191362 0x21fc70a877d0f52 0x1044dc835506a6 0x257406081d30626) (w 0x3774032413d841e 0x2fa10fc9ab0896 0x4f400482798a6e 0x1044dc895d06aa)) (q (w 0xbc0308278827b 0xd54107813d1292 0x18602089b912ba 0x34a201ec03d1361) (w 0x1e644fc8339137a 0xd4c43f8e150f06 0xd544dc907f063a 0x43bc00480c1059a)))) (q (q (q (w 0x10403083a11292 0x83e6fb821e827b 0x83c1188deb1265 0x26ac03288170f0e) (w 0xe844a490ef027a 0x9c00480c1059a 0xf405f406580c2 0xf6020897f00ca)) (q (w 0xc141138379112d 0xae41de413d864e 0x9743bb819f0716 0x16f4200866502ae) (w 0x4f40f08a9b153a 0x7140ea82e105ba 0x9ac2c982cf05a2 0x1c2c05c89a3034e))) (q (q (w 0x1f943f48a2513f2 0x2c06884fb0fbe 0x22ac499804f0fae 0x1841aa897f1372) (w 0x10403280bf09ca 0x27d4295898c8017 0x1844bf80410872 0x2e44d1800b00ca)) (q (w 0xffc790404f80c2 0x1d44fa81df1346 0x25fc02089b9131a 0x3d1a032c06506aa) (w 0x26ec68383091a46 0x19429180f919fa 0xca40278051007a 0x91a005c0610016)))))) (q (q (q (q (q (w 0x10d444785310162 0x28f456887b10ada 0xf62728b6f0fbe 0x13e4dc9007080d) (w 0x2e41f585972019 0xca402789a3081e 0x2044020800b0856 0x42c08483c4809f)) (q (w 0x1d4c14d82f909f6 0x4e410b86570712 0x1f8c19a80dd04d2 0x85c3534061813a) (w 0x24cc027895d01ca 0x26c4455809d00c2 0x1c2c43780751bee 0x223c06d814710e6))) (q (q (w 0x2fc4dc886d0fde 0x13e3dc898d0082 0x1f8c27c81510a61 0x18643587b510da) (w 0x26c2032c3f316dd 0x165c2d640dd9442 0x18a406e840f07d6 0x2c21587b9009e)) (q (w 0x1fbc0a388111362 0x37dc4dc807500c2 0x2fc43687e300ca 0x268a027c98d0082) (w 0x13c07780dd1e2a 0xffc408800b1156 0x1d403087ef028e 0x1f8c0328df71372)))) (q (q (q (w 0x263402080bf10da 0xbc67c8948809f 0x12ac25889a3104a 0x51c02786550816) (w 0x21bc3f788271082 0x1044dc886d10d6 0xd22027c98d1362 0x2bc4032c49b0286)) (q (w 0x171c7a7841500ee 0x141bc87850bae 0x1b444ae896f0ca6 0x2c56c8c991d92) (w 0x1de02080bf1372 0x3764ae844b0d4d 0x1d44c6804f00ed 0x21c2027c0411372))) (q (q (w 0xc6203ac86d01c6 0x21b45b784f907d6 0x1de3f687ef1482 0x162c2928c111265) (w 0x2024436800b00ea 0xe8415440e390e2 0xbc0dc41098012 0x4244ae8cb70896)) (q (w 0x1044dc8df7203e 0x13c00480c1004e 0x13945428f24809f 0x2e405f832d0a56) (w 0x42602780410742 0x21b4085c4e50ea5 0x9c1968593017e 0x257416580411346))))) (q (q (q (q (w 0x1a4451c41098212 0x2fc43690ef1022 0x9c19682af0212 0x26c40278d111346) (w 0x13e00580411372 0x1a9c499852b12b9 0x268c2c989b91c9a 0x10421c80bf09ca)) (q (w 0xc9c1834109804e 0x2a5406d827b06f2 0x26e403b80e314b2 0x1394005804f0bba) (w 0x9c0208439017e 0xea09ec109131a 0x2894568840b01c2 0x34463d87df15a6))) (q (q (w 0xee45589331e4a 0x296454a83291151 0x1a9c03b80e312ba 0x43bc38383eb0076) (w 0x17744dc813d1292 0x268c2c9800b009e 0x10421c80bf09ca 0xee084898d004e)) (q (w 0x47c05f84390cf9 0x12e400140e18082 0x3b2421a818115b2 0x1d6215807700ea) (w 0x13c01d8d6f0015 0x2403a80be81c7 0x38c4c6805912de 0x13c01d85b70bba)))) (q (q (q (w 0x24cc29280411372 0x37da027c00b01c2 0x16601d800b1a22 0x1042a98db9203d) (w 0x372005c03b0016 0x2c02780b9005e 0x10401d89b900b2 0x116c11c83748017)) (q (w 0x1a5c005403b88c2 0x1062e580be8017 0x1ae2027c03903e9 0x27e442f8a7305c2) (w 0x1f7c3f287e30e1a 0x249a02cc5930c4a 0x4184111885907c6 0x88a03ac06715b6))) (q (q (w 0x254206ecadb084a 0x236c1eb825105e2 0x200c3f685e300da 0x217c3f18d8310d6) (w 0x19a070c06714d2 0x344401340e391d6 0x3840718559017e 0x19c0608d8310d6)) (q (w 0x12c04c820c81c3 0x10fc2f180dd0656 0x10fc3c280670ab2 0x38400480bf0ab2) (w 0x2665ea803300ce 0x3e4422988510159 0x23c1a540ad841a 0x954742886b0852))))))) (q (q (q (q (q (q (w 0x139405680190f0a 0x1494195804b03ee 0x2fc2ac85e300ea 0x26403380e10012) (w 0xc0c00a83768033 0x348c7418e290b52 0x4c51e87b10242 0x3b8c20e818710b2)) (q (w 0x12c633802f0dd6 0x6403a85250656 0x2405f84e50132 0x19c35885e301c2) (w 0x31dc1ff85c6802b 0x138c00480bf00ee 0x19c358809b0206 0x34442eb801500da))) (q (q (w 0x6c2d3861a8033 0x90446480d118f6 0x1ac40c182cb09ca 0x61444e8034805f) (w 0x2fc2ac802f016a 0x1fca017c067004e 0x163201ac31b03a6 0x4bc02d814f02b6)) (q (w 0x4e43a98745016e 0x410425a817d0b26 0x1b4421a852f0a62 0x28f43d888090d9a) (w 0x2b6c42f885910c6 0x2fc2ac84e50856 0xbc3358067004e 0x15646cb80150032)))) (q (q (q (w 0x19c00c8027017e 0x66778894e802b 0x200c42f83b50b15 0x645b88a410fc6) (w 0x665ea80670ab2 0x9e09887450271 0xcec19c81510526 0x13fc34984e906ae)) (q (w 0x354c4098c7909ee 0xfd40608bd507e2 0x28dc42f87e30012 0x2b6c431880910b2) (w 0x19c00a8019017e 0x249429183d4805f 0x253c4b982d31826 0x241fa80c100ce))) (q (q (w 0x298c54a870b005e 0x2456d83f510ca 0x19c5ea8019017e 0x2f1420e4015802a) (w 0x2dc44a74019800a 0x2ac0a8812e805f 0x244e7857080b7 0x1f8c5318d830182)) (q (w 0x3a0a03ac86d10d6 0x13944e785711982 0xd440608009017e 0x19c03a86b714d2) (w 0x2474180be811f 0x126c450409980ce 0x14bc22c80990032 0x2405f84e50ab2))))) (q (q (q (q (w 0x1ec403386b100ea 0x326200cc08f10b2 0x6e405c83a1055e 0x30403386b100ea) (w 0x2fa00cc0150032 0x1d627281b90742 0x17bc2ac859303f9 0x2e41d08b8b017e)) (q (w 0x19c0dc8c790e1a 0x21ac42c8075059a 0x19ac00a8d8314d2 0x375423240158032) (w 0x4bc1e6848505a2 0x1cc02d814d09fa 0x4e471487450f9a 0xde425a81250936))) (q (q (w 0x15b429785311d06 0x28f43d886d1086a 0x217c42c80a50fc6 0x13943588adb06c6) (w 0x30400480bf0ab2 0xf92004c067002a 0x341c67e83090afa 0x24194852301f2)) (q (w 0x15f41d28582802b 0x1a7c36140198a2e 0x1f8c0f440758012 0x1a6c35b820110be) (w 0xa8c02683471bbe 0xe94125830503f6 0x1ac42be84690a26 0x1d400480190002)))) (q (q (q (w 0x272c25981e88033 0x1ac400c86d90dca 0x1b0a00cc0090002 0x5400480190d3a) (w 0xa413f891e802b 0x217c3f1857106c6 0x1b14004800115b6 0x2dc466387048033)) (q (w 0x2fc27287090312 0x241b186e50002 0xbdc66583ae8053 0x1abc1878329064e) (w 0x2fc27280290bba 0x381406086e50002 0x131436c40298012 0x1f2c55e8b8b0466))) (q (q (w 0xde41cf83a50182 0x2400080bf09ca 0xca41938018809b 0x13436d40198052) (w 0x2884155404d8012 0xf34661898502e6 0x14bc298838d115a 0x13dc6be8aaf00d2)) (q (w 0x2e5c3d888090e56 0x218c40887e30fde 0x1adc5df885f10b2 0x1d618380db09ca) (w 0x1f2c5db8b771715 0x1d41bc839f0182 0x28dc3d8852f08b2 0x641b186b710b2)))))) (q (q (q (q (q (w 0x405f84e5070a 0x1ac4004801500da 0x36141e940198052 0xa66618d2f14d6) (w 0x405f84b316e1 0x2ef45ce40758012 0x1adc812885e811f 0x2d470280c10b26)) (q (w 0x2400080bf09ca 0x64292807512ee 0x1cc404a828a8133 0x12140ba80e9048e) (w 0x34fc0e884ef0a5e 0x1fbc30e87b109ee 0x217c43088590fc6 0x139404c86b7177e))) (q (q (w 0xbcc0048001017e 0x25cc4bb810700da 0x5400c852500ea 0x1b6c004401986c6) (w 0x24ac312828a80eb 0x5cc6088d3f048e 0xcf4089838d0156 0x202427c85310b16)) (q (w 0x218c3f187ef0f62 0x2b6c42f886110b2 0x1b400c804d0dca 0x405f84e5002a) (w 0x3e1200ac2f30012 0x24941ff85d70432 0xf7c3f78c111a5e 0x2fc27287e309ee)))) (q (q (q (w 0x217c00a84d50002 0x1624265858b0012 0x218c404806d067a 0x640a581128033) (w 0x218c40480150012 0x18540de401980da 0x273c1c2404d8d66 0x6402680010d62)) (q (w 0x147200cc009002a 0x1b7c1d284231fce 0x2400a8019009b 0x2666fd8468812b) (w 0x540048019012a 0x25636f80088033 0xde41a181331275 0x8c40368b9d074e))) (q (q (w 0x2437280b5002a 0x3d40e3409b8032 0x218c404809a814b 0x3ea437280b91a16) (w 0x2404a8e9b002a 0xd3a04ac0090db2 0x5403a869b02ca 0x1d604a80190652)) (q (w 0x174404280810169 0x3d46bc811b0172 0x1b5c06085e70652 0x6404a8075073e) (w 0x29200ac009002a 0x1764002841d189a 0xffc358806e8033 0x584078406f8b8e))))) (q (q (q (q (w 0x654060811d18ba 0x106454183a30316 0x344434f85c70b92 0x149421380b5009e) (w 0xa547f140758bae 0x1fbc404807518ce 0x1acc42f88630fc6 0x1b400280f5016a)) (q (w 0x1494688804f084e 0x5400486b10bae 0x3bbc0ce8bc080eb 0x46c35186a11a46) (w 0x1b400a800900a2 0x176408a405180ea 0x2d2028c00900a2 0x144372869b00de))) (q (q (w 0x405f84e500da 0x2d2028c0750012 0x52c7e6847b0032 0x23415382a507f2) (w 0x14429180550122 0x66004800100ea 0xd1c04780f502d1 0x2d43fe855308f6)) (q (w 0x1a6c45b86df04b2 0x1b6c7068055057a 0x6400480010a46 0x894272806e80a3) (w 0x14403682bd016a 0x640048001017e 0x3f8c173841c80a3 0x2d400a804f000a)))) (q (q (q (w 0x1442eb8525084e 0x1b7a002c06d0012 0x14195804b031a 0x1442eb85250032) (w 0x1442eb8a910012 0x9440578914800b 0x1f8c3c084f909ee 0x2fc272841d10be)) (q (w 0xe400280150002 0x5dc48f40198012 0x1400c84e11242 0x540048001017e) (w 0xbb4557806a800b 0x1e1c3ef83f303b2 0x1d7c3f6881b13f2 0x1a543868e450816))) (q (q (w 0x39fc0e987b70ea2 0x6616584ed0b26 0xe64a88cc30cb1 0x1f2c3ec874300b5) (w 0x22b4258802909ae 0x14bc2988b6b1876 0x1ec440481a116de 0x218c5df87e30fde)) (q (w 0x104131885f10b2 0x2fc2728adb06c6 0x1403680090002 0x405f84e50072) (w 0xa600a80050012 0x220200cc3130031 0xe64a8822f1986 0x1066978d7d07a5)))))))) (q (q (q (q (q (q (q (w 0x1f2c02d82cf07b1 0x367402081750ea6 0x14bc2988b9d0b16 0x13e45b78d7d00d2) (w 0x1fbc3d888090e56 0x217c42c88630fc6 0x19ac01c84e5139e 0x1394358806d0052)) (q (w 0x540048001017e 0x13941e44029800a 0xe60048001017e 0x184c35c84591bf1) (w 0x1b6c15283630c2a 0x28342a98469012e 0x1b9400080bf1716 0xe40078c328083))) (q (q (w 0x405f84e50082 0xa400280150012 0xa5c2088f22801f 0x24ba01cc5930c4a) (w 0x256405a8945006a 0x405f84e50072 0xba01ac0150012 0x13943f187530596)) (q (w 0x2564322897a805f 0x164c017885f139e 0x3ac703402f89ca 0x1cc42ab855b0272) (w 0x3c8c31283408073 0x405f84e518f6 0xfbc72740418012 0xcac025814d041a)))) (q (q (q (w 0x3c040e2825103ba 0xb444ac829700b2 0x178c28f80410596 0x13942c98035005e) (w 0x540028029001e 0xbe0048001017e 0x35c0ce80391a8d 0x20240ea87c9068a)) (q (w 0x16642cb88110f1a 0x31406980cb1256 0x218c4bb8ab11282 0x1aa45c3804110be) (w 0x18941b187f70622 0x267c16589cf1ec2 0x3c0178955113a 0x5400280290a02))) (q (q (w 0x160048001017e 0x1f3a004c6430175 0x68c5df400f828a 0xa61658e06802b) (w 0x7e00f80230435 0x8e0f7838305e9 0xe92017c4e51b9d 0x281436d8519098e)) (q (w 0xe652d8ba2806b 0x1e82020c75302a5 0x146158804f80fe 0x9a02ac7750571) (w 0xa4c0bf80ab02a2 0x1e5c1758339171a 0xb343d487a70f02 0x28cc043402786a6))))) (q (q (q (q (w 0x93403c801308d6 0x36d4306405984a6 0x1b60e98e5680d7 0x384c74d825308d1) (w 0x1d6168814480df 0x118a03ccd3904c9 0x50c60f400f801e 0xc341d681170186)) (q (w 0x14742108fcf19fa 0x265a03fc0f91a0e 0x12ac1b94081817e 0x3c0a042c5890a06) (w 0x68c04e408781de 0xd447d183c70902 0x23e3268600811b 0x246230845b06e9))) (q (q (w 0x2a033c067136d 0x12143414005800a 0x1674309400b879a 0x184a04ac2531cce) (w 0xd942fe409b83e2 0x68c21640a58bfe 0x2be0008080815b 0x4c2026c0990099)) (q (w 0xe6c424407d80fa 0x164305409984a6 0x144da40b58c1a 0x2ee00286988173) (w 0x1b7c74d83791411 0x200c49880fb000a 0x1b8c4da836314c2 0xe6415940bf800a)))) (q (q (q (w 0x48c04e879f06b2 0x13442c484cd0252 0x6843d388030f02 0xc74530885f0346) (w 0x251c1b186b7177e 0x154c2348403050e 0x26d417986c9114e 0x30600286c30dc6)) (q (w 0x217c3f1802d09ed 0x25b41ab86b709ca 0x26d40608e9b0187 0x2044be86c30dc6) (w 0x14ba060c0050002 0x2044c584eb07f6 0x1aa062c0050002 0x25c22240dd82de))) (q (q (w 0x25e31986e3140a 0x262c1fd800b0b59 0x320c0a685ef000a 0x202442f88110666) (w 0x14c405b80c510c6 0x1acc42c87b107f6 0x18540008f230102 0x2e0028097136a)) (q (w 0x3a6c037815f08d1 0x1bc165895a80df 0x18546418f230016 0x2e0028097136a) (w 0x1be00084e50101 0x25604a8af50025 0x26844fe86410cf6 0x4037800b0b26)))))) (q (q (q (q (q (w 0x2e244c540e1800a 0x1a0a071c00507f6 0x174c4be8d8509a2 0xfec062853101c6) (w 0x165c4d080e11316 0x2024037800b0b26 0x216443187ef0f62 0x17bc4da86b310be)) (q (w 0x185404b80010102 0x141998c83029a 0x25b47de89308017 0x136a037c005136a) (w 0x154c3798803000a 0x25c30a89b50dbe 0x4a2070c00506f2 0x4fc04387d9055a))) (q (q (w 0x18c1bd8cc50aae 0xf0c2c5859109ca 0x26844988357034a 0x202438588a712da) (w 0x217c43188650fc6 0x320c0a6866b0d66 0x20430a800b01c2 0x25c4da80050002)) (q (w 0x11b44a34063800a 0x25b430a80c11742 0xff2070c0050016 0x164c42c80e109ca) (w 0x18c4da89a10d66 0x185404b80010102 0x3c8a031c0050016 0x262c01b859309d6)))) (q (q (q (w 0xde00289b51342 0x3a420481630e69 0x68416d8c75197a 0x21643a9835d0fda) (w 0x13ac3798bbf10be 0xfec35983570b26 0x26d44b689a11316 0xdc1798107114e)) (q (w 0x25c30a800b00c6 0xde00280010102 0x25b449883fb1559 0x18c01b8005136a) (w 0x172201bc00b012e 0x179c33d859d0a76 0x431b800b006e 0x2bac06189b48017))) (q (q (w 0x1404b80010102 0x11a475e86de806f 0x31429c8a6880c7 0x18c00289b512da) (w 0x3ddc2e385d50412 0x2cb415181c100e2 0x183404b8001006e 0xde005860b08b2)) (q (w 0x3dda004c0090b8d 0x2bc420a863100ca 0x42b085d31942 0x399c41c860b012e) (w 0x1ada031c00b006e 0xd444da80c50a72 0x17542e78209152e 0x25c03180091bda))))) (q (q (q (q (w 0x2d4733860b08b2 0x1400580371072 0x3a6c2ae85ce8013 0x27f42348fc3012a) (w 0xdc41c8e670012 0x372004c00b0002 0x24c40d2815d06a2 0x14464846b136a)) (q (w 0x3f486880bd0752 0x4c2a684c908ea 0x145404585210356 0x1b7c1bc80010886) (w 0xde00285eb08d2 0x1b7c031c08b0751 0xc8c037406588d2 0x3e400289471262))) (q (q (w 0x20e4032844300df 0x25c33f85eb006e 0xde436c80090016 0xde00284690dbe) (w 0xc02032c37900dd 0x19428e406f897a 0x1b7c03186df012e 0xe3c037406388d2)) (q (w 0x18c318800b0c16 0xde23486df006e 0x183c34482710601 0x105c26184bf0bd6) (w 0x18e00280090016 0xb0a032c00b0c15 0x1947bb80710922 0x19601b800b0002)))) (q (q (q (w 0x65403284430bd5 0x1b7c01b80630026 0xde002800908d2 0x2e01b800b209d) (w 0x217c3c087e712d9 0x25c00280b915b6 0x2e01b800b186e 0xb640e581eb0e51)) (q (w 0x21c094813b046a 0x4fc2c885570fb2 0x2de41f580cf0192 0x331427b8093034a) (w 0xff4236893106f6 0x26842c988a709ca 0x202442f87e310b2 0x10ac4b68a6910c6))) (q (q (w 0x2642344037800a 0x42a031c00b1d36 0x26842c9895b0596 0x141b186b710be) (w 0x2fc01b80c080cb 0x26d403286c300c6 0x25c00080810cd6 0x2e002800b0012)) (q (w 0x14c201bc0051341 0x2cc6c287550f66 0x1622031ccbd09d6 0x1bcc0eb88030906) (w 0xd9c00a40658c5a 0x26d410e8946802b 0x21a037c005114e 0x217c2b3858906d2))))))) (q (q (q (q (q (q (w 0x29043f18ad11006 0x70c22840718fbe 0x24c4018804b0fda 0x229c2c48b790996) (w 0x15c0624031800a 0x298c3da856706d2 0xc440288030fde 0x17840388ff907d6)) (q (w 0x19400a89f512fa 0x26d44d0898b07f6 0x4040866b114e 0xc600286c9080a) (w 0x1941ef807116dd 0xfec01889f5002a 0x229c4da89a11316 0x24005840500de))) (q (q (w 0x1b240008081012e 0x600285ef0cd6 0x265e784350251 0x14a2005c0051261) (w 0x144c54015800a 0x15e002897c8063 0x256a032c005135d 0x144d4406f800a)) (q (w 0x22e00288a680e3 0xcc2049c005128d 0x145444095800a 0x2660029036812f) (w 0x2cba05ac0052119 0x1483a40b9800a 0x2fe0028b5a817b 0x1f72060c0051a75)))) (q (q (q (w 0x1401640c3800a 0x3160028d00805b 0x160200bc005002d 0x141fd40cf800a) (w 0xe6002803881bb 0x42f2002c0051b15 0x6c414440e186a6 0xeac1df80b104c2)) (q (w 0x1e5c38580b50672 0xa145cd886b10e6 0x18140378c9906a6 0x15a058cc33017a) (w 0x285a05ac0651d5e 0xdc0388c5718aa 0xc22071c2ff00ca 0x312a078c0f9064a))) (q (q (w 0x7fc2e681c91d72 0x3ee2a3808081eb 0x3c207ec53f0101 0x3d2081cf8f02aa) (w 0x2ba2025c04b0bb6 0x95402c40f581f2 0x3d619280f480b3 0x35a012c02505f1)) (q (w 0x139403040218042 0x35e3248fea80c3 0x291a084c5b50689 0x7c0e7410b8416) (w 0x1de2758076803f 0xf2089c64f053d 0x11c4040403d8ad2 0x45e23c8080822b))))) (q (q (q (q (w 0x20208dc5730101 0x15dc040411d88ee 0x4862a48080823f 0x202099c1410101) (w 0x414040413d8a96 0x4fe2a08080820b 0xd2040c5450101 0x15a403b40358dc6)) (q (w 0x44e2af811280ef 0x36637180d91409 0x4e429787cd05ad 0x50624481a10b0e) (w 0x50e038861700c9 0x882064c0c90049 0x1ed43db8dfd05b2 0x10241f581de828f))) (q (q (w 0x51c230852e8297 0x175404941478f6a 0x130402b8685186a 0x10f40cc80130ca2) (w 0x5363718a0510fa 0x140406e808b0109 0x200c3f680af09d6 0x21640d86231b4a)) (q (w 0x1bc0a3839f0c09 0x17840498019010a 0x53401b89f500ae 0x10f400984c10d0a) (w 0x140436d86d90dda 0x18842ca808b0c2a 0x2bc27286e30c46 0x3f2c4018d028033)))) (q (q (q (w 0x1bb430283a9028e 0xc406c86410db6 0x165404586150032 0x139437186230c42) (w 0x50c3718e99015e 0x4e200cc0710186 0xac04940858256 0x642061c0bd063a)) (q (w 0x3c20a3c1a30342 0x3c6a078cc5103c2 0xcfa0a6c06f017a 0xfdc297414f8f3a) (w 0x3d343fd8393072a 0x8120a9c4e50ea6 0x8ec11e8bf3028a 0x2c236833900ae))) (q (q (w 0xfa406087971012 0x21c427484e7197e 0xd4c631886d10d6 0xaec0dc83d10702) (w 0x19c00281530666 0x1884166808b00e2 0x1c42ca86230032 0x7340f6872c82a7)) (q (w 0x5320aac595047a 0x66c010809d06b6 0x188c310808b02aa 0x1e041c88f4d10e6) (w 0x1654373886d1a8a 0xdc002815300de 0x1c400c82cd00ce 0xd4c079886c8043)))))) (q (q (q (q (q (w 0x1bc19981cd11d6 0xccc07088ea81e7 0xbf2070c06f0722 0xc4c09381f301d6) (w 0xd6c69b8c03053a 0x2743c0878d0f2e 0x21b443587310eae 0x13a427181bf0336)) (q (w 0x8ec2f98f4d0daa 0x1bc1c880f301c2 0x188c31085950116 0x8aa079c5b700ce) (w 0x1f8c3c08d810b56 0x1b540cd886d013a 0x3602093c08b1e9a 0x1f8c3c084fd0b56))) (q (q (w 0x3d4049415381a6 0x55665f887f0016 0x24c61a8aed00ad 0x1654093415781ea) (w 0x17cc03386230c42 0x5760338381047a 0x282c55784b1032d 0x1d047a68829149e)) (q (w 0xc4271825b0ea6 0x57e03385950116 0x2c7188ab30fbd 0x5862ca84e502ae) (w 0x58e03385951e99 0x1f4c3a4807d090d 0x360419f805f0232 0x21ac3c08797104e)))) (q (q (q (w 0x49c36a81cd10da 0x5840b184e909ce 0x1654045815f0702 0x3cc03386230c42) (w 0x1e540aa407d82ba 0x5ec19f41278702 0x34fc07781970272 0x1e645278773155e)) (q (w 0xc427187530e82 0x1f432f8661024e 0x18842ca808b02ba 0x1f607980670c46) (w 0x3ce08f811b0025 0x64166807d0041 0x8f400b402180e2 0x1e5c27483390476))) (q (q (w 0x21b443587531a8a 0x1f65f6838106a6 0x5c07781cd1b01 0x145208fc08b0272) (w 0x116407d4015802a 0x49e19f8607024a 0x1c42ca800500f9 0x1f603385630aca)) (q (w 0x34c1ad80c3148d 0x8f409c81bf01de 0x576038808b0476 0xce4093835b02d9) (w 0x22c3cc882902ba 0x13a408f412780e2 0x165433087531a8a 0x7340df415d8f02))))) (q (q (q (q (w 0x1e0407781531b02 0x20ac3e9848682a7 0xce40e6879b000e 0x13a42ca835b1b02) (w 0x53c417400789ce 0x1f4c3a484870262 0x139c003805f0232 0x8ec3a9859509d2)) (q (w 0x1e040ae81530272 0x158c03e8381024e 0x842a985590aca 0x18842ca808b059a) (w 0x6403381430c46 0x36c58e400780e2 0x2bba010c00b019e 0x2044045822b039a))) (q (q (w 0x35bc01680570fc6 0x16ac0cd84fa80bf 0x15bc5cf801d013a 0x2c03ec0d1063e) (w 0x188c310805e824f 0x2f3c10986ce80bf 0x2740618c7e8263 0x29d40988661028e)) (q (w 0xc120a7c08b0d9e 0x3b8c1cd8207012a 0x29043bf807c82a7 0x3cc010873900fb) (w 0x21b40a7415d82a6 0x188c310805f0f52 0x50c00c806700e2 0x2c0ae80be80bf)))) (q (q (q (w 0x42ac079415d8116 0x2fc0afc07f01f2 0x188402f837902ba 0x640a180710c46) (w 0x1b3202fc0070c0a 0x21b46c48d3902da 0x3742718753100a 0x1654045805f0062)) (q (w 0x6403386230c42 0x5f436a405f80e2 0x37f42f880ab025e 0x1d4c3fd886d0a5e) (w 0x54408c874909ca 0x13e43a987fb1bfa 0x188c31085950116 0x37d427280670ab2))) (q (q (w 0x6402f84e50b2a 0x28ba02fc00700e2 0x2d1a055c55909ca 0x16545058487079e) (w 0x2d0a08cc1390f9a 0x1dac08c823f0362 0x20a405583890272 0x16543db881b0ea6)) (q (w 0x1451785630aca 0x22940338071006e 0x188c2ca875310da 0x17c01b800700e2) (w 0x2d0a08cc01900ce 0x4be04582031732 0x320aec5651ef5 0x209c0ae81ed028a))))))))) (q (q (q (q (q (q (q (q (w 0x4bc2b286d510d6 0x165405586230116 0x2d1a006c4e709d2 0x1db47118a0b0962) (w 0x1c404581ed028a 0x139c2748005006e 0x2e5c4138f7b00ce 0x158c36a886d10d6)) (q (w 0x1c0388623001a 0x19c02f8005006e 0x49a006c1190032 0x1c431186210116) (w 0x17c002803701e2 0x138c018801900ce 0x12c424340f18232 0x1db43e78e231416))) (q (q (w 0x7946288a9f028a 0x2e5c41380f10126 0x21b443587e30f02 0x2ac311808b114a) (w 0x1c02f8037000a 0x1c42ca801900ce 0x1bc08c84e709d2 0x9b4628400d801a)) (q (w 0x24c18781e103a6 0x3e47c78cfd061a 0x28c0c780ec8157 0x34439c886b021a) (w 0x2c0d2807d063e 0xe1c1c4838b0156 0xc40068379017e 0x1408c84e909c6)))) (q (q (q (w 0x1654045805f006e 0x6403386230c42 0x1174505400d80e2 0x2743b8813b047e) (w 0x1f8c4138aaf021e 0x158c366886d10d6 0x156469c405f8cbe 0x1f8c38f8803026a)) (q (w 0x2abc06983611482 0x4a4091809d0e92 0xe2c1c4805f028e 0x1a4c04582cf05a2) (w 0x4e202fc06700e2 0x1b3c3308bcf14ea 0x4d40ac87a680fb 0x1d140a780d306c2))) (q (q (w 0x19840a38559013a 0x1b44098807d006e 0x22943678bcf14ea 0x9470a40a38116) (w 0xb8c17282df01a6 0x28c43687e309f2 0x188402f82cf05a2 0x6403381430c46)) (q (w 0x34349800700e2 0x156435f86cc800f 0x1b8c6c3400d8d26 0xc406e91008033) (w 0x28e21083dc80bf 0x2ae02b8def0125 0x202078c105027d 0x45407e410d8266))))) (q (q (q (q (w 0x466099813e821f 0x5bc06a81170101 0x35609e81330b86 0xf9a093c593006d) (w 0x13ac69f84f901b6 0x4c608a8072825f 0x182a09ac60b071e 0x195c18a41318262)) (q (w 0x45e08b860a8277 0x4cc08b8ca70209 0xa441e7822c820b 0x18442fe84df0aca) (w 0x315c2cd9031168e 0x1c40338037000a 0x125431a4143800e 0x1c0388057005a))) (q (q (w 0x5661668604828b 0x31e2ea80c70125 0x22c2fe803b0bfd 0x263a01dc5ef000e) (w 0x5762c485550ab2 0x202025c3250095 0x238a040c115020a 0x3d40054161885e)) (q (w 0x596099834882c7 0x2f418e809711f9 0x134c0a34169861e 0x5b62c58589071a) (w 0x59e0b38a010045 0x28120b7c1470b21 0x5ce37186db04fa 0x2ee20b5c59702d5)))) (q (q (q (w 0x2a4c23483ed057e 0x1b8c50281730baa 0x192c042853482e7 0x22c01d80910212) (w 0x14ca01dc071000e 0xec0968b8d06fe 0xee0388dab0116 0x1ee03d864d0149)) (q (w 0xea042c37d1be5 0x153c6d5807b039a 0x1e5c3da88270b5e 0x1c4003808b101e) (w 0x20f41dd858e8077 0x1c062803b1006 0x1214297403b89aa 0x3844137867904d2))) (q (q (w 0x1ecc3db883d1036 0x2a7a03dc5930eaa 0x3bc094836d0816 0x64c03d862705de) (w 0x34f40428dab1442 0x1e9c40d87b313f2 0x13ac3db87550ea2 0xb34045803101ba)) (q (w 0x1ee01b859306a6 0x1d2042c12b1ca1 0x18e40984075859e 0x4262728cc48123) (w 0x4ae13482ef0ce9 0x1cbc094838301d1 0x1c406b8092825b 0x39e20bac0650263)))))) (q (q (q (q (q (w 0x12c049417787d6 0xbbc1f98f2882f7 0x4e609c812901de 0x2f418e817b0015) (w 0x3940b5417b863e 0x20c476a82d50d4e 0x138c04580bf00de 0xf1413383c082d7)) (q (w 0x15ac258852e82fb 0x60e2728aae82ff 0x16ca0c2c54f0139 0x203c52087b71682) (w 0x6260ea82a0830f 0x5d20c5c0bf0d9d 0x62c58d80571fb6 0x1c45a680310112))) (q (q (w 0x920bac06500ce 0x1b0469c87b70166 0x63601880dd09c6 0x5c01285651a71) (w 0x63405187a3014e 0xf7c1f581af0952 0x16bc0d4808f0ce6 0x17fc58d805711c6)) (q (w 0x24c41385fd08b2 0x20444208809164a 0x21b4435886f10e2 0x1c03280c502ea) (w 0x28e03380710112 0x6c415a88090319 0x29b46f2886b10e2 0x3746928ba701c6)))) (q (q (q (w 0x166c00380650062 0x50a053c071006e 0x34441481111a3e 0x2c0d28281063e) (w 0x35c098804908da 0x11345e781290e1e 0x1c20f808b0316 0x22458d8057006e)) (q (w 0x29c280806500e2 0x1c9a024c0670146 0x388c3ed80d306c2 0x1ee43b587cd01de) (w 0x19d40d48249015a 0x2ecc4f184df192a 0x209c42088e31672 0x21bc4388811172e))) (q (q (w 0x1404024886d10d6 0x22c58d841f014e 0x19c044800700ca 0x12603880a3006e) (w 0x4cc09f81e701e5 0x18ec048813d06de 0x28e3638aae8113 0xfcc02b80a114b9)) (q (w 0x8a4338866f0066 0x9c02283bf0756 0x1c3c1a98cbf18e6 0x4ec09486050132) (w 0x15642b286cb0112 0x195c32a808b01ba 0x9e032864f006e 0x1e0457682c700ad))))) (q (q (q (q (w 0x181465f81550016 0x19404580490112 0x2863688066808b 0x18ec048836f02c9) (w 0xc1f8803c814f 0xc42718e4d00ee 0x2bb401f8056807b 0xf42728e4d0016)) (q (w 0xe041c58605014e 0x2b6403780a106f2 0x193c01b86570caa 0x9c024806500ce) (w 0x34ba01fc0670092 0xffc01880dd19a2 0x2c26a85cf01ea 0x15c0168093012e))) (q (q (w 0x2f40bd831d063e 0x25a050c03700ca 0x5ac2e781e100da 0x138c2098c0907fe) (w 0x1e343b080370062 0x11404480b080db 0x11602485ef00ce 0x35ac58c8aed0135)) (q (w 0x15c00584590836 0x13945b88e310a5e 0xdc032806d008a 0x1163f180670092) (w 0x38c402b8aed0015 0x1814053803d16e2 0x2fc1c0838b070e 0x1f8c3da804506f2)))) (q (q (q (w 0x9c01f886d10d6 0x195432b80370142 0x19402480670c9e 0x1d4c1c4829a804f) (w 0x9a41e98141169e 0x162c27b838d1b0a 0x4241bd815d18ee 0x21bc045803100c2)) (q (w 0x2dc443888090fde 0x14bc6fe886d0fc6 0x13942ac886b0f6a 0x2c07a8098807f) (w 0x1812022c605197e 0x37402483810112 0x1b3c04bc0670ab2 0x19c366802700ce))) (q (q (w 0x32c42b409b804e 0x53459582e90672 0x1141668353171a 0x28404483ab0c0a) (w 0x1e042db80490bde 0x1c2c435879710da 0x37404b809b10e6 0x242022c0670ab2)) (q (w 0x1814005863b01aa 0xd441a9819d034a 0x1b415883bf078a 0x1c2c436806500ce) (w 0x284022809b10e6 0x1812036c0490b6e 0x1b41bc8381014e 0x2c2036c04900ce))))))) (q (q (q (q (q (q (w 0x19c302838102aa 0x1242f7806d0112 0x11404d886d0f02 0xb54576806e80db) (w 0x15c00580330126 0x13945b88e31007e 0x1242f7806700da 0x16dc01380650116)) (q (w 0x11404d886d0fc6 0x3dc03a8bf48067 0x20443f18a21198a 0x2f842048ed70226) (w 0x19c01880dd09c6 0x164c01380650116 0x47a01fc033006e 0x2a6c19c8d2b0522))) (q (q (w 0x210427384e91442 0x20443c08b970f2e 0x21b4435886f0ea6 0xe045f682cd06a6) (w 0x48408740458b26 0x12431c806a80db 0x1ac09e811880d7 0x1594022860500da)) (q (w 0x19c2a985590ac6 0xdc01380650092 0x22402440458066 0x11b4108805680d7) (w 0x20443e188411012 0x21b443788710016 0x2fb465f84330162 0x1ac30280990702)))) (q (q (q (w 0x19402485ef00ce 0xfc0198037004e 0xf3c459403f808a 0x28840d9817f02a2) (w 0x2a8427e852f1a56 0x1a443da88411536 0x2dc40887e3172e 0x21b4435886f001a)) (q (w 0xfc27286cd17ea 0x1242f78067008a 0xdc01380650116 0x2ce40c240278066) (w 0x35bc21180148067 0x33c0a980ff0026 0x54c079401580fe 0x25201fc01502be))) (q (q (w 0x36c1ff83070a32 0x37f2022cd151a5e 0x1263da84f900b6 0x1ae6b7863500ad) (w 0x1df45958cc5029d 0x1c343d3886b0fbe 0x1bc05e82cb0f6e 0x55203fc067017e)) (q (w 0x18141c081ad0efa 0x19c013807f002a 0x3742a980c500e2 0xb440ee85ae8113) (w 0x3b5c40787b7030e 0x2a452640918062 0x24c08380e90006 0x30c28c80450e6a))))) (q (q (q (q (w 0xffc32f83790246 0x34bc36686d1086a 0x1fb443581811a2a 0xc403f86a70122) (w 0xe2db8067004e 0x54a022c80f00d5 0xde401f406b82be 0x21ac64c86d10c0a)) (q (w 0x19c001807f008a 0x3140388027000e 0x275c41840038112 0x84067873701b6) (w 0x21b43c680288043 0x5c398807d01d6 0x138c273808b037e 0x5c40c5402989d2))) (q (q (w 0x16cc4068a3d13ae 0x35bc0168029039a 0x158c2b28021020e 0x13a434980670aa6) (w 0x1bc05f84e30062 0x2740e6819a8043 0x15c01684d10b66 0x1c2c0518b2b1ade)) (q (w 0x20443f187811012 0x1b44436887110e6 0x22c05f80bd0042 0x138c018869300ce) (w 0x6e465f81628043 0x1aa014c0670702 0x5408d80f3019a 0xc401080290c0a)))) (q (q (q (w 0x9c003800309c6 0x3a001c0c500e2 0x137c2fe8409036e 0x1fbc4138cc51a5e) (w 0x2cc436886b0fc6 0x17c06f8d2515aa 0x3e045803101ba 0x13e4039825f0191)) (q (w 0x5609e812109ee 0x19c037849d0315 0x3b40c38b368043 0x4dc00b873307d6) (w 0x3f2014c2cf05a2 0x11641b087e3002a 0x2294141877b10da 0x69416780290712))) (q (q (w 0x15942b18553063e 0xa61f8824e802b 0x1f7c3be8baf09f6 0x1edc3868739101a) (w 0x914014403f81a2 0x1f8c39d8781030e 0x5462b886d10d6 0x5604580d1007e)) (q (w 0x14841ff8acd00ad 0xa607c8d070a3a 0x20440818baf0125 0x154c08d8c5710da) (w 0xbcc00a800b0052 0x1c00785010042 0x1401b80c500e2 0x1dda007c0670006)))))) (q (q (q (q (q (w 0x8c0be81ed037e 0x2c2f281a51666 0x5603786930116 0x1ddc07581a102f9) (w 0x8c0f681bf0e62 0x41c05e88311daa 0x21cc3c6870b002a 0x1bc0c582fb10da)) (q (w 0x22c013866b017e 0x13a4271869300ce 0x740768608802b 0xc7c09180170e6a) (w 0x2044132401d81a2 0x22943bd886d06c2 0x8618f81a50712 0x762b185650039))) (q (q (w 0x9140888161049d 0x20443f1873b0f02 0x315c3d5886d10d6 0xc7c0688021003a) (w 0x1e200ec08b034a 0x21b443888111012 0x2c014855318ae 0x17c00a82f3003a)) (q (w 0x1a4c27384e309d2 0xdc0388007001e 0xe0338003000a 0x1d1c6fe837b00b5) (w 0x9d43da880909f2 0x21b443588710fc6 0x2fc03786d1196e 0x139403385590116)))) (q (q (q (w 0x10d432f803c801f 0x562ac8bcf0d9a 0x30243da8b71013d 0x54436886b0fc6) (w 0xc403b8d2f00c6 0x16dc726800b02ae 0x139403385590116 0x5a007c00f05e6)) (q (w 0xfac04381b7046e 0x52426f837b0b12 0x209c4048cc509ee 0x21c403080b70fc6) (w 0x2bfc006886d10d6 0xdc0028c59145e 0x13942ac80710116 0x9c003866b001e))) (q (q (w 0xc0338071018a 0x139452080488007 0x36404837a800b 0xd2453b813d01e1) (w 0x399c41c81351f46 0x182c08a8117020a 0x3e00180270c66 0x1b409f813d00e5)) (q (w 0x47409e810c802b 0xe74126801300e6 0x1a947d18349069a 0x4c09080808027) (w 0x6e2009c633020a 0x80c19b401d8056 0x1b2010c78d0ea6 0xb0412b40298aa6))))) (q (q (q (q (w 0x17547718bf10d12 0x182c3028b550372 0x18cc0078d6f0c1a 0x5201ec0270006) (w 0x18cc0828fa306d6 0x9841478054802b 0xce41df8bed0526 0x843cc87a910da)) (q (w 0x54302803906a6 0xa401e80370b26 0x154c06e85630aca 0x22c00180270cd6) (w 0xb2c05e80bf00ce 0x3684070401580de 0xb2c00a800f0c0a 0x9c001863300de))) (q (q (w 0x74302400f80ce 0x73470a40158026 0x13a43328799002e 0x41646318b8d09ce) (w 0xdc13980fb024a 0xb340338381002a 0x15c009860506a6 0x5c4088602803b)) (q (w 0x139c27486650f32 0x49482c8c63171a 0xdc139859301f6 0x7418e80930056) (w 0x14742908057005a 0x158c2b280f91a0e 0x2c166855301ba 0x4c3028381197e)))) (q (q (q (w 0x19c0138003001e 0xba4274830a802f 0x1e5c38580a31656 0x21cc3f187810ea6) (w 0x1b442c9886d10d6 0xe042f78015006e 0x18141a982cd00ce 0x6242d640158026)) (q (w 0xb42688d390b62 0x2044404846d00ae 0x164c43688710182 0x24c01580370da2) (w 0x2c00b8015063a 0x18141c082cd197e 0x22c033800f0026 0x17bc013866b0d62))) (q (q (w 0x369c297400f8006 0x1564272886b0f6a 0x18cc033806f1de2 0x4e00780270006) (w 0xfac55283d90009 0x1652084e509ee 0x51c2c981d51445 0x354c2c584d103fa)) (q (w 0x27e4401856d086a 0x1f7c3f28a41147a 0x56272855916e2 0x165208d7d0009) (w 0x1f7c02183b70119 0xee40ad805d0212 0x354c2c585890012 0x1b4400287a71006)))))))) (q (q (q (q (w 0x13942ac856d086a 0x3400240098666 0xccc004886b10e2 0x49c3db40058ab2) (w 0x2954166802b10d6 0x5400286050372 0x19c04585ef0cd6 0xc007801309ca)) (q (w 0xdec09b4003804e 0x11643a74005811e 0xffc4f381db0c4e 0x200c5fd84370b22) (w 0x1f9452087e30f8a 0xb45b884d508e6 0x403280af00ae 0x3637186408013))) (q (q (w 0x3e0ea835f1221 0x1f7c04281830149 0x30438687991052 0x4e16684e50116) (w 0x24a00acc7d062d 0x7840f185c90bb6 0x1c30682330376 0x942cc85af0c2a)) (q (w 0x203c03782cb001e 0x143200bc1dd0efe 0x20241bd838d01d2 0x86c3ae876515a2) (w 0x134023803101ba 0x7e438887310f72 0xbcc0258093056e 0x15c0ee83eb002e)))) (q (w 0x2dc46be84f70016 0x1dfc0c181091c62 0x2bc272808b1482 0x1200bc0650b6e) (w 0x1c03880b902ee 0x1940188b6d071a 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,17114734827),(1,2081021),(2,911230263241657085041109065799),(3,1917037),(4,9408897950511319695400),(5,1245208),(6,1148557009375387835),(7,20669980717),(8,1333096279248805926),(9,64681590119526467153649723),(10,51510140695130279204557252237961084958),(11,1878141248454058040),(12,1148557009375158455),(13,409858355772031001),(15,7870307809692352225666812438872088),(17,11437445227251558137903),(18,310772565826306066),(23,1878059875398541362),(24,1753174),(25,1747592375670374404),(26,9408979020804250853545),(27,1884262),(29,579390094008359840435338174521),(32,17780412352524641137382975011207659524),(35,145140366901257),(37,8855477597407708258457),(38,140203236450487),(39,38084041293694983679098910),(40,311995044932295776713440632862),(41,2804229382568962916361),(43,1638472),(44,1058457525413044379),(49,12618014350863969738771),(50,1966192),(52,188022595969046),(55,1490998),(56,1917034),(58,218257487716356),(61,8486466106355165388856),(65,77380661380308376802107567),(67,277323052425806766473933455364),(69,5),(73,1376296),(78,1747438439814627332),(85,7379454293049117966386),(86,4169315483214024024068),(87,2089050),(90,1657456617690349616),(93,252),(94,1491001),(98,1917027),(99,72846377854910650554925111),(108,1148557009375387831),(110,1753183),(115,53171411936823465561650680749334167556),(119,1769956437951479812),(123,1783467236833591300),(128,127558852591655),(132,22817759309),(133,1878046128617226290),(148,213860246470686),(149,7870486084241975203505903931457540),(150,117570913933341456739786770),(151,56831393336777907750727194317062627415),(156,7220817624481590921209322726981636),(162,15705112663),(164,13355929156956256428111),(165,56631157776451),(172,1523763),(179,4169428062209994801199),(180,140200282734649),(182,106389641513636421572067332),(183,106388423956461716366524420),(185,77078356138428423193673897),(188,122609909481630),(193,22817759261),(218,1540282755446136857),(221,126034132481866612198375459),(238,37935634415634),(291,23576045938027306682605586),(308,34155032438489284604035076),(315,812112847091835652280317968417),(341,3991987215282628121533946897725072046939062276),(354,7464206541841031285746222537867268),(375,1747458785141817348),(400,229255422992412),(407,3025518247261363142664),(438,1765473183786131486),(445,23623065631),(454,193521630535759),(469,175926021652509),(493,77380661380308376802107560),(564,140202699579566),(566,968384433085554841),(569,7583899693),(588,187473981136964),(691,1540287703517159503),(720,62128514474009),(770,1523770),(842,237501088940082),(886,17181958303),(902,227055728476210),(905,3252489),(936,233103042428978),(948,3186987),(959,3416373),(963,3547445),(987,229254751731762),(1008,6308945945),(1031,3416421),(1045,3481963),(1086,140204713058494),(1093,1441184869865873447),(1276,3481957),(1282,140204713058526),(1296,195720653889581),(1311,2924853),(1312,3416405),(1315,369328158551719956),(1317,2924885),(1355,1148521271623344282),(1393,11437733460926311882802),(1407,59380540784713),(1414,12618036868861838114889),(1428,1441182670104338464),(1461,193520154107984),(1462,1585329197349003337),(1464,22817759305),(1555,1607818056078606372),(1562,53881573285929),(1650,1085494517279744158),(1685,202317723713613),(1687,188022797295686),(1717,127008023060646),(1726,2785299),(1801,1148521271623344298),(1826,53881573244978),(1846,911217564834510596294926811183),(1869,140202632241335),(1898,170428463505446),(1899,6308945949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2188906 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x784095812d1da9 0x142f785cf002a 0x34bc26980e507fe 0x3740da8b6b00d2) (w 0x16dc04586c90062 0x194057838d06f6 0xca002c06f0596 0x39b4094870d101a)) (q (w 0x22c0038071018a 0x2b8a00ec2cb09ca 0x15c0948d6b0706 0x5469582c50256) (w 0x2bc364801d0bde 0x5616585b70116 0x30d426a847304ed 0x54002401d87e2))) (q (q (w 0x194057838d06f6 0xd84523400580de 0xb2c002801581a6 0x1605784e500de) (w 0x222c388835f01dd 0x7c10a80470252 0x12c04981d30436 0x15c00584d3015a)) (q (w 0x2db43f08b6b0b16 0xdec045803101ba 0x37476b8065071a 0x20f4002804d0062) (w 0x1e2c3d387ed1006 0x1605780170ebe 0x29045b88ce500ad 0x31c0804017815e)))) (q (q (q (w 0xb2c0bc84c705ea 0xd4c055401f80de 0x11a430281730106 0x1bc165801f001a) (w 0x1bb40038a0509ca 0x21f41bc80c50dc6 0xc057800100e2 0xc41ed8144801b)) (q (w 0x132c006804d006a 0x5c3c588030b12 0x21f450286ed0aa6 0xc00286e30002) (w 0x15c004803a800b 0xd406e804b00ca 0x24c302804d0016 0x5a405e831d063e))) (q (q (w 0x2bc27285b7000a 0x90c0dd40058006 0x940ee876903da 0x35f427b835305de) (w 0xbc08583211442 0x164c045880f1482 0x1394165801502ce 0x288451f800e8013)) (q (w 0x4e45258108801b 0xe34094800d013a 0x54004880306f6 0x1bc05e82cb02ce) (w 0x2601b84e50116 0x2a5c70980590c15 0xba41a883530c0a 0xfac03a8615000e))))) (q (q (q (q (w 0x13dc07b832103ba 0x28840c181091afa 0x22c4078a410efe 0x194004803709ca) (w 0x3600180af000a 0xc940f080110125 0xe7c183830d04d2 0x181400580db09a6)) (q (w 0x1f8476b806916d6 0x22c01880dd00f6 0x46057838d06f6 0x134c02780e702d9) (w 0x154c2348589050e 0x1b2416686051d36 0x2bc1c682f30116 0x2ca40e98052802f))) (q (q (w 0x34400d85a1065e 0x309a00dc4e5034a 0x7e51081d506be 0x189c1f984990211) (w 0x24c0e9821a8043 0xb1405a804708da 0x3bc005871306da 0x9a400f801b01ee)) (q (w 0xdc010808b002e 0x194057838d06f6 0xf1c1668050802f 0x68c1d58361002a) (w 0xdec1c68011002e 0x1e9c3f68803107a 0x1394364800d0ebe 0x14032800905e6)))) (q (q (q (w 0x1eda006c003015e 0x139452084f905be 0x2bc00280370b26 0xaaa008c003001a) (w 0x1f944fc8a2100c6 0x162c02b819d025e 0x374586814b1dae 0x164c272808b0062)) (q (w 0xe341bd80370042 0x135400e8590802f 0x206c00b846d00ae 0x443e087ed1006) (w 0xc7418f80930016 0x24010800d061e 0xc05784e500ca 0x2600280370b26))) (q (q (w 0xdc03782cb005d 0x640ac802e8017 0x1401b80af0016 0xc004800100e2) (w 0x3c043816e8017 0x20ac3c383f30292 0x1d4434a80151c8a 0x22c03782cb0046)) (q (w 0xdc2728aff0b26 0x4c14c8040801b 0x181412382cd06a6 0x1f842b3806300d2) (w 0x36401880dd0032 0x164c272808b05e6 0x1c40038005006e 0xdec3f680090002)))))) (q (w 0xc057800b1006 0x3c05e800c801f 0x1c4005878b1006 0x243358001000e) (w 0x2ec00180af000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h32 h42 h44 h46 h48 h50 h52 h58 h59 h61 h64 h114 h119 h122 h123 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2188906 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z935,Z1749,Z2723⟩,⟨⟨(R u71 Z301 71),Z3903,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),Z1905,Z2903⟩,⟨⟨Z521,Z3996,Z521,Z521⟩,Z1356,Z2170,Z3328⟩,⟨⟨(R u7 Z703 7),Z4112,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1538 32),(R Z2430 u112 112),Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3791,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z983,Z1786,(R u50 Z2759 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3930,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R u122 Z3092 122)⟩,⟨⟨Z578,Z4017,Z578,Z578⟩,(R u26 Z1389 26),Z2258,Z3382⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4155 u60 60),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1575,(R u57 Z2505 57),Z3611⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,(R Z1027 u5 5),Z1832,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z405 65),Z3946,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u71 Z1993 71),(R u122 Z3197 122)⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,Z1457,(R (R Z2325 u105 105) u125 125),Z3439⟩,⟨(R u65 Z830 65),(R (R u32 Z1610 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3877,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1060 6),Z1869,Z2821⟩,⟨⟨Z481,(R Z3973 u60 60),Z481,Z481⟩,(R u26 Z1274 26),(R Z2062 u112 112),Z3291⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 (R u26 Z1493 26) 32),(R u48 Z2389 48),Z3510⟩,⟨Z898,Z1694,Z2692,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z1760,Z2736⟩,⟨⟨(R u71 Z309 71),Z3909,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),(R u6 Z1918 6),(R Z2908 u119 119)⟩,⟨⟨Z528,Z4004,Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨(R u71 Z717 71),Z4128,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z999,Z1798,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z370 1),(R Z3934 u60 60),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1158 u119 119),(R u7 Z1962 7),Z3096⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,Z1411,(R (R Z2275 u106 106) u112 112),Z3388⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4159 u60 60),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1581 u96 96),(R u50 Z2551 50),Z3616⟩⟩,⟨⟨⟨Z164,Z3837,Z164,Z164⟩,Z1035,Z1839,Z2808⟩,⟨⟨(R u42 Z425 42),Z3952,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1215 u96 96),(R Z2005 u119 119),Z3211⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2363,Z3446⟩,⟨(R u50 Z849 50),Z1640,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3660⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3881,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),Z1880,Z2832⟩,⟨⟨Z495,Z3977,Z495,Z495⟩,(R (R u26 Z1291 26) u58 58),(R u57 (R u42 Z2074 42) 57),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u70 Z676 70),Z4085,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1499 26),Z2394,Z3517⟩,⟨Z907,(R u50 Z1699 50),(R Z2696 u114 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1773,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3915,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),(R u70 Z1935 70),(R u57 Z2927 57)⟩,⟨⟨(R Z553 u44 44),Z4008,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 (R u26 Z1376 26) 32),Z2203,Z3352⟩,⟨⟨(R u71 Z726 71),Z4134,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1003,(R (R Z1820 u44 44) u52 52),Z2777⟩,⟨⟨(R u1 Z379 1),Z3938,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1172 32),(R u7 Z1971 7),Z3158⟩,⟨⟨(R Z602 u5 5),(R Z4029 u60 60),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1427 u90 90) u96 96),(R (R Z2299 u46 46) u61 61),Z3424⟩,⟨⟨(R u1 Z804 1),Z4163,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1585 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨Z190,Z3854,Z190,Z190⟩,Z1043,Z1848,Z2812⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3960,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u57 (R u26 Z1226 26) 57),(R u48 Z2022 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4067,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R (R Z2381 u106 106) u112 112),Z3477⟩,⟨(R u50 Z858 50),(R u1 Z1655 1),Z2678,Z3666⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1886,Z2869⟩,⟨⟨Z503,Z3981,Z503,Z503⟩,(R (R u26 Z1295 26) u58 58),(R u57 Z2081 57),Z3317⟩,⟨⟨Z686,Z4089,Z686,Z686⟩,(R (R Z1528 u90 90) u96 96),Z2401,Z3524⟩,⟨Z919,(R u50 (R u42 Z1707 42) 50),Z2703,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z976 u52 52),Z1778,Z2755⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3921,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,(R u32 Z1381 32),(R (R Z2220 u105 105) u123 123),Z3375⟩,⟨⟨(R u71 Z732 71),Z4138,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1560,(R u57 (R u50 Z2497 50) 57),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1013,Z1828,Z2787⟩,⟨⟨(R u1 Z386 1),Z3942,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1186,(R u7 Z1977 7),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,(R Z1450 u61 61),Z2306,Z3433⟩,⟨⟨(R u1 Z811 1),Z4167,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1595 32),Z2613,Z3644⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3873,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),Z1852,Z2817⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3968,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u57 Z1234 57),Z2043,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4073,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u26 Z1486 26),(R u48 Z2385 48),Z3501⟩,⟨(R Z892 u90 90),(R u65 Z1673 65),Z2682,Z3689⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3898,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1895,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z510,Z3987,Z510,Z510⟩,(R Z1346 u59 59),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3321⟩,⟨⟨(R u7 Z695 7),Z4108,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2422,Z3547⟩,⟨Z928,(R (R Z1743 u106 106) u114 114),Z2713,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,Z937,Z1751,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3904,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u6 Z1909 6),Z2905⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,Z1365,(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨(R u7 Z704 7),Z4123,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1539 32),(R Z2432 u112 112),Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z991,Z1789,(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3931,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R u122 Z3093 122)⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,(R u32 Z1392 32),Z2259,Z3384⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4156,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1576,(R u57 Z2506 57),Z3613⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,(R Z1028 u5 5),Z1833,(R Z2801 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3949,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1210 u96 96),(R u71 Z1997 71),Z3198⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,Z1462,(R Z2326 u125 125),Z3441⟩,⟨(R (R Z840 u89 89) u113 113),(R (R u32 Z1611 32) u64 64),(R Z2620 u59 59),Z3654⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3878,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1063 6),(R Z1874 u5 5),Z2823⟩,⟨⟨Z484,(R Z3974 u60 60),Z484,Z484⟩,(R u26 Z1275 26),(R u57 (R u42 Z2067 42) 57),Z3292⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u26 Z1494 26) 32),(R u48 Z2390 48),Z3512⟩,⟨Z900,(R u42 Z1695 42),Z2693,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,Z1763,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R Z2909 u119 119)⟩,⟨⟨Z530,Z4005,Z530,Z530⟩,(R Z1373 u123 123),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨⟨(R u71 Z720 71),(R Z4129 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1000,Z1799,Z2768⟩,⟨⟨(R u1 Z373 1),Z3935,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u7 Z1965 7),Z3097⟩,⟨⟨Z596,Z4026,Z596,Z596⟩,Z1421,Z2276,Z3390⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4160,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1582 u96 96),(R u50 Z2560 50),Z3617⟩⟩,⟨⟨⟨Z187,Z3839,Z187,Z187⟩,Z1037,Z1841,Z2809⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3955,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u57 (R u26 Z1220 26) 57),Z2011,Z3231⟩,⟨⟨(R Z627 u69 69),Z4047,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2365,Z3452⟩,⟨(R u50 Z852 50),(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),Z3661⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3882,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),Z1881,Z2859⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,(R (R u26 Z1292 26) u58 58),(R u57 Z2076 57),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u70 Z677 70),Z4086,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1500 26),Z2396,Z3519⟩,⟨Z911,(R u50 (R u42 Z1701 42) 50),(R Z2697 u114 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,Z1774,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R u57 Z2928 57)⟩,⟨⟨Z562,(R Z4009 u60 60),Z562,Z562⟩,(R u26 Z1377 26),Z2214,Z3353⟩,⟨⟨(R u71 Z727 71),Z4135,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,(R u57 (R u50 Z2490 50) 57),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,(R (R Z1823 u44 44) u52 52),Z2781⟩,⟨⟨(R u1 Z382 1),Z3939,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1174 32),(R u7 Z1973 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z604 u5 5),Z4030,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1428,(R (R Z2300 u46 46) u61 61),Z3425⟩,⟨⟨(R u1 Z806 1),Z4164,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),(R (R u50 Z2566 50) u58 58),Z3623⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3861,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,Z1849,Z2813⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3961,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u57 Z1229 57),(R u48 Z2025 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4068,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 (R u26 Z1482 26) 32),Z2382,Z3479⟩,⟨(R u50 (R u26 Z860 26) 50),(R u1 Z1659 1),Z2679,Z3670⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1889,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z504,Z3982,Z504,Z504⟩,Z1322,(R u57 Z2083 57),Z3318⟩,⟨⟨(R u7 Z688 7),Z4103,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1529 u90 90) u96 96),Z2419,Z3540⟩,⟨Z921,(R u50 (R u42 Z1710 42) 50),Z2704,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z977 u52 52),Z1780,Z2756⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3922,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1132,(R u70 Z1946 70),(R u122 Z3089 122)⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,Z1383,(R Z2221 u123 123),Z3376⟩,⟨⟨Z735,Z4139,Z735,Z735⟩,Z1571,(R u57 Z2499 57),Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,Z1829,Z2788⟩,⟨⟨Z391,Z3943,Z391,Z391⟩,Z1190,(R u7 Z1978 7),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z610,Z4036,Z610,Z610⟩,(R Z1451 u61 61),Z2311,Z3434⟩,⟨Z814,(R u32 Z1604 32),(R (R Z2615 u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3874,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1055 u69 69),Z1860,Z2818⟩,⟨⟨Z474,Z3970,Z474,Z474⟩,(R u57 Z1235 57),Z2049,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z4074 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1487 26),(R u48 Z2386 48),Z3505⟩,⟨(R (R Z895 u90 90) u114 114),(R u65 Z1679 65),Z2683,Z3690⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3900,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2896⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R Z1347 u59 59),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3323⟩,⟨⟨(R u7 Z697 7),Z4109,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1535 32),Z2424,Z3550⟩,⟨Z929,(R (R Z1744 u106 106) u114 114),Z2716,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,Z939,Z1752,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3905,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R u6 Z1912 6),(R Z2906 u119 119)⟩,⟨⟨Z526,Z3998,Z526,Z526⟩,(R (R Z1370 u89 89) u123 123),(R Z2192 u44 44),Z3333⟩,⟨⟨(R u7 Z706 7),Z4126,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1540 32),(R Z2433 u112 112),Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z992,Z1794,(R u50 Z2764 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3932,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),Z1952,(R u122 Z3094 122)⟩,⟨⟨Z580,Z4020,Z580,Z580⟩,Z1409,Z2269,Z3385⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4157,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1578,(R u50 Z2547 50),Z3614⟩⟩,⟨⟨⟨Z162,Z3833,Z162,Z162⟩,Z1032,Z1835,(R Z2805 u114 114)⟩,⟨⟨Z421,Z3950,Z421,Z421⟩,(R Z1213 u96 96),(R u71 Z1999 71),(R u122 Z3203 122)⟩,⟨⟨Z619,Z4044,Z619,Z619⟩,Z1468,(R (R Z2327 u105 105) u125 125),Z3443⟩,⟨Z845,(R (R u32 Z1612 32) u64 64),Z2630,Z3656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3879,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R Z1875 u5 5),Z2824⟩,⟨⟨Z490,Z3975,Z490,Z490⟩,(R u26 Z1277 26),(R u57 (R u42 Z2070 42) 57),Z3295⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),(R u48 Z2392 48),Z3514⟩,⟨Z902,(R u50 Z1696 50),(R Z2694 u114 114),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,Z1768,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u6 Z1924 6),(R Z2910 u119 119)⟩,⟨⟨(R Z550 u44 44),Z4006,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R Z2196 u59 59),Z3341⟩,⟨⟨(R u71 Z721 71),Z4130,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3808,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1001,Z1800,(R u50 Z2770 50)⟩,⟨⟨(R u1 Z376 1),Z3936,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1165 32),(R u7 Z1967 7),Z3098⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,(R (R Z1423 u90 90) u96 96),Z2287,Z3403⟩,⟨⟨(R u1 Z795 1),Z4161,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1583 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3618⟩⟩,⟨⟨⟨Z188,Z3840,Z188,Z188⟩,Z1039,Z1846,Z2810⟩,⟨⟨(R u26 Z433 26),Z3956,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 (R u26 Z1223 26) 57),(R u48 Z2016 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z633,Z4063,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2376 u106 106) u112 112),Z3454⟩,⟨(R u50 (R u26 Z854 26) 50),(R u1 Z1647 1),(R (R Z2645 u119 119) u123 123),Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1883,Z2862⟩,⟨⟨Z500,Z3979,Z500,Z500⟩,(R (R u26 Z1293 26) u58 58),(R u57 Z2078 57),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u70 Z679 70),(R Z4087 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2398,Z3521⟩,⟨Z913,(R u42 Z1704 42),(R Z2699 u114 114),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z973 u52 52),Z1775,Z2753⟩,⟨⟨Z315,Z3919,Z315,Z315⟩,(R u7 Z1127 7),(R u70 Z1940 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z563,(R Z4010 u60 60),Z563,Z563⟩,(R u26 Z1378 26),(R (R Z2217 u105 105) u123 123),Z3372⟩,⟨⟨(R u71 Z729 71),Z4136,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,(R u57 (R u50 Z2493 50) 57),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,(R (R Z1824 u44 44) u52 52),Z2782⟩,⟨⟨(R u1 Z383 1),Z3940,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1178 32),(R u7 Z1974 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z606 u5 5),Z4031,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1430,(R Z2302 u61 61),Z3427⟩,⟨⟨(R u1 Z808 1),(R Z4165 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1590 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3625⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3866,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,Z1850,Z2814⟩,⟨⟨Z448,Z3962,Z448,Z448⟩,(R u57 Z1231 57),(R u48 Z2028 48),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z647 6),Z4071,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1483 32),(R u48 Z2383 48),Z3486⟩,⟨(R u50 (R u26 Z863 26) 50),Z1661,Z2680,Z3674⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3896,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),Z1890,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z506,Z3985,Z506,Z506⟩,(R Z1344 u59 59),(R u42 Z2126 42),Z3319⟩,⟨⟨(R u7 Z691 7),Z4104,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1530 u90 90) u96 96),Z2420,Z3545⟩,⟨Z925,Z1720,Z2706,Z3724⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z978,Z1783,Z2757⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3927,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R u70 Z1947 70),(R u122 Z3090 122)⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,(R u32 (R u26 Z1386 26) 32),(R (R Z2222 u105 105) u123 123),Z3378⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,Z1572,(R u57 Z2502 57),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,Z1830,Z2793⟩,⟨⟨(R u65 Z396 65),Z3944,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,(R u71 Z1988 71),(R u122 Z3195 122)⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,(R Z1453 u61 61),Z2317,Z3436⟩,⟨(R u65 Z821 65),(R u32 Z1608 32),(R (R Z2616 u52 52) u59 59),Z3651⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3875,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1056 u69 69),Z1864,Z2819⟩,⟨⟨Z478,Z3971,Z478,Z478⟩,(R u26 Z1271 26),(R Z2059 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4075,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1488 26),(R u48 Z2387 48),Z3508⟩,⟨(R (R Z896 u90 90) u114 114),(R (R Z1687 u105 105) u113 113),Z2690,Z3696⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3901,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R Z1901 u69 69),Z2899⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R Z1348 u59 59),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3325⟩,⟨⟨(R u7 Z700 7),(R Z4110 u60 60),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1536 32),Z2425,Z3563⟩,⟨Z931,(R (R Z1745 u106 106) u114 114),(R Z2721 u61 61),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z942,Z1754,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u6 Z1915 6),(R Z2907 u119 119)⟩,⟨⟨Z527,Z4003,Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨⟨(R u71 Z714 71),Z4127,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1541 32),(R u48 Z2444 48),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,Z1795,(R u50 Z2765 50)⟩,⟨⟨Z368,(R Z3933 u60 60),Z368,Z368⟩,(R u71 Z1153 71),Z1958,Z3095⟩,⟨⟨Z583,Z4022,Z583,Z583⟩,Z1410,(R (R Z2270 u106 106) u112 112),Z3386⟩,⟨⟨Z766,Z4158,Z766,Z766⟩,Z1579,(R u50 Z2548 50),Z3615⟩⟩,⟨⟨⟨Z163,Z3835,Z163,Z163⟩,Z1034,Z1837,Z2807⟩,⟨⟨(R u26 Z424 26),Z3951,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1214 u96 96),(R u71 Z2002 71),(R Z3208 u125 125)⟩,⟨⟨Z622,(R Z4045 u60 60),Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3445⟩,⟨(R u26 Z847 26),(R (R u32 Z1613 32) u64 64),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3880,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),(R Z1876 u5 5),Z2829⟩,⟨⟨Z493,Z3976,Z493,Z493⟩,(R u26 Z1286 26),(R u57 (R u42 Z2072 42) 57),Z3301⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1497 32),Z2393,Z3515⟩,⟨Z905,(R u42 Z1698 42),(R Z2695 u114 114),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1769,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R Z1926 u46 46),(R u57 Z2926 57)⟩,⟨⟨(R Z551 u44 44),Z4007,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1375,Z2201,Z3351⟩,⟨⟨(R u71 Z723 71),Z4131,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3577⟩⟩,⟨⟨⟨Z88,Z3809,Z88,Z88⟩,Z1002,Z1812,(R u50 Z2771 50)⟩,⟨⟨(R u1 Z377 1),Z3937,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1168 32),(R u7 Z1968 7),(R Z3103 u123 123)⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2297 u46 46) u61 61),Z3422⟩,⟨⟨(R u1 Z798 1),(R Z4162 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1584 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨Z189,Z3841,Z189,Z189⟩,Z1041,Z1847,Z2811⟩,⟨⟨(R u42 Z434 42),Z3959,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 (R u26 Z1225 26) 57),(R u48 Z2019 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4065,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2378 u106 106) u112 112),Z3456⟩,⟨(R u26 Z856 26),(R u1 Z1653 1),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1884,Z2863⟩,⟨⟨Z501,Z3980,Z501,Z501⟩,(R (R u26 Z1294 26) u58 58),(R u57 Z2080 57),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z682,Z4088,Z682,Z682⟩,Z1517,Z2399,Z3522⟩,⟨Z916,(R u50 Z1705 50),Z2700,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z975 u52 52),Z1777,(R u50 Z2754 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3920,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z569,Z4011,Z569,Z569⟩,(R u32 Z1380 32),(R (R Z2219 u105 105) u123 123),Z3373⟩,⟨⟨(R u71 Z730 71),(R Z4137 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1553,(R u57 (R u50 Z2496 50) 57),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1008,(R (R Z1825 u44 44) u52 52),Z2783⟩,⟨⟨(R u1 Z385 1),Z3941,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1181 32),(R u7 Z1976 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z607,Z4033,Z607,Z607⟩,Z1449,Z2304,Z3432⟩,⟨⟨(R u1 Z809 1),(R Z4166 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1593 32),Z2594,Z3629⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),Z1851,Z2815⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3967,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u57 Z1232 57),Z2034,Z3247⟩,⟨⟨(R u6 Z650 6),Z4072,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3500⟩,⟨Z872,(R u65 Z1670 65),Z2681,Z3675⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3897,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1892,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z507,Z3986,Z507,Z507⟩,(R Z1345 u59 59),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3320⟩,⟨⟨(R u7 Z694 7),Z4107,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1533 u90 90) u96 96),Z2421,Z3546⟩,⟨Z926,(R Z1742 u114 114),Z2712,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3789,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z981,Z1784,(R u50 Z2758 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3928,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1949 70),(R u122 Z3091 122)⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,(R u32 (R u26 Z1387 26) 32),Z2257,Z3380⟩,⟨⟨(R u32 Z745 32),Z4154,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1573,(R u57 Z2503 57),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1831,Z2794⟩,⟨⟨(R u65 Z399 65),Z3945,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u71 Z1991 71),(R u122 Z3196 122)⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,(R Z1454 u61 61),(R (R Z2323 u105 105) u125 125),Z3437⟩,⟨(R u65 Z824 65),(R (R u32 Z1609 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3876,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,Z1866,Z2820⟩,⟨⟨Z480,Z3972,Z480,Z480⟩,(R u26 Z1272 26),(R Z2061 u112 112),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4076,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u26 Z1492 26) 32),(R u48 Z2388 48),Z3509⟩,⟨(R (R Z897 u90 90) u114 114),Z1693,Z2691,Z3707⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3902,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R Z1904 u69 69),Z2902⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,Z1354,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3327⟩,⟨⟨(R u7 Z701 7),Z4111,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1537 32),Z2427,Z3564⟩,⟨Z933,Z1746,(R Z2722 u61 61),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
