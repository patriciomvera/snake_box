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
private def s2188906 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 679987)) (node (node (lf 1433735) (lf 131952670539816) (lf 1433735) (lf 1433735)) (lf 7583703081) (lf 680003) (lf 3162383)) (node (lf 31337759301653) (lf 105015911211163) (lf 69825364451415) (lf 3391811)) (node (lf 14966841503) (lf 5033746499) (lf 15906726091) (lf 3457393))) (node (node (node (lf 172037) (lf 16912449543) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 981897982156300482) (lf 25502392428)) (node (node (lf 1543675923) (lf 119859250413626) (lf 1543675923) (lf 1543675923)) (lf 3825623077) (lf 1540278906820018198) (lf 3162395)) (node (lf 50031738724379) (lf 499757) (lf 23623090208) (lf 3342673)) (node (lf 87650737709102135901454371) (lf 598085) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 1122313) (lf 14630920282) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 15906480325) (lf 17114587327)) (node (node (lf 1946329107) (lf 126458199326806) (lf 1946329107) (lf 1946329107)) (lf 11437260579116744491030) (lf 1794139) (lf 3162411)) (node (lf 1286173) (lf 4228309039) (lf 195719646969892) (lf 3490139)) (node (lf 94569275629700) (lf 113812943986883) (lf 16175161575) (lf 10200743941))) (node (node (node (lf 1286277) (lf 109961363914776) (lf 1286277) (lf 1286277)) (lf 11142112670088899674150) (lf 14966972615) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 139653412798566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 466985) (lf 139103053766861) (lf 3408183)) (node (lf 1302559) (lf 140200551833759) (lf 128108608430249) (lf 3424615)) (node (lf 127005875314855) (lf 1477224663142154308) (lf 1144046262452797646) (lf 16107044869)))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 58829174300739) (lf 17249018089)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 5839151123) (lf 3293455)) (node (lf 119307817394327) (lf 103366643761306) (lf 122610245099727) (lf 3342663)) (node (lf 270365) (lf 13356277955) (lf 129758144315562) (lf 3424627))) (node (node (node (lf 1220741) (lf 10200743953) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 5436448843) (lf 208915598770236)) (node (node (lf 1812127763) (lf 16644522042) (lf 1812127763) (lf 1812127763)) (lf 3422855189) (lf 122610110881943) (lf 3490077)) (node (lf 10404368998033204142098) (lf 8389107757) (lf 843875) (lf 3473749)) (node (lf 93469629776035) (lf 109964384813188) (lf 110016824881924623630434348) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 15704662122) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 5436465227) (lf 141304358969585)) (node (node (lf 204821) (lf 138552827412566) (lf 204821) (lf 204821)) (lf 104465954168998) (lf 1558297154224275530) (lf 3309867)) (node (lf 4093878293) (lf 8523341855) (lf 196819494387782) (lf 3440993)) (node (lf 56628003282983) (lf 127007486189767) (lf 17114734823) (lf 12214902838))) (node (node (node (lf 1679533) (lf 128653061865496) (lf 1679533) (lf 1679533)) (lf 1450159) (lf 5436465225) (lf 3514795)) (node (node (lf 100615985504407) (lf 139653681234026) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 138553297830044) (lf 3522871)) (node (lf 4228112411) (lf 4228358177) (lf 136904835670185) (lf 3359083)) (node (lf 127005875364007) (lf 110514274869385) (lf 1144046262184165550) (lf 16912449541)))) (node (node (node (node (lf 1335431) (lf 14630838362) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 12175328513094859710530) (lf 16712016057)) (node (node (lf 270353) (lf 126456051843126) (lf 270353) (lf 270353)) (lf 483379) (lf 22817685572) (lf 3211543)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 140202699612319) (lf 3457353)) (node (lf 1335331) (lf 1613893) (lf 62129722712141) (lf 3252619))) (node (node (node (lf 73735) (lf 12214255633) (lf 73735) (lf 73735)) (lf 1417261) (lf 7315497029) (lf 2089087)) (node (node (lf 82814444134824463330082835) (lf 119860189937736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674337452052) (lf 118761685827734) (lf 3227943)) (node (lf 120407194837147) (lf 138551150198956) (lf 7181492323) (lf 3408215)) (node (lf 3020234789) (lf 56629748359235) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 7379454313395251101828) (lf 2031761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 6375989323) (lf 3162371)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 122610379350171) (lf 3244337)) (node (lf 12684861595) (lf 69823216672799) (lf 15638257863) (lf 3375461)) (node (lf 56628540203047) (lf 127008023044291) (lf 17114734767) (lf 13422862408))) (node (node (node (lf 647185) (lf 139648178307096) (lf 647185) (lf 647185)) (lf 12819226791) (lf 7583965257) (lf 3211529)) (node (node (lf 118208171532435) (lf 16913465468) (lf 118208171532435) (lf 118208171532435)) (lf 136351858360472) (lf 8523604059) (lf 3522875)) (node (lf 10805829783) (lf 1441185969646010416) (lf 1117020816129196200) (lf 3506539)) (node (lf 26940786663461) (lf 128107668906183) (lf 202317723467824) (lf 139271)))) (node (node (node (node (lf 1597603) (lf 16107044871) (lf 1597603) (lf 1597603)) (lf 10994736881380318609451) (lf 129207314784459) (lf 141303956054201)) (node (node (lf 1319057) (lf 138550679928886) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 22817570836) (lf 3408153)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 1144036915530023070) (lf 3244363)) (node (lf 3422871587) (lf 5167947843) (lf 7315742765) (lf 3375485))) (node (node (node (lf 1122439) (lf 13422960712) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 14027432133) (lf 210015244501054)) (node (node (lf 84672462880915) (lf 16644636744) (lf 84672462880915) (lf 84672462880915)) (lf 1499191) (lf 119311441666201) (lf 3424553)) (node (lf 120409073901723) (lf 4228341815) (lf 7315677253) (lf 3539287)) (node (lf 95119098552483) (lf 56630687883331) (lf 1135039063399416012) (lf 1106053))) (node (node (node (lf 9887797121271134814212) (lf 17046839422) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 1712335) (lf 3227907)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 122060556427418) (lf 3473717)) (node (lf 14832378013) (lf 140200551866551) (lf 136905372803303) (lf 3506533)) (node (lf 100616656707747) (lf 8486466157489704943750) (lf 17114685647) (lf 14630821978))) (node (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 3288719401) (lf 1080978823360118928) (lf 3244301)) (node (lf 7895918115861830975622) (lf 11584834534455804051482) (lf 6376054815) (lf 3408193)) (node (lf 12819095707) (lf 1597507) (lf 13355929156955920744490) (lf 3285391)) (node (lf 128105521160359) (lf 8560262142083443769540) (lf 141303419117745) (lf 10201653272))))) (node (node (node (node (node (lf 548883) (lf 12482723847) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 203416228479026)) (node (node (lf 1695879) (lf 16644374568) (lf 1695879) (lf 1695879)) (lf 91882494582086001678942224) (lf 679955) (lf 3211535)) (node (lf 10330428900450345598996) (lf 104466222637226) (lf 69825364451407) (lf 3490115)) (node (lf 8191210140627843104918) (lf 5570617411) (lf 15906726059) (lf 3482023))) (node (node (node (lf 303109) (lf 16912539772) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 1053955576194228418) (lf 208915598770236)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 3825623061) (lf 1540282755446259734) (lf 3244315)) (node (lf 50031738740763) (lf 499741) (lf 193520355377184) (lf 3375445)) (node (lf 11208532131) (lf 630853) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 15435874321) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 15906611405) (lf 140754602934462)) (node (node (lf 172051) (lf 128657222615126) (lf 172051) (lf 172051)) (lf 105015777091735) (lf 52232909905995) (lf 3195179)) (node (lf 1946378261) (lf 4228309023) (lf 1603340847549022244) (lf 3318163)) (node (lf 1368103) (lf 118210990497987) (lf 17114734827) (lf 10201636888))) (node (node (node (lf 1417349) (lf 117657945423896) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 1695943) (lf 3416479)) (node (node (lf 84023517546408279781031942) (lf 131957099724906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 466969) (lf 139103053766813) (lf 3424567)) (node (lf 2214846491) (lf 1144019321196232862) (lf 136905372803273) (lf 3457383)) (node (lf 100617059360931) (lf 1477220814650114056) (lf 1144046262452797614) (lf 16107217008)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 58829979639883) (lf 17249018073)) (node (node (lf 927837191354318982) (lf 109963377180726) (lf 927837191354318982) (lf 927837191354318982)) (lf 1080961229026328720) (lf 6107586627) (lf 3326223)) (node (lf 119307280507017) (lf 104466155389082) (lf 140202699612375) (lf 3375433)) (node (lf 270361) (lf 13624713411) (lf 1941613) (lf 3473779))) (node (node (node (lf 1351813) (lf 10201735192) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 5167996997) (lf 17249050845)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 3825508373) (lf 122609976533143) (lf 3391779)) (node (lf 10404369013426501156891) (lf 8389107741) (lf 876643) (lf 3490133)) (node (lf 1351717) (lf 112163408068740) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 16107044881) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 5436465223) (lf 141304291885296)) (node (node (lf 237589) (lf 139652339056726) (lf 237589) (lf 237589)) (lf 104465954168982) (lf 1558297154224275482) (lf 3457327)) (node (lf 10478020867438799962132) (lf 69823216705591) (lf 196819494387750) (lf 3473761)) (node (lf 56628540153895) (lf 127008023060679) (lf 16175128783) (lf 12482723845))) (node (node (node (lf 918828892453732484) (lf 131951596797976) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 7583965263) (lf 3547567)) (node (node (lf 118208171548823) (lf 16644964464) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 1826911) (lf 3359035)) (node (lf 6375596055) (lf 4228325425) (lf 1117024664621465800) (lf 3391851)) (node (lf 8486285992611741450374) (lf 119311039013063) (lf 1974385) (lf 16912523388)))) (node (node (node (node (lf 1597575) (lf 15435874311) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 12175328519692063703115) (lf 16711884985)) (node (node (lf 401425) (lf 128655075131446) (lf 401425) (lf 401425)) (lf 417827) (lf 22817685524) (lf 3227927)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 140202699579599) (lf 3490121)) (node (lf 2617548835) (lf 4899512387) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 3288703019) (lf 14027432139) (lf 25636626526)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 1387139474911428628) (lf 999917878962077846) (lf 3309863)) (node (lf 120409073885339) (lf 138551150198940) (lf 6913024067) (lf 3424599)) (node (lf 3020234789) (lf 47834058006599) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 237585) (lf 16912449553) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 6375989319) (lf 3187075)) (node (node (lf 47830433718291) (lf 16644784218) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 121510733373595) (lf 3375413)) (node (lf 14832345243) (lf 96114251522628260181950494) (lf 15638257831) (lf 3391845)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 17114685671) (lf 14362001413))) (node (node (node (lf 385055) (lf 100066832859176) (lf 385055) (lf 385055)) (lf 1433767) (lf 101553901283135817486237712) (lf 3227913)) (node (node (lf 118209782145171) (lf 17047683198) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 6376087583) (lf 3309887)) (node (lf 12819112095) (lf 1441185969646010400) (lf 1925227) (lf 3539307)) (node (lf 10920724719606218145828) (lf 128106595147913) (lf 1657386792527724592) (lf 1187847)))) (node (node (node (node (lf 873787397950718084) (lf 16107233392) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 120410416439491) (lf 136904835801273)) (node (node (lf 1450129) (lf 139650191573046) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 1761367) (lf 3424537)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 1144036915261587614) (lf 3342667)) (node (lf 6644097059) (lf 565315) (lf 8389533805) (lf 3391869))) (node (node (node (lf 1237127) (lf 14362001425) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 14832771277) (lf 210015244501054)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 11437260579666835947558) (lf 136903762043033) (lf 3457321)) (node (lf 120409073868947) (lf 4228341807) (lf 7315431461) (lf 3359067)) (node (lf 774711505958748292) (lf 56630687948871) (lf 1135039063399415980) (lf 1187845))) (node (node (node (lf 1286289) (lf 92369177608216) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 13893198023) (lf 3260675)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 999920078253801626) (lf 3506485)) (node (lf 12684861589) (lf 140200551866543) (lf 132506789404873) (lf 3539301)) (node (lf 127004935774371) (lf 1646665) (lf 17114685615) (lf 15435874309))) (node (node (node (lf 1433745) (lf 119858042454056) (lf 1433745) (lf 1433745)) (lf 7583703087) (lf 1080978823360086160) (lf 3260685)) (node (lf 7896026205551422750854) (lf 11584834533905444192282) (lf 8523604047) (lf 3440961)) (node (lf 14966579355) (lf 4765294659) (lf 1630362445917274154) (lf 3375473)) (node (lf 101716168319113) (lf 7969930299079227113608) (lf 9445818463007429755056) (lf 11274616839))))) (node (node (node (node (node (lf 548899) (lf 12483354682) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 1663051) (lf 2072825)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 6107619411) (lf 3244303)) (node (lf 10330428896601853558792) (lf 104466222637210) (lf 69825364418639) (lf 3211591)) (node (lf 1318945) (lf 6644392003) (lf 130307900137643) (lf 3359091))) (node (node (node (lf 565253) (lf 17046683655) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 1053962173398212802) (lf 25502392380)) (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 4094058533) (lf 12617996332616565440534) (lf 3277083)) (node (lf 50031738707987) (lf 1024061) (lf 193520355377184) (lf 3391829)) (node (lf 11476967587) (lf 112713432342723) (lf 8389501005) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 15436226662) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11611234469) (lf 8707854109071898132676) (lf 141304359002361)) (node (node (lf 1946361877) (lf 131955757547606) (lf 1946361877) (lf 1946361877)) (lf 101717107859607) (lf 52232909905947) (lf 3244331)) (node (lf 2214830101) (lf 8523341879) (lf 195720318058532) (lf 3375457)) (node (lf 30239321546787) (lf 127007083520195) (lf 16175161551) (lf 11275378728))) (node (node (node (lf 1417373) (lf 119856968712216) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 1827023) (lf 3449251)) (node (node (lf 100615582834835) (lf 16644915306) (lf 100615582834835) (lf 100615582834835)) (lf 3825541145) (lf 138553297944780) (lf 3473719)) (node (lf 2214846487) (lf 1144019320927797406) (lf 136905372803241) (lf 3506535)) (node (lf 127005338427555) (lf 1477224663142137864) (lf 1080992568866095278) (lf 2031621)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 58827026571307) (lf 58829979607107) (lf 17249018041)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 1080961229026295952) (lf 6107586579) (lf 3391763)) (node (lf 119309428007063) (lf 1548349) (lf 122610245099679) (lf 3408201)) (node (lf 88521290514576) (lf 13624729795) (lf 7584194667) (lf 3506547))) (node (node (node (lf 1613957) (lf 11274616849) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 7315497035) (lf 141304224522429)) (node (node (lf 3422773267) (lf 139650460008506) (lf 3422773267) (lf 3422773267)) (lf 4093943829) (lf 122060287959238) (lf 3522851)) (node (lf 10404369013426501148690) (lf 139100906021037) (lf 811075) (lf 3539285)) (node (lf 2751766563) (lf 112163609419908) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 6198790635083801870468) (lf 16107315312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 6376005711) (lf 141304291852528)) (node (node (lf 85771907383428) (lf 126458467762266) (lf 85771907383428) (lf 85771907383428)) (lf 101167352037526) (lf 1558297154224209946) (lf 3178801)) (node (lf 10805813403) (lf 69823216705583) (lf 1612345298024710182) (lf 3490145)) (node (lf 56628003266595) (lf 118211393151171) (lf 16175128751) (lf 12483338298))) (node (node (node (lf 253969) (lf 16644243480) (lf 253969) (lf 253969)) (lf 12819226795) (lf 5436448841) (lf 3383707)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 6376087639) (lf 3391803)) (node (lf 6375858207) (lf 4228259873) (lf 1117024664621465768) (lf 3441003)) (node (lf 8486322024707295297670) (lf 128107132035271) (lf 202317723697232) (lf 17046683653)))) (node (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 120410282221763) (lf 141303956185305)) (node (node (lf 663569) (lf 131953610063926) (lf 663569) (lf 663569)) (lf 417811) (lf 186922480205844) (lf 3277079)) (node (lf 7969822190145161576596) (lf 8389107771) (lf 140202699579551) (lf 3162443)) (node (lf 2885984291) (lf 4899512387) (lf 8389501035) (lf 3187075))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 3020251173) (lf 13758980293) (lf 25636626494)) (node (node (lf 10403094675) (lf 128656283091016) (lf 10403094675) (lf 10403094675)) (lf 1387141673934684180) (lf 122060220711062) (lf 3375401)) (node (lf 102815008776339) (lf 138551150084252) (lf 6913024035) (lf 3473751)) (node (lf 335909) (lf 56630151028807) (lf 139104396091597) (lf 1105925))) (node (node (node (lf 368657) (lf 16912621692) (lf 368657) (lf 368657)) (lf 1433647) (lf 14027448523) (lf 3195139)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 466999) (lf 122610245001371) (lf 3391797)) (node (lf 10805813397) (lf 105015911309487) (lf 15503777959) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 15772475599) (lf 14362386518))) (node (node (node (lf 647199) (lf 102265856147496) (lf 647199) (lf 647199)) (lf 1564847) (lf 132505178595529) (lf 3178765)) (node (node (lf 118209782210711) (lf 139654889193596) (lf 118209782210711) (lf 118209782210711)) (lf 34638710399019) (lf 6376054863) (lf 3350935)) (node (lf 14966595743) (lf 1441185969377509408) (lf 1630362445917470794) (lf 3178861)) (node (lf 10920724715757726105608) (lf 128107668906181) (lf 17248952553) (lf 1105937)))) (node (node (node (node (lf 1089541) (lf 2031623) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 129207314800843) (lf 1153058409375531192)) (node (node (lf 1712273) (lf 109963645616186) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 1540282755446358086) (lf 3473689)) (node (lf 1269787) (lf 68723570860077) (lf 6376005665) (lf 3178833)) (node (lf 3422904355) (lf 5167980613) (lf 7584194637) (lf 3416479))) (node (node (node (lf 1368199) (lf 14362484822) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 15906513101) (lf 17249067231)) (node (node (lf 1677893651) (lf 139651399532616) (lf 1677893651) (lf 1677893651)) (lf 11437260579666835947542) (lf 136903761928345) (lf 3506473)) (node (lf 837756402579759250) (lf 4228341791) (lf 195720318304324) (lf 3391835)) (node (lf 92370051022980) (lf 98530627489893313900199942) (lf 1135037413930401964) (lf 1089553))) (node (node (node (lf 1417361) (lf 100065759117336) (lf 1417361) (lf 1417361)) (lf 3154468903) (lf 14966972619) (lf 3293443)) (node (node (lf 47832447049751) (lf 16644882534) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 120960977551514) (lf 3522869)) (node (lf 14832345237) (lf 140200551866527) (lf 136904835915977) (lf 3359079)) (node (lf 100617059377319) (lf 44535120453701) (lf 17114652879) (lf 15436128358))) (node (node (node (lf 1695889) (lf 126455112319016) (lf 1695889) (lf 1695889)) (lf 3288703017) (lf 712787) (lf 3293453)) (node (lf 1253401) (lf 105016045559963) (lf 8523603999) (lf 3522881)) (node (lf 12819095703) (lf 5033730115) (lf 13355929156955920744490) (lf 3408241)) (node (lf 128105521160357) (lf 8560226109437932765320) (lf 811091) (lf 11275395112))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 58829979623499) (lf 2064632)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 5839151171) (lf 3260687)) (node (lf 10330428900450345582600) (lf 855787295844155546) (lf 69825364418591) (lf 3227975)) (node (lf 270367) (lf 97322144410151951708749891) (lf 15772246187) (lf 3391859))) (node (node (node (lf 1122437) (lf 17046757502) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 1679437) (lf 208915598770236)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (lf 4094058517) (lf 122610110881991) (lf 3440925)) (node (lf 10404224882845128286226) (lf 8389107757) (lf 23622975520) (lf 3424597)) (node (lf 11476983971) (lf 918844288368394372) (lf 8389500973) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 15704342545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992683) (lf 1695823) (lf 141304359002353)) (node (node (lf 1946361877) (lf 16644751446) (lf 1946361877) (lf 1946361877)) (lf 105015642742935) (lf 52232909840411) (lf 3260715)) (node (lf 4093911069) (lf 8523341871) (lf 1892455) (lf 3408225)) (node (lf 56627600613411) (lf 118211393167559) (lf 16175161519) (lf 12214255621))) (node (node (node (lf 1679517) (lf 126454038577176) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 1712209) (lf 3482023)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 3825541145) (lf 138553297944732) (lf 3506487)) (node (lf 2080595991) (lf 4228358193) (lf 132506789159081) (lf 3539303)) (node (lf 127005875298467) (lf 128106595147973) (lf 1144046262452601006) (lf 2031749)))) (node (node (node (node (lf 1204359) (lf 14630469639) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 12175256455500821782594) (lf 16712016089)) (node (node (lf 139273) (lf 119858981978166) (lf 139273) (lf 139273)) (lf 450611) (lf 5570600981) (lf 3522835)) (node (lf 119309428007061) (lf 499771) (lf 140202699612367) (lf 3424585)) (node (lf 88521290481808) (lf 111063963566275) (lf 68727060930667) (lf 3539315))) (node (node (node (lf 1105927) (lf 11275477032) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 5436448837) (lf 1153060608667254972)) (node (node (lf 5570256915) (lf 117661166649416) (lf 5570256915) (lf 5570256915)) (lf 1387141674337452068) (lf 122060287959190) (lf 3211559)) (node (lf 102815008792731) (lf 139100906021021) (lf 811043) (lf 3359063)) (node (lf 303139) (lf 1630279) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 7379382255801213173892) (lf 2031633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 5302214727) (lf 141304157634800)) (node (node (lf 85772108734596) (lf 128657491050586) (lf 85772108734596) (lf 85772108734596)) (lf 855785096552431766) (lf 122610379350219) (lf 3211569)) (node (lf 10537361557) (lf 69823216705567) (lf 1612345298024710182) (lf 3514795)) (node (lf 56628540137507) (lf 127007486173379) (lf 17114734799) (lf 13422362629))) (node (node (node (lf 385041) (lf 138548666662936) (lf 385041) (lf 385041)) (lf 1433771) (lf 7583965261) (lf 3178761)) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (lf 136901614182553) (lf 6376087631) (lf 3440955)) (node (lf 10805829787) (lf 3825606689) (lf 1080992019110232232) (lf 3457387)) (node (lf 1384489) (lf 114912455614601) (lf 202317723697200) (lf 17046741118)))) (node (node (node (node (lf 1597587) (lf 15704580202) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 129206375243971) (lf 141303956185273)) (node (node (lf 1187977) (lf 16644489270) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 186922480205844) (lf 3375385)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1004422578034032798) (lf 3195211)) (node (lf 2886000675) (lf 5167947843) (lf 7315742797) (lf 3219847))) (node (node (node (lf 581639) (lf 13422362641) (lf 581639) (lf 581639)) (lf 3288703013) (lf 14832738507) (lf 210015244501054)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 1387141674337337364) (lf 136903762043081) (lf 3408169)) (node (lf 120407194820755) (lf 1564735) (lf 7181459523) (lf 3490135)) (node (lf 368677) (lf 56630687899719) (lf 139104396091565) (lf 1089543))) (node (node (node (lf 630801) (lf 17046683665) (lf 630801) (lf 630801)) (lf 3288719403) (lf 14027448519) (lf 3219847)) (node (node (lf 47830836387863) (lf 139652607492186) (lf 47830836387863) (lf 47830836387863)) (lf 3825655849) (lf 122060556427466) (lf 3424565)) (node (lf 12684894365) (lf 105015911309471) (lf 127558852591782) (lf 3457381)) (node (lf 96218610196643) (lf 8486430125394151096454) (lf 15772475567) (lf 14630469637))) (node (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 132505178579145) (lf 3195149)) (node (lf 6715326495144419672198) (lf 11584834534455804051498) (lf 8523604055) (lf 3375425)) (node (lf 10671579287) (lf 1441184869865881632) (lf 1630362445917470762) (lf 3342701)) (node (lf 10920724719606218129416) (lf 128106595131529) (lf 16175145169) (lf 10200743943)))) (node (node (node (node (lf 73733) (lf 2031751) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 129207314768067) (lf 2072701)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 1540282755446358038) (lf 3522841)) (node (lf 32437673631771) (lf 68723570860061) (lf 23623090256) (lf 3211601)) (node (lf 6644129827) (lf 5167980613) (lf 7584194605) (lf 3441021))) (node (node (node (lf 1630343) (lf 14630469649) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 14832738501) (lf 17249067199)) (node (node (lf 1677893651) (lf 119861129461846) (lf 1677893651) (lf 1677893651)) (lf 11437233557518980268054) (lf 136354006106264) (lf 3522857)) (node (lf 981871590655615122) (lf 8523341883) (lf 195720318304292) (lf 3440987)) (node (lf 94569074278532) (lf 98531217785703672605851654) (lf 1135039063399170220) (lf 1187973))) (node (node (node (lf 1679505) (lf 102264782405656) (lf 1679505) (lf 1679505)) (lf 4228243495) (lf 1695947) (lf 3326211)) (node (node (lf 84022336846697872777953286) (lf 138553901154406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772715033) (lf 122060489179290) (lf 3359031)) (node (lf 14832607389) (lf 140200551833775) (lf 136904835915945) (lf 3408231)) (node (lf 127005338443943) (lf 44535120437257) (lf 17114652847) (lf 15704563818))) (node (node (node (lf 1302663) (lf 128654135607336) (lf 1302663) (lf 1302663)) (lf 7583703085) (lf 745555) (lf 3326221)) (node (lf 18143619768341) (lf 103916399583387) (lf 52232909938767) (lf 3547567)) (node (lf 14966579351) (lf 5570601027) (lf 1630361895557480490) (lf 3441009)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 811059) (lf 12214255623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7a47bc0ed0961 0x23ee31088f98cca 0x1a0a47ec68300ed 0x1c03b86550f2e) (w 0x24060e781d111ff 0xf04481c41b071d 0x24161e584ac8783 0x166c483c3250c45)) (q (w 0x242e28784d69213 0x24362d985b100d5 0x1c72487c75d0a91 0x1b7a488c6810f2a) (w 0x1e5433a49138f52 0x1c48ac0590ca2 0x162248cc0cb122f 0x1944003491b883e))) (q (q (w 0x247632980c30ca3 0x19de02c86570ced 0xcbc48646838d06 0x2486270806a923f) (w 0x245600381b71229 0x1b4c487c66d121d 0x249633687229247 0xac2493c655000d)) (q (w 0x1cba494c6630daa 0x36415e492b924a 0x24be3338756925b 0x1d8a498c13b09b1) (w 0x24d637289338f06 0x24de06e80db1201 0x15fa49cc21b060d 0x9d4045493b8a56)))) (q (q (q (w 0x1e643d48768927b 0x16544838575127f 0x16542ba49418a56 0x157c2ab49438a56) (w 0x16342bb494583b6 0x118c49e49478a56 0x252612b8214927b 0x195c32a852d000d)) (q (w 0x253623f86029297 0x15024a7c5290a7d 0x1ea43ae49518742 0xaba4aac6d312a7) (w 0x1b1a4abc2910636 0x256635286c78ef2 0x256e1e5855d0aad 0x121427f83bb0939))) (q (q (w 0x1c1e3c8870689ff 0x1eb24aec3cb0aad 0x2586399895f8f26 0x1c4a4b1c3bb0a91) (w 0x8415947138cd2 0x19b437549658046 0x1ac63c886b08dd7 0x12d24b3c5290a81)) (q (w 0x1ea43d349698a16 0x25b649786d892d7 0x1c344b7c79d0e49 0x25ce3a786da92e3) (w 0x25de15989758e56 0x25e63ab87830e51 0x19a4395497b892a 0x1b7633586dc92fb))))) (q (q (q (q (w 0x25fe33687a70c69 0x18da4c0c4eb095d 0x244c369498389e2 0x19b435a81f4930b) (w 0x1e6c31249878dbe 0x1e743cd49898cc6 0x142420e84de9317 0x1aee33386ba931b)) (q (w 0x12524c7c3150c49 0x2646012802108fa 0x1e9c336877b0bdd 0x19b43d386369327) (w 0x253a4cbc6d3132b 0x6041b249998b36 0x1a863ca86a09337 0x1e9c336875112cd))) (q (q (w 0x1b7c3d486f6933b 0x26864af8634933f 0x1d4a4d1c5b700d5 0x1e7436a47538f3a) (w 0x15224d2c6f90dab 0x24943d349a7875e 0x189433487a29353 0x19943a446698e56)) (q (w 0x22a4d5c7270a4e 0x60423089ad84e2 0x12bc25882cd0596 0x26c636a8698935f) (w 0x18da4d9c96b0e89 0x14a42a549b589ee 0x26e6294854e936f 0x1c9a4ddc5290a91)))) (q (q (q (w 0x19a44c849bd91f2 0x270647c86d6937f 0x259a2dac5b51345 0x15024d1c0250046) (w 0x18d43d3866d0ea2 0x199435c81f69387 0x271e4e08624938b 0x25ac3a849c9856e)) (q (w 0x1ae63c986b89397 0xc2a35fc66b0d7d 0xe241eb49cd8276 0x198c3928498939f) (w 0x7c0c581070d32 0x1d1a4e8c0250042 0x12624e9c7250f3a 0x268c3ed49ab9356))) (q (q (w 0x274617189d093ab 0x275e3ae87a90e15 0x1a2a4ecc3371369 0x1262330c0770cc2) (w 0x18ca345c0250042 0x166c31149db889a 0x15224efc31513bb 0x278e29889e1876e)) (q (w 0x1d424eac55913a9 0x1ea439749e592a6 0x27a6495849c93cf 0x1272399c7930e65) (w 0xd1431b49eb92c2 0x27be192862493db 0xc9401180211391 0x27263f286050fd2)))))) (q (q (q (q (q (w 0x18824f8c4f713d9 0x12ec4d749f38f3e 0x1f0406887bb0f6a 0x25ac3cc47c193a2) (w 0x1fa419289be935f 0x1f1c3e087d30c0a 0x18823e0c2d305aa 0x1f043f249bf935e)) (q (w 0x1d5c2a047c19392 0x18d2333c7290cce 0x1e0c3884757868a 0x27260ec82cc8e23) (w 0x12c24e8c1e10599 0x5cc16549f58796 0x27e62fe895093ef 0x1e142ba84c30c05))) (q (q (w 0x189c3cc866d0ed2 0x248627189208ed3 0xfae25783eb0969 0x17c04e85bd0bf5) (w 0x10fc1d5405d80ba 0x17ee0f082068b7b 0x14ac46e85c111c9 0x19419849fb8a52)) (q (w 0x10d41d543318666 0x1e5438a43338716 0x103420389168e2b 0x132c2648121024a) (w 0x12424fec20f0426 0x27fe1d0853d12f2 0x14f4500c8fb0ea9 0xac2502c3a11407)))) (q (q (q (w 0x16543104a078192 0x282e1db849c9413 0x241a328c6530ca1 0x14f2329c6630f36) (w 0xe8429e4a0d92f6 0x28460648492941f 0x20f44158a1388fa 0x20e250ac4b7097a)) (q (w 0x1d5450a8a17941e 0x18843cf86650e4e 0x2124295859510a2 0x19d402c4a1590aa) (w 0x28662c68a0e8ceb 0x214250dc18b0205 0x285650a8a1d8c0a 0x103a50fc30f06e5))) (q (q (w 0x10b62bf8577085a 0xf822bfc28f0579 0x8dc1bb4a2193ae 0x8dc1b84a23847a) (w 0x1da11ec23d144b 0xe6c49346838d06 0x1e5c32a46578cae 0x249e2c6853c8cab)) (q (w 0x26843714a278a56 0x16543114a298576 0x1b7c3d486969457 0x165c1d1853c8dbf) (w 0x120c48b4a2d8a56 0xce415e4a2f8902 0x14f2519c0d91463 0x11c42f9439f873e))))) (q (q (q (q (w 0x28de23885ec946b 0x1e1247cc8f90ea9 0x11fc4a68495124a 0x253647c8a2a924b) (w 0x11f424989bd0c4d 0x28ee27b86329473 0x1bf251ec42309b9 0x1ecc1b9866b8cd6)) (q (w 0x283c1d0897a8dfb 0x29060c58372947f 0x137a4c1c33f1305 0x108c26b4a438846) (w 0x291e295853e948b 0x124a524c1e70aad 0xbac1664a4b88fa 0x293e4f386d2949b))) (q (q (w 0x11c4528c4ed0a3d 0x295623e849094a7 0x17ba52bc3a10921 0x293c1584a598502) (w 0x296e06c849e949f 0x1d1c52ec18b0a41 0x32452587250cc6 0x19b43a285208e4b)) (q (w 0x62c24f872f8e5e 0x6d44b3474581b2 0x292a530c39114bf 0x181427449e993d2) (w 0x299602f805b14c7 0xe8424e892b0921 0x1e1a495c47d076e 0x180a533c7310f3a)))) (q (q (q (w 0x1b9a336c66d0f0a 0xbe23c2c7370e9e 0x73c2a54a69861e 0x3b408c4a6b8a52) (w 0x1ec44be849094db 0xabc4b6895094df 0x1e4c3b04a71836a 0x1b8a53ac7ad14e7)) (q (w 0xaec3d686e38f26 0x147a53bc34513da 0x72c2a54a7988e2 0x29f606482b294f7) (w 0x18ca53fc58b0a79 0x1d843328a818f5a 0x2a160da894e9507 0x1522543c28f055d))) (q (q (w 0x6d41574a898a62 0x3b417681189517 0x1d1a546c099012e 0x14843128a8f9316) (w 0x18ca549c3251523 0x2a5e3108a95935e 0x1dea54cc9af0c49 0x1e9e3d3877b8f52)) (q (w 0x1b741574a9b8bda 0x18940da8a9d8f4a 0x2a864a98798953f 0x2122551c3251531) (w 0x26c02e4aa58b86 0x198c3cd89ee80bb 0x199436b8a8a8cc7 0x1e6e3cf86248ccb))))))) (q (q (q (q (q (q (w 0x14f24e3c9c7055d 0x24fc2bb4aa78b36 0x5c09d8a429553 0x2ab62c786209557) (w 0x14823a6c74f0e99 0x62c2934aaf9366 0x1d8c2a44ab188e2 0x127439a87638f06)) (q (w 0x1da55ac3b71567 0x24dc15d46858d0a 0x1e1415e4ab7857a 0x36416e8a5b068a) (w 0x27ae4f586328f0b 0x18d255cc58d148d 0x25cc1584abb867e 0x11c41f0472b8e56))) (q (q (w 0x1e0c3c04973876e 0x18cc4af87888f03 0x2af6294895f8c06 0x190a55fc9330e69) (w 0xe841f04ac18c56 0xe8424c4ac388e2 0x14a42cd8a0e958b 0x5c05b8a42941f)) (q (w 0x1ba637f86e8958f 0x2b263cf86e30579 0x1c3a0a3c1470a41 0xb54564470f8f26) (w 0xd14564c28f13de 0x1d8e3b187ae9597 0x18ca34dc7930d35 0x2b3639b874f0f62)))) (q (q (q (w 0x14f23aac7930ea9 0x194c3be4acf92f2 0x1c9a569c5ed15a3 0xe8447dc49111f6) (w 0x1c9e3c9872695ab 0x292a56ac59b15a9 0x25c42484ad781fe 0xedc56cc3a107c2)) (q (w 0xd641684adb88e2 0x199e333849095bb 0x1a5256fc291055d 0x1dc06f86870ef2) (w 0x2b8e2768ab295c3 0x299e3018a670939 0x27962a489e50a79 0xaba572c38b0845))) (q (q (w 0x1e543404ae792da 0x14a429588d88d03 0x2bae40f808a95d3 0x2b9e0da8ae71509) (w 0x2bb61b085150c85 0x2222577c2d515cd 0x199a578c291051e 0x295a579c1b50742)) (q (w 0xf44d64a5788fe 0x2bd61ee851e935b 0xaea3c3c7870c05 0xb6c14b8af78672) (w 0x27fe29489fe95f3 0x17b257dc3151149 0x100a57ec4710b1e 0x24f20fdc1fd03f6))))) (q (q (q (q (w 0x26843b04aff86ae 0x1d240a386249343 0x79c16841478f3e 0xa5c1a582f89603) (w 0x1e4c3b0854a9607 0x2c160f082c88ec3 0x16e62dc80690b75 0x16ee03b86810cdd)) (q (w 0x2c1e311898b0ef9 0x1dec3ae4b098bde 0x2c223bdc5ed0ebb 0x119c1fd4b0b8b36) (w 0x8a41814b0d8722 0x11cc4888076961f 0x2c4627886329223 0x2c4e2b484b70c39))) (q (q (w 0xafc0d581c30401 0x12c25e81188403 0x2c5e0d38302962b 0x6fa58cc04b0221) (w 0x53c0664b1b834a 0x12f430e40b5816a 0xc34181414f8ad2 0x2c7e1138302963b)) (q (w 0x17b232ac655000d 0x262c3984b07960e 0x11c454d8a3a9643 0x2c8e2c786229537) (w 0x1272592c5fd0a79 0x2ca62808b27890a 0x19f602c87430cf9 0x1892595c4fd0c6d)))) (q (q (q (w 0x13ac321432b8656 0x1a063408076965b 0x1aa597c2210605 0xc122d6c5ad0b5e) (w 0x1e743b545af82f6 0x1b5e3c986d68ed7 0x46a2c2c58509b9 0x1e0c3b74b318096)) (q (w 0x2cce16c892c8edf 0xcd23d3c7a70c69 0x57c2748b3580d2 0x62c1718372966f) (w 0x2cee121828a9673 0x2b92199c02d0665 0xa405a4ae5886a 0x6ee01581ba816b))) (q (q (w 0x6fa0dec02b0379 0xb41d641bf8056 0xe9e01683a6875b 0x7aa1d5c02d0755) (w 0xf40f641eb807a 0x63604c818c83db 0xa2a0e0c02b0381 0xa4067428b8136)) (q (w 0x3ee01d80fa819f 0x3da07cc03b01f1 0xfc49e40f78076 0x25261198948927b) (w 0x132027c039009d 0x2640c7404d8072 0xa3604d828c831f 0x11e2066c0290199)))))) (q (q (q (q (q (w 0xe40284479813a 0xea601683a880a3 0xf521ebc03f07ad 0xfc1ec43d5807e) (w 0x11ee04e847a87b3 0x273a016c02d0b79 0x12ec54645bd807e 0x2a3604d8b3a939f)) (q (w 0x12258dc2451635 0x2542394049803e 0x11600f804488e7 0xefa023c01f008d) (w 0xdc1de43bf806e 0x74e01a81d2877b 0x37a0eac03503a9 0xcc07140df8066))) (q (q (w 0xa0e049828281c7 0x2c52070c03301c1 0xfc57f4b1585de 0x53e177814e95ff) (w 0x24da480c0351201 0x14a44f249378066 0x196632c800693cb 0x1a32dc65b000d)) (q (w 0x197c003465d8cba 0x197e33d8058800f 0x16233cc67900b1 0x1a1c03b40598cfe) (w 0x1de34480768cf7 0x2c233fc68f0161 0x1a9c0a540b18d1a 0x52e354814a8d0f)))) (q (q (q (w 0x682344c6ad0341 0x1b2c13041a18d56 0x1a36381838684c3 0x180a1c3c701070d) (w 0x1e24301468f8f16 0x1aa63c686028d4f 0x982301c78f0c05 0x1d3c39b42618f06)) (q (w 0x1ab63a787408d57 0x1a320a5c74f0295 0x1bfc34f468d8e9e 0x1b2e37f86f08d3f) (w 0x1a2233fc6ff0cfd 0x1ea439d46898dfe 0x1bb63ce86ec8de3 0x2c237fc79d0e79))) (q (q (w 0x1e740d040b18f3a 0xe1e3ce83868343 0x1a9a380c79d0f0d 0x1e5436046a78f26) (w 0x1b0e3cb86c28d83 0x19ca381c7970e2d 0x1e4434946738f22 0x19663c886588d27)) (q (w 0x197a32dc7790cb5 0x1de433d465f8ef2 0x19763a1865c8cf7 0x1a03bc74300ed) (w 0x1bd402c40078dea 0xee01d801a80b3 0x6a041c0830035 0xbc00d46f58f6a))))) (q (q (q (q (w 0xe601c801a805f 0x6a01ec03d0035 0x1fc00d403f807e 0x206040801a80ff) (w 0x6a38bc7f50035 0x201400d47379022 0x1cf63fe801a8e77 0x6a3a0c8150035)) (q (w 0x202400d47438ff2 0x1de640b801a8e9f 0x6a3c1c8270035 0x208c00d4787903e) (w 0x1e2e400801a8f13 0x6a3c6c80d0035 0x3c045401b9036 0x46008808a801f))) (q (q (w 0x22a009c0130115 0xc4024408b8f72 0x11601880448093 0x122023c031008d) (w 0x23c0224049811e 0x11e0478046808b 0x132027c027009d 0x9c028404d804e)) (q (w 0x98e1318a8c80a3 0x1bd23c7c02b1635 0x1edc01746f5803a 0xe60138038805f) (w 0x22a38bc7bd0e2d 0x1f6439b408b8f7e 0x1cee3e6873a8e6f 0x1d0239ec7c50e79)))) (q (q (q (w 0x1f0c3a147418fba 0x1d3e3e8874e8e87 0x1e0a3bcc7df0ef1 0x1f9c3c347838fde) (w 0x1e263f587888f0f 0x1e323c5c7c90f15 0x1f8c00d478d8faa 0x6ce0d9894e8037)) (q (w 0xaec3c8c99f06e1 0xa5c19c82db0396 0x6ee12281ba8f27 0x9160c582e706ed) (w 0x2a2a3cac41f071d 0x255a3cbc29105c2 0x6940dd479d836a 0x1ea6033813c8377))) (q (q (w 0x21723dac0f30595 0x216a3dcc2e705b6 0x1ee63dc887305ba 0x3ea028c09700a1) (w 0x5fc07c47bf82fe 0x1f76042851a8fb3 0x238a3efc34b0c6d 0x14f23f5c59b0b2a)) (q (w 0x1fe63bc87f58a56 0x14f23fec9ed1111 0x23a2400cae90b2a 0x5ec09e48058fea) (w 0x20362ca88e89013 0xcfc31b4805900a 0x12c23fec7fd1023 0x14c42a5481581ee)))))))) (q (q (q (q (q (q (q (w 0x206e23083d8902f 0x207e01f803b0961 0x208e13782730351 0x224a09fc17b027d) (w 0x11ac34148278b2a 0x1454009495788de 0xa5c15d4a8b8a26 0x232c27688d6951b)) (q (w 0x13c427b88be9637 0xc3c3cb4b1b9636 0x2cee242849e8f2f 0x265e19f89970f2d) (w 0x1c6259ec5291181 0xe8c2484b3f8cb2 0xefc00387089683 0x2d1601b844f1687))) (q (q (w 0xa4430186dd0f2d 0xe840618b42968f 0x14a401b84911496 0x1eaa5a1c52f0a5a) (w 0x2d2e3ef8b498e02 0x2d36294852f1689 0x1a8a5a7c5990365 0xa443804b518cb2)) (q (w 0x1e4e140879296a7 0x4c00780110e6d 0x174c45248419082 0x2d56294852b1146) (w 0x2d5e04a80910a49 0x245a5acc3391135 0x1b1410b4b5b824a 0xd343414b5d8cb2)))) (q (q (q (w 0x164c33b4b5f869e 0x2d8e3d5863296c3 0xdc25b2c53112bd 0x12425b3c28105c2) (w 0x11c445a4b6993a6 0xa042f84b6b91c6 0x2dbe0d882ae96db 0x3b41654317862e)) (q (w 0x2dce140837096e3 0x147a236c46d0a3d 0x71c47f4b7588ce 0x3b42574b778392) (w 0x210c409868296f3 0x2354278899696f7 0x16a402c877696fb 0x123624686588eef))) (q (q (w 0x2dfe44286051105 0x19425c0ca7910d5 0x1e5a5c1c4810906 0x28425c2c7ad0dae) (w 0x1e5a4bbc0c912ee 0x1a7c3b34985930a 0x2e2630288d2970f 0x2df45c2881109e2)) (q (w 0x17f4247854096fb 0xa4418b4b8b8566 0x2df65be8b7e862f 0x23d45bfc60511e5) (w 0x1b2c3d94b7d96fa 0x2e3e22e8ae4971b 0x17b25c8c1b50a89 0xf925c9c59d08de))))) (q (q (q (q (w 0x3c01e4b958086 0x32c1584b978026 0x2e6e14883191733 0x1a9a5cec1890a41) (w 0x61c1b94b9f88fa 0x11f424f4ba1861e 0x2ce44d282b09747 0x14dc3534ba58192)) (q (w 0x11bc2914ba78902 0x2eae0e188169753 0x25660948959042d 0x20f22a2c3a10a89) (w 0x273e419882b139e 0x19643638ba7042d 0x4a440e86a30d4a 0xac413c81950186))) (q (q (w 0xdc417c82f715be 0x1bb419f830f1742 0x25943d9866b0f56 0x1b5c18b8b9b0522) (w 0x276c28f42798f5a 0x130413c8aba862f 0x124213cc6051106 0x12621cbc481072e)) (q (w 0x1b1e34086750746 0x25961d089f90921 0x7da4edc52b11c9 0x2e5a4fcc08f0126) (w 0x27d25d6c1e707a6 0xb8413c49f58972 0x2ebe07689f484f3 0x9e630282791105)))) (q (q (q (w 0x292a5d8c12905f1 0x11f44654bb38e56 0x2ede1878ba4976b 0x9e65be827916fd) (w 0xaf431b80d11301 0x22624c0c6e10f56 0x12ec257898101da 0x26d431b88c909d6)) (q (w 0x1e5c36986d512d6 0x221414888f1067e 0x19d25bec88505c2 0x1a043428659072e) (w 0x1b644978964872f 0x19525bfc6db12fa 0x28445dcc4810906 0xb9419f8bb69777))) (q (q (w 0x221447a8b7d10de 0x2e8a13cc29104f2 0x14bc4a54b7d89ee 0x2ef629489509297) (w 0xc5a1f1c3a107c5 0x1b5c3ce431789f6 0x2ee23cec98f0f3e 0x14144f54bbf835e)) (q (w 0x12f42ae861c9783 0x2f16499868e9787 0x2f1e24180c30925 0xad25e4c4bb16f1) (w 0x25fc3cc4bcb8196 0x19d25e7c98f179b 0xcfc5e74bd18d42 0x1e725e9c279179f)))))) (q (q (q (q (q (w 0x2f4c443879d85c2 0x2a424f427984f2 0x3b408b4bd38912 0x11a6234852497ab) (w 0x2860508489093d 0x12263d1874d0a41 0x1cf25ebc0110f0d 0x2a40944bd98022)) (q (w 0x1fc40034bdb82ce 0x1fc6208871b00b2 0x2f764c789af0c6d 0x2f7e36e87a5131d) (w 0x263a520c3151481 0x2f8e3d58be19316 0x6ca5f2c5a70c45 0xa445db41b38b4e))) (q (q (w 0x2f9e0f182c8976f 0x12925f4c17b09b9 0x4842654beb877e 0x2fbe1878b3897db) (w 0x292a5f8c3d10f0d 0x2fa426b4bf38196 0xe241f383a697d3 0x2fde2cf85ee97eb)) (q (w 0x2d9a5fcc80909b9 0x24125b3c33f061e 0x11f424e4bfb896e 0x2ffe0688ba297fb) (w 0x2eda600c1550319 0x279c3854bb785c6 0x300e04a89568e17 0x30164c78a8f0a3d)))) (q (q (q (w 0x18ca243c4870939 0x29021dac3b50ec6 0xac23b1c7a50cd6 0xb9450349c19382) (w 0x2f7e18d829117be 0x2382603c47110ed 0x14dc32c4c098a52 0x302e23f84908a6f)) (q (w 0x19e2385c70b07c1 0x12244c746738ce6 0x303654785228913 0x303e1c58435074d) (w 0x71e29a81c70a95 0x2e8a547ca8f0c41 0x2b5e399872715ae 0xc7618e85a30c45))) (q (q (w 0x2dca2d1c33f17b9 0x16745c84b73861e 0x247433a4b918746 0xa4418c8bca923b) (w 0x1c8602c87209797 0x11a5eec5310e01 0x1282608c6810cde 0x27e2609c0370066)) (q (w 0xe8451349f9836a 0x305e1a68634982b 0x306604a80930be1 0x1a9a60dc92f0d1d) (w 0x18ca60ec7ad0a56 0x30865138c1f9396 0x29f2611c9750929 0x6d455c4c2585ca))))) (q (q (q (q (w 0x309e36c892f1573 0xdc2503c2e3140d 0x25f43544c2984f6 0x30b636587a49857) (w 0x30be3cc86f10991 0x27aa618c1210295 0x8d410b43b38766 0x11fc26549eb832a)) (q (w 0x44009803a9867 0x169c1ca8916986b 0xa4c29f85410b4a 0xabc06280bd0bfe) (w 0xb8c36b8755056e 0xbac1024395864a 0x97c15f4c3783c2 0x5b447e4c39857a))) (q (q (w 0x5dc07b4c3b88a6 0xac44ba8492987b 0x17ba61fc31b12eb 0x97c12d89b70eba) (w 0xf74501475d8b36 0xf76294859b0bda 0xf761ee859b15a1 0xef24dfc59b137d)) (q (w 0x280c229837b09ee 0x166c60c86610e12 0x18d43ae816d0a52 0x18cc22983dd006e) (w 0x5b62cd8ad1137e 0x1dfc31183670bdd 0x15243af8a731316 0x14a44df863502da)))) (q (q (q (w 0xa4c380416d8b36 0xca45f243dd8a5e 0x1d760d789148653 0x245629782930d4d) (w 0x137c0af843700d5 0x306c29e4be589b2 0x310e1ac83029883 0x14fc622c5ff055d)) (q (w 0x1df2623c7550dae 0x312e52c8c498ea6 0x311a626c52b0a7a 0x313e19282e1036a) (w 0x314612e81970429 0x2b9a629c3150f25 0xc2a62ac28f064a 0x1b8262bc305048e))) (q (q (w 0x1b82494c2bd1252 0x1d5429e4c598e02 0x11fc5084c5b8f3e 0xce462c82bc98bb) (w 0xee41dd88fe98bf 0x318e2b1840298c3 0x2afe2508abf0a9d 0x632523c1b7148d)) (q (w 0x5cc3214c6582ea 0x31a6336879898cf 0x245a635c59b0035 0x32c636c3a30736) (w 0x31c64e9852098df 0x46c08b81710319 0x3245278a5a98e7 0x199437d4a4f88fa))))))) (q (q (q (q (q (q (w 0x14b429789168ccb 0x31de171874298eb 0x2f56014802717a9 0x254415985fd1845) (w 0xa2a611c1b50742 0xac102820904ca 0xaca63cc063004e 0x19425bfc1b516fe)) (q (w 0x63263dc52d0a5e 0x9c08d811701d6 0x22a63ec0610052 0x44263fc5d10b9e) (w 0x31ca640c0d1030a 0x320e0308029004e 0x319e6328c670319 0x25bc38085390921))) (q (q (w 0x321e4c58621190b 0x22a644c3450575 0xc54311408b8bbe 0x9dc23385f29917) (w 0xece28283b2991b 0x12ba282c27b0bdd 0x5245254c8f8972 0xdcc0a28a4a9923)) (q (w 0x10bc52a4c919922 0x2cae1a78b2a9927 0x30fa5d0c33d1741 0x161c1854c3f8192) (w 0x127a64ac13909be 0x282c3a04c9781ba 0x30fe23f8c3e9933 0x299a64dc37d081d)))) (q (q (q (w 0x35415e4c9d8a52 0x1b7c15f40d586a2 0x3245bf4105820a 0x3243958a1286a3) (w 0x2dfe3cf89ee8e57 0x32861588c9f8dae 0x1e24651c3250192 0x3400580090c0a)) (q (w 0x1e1c3e4828f05aa 0x3296006800b0012 0x196261dc6551875 0x5c407d4ca78736) (w 0x9c00481170236 0xc1439d41718052 0xaf40be83391953 0x2406880fb02ee))) (q (q (w 0xa3c16a800d0016 0x287a655c7c90936 0x44a50fc2d50672 0xc8c5cc4cad830a) (w 0xd0c06e82bc9733 0xc22657c28f05aa 0xc941b84cb1845a 0x32d62808a769967)) (q (w 0x1992659c1f11965 0xd6c1854665864a 0x9d41b24cb7844e 0x22e2ee808a9973) (w 0x2c00486050f0d 0x114c2a44cbb801a 0x1163398044997b 0x317a339c2270615))))) (q (q (q (q (w 0xcd262fc28f05aa 0x33061828cbf8c8a 0xbbc1928a9f0e79 0x12ec3028c7d0f12) (w 0x1f2414782d50fce 0x1f0c004800d0016 0xc346544c7d994a 0x2c0048373143e)) (q (w 0x32a63e482d5001a 0xc1419a86450f0d 0x184006800b0012 0x170c3274cc380c6) (w 0x18144c78788998b 0xe4c11a8916998f 0x2b7c0cd82f7073a 0x1bac3358c9114aa))) (q (q (w 0x1e9439386d70d4e 0x744c7879f0f32 0x11f418787bd0f6e 0xe4e30287888337) (w 0x2a3415e80db0336 0xb54006800b0012 0x1f443e48339051e 0x31f43ea87e7097a)) (q (w 0x331a0cdcca50f86 0x1f9c0cd86e11316 0x66e006800b0012 0x19940688cad143d) (w 0x1cf465d87891592 0x66c0b887e705de 0x9c006800b0012 0x1f0c14782d50052)))) (q (q (q (w 0x1f2419c8c7d194a 0x5cc0b78ca882e3 0x1e1a0cdc185031a 0xe76006800b0012) (w 0xaba332c0c30cfd 0x2dba33fc321144a 0x66c0894a258642 0xa401382bd01a2)) (q (w 0x1f0c14782d500c2 0x319a0cdc7c9194a 0x6340b9816f1982 0x190a5b7c06300c2) (w 0x1efc0be8cab197e 0x1f54031806101f6 0x319e1ce800918fa 0x32a608986130221))) (q (q (w 0x1f0c014802718ce 0x1cec1ce8b6f194a 0x24006800b02e2 0x22c2758c9898cf) (w 0x18643e8864308fa 0x3ec0898111097a 0x32943e18029004e 0xe745b78c7d0faa)) (q (w 0x3400581710e76 0x319c37386ab0012 0x5dc66186428117 0x5c439d8c7d0f7e) (w 0x22c004800d0016 0x1f0c01480271952 0x1cec1ce8b6f194a 0x24006800b02e2)))))) (q (q (q (q (q (w 0x186623885f08117 0x31fc00d87bf8502 0x1cf4006800b0012 0x44425e82ef0fa2) (w 0x22c1ae80fb0226 0x2dbc63386e50f02 0x240b8873b073a 0xa4013800d0016)) (q (w 0x22e63e8ca50f86 0x1b8c0b8c7ad13e1 0x1b963938a54873b 0xe8431c8b6f8f5a) (w 0x32943e184bd0fa2 0x1fbc27b87c9068a 0x1e1c63e87d50116 0x319e006800b0012))) (q (q (w 0x1f5404589f10fdd 0x1f2264cc7c918fa 0x1f5404587ef073a 0x19ac0cd439d98fa) (w 0x319c1ce8c990f66 0x1f2404587ef068a 0x66e23f84928117 0xe7614d84830e01)) (q (w 0x1f2612f825906e1 0xb42633c1eb05a1 0x262c37c4c7d8386 0xa041928b089933) (w 0x9c613881ea9613 0xa2a652c5f50c85 0x119426b426784ce 0x32ae23e84a09953)))) (q (q (q (w 0x9c015855f186d 0x2cb45d14c378116 0x340768c76965b 0xb4c165800b0012) (w 0x192463c4cad8116 0x34465687d5165a 0x2cb6169808b0596 0x3430289ef0f11)) (q (w 0x31e63f3800b0012 0xb1c08881730319 0x11f41db8abe858f 0x34407681c30faa) (w 0x14a404582cb0592 0x8142b28266995b 0x18c013802b03fe 0x3b45be87d48057))) (q (q (w 0xb4c04582cb01a2 0x1f14163802a80c7 0x184014802705c2 0x2f52015c2d30116) (w 0x3463b42c78976 0x22a5eac00b0012 0x32b43e842c7858e 0x2cb461b85690e82)) (q (w 0x18c17087ef0f8a 0xb4c006800b0012 0x1ccc3f38bd50056 0x632015cc790f3e) (w 0x22c030810913ee 0x1214276849e80c3 0x426323864280c7 0x1a0a3f3c3370595))))) (q (q (q (q (w 0x3443f349f78692 0x148464087c28fcf 0x9c27b8a1316fa 0x18045084a138052) (w 0xb1c3a18b2d9946 0x1ccc3a68a130f1a 0x27bc3cf87a30e4e 0x2c004800d0056)) (q (w 0x2c004800d0726 0xd645db87cc9427 0xe4a3e6c08b066e 0x1a644b78393965a) (w 0x1f3416580d10206 0x22c01580c90316 0x1fbc0058009001a 0x31fc3f147cd9426))) (q (q (w 0x2954393879f13ba 0x3a43028789064a 0x1f543e881110742 0xb1c64184bd00c2) (w 0x284c3f787cd0f86 0x340458029004e 0x19d2013c00b0012 0x140424f40299732)) (q (w 0x4460e1820480c3 0x1e1a13bc27706e1 0x340058009004e 0xa541498650804f) (w 0x2542163c7b7003a 0x1ede0da8c230bfe 0x1362030c48500c1 0x9cc0f547cd827a)))) (q (q (q (w 0x1f563998b7c8fa3 0xb423f1c16d0035 0xb1c33a47ef81ea 0xa4457342c78736) (w 0x31f42a54a13861e 0x308e176878697ab 0x12ba61bc3d70969 0x13b424e4c778a1a)) (q (w 0xada63cc3b7090a 0x1e1a63ec321036e 0x24045802705d6 0x1f1463fc00d0016) (w 0xb1e1d182c68f8b 0x34004800b0725 0x9c07e81ef05e2 0x1eda1c9c02b0f8a))) (q (q (w 0x15024bdc3a112f6 0xadc2ff8323058e 0x1cb449786dd0566 0x1f140da83930e52) (w 0x32401587bd003a 0x1cf413e8244803b 0x31f436a86f918fe 0x2c004801d0642)) (q (w 0x76064802b001a 0x1f0a015c3371671 0x24013801d1846 0x26045800d0016) (w 0x11f4005c0c912f5 0x6bc14982b2801b 0x1e2c56e873a803b 0xf401d828f0522))))))))) (q (q (q (q (q (q (q (q (w 0x114c24f40278012 0xe6c3ae408b8942 0x13dc28f427d8746 0xe4e1a48638858f) (w 0x14c4353475d8a0e 0x1f0e0a8813c8f7b 0x31523e2c5010c65 0x54c1834b3985ae)) (q (w 0x19c40244c2382be 0x62c00e81071776 0x1fcc3dd8c558192 0x247e004891e98ff) (w 0x1aa486c0091219 0x24490406b8012 0x16d600485b49243 0xfa2d6c0090b59))) (q (q (w 0x2440f403f8012 0xf6004803c903f 0xea041c0090105 0x2403f403b8012) (w 0x206004808080ff 0x2eb25cbc009172d 0x2461a4bad8012 0x260048be4986b)) (q (w 0x1a0a243c37b090d 0x11bc1634be584fe 0xa3c16a82ba9903 0x32761478c9c9907) (w 0x44009800f0e85 0x274c52547439056 0xfa656c0cb173a 0x2bdc44c4cbb878a)))) (q (q (q (w 0x4c3c54af79156 0x32fe4198011001e 0x15021cfc5a5073d 0x31163aa86d7188a) (w 0x4fa245c48b0919 0x1ab43d8413f82a2 0x330614a8916891b 0xb2a661c2290b11)) (q (w 0x15d2138c2cd04e2 0x2cc07d4cc78b1a 0x1e4664c11b0232 0x2a92665c099012e) (w 0x312429e4aa58b2a 0x312623883a10bda 0x2bf43be898b1559 0x333609d84dc95fb))) (q (q (w 0x2ad2667cc9906e5 0x29cc2a44cd188fa 0x23ee2c788fa99a7 0x11ca66ac59b1405) (w 0x1c842394cd78e3e 0x33662ca853e8e43 0xb2a66dc13b0611 0xdc20fcc2d103f2)) (q (w 0x2dc26c4cdd8476 0xdbe1b78a3499bf 0x135a51fc0c9147d 0x11342f64ce1883e) (w 0x35c283849e889b 0x338e627879e81af 0x69c1854ce5920e 0x2f9613d8be499cf))))) (q (q (q (q (w 0x33a63f9808d0f76 0x46c08c80b30199 0x16e04c809700b6 0x23f204cc6530e61) (w 0xa3c15840b38a0e 0x194e4c589088a0f 0x1242675c4f71329 0x20e41d08ceb0e46)) (q (w 0xd141778ccb097a 0x332e41e847d1066 0x296c0b8c73302e1 0x13dc23e8ccb1056) (w 0x35241ec833107a 0x11bc2358ce9051e 0x19ac5ce852506ea 0x1ec43d986e30e9a))) (q (q (w 0x62c1a289ed0f5a 0x7bc63f40d585ba 0x296e36b869b0e4e 0xebc25a8cdf01ed) (w 0x296c23883a107c2 0x3f453280790e1e 0x255a52dc83305ba 0x8e413d85270646)) (q (w 0x1bec3a4837306ea 0x13f4278884114b6 0x62c16e80d509d6 0x1ec03c87bb00fa) (w 0x20cc1a287f3011a 0x12ec02d4079907a 0x20f403c882b05de 0x29f4415405b90a2)))) (q (q (q (w 0x80c10381ab05de 0xb541478c830386 0x1b8c36b809b012e 0xd143d685651066) (w 0x18d402d884d1066 0x16e4288833068a 0x27b203cc38d07ad 0x72c3b0407b89e2)) (q (w 0x18d442287ad0a52 0x2a74483407d8b82 0xb6c0da828f064a 0x20cc42a805b105e) (w 0x3563d38a58811b 0x1654426807d1091 0xd1442a808d0b36 0x2874419805b105e))) (q (q (w 0x1eb43998ba280b7 0x72c4d0854a80fb 0x19d2046c3450a52 0x27bc42a47618b3e) (w 0xb8c59647a78c0a 0x25ac51d89cf0f77 0x21543cf87990e4e 0x6a23d3c6050f4e)) (q (w 0xae43d347f38382 0xe4a02dc85100b6 0x13ec234439389fa 0x8e611c828288d3) (w 0x13dc23e80990939 0x1e9e07c82708133 0x28d2415c4f70e49 0x1e040fb8b950a76)))))) (q (q (q (q (q (w 0x1d243a586b90e1e 0x62c14084710a4a 0xeaa021c04305ce 0x1242419c4010712) (w 0x29d431c483d964a 0x273e1478b3292af 0x26da4c3c987057d 0x286212fc63504be)) (q (w 0x16342f6877f0eaa 0x212450cc4710a56 0x21262e485d3109a 0x216252dc3a119a9) (w 0xafa424c05b1092 0x20cc2014a65851e 0x25c02f855d142a 0x212441c8851013a))) (q (q (w 0x17e02d88590ba6 0x100a419c59b1079 0x6d441748498ad2 0x100c4288a158ad2) (w 0xe444cc809d012e 0x14a450288390a7a 0x215402f88450b36 0x2a14417409d943a)) (q (w 0x21443098a150412 0x25c5028839013a 0x6ac2cd85290136 0x215402f88451332) (w 0x170c02e4097943a 0x285a02ec05b10b2 0x1924552805d0ac6 0x16c42c885510a2)))) (q (q (q (w 0x213402f88450a52 0xa0a02eca1d012e 0x17e1b9837704b6 0x2ce204bc4d50609) (w 0x2a94426409b8b36 0x16e02d88590b36 0x215402d8a0100b9 0x54066405b943a)) (q (w 0x2760ec82c880bb 0x96e4b787531079 0x2b521fdc9a707f5 0x14a4502482f88fa) (w 0x20f627d86329073 0x211606482d90561 0x2952426c3590591 0xb54543485192de))) (q (q (w 0x1cb242cc32510ab 0x2df4464469f8d3e 0x445cb49a791ea 0x26b602d89ac940b) (w 0x285644181e111b9 0x285e44c8605112d 0x1d0250ecad51115 0x16c008800f0026)) (q (w 0x2a1e05b8c3c94eb 0x2d3203cc45b00f1 0xe045a24385870a 0x28961708a24953b) (w 0x284a552c2e31945 0x14ac6634a1385c2 0x2cb63ed8b7a964b 0x30fa16cc2d9149d))))) (q (q (q (q (w 0xd45bb4a4f8522 0x2d1631882789667 0x9f25a6c03718c1 0x19c273427d8046) (w 0x2242f144e589ca 0x166452344e78bc2 0x178e2b988008bc3 0x313216cc28f05b1)) (q (w 0xb941a848018b1a 0x291e23e8b4286a3 0x23125a1cc4f10f9 0x16542cd88c30b86) (w 0x281602d8a0496ef 0x3a45bdcaa510c5 0x21725cac88d0596 0x3d40758b97954a))) (q (q (w 0x28125cacb95095e 0x12c1034c3d84e6 0x166c1708ae6987f 0x2b9e4628879064a) (w 0x12b2626c39107fd 0x144c321860b08c6 0x30d430982cc98c3 0x44009800f103e)) (q (w 0x16c1b0835f135a 0x328e0be893c98ff 0x21ba663c4bb10cd 0x10e41d54ccb976e) (w 0xf6466fc3ff0802 0x1f6455a80171176 0x184c30882ed009a 0x14a416482d105d6)))) (q (q (q (w 0x1814464847d11be 0x1e223ecc05b09d6 0x16c0088013001e 0x33ae5a6849c99d3) (w 0x3054442814f1175 0x53c4374ced9572 0x2edc44288bb19df 0xd644558a131892)) (q (w 0x33c619b858d0a52 0x62c49686df0205 0xb5414780d90192 0x273c676886e8dbf) (w 0x180c34786e9125e 0xa3c19b852908fa 0x33ce1e384ac925b 0x9d42f24cf58a26))) (q (q (w 0x22ec25b8cf519ef 0x285c49688c91892 0x163446f852919e2 0x24b630288ed11ce) (w 0x33b4678ca1110dd 0x1a3c354892f12fa 0x3cc09f4ced88fe 0x22ac1688c430616)) (q (w 0x33b414782911132 0x4fe321850b11aa 0x21bc0a78aef1109 0x22aa577c28f05b2) (w 0xc341818c43861e 0x2bbc45d4ced8c0a 0x285c5598ced076e 0x4fc46487d908fa))))))) (q (q (q (q (q (q (w 0x11942f2826f04e6 0x1634496864309d6 0x237c476852911ce 0x1c2c505413f8c0a) (w 0x11f41db83a108e2 0x24b667788848e17 0x24b2577c28f14cd 0x1fa455b89cf05ae)) (q (w 0x24b614788531042 0x33a40b08bc71201 0x25bc2ed85d9136e 0x33b642987e90e62) (w 0x33b45d189370a95 0x14a442987e91266 0xeec1dc868f09d6 0xa3c29484eb15de))) (q (q (w 0x28842a44aef88fa 0xedc1d084711443 0x1e4c442814f1176 0x22ac36f830f10de) (w 0x9d42ec8ce906ba 0x14a45778643066e 0x28862948a208dbf 0x34446a847f18bd)) (q (w 0xebc25684b10a16 0x22ec1d084711442 0x2edc43784bb029e 0x33a2510c5290672) (w 0x18143218c610a2a 0xd7451088aa95df 0x176c3028aef19d2 0x181436f88c90bb2)))) (q (q (q (w 0x317e1ae8c429443 0x18142ed8aef19d2 0x24cc2a54ced8bb2 0xb5c0da82af0db2) (w 0x33b451088850396 0x14a414786df1192 0x176c57746df8c0a 0x22aa510c5d918fe)) (q (w 0xc2c16986d515be 0x26dc0d382cb0ebe 0x70c0f5817f02f6 0x190c2ec87d919d2) (w 0x1b7c44c85db1442 0x6d409f88df11da 0x2dca676c605110a 0x22ac1708797134a))) (q (q (w 0x2214676833706b2 0x23b409f86df1132 0x33a25b9c60511be 0x176c30283610bb2) (w 0x17640bf8c3c99db 0x33b432182c90596 0x2c5c6214ced85d6 0x190c2ec87d903d6)) (q (w 0x2dcc18685db1442 0x4fc36f889919da 0x288630288df11da 0x2dcc51083591885) (w 0x4fc36f889919da 0x4fe30288df11da 0xd7c36fc5cf19d1 0x2ada510c60506c2))))) (q (q (q (q (w 0x180c1dd83b90dd2 0x22ea5b9c47d14ce 0x24ac37483b9125a 0x232423e8603193a) (w 0x174467484470a26 0xcdc29484eb0302 0x7441cb492d851e 0xaec0d781b70186)) (q (w 0x25f442a8b990562 0x1aa427a86dd0dd2 0x1fa423e8b730c06 0xa3c29488531042) (w 0x248c1584ced85aa 0x12ec1d7886f0192 0x33b446484af096a 0x33a40b0817d05aa))) (q (q (w 0xcdc49682750b9e 0x14a45108a17051e 0xd6c36f49238c0a 0x248c62f830f1156) (w 0xc1462146df8c0a 0x69c0f54923861a 0xb2c496c2eb0616 0xa4444c88ab0fb2)) (q (w 0x33a40bd817f051e 0xb4c08a47d98c0a 0x32c13e84bd055e 0x29545e3886f0176) (w 0x1b744be8a111496 0x248c3ec86030d52 0x5ec23e892b1176 0x33a4464817f02ea)))) (q (q (q (w 0x11942e884eb15de 0x208409f86df0c86 0x181446f852910a6 0x2e8c49b89b6827f) (w 0xeec1dc89330e62 0x14a464e868f0e02 0xcd236fc28f08fa 0x12c08b47d982b6)) (q (w 0x63e0c6818f02aa 0x248e06482e31435 0x248a50dc1dd0591 0x28864378a110d3e) (w 0x2bbe0c58c711421 0x23225e2cbc51511 0x129606880eb094a 0x1294257849d1191))) (q (q (w 0x232407584ae894b 0x284443784a509da 0x1d7c3b2896f0d56 0x118c2ed854919d2) (w 0x2ada252c3af08fe 0x12944734ab78736 0x11fc294828f178a 0x34451044a5875e)) (q (w 0x288623f84af16f2 0x22645108ae31191 0x11fc29483af094a 0xb844e28748894b) (w 0x119c442851f0502 0xffc1fc80410096 0x29545e3839104fa 0x21bc65688531042)))))) (q (q (q (q (q (w 0x298444249c58e4a 0x6142338b1507f2 0x18c290851f01a2 0x25bc4f3892f0e8e) (w 0x21bc4e287230e52 0x13b449587251176 0x181425284ad1192 0x54c21f84e8894b)) (q (w 0x271619984df09ae 0x11e2510c47d15b5 0x13a2219c4550866 0x137c26b81530876) (w 0x13e4599443b8866 0x279c2a7849d12c6 0xb840fb86b512a6 0x9f402588850502))) (q (q (w 0x29545e3886f0196 0x20843f48a111496 0x11f4020852910a6 0x10448787228083) (w 0x14a446483d906f2 0xc0a020c3af11be 0x243e1ad84558446 0x33a409e8a618072)) (q (w 0x12bc1e18177016e 0x2cdc0a984630082 0x2e92020c4df09ae 0x285c43782d50672) (w 0x3d4075830f0522 0x161c6118ce91156 0x13a4211863f0bb6 0x182c2578605086e)))) (q (q (q (w 0x33a42ed84229887 0xcd44874c5f82ee 0x317c0338069027a 0x5dc05b8ce90072) (w 0xf642578c4309b2 0x100c020845b071a 0x235421d89c507f2 0x182430588ed094a)) (q (w 0x4fc32488df0c7a 0x6bc48c40418c0a 0x167c2ce84a58902 0x2b644a88bc70932) (w 0x1c343a9896f04b6 0x232425683af07c2 0x22ec1d084711442 0x182c476863d0082))) (q (q (w 0x214c294813f0c92 0x181446f87e91042 0x241c669879e8083 0x243e2948a5a827f) (w 0x4fe2cd8529027d 0xe843cf870f07c1 0x4fc459890708e2 0x4c40f49198b36)) (q (w 0x1fac66185db08c6 0x20e445b4ad980b6 0x246648c88db1887 0x30d262fc3af0082) (w 0x100c1e383c314c2 0x4f42218ad918be 0x2dc0a98b3709d2 0x10ec26f84d702ee))))) (q (q (q (q (w 0x18240208605138a 0x1112530c05b095e 0x33d422b83cd0752 0x11ec2de844488af) (w 0x2b6663f8be68b7b 0xfa61f483ef0889 0xfbe07380cd0235 0x30d440f8ad901ed)) (q (w 0x17b446d4ad980b6 0x29cc3c08ae90a92 0x176c310879f0f42 0x14a466a4c5f8082) (w 0x334e3dd886698e3 0x334c676c5290a79 0x18843cf87550e4e 0x317c23384450722))) (q (q (w 0x6341f78ad9001e 0x10427284af0c1a 0xfbe02d80670c0a 0x29cc56cc9bb19a5) (w 0x3ac310879f0e4e 0x16f41e183e907de 0x139425783af08ae 0xfa60208a610c0a)) (q (w 0x29cc3938ad90081 0xc940da885487df 0x12c4dd889110fa 0x1b5c53983ef16f2) (w 0xeac20180411232 0x24641e383c308f2 0x18843cf8609075e 0x30d21f4c3e90082)))) (q (q (q (w 0x217a22bc05b001e 0xb5419c82b10192 0x2bc45ca83251592 0x160c18584e58dae) (w 0x5f407a80eb02ee 0x160e25780d10936 0x176c2c1846308ad 0x18843cf83e90b72)) (q (w 0x104257860d0c0a 0x115c07583ee87d3 0x12bc02087eb0bb6 0xb7419c8a4087df) (w 0x3d407584e48b07 0x161c2ed830308ae 0x19c03483350c7e 0x116c1c684250842))) (q (q (w 0x12bc06884ad0936 0xfba212c9ef0f3e 0x1e7c21283e908c6 0xebc302860d13de) (w 0x190a1f4c041095a 0x4f21f7c05b1946 0x13641818425816e 0x19c0348437066a)) (q (w 0x115c2ed826f0846 0xb54100885489cb 0x80637186d7064a 0x16f64f98af1172a) (w 0x1e7a48cc59b114d 0x2bc45ca898f0402 0x19414585bd1232 0x10642c384e90616)))))))) (q (q (q (q (q (q (q (w 0x5dc2f2804d09b2 0x139404280f501d6 0x34424d80410c7e 0x100c1c6845b0c1a) (w 0x182421d8a6100f2 0x12bc1f783e9138a 0x80602d8605095a 0x4f21f4c06509d1)) (q (w 0x139626f84d702a6 0x22222dec1b510e9 0x229c43a88a30136 0x298663486209483) (w 0xb545184ad988fa 0x2e5648282009463 0x279261ac4370845 0x33be1d08c5f876e))) (q (q (w 0x204267ac1e50351 0xc0a67ccc8b135e 0xcd41814cfb849a 0x33fe23089ac99fb) (w 0x2fb418f851d0295 0x252420781250182 0x1b0c3818bb90caa 0x11ac12b8c0311fa)) (q (w 0x17bc1cd8195046a 0x3354516853f0bda 0x1d543d185950a56 0x1e6437887810f3e) (w 0x1e843b789471286 0x12dc5ca40c19412 0x8d654a8a088297 0xc7e38087ab0c75)))) (q (q (q (w 0x280a54ac3a113c9 0x26bc6454b958a56 0x12dc03c4d019576 0x5fc0c082ca9a07) (w 0x4dc580807e9a0b 0x34261758b049a0f 0x342e66a85fd15a9 0xbbc5984d0d8742)) (q (w 0xeec2d387209a1f 0x189416383a30292 0x2954525849d0c42 0x1c9c399898b0e9a) (w 0x11f43d687ab0f62 0x2e2163c4f71256 0x1b943cf472182fa 0x3446078807e8dcb))) (q (q (w 0x1a02689c6c10ce9 0xdc268ac6750a0a 0x136268bc32704fe 0x159c61f4d1982f2) (w 0x346e0998308987f 0x109268cc1811a31 0x3cc168442582ee 0x25762b0895c9a3b)) (q (w 0x108622d838d0841 0x347e49987af1475 0x4400780130e75 0x9fc5fb4d2180b6) (w 0x1624137822a97ef 0x255e4ab89b68457 0xaec0f98367055d 0x1d6c48986bf0dba))))) (q (q (q (q (w 0x14a40da85410ea2 0x16ba1b3c2d70396 0x54c21245af8302 0x137c4b484d71a47) (w 0x155a693c45f1a4b 0x328e02d82cd1946 0x2f6602d801317b1 0x12b425a84b901ed)) (q (w 0xfe425e804c9a53 0x34ae02d855d07fa 0xb42696c34511dd 0x165441c4d2f987a) (w 0x19dc1498a249a63 0x14445754a258caa 0x2f5a575c05b0a1e 0x2dc25ebc05b0026))) (q (q (w 0x9340df4d3385d2 0x33662958cd89a6b 0x34de33c811f0d09 0x1aa536c2e914d9) (w 0xc0c18282210266 0x120c4804d3980b6 0x16c48f4d3b8902 0x243602d890c923f)) (q (w 0x24f2035c05b00d5 0x16c027493d80b6 0x13602d804c809f 0x16d2490c05b1241) (w 0x16c2d645b580b6 0x2bfe02d8afe8b5b 0x4a545c05b1515 0x16c007401380b6)))) (q (q (q (w 0x4602d8010801f 0x225d6c05b1759 0x171c007400980b6 0x874181405b8b8a) (w 0x33761208cdc9a7b 0x2aa255ac5011569 0x34fe2958a2b0b2a 0x1a0a6a0c3451119)) (q (w 0xcb40354683880e 0x8940084d43865e 0x2a0e5418816844b 0x2da61d08b6914a1) (w 0x132597c32d165d 0xaba6a2c2ed05d6 0x1aa4d2c371134a 0x136426b81330832))) (q (q (w 0x17442e784569a8f 0x2a2e54584b49a93 0x352e2ee85df08ad 0x81c10282490515) (w 0x353e32786429a9b 0x3546340866f0091 0x4c00780110f19 0x31e0638c029aa7)) (q (w 0x145407a85550969 0x172c2e684569aab 0x3c00987829aaf 0x356e61e85569ab3) (w 0x1fba6aec32506e5 0x3d46a547ef86c2 0x35861e8803e9abf 0x358e1b080e9059d)))))) (q (q (q (q (q (w 0xb426b2c1e112b9 0x358a077c36101de 0xd840094d6385d2 0x30b417c4d6786be) (w 0x35a618d8c8b185b 0xc2c2d782470459 0x1634625424782f6 0xccc1fe4d6b9572)) (q (w 0x4860908b5a9adb 0x1121a9c6f306a5 0x115a022c1890316 0x12b425783d301d6) (w 0x2d6e07884b48de7 0x22fa14fc29f0cd9 0x35be52a849108fe 0x2f1c24c84a50921))) (q (q (w 0x14c45e244a592a2 0x35660088d58978b 0x7d26b8c1c90a95 0x3ea0fac1b505c2) (w 0xaea07dc177016e 0x56c18449019202 0xcbc0354d738266 0x35d619984d6865f)) (q (w 0x30844734d778a1e 0x18ba6bcc8ed11ea 0xbf43038d7b8c9a 0x35f66bb833309ba) (w 0x139a6bfc4f7118d 0x23ec4724d819986 0x29544654d8391d6 0x14f44e58a3a9b0b)))) (q (q (q (w 0x23d446488e70b1a 0x15746c04d8791da 0x35dc00c83330752 0xedc45b4d779afa) (w 0x13dc4624d7d91b6 0x26c44d4d8191de 0x230204dc88711c2 0x13dc4644d8989ee)) (q (w 0xa3c1b34d8b91ea 0x237c442889906cf 0x23146be89e49b1b 0x2a0a6bec7eb11b6) (w 0x178c4724d8f8396 0x255c46e4d918eaa 0x1fcc19b81c311e6 0x135c18084eb0a1e))) (q (q (w 0x1a42ad856709ba 0x641d583330752 0x158c1d44d939aee 0x35dc00c8d931b2b) (w 0x270e57489c29aef 0x23c431a89cb0bc5 0x272e479833711ca 0x4f41b1850f09b5)) (q (w 0x541d5833300ce 0x35dc04480870032 0xfd41f384ac9aef 0x365e23e889e9b27) (w 0x21aa6ccc47d1189 0x3326cdc8a7176e 0x55608b811902aa 0x14f26ceca2711cd))))) (q (q (q (q (w 0x36744764d9f8fd6 0x9e44544d9d9b3e 0x368613c88aa9b3f 0x228c6d1c16d114d) (w 0x36846d2c279115a 0xd841af80109b4f 0x5409e84dc9b53 0x6040bc84da9b57)) (q (w 0xccc0338dab09b7 0x205a6d5c0190756 0x20140e5875112a6 0x23d447088e91136) (w 0x20044724dad910e 0x15742b088eb1106 0x330c4e548018ab6 0x193417e862e9397))) (q (q (w 0x6a40e0856709ba 0xd6c11189ad1396 0x23b24e5c1810022 0x36be3f588e70b1a) (w 0x18dc3d687551b39 0x13ac5748dad1b3b 0x272c2b487f29b5b 0x444d682231002)) (q (w 0x1a466184d70302 0xe441d583330752 0x20066d58d770032 0x272e1ad835d0021) (w 0x33626bbc2230351 0x203459c4dab8eaa 0x2ce644d888711c2 0x36c61f383890751)))) (q (q (q (w 0xea41d680170f51 0x36d60b688ea9b67 0x23d4470880d1071 0x23e46454db7917a) (w 0x188e3f586229b73 0x36ee473892711d9 0x36765748d9d1b6d 0x23c4463847d1b05)) (q (w 0x36f63d08c8a9b07 0x14f4620892f1b2e 0x37062b38d9e9b7f 0x1d54472892711d5) (w 0x249e47986370f5a 0x262c4728a0911e1 0x23cc31b87ab1b87 0x2bf44774dc589d6))) (q (q (w 0x2bf647488bd11ea 0x361e473852b1b0d 0x4c00787a90755 0x242c6e3c4dd0f53) (w 0xccc26d83630666 0xb5444b490b84ea 0x372e0e588169b93 0x4ec308803b04e1)) (q (w 0x11940094dcd89ba 0x22e466888c69b9f 0x94a6e8cae911ba 0x374e03581bd837a) (w 0xfa07cc0b701f1 0x3c40f4dd5879a 0x37662848dd78026 0x227c45384f71841))))))) (q (q (q (q (q (q (w 0xe2c0414ddb914a 0xb0c08d4ddd95ca 0xa445344ddf8226 0x37865a2889e94d3) (w 0x378e454829105f1 0x12d425684bb150d 0x379e1488d689bcb 0x1176007845d1999)) (q (w 0x37764988ddd09ad 0x23cc4788db511b9 0x158c2ae85e89b6b 0x4c1d480830f0e) (w 0x135c13a864108ca 0x200419984db199a 0x26c47744db9216 0x54c0bc813c8137))) (q (q (w 0x242e5748a029003 0x29544634a039b5e 0x37ae3ac897d1bd3 0x19040c0827506c5) (w 0xb400b880109be 0x137a320c4db0666 0x2006043817915ca 0x237c47687931109)) (q (w 0x137a3c9c8ab1132 0x1e4a6f6c4b3084a 0x13dc54b4793861e 0x23244f188de9bdf) (w 0x30aa6f8c8e71176 0x11f452a85310522 0x22a447288c711ba 0x37d623e88c89be7)))) (q (q (q (w 0x22a26fbc2791159 0x28ec44f4df9931e 0x37f623285e89bf7 0x17a26ffc17d08ad) (w 0x884700c589083a 0xb426d4e0384ea 0x381e28584ac9c0b 0x446ec4e09927a)) (q (w 0xd5c25685091c17 0x5f40c084b29c1b 0x2002707ce0d06ca 0x2a9c47a48018302) (w 0x173c0094aa791de 0x3712708c35b06ba 0x17140094dc5866e 0x38440c08dc504ea))) (q (q (w 0x384e4e286411c0a 0x220c46e808d112d 0x385e1aa88f31c2b 0x3346ef82f10f4d) (w 0x6400b8357031a 0x384470b8e0f06ca 0xfd470283891002 0xeb42b3855b07ee)) (q (w 0x190426d84e3087e 0x8842c442f19c26 0x384c49082f10f4f 0x38141c5864109b6) (w 0xd6c287801285e3 0x20044e28dc51bbf 0x23aa6e2c6411c0a 0x289e6f588e5144e))))) (q (q (q (q (w 0x38345134e0f9c0e 0x13441844e0d86aa 0xcb41b2826d095a 0x383c7068a271242) (w 0x19041c888011b8a 0xfd41788e050712 0xbc626d843f075a 0xc0426f81811b9d)) (q (w 0x37161c5858904ea 0xbc63208e0505e2 0xe9a658c3551961 0xbf46e94e0d8ac6) (w 0xa3426f81530602 0x54e00c835b1bbe 0x57c26f8cb11b59 0xcdc490806b0266))) (q (q (w 0xbf40328a6285fb 0x158c2b4855d02a6 0x136c21f8391075a 0x20041c5801905e2) (w 0x54e3208e051b8a 0xbc63128a0915f5 0x22a217ec55b0751 0x16542f1892f1b7a)) (q (w 0x115c16844db91ca 0x3c09e4641940a 0x14442878dc694c7 0xb465285d10666) (w 0xcfc4524dad82a6 0x371e19f88aa9b8b 0x303c1d3843f09ad 0x16f42958540874f)))) (q (q (q (w 0x7a41684dd3914a 0x146c0448c669bbf 0x540bd84250962 0x13741d580671012) (w 0x12c2633c02d0666 0xd2c5b94e05884a 0x23744638af105ae 0x213c4548883112e)) (q (w 0x23cc70287e5103a 0xf9c275815318ce 0x156c6d68ae90ace 0xeac19984dd00ce) (w 0xb46ba83a907ea 0x36b60da887298cf 0xb2401d81e308ad 0x282c45d4e0f8596))) (q (q (w 0x2f5a708c8c911be 0xccc5f44bd7801e 0x385e00a822a9c27 0x222270ccb8d05ed) (w 0x16c4044e1b868a 0x19c26b84dd17d2 0xb463383ab0666 0x319e2b383a880b7)) (q (w 0x360a70ec45f15c9 0xea46d883f51c0e 0x11f46204e1f8722 0x387670e84d69c43) (w 0x35e46d78cf91bb5 0x3e267cc4b111e6 0x77416482d105d2 0x388e0168d7481f3)))))) (q (q (q (q (q (w 0xfd426e842519f1 0xea41998db100ce 0x13ac01683910756 0x190267cce1f1c46) (w 0x16c67c40f981f2 0x2fa4112822a8c83 0xeac19980690b12 0x353a112c5d5005a)) (q (w 0x1fa67cc05b02a6 0x263c4534e1f826e 0x389604285e89c47 0x36d2713c1b90351) (w 0x16c320822519f2 0x19042ed8aea99f3 0x1f8c6ac4cf999f2 0x1f8e6748a750022))) (q (q (w 0x1f8a553cc09154d 0x1f7c44847e3801e 0x33e46da4e299146 0x89602d8641044a) (w 0x1ea2320c26f0b11 0x143c57284dd0bbe 0x367a3d4c02d1aea 0x1ea63d483a90ac2)) (q (w 0x33e64498c211129 0x237450b86df118d 0x21b236fc7e5109e 0x187c36f42d985b2) (w 0x13ac287850b01f2 0x33e45ea88dc8dbf 0x376c3d6834b14e6 0x2ba447989270c66)))) (q (q (q (w 0x137421286df1c0a 0xf9c1d5833300ce 0x1ea42b5856d07ea 0x13ac02d81530722) (w 0x16e112802d1aea 0x1a426e8e170279 0xb41d5833300ce 0xa5c3c2405b80b6)) (q (w 0x231c44b886d08fa 0x16a112c8a911e6 0x225202dc02d1c26 0x78c16846df8672) (w 0x1ea64c7889e8f0b 0xedc52a897107c1 0x8ec2f643e188e2 0x143c572423b8be2))) (q (q (w 0x3562493c4d909ba 0x32a24b8cd211022 0x2aec6fd4ae5883a 0x32a66bf88f297ab) (w 0x22b267cc33f1145 0x2d144534b5996b2 0x281422b82ce9bb7 0x381619f889c9bf7)) (q (w 0x188457d858f1c45 0x3a422b4e138c4a 0x23b44b988ba9c2f 0x2be24b9c8df1192) (w 0xf8444f4af98396 0xf8644e88a3114e 0x2312509c59b1425 0x1c9c52a88c118e2))))) (q (q (q (q (w 0x199a638c9ef0f3e 0x14a40da8e2b88fa 0x31c446f88851192 0x158c2b48e0718e3) (w 0xe441d48db107ea 0x1e5c43e4db180b6 0x38be302805a9c5b 0x36c4718c55d0751)) (q (w 0x226a6d8c05b1c5e 0x2384477888718a6 0x15746d34c53915a 0xea42b18e2f8ad2) (w 0x221a6d8cdb100b6 0x7a41644a139426 0x314e62988f49c67 0x237c442808d1131))) (q (q (w 0x20c03f87e29c6b 0x2243ee4e378102 0x16c3028db08fbb 0x36c632085e880b7) (w 0x225a6bbcd770021 0x1e7c5154e39868a 0x364647288f11b22 0x38ee00881e31aed)) (q (w 0x178a71ec2c71475 0x2b3c52a45e3929a 0x1e243c685290b36 0x23b24a6c7410036) (w 0x188c71fc88514b2 0x24bc3a987a10efa 0x39065748daf0a7a 0x2242721c2290615)))) (q (q (q (w 0x34b444a4e45868a 0x20404185e69a5b 0x392619285e29c8f 0x2a02725c1b51109) (w 0x2a060da82e1188a 0x393647988831952 0x190c28788230bc9 0x25cc4eb8df09c9f)) (q (w 0x163c5548b2292e7 0x225455c887293af 0x154c6bb4aa9851e 0x1e0a2a9c50f0f0e) (w 0x2c8e00d87791842 0x7966bb81e50021 0x13ac2a98b2308ca 0x33345f484d70382))) (q (q (w 0xea419980690ac2 0x154e02d83910756 0x154a4c9c9930c65 0xccc66642fd85fa) (w 0x1e1a2a9c05b0f0e 0x4e41854b23999a 0x175c2a982290022 0x16c0a982fd0baa)) (q (w 0x10d4099806a85fb 0x37422a9c4d709b2 0x2c8a6e8c4eb0a12 0x37c602d8ddd171e) (w 0x44c44b82d9118d 0x33407c80fb81f6 0x88c181830d031a 0x3874275850f0022)))))))))) (q (q (q (q (q (w 0xfd41fb83e71c0e 0xbf40a9856d0ad6 0x4cc09c8df1002a 0x2baa16cc05b124e) (w 0xb6470e8e518ba2 0xc0c1968db485b3 0x201270ec553043a 0x1e643aa896b0c66)) (q (w 0x14246c14e538f3e 0xc3418182230022 0xe446bc8e530c46 0x7f40d44d7989d6) (w 0x35da729c1d90592 0x2a1c0eb8b3103fa 0x3ec28484b10022 0xfd42b6818d1ca6))) (q (q (w 0xc3427583e707ee 0x15ac5f480cd05fe 0x2e3c26e8133002a 0xbf46f882d91c3a) (w 0x2d9207dc05b02a6 0x3ec6bd41fd88fa 0x38745c78be91af2 0xb6402d8df102a6)) (q (w 0x250447840fb85fa 0x392c2a04d7991ca 0xc0c1968d789af7 0x135c2a98405043a) (w 0x35e602d8df102a6 0x178e47485e311e9 0xc344798a811105 0x270a540c4eb0722)))) (q (q (q (w 0x724191832113ee 0x23747268a83036a 0x207442788e51106 0x35dc22385090fca) (w 0x2c5c21388f30376 0xe4454083ab0606 0xbf416c8df102a6 0x35e45c78be909d6)) (q (w 0x3ee07d8c6700b6 0x9343c388230021 0x10740a983031262 0x88426c813909ae) (w 0x6ee07d805b1a8e 0x144409d8cb708b9 0xbf60bf80b885b3 0xbfe26e82ff0b11))) (q (q (w 0x56c3c382fd08b9 0xc2c110822700d6 0xbf617f84d51c86 0x16c0a980971645) (w 0x18cc6ac445d8376 0x2c3c22e48238b86 0x117607d805b02a6 0x27de66184d51c85)) (q (w 0x117417f843505f9 0x3ec02d81530376 0x13ac5f4882281f7 0x25ac0418081074e) (w 0xe440da89670ea2 0x159439e85590e82 0x16c2b18c0f199a 0x54c02d8b0f01f6))))) (q (q (q (q (w 0x33347188e368377 0x16c58780fb012e 0x253204bc1bb02a6 0x25c2e9850b05b2) (w 0x54c02d8b0f0722 0x10d469c40978376 0x54c302809709ae 0xbfa04bc0fb00b6)) (q (w 0x25e04b805b0666 0x1cf46e68d8f0f15 0x33343bc87830e82 0x28da0ddc5590aca) (w 0x15743a9874f0efa 0x6c2c78e370ff2 0x33341c887790f12 0x119400842d9971e))) (q (q (w 0x365416c83030446 0x317a17ecb8f17d2 0x15643a787410b2a 0x28043fc42ff8ac6) (w 0x1e3417f801b0b1e 0x421d3c7790f12 0x143c28583a708aa 0x2e3c6668be905fa)) (q (w 0x34f42a942fd8722 0x54c30282fd1bba 0xbf604b80fb00b6 0x2e3c27581bb05b1) (w 0x163c47c87f88377 0x1e3417f801b0c46 0x1de43c481bb0a16 0x6ee5c78ccd0722)))) (q (q (w 0x13740998b351c19 0x16c07d82fd171e 0x188c6dd42d9812e 0x1eb43d587551316) (w 0xbfe57485e30c66 0x38c4275839105b2 0x3ec17e8097061a 0xea42b481c085b3)) (q (w 0x38c43048e4f049a 0xb6428780110ba2 0xc3407d81530376 0xbf404b8b8f17d2) (w 0x347c4f0405b80b6 0x236447488b51186 0x12f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526484476058),(5,369335305377226777),(6,391853303514079257),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169328549060628),(19,1148524568480202803),(20,960734560577722748041900982276),(21,175934678728729),(22,14832672962),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,140204444532860),(33,508958439838654489),(34,22971214066318568870453252),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(44,15089778950057228369924),(45,623993115020376083696998457538),(46,10940022933),(47,792373507637275007030577659936),(48,1540300897656692758),(49,188022595969046),(53,13691617436),(59,14942214005766452543494),(60,126457461932231),(61,210015244476471),(62,210562785665046),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,1540278906820091926),(70,69825901027369),(75,76775423657701024126025826),(76,572025879401259078),(77,76775645018612314307281021),(78,855785096552456355),(80,1540282755445858323),(88,126033542186047456325828627),(89,970583377699784130053646974982),(90,1269909),(96,37783101309019473945083908),(99,2292112845403273363679029128904708),(102,10470203538),(103,10470228117),(106,572019282331287593),(107,12618144951404268347417),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(119,1148518521434792083),(123,819742003801809042),(124,64685132263725575039074459),(125,74962108728769473894981826),(130,138665908974827849842021269512),(132,1148557009375445182),(136,8560118005452407636007),(144,15121510078609214046209153087049875460),(159,68727060881478),(163,230905831211037),(165,9408961005855381840073),(167,1153058407294771353),(169,1062977619862528191),(170,7969822186296669520008),(182,69827377897575),(184,188574767702071),(198,10805821596),(199,65289410679062857648423062),(205,22817759252),(208,126034132481866612198375459),(217,1603350193733214249),(222,71333560125763489681965218),(223,11544076450),(224,11544101029),(227,196819493920803),(233,10846928735012546469922),(234,10847144907794660253730),(242,8523323606392395554974),(245,1035923583082487970),(246,1035927981531652258),(250,162730472685576),(252,1049443179064270998),(253,65289669010055928265121957),(254,4685954936513512529970),(256,77078208559971686550274263),(274,76775940094462099585171550),(277,8707921659766498492578),(282,69827377848414),(284,11216124833512066236456),(285,202317723467821),(286,1441185969377484837),(290,1441184869328953369),(291,70730388551099426396192927),(301,27985281092),(303,1720571878760570927),(304,15680011712221449371686),(305,16107577515),(307,131954214576300),(312,8486331036854419472534),(315,1441249191698858040),(316,17047027771),(318,2545817330752501710854),(321,11216124826914795126824),(325,131953275027628),(326,131953275027624),(335,1860040527677186067),(355,948300458099564533265366908932),(376,208922914275453),(383,628949711139100025430297051196),(395,210030344265807),(398,1711436585461309485),(399,4685914399168258359346),(404,25502392365),(405,25502392349),(407,1139522868595876012),(408,16912982202),(409,1663173),(424,40135530192921),(425,122106156644342787438133278),(435,56629412683817),(439,13577312604386650169377),(450,3652793136153727483908),(451,126034132625999394608021571),(457,25636626463),(458,1042383294703539926719921176580),(459,462796979918535004008360628671263985942532),(462,229254751510547),(463,1603350193397932105),(469,13691822274),(470,13691846853),(473,572004986935435337),(474,4685936919366223913033),(478,12027664488512367419458),(479,12027736546106405347394),(480,986402131338100931),(490,963883583378350274),(491,1035941177416278210),(492,1035945575865442498),(494,27985068067),(496,72544035643031940778983482),(497,180324806475784),(500,138553297830061),(501,999917328803635350),(503,1153061707239186583),(509,886430357797342332752749191266),(528,119860459299015),(530,102265051635863),(534,896368328770778159954463834154),(537,16107839691),(541,1135039062392660177),(550,1657386792527847503),(554,855787295844196515),(555,113261375897751),(564,1585336893124976672),(566,193520355352649),(569,12396716465226540220488),(572,131955422773452),(573,131955422773448),(579,1540282755446251587),(580,68725785452576),(581,14647124667723489001476),(582,3137883),(594,59157542074353217896201671809045676036),(621,9150639029329062764612),(626,8191340768108593004690),(627,139654084772070),(639,1540287703517159503),(642,202317723697199),(643,1387141674337493012),(667,119989835645858775448993796),(674,195720318099492),(703,1396149973103861782),(705,1441220604195168281),(706,8744815157811736830106),(721,69827377741883),(726,132507057873052),(727,122608164495519),(730,139104396091548),(732,138554573168874),(733,9777125665127778091014),(734,102265856147493),(752,23891632173),(765,70126220762173494508462216),(769,237501088940082),(780,202317723410480),(785,1711499815500619836),(800,129758144315567),(808,14351864145614343290884),(809,27985420401),(810,14499438098204019703812),(811,14499451609002901815300),(812,14647012050793696116740),(813,14794586003383372529668),(814,14942159955973048942596),(815,14794631044877875544068),(816,15089787958356128956422),(817,3416189),(818,15975249690491451785235),(819,53881573244964),(820,22885146684),(821,3547457),(822,227055728476210),(825,1058450378587496602),(826,14315015698961427202052),(827,14499483139698522718212),(828,14610163604140780027908),(829,14794640053176776130566),(830,14942204997467551956996),(831,11807303349947962114093),(832,14351918195407746891782),(833,145655974592827369775372087065332959723524),(834,14610172612439680614406),(835,15495535255487798001684),(836,130869835760325128897200163),(837,2785285),(838,129660910084843282132140099),(839,233103042428978),(841,3252503),(845,3449113),(847,2793753),(848,3186971),(851,231453774987314),(852,235302065684530),(853,3514711),(854,3514715),(856,3252519),(860,3449129),(861,3481897),(863,3547433),(864,3186987),(865,3219755),(867,56493771962711792333906370367485689860),(869,3547451),(874,3416373),(875,3449141),(878,3547445),(879,1080963973643755579),(881,3449143),(882,25569189956),(884,3547447),(885,3383611),(886,3416379),(888,3383643),(889,8523395679932774727833),(890,106663500726277),(894,1724912746170351648),(895,3416411),(896,229254751731762),(897,3219787),(899,3252551),(901,508963389050642505),(903,3449161),(904,3481929),(905,3514697),(906,3187019),(907,106663500726289),(912,860274950338150547),(914,6308945945),(915,3449173),(917,391846156688572441),(919,23019110432),(921,3449175),(923,981891382267494490),(925,873800593164091450),(926,873790697559441448),(929,927837191354384408),(930,423386199232012313),(934,3514721),(935,900826588974825544),(937,3416421),(938,3449189),(939,25636626487),(942,210015244443679),(944,117269973957713831009583108),(945,14056981968208919986201),(948,309517654766519300482734194738),(949,3416427),(951,3481963),(955,2515296122368746694291070814126084),(956,1053948976305422442),(957,197369921372240),(960,3481969),(962,855784546259722390),(963,136352462291090),(965,873798394140835894),(966,963876983758012502),(967,1400997),(968,1400653572999675952),(969,623994323835348579803559067707),(970,1058466322244468931),(971,20670013481),(973,28186746940),(974,8389091369),(979,1062978718233223341),(980,1711485518628233302),(986,968378385838825619),(987,1603321603276742676),(988,100066833662009),(989,22818037785),(990,1896074273907949618),(991,202317723410473),(992,188421),(993,851282594758877330),(994,210015244476503),(996,1441184869865873447),(998,67103500542394934978904210),(1000,126455112851618),(1002,231455721185302),(1004,138551150084245),(1006,139652943757487),(1007,1720444882952609847),(1009,628949711139081997844359790750),(1011,101167351193623),(1013,131957099831405),(1015,1148536114761744543),(1016,17613853160288775911932482322849480708),(1017,774712605671735459),(1018,195720318378052),(1022,1720477324451766366),(1024,1053962722549948575),(1026,13135225823437870047300),(1028,1004404981955256466),(1030,1144042956669296749),(1032,210015244501051),(1034,65289927250954462923260050),(1035,196819762864166),(1037,1035950524204638402),(1039,972895730032459922),(1043,1053942376752324662),(1045,8523538457),(1047,68727060750409),(1049,1603468392710152260),(1052,68726725337161),(1054,25636626511),(1056,981897980142665818),(1058,1387141674270343193),(1060,75263602201309745218134152),(1062,1148520721666203814),(1064,27985109060),(1066,169328817659940),(1068,169333179736100),(1147,972895730301067417),(1148,3121509),(1149,563012083009601604),(1150,14462598659850004201478),(1151,1582191371073917402547305542893572),(1152,3456755715068729765043245875887660757487321092),(1153,986402131136774339),(1154,1040453574210543817),(1155,25502392428),(1156,25502392433),(1157,1053968765031383108),(1158,139104127639708),(1159,68727060881481),(1160,2271830445472209030955562512285702),(1161,3383607),(1162,28253503523),(1163,1541626551262151142884897198227460),(1164,1080966173539803194),(1165,1062978719374139562),(1166,1541626551262151142886546465669124),(1167,1139541013624758459),(1168,139103053766828),(1169,18790686742),(1170,441402795825184788),(1171,9408893440865653530778),(1172,18740564065547416412274708),(1173,56631157776457),(1174,5050889501158213557734320394002586),(1175,3481957),(1176,999920078253678739),(1177,3481959),(1178,2941239),(1179,2089303614319446410256819423412228),(1180,7010609527555657932954),(1181,199018785882154),(1182,13356228766),(1183,3121515),(1184,8389484618),(1185,199019994112074),(1186,1121523314097201315),(1187,199019188805674),(1188,1342104578082299938),(1189,1769969080590188548),(1191,195720318345252),(1192,195719647010852),(1193,3383655),(1194,2941237),(1195,572013783833624614),(1196,17614096474918247351157474233877225490),(1197,1121523315238314150),(1198,1040449724912836774),(1199,572011035054719026),(1200,3137879),(1201,1612345298024849487),(1202,195735887355940),(1203,195719982514212),(1204,1148538315932745878),(1205,3383679),(1206,2924853),(1207,3416405),(1208,115461787647030320134602846),(1209,623994323983120708371173310532),(1210,369328158551719956),(1211,369325959125696537),(1212,2924885),(1213,369335305377226772),(1214,3514709),(1215,27717001278),(1216,1030031402612367521627907743794),(1217,210015244476475),(1218,20871340073),(1219,138665908974841367788668502024),(1220,27985420348),(1221,3416445),(1222,1058466323385409690),(1223,25502392379),(1224,22817726469),(1225,572019282331549744),(1226,227057674731582),(1227,69825297080361),(1228,1603350194404778020),(1229,1144036913717887150),(1230,210563389489188),(1231,2629943),(1232,24093122622),(1233,23891599365),(1234,2287666511907308044324),(1235,12618716999275512823830),(1236,3137877),(1237,43985028775956),(1238,113262516822174),(1239,3137917),(1240,2531609),(1241,3137889),(1242,210015244443710),(1243,24025817126),(1244,196819494158374),(1245,24025817158),(1246,3121493),(1247,25703719025),(1248,1715904447135498260),(1249,8634112124233917644836),(1250,138553365061829),(1251,562982942528651300),(1252,828762948092846230),(1253,1148531167496462499),(1254,986392784549527699),(1255,1396163717401862169),(1256,1040432681274646678),(1257,2892117),(1258,1603418372716699653),(1259,4612194984015730016298),(1260,210019539738711),(1261,16644915299),(1262,208915598811196),(1263,208915598811195),(1264,1612345298024849481),(1265,1612347497383649353),(1266,59380540686404),(1267,3383639),(1268,423386199232135188),(1269,1342130966160039973),(1270,210015244501047),(1271,3113085),(1272,210015244443703),(1273,28186746988),(1274,1040449724912705686),(1275,71335294331400890976002211),(1276,162731479343121),(1277,16644972643),(1278,57491281268285435705404506314727538692),(1279,59380540784713),(1280,23958888556),(1281,9298240005718479446084),(1282,113261375971486),(1283,169328817618969),(1284,25502392427),(1285,12618036868861838114889),(1286,486442641329258516),(1287,1603350194404778057),(1288,22817685529),(1289,76772988219059999112749115),(1290,1116993324109840424),(1291,12214829110),(1292,7584178249),(1293,855785096552505513),(1294,7379517353343062786102),(1295,175925820317728),(1296,62129319895113),(1297,1441182670104338464),(1298,65304572463278751731050665486145601540),(1299,1117024664688443460),(1300,4685752248689140056102),(1301,208915598762044),(1302,23891632205),(1303,205521017735412419855581757444),(1304,1396148323769270294),(1305,93694961019345754533543961),(1306,1657386792527667248),(1308,563009332888174612),(1309,25636626519),(1310,70730278001249820706619546),(1311,486442641329299481),(1312,72544035516921254400467002),(1313,70730351788226115544826010),(1314,70730351792736862132076738),(1315,12544231874319595659268),(1316,1044962120432017571),(1317,22817726484),(1318,1121496923871953046),(1319,562999985160257561),(1320,193520154107984),(1321,1585329197349003337),(1322,22817726532),(1323,22817759305),(1324,202317723697193),(1325,68727060840521),(1326,23623090201),(1327,195719982514217),(1328,563009333626552370),(1329,7600896323567142273179),(1330,1396146674501730326),(1331,3615985224646304251954),(1332,172627486793754),(1333,196819494035491),(1334,65289927183393321821347976),(1335,25703366724),(1336,3615890634208977502249),(1337,3449191),(1338,1035941175671111782),(1339,4685896363877215911974),(1340,193521630560329),(1341,1612345298024587305),(1342,1387139474911428633),(1343,195728975347780),(1345,572015983461122086),(1346,195720318345257),(1347,100065961246871),(1348,196819762864198),(1349,9408807860376494784662),(1350,11437260581316170539046),(1351,23690453100),(1352,68725785460768),(1353,8389378080),(1354,59380540710982),(1355,69827377856606),(1356,25703718972),(1357,572019282331492425),(1358,30830375736082308503060484),(1359,562982942528651305),(1360,3121511),(1361,3137661),(1362,8389017625),(1363,107603770026730503929839684),(1364,13135162744458602962995),(1365,70730351788226115544768659),(1366,208915598811243),(1367,25703464992),(1368,193521630388249),(1369,3800470683630535589958),(1370,38387195243446457565069385),(1371,3456755716564354666549494028590294000205873156),(1372,195720653922345),(1373,25636626491),(1374,572013783833788466),(1375,31133455808773400576704534),(1376,1148557008100368574),(1377,180327490854982),(1378,22817611796),(1379,70730351788226115544473747),(1380,68723637936150),(1381,69827377422358),(1382,23019380830),(1383,187473981096004),(1384,24764194924),(1385,68727060922448),(1386,68727060709449),(1387,1896067126008225817),(1388,563009333626593330),(1389,508963388580839497),(1390,1148520721598955670),(1391,1387141674538827812),(1392,1582161660512826952449269436645382),(1393,3800470681981268148294),(1394,129207382008015),(1395,72543445140014761958359090),(1396,15705358435),(1397,1148554259388391598),(1398,1153061706769293471),(1399,6308904985),(1400,12483739699),(1401,53881573285929),(1402,1585318750780448837),(1403,767598993546580010801077567526),(1404,1396172513293557801),(1405,1053944575775555645),(1406,9372081028507650031742),(1407,109414226288823),(1408,1040435979809480854),(1409,11585127268431583174682),(1410,1040435979876753577),(1411,563012083076694076),(1412,68727060922409),(1413,68727060529200),(1414,7969898772228406386757),(1415,1058450378654703779),(1416,25636626523),(1417,9445854480257496055977),(1418,9187383865151929393302),(1420,60755311598650549368701076),(1421,139652608213087),(1422,104466155388989),(1423,1058450378654703791),(1424,3121495),(1426,199019188805706),(1427,1540282755714834502),(1428,1540300897656692806),(1429,210015244214303),(1430,569483248557709473859642834972),(1431,1139539911093215405),(1432,65289410679062857581273236),(1433,2089281327771039405301756061679620),(1434,138552223965340),(1435,16913244349),(1436,76775423657683429792661629),(1437,1540282755714834454),(1438,126458199302230),(1439,12212041833064035303428),(1440,22817685581),(1441,15533194430345103900774),(1442,11275329595),(1443,53881573171241),(1444,210563054059570),(1445,38387010757986372278476850),(1446,2089303612203088261587729672962052),(1447,1603340298128564265),(1448,10441154401987918348292),(1449,229254751731771),(1450,140200215601210),(1451,23623090193),(1452,1144016572148334655),(1453,999917328065093779),(1454,2150098839976533167854894152990724),(1455,21103076649220553042591711637287256068),(1456,973055027054585144357029019652),(1457,27918327902),(1458,4685954936513512489010),(1459,1441221707330707497),(1460,409875400350105673),(1461,1080992566852010065),(1462,202317723467817),(1463,25703407684),(1464,968378385838825625),(1465,140212620121136935216862573005727053430788),(1466,23624032350),(1467,1148535561113149526),(1468,999917878961954969),(1469,963853891530309682),(1470,188025011888150),(1471,3440765),(1472,12987588775371285798936),(1473,1751945887061426180),(1474,25703178281),(1475,2941209),(1476,16980328538),(1477,13135468934799921922084),(1478,3137851),(1480,195720653676585),(1481,24696987725),(1482,68726725369924),(1483,819738703454191666),(1484,169328549183517),(1485,169328750559261),(1486,23623090205),(1487,231453775028274),(1488,175925820325919),(1489,188022797295638),(1490,279256166004310041),(1491,231454378844210),(1492,1585329197550247968),(1493,196823789428839),(1494,69823399079013472785457310),(1495,1040449724912951449),(1496,52177918696914125417981485187881730066),(1497,391846156688572436),(1498,139652339056723),(1499,4161232921),(1500,1769960285570908164),(1501,14500672084502388981764),(1502,195719982555172),(1503,1769960285772234756),(1504,572004986935435334),(1505,9445854489053589078169),(1506,481941790480973874),(1507,2785299),(1508,1121518367435841689),(1509,169328750395421),(1510,25569517630),(1511,8523849787),(1512,10441199443482421362692),(1513,1540282755445907475),(1514,210021083725951),(1515,136353267695774),(1516,7600842277073078861864),(1517,1270064574820999191),(1518,1878059875398467634),(1519,68723436494873),(1520,27985420347),(1521,25703718971),(1522,2292105426830165765949484571869188),(1523,855785096552505507),(1524,120960977551519),(1525,56831109137904124992277285376623132694),(1526,12765570287405265018909),(1527,175926021677081),(1528,9150625510284716163218),(1529,22817726493),(1530,128106796474565),(1531,24696987693),(1532,67405731997307390244651154),(1533,1121523315708190921),(1534,188022797295686),(1535,188026622558295),(1536,10805821589),(1537,279798931323641768027426439172),(1538,68725785624635),(1539,900812292034797608),(1540,139653412798563),(1541,22817759300),(1542,209463273979936),(1544,193140408490507962174721302534),(1545,188022327492615),(1546,195720653922377),(1547,210015244214319),(1548,24696987665),(1549,196269402898482),(1550,210563658039346),(1551,23958904926),(1552,572019282264440900),(1553,995399983804268701),(1554,1387136175772565529),(1555,169882130669609),(1556,11806425148020893351983),(1557,187473309876274),(1558,14056698240332883968026),(1559,1715923141182242890),(1560,129660651731338809508601876),(1561,190221820583962),(1562,1053963822665654466),(1563,69521425950597087592202390),(1564,11437233557518980341782),(1565,15786022664454862723915522857144205316),(1566,13825794206),(1567,72845197051658138817970329),(1568,486442641329258546),(1569,8855337944033052688487),(1570,1896052830545313828),(1571,1896074820777869348),(1572,62129655529545),(1573,196270409744425),(1574,8560262138234951237701),(1575,231455587139625),(1576,1342104577746755623),(1577,628949711139081986848438157438),(1578,6896781920933231694785630745706500),(1579,104466155413658),(1580,170980635459634),(1581,209464213651524),(1582,22817759257),(1584,1148554808607236286),(1585,75264524574546076341141640),(1586,14966595740),(1588,209463542431794),(1589,8855310942778535420013),(1590,170849024859902946555495235588),(1591,170849024859871421358103642116),(1592,9298240003518382800964),(1593,7969822187946138304648),(1594,245135098992517561557031370756),(1595,986407080079646870),(1596,1540287703517159497),(1597,1751954682080706564),(1598,169328549142548),(1599,9408960992110412554423),(1600,1585336895406792781),(1601,170428463505446),(1602,229255489929266),(1603,229256563671090),(1604,11437553313642615029798),(1605,208915598770235),(1606,1657439573716639852),(1607,999917328266371222),(1608,12545227169836170674205),(1609,186922815856717),(1610,8670969634170040967327),(1611,12617996332616565317663),(1612,3121473),(1613,12175256455500821782597),(1614,3800452665383399768119),(1615,2531453),(1616,562982942528651284),(1617,8560329686730864517286),(1618,1148550411768807614),(1619,14647025561592578228228),(1620,139654621479007),(1621,188022327394326),(1622,6308945949),(1623,170430141227039),(1624,579413671530262612657850040474),(1625,96718677534442727338729509),(1626,38386752472029849033523238),(1628,139650796011678),(1629,1040442028197167250),(1630,1612345298024915023),(1631,927841590474686518),(1632,1541626553378140289119067767357444),(1633,1062978718233223331),(1634,1157565308880224491),(1635,9187514495933092773912),(1636,534854781291855223646099546248),(1637,1134990677303083067),(1638,990912328102273171),(1639,1715905546915610656),(1640,463924643997868105),(1641,1531350327344734310),(1642,68727060840516),(1643,14462751801482010001480),(1644,195721459228708),(1645,986391685037899923),(1646,1441211808303480877),(1647,8560262138234951712904),(1648,1058467972988494019),(1649,209465354584105),(1650,8389492777),(1651,855786744746107034),(1652,1135020367473262716),(1653,465523393665051477904529331194994664538116),(1654,195720318345284),(1655,59380540825673),(1656,1531362421972631634),(1657,999917878962151625),(1658,1040427732599865507),(1659,1080992568866095295),(1660,1035930177400258623),(1661,855786745148817573),(1662,9298014799894695723164),(1663,1004412131129745566),(1664,69827377856571),(1665,9187514495933093601479),(1666,122607896027295),(1667,571994493996662073095202496662),(1668,1121523313560445097),(1669,68727060635716),(1670,8389533769),(1671,75263602169766953224446100),(1672,968380583385489559),(1673,11031495253841127014404),(1674,500914421643755258966515134803300487053316),(1675,11806479219254102523949),(1676,120960977461407),(1677,986391685037899933),(1678,968378385771577491),(1680,927843789497942074),(1681,121508518387863),(1682,77077212341207866380173498),(1683,77077212341207866715717818),(1684,67103315993896003271114898),(1685,75264155603631956639121576),(1686,1144046258962169919),(1687,927845989125177494),(1688,68726658228297),(1689,968378385771602073),(1690,12684927138),(1691,65798368007487139863547262943834980356),(1692,8670956115124821655739),(1693,255040736181485135105280311300),(1695,68726657876010),(1696,963870384338944063),(1697,139101912670395),(1698,136901614297225),(1699,8670969634721742938284),(1700,140203907072151),(1701,140203235983511),(1702,72544109294885952004866184),(1703,9408974521053518479550),(1704,193140408490553001469529890822),(1705,963883581633183830),(1706,9408879927315576184991),(1707,132506654589079),(1708,1144027566728003710),(1709,1044962120969011358),(1710,1441220604396503072),(1711,1148544913002389655),(1712,1040449724778561682),(1713,9408663729243554046105),(1714,1040449724912951465),(1715,1148531167764930743),(1716,4612172441275964211226),(1717,7584178217),(1718,8560226110537645736072),(1719,186931608207428),(1720,1612345298024521769),(1721,986391134141128853),(1722,122060556427461),(1725,13135216779954597150788),(1726,594281949503896141944503271492),(1727,136353804181599),(1728,1144046261109653599),(1729,9298276037814302457924),(1730,1531363525645025348),(1731,76776087785534669999538244),(1732,1035945570563047519),(1733,1144052858179518559),(1734,9298194941130742661188),(1736,9298276034515497943100),(1737,1049460773398061253),(1739,117660227100730),(1740,131955757547603),(1741,1080966175351767102),(1742,5152356033651507408383269304565822),(1743,139654621249704),(1744,1144052856300830844),(1745,8855274894738653503546),(1746,9372026979811341959293),(1747,9372081028507381481640),(1748,1148531167496429731),(1749,231455587131428),(1750,100066832859173),(1751,138554573144173),(1752,76775645045663053291045066),(1753,900828239852978331),(1754,1144052860462170342),(1755,9372081025208846712958),(1756,196271215050811),(1758,233104854581307),(1759,64684394101187414426419250),(1760,9372063014658829263034),(1761,229265087856874),(1762,1053944575909773375),(1763,1135009369202589759),(1764,16644489273),(1765,1612347497383387177),(1767,122608634151070),(1768,74962034928284029442187464),(1769,13135135725059861676090),(1770,968387732694122642),(1771,7969961827023786885278),(1772,67405695090315589963759774),(1773,1080966176425631856),(1775,1040435979809579158),(1776,963872586113998934),(1777,11585672273255928922138),(1778,9187478466035421986971),(1779,563009331210444826),(1780,186933621473348),(1781,196279470309444),(1782,549711574101294567828900757660),(1783,69827377856599),(1785,9150639029330942312516),(1786,138552827412563),(1787,139650460352638),(1788,208923853799549),(1789,7600914343464887763102),(1790,1144046262184304814),(1791,113262516879511),(1792,628946084214071732561113366698),(1793,5152326321881675633140641840980141),(1794,900822188578897983),(1795,1148538315999994054),(1796,9408825884671951233182),(1797,67405695090315592111341726),(1799,62266837902639098355761298),(1800,846827157684301983855143534674),(1801,1711499815501119613),(1802,1117019163640266879),(1803,927842140230459543),(1804,14130485216627722174506),(1805,837769594772381754),(1807,986394981894971547),(1808,486442641664802866),(1809,1711499812279394416),(1810,1144046262184165535),(1811,779216205366214819),(1812,115460902113240587350884446),(1813,53881908789284),(1814,1387235140342431803),(1815,76776087826070366456455354),(1817,1040435979876753583),(1818,9298194941130742685820),(1819,76776087785532469634416786),(1820,136351656697919),(1821,7600900832114974679198),(1822,38388006963242692637753348),(1823,13577938677308997992556),(1824,76171182126845786508001340),(1825,1058450378587398298),(1826,1035927978377003071),(1827,9372026982010902036626),(1828,126452226678852),(1829,138549740404773),(1832,1148554260596383963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2188906,get4 s2188906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2188906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35d407d860500b5 0x2b94320801280b7 0x34c446e40fb97d2 0x6ee47888e51172) (w 0xb664728c1f0fe9 0x220c0da899d0c65 0xeb42b388f311ba 0x21a217ec4eb0722)) (q (w 0xe740e943a79246 0x6bc33c86b10cb2 0x1d344a885e1173a 0x1eb43d587b10eaa) (w 0x237445c8a830c66 0x207442788e511e6 0x374400982550fca 0x109c1d2857103de))) (q (q (w 0x13ac1bc8ae905fa 0x16c1c580fb17d2 0xb621bcc55b05fb 0xb6647288eb0b1a) (w 0xcb431783790c99 0x4cc303806b075a 0xde602d838b09ba 0x2fa417e85cd1b9d)) (q (w 0x8b217ec05b0716 0x14ac62443a984de 0x22e450c88ea886b 0xde41d282fd11ca) (w 0xbf602d838b01f6 0x1ac196863d0c5d 0x177c2e8856b074a 0x2fa417e850f0026)))) (q (q (q (w 0xe2c26e81330c0e 0xb6447942fd80b6 0x11761c884eb06f3 0x16546de892f0fe9) (w 0xe4445488f111ca 0x16c1c580fb05fa 0x19343238dc08aa7 0x18f45f484dd1b66)) (q (w 0x13745f487c30c5e 0xe2c00b82fd0aa6 0x24cc5d542fd80b6 0x178e29588e68aa7) (w 0x16c1c582fd09ad 0x18f66d984dc85fb 0x143c3a0c5d10025 0x146c0448dce8f07))) (q (q (w 0x4c1378cfc8f13 0x4cc0a987890a12 0xe2c5f4878309ba 0x158c1d6806900b6) (w 0x1e0e17e860505fa 0x1e261d6806717f1 0x9e43d687551ba5 0x5c3c447c38c66)) (q (w 0xe2c3c182fd0ac6 0x34434478380b6 0x3645a887f1186 0x1e2647384351175) (w 0x1fe61c58be91b9d 0xc0c07b826b0591 0x12c406683350236 0x144034860f0c22))))) (q (q (q (q (w 0x86c58e4823875a 0xe942ae806b1c82 0x5c1c88823129b 0x22428d8c650712) (w 0x39140b687889047 0x2bf46d78d9d1a5a 0x26741758a1a933b 0x1fe441185690abe)) (q (w 0x3ec17e81530722 0x4cc5f4878309d6 0x1fe602d838b09ba 0x22ec442835110dd) (w 0x25342ef856e9047 0x280c4b9456f8722 0x4c2b785690abe 0xe443fc850f0a16))) (q (q (w 0x1e0c07d82fd02a6 0xe2c26e813317d2 0x2a6c44e456f80b6 0x37dc13c8de11bb6) (w 0x143400947f99b5e 0x15746d2494d8a12 0x1fe61c88d870ff2 0x1eac17a876b128d)) (q (w 0xbfc1f080971b3a 0x2bf457486331afa 0x361c3fc85690abe 0x25e2758391129a) (w 0x23b217ac0850c79 0xbd217fcdaf0f12 0x3ec17e80971c5e 0x15bc3c1805b0716)))) (q (q (q (w 0x202403383ac812f 0x157463842f5924e 0x25c28582f50ad2 0xbf400b83910ade) (w 0x1e0c02d838b01f6 0xe2c17e860509ae 0x25e016805b80b6 0x18cc3d687271bd1)) (q (w 0x3ee28884eb11e6 0x44c0f582d10449 0x3341fa83f70ace 0x8ac03285c1075a) (w 0x253407d801280cb 0x133c1c884650c82 0x136a07dc09700b6 0xeb42ad88f1060a))) (q (q (w 0x3ec26881530722 0x16c21f84e902be 0x360c28583788227 0x3ec27583910226) (w 0x156c62b8df28227 0x1d020f5c391075a 0x89604b850f0a22 0x134421f815303d5)) (q (w 0x16c089892101f6 0x8ae196893883d7 0xeb42b387c311e5 0x8ac275843f0722) (w 0x248404b81eb129a 0x54c02d84d10226 0x289a04bc0fb044a 0x44e04b80fb0722)))))) (q (q (q (q (q (w 0x44c285809708b9 0x2be4445409781f6 0x3ee44e88771166 0x16c21f85630759) (w 0x15746fe4113812e 0x16c21f87dd075a 0x23220f5c113012e 0x1e841828e1314aa)) (q (w 0x14f43ac892f12fa 0x4c3208ae91b5e 0x57c1d683ab0aba 0x133c21f839109d2) (w 0x25c089805b09a2 0x7ac288850f02a6 0x21aa0f5c0970c0a 0x220447688a717be))) (q (q (w 0x16c21f83ac844b 0x13a40af830485eb 0xbf4115892085fb 0xbf43028da685fb) (w 0x15a42ae84b108ae 0x143417a83f507ce 0x44c0f5850b0a12 0x16c268843f02a6)) (q (w 0x15741d64097812e 0xfc01d84b28227 0x27bc4d78bd483d7 0xbf66d08df705eb) (w 0x23044618dcb1119 0xcfc5ac437990f2 0xf9e04b89c48717 0xfde46e8a5f1105)))) (q (q (q (w 0xe442b384ad1bd6 0x25c1d683f517ea 0x1e9c273805b087e 0xccc02d83e71242) (w 0x12ce1c88df288bb 0x54c2598ca900c9 0xfd46f684250032 0x5bc0428bf5075a)) (q (w 0x5c271845d027a 0xeac04b83e709be 0x196199805b087e 0x21c0328db1144d) (w 0xe4422e8ded027a 0x5c1d683f517ea 0x25c1f384df09c6 0xccc02d843f0756))) (q (q (w 0x25c1f381531582 0x1961f3860500b6 0xfd42ad84ad144d 0x2fd419983ad0f4e) (w 0x19404b843f0722 0x367c02d83e71242 0x16c21f83ad0ac2 0x4e426f433380ca)) (q (w 0x364c51343ab8026 0xccc2e98ca5075a 0x16c21f81530722 0x1940898065012e) (w 0x239202dc05b087e 0xeaa04bc8dd1512 0x87410d803f079a 0xcd2089c4df0276))))) (q (q (q (q (w 0x19643624153849a 0xcce03483e8843b 0xf360098457186d 0x12fa1f3c0790969) (w 0x1e425684b501d6 0x171c1e6813909be 0x9d458f43e98b8a 0x10fe1e0808287eb)) (q (w 0x2662b80090609 0x137c0af843709d1 0x57e09d8931060a 0x135c099841500d5) (w 0xf0c1c7445d89b2 0x107413985e88967 0x136e66182290352 0x107c1c784631b61))) (q (q (w 0x9d40c08bd68ab7 0xd5c1aa80108adf 0x1d0659089ee8c7b 0xac23acce3911e5) (w 0x69c3e8478392aa 0x1f0e3d686348f13 0xfc625a83f1095d 0x1f443c481e31c01)) (q (w 0x1dfc5398a8883c7 0x15223c4c44d08a6 0x1dbc3d747d18a66 0x238c5b585ec8ff3) (w 0x3cc1e1803e9013 0x24e64c58a08924f 0x149a228c4511935 0x169429e49558312)))) (q (q (q (w 0x29fc03249738746 0x106422240658722 0x26be4908d46933b 0x280e01b80350a9d) (w 0xcba51bc1c9136d 0x1112197cd39165e 0x16ac20c847709c2 0x297e225854888ef)) (q (w 0xdd253fc00f17b1 0x12ca540c0910126 0x23e419444b3883e 0x28044b948f98366) (w 0x61c2914a9b8b4a 0x3a572c8fd08e6 0x2634185850d044e 0x2f5a57cc13b02be))) (q (q (w 0x2c5e1ab83550b8a 0x165446e8a011509 0x280644188f111ca 0x32e258ec23511c9) (w 0x2c3c58b83090272 0xcb41108cdb0f0e 0x12cc6cf8b1f935e 0x12ce2758ca900b6)) (q (w 0x11dc70a8b17065d 0x11de303857100b6 0x220c23b89971151 0x11de2b886070966) (w 0x18d41cd82951875 0x29f400e80971ae2 0x1b54499896b07ee 0x1a6434e86970ea6))))))) (q (q (q (q (q (q (w 0x3b443680c91246 0xb8465483f101a2 0x15c40468897036a 0x220c427881d0fca) (w 0x13ac46e84770a52 0x12ce38f8ae487ef 0x2e7428f86770896 0xf6c2f585e10e3f)) (q (w 0x28b4427881d0fca 0x1d54539874d012e 0x18cc0e487ad0f62 0x220c2b883f71506) (w 0x25e46e847711ca 0x22a44418b851575 0x29cc51b88fc8393 0x2a6c47c879f0cee))) (q (q (w 0x1f9427d84fd0c42 0x162c294884f103a 0x162c54b43f78282 0x237444188f107ee) (w 0xfde50080970b5a 0x13ac0e4813309b1 0x25c2db89210b6a 0x1d5454241c987ee)) (q (w 0x162c0e486330f5a 0x25e46e8883012e 0x107c2e285c70755 0x57c390800e8393) (w 0x11de20c8cc287ef 0x228a2b8c98f1139 0x87c12945ad931e 0x12fc256421f8372)))) (q (q (q (w 0x17142e3801084a7 0x336c10f87868b6b 0xfa465445b78442 0xfa604b856709d6) (w 0x126424880cb145d 0x1d4c4b784a48e43 0x1eac12f48f98742 0x19d434088f90ebe)) (q (w 0x97e29483290656 0x12963aa87270949 0x20e412f85a70f3e 0x14a427d84fd1536) (w 0x32c562425f8742 0x12040d786590cf2 0x1a9c1cf89510906 0x37e43cf87550e4e))) (q (q (w 0x213c45482910a52 0x316a1cfc7e5103a 0xfa41cf83290b4e 0x25c2b388b90742) (w 0xe7e47888dd0a52 0x23744728d3111e1 0x25c2b388b9073e 0xfa61548494873f)) (q (w 0xa5432c83b1070d 0x1c545c184130e02 0xcac0d786750cf2 0x262c4a889730652) (w 0xcae1d085290ea6 0x2d8a1c3c8111151 0x23c429483b50656 0x207442788dd1172))))) (q (q (q (q (w 0x25c2b384c10fca 0x23c2195c573073e 0xcae1cf832b163a 0xe7e04a80910a4d) (w 0x16da1d8c4f7115d 0xa242d581c9065a 0x1c045df85408393 0x1a945d842898ea6)) (q (w 0x64c32d82ad0196 0x26dc05386010902 0x1bb42a084990922 0x1eac3aa872714e6) (w 0xcfc29486350f5a 0x248427e81c91152 0xe8440e87e50982 0x29e2b388b909d6))) (q (q (w 0x54425a8b1f0849 0x136467085ab0c5e 0x29c26b80790bea 0xcac27580970ace) (w 0x1e9a053cd7f11ba 0x26ba0a8c921099e 0x5143bb41c98392 0x1d3424c846d0a42)) (q (w 0x1eac3d8872704b6 0x248411888110f5a 0x1f942b9861f0bd6 0x29a2156c3a1109e) (w 0x1bb426c811d067e 0x22a415683870f56 0x22e4053832b0392 0x15ba0e4c0970ace)))) (q (q (q (w 0xab66a18d390b8a 0x54415685f71339 0xe1c0a8c5ab00b6 0x1dd423685a8855b) (w 0xa440d786a71706 0x14f411f881d0fca 0x1d343aa83a112a2 0x22a415687ad0f62)) (q (w 0x22e429481c902a2 0x17ac2b980a711ba 0xcac30f80970ace 0x546628842c814f) (w 0x12b20e4ce050c69 0xc0c25f84d30226 0xcdc3ac8d3318ae 0x44e2708d431242))) (q (q (w 0x1eac3aa8a2d11f1 0x8fe57486350f5a 0xab66bf892b118d 0x1424286822b17ad) (w 0xcfc454811309a2 0x8c411f8337055a 0x213c40e87e51242 0x44e47288b911ba)) (q (w 0xcdc3ac8d3304a5 0x270c0db823e8457 0x32a426b80790456 0x2394427881d0fca) (w 0x44e45c81130742 0x1fd40c985990e41 0x1d543938a2d12a2 0x44c3198a830f5a)))))) (q (q (q (q (q (w 0x213c40e87e515d2 0x22e41d088e511ba 0x25c2b3832b014e 0x20743f287208227) (w 0x1fd40c98599109e 0x1d543938a2d12a2 0x13ac3198a830f5a 0x22e457483a10226)) (q (w 0x239446e80970ace 0x2e2c3804097814e 0x19b2053c7530daa 0x9b418241138522) (w 0x8ae68d81330327 0x9f211fc0a70ebd 0x88418442538906 0x25e04b88f2855b))) (q (q (w 0x19d45c1829f0ca1 0x23140b688c8853f 0xcb612683f48657 0x38da1c3c0971b69) (w 0x1f0a267c7b5013a 0x380c19744d1867e 0xcbe49085b309c2 0xa142c4845f0bd1)) (q (w 0x2222142c5b304c6 0xfea269cabb0eae 0x17b4233852900ca 0x4cc2c28d1a80cb) (w 0x29cc3c0806487f7 0x1963d687af0eaa 0xbdc0cb825d16b9 0x1bb44db89bb0706)))) (q (q (q (w 0x1eac53986a7013e 0xa4455d84d10f0e 0x22a410f833f061e 0xcbc11882850ab6) (w 0x15b402d862f1242 0x20743f28573070e 0x87e04b88dd0a52 0x1a9c4a782530a79)) (q (w 0xa4455d87ad0eaa 0x50427183fb1152 0x193410f858b121a 0x14a4427881d070e) (w 0x1e1a10fc09711ba 0x267466683ed071e 0x350c270841908ee 0x27ac42a425380b6))) (q (q (w 0x197435986c903a6 0xbdc057819704ba 0x26dc4dd83831bc6 0x1b5c53986a70dda) (w 0xa4455d87ad0f56 0x20743f288a9067e 0x247c12942858a52 0x237410f830d050a)) (q (w 0x15b40f7856b0ae6 0x1d6210fc387012e 0x18d42758ca916f2 0x15b402580650c66) (w 0x23942c688dd0ad6 0x19604b88eb043e 0x253c129cb9d04f9 0x2d943aa874d052a))))) (q (q (q (q (w 0x18cc23e87ad0f62 0x12e46bf88c705b2 0x23ac472858d00ca 0x87c40e884f11ba) (w 0x2d8a032c0970ad6 0xb6623e828596a6 0x14a44a7827d0a79 0xe0e3008b98865f)) (q (w 0x253c5088bc704fa 0x1d4c4b786d504b6 0x9642dd438785c6 0x17bc18b816b0092) (w 0x248c0838521136e 0x1d1c3af877d0f56 0x207406483870d32 0xfb60c582e3109e))) (q (q (w 0xfb21fdc6fd0c69 0x23942c688dd03de 0x23ac032886d043e 0x25c2b6856b07b6) (w 0x25e061827c80cb 0x17ba032c06511e5 0x24cc3c089b704b2 0x137c1f883e6843f)) (q (w 0x966285817d02f2 0x32942e8836119d1 0x9641e643ed8b9e 0x142c2e78ca50ba2) (w 0x15be23e811288ef 0x17446ff4585915e 0x11dc1f885cf194a 0x352469744778a16)))) (q (q (q (w 0x173c5eb45a986b2 0x16ce1b0835f0b57 0xbdc0a18195053d 0x169c300848105f2) (w 0x254441c84910932 0x1e6437587270742 0x18943cf875512e6 0x258c55b429f8a52)) (q (w 0x213c40e87e51be6 0xa5c380875f0dc2 0x14a4463847d1152 0x170c6e4849991ba) (w 0x16cc44b833708ee 0x394465245b780ca 0x16aa2dbc0650b6e 0x16dc2ddc35b06ba))) (q (q (w 0x17d60328ca500ca 0x2d3466c81ad1105 0x2ac0b287550ace 0x1484530879f1172) (w 0x28244958ba3093a 0x14a442787e508fa 0x1d1c3988595118e 0x13ac47888dd1272)) (q (w 0x171c47282550a16 0x6b603285f515d6 0x394432385bb0c85 0x6b603285b7035a) (w 0x298a2b3c43709bd 0x1fa0a6c16f029a 0x290a2dbc35d02be 0xfc470384250786)))))))) (q (q (q (q (q (q (q (w 0x17d648488da8b77 0x17de007801118d5 0x188431283151231 0x5cc0be81188cbb) (w 0x1bf629885748d67 0x13623bac3611a9d 0x2dc56384df086e 0x23e62318d268f4f)) (q (w 0x247e04380850bc9 0x256249cca1110b9 0xdc41b9825702c6 0x106c09e84de84af) (w 0x3da20dc087002e 0xfc42dd84b9158e 0x2566491886a8b77 0x108a2ddc8f90b75))) (q (q (w 0x15bc43c497388be 0x15be43e887f0a62 0x231a4cbc27b1615 0x2bc10e499d973e) (w 0x1a9c0ca89eb06fe 0xa5c19c82f905ee 0x2be40e87e5112e 0xc5464583391859)) (q (w 0x37ac197421d852e 0x36c061892886ff 0x47c14a8d689253 0x1643308007067a) (w 0xdf42248c9b0e36 0x84c2f686fd085e 0x265c13f87810ede 0x2c2c3d08d9113ae)))) (q (q (q (w 0x1f944788c8b062a 0x2374294884f103a 0x25a4d7c8e50b1a 0x275e24989c38196) (w 0x266429e8775015d 0x1e644cb87550dd6 0x166c64583150f3e 0x6b445488eb11e2)) (q (w 0x2f5c2b988dd0a52 0x2be03285db0bb2 0x225c375c339176d 0xfc407580f510da) (w 0x1dd60d6856b1152 0x17645eb83611581 0x254c37b49eb8bb6 0x9ec0e88371136e))) (q (q (w 0x32c53582568def 0x1d7c53482f71252 0xce45d986ef0df6 0x37244ce847d190a) (w 0x14a426089eb112e 0xc3c148859f0ae6 0x6b447588c71152 0x2f5c057877511ba)) (q (w 0x280603285db0bb2 0x267419c86ef14d1 0x4740bb81f9112e 0x1dd450084d91a32) (w 0x6b42b688a90522 0x17645eb88dd0a52 0x1362500c0650bb6 0x19e2517cce11c3e))))) (q (q (q (q (w 0x1d7c32c86d51736 0x27942a4839b0746 0xce437b8929169a 0x1ac44b8dc90462) (w 0x5dc20c819103f2 0x135c68c8a2f0262 0x213c40e87e509b2 0x17645eb81610a52)) (q (w 0x7e618782910bb6 0x37245cd89631a29 0x27ac36e875f0746 0x180c3808c410efe) (w 0x2484118847d133a 0xa443ba88c703f2 0x23ac427881d0fca 0x14a40d6856d1152))) (q (q (w 0x17645eb816111ba 0x280405780650bb6 0x7e634c8922815f 0x344076886d070e) (w 0x15b6427881d07e2 0x326c1098bc7167d 0x1bf44a383bb12fa 0xe6c1d18bc50d52)) (q (w 0x2674513847d0eda 0x20743f2856d118e 0x163446e85290ad6 0x13040d688eb11ca) (w 0xce424c456d8522 0x15b444b85bb1b92 0x1384032891f0ad6 0x22a405789af09c6)))) (q (q (q (w 0x19626081ad11d6 0xcf41b58b9b1805 0x17bc2f6823714d2 0x1b5c365877d129e) (w 0x1dcc3b582550eaa 0x117c37e85e50eda 0x136426b811d080a 0x237440e87e500ca)) (q (w 0x23ac45488e50b1a 0x137a032c1ad015e 0x33da057c4d71a46 0xa5c71041ad91f2) (w 0x22cc44885950742 0x6b4321436b9182 0x1ba44f080fa835b 0x11f434786031266))) (q (q (w 0xe8412d875e81f7 0x22bc464837916ee 0x23641b588de86f3 0x33ba1b5cae91146) (w 0xa5c44c888b104e 0x22742ca89fe8933 0x180424c88a51156 0xde41b58ae901f6)) (q (w 0x1c5c37a829e81f7 0x3c18a874f005e 0x36a46b38a751a42 0x158c07d83ed06c2) (w 0xcdc2e784770aca 0x19432485d10c86 0x12b403c80ae81f7 0x36144bc880486d7)))))) (q (q (q (q (q (w 0xfb62ca890a86f3 0x230c23bc4f71255 0xde61d0837907da 0xa7a1f6c3a11c91) (w 0x22944238afb1b8a 0x275450181c907da 0x1e643aa8a7312d6 0x36dc57482f10f3e)) (q (w 0x368403280fb0ac6 0x3ee03280fb0aca 0x237c2ca83a11729 0x158c07d88d91166) (w 0xdac25740fb80ca 0x27bc1ca879e8393 0x200c44e85bd10be 0x12ec13c87cb106a))) (q (q (w 0x170c2b285630392 0x22721b5c06501f6 0xa7a1cac89f08ee 0xfb63e9883b1016) (w 0xe521d8c3b10b45 0x158c1b5849984f2 0x19407d85c30aca 0x68e0d1803c86d7)) (q (w 0x3ec2e1856504f1 0xdae1b580651156 0xb5c4658bc91135 0xd445388e2b10e2) (w 0x221c148831b036a 0x14a447a88ad0aca 0xdac2b188bd0742 0x3ee03280fb0b86)))) (q (q (q (w 0x38b21b5cd890b45 0x1942b288a3193e 0x24aa07dc0fb11be 0xcac0b688b71b02) (w 0x1b9432e456d8c62 0x283a2ddc8b70742 0x243c45746e59b72 0xe841f046f7918a)) (q (w 0x2b6c45d43e1913a 0x1dd6464847d11da 0x22f2402cda31159 0x1b962cd816d0dca) (w 0x310a423c3a11179 0xf32485cafd02da 0x6b412c85d904ea 0x9660e486150c86))) (q (q (w 0x1940e486150359 0x26be07d8da6835b 0x1cae465872b10e1 0x23bc45e882f1195) (w 0x16fa4eac7750ada 0x371c5db44438886 0x27ae47a886f13c3 0x21c7124a019156)) (q (w 0x36bc48582fe944f 0x28be6ed88ee9217 0x3684402816d1425 0x1e46f24a13945e) (w 0x2752517c4d909ae 0x26bc2b4860f0392 0x16124d7c0fb00ca 0x1e7c3cc8755141e))))) (q (q (q (q (w 0x16162cd85291916 0x166c2c288391139 0x27563ba86f70b76 0x1e76453879d1101) (w 0x11f451bc2910d4d 0xa445734a438a52 0x322c3cf8a4314c7 0x21d2521c59b0ad2)) (q (w 0x1e742cd8a4319ca 0x9146084a9b8ad2 0xcf419d81f712c6 0x269435d89330df2) (w 0xa0418786d90daa 0x14a4148879705c2 0x23b444288c91c96 0x2a6c455882110a6))) (q (q (w 0x9164ea83db0ad2 0x176c2ec83610799 0x6b40e486150c86 0xd7c5f341ad80ca) (w 0xfbc22b81eb0c2e 0x3d425683c70786 0x6b41f884b701e6 0x2d1c44041ad80ca)) (q (w 0x185e29488a71b32 0x19407d81ad0489 0x16ec46241ad935e 0x9142c283e0848b) (w 0x91607d877501f6 0x15a45208a430c2d 0x261457b43e180ca 0x221444c82d70396)))) (q (q (q (w 0x9142b483e11156 0x6b457880fb00ca 0x91612c80648397 0x1b8c5428a3110e5) (w 0x166c645879f0eaa 0x9665788a410f3a 0x34412c87931155 0x72c122856907e2)) (q (w 0x3ec03289af035a 0x72e0d78256835b 0x96622b800f02a9 0x20ca1f0c7911905) (w 0x9e42b488b30742 0x263c3cf87550e4e 0x237c07d88db00ca 0x31d21f8c1ad1146))) (q (q (w 0x20bc46f45858186 0x22cc12288c10b77 0x1e7c36b8e2d0ad2 0x3ec46d8065131e) (w 0x6b41f888df1146 0x3562c680d481f7 0x37da0d6c58d14b1 0x14a45a342458932)) (q (w 0x1266615849087e3 0x2b1230bc2791145 0x62c4d546bb9352 0x21c41d084710192) (w 0xd444384775917a 0x185a3c8c8bd110e 0x9e443a8889011a 0x1e766968d9a8f27))))))) (q (q (q (q (q (q (w 0x230a419c0f304e1 0x12624c2c8791ad6 0x181407d49af8742 0xc5414f406580ca) (w 0xa7e16389f081f7 0x228c46f836b11c1 0xc5423e83ec86d7 0xec429483a10932)) (q (w 0xfb629489ae8763 0x217a4d7cbb5117a 0x2f3c665482b9056 0x2edc43849d5867e) (w 0x219c3b185ac9483 0x228c46f88e119f2 0x290e392885e8ec7 0x91444f84bd1055))) (q (q (w 0xec2122c2791bee 0x24ac45d43b1867e 0x26bc1d888c91b16 0x1a9c23e8b7a8763) (w 0x21ba415c9ef0f3e 0x23246c589af8e4a 0x53c2948a9b9056 0x290a55bc2910762)) (q (w 0x22b41ca84f7029e 0x9141cacab7113e 0x21c412f85a2848b 0x2a943fb88611052) (w 0x27bc3cf87270d16 0x1eea12fc9eb0522 0x290e4f789eb937a 0x97c4558ab790be)))) (q (q (q (w 0x91412fc4b70976 0xdac5db8cc6848b 0x91445188e119f2 0xbf61ca82fc848b) (w 0x23d444d8b591591 0x9e417782eb13aa 0x2bc42de82ae872b 0x1eec42f8bc905de)) (q (w 0xc943cf87270dae 0xb4c1ca88ab13de 0x187417e84af01a2 0xbbc3b142fd80ca) (w 0x187416982fd0c2e 0x21c2122c065048a 0xa4454d42fd954a 0x2a6e1488aa4872b))) (q (q (w 0x14a41ca4ac190e2 0x82400c81be872b 0xffc23a85f907b2 0xa441d8804b18c6) (w 0x38f445541bf84f2 0x1f2c41a889f115a 0xec40df83948763 0x194305860d138a)) (q (w 0x6fe12283330bd6 0x1b5c2a1848f0569 0xc54530879f0eaa 0x23d21cac29113de) (w 0xa4459889d505fa 0x16f442a448f84f2 0x217c5e48b311112 0x1e7c39386d70f76))))) (q (q (q (q (w 0x123c45589ef064a 0x10dc274815d02b2 0x18340e484af015e 0x6fe12281bf0c16) (w 0x2f240688ac91121 0x1c9c3058cd3095e 0x33e41b585ad0f3e 0x9140df88df11c2)) (q (w 0x27bc2948c68837f 0xbd44568bb50522 0x362c29482d8848b 0x91445588f51192) (w 0x16d4211424586d6 0xe3422d81eb00ce 0x135c05b842502ee 0x97c25784ad09b2))) (q (q (w 0x260205bc245037e 0x2f2425d889105aa 0xa44552898b10ce 0x237c4708cf90b5a) (w 0x2de12280b71146 0x21ba0dfc6a716fd 0x2242122cbb705de 0x2f2425d8af11302)) (q (w 0x33e42d687631316 0xbd616988df11c2 0x12c4e2843b0805 0x2b5c3cf448f897a) (w 0x13dc4358e230912 0x123c402832b02da 0xa4456c44898ada 0x23bc465859b0a52)))) (q (q (q (w 0x722244c8050912 0x15b603284bb091e 0x23d44648d8b05b1 0x127418b8a468b7b) (w 0x23046c4847d15b2 0x2eea2fcc8e10fb6 0xc5c15a88fd035e 0x305c2b688670192)) (q (w 0x204c3ed86171656 0xc6c36b88e11086 0x1d3445182910bf2 0x1ccc3cc896b0f46) (w 0x166c2fa879f0e4e 0xad605b88df11b6 0x2dc50980650911 0x2dc325861d04be))) (q (q (w 0x12ec437425f80ca 0x371c2948bb70b7a 0x187412f88ab11ea 0xad403280b70c96) (w 0x1e740b682fc84bf 0x284c17582ef15e2 0x371c1228a12856b 0x91615a88ab11ea)) (q (w 0x97c12282f506d5 0x10dc3e640b7816e 0x4c272897300ce 0x250c4614245801e) (w 0x1e84353876f08fa 0xe344b482f10f3e 0x2bc4202843712e6 0x5f41b084df09b2)))))) (q (q (q (q (q (w 0x190c020824502f2 0x170c57486490b9e 0x137a12fc0b70ba2 0xf340bc817d07ce) (w 0x123c41542b5896e 0x365c23e8a630dee 0xbd64f7879f0d4e 0x229c4cc82a90925)) (q (w 0x1d5417a86010522 0x1944f7879f0e4e 0x38b217ac52904be 0x1b5c43388b3091e) (w 0x1e7c1488aa50b76 0x228c46d85f51182 0xbd612f806505ea 0x1eec4358a0f10c1))) (q (q (w 0x15c218bc7550e4e 0xc5c3cf8e23121e 0x97c0a581c90976 0x219a18bc2f5016e) (w 0xc5c1b5c8a31536 0xbd40a581c90976 0x2da0e4c25f016e 0x44205bc1c90082)) (q (w 0xb9400541118356 0xebc23383f88017 0xa5c16e8a328393 0x2ed43de88e884bf) (w 0x1e7c3cc896b17aa 0x3241718bb285cb 0x187217ac30f0522 0x12f4687431785de)))) (q (q (q (w 0x23d456088ac87cf 0x173c2e882b48913 0x1a84094456d8c86 0x2fbc4cf89ce8ae3) (w 0x17e62c68c488beb 0x21ac45b83511101 0x1d8e3ba88ee8c2f 0x12b23bac33f1b35)) (q (w 0x1e7625b84af124e 0x1ef62578d030969 0xcfc55d8b8d14d1 0x23642fc88b28f9b) (w 0x1dd4453480591b6 0x2de30280b68eeb 0x263c3cf85291339 0x2dc14888dd11e2))) (q (q (w 0x9f2487c0b71152 0x30c6f9884f103a 0xc3c1588adf1732 0x231c23e81130da6) (w 0x237447285310522 0x16ce2d98108924f 0x2dc2d98dc9124d 0x249c55d88f2924f)) (q (w 0xa4429887010f56 0x237446388e508fa 0x205a4b9c90f016e 0x25cc454499f83a2) (w 0x2f4c5a84973816e 0x14d46f18b9d17b6 0x1bb43a68b7d0a66 0x1eac3d887330d4e))))) (q (q (q (q (w 0xc3c19f88110f5a 0x23cc654847d0522 0x1f9440e88dd118e 0x25cc2e184c10a67) (w 0xd1c31c4535816e 0x2dc29a88a892e7 0x20742c6832e8a6b 0x273e47588dd109e)) (q (w 0x44c3918751178e 0x2fcc23e88dd0a62 0x239429881130e46 0x2dc463847d11ba) (w 0x127427a841293ab 0x1522209c6ab0d1a 0x19441dc84130eca 0xdfa209c6750e2a))) (q (q (w 0x6bc04b84130b3a 0x11f41588adf036e 0x152a04bc30f0522 0x19d4340837f8f92) (w 0x258c5a08ba10b3e 0x24cc4be86f9065e 0x1b6436d86d5125e 0x25e187847d012e)) (q (w 0x6dc29d821f0d8d 0x167c1bf86c68827 0x12545d08413129e 0x24cc4be86f912c6) (w 0x1b6436d86d5125e 0x1f9404b80c30562 0x11f446e884f103a 0x23ac1878291118e)))) (q (q (q (w 0x152a04bc5730982 0x61c29041cd839a 0x33aa209c4f906ff 0x3532346c1870a3a) (w 0x1b1e04e81d906be 0x106c2ed814d1631 0x138c26f80af019a 0x5363c38ce1083e)) (q (w 0xb341b085d91359 0x1b1c0a680e50596 0xb846e488830096 0x32c5d940e585a6) (w 0x5342948096829b 0xbd443689d501ca 0x231c2998291061e 0x2dc03284c111ba))) (q (q (w 0xdda032c535121e 0x263a049c0910126 0x194204bc29118d2 0x19dc33a88fd039a) (w 0x5362158c9a81cb 0xe2a0e6c42b08a1 0x7a45d6438b85e6 0x106e241866483d3)) (q (w 0x3492228c28f1461 0x4c2fb45358a16 0x91e04282468bef 0x1f8a022c01f0089) (w 0xeec5e046658026 0xf8616a83e08d8f 0x2da236dc2e31749 0x4ec1fb471588fa))))))))) (q (q (q (q (q (q (q (q (w 0x1a36048868c87ef 0x24023c3c2e318a9 0x37615e80dd01b6 0x91a20dc2950835) (w 0x24402242478302 0x1f8e2868dd8808b 0x249a419c0151065 0x2dc45485330b86)) (q (w 0x288447549018982 0x19445c88f11202 0x2dc46e88c71152 0x231c23e88a9012e) (w 0x6dc4a74065816e 0x32c24949018b3e 0x2d044808677121f 0x23742948064924f))) (q (q (w 0xcf45344065816e 0x15bc0a788ae929f 0x165441587971072 0x1b5c353847d1186) (w 0xa44178879f0f32 0xb94178456f8c92 0xb962e182910ade 0x25a2b7c5a31195)) (q (w 0x13ac172856f08fa 0x14442e88d2085cb 0x17ac17283b10a1e 0x1d3412942e58c3e) (w 0x1e8c2cd83951b7e 0x120c41d87a91016 0xa4404b8d9908fa 0xcba129c2e509d6)))) (q (q (q (w 0x1d543938395978e 0x200c48c86250f3e 0x227c6568325106a 0x94e27582e504a6) (w 0x23d2172c0650082 0xb9430288c905b2 0xb66032825309d6 0xb64172c6051155)) (q (w 0x2172129c06504a6 0x19fc02242d985c6 0x4c008874e8763 0x25c020456f801e) (w 0x168e46088a308fa 0x13ac2d1828511c1 0x94c460847d1146 0x2a94674425380ca))) (q (q (w 0x112c52345a38e86 0x30143938733093a 0x1f6c2fe89ef0f3e 0x230427588df1146) (w 0x19412986050a52 0x1d3e2b2831684a7 0x23f419e81671bc5 0x1d441dd8ba3124e)) (q (w 0x299c377897d0d56 0x1f944ce86a90cda 0x11f446e881d109e 0x22a41878291118e) (w 0x23ac2758aeb04aa 0x19426085331ca2 0x237429482531152 0x1f543d6406584a6))))) (q (q (q (q (w 0x81413281ec82cf 0xa5c5a541ed8412 0x11f42ca8a6084a7 0x4c6a980270ef2) (w 0x272c1ae8ae9001e 0x19242e886430b86 0x158c25e8cde8a67 0x168c40d892b0ade)) (q (w 0x446a98039004e 0x14440078a750026 0x1042e7853309d6 0x9e30280650ba2) (w 0x14ce20f822900fd 0x14cc21180190459 0xc240ae83f70a67 0x10dc59b833309d2))) (q (q (w 0x21409c84d909be 0x1ea62e38b388b47 0x55e0c681570455 0x55c1f385c71b6d) (w 0x2ecc39580bb0f52 0x226c192828f05aa 0x1944658d5911ea 0xa7a115c605004e)) (q (w 0x354c65f86f50e2e 0x3c53a80130022 0x2ba40df429f99d2 0x1f1c4188e3c8e57) (w 0x11f4395828f1122 0x27bc1a28bcc8fab 0x1f563ea888d1037 0xd1416a828f16e5)))) (q (q (q (w 0x1fa441088531b16 0x1f5446488df1132 0xa7c2e38ae90fab 0x168c01385eb0456) (w 0x36aa115c0650c0a 0x28e4530879f0552 0x14a4474880d0c4a 0x2ed447a85c7064a)) (q (w 0x168c47088cb1ab2 0x1c5c16389d8853f 0x446a982d10dea 0x29d450284570026) (w 0x12ca163cce9001e 0x26446098b570cae 0x1ccc3a68b4114aa 0x27bc3cf87a30e4e))) (q (q (w 0xa4c14a84f708fa 0x12ce23e86c7037e 0x23621bccae906f2 0x8d61bc8d89046a) (w 0xde64f7859519c5 0x8d611a88c310f2 0x1d345168b4f0e3d 0x1ec46688ab30eaa)) (q (w 0x221423e86330f5a 0x20844298d8b11ce 0x8d446488df0fd2 0x171c0048ae901f2) (w 0xa7c163825506aa 0x17ac03285a30456 0x14ca07cc605004e 0xcd4033815b0172)))))) (q (q (q (q (q (w 0x2cdc1858c5709ba 0x16bc0bd817f0302 0x19407c851b0fba 0x298207cc0270c0a) (w 0x23d444d880d051e 0x2ba43ea822b976a 0x181401385eb0b8a 0x12c631423581f2)) (q (w 0x21c454284bd110e 0x11d43cf80c90eaa 0x20346db89ef1472 0x232c47a832511c2) (w 0x276177809c853f 0x12441a383a10965 0x1e7c3cc872712fe 0xb1e23e8ae913de))) (q (q (w 0x28e43aa82a90a7d 0x27bc2ca879f15b2 0x2ba416388d9064a 0x21bc190802a858f) (w 0x351425e86790596 0xee41fe83f90cb2 0x158c23a80d1075e 0x2d0470889a7093a)) (q (w 0xa5439387330cd6 0x32b43d687b30526 0x239c23e863316ca 0x1fa441088531b16) (w 0x8d42f582c711be 0x3e44e285c5053e 0x1e32015c605004e 0x218c19b813b013a)))) (q (q (q (w 0x18d426f83c110f2 0x10144578a850f76 0x20e43aa872712d6 0x16543cf87991282) (w 0x230446488c313de 0x8d42e2829f0056 0x18140138065138a 0x9e07c846501f2)) (q (w 0x3614015c9c3055d 0x215c41287270dae 0x148204ec8cb1766 0x2f1c4b9851f0d1a) (w 0x24544b5874d0d16 0x1e643d187270e66 0x13dc23e89ef0f3e 0x8d614781be81f3))) (q (q (w 0xa7e165892d05a1 0x16bc62b87d90171 0x115c28885a2858f 0x110e19984428783) (w 0xa3c15489991129 0x1d5439386a71496 0x14a423e89ef0f3e 0x12ce1478c6888eb)) (q (w 0x213416581dd0781 0x21ac0d982ed1102 0x196404989990cf2 0x304c1cd82a30552) (w 0x243c5258bc71682 0x19ac52a87bb0d16 0x1c9c39989150d4e 0x27bc3cf87a50eaa))))) (q (q (q (q (w 0xd64192852908fa 0xf06013806508ea 0x37c250808b077d 0x196c42a87090d2a) (w 0x104c1cd89c3000e 0x1ccc48a874d14aa 0x30c06487270dae 0x166c51c879f0f46)) (q (w 0x236c19289ef105e 0xf043ed88131086 0x100a1e0c02708fa 0x12c1778209191a) (w 0x15a40d58863097a 0xe4443c89990f76 0x313c3aa87270f02 0x166c3cf87a119aa))) (q (q (w 0x231437b89ef0a52 0xf0601383c11182 0x1e94155866b0125 0x166c4ee8999065e) (w 0x1fac2ba42ab864a 0x14a415585d911c6 0x128442a80de8557 0xaac42183bf1386)) (q (w 0x1c2438d8695029a 0xe6c1d080070cb6 0x124c5e38c130826 0x29543dd868b121e) (w 0x1ccc48a876f0e9a 0x1e8c3aa87270dae 0x111c4f7879f0f42 0x123a003c32508fa)))) (q (q (q (w 0x1eec43c88630ad2 0x166c3cf8727189e 0x230446286f713de 0xf0428784c1000e) (w 0x275c4cc4007804e 0x1e7c3aa8727154e 0x23bc192859b0c52 0x23844128857176a)) (q (w 0x3e607c832a8557 0x1e7c459814f1685 0x27bc2cd85bb10ce 0x23046c488db0e4a) (w 0x1c32582ab01f2 0x2d046604007804e 0x1c9c48a86a71202 0x14a431987ad0eaa))) (q (q (w 0x1a045fb867481f3 0x1eb464089730eba 0x2acc1dd87490efe 0x3e2155c52908fa) (w 0x362c6568ab30772 0x23b423e852911ea 0x1fa441088530082 0x9c00388c911be)) (q (w 0x9e20f83aa800f 0x390c04285110b6e 0xf061ae80f98272 0x15e44a98c51102d) (w 0x243c50681cd0e46 0x1b0c38180cb195a 0x14a423e88fd1806 0x1b5c3c341cd88d6))))))) (q (q (q (q (q (q (w 0x3542201c7270d36 0x1a64491810702d6 0x62c06483870a42 0x1e302800682d7) (w 0x104e238877b13c5 0x5aa23acc4b1509 0x5ae17185ef04f6 0x123e3a9896f124d)) (q (w 0xaae3a48b570555 0x149431c836d0be1 0xdb63d6877f0e92 0x13f427d895517c9) (w 0x1d243bf85f106da 0x128614786a686db 0x1444299c35d0c85 0x16de099830a8af3))) (q (q (w 0x19d402381b103ed 0xee43e841b18cde 0x4ae352812a8b77 0x17c61a0827b06e9) (w 0x8b2314c9ef11e9 0xc8c33b463998ae 0x115c56e8cbe8caf 0x67c29b468d940a)) (q (w 0x1c6c0a6857b0aea 0x13d427c86850cc2 0x19046fe89c4833f 0x23d229bc41f0ab6) (w 0x1714007455b9c6a 0x198623e89e88c83 0x124414d8299194d 0x18ca14cc7270d4e)))) (q (q (q (w 0xcdc4ab407d80fa 0x1bde6158a108537 0x4ec258898d07ad 0x12941b6470981ce) (w 0x11c4624859d0b3e 0x14a445d836d8742 0x214c41088ed1626 0x192c46f87e911ea)) (q (w 0xb32252c2ef0c0a 0xb3238fc03b007a 0x11c44d5477b935a 0x337432b478d8742) (w 0x17c447e816b0db6 0x13f427d828f068a 0xbac5c98633142e 0x1bec3a4877f0f5a))) (q (q (w 0x1e3445d84031626 0x21bc06482e30316 0x23d4429882111da 0x181432588df0fd2) (w 0x5ae00381ef094a 0x2dc4284863d04e1 0x9c65e480ed05da 0x1e743f1835515f1)) (q (w 0x17a2252c4b71c6e 0x330c0e0841d065a 0x1c29b84a509b6 0x62c3c688bb065b) (w 0x162c138886f0192 0x23b42ad888508ea 0x1c0b5860511be 0x2dc41aa87e282d7))))) (q (q (q (q (w 0x38da23ac4bb1792 0x11041d644a58e12 0x55c08a84ab0f2a 0x13745f4894d016a) (w 0x107c29b844319c2 0x195e07689c8875b 0x17a413a89f70959 0x1c26661841d00f2)) (q (w 0x2a5c47088391179 0x162c2218a2f09d6 0xeb425286570e12 0x187c00384bb05de) (w 0x9d422b43ad82d6 0xf5c25684b10a1a 0x38dc57c813b131a 0xc0c1288334894b))) (q (q (w 0x2534099822704ea 0x14dc2218ce109ba 0xb32113c61f083e 0x3cc1aa8357140a) (w 0x1e3c69a8cda84a3 0x184c307825103da 0x129457c813b131a 0x14246a343359c6e)) (q (w 0x133c0ec863d1c4e 0x205229bc22905d6 0x28bc284850d07ae 0x1c38484430a6e) (w 0xd546a64537802a 0x81a267c4cf03b2 0x10742f4826984d2 0x5426d8cc30346)))) (q (q (q (w 0x13ac54b87628347 0x68c2c58443145e 0x14dc309860f099e 0xeb40278227066a) (w 0x68e0b5861f000e 0x115a19aca990c65 0x168c1d6cb3707ea 0x4ec4c684af1262)) (q (w 0x143413a800e899f 0x2be409d898d099e 0x33cc2d180f6899f 0x9d44fb4537895e) (w 0x10f422081fa8ec7 0x389c0d487630b7e 0x1424286801103ae 0x133c40f82290a6e))) (q (q (w 0x53c58982eb044e 0x192c00381a3096e 0x2a5a0d1c16b0c3e 0x89c00341a989d6) (w 0x6a451741fb82d6 0x1e426b41a98136 0x93c0e0443d895a 0x93e284850d1c76)) (q (w 0x162c22181a9087a 0x1c0fd84a50e12 0x10f60d1816b0c3e 0x28bc25a8b5b0759) (w 0xeb6003813b131a 0x13ac19ac3250669 0xf5c128809b075a 0x2be409d898d0c26)))))) (q (q (q (q (q (w 0x10f411381a30c3e 0x17a2128c00702d6 0x330c164841d04ea 0x160426b41e383c6) (w 0x28ba220c443075b 0x136c0f181c10666 0x383a0f1c0070882 0x162c22181a90c7a)) (q (w 0x142428680110ec6 0x94471b861303c6 0x187c003843d044e 0xeb20d4c1a302d6) (w 0x1c1968443049e 0x89e12681c083c7 0x115c22084db07ea 0x12bc679853701d6))) (q (q (w 0x162c3b1424d899e 0x14242868a970022 0x78c04d824d09d6 0x12dc26781fb1c6e) (w 0x5ac30f80070352 0x2a1c26f409b8346 0x5ae25684af071a 0x248a0d1c92310b9)) (q (w 0x56c06741a99362 0x3cc1aa80b9060a 0x412079c13b04e2 0x26cc31941058192) (w 0x163444a41e38a4a 0xb542bf41fb9126 0x22542fc888a849b 0x286a127cae91126)))) (q (q (q (w 0x1434705425186aa 0x2814526432d8a12 0xeb6284850d0952 0x21da21ec18b03c5) (w 0x11062c685f914b2 0x1296574890b1009 0x239c4768d6b1109 0x26e04d84e68953)) (q (w 0x12bc67987a70a6d 0x136e20187ac899f 0x226c17ec28f05f9 0x30d426c44e791ea) (w 0x2edc451453789be 0x217a2bfccf910ce 0x9e444e88750086 0xa443c840438eea))) (q (q (w 0x3532021c043115a 0x20cc0aa458b940a 0xb222dfc0ed05da 0xbac33281dd04ea) (w 0x26c05b850d0a12 0x10a2f4c605000e 0x2dc27580070b7e 0x19962f480510136)) (q (w 0x26c05b84eb0085 0x1c33284bb0bd2 0x12c41f9861c8087 0x12dc07682ed0b7e) (w 0xfcc509836a87e7 0x192c2f480431b42 0x10e04d80070c0a 0x22741b5c52906d9))))) (q (q (q (q (w 0xdb63e58803106a 0x1ffc3e3836b1115 0x2a411e825686d7 0x215453582d50312) (w 0xbdc1b58a1f08a2 0x306419f830f0f9a 0x29cc37687810cd6 0x1ebc3d986d70dc6)) (q (w 0xdb440887ad0f56 0x1f2447e423d95e2 0x1b8c3358c831742 0x1eb43d587b30512) (w 0x14a416a83a1076a 0x1f8444a88b71022 0x1b7c187884b1032 0x8f6578823d114e))) (q (q (w 0x14941f2846d0761 0x1b5c387874d0cd6 0x1ecc16a83a108e2 0x224445987ad0f62) (w 0x8f47148cf911b6 0x2d64520423d95e2 0x1b9447a4289915a 0x8f445688e111de)) (q (w 0x10c0f784a50ae6 0x130404d80b709d6 0x1814325423d8c0a 0xaf21b6c14f06d7) (w 0x12c406881a3068a 0x2bc42bf89bb075e 0xb4c1b58b128347 0x1a6c3718a730346)))) (q (q (q (w 0xdb414486330f5a 0x13ac003823d096e 0x68e021809b016e 0x1e4a11ec60518a5) (w 0x8f40d180430136 0x10e0d180430136 0x10041ff843908f1 0x14940f880448137)) (q (w 0xe844a8823b07ca 0x2e4c29484710c32 0x7c61478aa48347 0x11d211dc1ab0405) (w 0xb2211ec2eb0cae 0x248c19b869d0aa6 0xa2643788e70c6a 0xdb64308d3110d1))) (q (q (w 0x201c3e7840316fd 0x1a6c69883a68763 0xdb41d889ef0f3e 0x9441d642898512) (w 0x248c43743a785d6 0x168c1e643ad93de 0xe9c19643b18b8a 0x37521d3c2eb04a2)) (q (w 0x137c1ab89ad0276 0x12d43de82cb03b2 0x7661d382eb149a 0x1eac34d898b0759) (w 0x8f40f782890f5a 0x94430283a70762 0x764068804305d6 0x27ac5044289800e)))))))) (q (q (q (q (q (q (w 0xa2443388df11b2 0x8f430283a70762 0x10c00382eb04a2 0x290c3ab885c847b) (w 0xeb62e383b08513 0x32fa1d8c5c719d1 0x1e644b589ed0b8e 0x14341d883b593de)) (q (w 0x1c1d684eb0a12 0x1aec31a43b18c0a 0x226445d80c9068a 0x2a8c14443cd90de) (w 0x28b40144289879a 0x1d4c36a81b71706 0x26040538701039e 0xd1414782d51452))) (q (q (w 0x2264429882111ce 0x209c41c40298fd2 0x26244c040a79116 0xa3c192834505aa) (w 0x2ba401480a7079b 0x22441e688de814f 0xa2425d80a7814e 0x10c30280070762)) (q (w 0x171c3a1423d847a 0x1ec43a685210316 0x379426f428993da 0x17142868d588763) (w 0x36dc00383ad0b8e 0x8f60218605047a 0x2be4320826d19b5 0x12bc0b581eb01e2)))) (q (q (q (w 0x3c42758a5c81e3 0x100c36d8749061a 0x2264410828f068a 0x2172078c7e910de) (w 0x7ae144816b9486 0x33cc136c0f508ad 0xbac1d381d904a2 0x171c12c41d9896e)) (q (w 0x94602585090a1a 0x171c67985a304b1 0x12dc177804b04a2 0x168c22b42518c0a) (w 0xa262e38cf3095e 0x14340f585b501e1 0x94414484eb0a12 0xf6c0f7860503b2))) (q (q (w 0x1c021823d096e 0x7ae1e6816a81e3 0x207c14381d7187d 0x168c1e180e708ae) (w 0x33cc25684af05de 0x75e30284b7099e 0x9ac0738d730199 0x55c61f8b150236)) (q (w 0xbbc0258259050e 0x136c31940cd896e 0x7ac3f4886f1042 0x13ac284850d019a) (w 0x3c430281d903ae 0x8f425b83db03de 0x139a073c0070086 0x8f430281d904a2))))) (q (q (q (q (w 0x3c607380070086 0xbf4284850d0199 0x76447a889b03ae 0x8f407380f10c0a) (w 0x3632066c043000e 0x2a073c8bb0742 0x208c44288bb0c02 0x23442d40f190de)) (q (w 0x3340b58a4310ce 0x3c309871e82d7 0x171c196894d0022 0x1c1d685090a1a) (w 0x290c1b641d78c0a 0x7ae2ca8a8483b3 0x1e7c39381d919a5 0x181407883250c4a))) (q (q (w 0x10c003827103ae 0xed407341d7819a 0x8f63d48d5883b3 0x13ac284850d03b2) (w 0x5aa0ecc0e7075a 0x7646db80a70976 0x1c30281d701ce 0xc22053c0cd0086)) (q (w 0xcb414440e78326 0x33ec0e0416b8b8e 0x168c31e8e3b0f1e 0x181425b879d19e6) (w 0x207c25587848327 0x10f443741d799be 0x392447441d9866a 0xe4423381d911ea)))) (q (q (q (w 0x75c1e183ff0802 0x13ac196835501e6 0x9c4026816b0326 0x158c00384b7019a) (w 0x1363028043014e 0x224443981eb1125 0x27bc3cf8755079a 0x10c144855b1672)) (q (w 0x1c05384b7019a 0x23d2053c04d0c0a 0xcd42ad40f3847a 0x13ac284850d01e6) (w 0x334302804d014e 0x2ada026c043000e 0x2a8c3fe40a784f2 0x3ce2448a01019b))) (q (q (w 0x23d20b5cbbd11bd 0x209442b88bd01f6 0x22b45ac88e10fda 0x64e2d688de81f7) (w 0x37ea0ebc77b16e1 0xb2413a81d986c6 0x142417581d903ba 0x1c02680b70a1a)) (q (w 0x3b417681d683b3 0x7646d080a703af 0x13405b850d0a12 0xbda053c605000e) (w 0x19fc0ecca690396 0x1bb43358b9b15be 0x1eac3d984830dae 0xc3c16a82530f5a)))))) (q (q (q (w 0x22ac44c87fd0a52 0x30fa0eec8f51b8e 0x7ae1438c830386 0x25c45ac889b01f6) (w 0x198c37087ab0ffa 0x77446f40fb81e6 0x2bc4260857301f6 0xa601488f481f7)) (q (w 0x2d646db81eb1135 0x1b8c4b587fd12e2 0x64a0eec79f0f32 0x2ba40ee82f10052) (w 0x142402182ef01f6 0x29c07984bb0a1a 0x13405b84eb0c0a 0xf344444029800e))) (w 0xa46d082791bee 0x181405380f30976 0x1c02680b709d6 0x53)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,136904634491094),(4,999919526551707802),(5,45084876021785),(6,70730056554731649060651064),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169328549060628),(19,71032583243129772234465454),(20,139654688719067),(21,762591920384044119604603256838),(22,14832672962),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,140204444532860),(34,342297763620593673),(35,145140366901257),(36,145140367032329),(39,13423018121),(40,13423149193),(44,15089778950057228369924),(45,129758010237125),(46,10940022933),(47,792373507637275007030577659936),(48,1540300897656692758),(49,188022595969046),(50,126458535788730),(53,13691617436),(59,14942214005766452543494),(60,126457461932231),(61,210015244476471),(62,69825297309718),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,1540278906820091926),(70,69825901027369),(73,175925887434769),(75,68726054076475),(76,572025879401259078),(77,72544109439018734414512264),(78,127248814424268758606872626),(80,1540282755445858323),(87,999919527357005975),(88,126033542186047456325828627),(89,970583377699784130053646974982),(90,1269909),(91,1121522765952409786),(96,37783101309019473945083908),(99,2292112845403273363679029128904708),(102,837769594772889694),(103,10470228117),(106,572019282264178729),(107,12618144951404268347417),(110,421967250557172199599835668075929242042372),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(114,32702247757060326469492569090925101119817442705412),(115,103366643802266),(119,1148518521434792083),(120,1135017068535677052),(123,819742003801809042),(124,631425591033135778060893118623),(130,16926990841653790263918600),(132,1148557009375445182),(136,8560118005450527793189),(137,227055728476219),(144,15121510078609214046209153087049875460),(149,14757800614821955338267),(159,68727060881478),(163,230905831211037),(165,9408961005855381840073),(166,1486237360290619461),(167,1153058407294771353),(168,492783704000768033553331917126287441100839),(169,138551150026908),(170,7969822186296669520008),(171,986391134476705950),(175,9298158932676165722259),(179,210565000257558),(181,13135216814039457407012),(182,69827377897575),(184,188574767702071),(198,10805821596),(199,65289410679062857648423062),(205,22817759252),(207,4036581900696904129425281647761383694419410948),(208,126034132481866612198375459),(209,7464808253849359605931426540232743),(212,20736843798),(214,202317723689001),(216,528167416438781947352371425273775267119108),(217,1603350193733214249),(221,1135043461244567752),(222,71333560125763489681965218),(223,68726054076466),(224,11544101029),(227,196819493920803),(228,8560262138234816569415),(229,3568263526443546791099684667418794478014783506),(230,2219138109678865765685128925065700698574564153616018489348),(233,10846928735012546469922),(234,10847144907794660253730),(235,9187446935889221238937),(236,29233534107908906318995372638975379340299344248850),(241,69825297252384),(242,8523323606392395554974),(244,8523364145387386757278),(246,574473698252265855907775398024),(248,8389058585),(250,162730472685576),(252,27917492246),(253,1080992565644075062),(254,4685954936513512529970),(256,77078208559971686550274263),(270,563009331009085466),(271,1914091971288031279),(274,9298239979326039851120),(275,12684951717),(277,76776087758502074971570274),(282,68726054076471),(284,11216124833512066236456),(285,8560081976655522889765),(287,1616846146054275108),(290,70730351788226114336702622),(291,1053964920901877919),(294,170428463505430),(295,8855491124150649929782),(297,4685914399168258334775),(299,3568263526443546791099684667418792828747341842),(301,27985281092),(303,1396163717200535577),(304,15680011712221449371686),(305,16107577515),(307,131954214576300),(308,8560118008751278309512),(310,968387181864665239),(315,1441249191698858040),(316,17047027771),(318,2545817330752501710854),(321,11216124826914795126824),(322,572011035054719035),(325,131953275027628),(326,131953275027624),(332,127254089670632093171892228),(333,860257354729111590),(335,616563659809352239834249511062),(341,8518926504459634921426323878494212),(342,1058449279075852442),(346,5050889510830800850404853612535982),(355,623989184424880182687106777235),(364,100065759141942),(370,136901680922682),(376,208922914275453),(378,5838954521),(383,1135039063197810812),(395,9445854489604351402137),(398,1711436585461309485),(399,4685914399168258359346),(404,25502392365),(405,9298239994716450775126),(407,107598382906308073802039302),(408,16912982202),(409,16913244333),(424,40135530192921),(425,122106156644342787438133278),(435,56629412683817),(437,141304291860720),(439,13577312604386650169377),(444,8389484585),(447,23623090207),(449,169330361171997),(450,3652793136153727483908),(451,15385071002860048744454),(453,139650191056955),(457,25636626463),(458,107606942218117505527971846),(459,462796979918535004008360628671263985942532),(462,229254751510547),(463,2883601),(468,128654404575394),(469,67103463590368790980288686),(472,75263823611785922618114230),(473,572004986935435337),(478,12027664488512367419458),(479,12027736546106405347394),(480,77078319217912082282799263),(486,972895725535862839),(490,963883583378350274),(491,1035941177416278210),(492,1035945575865442498),(494,27985068067),(496,279256165937184806),(497,180324806475784),(499,9187383865151929393300),(500,1531268957846528037),(501,999917328803635350),(502,56630352355378),(503,1153061707239186583),(504,56630352240681),(506,129205234262191),(507,623988883263422019092392083603),(509,571991241563504672),(513,15532482791228523462660),(521,4169450608248899690569),(525,238046012424211),(528,119860459299015),(530,102265051635863),(534,896368328770778159954463834154),(537,16107839691),(538,62129655603273),(541,1135039062392660177),(543,8080606259921722556562),(544,13577704450542265000034),(545,138554573168861),(550,1657386792527847503),(554,855787295844196515),(555,113261375897751),(558,8191345281054673428652),(564,1585336893124976672),(566,193520355352649),(569,12396716465226540220488),(571,69825901289545),(573,131955422773448),(579,1540282755446251587),(580,1144052856300699774),(581,14647124667723489001476),(582,3137883),(583,126045016344630415415443460),(588,53881573244978),(592,231453774987319),(596,1135039063197548668),(601,209463542431799),(616,28186763323),(617,210019204644991),(626,8191340768108593004690),(639,1540287703517159503),(642,202317723697199),(643,1387141674337493012),(665,1153061707239088287),(666,9408825884121323061434),(667,8634076146023695663258),(674,195720318099492),(691,999920628009640090),(694,5192928283219387810074863796429015),(695,927851486079336520),(696,14351972229807048187922),(700,1153061707037761695),(705,1441220604195168281),(706,245135098992517563206298812420),(709,594281344155407496812338331784),(721,9298158932677239464095),(724,9408924958364316131486),(725,1148554260595982494),(727,122608164495519),(729,9408979024653212958903),(731,986392784549527709),(732,138554573168874),(733,196819494297667),(734,9372081014206616059963),(752,23891632173),(753,138554169589859),(760,11806425144722022850592),(762,391847256401567769),(763,8855364992571938938989),(764,62129588420681),(765,70126220762173494508462216),(769,237501088940082),(779,8855337967675237072946),(780,202317723410480),(785,1711499815500619836),(788,208924256993406),(796,70729171052472615656767642),(798,927846539149631651),(808,14351864145614343290884),(809,27985420401),(810,14499438098204019703812),(812,14647012050793696116740),(813,14794586003383372529668),(814,208923316928637),(815,14794631044877875544068),(816,51682885550100),(817,3416189),(819,53881573244964),(820,22885146684),(821,3547457),(822,227055728476210),(825,1058450378587496602),(826,14315015698961427202052),(827,14499483139698522718212),(828,14610163604140780027908),(829,14794640053176776130566),(830,14942204997467551956996),(831,11807303349947962114093),(832,14351918195407746891782),(833,145655974592827369775372087065332959723524),(834,14610172612439680614406),(835,15495535255487798001684),(836,130869835760325128897200163),(837,2785285),(838,9408767321931125080118),(839,233103042428978),(841,3252503),(845,3449113),(847,2793753),(848,3186971),(851,231453774987314),(852,235302065684530),(853,3514711),(854,3514715),(856,3252519),(857,7969853728537095381128),(860,3449129),(863,3547433),(864,3186987),(865,3219755),(867,572013783364026447),(869,3547451),(874,3416373),(875,3449141),(878,3547445),(881,3449143),(884,3547447),(885,3959873561),(886,3416379),(888,3383643),(889,8523395679932774727833),(890,106663500726277),(891,53881573097497),(894,1630362445917511754),(895,3416411),(896,229254751731762),(897,3219787),(899,3252551),(901,508963389050642505),(903,3449161),(904,3481929),(905,3514697),(906,50033618190409),(907,106663500726289),(911,873799495061880978),(912,841822198813586635986598674436),(914,6308945945),(915,3449173),(917,1053968765031170098),(919,23019110432),(921,3449175),(923,981891382267494490),(925,873800593164091450),(926,873790697559441448),(928,2809981),(929,927837191354384408),(930,423386199232012313),(934,3514721),(935,9445854494552153727129),(937,3416421),(938,3449189),(940,139654621216831),(942,210015244443679),(944,117269973957713831009583108),(948,309517654766519300482734194738),(949,3416427),(951,3481963),(955,2515296122368746694291070814126084),(956,1053948976305422442),(960,3481969),(961,1616825255333347348),(962,855784546259722390),(963,841892324332669875820286754820),(964,4169450608248899756111),(965,873798394140835894),(968,9371846801739104632882),(970,1058466322244468931),(971,20670013481),(973,28186746940),(986,968378385838825619),(987,1603321603276742676),(988,100066833662009),(989,22818037785),(991,202317723410473),(992,188421),(993,28186763326),(994,210015244476503),(996,1441184869865873447),(998,8523309082),(1006,139652943757487),(1007,1720444882952609847),(1011,101167351193623),(1013,131957099831405),(1015,1148536114761744543),(1016,17613853160288775911932482322849480708),(1017,774712605671735459),(1018,195720318378052),(1020,3137899),(1022,1720477324451766366),(1024,1053962722549948575),(1028,13577884630817082015850),(1030,1144042956669296749),(1032,210015244501051),(1035,196819762864166),(1037,8523849783),(1043,1053942376752324662),(1047,68727060750409),(1052,68726725337161),(1054,25636626511),(1056,981897980142665818),(1058,1387141674270343193),(1059,139651399532613),(1060,75263602201309745218134152),(1062,1148520721666203814),(1064,27985109060),(1066,169328817659940),(1068,169333179736100),(1147,972895730301067417),(1148,9408839397120100917434),(1149,563012083009601604),(1150,14462598659850004201478),(1151,1582191371073917402547305542893572),(1152,195720653889581),(1153,986402131136774339),(1154,1040453574210543817),(1155,25502392428),(1156,25502392433),(1158,139104127639708),(1159,22817685533),(1160,2271830445472209030955562512285702),(1161,3383607),(1162,28253503523),(1163,1541626551262151142884897198227460),(1164,1080966173539803194),(1165,1062978719374139562),(1166,1541626551262151142886546465669124),(1167,131957100691615),(1168,139103053766828),(1169,18790686742),(1170,441402795825184788),(1172,26296424243130092193464339),(1173,56631157776457),(1175,3481957),(1176,999920078253678739),(1177,3481959),(1178,2941239),(1179,2089303614319446410256819423412228),(1180,1531323939065315382),(1181,199018785882154),(1182,13356228766),(1183,3121515),(1185,199019994112074),(1186,1121523314097201315),(1187,199019188805674),(1188,1342104578082299938),(1189,1769969080590188548),(1191,172627285237786),(1192,195719647010852),(1193,3383655),(1195,572013783833624614),(1196,1261139847260536854),(1197,1121523315238314150),(1198,1040449724912836774),(1199,572011035054719026),(1200,3137879),(1202,195735887355940),(1203,195719982514212),(1204,1148538315932745878),(1205,3383679),(1206,2924853),(1207,3416405),(1210,369328158551719956),(1211,369325959125696537),(1212,2924885),(1213,369335305377226772),(1214,3514709),(1217,210015244476475),(1218,1053959971824083030),(1219,138665908974841367788668502024),(1221,3416445),(1223,25502392379),(1224,22817726469),(1225,572019282331549744),(1226,227057674731582),(1227,68727060529199),(1228,1603350194404778020),(1229,1144036913717887150),(1230,1896151796926922802),(1231,1612347497383387183),(1232,24093122622),(1233,23891599365),(1234,2287666511907308044324),(1235,12618716999275512823830),(1236,3137877),(1238,113262516822174),(1239,1134990677303345239),(1242,210015244443710),(1243,24025817126),(1244,196819494158374),(1245,24025817158),(1246,3121493),(1247,25703719025),(1248,1715904447135498260),(1249,310768716663095302),(1250,138553365061829),(1251,562982942528651300),(1253,1148531167496462499),(1254,986392784549527699),(1255,107603548611752918073442322),(1256,1040432681274646678),(1257,2892117),(1261,16644915299),(1263,208915598811195),(1264,9297996752507615272985),(1266,59380540686404),(1267,3383639),(1270,210015244501047),(1271,3113085),(1272,210015244443703),(1273,28186746988),(1274,1040449724912705686),(1276,162731479343121),(1277,16644972643),(1278,57491281268285435705404506314727538692),(1279,59380540784713),(1280,1144052856300699772),(1281,196819494387719),(1282,113261375971486),(1283,169328817618969),(1284,25502392427),(1285,12618036868861838114889),(1288,22817685529),(1290,1116993324109840424),(1292,7584178249),(1294,7379517353343062786102),(1295,175925820317728),(1297,1441182670104338464),(1298,65304572463278751731050665486145601540),(1299,139654084739231),(1300,4685752248689140056102),(1301,208915598762044),(1302,23891632205),(1306,1657386792527667248),(1307,231453774987323),(1309,25636626519),(1310,70730278001249820706619546),(1311,486442641329299481),(1313,1024025),(1314,70730351792736862132076738),(1315,12544231874319595659268),(1316,1044962120432017571),(1317,22817726484),(1318,1121496923871953046),(1319,562999985160257561),(1320,193520154107984),(1321,1585329197349003337),(1322,22817726532),(1323,22817759305),(1324,202317723697193),(1325,68727060840521),(1326,23623090201),(1327,1612345298024800335),(1328,563009333626552370),(1330,1396146674501730326),(1331,3615985224646304251954),(1332,172627486793754),(1333,196819494035491),(1334,65289927183393321821347976),(1335,25703366724),(1336,3615890634208977502249),(1337,3449191),(1338,1035941175671111782),(1339,4685896363877215911974),(1340,193521630560329),(1341,1612345298024587305),(1342,1387139474911428633),(1343,927837192025522216),(1344,175926021652497),(1345,572015983461122086),(1346,195720318345257),(1347,100065961246871),(1348,196819762864198),(1349,9408807860376494784662),(1350,11437260581316170539046),(1351,23690453100),(1352,68725785460768),(1353,8389378080),(1354,59380540710982),(1358,30830375736082308503060484),(1359,562982942528651305),(1360,3121511),(1361,3137661),(1362,8389017625),(1364,13135162744458602962995),(1365,70730351788226115544768659),(1366,208915598811243),(1367,25703464992),(1368,193521630388249),(1369,3800470683630535589958),(1370,38387195243446457565069385),(1371,102264782954554),(1372,195720653922345),(1373,25636626491),(1374,572013783833788466),(1375,31133455808773400576704534),(1377,180327490854982),(1378,22817611796),(1381,69827377422358),(1382,23019380830),(1383,187473981096004),(1384,24764194924),(1385,68727060922448),(1386,68727060709449),(1387,1896067126008225817),(1388,563009333626593330),(1392,1582161660512826952449269436645382),(1393,3800470681981268148294),(1396,15705358435),(1397,1148554259388391598),(1398,1153061706769293471),(1399,6308904985),(1400,12483739699),(1401,53881573285929),(1402,1585318750780448837),(1404,76170997591842810142089363),(1405,1053944575775555645),(1406,9372081028507650031742),(1407,109414226288823),(1408,1040435979809480854),(1409,11585127268431583174682),(1410,1040435979876753577),(1411,563012083076694076),(1412,68727060922409),(1414,7969898772228406386757),(1415,1058450378654703779),(1416,25636626523),(1417,9445854480257496055977),(1418,9187383865151929393302),(1420,60755311598650549368701076),(1421,139652608213087),(1426,199019188805706),(1427,1540282755714834502),(1428,1540300897656692806),(1430,569483248557709473859642834972),(1433,2089281327771039405301756061679620),(1434,138552223965340),(1435,16913244349),(1437,1540282755714834454),(1438,126458199302230),(1440,22817685581),(1442,11275329595),(1444,210563054059570),(1446,2089303612203088261587729672962052),(1449,229254751731771),(1450,140200215601210),(1451,23623090193),(1452,1144016572148334655),(1455,21103076649220553042591711637287256068),(1456,973055027054585144357029019652),(1457,27918327902),(1458,4685954936513512489010),(1459,1441221707330707497),(1462,202317723467817),(1463,25703407684),(1464,968378385838825625),(1466,23624032350),(1468,999917878961954969),(1470,188025011888150),(1471,3440765),(1472,12987588775371285798936),(1473,1751945887061426180),(1475,2941209),(1476,16980328538),(1480,195720653676585),(1481,24696987725),(1482,68726725369924),(1483,819738703454191666),(1484,169328549183517),(1485,169328750559261),(1486,23623090205),(1488,175925820325919),(1489,188022797295638),(1491,231454378844210),(1492,1585329197550247968),(1495,1040449724912951449),(1498,139652339056723),(1499,4161232921),(1500,1769960285570908164),(1505,9445854489053589078169),(1507,2785299),(1508,1121518367435841689),(1509,169328750395421),(1510,25569517630),(1512,10441199443482421362692),(1513,1540282755445907475),(1514,210021083725951),(1515,136353267695774),(1517,1270064574820999191),(1518,1878059875398467634),(1520,27985420347),(1521,25703718971),(1522,2292105426830165765949484571869188),(1524,120960977551519),(1525,56831109137904124992277285376623132694),(1526,12765570287405265018909),(1528,9150625510284716163218),(1533,1121523315708190921),(1534,188022797295686),(1535,188026622558295),(1536,10805821589),(1537,279798931323641768027426439172),(1539,900812292034797608),(1540,139653412798563),(1541,22817759300),(1542,209463273979936),(1546,195720653922377),(1548,24696987665),(1549,196269402898482),(1550,210563658039346),(1552,572019282264440900),(1553,995399983804268701),(1554,1387136175772565529),(1555,169882130669609),(1556,11806425148020893351983),(1557,187473309876274),(1559,1715923141182242890),(1560,129660651731338809508601876),(1561,190221820583962),(1564,11437233557518980341782),(1566,13825794206),(1568,486442641329258546),(1570,1896052830545313828),(1571,1896074820777869348),(1574,8560262138234951237701),(1575,231455587139625),(1576,1342104577746755623),(1580,170980635459634),(1582,22817759257),(1584,1148554808607236286),(1590,170849024859902946555495235588),(1591,170849024859871421358103642116),(1593,7969822187946138304648),(1595,986407080079646870),(1596,1540287703517159497),(1597,1751954682080706564),(1598,169328549142548),(1599,9408960992110412554423),(1600,1585336895406792781),(1601,170428463505446),(1603,229256563671090),(1604,11437553313642615029798),(1607,999917328266371222),(1608,12545227169836170674205),(1609,186922815856717),(1610,8670969634170040967327),(1611,12617996332616565317663),(1612,3121473),(1614,3800452665383399768119),(1616,562982942528651284),(1617,8560329686730864517286),(1620,139654621479007),(1621,188022327394326),(1622,6308945949),(1623,170430141227039),(1624,579413671530262612657850040474),(1625,96718677534442727338729509),(1626,38386752472029849033523238),(1629,1040442028197167250),(1630,1612345298024915023),(1631,927841590474686518),(1634,1157565308880224491),(1636,534854781291855223646099546248),(1639,1715905546915610656),(1641,1531350327344734310),(1642,68727060840516),(1643,14462751801482010001480),(1644,195721459228708),(1645,986391685037899923),(1647,8560262138234951712904),(1648,1058467972988494019),(1650,8389492777),(1651,855786744746107034),(1652,1135020367473262716),(1654,195720318345284),(1656,1531362421972631634),(1658,1040427732599865507),(1663,1004412131129745566),(1664,69827377856571),(1666,122607896027295),(1667,571994493996662073095202496662),(1668,1121523313560445097),(1669,68727060635716),(1670,8389533769),(1672,968380583385489559),(1673,11031495253841127014404),(1675,11806479219254102523949),(1678,968378385771577491),(1680,927843789497942074),(1684,67103315993896003271114898),(1685,75264155603631956639121576),(1687,927845989125177494),(1688,68726658228297),(1689,968378385771602073),(1691,65798368007487139863547262943834980356),(1692,8670956115124821655739),(1693,255040736181485135105280311300),(1695,68726657876010),(1696,963870384338944063),(1697,139101912670395),(1698,136901614297225),(1701,140203235983511),(1702,72544109294885952004866184),(1705,963883581633183830),(1706,9408879927315576184991),(1707,132506654589079),(1708,1144027566728003710),(1709,1044962120969011358),(1710,1441220604396503072),(1711,1148544913002389655),(1712,1040449724778561682),(1713,9408663729243554046105),(1714,1040449724912951465),(1717,7584178217),(1718,8560226110537645736072),(1719,186931608207428),(1725,13135216779954597150788),(1728,1144046261109653599),(1730,1531363525645025348),(1733,1144052858179518559),(1739,117660227100730),(1740,131955757547603),(1743,139654621249704),(1750,100066832859173),(1751,138554573144173),(1752,76775645045663053291045066),(1761,229265087856874),(1764,16644489273),(1771,7969961827023786885278),(1773,1080966176425631856),(1775,1040435979809579158),(1777,11585672273255928922138),(1779,563009331210444826),(1783,69827377856599),(1786,138552827412563),(1796,9408825884671951233182),(1803,927842140230459543),(1804,14130485216627722174506),(1805,837769594772381754),(1807,986394981894971547),(1811,779216205366214819),(1817,1040435979876753583),(1823,13577938677308997992556),(1825,1058450378587398298),(1827,9372026982010902036626),(1829,138549740404773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2188906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee01f803b0969 0x15bc53f83510e85 0x13622f83b08087 0x247a053c0870b45) (w 0x3ce043835d01f2 0xd6449e804d0569 0x3cc305864306b6 0x13628586050402)) (q (w 0x19242b68e090c85 0x2dc302804d014e 0x1e00380290a16 0x9e0428087004d) (w 0x4e40af8e4300fd 0xb546504027804e 0xa3c4224029851e 0x2de19588c0809b))) (q (q (w 0x2152079c47d1119 0x117404040f98da6 0x3ee49882230436 0x2b3a0c9c5b702a5) (w 0xa3c5a441dd8a52 0x221406a88e683d7 0x15da06ac8f511da 0xb5416c42018a62)) (q (w 0x2964556887e8437 0x155a11ec77f0f3e 0x155a128c3d5007a 0x2514128425988c6) (w 0x224a128c55f07aa 0x27c2135c88b086a 0x2614135847d183a 0x1ee400687910c2e)))) (q (q (q (w 0x363dc800c84e3 0x354c674882f0035 0xa1e2eb80110ade 0xfc144c5d70021) (w 0x3384143855d1ab6 0xad60af8007004e 0x77e2af81df0aad 0x9ce2ab82730bcd)) (q (w 0x9c2eb8013050d 0x356a16cc15f000e 0x175c0098011007e 0x3217ec15f004e) (w 0x3324006c2711552 0x183c30880511c66 0x391c1c6827303be 0x1e7c0a9875503ca))) (q (q (w 0xbfc07d89070606 0xad426b8daf0bce 0x4cc0c6815f000e 0x77e30285a30012) (w 0xb64181826f0bcd 0x77e30281df166e 0xfc181815319e9 0x179c13980fb078a)) (q (w 0x4cc302815f056a 0x1c0ef855d0012 0x9cc1118cba84e3 0x2cdc17e83030bce) (w 0x57c0ef855d04e2 0x135a0efc0070c0a 0x32138c1df08be 0x1844028811b0592))))) (q (q (q (q (w 0x9643aa855f0c1e 0x188411681a70f3e 0x2cdc6d7830305fe 0x63413885d50666) (w 0x18140048133016a 0x77c0448087000e 0x46e4e2843e801b 0x644a2802d1a55)) (q (w 0x9c4302815f0236 0x1c00683c908b2 0x54c0f2400d83be 0x338420c803b1a72) (w 0x4cc09c84d71262 0x183c139402d89b2 0x54c0f28d61095a 0xb42f380fb0606))) (q (q (w 0x136430281330272 0xb626b845f1262 0x3ee00980110075 0x46e0af80270bae) (w 0x10dc27483a91845 0xccc7238d61071e 0x2cdc22a85e682a7 0x2714016811b02a6)) (q (w 0x1c006860502be 0x3dc3078a488237 0x12b425a81530976 0x46c04383d30baa) (w 0xb4302815f138a 0x239a006c007001a 0x240a016c8c31bde 0x391c4e2811b879e)))) (q (q (q (w 0x2cdc1834153800e 0x173461e822d0272 0xccc00385590aae 0xe3401f418d8c0a) (w 0x135c26c81391ab6 0xf401f8556834f 0xe342e683aa807b 0xbf401e81a7031a)) (q (w 0x18140af80070ab2 0x2609c800882bf 0x1c0af85cd0022 0x22640b8849c82bf) (w 0x57a0c6cd8b1192 0x3600680070b96 0x57e2ba87f90c69 0x356a0d3c2750bcd))) (q (q (w 0x29e05381df927a 0x9c6302800d000e 0x1fc01dc03b050d 0x13a413a815d07ee) (w 0x137c26c8437083e 0x1c2ae8605001a 0x3384221891a82bb 0x4e409d83010076)) (q (w 0x1574302800d02ba 0x69c006403b800e 0xa2201dc2710076 0xec30280070b46) (w 0x1a41998a4482bb 0x1c2d181e50382 0x157c01d815d0032 0xee302800704e2)))))) (q (q (q (q (q (w 0x32c20aec5671555 0x4ec4988333166e 0x21c1b285d502a6 0x3401d86050112) (w 0xc043f94153800e 0x157c26b84df0666 0xd940f3845f04b2 0x224043800d000e)) (q (w 0xee30281530076 0x54e474852b0455 0x340038559014d 0xec2e5803b0c0a) (w 0x19c59a400d800e 0x4ec0ae89308077 0x22641a280d4814f 0x69c18140d591ea))) (q (q (w 0x8b466d415d834a 0x320d2c333166e 0x305445e41c188ca 0x25ac31988ef11d2) (w 0x79e3cf87990eaa 0x179a115c6390615 0x27346b0422d8382 0x2143ee826f03be)) (q (w 0x340038273045a 0x604163422d8382 0x2cdc182425982fe 0x96401e841f17d2) (w 0x1c00681390302 0x2be46b04271845a 0x9c428d8d5b03be 0x7040068007045a)))) (q (q (q (w 0x146c6b08d5a845b 0x79c6d7890684e3 0x17dc58440d581aa 0x79e6748a7f0036) (w 0x2041c784d50615 0x3413781a7139a 0x46406741a78382 0x18440ab80e702b6)) (q (w 0x3584255813b0172 0x146c2f381a7094e 0x157c02881c1001a 0x16c12380070aba) (w 0x33e116800d0b72 0x39e007801303cd 0x110c02d85510f29 0x96403f841f17d2))) (q (q (w 0x33c2eb80e70272 0x704006822d0abe 0x64c0ae405b800e 0x440f282230bae) (w 0x390c2f340cf83be 0x33c04281390302 0xc0c31e80d4819f 0x79411185d7044e)) (q (w 0x15742af84eb0022 0x340e0805b019e 0x390c06a40e7800e 0x39c09c81811a0a) (w 0x33c2af855d0c22 0x34275800700b6 0x366424e405b8382 0x181402d40cf918a))))) (q (q (q (q (w 0x119400b827080b7 0x9bc4e640d58ab2 0x77c06a803d001e 0x16c123855908ca) (w 0x226206ac007001a 0x170406a40e7868a 0x28f206ac00700b6 0x16bc7218b370076)) (q (w 0x173400881390302 0x181423280d50032 0x36006800700b6 0x93201dc0850455) (w 0x177c009405b8dc6 0x34003803d0bba 0x1c2ee800c81ab 0x35606a80110277))) (q (q (w 0x342ef85dd001d 0x28643bc4157800e 0x4c2b7801b0ba6 0x1c00685df0276) (w 0x4ee003855d02ae 0x35409d85dd0021 0x3400385df02ae 0x35600680070b92)) (q (w 0x4e401dc35d0075 0x14441ae80088277 0x2c1206ac00d01aa 0x55e0f082eb1946) (w 0x23220adc325055d 0x22ac44c886f0bea 0x56e36b815a82bb 0x64e44c833902b9)))) (q (q (q (w 0x69e2c58c3d04d1 0x27020e0c7551331 0xc94483828f05aa 0x796192802883bf) (w 0x144400941e7912a 0xb8442d42278a1e 0x17b455c8c068457 0x8bc0de422d9012)) (q (w 0x1d54568822c837b 0x250c404422d847a 0xbc43d087810ede 0x8f60c48372845f) (w 0x108c29b80670849 0x309c3cb40af815e 0x23942ca88f084b3 0x9be2ee8bd684d3))) (q (q (w 0x239a08dc11b0025 0x2bea138c8ed164a 0x1dac13886231286 0x172432742739316) (w 0x104c46e42878c86 0x22e446388e511d6 0xa2647288eb0b1a 0x4411189cb0605)) (q (w 0x24dc16888968447 0x345a15ac0d10386 0x25a2163c31d1932 0x338426c83d702ee) (w 0xbf61e08bd685b3 0x532180c42f0a3d 0x24fc311431d889e 0x1fc09e432b8aea))))))) (q (q (q (q (q (q (w 0x14da033c067082a 0x26e209ec45b071a 0x4fc46e432d9542 0xcd64fc882c827f) (w 0x137a1a8c35f0f09 0xc743fa413d827a 0x2bd4067431d8af6 0x85418e436d916e)) (q (w 0x16433e871b0d92 0x273c2f08a2d0002 0x213c3f287530ed6 0x205a000c8eb0b1a) (w 0x1cc43af8ba3056a 0xee41dd884f0fca 0xad623e85311566 0x9542608ab30002))) (q (q (w 0x142c4638cad08fa 0xbcc46e853109d6 0x177c472806506b6 0x177c003431d8a16) (w 0x239218ec31d074f 0x23c413483a1172a 0x174418e43a99172 0xcc570431d8bb6)) (q (w 0xeb65ba83fc8757 0x18141d8c31d15d5 0x1d342ae83ac876b 0x23ec3d1856f0722) (w 0xed46748aad105e 0x17242e9801b0ef2 0x11f401f83b1000e 0x354c00780110072)))) (q (q (q (w 0x143c288831d044e 0x299a113c4eb0a16 0xc4433b431d8a56 0x19dc1888370875b) (w 0xc466488a8117ca 0x21d8c4331ad9 0x2acc15a896f121e 0x237429882f308fa)) (q (w 0x243c4be87708003 0x17bc13f8be5039a 0x123c3be8b930bda 0x427c84f511fa) (w 0x1f94179847d0b1a 0x2374475884f103a 0x176c1ad88e50003 0x7362ef82550982))) (q (q (w 0x9564c8831111f9 0x177c24d81cd00c9 0x13e464b41cd8ba2 0xc461e18d28856b) (w 0x69c43f84411101 0x15ac085810d14f6 0x12b469480f7049e 0x2ba42a483af12d2)) (q (w 0x176c05385df010a 0x20207bc089044e 0x42e04480af06a2 0x17443c0893301ed) (w 0x177c0e688dd118e 0x215420d827c81ef 0x12bc186876701a2 0x4741118a8913ca))))) (q (q (q (q (w 0x14dc04083af0972 0x1e1c1888d2910da 0x16342fc8d6b1172 0x213c40e87e5010a) (w 0x23942988089014e 0x225c47588dd0bb6 0x1a7436c8b990bbe 0x372414780f70e52)) (q (w 0x73446385d1112e 0x16341c340f7844e 0x3b443689230d32 0x30f407b82d101a2) (w 0x177c1ad88e511ba 0x207404280890bb6 0x23ac0e688c7109e 0xebc56140f78ba2))) (q (q (w 0x69e00b8310821b 0x12e4111cbb710d9 0x22e40d380af095e 0x214044852b0bf2) (w 0x239444b833911d6 0x17440e688c71152 0x93e2ed80f7044e 0xa4418781a9140d)) (q (w 0x25a406880ed10da 0x3474272810b071a 0x93c1af85db187a 0x73446380850112) (w 0x22607b88a9044e 0x3de476821d1129 0x22e2044c3a70111 0x7ec135410b8742)))) (q (q (q (w 0x224004826e839b 0x18ac26b4009844e 0x93e02283e483f7 0x241ae808904dd) (w 0x9be27a8bfc8013 0x8441098a9d04aa 0xaf406d85770aea 0x180c33586e90672)) (q (w 0x1db435486ab12fa 0x95614b847d0d4e 0x2a745fe819f14a9 0x84410982c101b6) (w 0x35342bb85750386 0xb6c441804b0ac2 0x21b445c825505a6 0x24bc12f8b41182a))) (q (q (w 0x1ba44be86ab0eda 0x180c35486a70d1e 0xa5c295858d0672 0x225c454816108fa) (w 0x213c5eb88c711ca 0x22426087e5103a 0x242ee85c90a8e 0x22a0cfc5c911d6)) (q (w 0x22e340865101b6 0xdc0198cab1015 0x358c17a886c84ab 0x220c0f085dd17ae) (w 0x2394454808904b2 0x23ac0cf8009118e 0x7444db40098b92 0x17b46498be4833f)))))) (q (q (q (q (q (w 0x96660c89910bde 0x23f412c859116c1 0x264423e82b50682 0x164c2f742599832) (w 0xeec13742bd84fe 0x197c09580b084df 0x240451680db0186 0x237442787e5139e)) (q (w 0xa3c3a985eb08fa 0x19417984c1056a 0x231c23e896f121e 0x32bc5e38b4c8163) (w 0x1ba4544899f14d6 0x2c439a87391266 0x2374463884f0fca 0x1dfc15e40b192de))) (q (q (w 0x16ec0e8839714e6 0x37415d8003000a 0x243c14782b504b2 0x19da001c44708fa) (w 0x300c47e85ed0b22 0x1b745cc82bd133e 0x1f9414780030e5a 0x1794223884f103a)) (q (w 0x11f415a80890bd6 0x1d7c3be88e511ba 0x239405886e10e62 0x372400488c7112e) (w 0x191c2bc85aa8007 0x19400188eb000b 0x1792001c0090112 0x2132058c3590212)))) (q (q (q (w 0x21b440b82e90386 0x1b643bf878714e6 0x220c2f787290d3a 0x16346b5827b043e) (w 0x1f94144800107b6 0x237447288c7103a 0x16cc26088eb06b2 0xc0048065044e)) (q (w 0x4e41ae83048003 0x4e400c85368007 0x3c38f40198276 0x1dbc134820081bb) (w 0xc341058a2b0f42 0x4e41ae80030616 0x23c4472808917ae 0x1c640a689428007))) (q (q (w 0x1c9c14c876f14aa 0x1f94504879f0f42 0x14c4478847d103a 0x237413784c111ca) (w 0x44638dc30e62 0x173c001412b8012 0x225c1ac86430c9e 0x2446e80650256)) (q (w 0x30e2000c001044e 0x19d432c808b01b6 0x286445d40038cf2 0x224c14b88a48013) (w 0x1764013868c8117 0x3252013c2b906b2 0x4ae2ec8bd706ba 0x4aa09dc5d905f9))))) (q (q (q (q (w 0x9660008089044e 0x2c62144ccc50c85 0xac24842f58176 0x192015c96f0daa) (w 0x600082590ba6 0x89c053801901f5 0x227200cc0010112 0x2294032c8a71432)) (q (w 0x2c0468e8d60814f 0x3ee6af8d5512d2 0x5f40bc813d12d1 0xb6631582d884b3) (w 0x190a17ec0eb191d 0x117c0fd42d985b2 0x2a1c22f84de83f7 0x20c0d289308623))) (q (q (w 0x193a0d2c089044e 0x4e429b43518b9e 0xd6e1e983d117ae 0x17942fc83c71171) (w 0x4ac472852b06b6 0x1dac2bd438791d6 0xc1c491820b0d32 0x136443684050c5a)) (q (w 0x4e42bc80eb09be 0xc42105c0d106ba 0x2f5c2fc88b90972 0xe1c4b484ad0416) (w 0x239429588eb0b1a 0x22411380050256 0xf1c0dd40058002 0x34a41d441bb86b6)))) (q (q (q (w 0x271408d81a5002a 0x1400c81bb010e 0x46e11380890002 0x69c69480150349) (w 0x46c46e88391172 0x9a400c80870376 0x23c40008089044e 0x14044813b000a)) (q (w 0x566aa87ee800b 0x4ac0fd8bd70162 0x62058c3590c86 0x1400080b1004e) (w 0x2c41a882270112 0x89c00283590c86 0x31a002c0010112 0x19ac08185270be2))) (q (q (w 0x1dcc118869b0e9a 0x2c94490876d0ee2 0x344543840509b2 0x25a429a82dd0316) (w 0x22e417e83cb10da 0x58440e87e51432 0x23ac4728005112e 0x2f5c12c81090bca)) (q (w 0x6611380010112 0x25a458080ef17e1 0x179400c80f51aaa 0x89c5eb82590212) (w 0x89c47c80010112 0x88a00cc0050002 0x1c4c56188b905fa 0x23ac29485490eca)))))))) (q (q (q (q (q (q (q (w 0x174c46e8bd70b86 0x225c4548339075e 0x3ac375886c804f 0x22a444b802712d2) (w 0xd8416c402797ae 0xa443c1854c8163 0x70c169830f0192 0xbf443687ef0596)) (q (w 0x237445485290162 0xd8407a8969075e 0x89c5eb80270ba6 0x6400280010112) (w 0xa1c00cc0190bb2 0x89c0448bd704b2 0x112448840278002 0x62c0358527084e))) (q (q (w 0x137c43683330262 0x84420282fd09ae 0x34c469f89431172 0x213c40e8001044e) (w 0x1e843b7831502c2 0x22a44c787a30e9a 0x17ac00c88f1000a 0x2f5c01388dd0bca)) (q (w 0x89c47c88e50112 0x174c002c0050002 0x23c409f88ea804f 0x170c01383af0032) (w 0x5f41444027800a 0x17645eb802712d2 0x89c00c80050112 0x1630280018002)))) (q (q (q (w 0x229c4558ad51139 0xa340de40199b2e 0x89c2ee8244804f 0x406a80070112) (w 0x31e1178e3e8163 0x3be6d782730efa 0x239a08dc6090001 0x36bc0e6821d0012)) (q (w 0x2252004cdaf01ee 0x34416040f784d6 0x155c0ac81c30306 0x105414b833909d2) (w 0x101413986e10a6e 0x47409e84df09b2 0x89c08d80190012 0x2c404380d5000e))) (q (q (w 0x146d780f70c7e 0x3c208dc0010c92 0xbb41758225045a 0x155409e8177059e) (w 0x3546d78007044e 0x3c600080b1000a 0x9c095c55f02ad 0x1fc1c7806700d6)) (q (w 0x4dc0988b010662 0x31a013c5b902ee 0x12a2033cdaf0abe 0x19c2ab81e1045a) (w 0x2564139877d1b5e 0x5640c180d101d2 0x105413984e90d32 0x14dc26f84d9080a))))) (q (q (q (q (w 0x1c04480f1004e 0x4058808701aa 0x46c0028227138a 0x9e31f80010c92) (w 0x2b62033c52b14c1 0x22644f88ab16aa 0x15741e2860b07f1 0x1c9c0798938818f)) (q (w 0x2240c989f3043a 0x182c57880b5022a 0x14dc08e816f0c1a 0x35400380c7015e) (w 0x9c6d780b1010e 0x89c002843b138a 0x34aa044c0010c92 0x2d62ae83c502ae))) (q (q (w 0x2d40578d070a6d 0x271421d8089010e 0x2c406a8007044e 0x9c00280010c92) (w 0x157c07740278c7e 0xb5415d81c30aae 0x137c20282730dc2 0xa5c0bc8337027a)) (q (w 0xd8407b80d50032 0x146d780b10c86 0x1c11380270b92 0x320c5cb40198002) (w 0x9cc0ae8af10dc2 0x155c202804b0386 0x4f426f83fd1a56 0x5e419b88010876)))) (q (q (q (w 0x9c32183610b92 0x35400280b1044e 0x400380190aba 0x1b840e182c08033) (w 0x34430a82730aae 0x137c4b484ad080a 0xce414b811d027a 0x190c06a80a70012)) (q (w 0x36bc5fd80f704b2 0x2c400c85c9000a 0x3ec0008007044e 0x89c058801904b2) (w 0x2152002c001000e 0x174c00240098dae 0x542000c001000e 0x190a002c6c50e32))) (q (q (w 0x32cc644401986b2 0x1b5c371866b055e 0xd144f78b7f0f4a 0x181447a4027864a) (w 0xa3c4388aa50113 0x29e175889b05de 0x172c08a80eb1ab1 0x173404e80bb030a)) (q (w 0x192c16a8029143e 0x21c43d2866b0522 0x263c3cf86d7009a 0x226c30e88f50636) (w 0x34456860502ae 0x149a04ec0a7000e 0x1c443a383e5008a 0x235a022c72912de)))))) (q (q (q (q (q (w 0x2dc46540a788fe 0x11fc23e88be815f 0x146a05ac4930163 0x5fc05bc5170002) (w 0x66c1538624818f 0x1cc44b7898b0e02 0x3be24285291746 0x12f458a8173031d)) (q (w 0x24ac07788b701a2 0x1814476812b11b6 0x3ba078c2ed09da 0x181416588ed01a2) (w 0x3be27682ef01e2 0x1264078c3af1899 0x14a4242828f193a 0x3bc44a892b116e))) (q (q (w 0x22dc2b484bd0096 0x3be27688db1256 0xa5432883230ce9 0x1b5438083dd056e) (w 0x3ee1bd83bc81ef 0x4560da859b188d 0x161208dc59b0111 0x17f448784951682)) (q (w 0x1fb40db811b0a7a 0x1c9c3aa8857104a 0x243c2c284948237 0x25442ce859f0bfa) (w 0x20943f6811b0a8a 0x23bc3aa872710ae 0x124208dc3db108e 0x1d544a841318bfa)))) (q (q (q (w 0x1c9c1ed88470262 0x21c40648ac48263 0x11fc46b809d0976 0x221c2b28491176a) (w 0x1c9c08d8131036a 0x1d8208dc3db108e 0x46c47941318b3a 0xd1402d87ac8237)) (q (w 0x18cc47a405b93da 0x4ee34f8106826f 0x218a09ec38b1519 0xd14447413f94ba) (w 0x55e1d088ba82a3 0x56646a8595119d 0x22620aec80d11e9 0xe2c70d416f904e))) (q (q (w 0x4058417396b2 0x26f44c7417d976a 0x13c4557807a8307 0x226447a88d50316) (w 0xda431b419390de 0x214439841a58c4a 0x23d427888d4834f 0x6f618983ac8377)) (q (w 0x7363cc896b0ff9 0x7ee0ae800102b1 0x149c3a587810c31 0x82e14084710316) (w 0x13b444d8001111d 0x294643422389ee 0xa9c63d8700844b 0x5242188675044a))))) (q (q (q (q (w 0x189431084910482 0x5264c5896f08fe 0x89641f800110ad 0x355a113c40b0ae9) (w 0x2352116c9f501d6 0x2472117c3a11a16 0xc8c5c882b30a5a 0x1d5436b86a70642)) (q (w 0x29dc3d689a5038a 0x6d41a289ed051e 0x12c20e2c2e10502 0x9062328d5b02fe) (w 0x12dc1e5855d095a 0x12ac0bf8d5a848b 0x9ae4de89ee84b3 0x302c46a427398ba))) (q (q (w 0x4406e428782ae 0xbb438f40dd8026 0xa260098011001e 0x210439d8a4f0081) (w 0x3c00085c90b52 0x1d0c17180130022 0x1404392428d8512 0xb3e6ac80071082)) (q (w 0xfc16785591ab5 0x3c14682890e86 0x10a167c0110026 0x256c2b7897b0c02) (w 0x29fc3a180c9140a 0x29fc4bd856e8087 0x12b216cc84108fe 0x1c16c84b70a32)))) (q (q (q (w 0xfc1678d530086 0xa243a180c905c6 0x3c14680dd05d6 0x337a021c0110026) (w 0x155c00340dd896e 0x4c007803f140a 0x28142ab42898022 0x44009800f007e)) (q (w 0x11fc1478498851b 0x29d42948043197e 0xa2442083a1051a 0x11fc537807a8513) (w 0x10c1b38cbe859f 0x29d42b28a7f0742 0x2df2144c2890ab2 0x3720b8c0d902e2))) (q (q (w 0x4c007803f0072 0xa242b785630022 0x15bc2b18cde81bb 0x3c01f80390512) (w 0x1d1216cc0110026 0x3564000884109da 0xb6425e874302e2 0x354c144856f08fa)) (q (w 0x10e06e8043197e 0x1efa06ec0111bad 0x1c9c62e41718f02 0x210429382898e92) (w 0x186c0c5828d000e 0x15bc23884bb0e86 0x4c021801b096e 0xa3606e8011001e))))))) (q (q (q (q (q (q (w 0xa3402180390b15 0xa360088013001e 0x6c146820b14fd 0x44009800f0086) (w 0x12ec3a184b70ade 0x37606e860f01ba 0x13dc31981710f5d 0x1c5439b80011ab2)) (q (w 0x6c23880dd1aa6 0x4400780130086 0x5c4128873c82e3 0x3c00983db01ba) (w 0x1d2428f41718022 0x21042768c790e66 0x11c406e8d530002 0x10c00d817114ea))) (q (q (w 0x82e008800f0026 0x29d410584771ab1 0x5c606e8d5302e2 0x6d407b80c50e85) (w 0x29fc16982ed0cea 0x2ac52682cd0ca2 0x2e4c1ee89010e02 0x14a42a589370f16)) (q (w 0x1d543998781093e 0x1b1c3d687ab0f5e 0xbc22b8a050c66 0x10c00d87170dea) (w 0x13dc008800f0026 0xbe06e8d530b76 0x82e06e847d1aa5 0x1eb41058a73005d)))) (q (q (q (w 0x354c6ac84f70c66 0x157401e402f81ba 0xf40178a74807b 0x4400981710ade) (w 0x2bbc3a1402f801e 0x12140b8856f097a 0x3746a9884109da 0x335201ec02f0002)) (q (w 0xe42fb8ad3161a 0x44007801b007e 0xbc02180410026 0x5c42b785290a8e) (w 0xf404d401b807a 0x15bc00d8a750aba 0x3c01f803902e2 0x3e02180110026))) (q (q (w 0x184008c5011599 0x6e0da81f28027 0x80a017c00f17ad 0x92c14540398486) (w 0xa54599854a807b 0x274c52b403f8bfe 0x37602588488087 0x1c520b8ca4b117d)) (q (w 0xe84430420388e2 0x90e1b0802e8417 0x20b4427814f106d 0x11fc55a424b9052) (w 0xd453287fe84a3 0x144c017428d8066 0x5d40c742d98a2a 0x12c5bc80ed14da))))) (q (q (q (q (w 0xd842ee802e85bb 0xa5c446430786be 0x62c5494311913e 0x231443588ed09da) (w 0x140446a431391a2 0x17342e5802e8637 0xcce25d861c8663 0xba1a8c8471b09)) (q (w 0x1fe03f80830102 0x12d425783cb097d 0x17542eb802e8103 0xd6e2328d5a8107) (w 0x96625882590959 0xe60dc80391c4d 0x66a0dccc2f0c41 0xda63108367937a))) (q (q (w 0x23ba1c3c7270169 0x25bc1ca438b9562 0xa3c1f6438d8ea6 0xe5e23f8aee872b) (w 0xd92077c0ef1189 0x5e6184830302f2 0x23421b2ca57116d 0x296c458422f845e)) (q (w 0x17f423f88d111aa 0x251c4fe8948874f 0x1c64208858d1326 0x2b422786590d8a) (w 0x1e0461984c91832 0x1eac3d786ff0ed6 0x1a9c50186330332 0x29cc23f89b71376)))) (q (q (q (w 0x14a41cd83a3004a 0x21c1ec809a8753 0x55458a8017031e 0x5e25e804b0ad2) (w 0x27b20aac3550ce5 0x46c45e418f83d6 0xa5c62c8a8c83d7 0x19541cc8676875b)) (q (w 0xed652f85ec8733 0x10c41cd860101ed 0x2a142a08c7d0566 0x6d429487530daa) (w 0x171c01740f785c2 0x119405b42b38b8a 0xf0e24684ca8783 0xba0b3c1671475))) (q (q (w 0xf162ec85db15da 0x1fa1e3c59510fd 0xfc445940b98172 0xeb21e4c89d10ee) (w 0xa4435443398672 0xf562058682879f 0xf5e4508c5d10bd 0xba1ecc1db12b9)) (q (w 0x22aa1f2c5d90bb6 0xfce43788990dd6 0x23b44378ab11175 0x1244064820a87ef) (w 0x2c442420b8926 0x8ae171822a8017 0x2e437800b1175 0x28421fec28f12ed)))))) (q (q (q (q (q (w 0xffe4388629137a 0x1e7a1b3c36713dd 0xb844848325022a 0xa3c17080268803) (w 0x23d456a88bc804f 0xd74017440b91de 0x225450c888a8827 0x105414b8064882b)) (q (w 0x286446240658116 0x22aa045c8af1186 0xbc214bc5e30b7a 0x18142448a01179a) (w 0x34003812b02e6 0x2b6404544158002 0x14ac016406580ca 0x2bf417f8daf00ca))) (q (q (w 0x34302864b0666 0xbbc003855f0002 0xb6003812b082a 0x19617780e913a1) (w 0x1eac4c582f1052d 0x31da045c15309a6 0x19404584bb01d6 0x34302802d0662)) (q (w 0xb620a80070002 0x4ac00686050115 0x1c01682450002 0xb6111888c801b) (w 0x2dc2032c547000d 0x3174435408b86b2 0x122c5304153897a 0x236c3688529035e)))) (q (q (q (w 0x174c1a082370506 0xa3c6ae8377055e 0x21ac44a818b064a 0x7bc16982ef05d6) (w 0x19ac36b88190fc2 0x2344310879f0f4a 0x10841d842238002 0xa2c01e80690b12)) (q (w 0x824102826304ca 0x4ac16e80ee807b 0x6ac42a889500d3 0xc94435804b007a) (w 0x1f840f782230f0e 0x1b5c34d85691032 0x18843cf872702a6 0xf600088d1116e))) (q (q (w 0x21ac03484a11129 0x7bc295878708fe 0x1b5c34d88190fc2 0x18843cf872702a6) (w 0x238c00088d1116e 0x25242be40ef807a 0x1b343608c7b035e 0xd0c1a0828307aa)) (q (w 0x2f46ae83771446 0xc942c18855018a 0x21ac44a81e70316 0x3bc16982ef05d6) (w 0x1dbc335803d11c6 0x1e7c3d087a50dae 0x7bc00088d10c42 0xf642588190fc2))))) (q (q (q (q (w 0x2c0205ec60511d9 0x75a062cd610956 0x23dc1e98b790302 0x1ed406240ef8976) (w 0x12ec5bc88f701de 0x56c5bf40c585da 0x23b2077c1b5017a 0x23bc25d8605079a)) (q (w 0xd920a9c0c5112a 0x56e4f7879f0e4e 0x9140a9800111a2 0x6fa0a9c60511da) (w 0x295c52a803d0a72 0x231424287971102 0x1b5c393829102a6 0x23b445389ef0f3e))) (q (q (w 0xf600088d10c8a 0xd6416580e91a95 0x25bc0a480b481d3 0x23b442588190fc2) (w 0xc9c5e840b591a2 0x132c3128429024e 0x1c9c378879f0992 0x2c5469541d78e46)) (q (w 0x75c52a839106da 0x36c1d7818508ce 0x2e74290851f01a2 0x1d1c03180cf056a) (w 0x212c3f080b50e62 0x23b446284ed090a 0x2d644a815311a2 0x33e192828f153d)))) (q (q (q (w 0x3a20ebc2f30169 0x191401e81d705da 0x15740ad403d8002 0xbb400088d10c3a) (w 0x12f40ad40e9807a 0x3a600088d101d2 0x187c1b281830169 0xf40008bc311a2)) (q (w 0x33c440403d81d2 0x225401e82d305de 0x19b407c403d81d2 0x2f205ac28f036a) (w 0x2dbc4f8403d807a 0xe8401e88ef118a 0x54c44a8bc3116e 0x220414780ee81d3))) (q (q (w 0x225407482d305de 0x3be1358a5481d3 0x22dc1d0860511da 0x231407482ed1786) (w 0x187c32540e982a6 0xf605e80e9007a 0xf446d847f07e1 0x376c477800111a2)) (q (w 0x245a074c881114e 0x132c264814306fa 0x23bc04588c481f3 0x169407c84f109da) (w 0x311437881b3056e 0xa543aa86d7189e 0x1e7c3cc86010526 0x20643f089ef138e))))))))) (q (q (q (q (q (q (q (q (w 0x6d417083251096 0x22c00388d08117 0x3a4440803d11b6 0xada045c0bd05da) (w 0xb6c06740e998de 0x54e325861c819f 0x2f444080cf1129 0x4325408b8116)) (q (w 0x22c0a780bd0c3e 0x614368805e8307 0x1a9c33583e70916 0x1e9405d81b7035e) (w 0x27bc01489c70f3e 0x1f84192828f05aa 0x234404581ef1032 0x236c29480bd0306))) (q (q (w 0x1a44684029807a 0xbbc0148895000e 0xa625e803d0116 0x56a02fc00111a1) (w 0x1c46888ed0052 0x360201ec605007a 0x17e24d84ed00be 0x3502034c4f110c9)) (q (w 0x62c437408b8a02 0xb64299800e817b 0x21ac0f88894801f 0x23d20adc8ed007a) (w 0x1a45c040e781ce 0xf4435406990c2 0x4de0dd81368307 0x23220d9c03d0625)))) (q (q (q (w 0x26b20ebc8d509da 0x27c03f41e786c2 0x1fe09a807e813f 0x89a04ec0010139) (w 0xa3c49441358a62 0x4f615c813c83e3 0x291a104c5290769 0x18c40c642239322)) (q (w 0x89e2b9832a831b 0x39207cc02101f1 0x11c447640e59406 0x4ee09d8492846f) (w 0x14fc29e81af0731 0x12e416e42639296 0x1814454426585d2 0x5240cd42839156))) (q (q (w 0x51c636414992de 0xf745e38a550652 0x1cc4399896f1316 0xbb416580d116fa) (w 0x26d419b8a4310be 0x20d4401847d09ee 0x14620a3c8ad0f96 0x12c45bc84610302)) (q (w 0x12ec0768b71000e 0x2adc0cdc2ed018a 0x22a44448147113e 0x242445341478506) (w 0x348439385d10f3e 0x407680f507ae 0x12bc28a8d2e852f 0x318414b82cb0c26))))) (q (q (q (q (w 0x1c9c5e483d6852f 0x31fc28989ef0f3e 0xfe214bc001052e 0x26640148563097a) (w 0x22741d78a9d08ce 0x132428f839104fa 0x1d3452a8a5717fa 0x1c9c39989150de2)) (q (w 0x1e8c42f80c30eaa 0x32b41b3879f0f32 0x20d440189ef0e4a 0x2284276847f0f96) (w 0x51c0008297113e 0x2a8c14188a91112 0xd1c31a40298506 0x96c3be8a34828f))) (q (q (w 0x96e1d0859f04fe 0xa0e3cf872714ad 0x228214bc5c10019 0x227445482970506) (w 0x229c2388b068507 0x22ac48383250506 0x1e7c48442b5913a 0xa411a88aa856f)) (q (w 0x228423f85290c0a 0x31e216dc8a3000e 0x227a16ec4ed0e5e 0x1c9c52a8283048a) (w 0x271c43a879f1386 0xb5406789ef03ca 0x20d44018325051e 0xb6c01486051156)))) (q (q (q (w 0xb6c12282b4819f 0xa0c52a889e8507 0x1e7c43a89c30e4e 0x242420081df138e) (w 0x187c48c832505aa 0x33c45388351006 0xa601482e5051e 0x33e1e582411209)) (q (w 0x18ca120c0291151 0x16544344283997a 0xb6e2ca88b4856b 0xd6a172c5951185) (w 0xbc625884ad01d6 0x35400682790051 0x19240cd42ff8002 0x32409d43138e9e))) (q (q (w 0xc9e2ca88d88277 0xca624287410939 0x562195c61f04d1 0xbfc4c882550292) (w 0x1d345ab849b0c3e 0x1eac3d887270e66 0x57427b8a3b0f5a 0x1fac195861f0b92)) (q (w 0xbfe52182b48293 0x9a40a482e5018a 0x206c0ae41498c3e 0x5240b787eb0b92) (w 0xc9e19381498c3e 0x7ea195c1b5130d 0xedc19484f709da 0x5620fdc61f064e)))))) (q (q (q (q (q (w 0xc9c30f81fb00ca 0xc9e0a4800683f7 0x46408b81751801 0x2de417680ed00a2) (w 0xf6c3f582ff0626 0xad208bc1fb05ca 0x7ec17284bb04e6 0x45c30f832702b2)) (q (w 0x17442e7800e822f 0x333c312400f8c92 0xa3c0a4872a8233 0x45c23f861f02de) (w 0x9a430f832702b2 0x9cc0ac41178c3e 0x187c1348149000e 0xc9405a816e82eb))) (q (q (w 0x187423f83c705da 0x432481590e9e 0x5243f5856315d2 0xb6c0ba82b5097a) (w 0x2d630f8269022e 0x1e6408bc96b1621 0x2d40ae816f93de 0x9a40a4800702b2)) (q (w 0x104c32140b58c3e 0x5665a280288293 0x57643d8a4f10b5 0x5d64668a4f10cd) (w 0x51410b85a11a25 0x287c17b89070562 0x1be4377879f0da6 0x1a9c33681d1039e)))) (q (q (q (w 0xb5416383ad0e02 0xd644cc8890828b 0xa3c6ae80290542 0x29843aa866b0522) (w 0xcdc484879f0f4a 0x234462e818283f7 0x9ce06a8028842f 0x124a158c5610bf5)) (q (w 0x187c3cf8727074e 0xb1e1c588bc856b 0x35a16dc3a10fe9 0x60a172c75d12c2) (w 0x13ac29142ff94ba 0x1e7c31083f68627 0xc9e4b787270e8e 0xc9c199c3a70415))) (q (q (w 0x22bc56a88c88687 0x69e0d38bfc86b7 0x226a183c3071a11 0x13221b0c19b0942) (w 0xd540174365953a 0xdb6181835586ae 0x1e6a1c5c59b15a5 0x181447a832503d6)) (q (w 0x7060e0879e83d7 0xa4c36b80e91889 0x271c3cf85a7052a 0xb8419289ef19ca) (w 0x70448440e9836a 0x1fb441280e88383 0x226443808910ae 0xe4428f81c917f9))))) (q (q (q (q (w 0x22c0a841c994aa 0x54627888d08117 0x13c40dd816d1199 0xe6c208415182a2) (w 0x235412f827282db 0x3643d680130dc6 0x39c44c88c90c6a 0x22c31a401390de)) (q (w 0x73432e408b8c66 0x73625e81c881b3 0x97e7198e170595 0xef422784530991) (w 0xdfe279837e8733 0xe9e23584ef0a3d 0x203a1d6c12b000d 0x1f9447f43b18002))) (q (q (w 0x5f41ff43b5903a 0x7ac25b84bd0c0a 0x119c06e835082fb 0x232c6c28a510722) (w 0x2242b2809d11ae 0x1d343cf872702fa 0x91460440dd8f46 0x37408d88bd06c2)) (q (w 0x181447a89ef0f3e 0x2242b2809d014e 0x27405383ff02fa 0x5f404486050aca) (w 0x46c3a482c681bb 0x3740448569117a 0x1c9c15b88f48237 0x27446b8c5d0c0a)))) (q (q (q (w 0x374477817d0112 0x157c04e411b8236 0x1c2c470409d800e 0x2242b4855f117a) (w 0x21c20f5c0dd11de 0x2c6c0e4411b8236 0x1ccc3a688cb056f 0x1e7c3d182450e4e)) (q (w 0x181447a89090816 0x29c06e88ef0abe 0xb1e044817d013a 0x2c6c0f5836b0c39) (w 0x5f404e80dd1196 0x7ae044811b05de 0x23d448483610f3d 0x7ac294809d014e))) (q (q (w 0x23840be80890236 0x181406e88ef058e 0x276325814e8113 0x29e46a8b291191) (w 0xe7a06ec605109d 0x1814429411b951e 0x1bec35c833482fb 0x7bc17083250126)) (q (w 0x11fc09d409382fa 0x213a047c08f0122 0x303431240938126 0x4ee048809509e2) (w 0x7ae27684f70449 0x1724425859b0235 0x46e427817d10ae 0xd1416a83250231))))))) (q (q (q (q (q (q (w 0x213c048812b1062 0x3744298093105a 0x11452b40dd8236 0x15402b8093012a) (w 0x1c41f81198742 0x24c4168b13106e 0x52a08dc84f01ba 0x215c3a686490626)) (q (w 0xc944f7813b0f46 0x24404a860510a6 0x374003883f0236 0x46441b411b909e) (w 0x213c003883f0236 0x23c41f411981ba 0xb4c1778829000e 0x213c049882d0232))) (q (q (w 0x2ffc00b408f81ba 0x20dc12587330c92 0x7ac52882dd0e92 0x23c41d8091012a) (w 0x1c40298057165a 0xbbc036806f00aa 0x1c41f8093105a 0x5e414884f01ba)) (q (w 0x12c52a80f117f9 0x1c9c3998569097a 0x294416e8749106e 0x24c4168091012a) (w 0x1c40298057165a 0x1404036806f00aa 0x1c41f801710ae 0x20ec42780dd1052)))) (q (q (q (w 0xa242914017811e 0x20ec048809503d6 0x20fa00bc017011e 0x213c06e8017000e) (w 0x14e16c86f2802f 0x15624e86530e61 0x15e30284bb02a5 0x134a036cdf50319)) (q (w 0x29a037c08b01aa 0x2f8403640719212 0x262c03880d50052 0x1bc3d687ab0e66) (w 0x2242e0815b00ae 0x32d202bc3af0c0a 0x2264464828f05aa 0x2ca036c90911aa))) (q (q (w 0x29dc1d9894b04f6 0xb5419c83e103e2 0x22ec4648df5061e 0x5c3f488211132) (w 0xa40b98af113be 0x1b6302806d01aa 0x174c2af82ef00ad 0x2ec65040578256)) (q (w 0x2bc41f983250172 0x344410d80d51c3e 0x1d34064806880e3 0x64c48487a3056a) (w 0x271c145823a80d3 0xfcc19281db0072 0x1a406a807115e2 0x13c10d80890bae))))) (q (q (q (q (w 0x18140ad855f048a 0x170401cc12b0ba6 0x175c1e883d3005e 0x26fc037407180ae) (w 0x4e044815b0026 0x4ac02b80710b82 0x1b202bc6050ba6 0x1bc3d5898b013a)) (q (w 0x17040ad80890026 0x70c09585d30c0a 0x4e2af80570aae 0xe428689c50f29) (w 0x91412c84bb00d2 0x56c2ea802f0026 0x175c2af80570b82 0x18142e9812b0112))) (q (q (w 0xe650e88988027 0x232202ac05506b5 0x105c03540578636 0x8a4110807f025e) (w 0xebc57188c680d3 0x11141c7847b07d6 0x80c463406d88fe 0xe241d28a8b1172)) (q (w 0x2374315852900da 0x21404388eb11a6 0x1ac0bb85d30002 0x190c32285c30442) (w 0x1fc097890d0b5e 0xc141818069161e 0x1654208406986ba 0x2afa036c37d0e06)))) (q (q (q (w 0xd401980370a52 0x1fea037c80f090a 0x19440e407183ea 0xcb4484406580de) (w 0x191432488211032 0x1ffa037c035006e 0x290c1e687f70336 0x202c30288210c16)) (q (w 0x2074037882500ca 0x2162e882d880df 0x21e018803707c5 0x22e16982eb0519) (w 0x22c5898087100d 0x207403780651016 0x1d9c37487650e26 0x1d9c35f80711406))) (q (q (w 0x14a401a80311406 0x1be200882080cb 0x201a043cd0d1041 0x1fec2af8087019e) (w 0x1be032881300de 0x1ada038c12b00e1 0xd401881f50cc6 0x4ac56587fe810f)) (q (w 0x192441280870ff6 0x204c019806f1032 0x2082037c82100ca 0x1bc25d87f71486) (w 0x157c18b406f8c0a 0x1fec16b832a810f 0x12ec3ff828f010e 0xd40188033018a)))))) (q (q (q (q (q (w 0x1be032881300de 0x412043c0c90f6d 0x4ac3ff821b051e 0x204c01a80310066) (w 0x22e03787f700ca 0x7d435b8753010d 0x91440380350062 0x1fec17380651026)) (q (w 0x1be03787f70116 0x1c2043c3b11049 0x19440980350062 0x13dc04340318d6a) (w 0xcc01b84a300c6 0xb5415f86e70d56 0xcc01887ff051e 0xc6037880b006a))) (q (q (w 0xc44f3806f04a9 0xf2c25c82f08063 0xc440e40338ac2 0x178c0ab85408063) (w 0x9c446403599b2 0x24da013c8791192 0x5c5994037802e 0x1be00b867480cb)) (q (w 0x19e2038c0170ced 0x5c02c4087802e 0x22e00b867c80b3 0x1da047c0170cbd) (w 0x19ea03bc031002e 0x1a02048c031002e 0x1a12049c0170062 0x23f204ac031002e)))) (q (q (q (w 0x194204ec031002e 0xc432c40b38062 0x3c6018865481bb 0x300a082c0310cb5) (w 0xc45af41198062 0xc45c1411b802e 0x4ee0188bb8825f 0x54e018801704f9)) (q (w 0x28920adc0310915 0x34ea0b9c0170062 0xc40604177802e 0xc469b40c1802e) (w 0xc463d417d802e 0xc400b8120831b 0x5c01887208243 0x76e01887868327))) (q (q (w 0x7ae00b8031065d 0x7c600b80311385 0x7d6018801717c9 0x100a101c0310531) (w 0x5c0d842258062 0x8a601882aa8363 0x39211dc0170eed 0x5c1d540e5802e)) (q (w 0x5c018802a8497 0xc400b80028057 0x5c01881c48007 0xc400b8c6c838b) (w 0xfe00b803e84ab 0x3de018801701ed 0x96601880170719 0x6f2098c0170261))))) (q (q (q (q (w 0x5c07c41bd802e 0xc413140f98062 0xc41ea4263802e 0x5c0a2427d802e) (w 0x5c01880e8828b 0x5e00b83b48063 0x1ba074c09300dd 0xc8c11e42898166)) (q (w 0x41608286a4847b 0x722111c7270445 0x15c4037428b8e9a 0x9f2146c189030e) (w 0x4469429997da 0xaae4638ca909da 0xb3416581c30535 0xad61478dac8537))) (q (q (w 0x1bf215fc0b50c41 0x29cc3b58549089e 0x1e2431987ad0f56 0x61c0fa42c78a62) (w 0x90e1af824285bb 0x190a05cc2c50171 0x2de05b802f04ea 0xbe202fc05f1189)) (q (w 0xcf413e41bd837a 0xb9e5138362858b 0xb9e17385d90485 0x9f2178c7070129) (w 0x74a13ec211041e 0x9820e9c0950d62 0x190a130c199033a 0x642e185db05ce)))) (q (q (q (w 0x5fc0bd829e85f3 0xd6423285d10b52 0x181452188d482ff 0x233c1478066853f) (w 0x11f40958013111e 0x19e5c488d50b36 0x22fc0198d0d1161 0x235414f886500ce)) (q (w 0x99444740679712 0x33b40f881df02e2 0x1e7c3aa87271332 0x233441c88b1120e) (w 0xa7c432859b00ce 0x223a033cb8911aa 0x77e1328171879a 0x77c15bc2b7117d))) (q (q (w 0x1e8c39387330e9a 0x219425e89ef0f3e 0x2e242b288d5053e 0x19c46886490112) (w 0x25440d7819283bf 0x27bc3cf87550e4e 0x20e42d385a50742 0x1f5c29481df1162)) (q (w 0x5c20efcb8911aa 0xe846b784bb018a 0x1e7c393829f10ca 0x2240ef88cd13de) (w 0x235403388d10c92 0xcc15b41719712 0x1d340b888b1097a 0x1e7c3d187270e66)))))))) (q (q (q (q (q (q (w 0x19240ef88cd13de 0x219403388d10aca 0x19e5c488d5053e 0x1d3c25d80ef117d) (w 0xe845c488d5045e 0x2194033814f1162 0x1ccc1454067853e 0x1e7c3d180ef8e4e)) (q (w 0x21ec3eb803082e3 0xc630288d500ce 0x19e1028249040d 0x2520efc2f10779) (w 0x242446242058d26 0x173c05b42079192 0xc2117c64306ba 0x13dc27680890002))) (q (q (w 0xa2e2cd805e8493 0x30214fc2491185 0x17c12484f30fa6 0x2dc2ec829f0062) (w 0x13ac58d864306ba 0x14a40a240b781aa 0xb41888de7098a 0x190c17c8031066e)) (q (w 0xc5414584eb0002 0x1f4c02f80b70052 0x2bc14f82491182 0x562057c2490c3e) (w 0x2dc00080890026 0x2c6a060c0af053e 0xa7c05780c10ba6 0x8742638226815f)))) (q (q (q (w 0x90c01683150a56 0xa2c27586430bba 0xc405780b70052 0xa2c68040c18002) (w 0x51604480b70052 0x230210ec24910f1 0x14740fd42498492 0x89c32184c30716)) (q (w 0xc412485310366 0x2bc0a280010182 0xa2c05b8029062a 0x190a057c61f09d6) (w 0x1caa05bc5cf0486 0x2bc42b985c90162 0x2bc58d80b705e6 0x8bc01440b789d6))) (q (q (w 0x2bc2758b1b016e 0x2dc2b9800c816f 0x2dc1bc821c816f 0xbcc5f18bd4816f) (w 0xa7c05785c30112 0x170c58d8273016e 0x2be05780b7053e 0x187c3258297000d)) (q (w 0x56205bc001015e 0x2dc000808901aa 0x30c0658288816f 0xc429587688183) (w 0xc94147829f016e 0x192430f81b30b1e 0x4ac01685d3053e 0xb605780b71636))))) (q (q (q (q (w 0xdec07882950cd9 0x9240e9854e81e3 0x2740ad80f10942 0x11340d784f3012a) (w 0x1e0467689991346 0x1e644cb875514e6 0x2424192879f0f42 0x187c29481b30b36)) (q (w 0xc40578b1b0c92 0xb412481ef016e 0x1924200805e805b 0x2c6c016821d015e) (w 0x2864473402d816e 0x17e47688bb0ba6 0x16743c087bf0089 0x55c4ff825b0e52))) (q (q (w 0x11fc11b88bb050e 0x22ec47680010062 0x102022c05f11be 0x102022c0450b92) (w 0x12a202fc0450aba 0x1140a785d30b92 0x9140eb88c9135e 0x2322057c0450002)) (q (w 0x412281d70e4a 0x12a205bc86f008a 0x2be05786490ba6 0x1d24398897d0391) (w 0x121435387010d52 0x33c00081d71192 0x174c44c85e3051e 0x2dc25e80af060e)))) (q (q (q (w 0x17c02280010062 0x278401440418082 0x6ec53c404581aa 0x10402288f480bf) (w 0x2be0c089ac808b 0x1c29489250061 0xb3c47a40b791be 0x104003803102ae)) (q (w 0x10c02f40f19132 0x2d9c2e088ec8087 0x31142f1805f8df6 0x23d40ab830f14e2) (w 0xb5c14788bb0082 0x3c444c8029036a 0x178c60d8034828b 0xb3c018415b91ce))) (q (q (w 0x55c0a280d50303 0x51602088f51132 0x2214009800d0301 0x22640ab80f1028a) (w 0x23b2006c04111ea 0x311402f40438086 0x55c47a82e1061e 0x392c06a8029000e)) (q (w 0x10400683ad110a 0x3c66fa815a80bf 0x3c40628c2510dd 0x239c01a875b0dba) (w 0xeb44428e4b00be 0x1c06a80290522 0x4440b54035801a 0x15944a9892f136e)))))) (q (q (q (q (w 0x12546d787230e52 0x21bc02780c9147e 0xd4018847f02ae 0x237c00682eb0bc6) (w 0x13ac14d405f9176 0x17c25d80ed16f2 0x23d446f82511192 0x10401a80311176)) (q (w 0x4ac00682eb0bc6 0x11fc579405f801a 0x22142f180350062 0xc202fc8bb00be) (w 0x10445d80350086 0x7fc19b82768087 0x152a078c2eb0592 0xa9415080f10386))) (q (q (w 0x2dc0b585290356 0x24bc335812b11be 0x1c8c394872d12a6 0x13c00580c9092a) (w 0x340ab88bb10de 0x2e01a803108fe 0x6ec495819b1191 0xd400688bb0082)) (q (w 0x3409588df0016 0x24ac2e088de809f 0x10447a88c900ae 0xd602f80351176) (w 0x2de416686b319fd 0x12ec0768b7111ee 0x13c0288043006a 0x2e006800b05da)))) (q (q (q (w 0x35ea006c29b11e9 0xefc095839b0a5a 0xf6c176800d11be 0x363aa80410016) (w 0x125408080ff06e9 0xd1c353826104aa 0x34c0fa809d031a 0xd6037872705ca)) (q (w 0x226406d818d031d 0x1bc01a886f001a 0x15c6fa88ed0fd2 0x29c3d9866b0f5e) (w 0x1eb4399806101a2 0x2324020803111ea 0x50c265400d8e0a 0x1bfc3d687270926))) (q (q (w 0xe8c52a40358f56 0x13e48088ec8087 0xefc1cd852d0a79 0x1c14006859f009e) (w 0x1d54476800b07b6 0x15c01a8733014e 0x1c9c0218df511ea 0x232402080310f5a)) (q (w 0x192c0a780bc801b 0x167c52c88850a42 0x2c3f4800d00e2 0x1d343d7878111da) (w 0x23d402b80350f62 0x1eb439380431bea 0x3646480410062 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,255943100267607752214615137470856409277803570554699780),(2,65804128288578648023849105958466060327),(3,16711991515),(4,231451224629284),(5,138555176845436),(6,948338241606796544689791008846),(7,1148554810352132283),(8,188574767734871),(9,136904970133673),(10,1148544913002389663),(11,74956278805445373977673746),(12,1153061707239088311),(13,1333096279248805926),(14,169328549060628),(19,9298122883536704757846),(20,16711630906),(21,15384953885632317767701),(22,136903559979103),(23,13825851550),(24,16711893082),(25,1040449724912836761),(26,1724930340436983837),(27,255041945107354298127053152260),(28,9298059833138230214710),(29,9408893422719886155930),(30,136905305038960),(31,886396200846176694643416350724),(32,140204646015100),(34,1135044009992880153),(35,145140366901257),(36,145140367032329),(38,169328817659929),(41,9408879927867479539865),(42,623986464710441682775963222086),(44,1842014031989407748),(45,69825297047574),(46,10940022933),(49,188022595969046),(50,255039224581425708654999519236),(51,8560118007651766681736),(52,9408979017502830321823),(53,13691617436),(54,118781573954090989240541253),(55,1747438439814627332),(56,1769956437951479812),(59,222656339492894),(60,126457461932231),(61,210015244476471),(62,69825297309718),(63,873801142920011931),(64,9150625514134080520342),(65,15772475550),(66,140203907604695),(67,1783467236833591300),(68,17047691390),(69,1823999633479925764),(70,69825901027369),(71,1805985234970443780),(72,220457316237342),(73,213860246470686),(74,217708537167902),(75,68726054076475),(76,572025879401259078),(77,72544109439018734414512264),(78,215509513912350),(79,13020446739),(80,1540282755445858323),(83,103372455717966319086174278),(87,122609372487847),(88,14631485523),(89,1751936541212688388),(90,15704498285),(92,58639728370867339409965204),(96,2804202360970795982852),(98,1121523315238166681),(99,122609909481623),(102,837769594772889694),(103,1044962121640239305),(106,16711901371),(107,12618144951404268347417),(108,8855274924975357665374),(110,1787965338231652356),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(114,487301465229098893247434036298470215794692),(115,1144052856032034879),(116,23576857594774246886965252),(119,129672827357132916725104727),(121,117659958665270),(123,1878057672213954564),(124,57491017589530227693566688098145968146),(125,12027664488512367419461),(130,1274554980711415812),(132,1148557009375445182),(133,16644636741),(134,180333262544969),(137,227055728476219),(138,15532721522143297732649),(139,27717001307),(140,34155142983842989261160452),(141,314460346836157933512206548996),(144,225328059175747842285173432324),(149,136904701305001),(151,213860581916676),(152,1747458785141817348),(154,13355929156956256428111),(155,1720514712545476732),(157,216059605172228),(158,11438125272444625674278),(159,1585384726779904086),(163,25636626479),(164,9445881505703886545070),(165,9408961005855381840073),(166,1486237360290619461),(168,76776087785532471244742751),(169,37935634415634),(170,1058448729051619482),(172,136901681283199),(174,65892655959621923227762728),(175,4685959442312431484990),(179,8523538454),(182,12175328513094859710533),(183,8523849819),(184,14057463938040973738071),(185,973113960970621581838289879044),(186,69521278092873184592748600),(187,31132902365903947156406276),(188,9371792768990950310058),(190,980472087971674499862600310788),(191,77078208564475286244516023),(193,136905304703000),(199,572011035054719031),(201,12544128281080523669508),(205,1144051208979669145),(207,196819494035503),(208,126034132481866612198375459),(209,7464808253849359605931426540232743),(210,14095023909999875964961),(211,51682885550148),(212,20736843798),(214,202317723689001),(216,64473561576999749432662527499240144900),(217,9298280541412856086640),(220,4612172458870298001482),(221,1144052858447954015),(222,973115774359332999280623566852),(223,68726054076466),(224,68727060881444),(226,38387564160308583296475140),(227,196819493920803),(229,3568263526443546791099684667418794478014783506),(230,7140255034240141380075275397349463),(234,10847144907794660253730),(236,29233534107908906318995372638975379340299344248850),(237,102770059122640365700718596),(238,187473981136964),(239,25994783138088236209258526),(241,69825297252384),(242,8389058580),(243,1148531167496429735),(244,8523364145387386757278),(245,1603340847884238866),(246,574473698252265855907775398024),(248,4630814741),(250,34155032438489284604035076),(252,27917492246),(254,4685954936513512529970),(256,1630362445917511722),(257,15533946492997081686020),(258,153387106943006),(259,1711506412973768790),(260,13578415989046484197455),(261,186930399739986),(267,1531360778611540080),(269,12215058489),(271,1914091971288031279),(273,1896069874787663943),(274,1896055028226138116),(276,1039908020563920278494424301572),(277,11275534393),(278,1085494518219350169),(282,68726054076471),(284,11216124833512066236456),(285,307042983687591149205452980228),(286,175926021652509),(287,1616846146054275108),(288,1523770),(289,140201558532279),(290,136904701567177),(291,1053964920901877919),(293,23576045938027306682605586),(294,170428463505430),(295,812112847091835652280317968417),(297,4685914399168258334775),(298,2545848859249099292676),(299,3568263526443546791099684667418792828747341842),(300,229255422992412),(301,7583899693),(303,8523323608043005337753),(304,15680011713870783963171),(305,118790096345330748506652676),(306,968384433085554841),(307,131954214576300),(308,138555110015085),(309,2793597),(310,968387181864665239),(311,188023401275471),(312,13356577748428912558154),(316,17047027771),(318,264946674236744958718098243588),(321,14094924830806597451855),(322,572011035054719035),(324,22972025741072761161400324),(326,27203635044604887640981508),(332,470968576149794289299264083614695965310980),(341,16644751455),(342,1058449279075852442),(344,69822882502625414641688712),(345,16175161502),(346,100066832834597),(350,202317723689005),(351,25503285373),(354,2170443155347562347837641692774404),(355,4685981960860928368719),(364,140202699579566),(365,195720318378057),(366,34155032438489284805361668),(371,72544220182525324111044782),(378,60755311598650549368700949),(382,999917328266420377),(383,1585403974139117662),(384,193520355352645),(387,1148554809680781481),(398,3948026617973076181042),(399,4685914399168258359346),(403,12581814497330829918316),(404,563001636575436870),(408,16175128734),(409,12544921009184619167896),(417,9298239996920373379180),(425,122106156644342787438133278),(426,113262516986039),(429,9298122893428618084434),(434,57491179856237417447110948767997771780),(435,8389353492),(436,68726725238804),(438,927844889882189994),(439,13577312604386650169377),(447,23623065631),(449,169330361171997),(450,3652793136153727483908),(451,231461829132308),(457,25636626463),(458,56630352355383),(459,6308978713),(460,856753037997476518575833931842),(462,229254751510547),(467,193521630535759),(468,127244128496397831914610757),(470,136903895998633),(480,14967029918),(481,1724930340436983834),(482,1153061708111732919),(484,8486403096097724186696),(487,235302065684539),(492,1040449724912836771),(494,27985068067),(498,17114685598),(499,9187383865151929393300),(500,1531268957846528037),(502,56630352355378),(503,1153061707239186583),(504,56630352240681),(506,129205234262191),(509,571991241563504672),(510,369325959461240857),(512,8389533737),(534,896368328770778159954463834154),(564,1585336893124976672),(566,193520355352649),(569,12396716465226540220488),(579,1540282755446251587),(588,53881573244978),(601,209463542431799),(616,28186763323),(617,210019204644991),(639,1540287703517159503),(642,202317723697199),(643,1387141674337493012),(752,23891632173),(753,138554169589859),(769,237501088940082),(816,51682885550100),(819,53881573244964),(820,22885146684),(821,3547457),(822,227055728476210),(831,11807303349947962114093),(835,15495535255487798001684),(836,130869835760325128897200163),(837,2785285),(839,233103042428978),(841,3252503),(845,3449113),(848,3186971),(851,231453774987314),(852,235302065684530),(854,3514715),(864,3186987),(865,3219755),(867,572013783364026447),(869,3547451),(874,3416373),(875,3449141),(878,3547445),(881,3449143),(886,3416379),(888,3383643),(891,53881573097497),(894,1630362445917511754),(895,3416411),(896,229254751731762),(897,3219787),(903,3449161),(914,6308945945),(915,3449173),(921,3449175),(934,3514721),(935,9445854494552153727129),(937,3416421),(938,3449189),(940,139654621216831),(949,3416427),(951,3481963),(960,3481969),(971,20670013481),(973,28186746940),(989,22818037785),(992,188421),(993,28186763326),(994,210015244476503),(996,1441184869865873447),(998,8523309082),(1007,1720444882952609847),(1011,101167351193623),(1015,1148536114761744543),(1016,17613853160288775911932482322849480708),(1018,195720318378052),(1020,3137899),(1022,1720477324451766366),(1032,210015244501051),(1035,196819762864166),(1054,25636626511),(1062,1148520721666203814),(1066,169328817659940),(1068,169333179736100),(1152,195720653889581),(1156,25502392433),(1158,139104127639708),(1159,22817685533),(1161,3383607),(1162,28253503523),(1169,18790686742),(1175,3481957),(1178,2941239),(1180,1531323939065315382),(1181,199018785882154),(1187,199019188805674),(1191,172627285237786),(1193,3383655),(1195,572013783833624614),(1199,572011035054719026),(1202,195735887355940),(1203,195719982514212),(1205,3383679),(1206,2924853),(1207,3416405),(1210,369328158551719956),(1212,2924885),(1214,3514709),(1217,210015244476475),(1218,1053959971824083030),(1223,25502392379),(1224,22817726469),(1225,572019282331549744),(1226,227057674731582),(1228,1603350194404778020),(1229,1144036913717887150),(1230,1896151796926922802),(1232,24093122622),(1235,12618716999275512823830),(1236,3137877),(1242,210015244443710),(1243,24025817126),(1245,24025817158),(1251,562982942528651300),(1256,1040432681274646678),(1261,16644915299),(1267,3383639),(1271,3113085),(1277,16644972643),(1279,59380540784713),(1285,12618036868861838114889),(1290,1116993324109840424),(1292,7584178249),(1300,4685752248689140056102),(1302,23891632205),(1307,231453774987323),(1309,25636626519),(1317,22817726484),(1320,193520154107984),(1321,1585329197349003337),(1322,22817726532),(1323,22817759305),(1326,23623090201),(1328,563009333626552370),(1332,172627486793754),(1333,196819494035491),(1337,3449191),(1339,4685896363877215911974),(1340,193521630560329),(1342,1387139474911428633),(1345,572015983461122086),(1346,195720318345257),(1348,196819762864198),(1352,68725785460768),(1354,59380540710982),(1358,30830375736082308503060484),(1361,3137661),(1362,8389017625),(1369,3800470683630535589958),(1373,25636626491),(1374,572013783833788466),(1382,23019380830),(1387,1896067126008225817),(1388,563009333626593330),(1396,15705358435),(1399,6308904985),(1400,12483739699),(1401,53881573285929),(1402,1585318750780448837),(1407,109414226288823),(1408,1040435979809480854),(1409,11585127268431583174682),(1410,1040435979876753577),(1416,25636626523),(1427,1540282755714834502),(1428,1540300897656692806),(1437,1540282755714834454),(1438,126458199302230),(1440,22817685581),(1442,11275329595),(1449,229254751731771),(1457,27918327902),(1458,4685954936513512489010),(1462,202317723467817),(1464,968378385838825625),(1468,999917878961954969),(1470,188025011888150),(1475,2941209),(1481,24696987725),(1484,169328549183517),(1485,169328750559261),(1486,23623090205),(1488,175925820325919),(1489,188022797295638),(1491,231454378844210),(1492,1585329197550247968),(1495,1040449724912951449),(1499,4161232921),(1507,2785299),(1509,169328750395421),(1513,1540282755445907475),(1517,1270064574820999191),(1518,1878059875398467634),(1520,27985420347),(1525,56831109137904124992277285376623132694),(1526,12765570287405265018909),(1533,1121523315708190921),(1534,188022797295686),(1552,572019282264440900),(1556,11806425148020893351983),(1557,187473309876274),(1560,129660651731338809508601876),(1561,190221820583962),(1564,11437233557518980341782),(1566,13825794206),(1568,486442641329258546),(1570,1896052830545313828),(1576,1342104577746755623),(1582,22817759257),(1593,7969822187946138304648),(1598,169328549142548),(1600,1585336895406792781),(1601,170428463505446),(1622,6308945949),(1641,1531350327344734310),(1642,68727060840516),(1643,14462751801482010001480),(1651,855786744746107034),(1654,195720318345284),(1656,1531362421972631634),(1666,122607896027295),(1670,8389533769),(1685,75264155603631956639121576),(1687,927845989125177494),(1689,968378385771602073),(1697,139101912670395),(1698,136901614297225),(1702,72544109294885952004866184),(1713,9408663729243554046105),(1714,1040449724912951465),(1717,7584178217),(1733,1144052858179518559),(1743,139654621249704),(1752,76775645045663053291045066),(1764,16644489273),(1775,1040435979809579158),(1777,11585672273255928922138),(1786,138552827412563),(1804,14130485216627722174506),(1829,138549740404773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2188906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9c40098b6d1109 0xeec225844f11be 0x1dac3c080a7001a 0x1eb43d587af0e66) (w 0x2324476804111ea 0xc43e288f4801b 0x178c0c740438082 0x34021404f9132)) (q (w 0x3bc3d8400d9192 0x2b5c43740438f5a 0x2c0218521097a 0x1463d8874d0f5a) (w 0x15e06a83ad02b1 0x94c2f1801304f1 0x37d46c580571132 0xa4003804111ea))) (q (q (w 0x33c2006c00d01aa 0x4dc0cd847f1352 0x3402083ad0062 0x1eb423f86a680af) (w 0x1c09b85290062 0x2264147804111be 0xea44b3405780ae 0xc43d68e4b0eaa)) (q (w 0x1c09b815100ae 0x23b4006824511be 0x36005804111ea 0x63c437819b1131) (w 0x237c29488f515de 0x1040dd803108fe 0xbac1654057800e 0x26d406880e7066e)))) (q (q (q (w 0x23d45668051134e 0x6ec005800d0ac6 0x15c46480070082 0xeec06b803e80bf) (w 0x1c8c330895313ce 0x21bc67880c90dee 0xbb43f3403f8fd2 0x14444c89a7136a)) (q (w 0xe6c01f818f159a 0x17c4428e4b0cce 0x2c006856311ea 0xc423f88df0a52) (w 0x232400380410376 0x6ec1cb403f80ae 0x11602080450062 0x13a021c0430f89))) (q (q (w 0x3401f85c1018a 0x114437804111ea 0x354021803080a3 0x1444648b451156) (w 0x10447a800d0ac6 0x2c022886f097a 0x2c1228df4801b 0x2fec6c54043807e)) (q (w 0xfc005804109d6 0x4ac009804e8017 0x23d4021800b001a 0xa22005c041007e) (w 0x362068407041e 0xc2005c6050015 0xa94313401386ce 0x19b4497879f1332))))) (q (q (q (q (w 0x166c39187290e4e 0x734446403f8a52 0xb43ef80f31272 0x1eac3a387310ad2) (w 0x263c3cf872717c2 0x1ff404440418112 0xc412280068087 0x1eac020804309e2)) (q (w 0x106044802917c2 0x10406a8b110061 0xc2020caa30112 0x11606a804382de) (w 0x1e7c06189151539 0x2d415f81b906d2 0x2ca403187c10b82 0x11f406a8031159a))) (q (q (w 0x22430f8027019a 0x30c54e404f8a8e 0x2641b489150042 0x24242cd879f0372) (w 0x9c0d980310162 0xb402780d901aa 0x1041ed80890c3e 0xff2013c2450a8e)) (q (w 0x10a020c2df036a 0x1e0138089000e 0x1482013c07b1115 0x1c9c3a3879f034a) (w 0x13c40138a5712de 0x134a013caa30112 0x9c01880d51546 0x222a003c089000e)))) (q (q (q (w 0x50c093402794ae 0x45c01840438146 0x1e640448279075a 0xa2003c007131e) (w 0x1e0448007008a 0x66324817f0031 0x2dc4166851303cd 0xbb425d80ed16f2)) (q (w 0x90c6974045800e 0x13e25785130a2a 0x12ac2e8809b0685 0x190c05a851305b2) (w 0x18446a282c3078a 0x13c000861f0c1a 0x30f41644051800e 0x13c07a85130486))) (q (q (w 0xcca028c051000e 0xfbc324814b04d6 0x187c0278051095a 0xc9a027c0070002) (w 0x19b414880290032 0x82c57480b50e46 0x13c30584b7078a 0x4018847f0c3e)) (q (w 0x216a022c045000e 0x85c19287bb022a 0x44f7879f0e4e 0xf22027c22b000e) (w 0x19a41058a570e9e 0x1924000803108fe 0x5d2028c007064a 0xbb4175815d07e2)))))) (q (q (q (q (q (w 0x1442b1861d05a6 0x1924000803108fe 0x14600380190052 0x15e3218d050781) (w 0xa404b82e715d1 0xc423f835906be 0x17e00380510002 0x14417682eb009d)) (q (w 0x1c02f8056809f 0x39202fc04f008a 0x2cf446081631202 0x132c1d3830106fa) (w 0x2f1c48780630992 0x1bc43a6868b0922 0x1d54393873314e6 0x2a443cf87990f46))) (q (q (w 0xb2c068847f0c4a 0x13c02f83250c7e 0xb400080310366 0x14430f8007008a) (w 0x26445e98384809f 0x295a028cb3d17fa 0x1c000803104d6 0x189451b879e80bf)) (q (w 0xf400c80290a52 0x1c000803108fe 0x13c25e805f1166 0x1a44036821e8033) (w 0x10ac0b280df0496 0x2e8c13780a10992 0x1ccc1c386f10922 0x1e7c3d087990e4e)))) (q (q (q (w 0x11fc00c86251522 0xae400380010062 0x22bc45980fd005a 0x11402784bd00be) (w 0x11402b4019864a 0x14a46694057800e 0xa443cd87270d4e 0x15c1ac8029064a)) (q (w 0x64000803108fe 0x184c0274029800e 0x166c10f40298052 0x2b5c5d1824b10ce) (w 0xbfc1d380a302c6 0x124c2658521027e 0x1c9c39986f10e9a 0x1e7c3d087990f46))) (q (q (w 0x64014864913de 0xc423f8045005a 0x6615c80070002 0x21841d783071a55) (w 0xe443998ad717fa 0xc423f87270922 0x1e7c00c84710002 0x147c2338521000e)) (q (w 0x1e8c3a6802d027e 0xa42e482fe8053 0x1e8c3a68019000e 0x24240d94029805a) (w 0xa42e480010c3e 0xba014c0070032 0x562ee85df002a 0xa600380190052))))) (q (q (q (q (w 0x1c2ee824304bd 0x6600c802905da 0x14a014c61f00a9 0x11600384bb0bbe) (w 0x2b643cf844f0445 0x174c05a82bf0372 0xa41ad8039051e 0x172401e847f0c3e)) (q (w 0x40188045005a 0xafa014c019000e 0xf42e9898502e2 0xa42ae84bd0b92) (w 0x26a01cc02d000e 0x177c2ee8d4d0aaa 0x172401c82ef0096 0x1c014855d097a))) (q (q (w 0xa42ae84bd019e 0x24e40f888588053 0x1c9c36b84930922 0xc423f82bf0f3e) (w 0x174c01480190002 0x2cf411a4029800e 0x1a840214039911a 0x14423980970e3a)) (q (w 0x294457a8301089e 0x61c52a84c90996 0x1c9c39986f10e9a 0x1e7c3cc87a31522) (w 0x27bc19280130652 0x1c000803108fe 0x11fc01c8029005a 0xa400380010062)))) (q (q (q (w 0x2cf425940138032 0xe1201cc88d040e 0x412022cbfd178e 0x1a9c04b80430526) (w 0x1484243804502ca 0x18c26484cb14f2 0x1a2c2498a55178e 0x1c9c39986f10e9a)) (q (w 0x24243cf87990f46 0x4c2f5803908fe 0xc423f861f005a 0xa400c80070002) (w 0xc423f81be8027 0x2ba2016c0070002 0x3c57840398b86 0x173c16c8148801f))) (q (q (w 0x3c01640458ba2 0xa400c80070072 0xad4530400f8026 0xb6294859b0382) (w 0xf4440804110d5 0xc423f802d112a 0xb600c80070002 0x1c9c353828f004d)) (q (w 0xe5445b402788fe 0x9c3cf8909112a 0x30e2013c47f0a52 0x13bc279809d01c2) (w 0x166c0c140398d22 0xc423f86f714c2 0x31ca01ec0070002 0x12c0a081ed00ba))))))) (q (q (q (q (q (q (w 0x6ac49c815305de 0x22540e0803f19aa 0x12dc01e828f052a 0x14a401680270ad2) (w 0xa4009800f08fe 0x1c00080310032 0x61401c8ba8804f 0x6dc1f382630182)) (q (w 0x14b43aa86e30e9a 0x32c06188670a5e 0x22cc4e3887d0176 0x2a9401e879f0f46) (w 0xc9420082d503ca 0xa3c4848d0d0b36 0x9c44887db11b6 0xa4009849b001e))) (q (q (w 0x1c00080310032 0x3e06e8718800f 0x7da009c28f1871 0xaea00cc01f0046) (w 0x2f7200fc1d10682 0x339c168402388fe 0x1dc1a94027848e 0x5ec013402984f6)) (q (w 0xd642e783c1018e 0x4242e78242804f 0xe614a80dc805b 0x103a01ecb9d03d5) (w 0x1fc0f4400f801e 0xb44580810f0172 0x12d41e88aff16e2 0x234a01fc0ed16f2)))) (q (q (q (w 0x1c466b40318062 0x5e422f836c8083 0x23ca027c3f50b12 0x1c00540518112) (w 0x15dc13e8574800f 0x14e0c482dc8017 0x4a2000c0010061 0x1c303405580ea)) (q (w 0x14b4297800280af 0x17600388dc8007 0x2f4c35486ad0995 0x17e59d84850156) (w 0x231a030c00710d9 0x1c45c406d800e 0x1de00388ea80eb 0x239203dc007112d))) (q (q (w 0x1c326407f800e 0x25e00387e48113 0x27ea04cc0071105 0x1c50a409b800e) (w 0x29e0038d9e8143 0x3722058c0071bc5 0x1c3ac40b5800e 0x2e6003899c816f)) (q (w 0x42a05dc00704d1 0x1c4ed40bd800e 0x5e00380168187 0xaaa040c0070101) (w 0xc3c70c4007800e 0x8cc0cb8256818b 0xbdc11e83710152 0x1ecc376866b0162))))) (q (q (q (q (w 0xc3c02d8a770f56 0x2d4120807b1022 0x1fe44a3405b95e2 0x2a603b807f0c66) (w 0x2c607682e90599 0xac403382671609 0x137c018406783c2 0x33626b8030818f)) (q (w 0x2be69980af0161 0x12e025856100cd 0x19e17480ed13a1 0x302012c02504a9) (w 0x11fc01a40218042 0xae0158974806b 0xa00cc0190361 0x106401840038bfe))) (q (q (w 0x33e28480308183 0xc2069c41d0061 0x138401840d58a1a 0x36609c803081af) (w 0xc206dc1330061 0x136401840e789c6 0xc626e803081df 0xa078c4f70451)) (q (w 0x21401640038bfa 0x1324381816c810b 0x10bc0c3851d013a 0x1fc2c6807681e7) (w 0x2fe05f802481ff 0x1c04619829d0241 0xe6c0d341018dfe 0x1034264410b8772)))) (q (q (q (w 0x182080c6ff0202 0xdc03d8d6315de 0x14ac04b854b0386 0x1d7c2e885cf005e) (w 0xee4242849f09fe 0x126c0038731164e 0x1fc2e4805d0002 0x64401d403781fe)) (q (w 0x90405280f9023a 0x40452584911866 0x25c4b786ff0e02 0xee000848500fe) (w 0x2641dc80650a95 0xdc593805f09fe 0x58401d87310ebe 0x17242e7805d005e))) (q (q (w 0x126c00380970ba2 0x3fc2cc85970a56 0x1c1201bc00100fe 0x29ac1cc8121037a) (w 0xe6c365873f1376 0x180c35383ed0ebe 0x2bc419b87010932 0x114084807b0482)) (q (w 0xbc0368515010a 0x17242e7803700ba 0x165c29580970ba2 0x2ec07f86470b32) (w 0xde000847f00fe 0xee0c4818701d1 0x1164db81c30161 0x19603d80b50a0d)))))) (q (q (q (q (q (w 0xd341a782990991 0x11fc353831f0e7e 0x11a406e817c814b 0xbdc03a82110426) (w 0x1bb43a6806104ca 0x12045db828d0172 0x1eb43d587b10906 0xa1419f830f0f9a)) (q (w 0x144052863304f2 0x165c148809700fe 0x1fc2958599006e 0x6bc0e78688814b) (w 0x192058c52b0426 0x4bc010806f0632 0x16642cb80970162 0x1b5c1a5831f0f66))) (q (q (w 0x14ac3ef87ad174e 0x14402e80a500f6 0x8603f80370522 0x1ff418780090f59) (w 0x2603d82f3035e 0xd2c17980c50ff9 0x384160406580f6 0x13416b811f03aa)) (q (w 0x1bb418c8b9b1606 0x1abc03786d70dc6 0x4bc3d687ab0d22 0x18ec241847d0276) (w 0x240328211063e 0x14ac04b807b0696 0x151c02885990b2e 0x2f2c29d81928013)))) (q (q (q (w 0x1eb403787270dae 0x25c18f863b025e 0x1840338098809b 0x1d2052cbb70f2e) (w 0x19c04c8af3175e 0x165c295804c8163 0xcfc10980510b32 0x113c08d40bb80a2)) (q (w 0x1db44be893b121e 0xc7435383cf063e 0x14ac04b806d08fa 0x265439140c580a2) (w 0x11fc058806118ba 0x14ac18f40e98a56 0x15421640f980a2 0x164047871b0d4a))) (q (q (w 0x1bb43b58bcb05f6 0x6bc3d687ab0dae 0x120c240804d0c76 0x31419f80e901f2) (w 0x16642cb852b012e 0x2605d800900a2 0x13606a80cf005d 0xdc14880090041)) (q (w 0x84c00b400980fe 0x1bb424182f70422 0x1eb43d586a7174e 0x8655d833f061e) (w 0x5c03881af1795 0x8202ac097013a 0x13ec27e807f0a56 0xdc148800900a2))))) (q (q (q (q (w 0x20406889228013 0x6bc4b2402180c2 0x1c9c3aa80970326 0x16611680bd00ea) (w 0x1bc29d812f0929 0xb8c5cc8a7d003a 0x31603080bb8192 0x25c39386d700b2)) (q (w 0x2ea02cc5990b2e 0x1a6405dc96f0daa 0x3562e6804d0042 0x14403f80590f85) (w 0x18202cc0ff006e 0x13206ac09701aa 0x2dc01f80ed1bbe 0x165c02c833701aa))) (q (q (w 0xdc07f807f0b32 0x257a02cc0090482 0x164036800708fa 0x1fc01b80510a56) (w 0x49c0b4863a80b3 0x1cfc3d68c330146 0x182051c47f0d4e 0x28a06acbaf0192)) (q (w 0x30cc0a1808f0d4a 0x25c24986a70e7e 0x13c42cc85970a56 0x14ac615847f00a2) (w 0x1fc01b805908fe 0x11fc5b240598012 0xe04544408f89e2 0x1c0c295893b085a)))) (q (q (q (w 0x65c40b40a3813a 0x27436180a3042a 0x1a9c3b6808f068e 0x13f429587010ebe) (w 0x1fc02e8b6509f6 0x1a9c3d6863500a2 0x2403f85990a56 0x28e01b805100b2)) (q (w 0x25c0bb89a1102d 0x3e627e895681d3 0x3e40e780dd0009 0x13f431d87ab0ed6) (w 0x23c2cc809701d2 0x1624084830a56 0x314449d844f1511 0x25c0e780dd0d8a))) (q (q (w 0x1204241805d00fe 0x1eac539876b12ae 0x1427d863b0f5a 0x174004807f0b32) (w 0x28c01b805100b2 0x165c04b80c4800b 0x174022807f0b32 0x28c23e806d00b2)) (q (w 0x24ec227842c808b 0x374362871918a2 0x2640e389b71376 0x1b5c539876b008a) (w 0x18d43d687ab0e4e 0x1740478599012e 0xdc028800900b2 0x1204241807f0a56)))))))) (q (q (q (q (q (q (q (w 0x16002807b0146 0x70c0da823f136d 0x2dc4168809905a6 0x38a022c0ed1a66) (w 0x1eac081883d040a 0x2ec17180c90d32 0xd2402280610316 0xcdc05b8345068e)) (q (w 0x120c23e806d000a 0x25c02c805d0146 0x1442cc85970a56 0x24ea002c07f006e) (w 0x1b2405982150812 0x1dac487808b00de 0x18cc3d687ab0e4e 0x13c45ce404589f6))) (q (q (w 0x1c9c3438747025a 0x243c065832312de 0x24c048806f0d4a 0xd241a380450076) (w 0x180404b8293052a 0x3112022c05100fe 0xaa415180cb004a 0x1eb43938493054e)) (q (w 0x11414982950c6a 0xdc02885990b2e 0x14300800900fe 0x13c41e18632800b) (w 0x9c01640098c02 0x1b400381fc804f 0xde1e8838e805b 0x332022c0db0061)))) (q (q (q (w 0x36c07740598182 0x23e294805c8117 0x2e8c24980d105e9 0xe040ef40a3890a) (w 0x15d410084fd04ba 0x14c440b8a890506 0x1fc028805d0c66 0xa4412040b3800a)) (q (w 0x15d400685768177 0x362b98005012e 0x147c27684f11195 0x12e174804a818b) (w 0xc406dc0d90565 0xf7c3fa40dd8182 0x19e033806081d3 0x2d417080a11099))) (q (q (w 0x24d400f40a185a6 0xec29340f9833e 0x36006807e8077 0x49453482c50999) (w 0x1fc5f68097001a 0x1ce039800a801b 0x3207fc33b1851 0x17845f68073035e)) (q (w 0x1bb437f876b0a7e 0x1fc00280970ea6 0x1df41b78524801b 0x14061800d0e8e) (w 0x10ac264400d88e2 0x310410485f303ea 0x1ab4380877d0ebe 0x26ea039c5290d52))))) (q (q (q (q (w 0x1cc09880930776 0x3fc5f689010232 0x1d7c356892f1742 0x1c04354868f0df2) (w 0x25c0368007090a 0x174294830f0522 0x3fe091894e80e7 0x2d0201cc2930071)) (q (w 0x35ac04c410188fe 0x42603b810380fe 0x1c409883a319d9 0xdca04ec09d0126) (w 0x1322087c3750472 0x243a088c503089e 0x1784037411588fe 0x1c041f48542822f))) (q (q (w 0x8ea08cc75312de 0x2dc31a411b836e 0x1d46b28108823f 0x28ec036811f1432) (w 0x42603b805100fe 0x2e7438080ab0049 0x1b4003847d02ce 0x9427e8b9c8243)) (q (w 0xdc1ec809f002e 0xe6c0ca84490242 0xaf428285ed0722 0x286403a87f50a7e) (w 0x1dac2ba84050aee 0x1e043a681ad0132 0x1eac3d787b10eaa 0x1dc06181090f5a)))) (q (q (q (w 0xde028807f000a 0x65c13f874d0241 0x264c61087ab0f62 0x1c51d8a830152) (w 0x14c4002807700da 0x2ca04fc07f00ba 0x3243b68107170e 0x1840c5822505c6)) (q (w 0x35ac081804904ca 0x51c1c980930cde 0x141638097023e 0x1fc50c807500ba) (w 0xdc04f849b00ee 0xc8c618404980a2 0x1c4628814d0196 0x14c38286c30e06))) (q (q (w 0x1bf42f782bd01f6 0x28b454488170402 0x29cc3b587810fea 0x1eac3d787b10eaa) (w 0x27c24d80490f5a 0x1dc04b8a19058e 0xdc02e8051000a 0x9b4040403780fe)) (q (w 0x12601f85d70baa 0x98204fc383121d 0x3cc54e86a7068e 0xe9c5e981f5070a) (w 0x31459485210922 0x1b401a810106fe 0x1d3439987af012e 0x1eb43938a570f62)))))) (q (q (q (q (q (w 0x1eac37f84c91866 0x902054c47f09e2 0xdc05b833f0092 0x18d4028800709d6) (w 0x35c018404980a2 0xc141858d430b0e 0x14402486328063 0x12d408680748093)) (q (w 0x20c059c0eb05fa 0x1dc27580070042 0x1eb4387869b006e 0x19fc00140c58092) (w 0x1ec05a828f031e 0xd540184003812e 0xc604185d501b2 0x2f4c5ed852d0209))) (q (q (w 0xc41208a6916a6 0x11f437680970006 0x902001c08302c2 0xc05b833f0062) (w 0x11f45be8c81122a 0xdc028806d173a 0x1b8c36b87ab00ee 0x1ec43a687ad0e66)) (q (w 0x31402487b30cd6 0x13405980208007 0xdc00185d70106 0x1eb4387869b00ee) (w 0x2ebc03d40038092 0x1840198099038a 0x295c62e80a900ea 0x15cc028800308fe)))) (q (q (q (w 0x151c03b8097006e 0x31402487ad0e4e 0x21c01c8abc8007 0x1d5439389011682) (w 0x2acc1dc8cad01e2 0x144036800708fa 0x1742948077012e 0x97402a40318006)) (q (w 0x24044db82f71726 0x1bb43c084810906 0x1a9c3aa86d714e6 0xc3c3d687ab0f5e) (w 0x14a419f8abb0522 0x12606b80588067 0x24340358221009d 0x22a027cd43006e))) (q (q (w 0x904024804f01ce 0x13c427d84fd0066 0x1dc01b805109d6 0x36c2019c00300ba) (w 0x16c40608049019e 0x1142c0862e80ab 0x1546a1804f01ce 0x13e00180370112)) (q (w 0x1d3413281a300e9 0x1843aa870f0f02 0x16c3d687af0f62 0xcfc55d8bb712ae) (w 0x1440278241014e 0x17403b80370ae6 0xc601980310006 0x4440a183810fe1))))) (q (q (q (q (w 0x13245c989010332 0x1e044db89bb092e 0x1c9c53983a90dfe 0x1ebc00480ad0eaa) (w 0x18cc55e87ad0f56 0x144019803108fe 0x1dc04b80370ae6 0x45a001c00300ba)) (q (w 0x3d41984031945a 0x132019c03f0102 0x30ca01bc0330b9a 0xfe37f84930086) (w 0x13611682db00e9 0xa3c38087ab0c69 0x13e02880b700f6 0xcfc08986d30149))) (q (q (w 0xc02780330482 0x1c27580c300a2 0xa540a9853e8067 0x32b43a987010232) (w 0x1560288b6300da 0x18406a82e318f9 0x243c14a80bd004a 0x1c041ee8119009a)) (q (w 0x1363a9896f0daa 0x204401bc0370481 0x154027804d0f56 0x1fc001800500a2) (w 0x932019c0330186 0x20434b80d11226 0x1b8c00940218042 0x1a4431a80e10f5a)))) (q (q (q (w 0x120404b813b002e 0x47a009c48308fa 0x6bc2a1875112d6 0x3f411680bd0026) (w 0x13ac27d84fd0042 0x2dc23e806d00a2 0x6bc097401380f6 0x2f4236854300de)) (q (w 0x2974030822d00ea 0x1d34335809f0cfe 0x1ecc3aa87270dae 0x4c31b87ad0f62) (w 0x14404b80b7016a 0x4e23e806d0c02 0xcfc13c8bb700cd 0x1b4009803700a2))) (q (q (w 0xc002803308fa 0x67400740138186 0x2ff410085750772 0x1c9c399876b1682) (w 0x1b1c05587ad0f56 0x1c016807d1476 0x2fa007c09700da 0x1244249806b0462)) (q (w 0x7e2010c0e701ae 0x1a4c1cd80e30232 0xa4c14a8095002e 0x1c9c01080cc8067) (w 0xfec3d684050646 0xcc1a3863502be 0x13ac171818b0526 0x76a010c4fd09f6))))))) (q (q (q (q (q (q (w 0x2a1424a80338742 0x1a643a887230da6 0xde06487010cda 0x1b5c08c80f70065) (w 0x1eb43d587270d36 0x32401b80210c66 0x2a5403a4021812e 0x2de425a84b9075e)) (q (w 0x2a1404c403381da 0x18cc3d68755015e 0x18401984eb019e 0x126c02782b90042) (w 0x30c03f8005001e 0x3e028801300ba 0x43c0e7813b0d9d 0x86c0c58a29003e))) (q (q (w 0x1ec300809700c2 0x3840c3810e8043 0x73c09d86910d9e 0x2d41268c83003e) (w 0x1b8c335802101fa 0x47c04687ad0f66 0xc2f580b700f6 0x11f43008051012e)) (q (w 0x38c0d440218906 0x24400b8695003a 0x7aa00ec0c905c6 0xfec3d683230eaa) (w 0xb8c0c583470c6a 0x13ec27e801c806f 0x41c07481da803b 0x1c9c34d86d701ee)))) (q (q (q (w 0x78c3d687ab0eaa 0x32401b801d0c66 0x7604b818b05c6 0x1ec43aa874d0079) (w 0xcc27586330f5a 0x8415c801d00c2 0x120423e8483005a 0x1fc002800f0c02)) (q (w 0x3e028801300ba 0x1a8c619837f0085 0x80c37f874d0926 0x1eb43d587b10e4e) (w 0x2dc03d863704a6 0x11fc02884f1012e 0x1bfc52b83648027 0x1eb43d58727122a))) (q (q (w 0x445fe805f1622 0x2bbc03080b100da 0x14427880970a8e 0x5a008c01308fe) (w 0xe6c020819d041a 0x4d4100837f0a3e 0x1dac3a68b410922 0x1ec401a80ad0e4e)) (q (w 0x27fc00487ad0f56 0x25c02e8b1116ca 0x4423f84f100fe 0x30c00180050bd6) (w 0xfa004c00f00a2 0xdfa007c47f12de 0x39c03540118e9a 0x112009c04901de))))) (q (q (q (q (w 0xbc03580d301ce 0xc1418483570442 0x37200bc1551a86 0x36c00b801d81ae) (w 0x1a9c0bb813c802f 0x13ac02440218dc6 0xc2e08008805b 0x350c1568012805f)) (q (w 0x84268401381b6 0x17429480130482 0x13ec27e802d005e 0x25c004800309d6) (w 0x1ec14780b500a2 0xb66a183048043 0x4c01682751335 0x74004800301b6))) (q (q (w 0x72a009c0030012 0x2e6433f8b03073a 0x1bb4335809b10aa 0x1eb43d587b30dae) (w 0x904187863700ca 0x2d414780210026 0x242b980b700f6 0x1f32009c0510006)) (q (w 0x170403c80c7023a 0x12e400b824100a2 0x1c0768b79096a 0xcfc5db806109d6) (w 0x2400980170482 0x76200ec0510006 0x27c33f82af0906 0x1b5c35386ed0cd6)))) (q (q (q (w 0x1eb43d587b30e4e 0x170402e86370a52 0xa44028833f0ae6 0x8600b8241061e) (w 0x2e742a0811b0a79 0x99403a80bd08da 0x1ec405c87550e9a 0x17431b85290f5a)) (q (w 0x8417080990b82 0xa445db8061003a 0x4c00b8241067e 0x17ac30f809700a2) (w 0x4e00485730006 0xe6c1ee8105001d 0x2f1c4b7847f0922 0x1eac3d8801112de))) (q (q (w 0x3e27882f31622 0x17043d5808f0e01 0x3c12089830522 0x4c23f8051012e) (w 0x2152001c0030012 0x2a004c1b70642 0x1db439180ff022a 0x25c05c866d0dde)) (q (w 0x12005c29108fe 0x94297853f0ba6 0x1b543a9807b0012 0x37c5f5400f82a6) (w 0x279c3a6837f074e 0x1c0fb86b50d7a 0x1c1400a804700da 0xa040b986710d22)))))) (q (q (q (q (q (w 0x3c15c804b0132 0x18403a81530736 0x317452b8bc70922 0x25bc36a81150202) (w 0x151c000847f012e 0x1d44018400f80ee 0x30c28280930cda 0x11fc04b800500fe)) (q (w 0x4600085d3051e 0x2bcc238825b049d 0xdfc00840138742 0x1ec03b8001074e) (w 0x32c19189748023 0x1ec1478011002f 0x1c2008c00108fe 0x24c3e486710642))) (q (q (w 0x7dc00c81f3008e 0x14c0258099036a 0x148403a806108de 0x1c529872514a2) (w 0xe9c1bf809700da 0x1b40038cad00ee 0x1d1c3be8011002a 0x400786b70df2)) (q (w 0x32007c0030b92 0x12c03b80750ba6 0x5403085c9000e 0xb8417180990482) (w 0x151c00780a1016a 0x36001800108fe 0x1b040e782190341 0xc3c098802502a6)))) (q (q (q (w 0x9644808bc70922 0x1d4c4b780230056 0x5c07c8529012e 0x22007c47f051e) (w 0x402008c90112da 0x44037809d12f2 0x1d1c1bf83a70126 0xa3c07c8017001e)) (q (w 0x11fc04b807b016a 0x1a41f2400f80ba 0xabc186830f0482 0x54c1cd8039000a) (w 0x2f1c248808704b2 0x1b5448081150202 0x11fc04b875312de 0x4006807700ba))) (q (q (w 0x6c04c40118006 0xb440fa82e90386 0x34423783590596 0x18c528824100c2) (w 0x1c0398725195a 0xe9c1bf809700da 0xf9400240158002 0x70c0fa87ef0bde)) (q (w 0xe9c04b89b71726 0x77408040198002 0x17200dc59d0746 0x1dc000837f0032) (w 0xddc14880288033 0x62411e8323002e 0xdfc1d380150032 0x1cc43a3875f0efa))))) (q (q (q (q (w 0x18c400886b70df2 0x1dc00782b908fe 0x460018001001a 0x25bc24982a30e01) (w 0x3402e852908fe 0x5600180110002 0x24bc480805f01c9 0x1d40c280a30e52)) (q (w 0x282c0858cad0a42 0x11fc04b806d000e 0xdfc02e801b0a52 0x4c2934007874e) (w 0x1c132807508e2 0x1c3439887470ebe 0xb8c04c8061002a 0x6c00882d305c2))) (q (q (w 0x423f8077001e 0x3402e85290006 0x1ec1478022800f 0x2ec011400f80ba) (w 0x40078085004e 0x170c03f800d00ba 0xea007c003000e 0xe8c09a80090082)) (q (w 0x5c24c876f0dba 0xa3c00f868f0c06 0x27fc294809700f6 0x902004c05d08fe) (w 0x14a404280270016 0x1fc002800d00ba 0xc00080070b86 0x2c05a80088017)))) (w 0x1fc00786e10e8e 0x1c2f585c3000a 0x15c0018001001a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2188906 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1850,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z309 71),Z4044,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1181 32),(R u57 (R u42 Z2072 42) 57),Z3382⟩,⟨Z530,Z1468,Z2394,Z3623⟩,⟨(R u71 Z732 71),(R u1 Z1653 1),(R u119 Z2729 119),Z3829⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3975,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,(R Z1900 u69 69),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4081,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1271 26),(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨Z590,(R u32 (R u26 Z1492 26) 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3696⟩,⟨Z814,(R u50 (R u42 Z1707 42) 50),Z2767,Z3877⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u6 Z1077 6),(R u70 Z1950 70),(R u119 Z3257 119)⟩,⟨⟨(R u42 Z428 42),Z4126,(R u42 Z428 42),(R u42 Z428 42)⟩,(R Z1348 u59 59),Z2276,Z3517⟩,⟨Z633,(R u32 Z1539 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3739⟩,⟨(R (R Z897 u90 90) u114 114),Z1773,(R u119 Z2833 119),Z3903⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4020,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1132 u55 55),(R u71 Z2002 71),Z3328⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,(R u32 (R u26 Z1386 26) 32),Z2363,Z3574⟩,⟨Z686,Z1579,Z2683,Z3787⟩,⟨Z933,(R (R Z1820 u44 44) u52 52),(R u119 Z2853 119),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1864,(R u122 Z3089 122)⟩,⟨⟨(R u71 Z313 71),Z4063,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u57 Z2080 57),Z3388⟩,⟨Z560,(R (R Z1479 u89 89) u125 125),Z2419,Z3651⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1670 65),(R (R Z2751 u113 113) u125 125),Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3979,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,(R u6 Z1909 6),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z379 1),(R Z4087 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u26 Z1277 26),Z2203,Z3456⟩,⟨(R Z602 u5 5),(R u26 Z1499 26),(R u57 (R u50 Z2490 50) 57),Z3712⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1743 u106 106) u114 114),Z2777,Z3881⟩⟩,⟨⟨⟨Z164,Z4006,Z164,Z164⟩,(R u70 Z1095 70),(R u7 Z1962 7),Z3295⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4130,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2297 u46 46) u61 61),Z3524⟩,⟨(R u6 Z650 6),(R u32 Z1544 32),(R (R (R Z2615 u52 52) u55 55) u59 59),Z3760⟩,⟨Z905,Z1778,(R u119 Z2837 119),Z3910⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4027,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u119 (R u71 Z1146 71) 119),(R u48 Z2016 48),Z3337⟩,⟨⟨Z506,Z4161,Z506,Z506⟩,Z1409,(R (R Z2381 u106 106) u112 112),Z3579⟩,⟨(R u7 Z700 7),(R u32 Z1590 32),Z2693,Z3801⟩,⟨Z942,Z1829,(R u119 Z2857 119),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R Z1875 u5 5),(R u122 Z3093 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4071,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u26 Z1223 26) 57),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3424⟩,⟨Z574,(R u32 Z1483 32),Z2424,Z3656⟩,⟨Z792,Z1693,Z2756,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,(R u6 Z1924 6),Z3211⟩,⟨⟨Z391,Z4104,Z391,Z391⟩,(R (R u26 Z1292 26) u58 58),(R (R Z2220 u105 105) u123 123),Z3501⟩,⟨Z610,(R (R Z1529 u90 90) u96 96),(R u57 Z2499 57),Z3718⟩,⟨(R u26 Z856 26),Z1749,Z2787,Z3885⟩⟩,⟨⟨⟨Z190,(R Z4010 u60 60),Z190,Z190⟩,(R u70 Z1103 70),(R u7 Z1973 7),Z3317⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),Z2306,Z3547⟩,⟨(R u70 Z667 70),Z1553,(R u119 Z2626 119),Z3775⟩,⟨Z916,Z1786,(R u119 Z2841 119),Z3916⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4031,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u48 Z2028 48),Z3352⟩,⟨⟨Z513,(R Z4165 u60 60),Z513,Z513⟩,(R (R Z1427 u90 90) u96 96),(R u48 Z2385 48),Z3596⟩,⟨(R u71 Z717 71),(R (R u32 Z1609 32) u64 64),(R Z2697 u114 114),Z3808⟩,⟨Z952,Z1833,(R (R (R Z2884 u52 52) u55 55) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1028 u5 5),Z1886,Z3097⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4075,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3433⟩,⟨Z578,(R u26 Z1487 26),(R Z2432 u112 112),Z3665⟩,⟨(R u1 Z806 1),(R u50 Z1699 50),(R u50 Z2760 50),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),(R u70 Z1944 70),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4110 u60 60),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1322,Z2258,Z3510⟩,⟨Z622,(R u32 Z1535 32),(R u50 Z2547 50),Z3724⟩,⟨Z872,Z1760,(R Z2800 u114 114),Z3898⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4014,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R u119 (R u71 Z1994 71) 119),Z3321⟩,⟨⟨Z484,Z4153,Z484,Z484⟩,(R u26 Z1378 26),(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨(R u70 Z674 70),Z1573,Z2678,Z3782⟩,⟨Z926,Z1798,(R u119 Z2846 119),Z3922⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4038,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1168 32),(R Z2061 u112 112),Z3375⟩,⟨Z522,(R Z1451 u61 61),(R u48 Z2389 48),Z3615⟩,⟨(R u71 Z726 71),Z1640,(R Z2723 u55 55),Z3823⟩,⟨Z986,Z1846,Z2905,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z1851,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z310 71),(R Z4045 u60 60),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1186,(R u57 (R u42 Z2074 42) 57),Z3384⟩,⟨(R Z550 u44 44),(R (R Z1476 u89 89) u125 125),Z2396,Z3629⟩,⟨Z735,(R u1 Z1655 1),(R u119 Z2730 119),Z3830⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3976,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,(R Z1901 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4084,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1272 26),(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨Z596,(R u32 (R u26 Z1493 26) 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3707⟩,⟨(R u65 Z821 65),(R u50 (R u42 Z1710 42) 50),Z2768,Z3878⟩⟩,⟨⟨⟨Z161,Z4003,Z161,Z161⟩,(R u70 Z1086 70),(R u70 Z1951 70),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4127,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,Z1354,Z2287,Z3519⟩,⟨(R u6 Z638 6),(R u32 Z1540 32),(R (R u50 Z2566 50) u58 58),Z3756⟩,⟨Z898,Z1774,(R u119 Z2834 119),Z3904⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4022,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),(R u119 (R u71 Z2003 71) 119),Z3331⟩,⟨⟨Z500,Z4158,Z500,Z500⟩,(R u32 (R u26 Z1387 26) 32),Z2365,Z3575⟩,⟨(R u7 Z688 7),(R Z1584 u96 96),Z2690,Z3789⟩,⟨Z935,(R (R Z1823 u44 44) u52 52),(R u119 Z2854 119),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1866,(R u122 Z3090 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4065,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1213 u96 96),(R u57 Z2081 57),Z3390⟩,⟨Z562,(R (R Z1480 u89 89) u125 125),Z2420,Z3652⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1673 65),Z2753,Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3980,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),(R u6 Z1912 6),(R u122 Z3196 122)⟩,⟨⟨(R u1 Z382 1),Z4088,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u26 Z1283 26),Z2214,Z3479⟩,⟨(R Z604 u5 5),(R u26 Z1500 26),(R u57 (R u50 Z2493 50) 57),Z3713⟩,⟨Z845,(R (R Z1744 u106 106) u114 114),Z2781,Z3882⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,(R u70 Z1099 70),(R u7 Z1965 7),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4131,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2299 u46 46) u61 61),Z3540⟩,⟨(R Z656 u46 46),Z1547,(R (R (R Z2616 u52 52) u55 55) u59 59),Z3761⟩,⟨Z907,Z1780,(R u119 Z2838 119),Z3911⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4028,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u48 Z2019 48),Z3339⟩,⟨⟨Z507,(R Z4162 u60 60),Z507,Z507⟩,Z1410,Z2382,Z3589⟩,⟨(R u7 Z704 7),(R u32 Z1592 32),(R Z2694 u114 114),Z3803⟩,⟨Z947,Z1830,Z2859,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R Z1876 u5 5),(R u122 Z3094 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4072,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u26 Z1225 26) 57),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3425⟩,⟨Z575,(R u32 Z1484 32),Z2425,Z3658⟩,⟨(R u1 Z795 1),(R u42 Z1695 42),Z2757,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),(R u70 Z1935 70),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4107,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u26 Z1293 26) u58 58),(R Z2221 u123 123),Z3505⟩,⟨Z616,(R (R Z1530 u90 90) u96 96),(R u57 Z2502 57),Z3719⟩,⟨(R u50 Z858 50),Z1751,Z2788,Z3886⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4011,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,(R u7 Z1976 7),Z3318⟩,⟨⟨Z478,(R Z4137 u60 60),Z478,Z478⟩,Z1375,Z2311,Z3563⟩,⟨(R u70 Z668 70),Z1560,(R u119 Z2627 119),Z3776⟩,⟨Z919,Z1789,(R u119 Z2843 119),Z3919⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4033,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u119 (R u71 Z1155 71) 119),Z2034,Z3353⟩,⟨⟨Z516,(R Z4166 u60 60),Z516,Z516⟩,Z1428,(R u48 Z2386 48),Z3611⟩,⟨(R u71 Z720 71),(R (R u32 Z1610 32) u64 64),Z2700,Z3809⟩,⟨(R Z973 u52 52),Z1835,(R (R Z2885 u52 52) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,Z1889,Z3098⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4076,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),Z2170,Z3434⟩,⟨Z579,(R u26 Z1488 26),(R Z2433 u112 112),Z3670⟩,⟨(R u1 Z808 1),(R u50 (R u42 Z1701 42) 50),(R u50 Z2764 50),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3995,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),(R u70 Z1946 70),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z421,Z4111,Z421,Z421⟩,(R Z1344 u59 59),Z2259,Z3512⟩,⟨Z625,(R u32 Z1536 32),(R u50 Z2560 50),Z3733⟩,⟨(R Z892 u90 90),Z1763,(R Z2801 u114 114),Z3900⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4015,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R u71 Z1997 71),Z3323⟩,⟨⟨Z490,Z4154,Z490,Z490⟩,(R u32 Z1380 32),(R Z2326 u125 125),Z3569⟩,⟨(R u70 Z676 70),Z1575,Z2679,Z3783⟩,⟨Z928,Z1799,(R u119 Z2847 119),Z3927⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4039,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1172 32),(R Z2062 u112 112),Z3376⟩,⟨Z526,(R Z1454 u61 61),(R u48 Z2390 48),Z3616⟩,⟨(R u71 Z727 71),(R u1 Z1644 1),(R (R Z2724 u55 55) u61 61),Z3826⟩,⟨Z991,Z1847,Z2911,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3952,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1852,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z311 71),Z4046,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,(R u57 Z2076 57),Z3385⟩,⟨(R Z551 u44 44),(R (R Z1477 u89 89) u125 125),Z2399,Z3644⟩,⟨Z739,(R u1 Z1659 1),Z2736,Z3833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3977,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R Z1904 u69 69),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4085,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u26 Z1274 26),(R Z2196 u59 59),Z3446⟩,⟨Z599,(R u32 (R u26 Z1494 26) 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3708⟩,⟨(R u65 Z824 65),Z1720,(R u50 Z2770 50),Z3879⟩⟩,⟨⟨⟨Z162,Z4004,Z162,Z162⟩,(R u70 Z1089 70),Z1952,Z3291⟩,⟨⟨(R u26 Z433 26),Z4128,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1356,Z2289,Z3521⟩,⟨(R u6 Z644 6),(R u32 Z1541 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3758⟩,⟨Z900,Z1775,(R u119 Z2835 119),Z3906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4023,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u119 (R u71 Z2004 71) 119),Z3333⟩,⟨⟨Z503,(R Z4159 u60 60),Z503,Z503⟩,(R u26 Z1389 26),(R (R Z2376 u106 106) u112 112),Z3577⟩,⟨(R u7 Z691 7),(R Z1585 u96 96),Z2691,Z3791⟩,⟨Z937,(R (R Z1825 u44 44) u52 52),(R u119 Z2855 119),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1008,Z1869,(R u122 Z3091 122)⟩,⟨⟨Z315,Z4067,Z315,Z315⟩,(R Z1214 u96 96),(R u57 Z2083 57),Z3403⟩,⟨Z563,Z1481,Z2421,Z3653⟩,⟨(R (R Z789 u96 96) u112 112),(R u65 Z1679 65),(R u50 Z2754 50),Z3840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3981,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R u6 Z1915 6),Z3200⟩,⟨⟨(R u1 Z385 1),Z4089,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u26 Z1286 26),(R (R Z2217 u105 105) u123 123),Z3486⟩,⟨(R Z606 u5 5),Z1516,(R u57 (R u50 Z2496 50) 57),Z3715⟩,⟨(R u50 Z849 50),(R (R Z1745 u106 106) u114 114),Z2782,Z3883⟩⟩,⟨⟨⟨Z188,Z4008,Z188,Z188⟩,(R u70 Z1100 70),(R u7 Z1967 7),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4134,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2300 u46 46) u61 61),Z3545⟩,⟨(R u70 Z661 70),Z1549,(R (R Z2617 u52 52) u55 55),Z3762⟩,⟨Z911,Z1783,(R u119 Z2839 119),Z3912⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4029 u60 60),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),(R u48 Z2022 48),Z3341⟩,⟨⟨Z510,Z4163,Z510,Z510⟩,Z1411,(R u48 Z2383 48),Z3591⟩,⟨(R u7 Z706 7),(R u32 Z1595 32),(R Z2695 u114 114),Z3805⟩,⟨Z950,Z1831,(R (R (R Z2880 u52 52) u55 55) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),Z1883,Z3095⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4073,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u26 Z1226 26) 57),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3427⟩,⟨Z576,(R u32 Z1485 32),Z2427,Z3661⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R u50 Z2758 50),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),(R u70 Z1938 70),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4108,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u26 Z1294 26) u58 58),(R (R Z2222 u105 105) u123 123),Z3508⟩,⟨Z618,(R (R Z1533 u90 90) u96 96),(R u57 Z2503 57),Z3721⟩,⟨(R u50 (R u26 Z860 26) 50),Z1752,Z2793,Z3896⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4012,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1110,(R u71 Z1988 71),Z3319⟩,⟨⟨Z480,Z4138,Z480,Z480⟩,(R u32 (R u26 Z1376 26) 32),Z2317,Z3564⟩,⟨(R u70 Z670 70),Z1571,(R u119 Z2639 119),Z3778⟩,⟨Z921,Z1794,(R u119 Z2844 119),Z3920⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4034,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u119 (R u71 Z1156 71) 119),Z2043,Z3372⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,Z1430,(R u48 Z2387 48),Z3613⟩,⟨(R u71 Z721 71),(R (R u32 Z1612 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3810⟩,⟨(R Z975 u52 52),Z1839,(R u119 Z2890 119),Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3973 u60 60),Z35,Z35⟩,Z1035,Z1892,(R Z3103 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4078,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R (R Z2191 u44 44) u59 59),Z3436⟩,⟨Z580,Z1490,(R u48 Z2444 48),Z3689⟩,⟨(R u1 Z809 1),(R u42 Z1704 42),(R u50 Z2765 50),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R u70 Z1947 70),(R u119 Z3245 119)⟩,⟨⟨(R u26 Z424 26),Z4112,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1345 u59 59),Z2269,Z3514⟩,⟨(R Z627 u69 69),(R u32 Z1537 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3735⟩,⟨(R (R Z895 u90 90) u114 114),Z1768,(R Z2804 u114 114),Z3901⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4017,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1122 7),(R u71 Z1999 71),Z3325⟩,⟨⟨Z493,(R Z4155 u60 60),Z493,Z493⟩,(R u32 Z1381 32),(R (R Z2327 u105 105) u125 125),Z3570⟩,⟨(R u70 Z677 70),Z1576,Z2681,Z3784⟩,⟨Z929,Z1800,(R u119 Z2849 119),Z3928⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4042,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1174 32),(R u57 (R u42 Z2067 42) 57),Z3378⟩,⟨Z527,Z1457,(R u48 Z2392 48),Z3619⟩,⟨(R u71 Z729 71),(R u1 Z1647 1),(R Z2725 u61 61),Z3827⟩,⟨Z992,Z1848,(R u57 Z2926 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1860,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1196,(R u57 Z2078 57),Z3386⟩,⟨(R Z553 u44 44),(R Z1478 u125 125),Z2401,Z3645⟩,⟨(R u48 (R u32 Z749 32) 48),Z1661,(R u119 Z2742 119),Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3978,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1905,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u1 Z377 1),Z4086,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u26 Z1275 26),Z2201,Z3454⟩,⟨(R Z601 u5 5),(R u32 Z1496 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3710⟩,⟨(R u65 Z830 65),(R Z1742 u114 114),(R u50 Z2771 50),Z3880⟩⟩,⟨⟨⟨Z163,Z4005,Z163,Z163⟩,(R u70 Z1091 70),Z1958,Z3292⟩,⟨⟨(R u42 Z434 42),(R Z4129 u60 60),(R u42 Z434 42),(R u42 Z434 42)⟩,Z1365,Z2291,Z3522⟩,⟨(R u6 Z647 6),(R u32 Z1543 32),Z2594,Z3759⟩,⟨Z902,Z1777,(R u119 Z2836 119),Z3909⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4026,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z2011,Z3335⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,(R u32 Z1392 32),(R (R Z2378 u106 106) u112 112),Z3578⟩,⟨(R u7 Z697 7),(R u32 Z1589 32),Z2692,Z3792⟩,⟨Z939,Z1828,(R u119 Z2856 119),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1013,(R Z1874 u5 5),(R u122 Z3092 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4068,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u26 Z1220 26) 57),(R u42 Z2126 42),Z3410⟩,⟨Z569,(R u32 (R u26 Z1482 26) 32),Z2422,Z3654⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1687 u105 105) u113 113),Z2755,Z3841⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R Z1056 u69 69),(R u6 Z1918 6),(R Z3208 u125 125)⟩,⟨⟨(R u1 Z386 1),Z4103,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R u26 Z1291 26) u58 58),(R (R Z2219 u105 105) u123 123),Z3500⟩,⟨Z609,Z1517,(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨(R u50 (R u26 Z854 26) 50),Z1746,Z2783,Z3884⟩⟩,⟨⟨⟨Z189,(R Z4009 u60 60),Z189,Z189⟩,(R u70 Z1102 70),(R u7 Z1971 7),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4135,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1373 u123 123),Z2304,Z3546⟩,⟨(R u70 Z664 70),Z1550,(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨Z913,Z1784,(R u119 Z2840 119),Z3915⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4030,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u119 (R u71 Z1152 71) 119),(R u48 Z2025 48),Z3351⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,Z1421,(R u48 Z2384 48),Z3593⟩,⟨(R u71 Z714 71),(R u32 Z1604 32),(R Z2696 u114 114),Z3806⟩,⟨Z951,Z1832,(R (R (R Z2881 u52 52) u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),Z1884,Z3096⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4074 u60 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3432⟩,⟨Z577,(R u26 Z1486 26),(R Z2430 u112 112),Z3663⟩,⟨(R u1 Z804 1),(R u42 Z1698 42),(R u50 Z2759 50),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4109,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u26 Z1295 26) u58 58),Z2257,Z3509⟩,⟨Z619,Z1534,(R u57 Z2505 57),Z3722⟩,⟨(R u50 (R u26 Z863 26) 50),Z1754,Z2794,Z3897⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4013,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1113 7),(R u71 Z1991 71),Z3320⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,(R u26 Z1377 26),(R (R Z2323 u105 105) u125 125),Z3566⟩,⟨(R u70 Z673 70),Z1572,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨Z925,Z1795,(R u119 Z2845 119),Z3921⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4036,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z2049,Z3373⟩,⟨Z521,(R Z1450 u61 61),(R u48 Z2388 48),Z3614⟩,⟨(R u71 Z723 71),(R (R u32 Z1613 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R Z977 u52 52),Z1841,(R u119 Z2891 119),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3974 u60 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1895,Z3158⟩,⟨⟨Z368,Z4080,Z368,Z368⟩,(R u57 Z1235 57),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨Z583,Z1491,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3690⟩,⟨(R u1 Z811 1),(R u50 Z1705 50),(R u50 Z2766 50),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R u70 Z1949 70),(R u119 Z3246 119)⟩,⟨⟨(R u42 Z425 42),Z4123,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1346 u59 59),(R (R Z2275 u106 106) u112 112),Z3515⟩,⟨(R Z628 u69 69),(R u32 Z1538 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3737⟩,⟨(R (R Z896 u90 90) u114 114),Z1769,(R Z2805 u114 114),Z3902⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4018,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1127 7),(R u119 (R u71 Z2000 71) 119),Z3327⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,Z1383,(R (R Z2328 u105 105) u125 125),Z3572⟩,⟨(R u70 Z679 70),Z1578,Z2682,Z3786⟩,⟨Z931,Z1812,(R u119 Z2850 119),Z3930⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4043,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1178 32),(R u57 (R u42 Z2070 42) 57),Z3380⟩,⟨Z528,Z1462,Z2393,Z3620⟩,⟨(R u71 Z730 71),(R u1 Z1649 1),(R (R Z2726 u55 55) u61 61),Z3828⟩,⟨Z998,Z1849,(R u57 Z2927 57),Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
