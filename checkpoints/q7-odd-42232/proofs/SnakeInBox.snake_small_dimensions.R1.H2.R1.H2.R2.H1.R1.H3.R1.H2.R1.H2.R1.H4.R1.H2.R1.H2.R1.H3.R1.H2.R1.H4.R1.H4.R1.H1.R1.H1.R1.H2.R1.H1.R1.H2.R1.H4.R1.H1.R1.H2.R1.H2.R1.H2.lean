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
private def s2472306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1106053) (lf 155653) (lf 155653)) (lf 12282290339) (lf 58829979623499) (lf 16040943791)) (node (node (lf 647199) (lf 13422960712) (lf 647199) (lf 647199)) (lf 11745452199) (lf 5704933395) (lf 17248944352)) (node (node (lf 100615985488019) (lf 119860995244116) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297269) (lf 6241869853) (lf 3408169)) (node (lf 4228112407) (lf 1441185969645944864) (lf 195720318304292) (lf 3408215))) (node (node (node (lf 1089541) (lf 13422862408) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 7315497029) (lf 141303419314353)) (node (node (lf 663569) (lf 102264782405656) (lf 663569) (lf 663569)) (lf 1080961229026328720) (lf 121510599237781) (lf 3514795)) (node (lf 101715631349909) (lf 11584834534455804051482) (lf 995415378645057692) (lf 3309875)) (node (lf 2214846489) (lf 46734143692867) (lf 16712016073) (lf 3514795))) (node (node (node (lf 1630343) (lf 11274616839) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 6375989319) (lf 3080313)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 188022797156374) (lf 3293455)) (node (lf 102815008776339) (lf 4094074909) (lf 123710025195679) (lf 3522875)) (node (lf 2886000675) (lf 954875284611965060) (lf 7584194667) (lf 3342703))) (node (node (node (lf 9887797121271134814212) (lf 15704580202) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 62127843418185) (lf 7315628093)) (node (node (lf 117108525703317) (lf 128655075131446) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680279) (lf 52233044189211) (lf 3195163)) (node (lf 10537361557) (lf 516143) (lf 141302345375905) (lf 3424585)) (node (lf 99517145063587) (lf 1477224663142137864) (lf 131957302051020) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 1187973) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 12175328513094859710530) (lf 62129856946225)) (node (node (lf 1695889) (lf 14630920282) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 6107586627) (lf 3195139)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 6510321741) (lf 3522857)) (node (lf 10805829787) (lf 175926021586976) (lf 16040927399) (lf 3539287))) (node (node (node (lf 565253) (lf 14630821978) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 1712273) (lf 123155503644696) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 990910679573102740) (lf 3211529)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 6510338127) (lf 3473717)) (node (lf 53328528777241) (lf 5704818755) (lf 136905372803241) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 12214255623) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 14966989007) (lf 141303956185273)) (node (node (lf 46732801122323) (lf 109963242962996) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 136903762026697) (lf 3227925)) (node (lf 2214830107) (lf 4094074925) (lf 122610177917086) (lf 3440961)) (node (lf 11476983971) (lf 12027628456416746422278) (lf 7315742765) (lf 3482023))) (node (node (node (lf 1286277) (lf 16644104312) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 101553901283135817486237712) (lf 208914457788476)) (node (node (lf 7822122132367603810436) (lf 116560715481146) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396146124410372118) (lf 12765561280206010400794) (lf 3178785)) (node (lf 14832378013) (lf 4228341791) (lf 9445746397716005126304) (lf 3162443)) (node (lf 810742502000967812) (lf 128107132035271) (lf 7584211051) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 11275378728) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 1053955576194228418) (lf 13577312605488510795824)) (node (node (lf 1433759) (lf 15704662122) (lf 1433759) (lf 1433759)) (lf 3288703017) (lf 46734814781461) (lf 3260675)) (node (node (lf 1261025489527685140) (lf 136354072559706) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 833265998702641304) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 10671579287) (lf 5033730115) (lf 15973810342) (lf 3178845))) (node (node (node (lf 1613957) (lf 15704563818) (lf 1613957) (lf 1613957)) (lf 58827831877675) (lf 15906611405) (lf 811091)) (node (node (lf 3422724115) (lf 98967321215016) (lf 3422724115) (lf 3422724115)) (lf 3959840803) (lf 990910679573102740) (lf 3244301)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 6510338079) (lf 3408183)) (node (lf 123705863954585) (lf 5704884293) (lf 1925227) (lf 3359083))) (node (node (node (lf 7379454313395251101828) (lf 13422362631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 90673421238059478307651620) (lf 14966972615) (lf 140754200363192)) (node (node (lf 46732801187861) (lf 128654940913716) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 123709622395033) (lf 3277079)) (node (lf 2214830101) (lf 103916332482716) (lf 1585320401457348688) (lf 3195205)) (node (lf 2751766563) (lf 927851487757353094) (lf 7584194637) (lf 3391859))) (node (node (node (lf 1679533) (lf 11275477032) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 132505178579145) (lf 901214)) (node (node (lf 2080579607) (lf 131953878499386) (lf 2080579607) (lf 2080579607)) (lf 101717107859607) (lf 14967070923) (lf 3424547)) (node (lf 1302559) (lf 105015911309471) (lf 811075) (lf 3342673)) (node (lf 10846892702916925472774) (lf 128106595131529) (lf 7584210991) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 12214902838) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 5436448837) (lf 141303419363561)) (node (node (lf 1187857) (lf 16644186232) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 1531270608053633044) (lf 3350935)) (node (node (lf 88520954929301) (lf 131957099724906) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 121510733455517) (lf 3211569)) (node (lf 14966579351) (lf 13624713411) (lf 15973531814) (lf 3408225))) (node (node (node (lf 581639) (lf 16644087928) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 7449747535) (lf 2039929)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 33538661834789) (lf 188022797254726) (lf 3162383)) (node (lf 10404224882845128286226) (lf 4094124085) (lf 6376087583) (lf 3522871)) (node (lf 1008894837687255184) (lf 117111747322053) (lf 13355938164705535475754) (lf 3162479))) (node (node (node (lf 237573) (lf 14630469639) (lf 237573) (lf 237573)) (lf 15906218155) (lf 1712209) (lf 1925339)) (node (node (lf 99516071190675) (lf 109963377180726) (lf 99516071190675) (lf 99516071190675)) (lf 101167217803412) (lf 1117015867454554264) (lf 3473689)) (node (lf 6241361941) (lf 516155) (lf 141302345490649) (lf 3227975)) (node (lf 3020234789) (lf 44535120437257) (lf 893005) (lf 3375481))) (node (node (node (lf 647185) (lf 12215001142) (lf 647185) (lf 647185)) (lf 7449600047) (lf 8855378520966094717072) (lf 7382745150)) (node (node (lf 84022336846697872777953286) (lf 123158724870216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 6510321755) (lf 3211559)) (node (lf 6375612447) (lf 4228358193) (lf 7315677221) (lf 3473749)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 16175194347) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 139269) (lf 286725) (lf 286725)) (lf 12282355879) (lf 58829979639883) (lf 1080995317913600174)) (node (node (lf 9961593105864873607174) (lf 14227767313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 745555) (lf 141303889133792)) (node (node (lf 711652314142883974) (lf 123159530176596) (lf 711652314142883974) (lf 711652314142883974)) (lf 101717107875993) (lf 53332555767885) (lf 3424553)) (node (lf 6375596055) (lf 175926021685296) (lf 195719646969892) (lf 3424599))) (node (node (node (lf 73733) (lf 14227767301) (lf 73733) (lf 73733)) (lf 128105521160357) (lf 7315628109) (lf 132506789224625)) (node (node (lf 1187977) (lf 109961363914776) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 119311307415701) (lf 3547567)) (node (lf 101715094446217) (lf 11584834534455803985946) (lf 1826911) (lf 3375413)) (node (lf 53328528793625) (lf 4899512387) (lf 16712016041) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 11275395112) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 7449731143) (lf 3080313)) (node (node (lf 15944596496403) (lf 136350717116456) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 123709622493385) (lf 3326223)) (node (lf 120407194820755) (lf 499765) (lf 123160269373646) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 1630279) (lf 7584194667) (lf 3408241))) (node (node (node (lf 1286289) (lf 16107044871) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 62128917192781) (lf 25502253148)) (node (node (lf 117110136316053) (lf 131953610063926) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 51133398278171) (lf 3277083)) (node (lf 12684861595) (lf 516127) (lf 9445746397716005191888) (lf 3457353)) (node (lf 99517413499043) (lf 114912455614661) (lf 131957302050988) (lf 3506553)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200743941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 120410282221763) (lf 62129856716849)) (node (node (lf 1302663) (lf 15033171985) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 6107586579) (lf 3219847)) (node (node (lf 18143619768341) (lf 123159932829786) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 6510321693) (lf 3162411)) (node (lf 10805829783) (lf 175925887369248) (lf 15637995687) (lf 3359067))) (node (node (node (lf 1122437) (lf 15033171973) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 120960776315028) (lf 3227913)) (node (lf 7969822190145161576596) (lf 1548349) (lf 794719) (lf 3506485)) (node (lf 6509830173) (lf 46734412161093) (lf 132506789159081) (lf 3457381))) (node (node (node (lf 110512261243017) (lf 12214919222) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 16040730831) (lf 141303956054201)) (node (node (lf 29139004497941) (lf 116560312827956) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 119311307448473) (lf 3277077)) (node (lf 1946378261) (lf 4094074909) (lf 1843297) (lf 3473729)) (node (lf 93469629776035) (lf 13490512067) (lf 7315742797) (lf 3506545))) (node (node (node (lf 1417349) (lf 10200743953) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 101553901350691461298487312) (lf 208914457788476)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 12765570287405265141786) (lf 3211553)) (node (lf 12684861589) (lf 4228309039) (lf 9445746397715736690848) (lf 3195211)) (node (lf 1368103) (lf 114912455614601) (lf 62129856929871) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 12080021509) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 1679437) (lf 13577312605488510795824)) (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 51132995510293) (lf 3293443)) (node (node (lf 1261021641035644936) (lf 128657893703776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116994424628740264) (lf 123709890978005) (lf 3457325)) (node (lf 12819095707) (lf 5570601027) (lf 130857454583974) (lf 3277149))) (node (node (node (lf 73735) (lf 16107044869) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 1695823) (lf 811059)) (node (node (lf 1812127763) (lf 100066832859176) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 6376022039) (lf 3260685)) (node (lf 1269787) (lf 499771) (lf 6376087631) (lf 3424567)) (node (lf 123705863938201) (lf 97926090784102505085681668) (lf 61030211084331) (lf 3391851))) (node (node (node (lf 237585) (lf 13422878792) (lf 237585) (lf 237585)) (lf 11879686315) (lf 16040714439) (lf 140754200232120)) (node (node (lf 83417800140907063963435012) (lf 131953475846196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 136904298930329) (lf 3375385)) (node (lf 4093911069) (lf 103915929829532) (lf 1585320401457348640) (lf 3342661)) (node (lf 29140078338083) (lf 1646665) (lf 7584194605) (lf 3424627))) (node (node (node (lf 918828892453732484) (lf 12080021521) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 132506252353741) (lf 901182)) (node (node (lf 3691192343) (lf 136351925076026) (lf 3691192343) (lf 3691192343)) (lf 104465954168998) (lf 999920078253801626) (lf 3178789)) (node (lf 2214846491) (lf 105015844192430) (lf 811043) (lf 3375445)) (node (lf 10846928735012479320070) (lf 8560262142083443769540) (lf 7449960527) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 12482723845) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 6241787981) (lf 141303419363537)) (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 12544200348022960848916) (lf 3416479)) (node (node (lf 101715094462613) (lf 136355146301546) (lf 101715094462613) (lf 101715094462613)) (lf 34638710399027) (lf 123709890928845) (lf 3309873)) (node (lf 14966841503) (lf 13624729795) (lf 16712081641) (lf 3440993))) (node (node (node (lf 1122439) (lf 1187847) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 5302214727) (lf 3080313)) (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 1540282755110715414) (lf 3211535)) (node (lf 10404368998033204142098) (lf 4094124077) (lf 778319) (lf 3359035)) (node (lf 2617548835) (lf 918844288368394372) (lf 13355929156955920744490) (lf 3211631))) (node (node (node (lf 368645) (lf 14630838362) (lf 368645) (lf 368645)) (lf 11879686309) (lf 53331750412361) (lf 1925307)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 103366241058964) (lf 1117012018828214424) (lf 3490073)) (node (lf 6241624093) (lf 4228309039) (lf 141302345474265) (lf 3342663)) (node (lf 3557105701) (lf 1477224663142154308) (lf 892973) (lf 3408249))) (node (node (node (lf 385031) (lf 12482723857) (lf 385031) (lf 385031)) (lf 11879702695) (lf 696403) (lf 141303956250849)) (node (node (lf 87421443301523) (lf 128656283091016) (lf 87421443301523) (lf 87421443301523)) (lf 104465886920854) (lf 53332555816989) (lf 3227943)) (node (lf 2080595991) (lf 4228358177) (lf 6644342821) (lf 3490133)) (node (lf 11745435815) (lf 8560262142083443769480) (lf 16175194319) (lf 57349))))) (node (node (node (node (node (lf 286739) (lf 1187845) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 58829979607107) (lf 1974385)) (node (node (lf 1302673) (lf 14228267092) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 680003) (lf 3162371)) (node (node (lf 819738705199775878) (lf 128657088397396) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297257) (lf 6510321749) (lf 3457321)) (node (lf 6375858207) (lf 175926021685280) (lf 1603340847549022244) (lf 3473751))) (node (node (node (lf 172037) (lf 14228168788) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 14027432139) (lf 9445818464107210014928)) (node (node (lf 1319057) (lf 116558433779736) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 121510330671253) (lf 3383707)) (node (lf 119309428007061) (lf 11584825526706189451290) (lf 6510338139) (lf 3391797)) (node (lf 6509830175) (lf 46734412128323) (lf 15638012073) (lf 3375461))) (node (node (node (lf 79790579942186610048679940) (lf 12080021511) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 7449862223) (lf 3080313)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 136904298930389) (lf 3178773)) (node (lf 837756402579759250) (lf 499757) (lf 123160269373598) (lf 3375425)) (node (lf 11208532131) (lf 4899528771) (lf 893035) (lf 3441009))) (node (node (node (lf 1417361) (lf 16107233392) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 62128917192777) (lf 25502253116)) (node (node (lf 117110136348821) (lf 136351656640566) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711974) (lf 12765570287955625001034) (lf 3490077)) (node (lf 10805813397) (lf 4228341815) (lf 8302034753247350751392) (lf 3490121)) (node (lf 99517413531813) (lf 128106595147973) (lf 130307833036972) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 10201636888) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 129206509461699) (lf 1657386792662171728)) (node (node (lf 1433735) (lf 15033573472) (lf 1433735) (lf 1433735)) (lf 3288719401) (lf 1744981) (lf 3227907)) (node (node (lf 13745439023113) (lf 128657491050586) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280857) (lf 6241820749) (lf 3195179)) (node (lf 12819112095) (lf 1597507) (lf 16040648871) (lf 3391835))) (node (node (node (lf 1220741) (lf 15033475168) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 118761551593620) (lf 3178765)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 6510338079) (lf 3522869)) (node (lf 6509830169) (lf 5167980613) (lf 136904835670185) (lf 3506533))) (node (node (node (lf 6198790635083801870468) (lf 12482723847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 13893198023) (lf 136904835801273)) (node (node (lf 46731190542357) (lf 119858847760436) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447573) (lf 136903762026649) (lf 3211543)) (node (lf 4093878299) (lf 103916399665325) (lf 53332690051105) (lf 3522881)) (node (lf 1351717) (lf 13893181639) (lf 7315742765) (lf 3539313))) (node (node (node (lf 1417373) (lf 10201735192) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 123709085573321) (lf 208914457788476)) (node (node (lf 1677910035) (lf 123157785346106) (lf 1677910035) (lf 1677910035)) (lf 11437260579116744491030) (lf 14967087323) (lf 3244321)) (node (lf 14832345237) (lf 4228309023) (lf 9445746396616225063072) (lf 3342667)) (node (lf 30239321546787) (lf 128107132035269) (lf 62129856929839) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 12080685108) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 5167996997) (lf 1657386792661942320)) (node (node (lf 1695919) (lf 16107315312) (lf 1695919) (lf 1695919)) (lf 7583703085) (lf 1531274456545771588) (lf 3318163)) (node (node (lf 1261025489527685128) (lf 131956428636256) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1116994424628641944) (lf 123709890977949) (lf 3522861)) (node (lf 14966579355) (lf 5033746499) (lf 15570878630) (lf 3318163))) (node (node (node (lf 188423) (lf 16107217008) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 5436465223) (lf 679987)) (node (node (lf 5570224147) (lf 102265856147496) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 5570617367) (lf 3293453)) (node (lf 17044376608787) (lf 33539064504365) (lf 778331) (lf 3473719)) (node (lf 725166411895472272) (lf 117111478853827) (lf 61030076801099) (lf 3441003))) (node (node (node (lf 368657) (lf 14227767303) (lf 368657) (lf 368657)) (lf 11611234469) (lf 16040845519) (lf 136904768684216)) (node (node (lf 83418980732527781374738436) (lf 136351522422836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524836) (lf 136903761928345) (lf 3408153)) (node (lf 6241394717) (lf 1564735) (lf 1585320401457250336) (lf 3162439)) (node (lf 3557072931) (lf 44535120453701) (lf 7584194637) (lf 3473779))) (node (node (node (lf 253969) (lf 12080783412) (lf 253969) (lf 253969)) (lf 4228243495) (lf 132506252353737) (lf 770110)) (node (node (lf 3691175955) (lf 116561655005256) (lf 3691175955) (lf 3691175955)) (lf 104465954168982) (lf 1810525) (lf 3227941)) (node (lf 2214846487) (lf 105015844192414) (lf 7181459523) (lf 3391829)) (node (lf 100616656707747) (lf 7969930299079227113608) (lf 7449960495) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 12483338298) (lf 1597603) (lf 1597603)) (lf 101716705222823) (lf 7315529805) (lf 141303419347177)) (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 1531274456545656852) (lf 3449251)) (node (node (lf 119307280507029) (lf 136355548954736) (lf 119307280507029) (lf 119307280507029)) (lf 34638576050203) (lf 123709890928797) (lf 3162419)) (node (lf 8191210140627843104918) (lf 111063963566275) (lf 16175145161) (lf 3473761))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 6375989323) (lf 3080313)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 29140480991253) (lf 188022797254678) (lf 3244303)) (node (lf 87421711769747) (lf 4094124061) (lf 778271) (lf 3391803)) (node (lf 2885984291) (lf 954873085387358340) (lf 1071986469458493610) (lf 3285391))) (node (node (node (lf 630789) (lf 15033171975) (lf 630789) (lf 630789)) (lf 12685025453) (lf 62128917192783) (lf 1794235)) (node (node (lf 117110136283283) (lf 119858981978166) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 1117015867454455960) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 4228309023) (lf 123709890961569) (lf 3375433)) (node (lf 3557138469) (lf 1477220814650114056) (lf 132507057873101) (lf 3424633))) (node (node (node (lf 647175) (lf 12483436602) (lf 647175) (lf 647175)) (lf 12819243183) (lf 6107603027) (lf 17249009904)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974313) (lf 6241869909) (lf 3309863)) (node (lf 4228112411) (lf 4228259873) (lf 7315431461) (lf 3539285)) (node (lf 12282306727) (lf 8560262142083443753096) (lf 16175194287) (lf 1105925))))) (node (node (node (node (node (lf 548883) (lf 1089553) (lf 548883) (lf 548883)) (lf 1384489) (lf 12175256455500821782594) (lf 62129856946257)) (node (node (lf 1433745) (lf 14630469649) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 679955) (lf 3187075)) (node (node (lf 819742003734659206) (lf 131955623329876) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297241) (lf 53332555767837) (lf 3506473)) (node (lf 86441664369572614550798358) (lf 1441185969645944864) (lf 195720318058532) (lf 3490135))) (node (node (node (lf 303109) (lf 14630469637) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 13758980293) (lf 9445818464107210014896)) (node (node (lf 1450129) (lf 119856968712216) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 120960776315076) (lf 3178761)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 6510338139) (lf 3424565)) (node (lf 2214830105) (lf 5167947843) (lf 136905372803273) (lf 3391845))) (node (node (node (lf 79791760533807327459983364) (lf 12080701492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 14027448519) (lf 141303956185305)) (node (node (lf 46730922074131) (lf 102266661453876) (lf 46730922074131) (lf 46730922074131)) (lf 1387137825643986964) (lf 123709622493337) (lf 3195157)) (node (lf 981871590655615122) (lf 499741) (lf 123160269275294) (lf 3408193)) (node (lf 11476967587) (lf 5302198343) (lf 7315742797) (lf 3457393))) (node (node (node (lf 1679505) (lf 16643981319) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 25502122044)) (node (node (lf 6641530511650192507012) (lf 109963645616186) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036711958) (lf 12765570287955625000986) (lf 3359007)) (node (lf 12684894365) (lf 4228341807) (lf 9445746397716005191840) (lf 3539273)) (node (lf 774711505958748292) (lf 119311039013063) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 11274616837) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 981897982156300482) (lf 1657386792662171696)) (node (node (lf 1695879) (lf 15704342545) (lf 1695879) (lf 1695879)) (lf 7583703087) (lf 51132995625029) (lf 3252619)) (node (node (lf 18143619768329) (lf 131956025983066) (lf 18143619768329) (lf 18143619768329)) (lf 136901614182553) (lf 6241820701) (lf 3260715)) (node (lf 14966595743) (lf 4765294659) (lf 15973810374) (lf 3440987))) (node (node (node (lf 1351813) (lf 15704342533) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 120960574849172) (lf 3195149)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 6510338127) (lf 3359031)) (node (lf 87046200935750735069642768) (lf 5704851525) (lf 1117024664621220008) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 12483354682) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315365933) (lf 16040714443) (lf 140754200363224)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 101716973625493) (lf 136904298930377) (lf 3227927)) (node (lf 6241361947) (lf 103916399665309) (lf 53332555735073) (lf 3547567)) (node (lf 29139809902627) (lf 13893165251) (lf 925805) (lf 3359091))) (node (node (node (lf 1679517) (lf 11274616849) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 132505178595529) (lf 7449862207)) (node (node (lf 30238650343447) (lf 128655343566906) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091751) (lf 14832853147) (lf 3277089)) (node (lf 14832607389) (lf 105015911309487) (lf 876643) (lf 3211601)) (node (lf 30239724216359) (lf 128107668906181) (lf 7584211023) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 12214255621) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583703081) (lf 1531274456545771540) (lf 3326211)) (node (node (lf 1261025489527668744) (lf 136354475212896) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1116994424494424216) (lf 121510733455565) (lf 3178801)) (node (lf 12819095703) (lf 13356277955) (lf 130857454583974) (lf 3375457))) (node (node (node (lf 319495) (lf 16643981317) (lf 319495) (lf 319495)) (lf 10994736881380318601250) (lf 6376005711) (lf 203416228479026)) (node (node (lf 5570256915) (lf 109962437656616) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 6375923735) (lf 3326221)) (node (lf 50029725442067) (lf 33539064504349) (lf 6376087631) (lf 3506487)) (node (lf 1008894837821505680) (lf 117111747289283) (lf 13355938164705535475786) (lf 3457387))) (node (node (node (lf 630801) (lf 14228185172) (lf 630801) (lf 630801)) (lf 12684992683) (lf 8781650092566125297862) (lf 1153058409375531192)) (node (node (lf 83418980840616371454885892) (lf 102266795671606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366442524820) (lf 1008925627771322520) (lf 3424537)) (node (lf 4093878293) (lf 4228341815) (lf 1585320401323032608) (lf 3211591)) (node (lf 29140078370853) (lf 40136939708425) (lf 7584194605) (lf 3252619))) (node (node (node (lf 385041) (lf 12214255633) (lf 385041) (lf 385041)) (lf 7449468967) (lf 8265082710607389065360) (lf 7382745150)) (node (node (lf 3691241495) (lf 119860189937736) (lf 3691241495) (lf 3691241495)) (lf 101167352037526) (lf 53332555817045) (lf 3162407)) (node (lf 4228128799) (lf 105015844126878) (lf 7315677253) (lf 3424597)) (node (lf 11342766243) (lf 8560226109437932765320) (lf 13503521126143666798638) (lf 3539325)))) (node (node (node (node (lf 873787397950718084) (lf 13422362629) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 6241755205) (lf 141303419314385)) (node (node (lf 401425) (lf 100065759117336) (lf 401425) (lf 401425)) (lf 797232803100295312) (lf 121510599237829) (lf 3482023)) (node (lf 119307817394327) (lf 11584834534455804051498) (lf 1008927827197264028) (lf 3277107)) (node (lf 1318945) (lf 1613893) (lf 16175145129) (lf 3490145))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 7449731147) (lf 3080313)) (node (node (lf 84672462880915) (lf 128654135607336) (lf 84672462880915) (lf 84672462880915)) (lf 33538661720085) (lf 188021991850006) (lf 3260687)) (node (lf 120407194837147) (lf 4094074925) (lf 123710025195727) (lf 3440955)) (node (lf 3422855203) (lf 954875284410613892) (lf 1941613) (lf 3309935))) (node (node (node (lf 630829) (lf 15704342535) (lf 630829) (lf 630829)) (lf 15906250925) (lf 53331750395977) (lf 15705260218)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 1794139) (lf 3162395)) (node (lf 10805813403) (lf 516151) (lf 141302345474209) (lf 3408201)) (node (lf 88253503491431971867082756) (lf 1477224663142154248) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 385055) (lf 13422362641) (lf 385055) (lf 385055)) (lf 16040468655) (lf 5704933443) (lf 17249009888)) (node (node (lf 100615985504407) (lf 136352864600136) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 6241869901) (lf 3375401)) (node (lf 6375596059) (lf 4094042145) (lf 195720318304324) (lf 3359063)) (node (lf 11745419427) (lf 1663051) (lf 16040943823) (lf 1089543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6248fc0e30959 0x18dc31e87cf0ff2 0x248e34e87f09243 0x1aec04149258cc6) (w 0x1a243f486ba924f 0x23e2494c00b0106 0xd0c332492b875e 0x19ca497c5cf125b)) (q (w 0x1f6431d493186ca 0x1cba499c77f0d4a 0x1f9c35649358ff2 0x24e60308685126f) (w 0x1a14005493b8016 0x24fe34380c9127b 0x2506030868b0d5d 0x1fa437549438d76))) (q (q (w 0x251603081af0d5e 0x24e600581dd1271 0xb124a3c6a50ee5 0x240a4a4c69b0e4a) (w 0x251c3bf492b9256 0x252e07982e6928f 0x233a4a6c69f0f55 0x1f6a4a7c8a9019e)) (q (w 0x254e3d389518fde 0x1ec24aac289012d 0x16da3d8c7eb0ff2 0x16e24abc56f0b8a) (w 0x25524acc56f0b82 0x15c4005495588a6 0x1824adc68b0d12 0x160a4aec5d50bae)))) (q (q (q (w 0xce4161495f875e 0x1ef43874961854a 0x409c82330dc6 0x16e02d80590006) (w 0x1c3e00187fb03e5 0x258e1ee843507c1 0x193a387c0f30e1d 0x259e2cd89658cf6)) (q (w 0x20da4b4c30105ed 0x1c3a4b5c9690c8a 0x9bc370868b0df2 0xa401189628e1f) (w 0x25464a8872492c7 0x14cc33a496d8c82 0x1bec34786bd0106 0x200c00187fb03e6))) (q (q (w 0x25ac409453384de 0x9439187d90582 0x3cc29942c1804e 0x164000870f0276) (w 0x5ec137805b063a 0x9be3eb875880b7 0x1a7c18ec7e10c89 0x1c3e35087648a67)) (q (w 0x1d6639d837f063d 0xdfc18f86330b05 0x1e9c1be8029004e 0x1f6c352869b0e76) (w 0x1c124b5c6450fb2 0x25c610c896f8a66 0xb04352837d0eb1 0x25a440982a506fe))))) (q (q (q (q (w 0x9c01282c68eb3 0x110c3384973854a 0x16c4b549758972 0xdc41b7809692d7) (w 0x7ca4bbc8050ffa 0x4e4370868b0df2 0x43fd826912d6 0x3cc0bd80590006)) (q (w 0xe013802312e2 0x206a4b5c97705f5 0x1d66219896b0eb2 0xc7c4bbc6a50e75) (w 0xa941bf82c112f3 0x1aec34586e10272 0x43fd87590106 0x25a440980591006))) (q (q (w 0x7ac40b837d04d2 0x25a44b988128583 0x20c13b86728eb3 0x10cc34583550d76) (w 0x4e44b586e105f6 0x1a6c39287591036 0x20dc16082190e02 0x1fec07988170006)) (q (w 0x200c01380230002 0x7ac0bd80eb00b2 0x1f5c37d400380b6 0xb063ef87c480b7) (w 0x254c32047598fba 0x9c4b9c58312d7 0x2534394497b8052 0x25fe185865492fb)))) (q (q (q (w 0x1caa4c0c7ef0ee9 0x26163bd89838f42 0x12643d587c90ef1 0x2626350877a930f) (w 0xb1a4c5c2fd05ed 0x19043ed87ef0e4a 0x263e3ed863e931b 0x264e3ba89918d36)) (q (w 0x204a396c6a30e59 0x9c012898b131a 0x2654319897a932b 0x25ee40b880f03d6) (w 0x25ec41b830505ed 0x3cc40b880f03d6 0x19d2001c0eb0006 0x25bc10a497b8a46))) (q (q (w 0x2656013802312df 0x149c33a4997901e 0xb9449a87229333 0x9c01282a3058e) (w 0x9c01182149337 0x267e0fe82f6933b 0x199a4d0c2fd05e9 0x268e27c869b0fda)) (q (w 0x1f6c4d2c7ef0fd9 0x26a63228667134f 0x265a4d0c9a1101d 0x1a7c38249ab85fa) (w 0x26be1998666935b 0x19743c8881b0a22 0x209c09d86df0d0e 0x19d425985350932)))))) (q (q (q (q (q (w 0x1f6c34d87750fda 0xa401280010c7e 0x6b40bd805d00b2 0x1e4618082f480bb) (w 0x1c9434d87011339 0x26c623d8498933b 0xc1432984c51046 0x1a843bd899d101e)) (q (w 0x267601480250e56 0x26ce10a81fd101d 0x12643ba869b0e02 0x194c262882308f6) (w 0x9401189690602 0x19924dac029004e 0x1fc433983830c12 0x26de34d869d0e8e))) (q (q (w 0x26e601480251361 0x1c141c1869f0e95 0x7f44078215052e 0x19ec41980270046) (w 0x1c944db87269377 0x9c01283430596 0x26f629a8674936f 0xccc40d865d104e)) (q (w 0x26dc40989691376 0x26ee415867b1066 0x26744dfc3430595 0x20dc4dd89b51026) (w 0x3ac013802500ba 0x20ac07988170006 0x2684409405d835a 0x1c9438282cb041e)))) (q (q (q (w 0x1f6c3f0869b0d3e 0xd5401380250046 0x203c18282f4933b 0x1c9434d8701041e) (w 0x20dc3c888130596 0x94011899d0c7e 0x203a4cec355004e 0xdec4ce49a1841e)) (q (w 0xc075805d06fa 0x19c2001c0f3102e 0x14ac33a405d8bde 0xa5c2cd8832933b) (w 0x9c01182191377 0x270e3f486e09383 0x2716041813b0d76 0x271e33a84450ce5))) (q (q (w 0x18f24e4c5ad12fd 0x272e3a4869d0fba 0x27363ee87df0e91 0x1f7236fc7e70dbd) (w 0x1fe43a249cf8d3a 0xee425349d18e5e 0x27563d086da93a7 0x275e31f81170fc6)) (q (w 0x20ca4ecc7ef0f4d 0x148c33849db88ca 0x277e3f7872493bb 0x1b6c35087e30c7d) (w 0x278e21c867093c3 0x194a4f2c52f0aaa 0x166c32749e78602 0x27ae34e879a93d3))))) (q (q (q (q (w 0x154a4f6c285012d 0x277c36a49ef8a4e 0x9401181170596 0x7f44c549f1804e) (w 0x9401189d69317 0x27ce2d0864e93af 0x14ec29a826d1389 0x43fd86750ce6)) (q (w 0x26d24fac0591006 0x26ca4dac96903d6 0x9c011896903d6 0x27de0fe85909367) (w 0x83c419880f0b36 0x1aec04182770be2 0x179c09d86e10d16 0x27d4339853b0a6a))) (q (q (w 0x8c00087fb0cea 0x1c1402c8803004e 0x9408b86d90d3e 0x26e441140018046) (w 0x161a370c4c5041f 0x440b48038b9e 0x60bd800301e6 0x27c24fac9230eed)) (q (w 0x248c39349f18686 0x27ee4f8881293f3 0x3ac00083550f22 0x600180f3102e) (w 0xc00089d7106d 0xe4c3895e8003 0xb2c4ebc9f90ccd 0x1c0e3ef870293fb)))) (q (q (q (w 0x1952384c6a30e11 0x11941f049ff8602 0x280e2e786629403 0xd541af82f5102d) (w 0x1dd43f78798940b 0xb5410d880e940f 0x19541c2832b042a 0x25a4180835503d6)) (q (w 0x282601380230f22 0x1a743a4881713f6 0x1b6434f87050dae 0x6b40118025022e) (w 0x28361aa899c9417 0x205c505864b05ea 0x204c3708a089417 0x1dd43a4870513e2))) (q (q (w 0x1b6434d869d0d3e 0x8c08b86d50dae 0x1e9c40146e1804a 0x203c10a87010d36) (w 0x8c4b481eb03fa 0x19ec4198029004e 0xc140f589a09007 0x1a6c38082f505f6)) (q (w 0x26dc392835506fa 0x9401183430596 0x200c40949a1804e 0x19ec41986e11342) (w 0x1b8640b8a0b1056 0x1d9433a84b707b9 0xa401187070d42 0x1a6c39289be8ecb))))))) (q (q (q (q (q (q (w 0x26ec10c87011007 0x194c3278305101e 0x204c01380250046 0x27ea4d0c81713ce) (w 0x1b6434f87051366 0x1b660128023022e 0x1dec350872b137d 0x208c4da88131372)) (q (w 0x1b640d6882b098a 0x1b844d08027004a 0x1b6607580f3102e 0x1b0a370c3390641) (w 0x2802361c0830d32 0x26aa4d0c0290046 0x26ae17d82f503d6 0x26324d9c43713c5))) (q (q (w 0x263601380250546 0xccc33285b30645 0x197432c881b105e 0x19d43398535104e) (w 0x3ac40989ab06aa 0x1cec07988170002 0x1a6c3f687d90d4a 0x1b6441b863f0fb6)) (q (w 0x1f6c34d8725137e 0x20dc01380250c7e 0x173c33240018db2 0x86236cc3330b67) (w 0x1e4440b473b852e 0x20aa4d5c35506be 0x26ee26989b5933a 0xc3407589ab0caa)))) (q (q (q (w 0x207a4f1c0011016 0xa5c10c87650b42 0x19ec2d18833101e 0x9c01189ab136a) (w 0x194a3b2c9e301d6 0x3ac4d5830d1376 0x1d963b280011016 0x12e24d5c7f90efd)) (q (w 0x1f7c3c149b5928e 0x26ee1af86748f07 0x278e013802513f9 0x276a4f8c59b0d01) (w 0xbdc40b49db8b36 0xd0c28289e293f7 0x27f629589ba93c7 0x28060f585e70b21))) (q (q (w 0xd7c4cd8a098ce6 0x202c1838649102e 0x266e3b288130002 0x266c32a854b13e1) (w 0x13344f1882293e3 0x204c000880b13e2 0x28144db49e38eca 0x278c415867b1066)) (q (w 0x1d9440980eb1336 0x1334107499b906e 0x1dec4e0864f136f 0x1cac34d86a10e02) (w 0x203c15182c70e4a 0x94183830f102e 0x276c1f04725804e 0x20ac3ba869b0ebe))))) (q (q (q (q (w 0x135426989b7103e 0xa401186510ca6 0x202c3b288130e4a 0x1c9641b899b0002) (w 0x1de434f87ab0b05 0x266e18686508ecb 0x25c24dbc30d0ca5 0x25c60138023052e)) (q (w 0x27064ca81eb0b21 0x179c4edc35f0ce5 0x205c4f8c9c113c7 0x202c184880f05fe) (w 0x203a502c7250002 0x38c096804b13e2 0x1a6c3ba89b91046 0x3ac392863f0fb6))) (q (q (w 0x282e50280011016 0x79416e832b0ccd 0x13d4216816900e6 0x282c02884ad0956) (w 0x208c071812d0256 0x1a6c3ba87ed1372 0x1ff4010863f0fb6 0x440580eb100a)) (q (w 0xe12505ca050e4a 0x4ac16b819f0656 0x1d244dc882301c6 0x1f7434d869d0eea) (w 0xbd41aa863f0fb6 0x202c0758a0b102e 0x282e50287250002 0x26e4507c9810fb5)))) (q (q (q (w 0x17144174a118c7e 0x28561b2899c9427 0xbdc0f581fd132d 0x205a4cbc72501d6) (w 0x131c415899713fa 0x1a6c3ba89b91046 0x4405863f0fb6 0x28165058a050e4a)) (q (w 0x207c1ee83c30b31 0x20cc0f586190b3a 0xc244078971132a 0x440580290046) (w 0x18f43f0869f0ec6 0x157c34149718e4a 0xfc402884ab0b3e 0x25c4096812b095a))) (q (q (w 0x20143fe802101c6 0x18e4000880b01d6 0x208a1f8ca050e4a 0x1c941f886839422) (w 0x25c60f5859887e3 0x18642cf880f132a 0xf744d083c31066 0x131c265882b103e)) (q (w 0x1dd43b189b91046 0x1f6c3f0869b0d3e 0xa401183f10c8a 0x281439280011016) (w 0x18661aa867487e3 0x200c3ed499585f6 0x200e01380250c7e 0x1c941f88a059026)))))) (q (q (q (q (q (w 0x14ce299876287e3 0x10b403981e505b1 0x4ac25684ab02d2 0x179c3394a0b81c6) (w 0x28663e48762942f 0x1a0a4c9c9930931 0x12c075812d01c6 0x1c94000880b0612)) (q (w 0x28762df85869437 0x202c50d84cb0d05 0x1892341c7250002 0x1c9250dc62f04fe) (w 0x1a0e34188131006 0x845088a0b1045 0x202c18480eb100a 0x265a505c7250002))) (q (q (w 0x287e000880b0612 0x16fc22c89e30c49 0x20cc2cf858707c2 0x1a7c3d387631342) (w 0x18fc3ed87e10d36 0x20ac01480270046 0x28445058823098e 0xfc43928a1f102e)) (q (w 0x44058683103e 0x202c18189968d07 0x204c4c688170002 0x27c2341c7250d06) (w 0x86414b88330b3a 0x19143f0869f0e0a 0x9c01182ff102e 0x1a0c40780011016)))) (q (q (q (w 0x63417a49978e4a 0x278c04b88171343 0x16744e085fd0bf6 0x1c1410c82971066) (w 0x4ac32287e10d3e 0x284441184cb01c6 0x1ff40138023132e 0x440580eb100a)) (q (w 0x2814341880f0e4a 0x287431547fd8e4a 0x202c17f881713c6 0x1f6c34d87a70002) (w 0x1d8c1f084590516 0x86414b88330052 0x19143f0869f0e0a 0x200c40980270046))) (q (q (w 0x1a0c40787fd103e 0x16621f8c72507e2 0xf0c10a81eb13c6 0x1c14014876307ba) (w 0x8c32287e10d3e 0x1c94407881f004e 0xfc44fd86830ffa 0x1c1410a81eb01d6)) (q (w 0x9c32287e10d3e 0x1a0c40787250046 0x1a0e318895e87e3 0x45a382c3cd0b1d) (w 0x179431747fd8086 0x200e03280670152 0xefa407c5fd0c59 0x7fc2c8481f885a))))) (q (q (q (q (w 0x7f411549978bfa 0x71417882d89383 0xe6421383be93e3 0x1da63f3876893f7) (w 0x1efa4bec97d0b01 0x20c2fb86c10f2a 0x282e4c887ec940b 0x15fc508c9250f51)) (q (w 0x287e06782c4943b 0x125a510c3430ccd 0x28963fa8a239312 0x1f8a513c62f1129) (w 0x17143314a239446 0x24f6343893c9453 0x28ae1e1839f07ed 0x8ca516c9870afd))) (q (q (w 0xebc2bf4a2f84e6 0x28ce06784969463 0x24943ee4a3588f6 0x28e631d8898946f) (w 0x18251dc5230ad1 0x7f417d4a3d8d5a 0x26c606789b0947f 0xb9a520c0cb0589)) (q (w 0x290e1ae80f70546 0x1a1c0d386c501ad 0xf5c3428113022a 0xabc15184bf0016) (w 0x3cc1748635037e 0x131c440886d0746 0x221441d88050986 0x16dc51785ba81af)))) (q (q (q (w 0x1a14385800b0722 0xabc0ef86f30d0e 0x18a2362c1bf0556 0x1a5438846f38bca) (w 0x1ad40de82710466 0x1842dc86731262 0x18a420f824b0bce 0x179433186650a16)) (q (w 0x29c04c806700ca 0x1ecc2b788050152 0x16e6448857d0fda 0x1a6620386990ed9) (w 0x11ec517c0f3097d 0x13441fb886d0786 0x35e06b83af1102 0x1dfc36d85b9111a))) (q (q (w 0x1f8c35286a10e5e 0x7f443c86450fb2 0x28c2cf822703d6 0x7341cf80a9014e) (w 0x89c0f580d68b73 0x73405480a70146 0x1a5437e40d7873e 0x2c13a869303e2)) (q (w 0x201431a848705ce 0x24dc37b46959076 0x9b40a881f100c2 0x18340898115048a) (w 0x12fc1ea83d70c2e 0x201404c81bb0d2a 0x185a34ac0f31076 0x12fc36283d5048a)))))))) (q (q (q (q (q (q (q (w 0x1a5417486350546 0x2214263886d01e6 0x220451883ad0746 0x20ec40280d70b4a) (w 0x81c3d987a70ade 0x1a943bf872f0afa 0x1f7434e87c50fb2 0x18ec3f186a10db6)) (q (w 0x1a561e184be81af 0x12f249bc63505d1 0x24de44689370a56 0x291612582450705) (w 0x201415182e10d8a 0x20a362c2071076 0xd7c17249439286 0x1ecc2b786c5148f))) (q (q (w 0x24dc3ee869d0e92 0x1f64352872f0efe 0x61a362c57d0c76 0x3d409a852d06ba) (w 0x18400580830356 0x1a3c35686890d7a 0x1be437d86870d16 0x9b42f581f10dee)) (q (w 0x119430b860d048a 0x169444083ad0746 0x1b140f581bb044e 0x201405380a30132) (w 0x15f410381cd1076 0x1f143ec86a50dce 0x223431d87dd0d3a 0x6b41c540d781ae)))) (q (q (q (w 0x11942f4860c826b 0x9163f48688830f 0xd041c2835505f5 0x1a1c3568061034e) (w 0x3ac076800b0d0a 0x17ae41d88050132 0x1a260d380cb0221 0x1a2e25f83d70225)) (q (w 0x1a140058487018a 0x1a2403086ad0d0e 0x1dfc3a486db0bd6 0x774352869d0d42) (w 0x1f643ee87e303aa 0x21d443683ad0746 0xbf418188810c8a 0x7f411382250b4a))) (q (q (w 0x16e444a80d710f2 0x201405380a30132 0x35e0e688911076 0x167c2bf85c11129) (w 0x17042bf45b98ade 0x179c2c745eb8ade 0x1b162f386f28d1f 0x19c032835f0ce6)) (q (w 0x225443c80a9014e 0x22443d385b90bd6 0x35c2dc822703fa 0x73444880a70146) (w 0x278c31640d78f4e 0x15fa2dcc0a9014e 0xeb451e46e78f4e 0x1b4c44086870d12))))) (q (q (q (q (w 0x2c35284c90d0a 0x11ec243872f110a 0x3cc31b82e90726 0x16e444a85c10dce) (w 0x21b40ea81dd0546 0xc2c187887910ea 0x8b40f581fd0c96 0x35c44c85a3044e)) (q (w 0x201405380a30132 0x734448856f1076 0xb0436b40d78fa2 0xa5c08a86170583) (w 0x16e6180887901e6 0x1b9e16a832b0cc9 0x119437381ad0b71 0x76c43a87ed039a))) (q (q (w 0x10c262888d0afa 0xebc44284cd10da 0xb9a2dcc0d710e2 0x1a6434b46f786be) (w 0x12f4005843d0a4a 0x1bdc31a82af0b6e 0x1b4c352872f0efe 0x179c07981ad022a)) (q (w 0x1934180862d10f2 0x16e444a86e70c96 0x1334446886d0086 0xeb41d18885098a) (w 0x201405480a7075e 0x734448856f1076 0x21d40e887ed0f66 0x15f406b887103b6)))) (q (q (q (w 0x31c066893a887b 0x31e41d88050132 0x28c326869507ed 0x1324442847b0152) (w 0x21e415786368b73 0x2ac07482d90602 0x1ab434386850016 0x31c24b850700c2)) (q (w 0x21b41d883a908f6 0x133c26a8885111a 0x202421e88810992 0x20ec402809900c6) (w 0x1dd40e688910ade 0x21d40e881d90fa2 0x10f606b887103b6 0x289a34cc5c50cc9))) (q (q (w 0x2a405385bf0b82 0x1bee2e2857e8dcf 0x1e9c448856f087a 0xe2c1068116887b) (w 0x1a7435087490db6 0x6b432287dd0fc6 0x171c1d8857e8e5f 0xe7c25749378ade)) (q (w 0x14143314a2789ea 0x292e1af83849493 0x30416d832b0cd1 0x141424a84970afa) (w 0x2936442847b039a 0xb6c527c32b0d31 0x1a1400580ab01d2 0x143c03086ad0d0e)))))) (q (q (q (q (q (w 0x134443680c7092e 0x15fc51883a91102 0x26403188090b8a 0x11ec2b7883b100a) (w 0x7344468885126e 0x76c43a87a7149a 0x35c43881d903a2 0x2ae44887750fda)) (q (w 0x2232063c35705cd 0x10c44084c3035a 0x1823bac1130222 0xd1c2bf8663083e) (w 0x1ab449bc56f0b8a 0xc6c15a871d0d0e 0xc6e44888050132 0x1ab438ec4851279))) (q (q (w 0xe2418d89370c6e 0x2204261888d0e5e 0x264021820d021e 0x1e9c2b7883b100a) (w 0x7440ec87ed0fa2 0x3b43ee869d0e92 0x1b6c060877501e6 0x2ac32087e30d42)) (q (w 0x76c448843d1132 0xf7218dc0d710e2 0x15fa397c3a3078a 0x29362e38937875a) (w 0x1a1434386ad00c2 0x130c440872f0016 0x45c0d681a7111a 0x3043ba80ed0636)))) (q (q (q (w 0x15bc41d88050132 0x7440ec87a71122 0x1f8434f87630156 0x19043f186a10db6) (w 0x10f444c80d710e2 0x76c43a81cd05b6 0xb6a18dc0d710e2 0xc6c436843d81c6)) (q (w 0x2ac0ed8875039a 0x1fb452780d710e2 0x13d425740ab9122 0xc6e4c880aa81af) (w 0xb52342c4650c2d 0x248c3d446878602 0x28c2d1822c8d43 0xd5433946db814e))) (q (q (w 0x1dd629586708ec7 0xa8c52349238bd2 0x89c43c81eb1323 0x28c0ed8871060a) (w 0x294632681cd014e 0x294e2bf86a10d31 0x2244373856f0656 0x2204267888c94ab)) (q (w 0x44c0888043035a 0x2234262888494af 0xa5c4408685075e 0x200c1cf88950b72) (w 0x295c06082db14aa 0x1b540e680a701e6 0x192c37387c30f02 0x21e418588710c9a))))) (q (q (q (q (w 0x21d4186886d0602 0x2ac34d873114a2 0x16e618d88991122 0x1b9e1ab82ab1295) (w 0x294608b820d0701 0x141424c89f50cd5 0x2234440847b075e 0x133426984d5110a)) (q (w 0x225433d862a94ab 0x19cc44685e70bd2 0xbd41aa8a51035a 0x295c07580f310f2) (w 0x17942e28a5510da 0xb6416a80c10656 0x1b6c43881db10ea 0x1d1c18d88990b72))) (q (q (w 0x734055869b0daa 0x2a4053806700ca 0x261c2c240ab9122 0x2204442847b075e) (w 0x1dd218dc4cf098a 0x248c44a45b98bce 0x1a8e351874c8db7 0x1d3651883af130d)) (q (w 0x2242528c3591331 0x15bc2c04a558b8a 0x1a6c3d3858094af 0x19c252cc63f0fb6) (w 0xd643394a5b8bd2 0x297e100859494bb 0x2482530c2010b31 0x15bc52c4a6388f6)))) (q (q (q (w 0x166c4014a659122 0x68c2aa4803814e 0x200c0c3889494cf 0x16e43144a699122) (w 0x29a43238187112a 0x141444284c91102 0x1a743e187f10cc6 0x16043d387a90d36)) (q (w 0x1942f280a9014e 0x2ac18d888d00ce 0x125a0c3c8910ade 0xc2c328431b88f6) (w 0x29940c388988b73 0x61e06080ab14aa 0x15bc23d83af0005 0x1b1636286708007))) (q (q (w 0x14ac52d88950b36 0x2a4053806700ca 0xc44284c5111a 0xe44088910156) (w 0x133c44685050635 0x16123d3c4c9110a 0x1dfc3d584b91456 0x1dcc3bc86a50d3e)) (q (w 0x2a405185c50f4e 0x11ec05588910ade 0x223429584c9110a 0x27023d3c003099e) (w 0x29c0518a2b860a 0x1e9c2d386da94ab 0x224400184cf111a 0x1e9e29285508007))))))) (q (q (q (q (q (q (w 0x15a2532c47b0929 0x19c4331852309ea 0x1b6c44a888d0bd2 0x1ea434e87f11006) (w 0x2a405285c50b02 0x224432380ab0ade 0x200e2f386288db7 0x29c03380650d89)) (q (w 0x296c44a86c58152 0x29a644886db0a56 0x3ac535c79110f1 0x19e425e835505c2) (w 0x18b42b485e70a46 0x2a405380a50cf6 0x3cc1aa8a6a94db 0x19e625e867901d6))) (q (q (w 0x15a43258a4f05ad 0x22542f486790a46 0x18dc24a84f514da 0x1dfc3e787f10ef2) (w 0x1eac352869d0d3e 0x257c43a87a50f52 0x2214067847b075e 0x133c262886d1102)) (q (w 0x294534888d09a6 0x2ac448856f0152 0xe36d8003030e 0x183a0c3c3af0929) (w 0x24cc25e4679852e 0x1a7e07984bc8d3b 0x154a36dc9ab0fb1 0x76c16347a5835a)))) (q (q (q (w 0x1a943cb85528f57 0x3cc0d684bd0efe 0x29ae14b821694d3 0xb2a536c35f05d5) (w 0x26d418d4a6f83b6 0x27ae4f587dc936b 0x29c60d6863f0aa6 0x22404284ed0a91)) (q (w 0x12e44a3849494e7 0x18da53ac3af128f 0x1cda352c6a50f9e 0x19d23e7c7870f42) (w 0x29e643e8a7786b2 0x1cca511ca230c81 0x11942a847338fbe 0x29f606782c694f7))) (q (q (w 0x29ec4f5c9eb0c75 0xc4c071831494ff 0x2a061bd85528627 0xb0a541c31505b1) (w 0x26943cc4a858546 0x2a262a98667150f 0x1c2410c4a8b8686 0x2a3e32d8890951b)) (q (w 0xd6443e4a9194b6 0x18f2548c6751522 0x38c0984a93946e 0x1fdc39682c2952b) (w 0x2a6633381db152f 0x18f454dc5cf146d 0x179c2df862a953b 0x1a6c3f686710cc6))))) (q (q (q (q (w 0x2a4053863d0fb6 0x1a6c3f68662953f 0x1a6c3f68a209543 0x2a8e07584bc8d37) (w 0x19b2552c3390ccd 0x275c1614aa78b9e 0xf0c07584c09553 0xc342668a949557)) (q (w 0x26a2556c0a50146 0x282c5104aaf89ea 0x2ace2e186629563 0x1e923cfc7a10f3d) (w 0x19c28f4ab58a4e 0x5344ae4ab780c6 0x2a7c3318667112a 0x20c35d87e90d5e))) (q (q (w 0x12f413c84430302 0x139c33886750972 0x1fe43f6878d0efe 0x18fc3ed87d90fde) (w 0x20ec04c880509ea 0x2adc44484830ab6 0x1abe35e8082829b 0x53644485350299)) (q (w 0x148235dc5c114ad 0x19c0a68899098a 0xb120a6cab700c6 0x1252290c77b1306) (w 0x1f1a35ec63b141e 0x2a3c43e477b8f92 0x1fb433189af0b8a 0x1dfe31e87db0fde)))) (q (q (q (w 0x2a424aec1f70b21 0x260e33d88950a6a 0x13d44c1877f1131 0x19c28f856b1112) (w 0x2a40a680a500c6 0x17e4448406394e6 0x29c2df85c50c52 0x6b42ab414d8152)) (q (w 0xebc1ed451f88ca 0x260e2e7860c8eff 0xb9a39cc74f0e71 0x2242507c7f10e66) (w 0x197443e4a8f8cb2 0x2a7e0a985529523 0x288255bc7df0ec1 0x2a3a55cc2a3141e))) (q (q (w 0x2af644a8abb8bd2 0x1ea255fc7df0dad 0x19e44384ac18fbe 0x19cc1af887914aa) (w 0x1fcc3e485e90f8e 0x22542e184f50cc6 0x14ac36247c79122 0x193c3e3867b111a)) (q (w 0x12dc1ef46c58006 0x29ec06080430226 0x2234256886d08ca 0x221443a8513155a) (w 0x16041cf83af03b6 0x1b5c3b087990afe 0x1fb43ef87ef0f52 0x18c27a86630fe2)))))) (q (q (q (q (q (w 0x225444085c10ade 0x168c2cd85a110e2 0xe44880030d8a 0xe001865900c5) (w 0x12de24a89250eed 0x1f7c3bb46c5875e 0x1b162e786c48daf 0xc6a3b0c2970c2d)) (q (w 0x1d9424a47778216 0x1ea615282c28ecb 0x3e435f87bd0da1 0x1f9c3dc46d18106) (w 0x1842fb86ad0f73 0x17142ec89b304f2 0x26740a9824f0b9e 0x198c2a885530eea))) (q (q (w 0x1f7c3f6879b0cce 0x18ec3ed87dd0fde 0x26440284f50a56 0x532356c0031132) (w 0x173c44a87c78b3a 0x1fbc44087ed0cc6 0x18ec35e87db075e 0x2234289888508f6)) (q (w 0x226403184f50d5a 0xc425746ad8006 0xe6420847dd805a 0x1ae63f386b8924b) (w 0x2ab615282a311ad 0x12b20c3c47d030d 0x27b2561c02d0062 0xf542a849ed807e)))) (q (q (q (w 0x1f463e88636958b 0x2b1e155835705c9 0x3a2564c33311dd 0x2b2e16c82d502d6) (w 0x18a2566c19b06ed 0x2b3e1e8844708a6 0x6b445e804311f1 0x19d2568c1130222)) (q (w 0x2b561b68ad38a7a 0x1e6c2858a9f0ccd 0x2441b94a9f8fe2 0x80417d437386ea) (w 0xaac1b2832086eb 0x2b660fe82f295af 0x16042c385710765 0x1d563f3875495b7))) (q (q (w 0x17862f080710bc5 0x178e33289a50f85 0x120c4804add8c1e 0x2b862e78adc95bf) (w 0x19c2571c5ad0ca9 0x1fb43324ae58a4e 0x3cc4524ae78fde 0x2bae27c866295d3)) (q (w 0x1d42576c3c30b25 0x9a417247518fd2 0x9140054aef84d6 0x2bc62848662848b) (w 0x1e022f1c5e30c19 0x1f3c2604af3934a 0x2bd615180f305d2 0x10ae313842b0c59))))) (q (q (q (q (w 0x16ca57bc4f91201 0x1f6c3f6c7ef0fda 0x2bee318857e95f3 0x14d457ec4830971) (w 0x1843ca86b495ff 0x32c1a582c48d6b 0x2c0e29886749603 0x9dc1724b0586da)) (q (w 0xd2c3334b0784f2 0x20a585c50b1613 0x56433346b98d72 0x17742ef8072961b) (w 0x2c3e57387da8bbf 0x24023d9c7ef0f65 0x1f7c3934b118a6a 0x4c2589c2c30e4f))) (q (q (w 0x2c3c31f4b158096 0x1ede3e487b6961f 0x18ba58bc04b07f5 0xe12225c6270896) (w 0x1a542cb4b19835a 0xbac17381eb0c6a 0x1a5601889fa8b2f 0x79a492c4271249)) (q (w 0xbc0f441e7805e 0xf0601883c083d3 0xefa1ddc0310775 0x2940db43bf8062) (w 0xa8605382a0836f 0x812083c03d020d 0xf40824205807e 0x40e01e8102820b)))) (q (q (q (w 0x13a4aac04112a9 0x2940dc404f8076 0x13601d804c8373 0xa7a0dac0a50369) (w 0xb4074429f814e 0x39e01680e681d3 0x11da23cc0a908f1 0xec02844778152)) (q (w 0x14601883bc8077 0x207a1dec04107a1 0x168c52a43d18062 0x34e01280d2903f) (w 0x11a2024c0230091 0x28423544698142 0x116011804488d7 0x119a023c023008d))) (q (q (w 0xa41d944678142 0xf2601c83c88767 0x7c20f9c03703e5 0xd407c41f1806e) (w 0x77e01381de81f3 0x6ba06ac02501a9 0x27c14c41af813a 0x27ee0208ace8533)) (q (w 0x2a346c68d0015 0x1a4c00546918d22 0x2e34b800a8d27 0x18234bc6b300c1) (w 0x1adc03046b18d62 0x1ace35f808280c3 0x572041c6c10105 0x1bc40e1415d8dca))))))))) (q (q (q (q (q (q (q (q (w 0x1ade38982508387 0xad2128c71504a1 0x1c7c15a46bf8e42 0x1b063ea8636856b) (w 0x1ada31bc7d30c6d 0x1e843c346b78f92 0x5763d0815c8dcb 0x1d0236ec74f0db9)) (q (w 0x1d3c12846f18e9e 0x1c4e3fc878a84a3 0x1e3238ac7ef0e79 0x1fbc3e8471f8fde) (w 0x70e3ef81c28e43 0x1c2a31bc7df0c6d 0x1fa4363470b8fce 0x1c363f4870c8d8f))) (q (q (w 0x1aaa39ec7e90ed5 0x1f5c36446ab8fae 0x1b3e3eb86ce8d93 0x1a3237ac7d70de9) (w 0x1ef4348468d8fae 0x1a5e3de86968d23 0x1a4a359c7bd0d65 0x1e5404146938f2a)) (q (w 0x2e3a1800a8107 0x7a030c74300c1 0x23c00f403d807a 0xfe01f801e811f) (w 0x7a020c041003d 0x23400f408b8116 0x1d0642d801e811b 0x7a3a1c84f003d)))) (q (q (q (w 0x20fc00f474f9086 0x1e1e423801e8ed7 0x7a3c5c853003d 0x21a400f478d90c2) (w 0x1e86425801e8f2b 0x7a3dec857003d 0x4c04b401f90ca 0x5600a80968027)) (q (w 0x25a00bc017012d 0xcc02440979002 0x11601980448093 0x122023c033008d) (w 0x26c02240498136 0x11e04d8046808b 0x132027c02b009d 0xac01d404d8056))) (q (q (w 0x25e40480968077 0x1d0a3a0c8290e81 0x20443a74743903a 0x1dae406876a8e9f) (w 0x1e2a3c3c8150f0d 0x20c43c6478b9042 0x1e5641c87948f1b 0x1ef23d0c8190f41)) (q (w 0x20d400f47bd904a 0x1f261ab8382803f 0x13243e8c5a10ca9 0x1f5613081e68fa7) (w 0x3743ebc2d905ae 0x1f9e0ed89608fbf 0x1fa644e83071189 0x1fbe020803f0b31))))) (q (q (q (q (w 0x19923fcc06f0289 0x173c3f3880193f2 0x643ef48098672 0x12b40b684a68fbf) (w 0x229c07988dc82db 0x20fe3f388c49053 0x40a01dc0a30075 0x22c2a348438332)) (q (w 0x24c2a14847811e 0xb416c45438a8a 0x2442a34545805e 0x213e1b286749097) (w 0x214e2e785c51231 0x235a42bc56f0afd 0x296c470485b9376 0x216a430c84f11c6))) (q (q (w 0x16742c7485b94ee 0x7fe0ff859890cb 0x21a614182870395 0x130252ac5c511c1) (w 0x11744a14acf81e6 0xaac172445d88c6 0x14ac29a890a9637 0x2c7e4e18926963b)) (q (w 0x140c590c3b10929 0xf24005875a9647 0x1ada005c0390876 0x2c7c09c46b78b92) (w 0x4c00a8740963f 0x1552444c889002e 0x27ca592c0a1013a 0x2cc2754b278992)))) (q (q (q (w 0x2cae23283de9653 0x2672596c4231479 0xc1c3294b2f86b2 0x1ada599c4cd1663) (w 0x76419782910462 0xcbe08585528463 0x1ade1b483671285 0x160449385c71281)) (q (w 0x114e22983bc8b8f 0x23ea59aca070929 0x185259bc91908ca 0x6ec0f94b39852e) (w 0xb0a0f9c219042e 0xcd619a8b3b83ae 0x19d222fc45f0aa1 0x122c3464b3d86d2))) (q (q (w 0x2cfe067889a8917 0x24f2528ca511175 0x160a5a0c47f0902 0x124616386310922) (w 0x163a19ac2a50669 0x17d43394b438bf2 0x2d1e0ed8586968b 0x1ea60ed896d0f51)) (q (w 0x171e2b785f50b8d 0x85a4b6c04307c1 0x52c1904b498086 0x4c01f4b4b858a) (w 0x3441624b4d802e 0x2d461528337169f 0x18da5a9c47b0979 0x161a2bac47f0aea)))))) (q (q (q (q (q (w 0xf542aa4b55875e 0x2d662ba823496af 0x12525adc9b30aa1 0x8421d2c47f074a) (w 0x12525aec26d04ee 0x246a341c3af0d06 0x27c10c4b5f8ade 0xebc24c4b618136)) (q (w 0x8ee0e4823a96c7 0x11fe23f84810489 0x2d9648a85e91225 0x256a5b3c52b16a5) (w 0xe94122495b8ae6 0x17a446943a5947a 0x15bc4684b6991a2 0x1ae41d2892696d7))) (q (q (w 0x2d6e2978b5a874b 0x1fc45b6c7270fcd 0x2dc622184b896df 0x195a4bac53b12e9) (w 0x2dd626a8b738b42 0x12f25bbc6591225 0x32409d4b798a76 0xc841528b51058a)) (q (w 0x1fc43f5872712ee 0x25e43914b51854a 0x28f44bcc3350486 0x2a94332850d0a1e) (w 0x1acc35c86e316a2 0x2d464e382a50672 0x2d42164c0c90591 0x222c415885d09be)))) (q (q (q (w 0x2db439f4b51917a 0xce4139831f16db 0x2df63398b7b854a 0xc825a8c8bd16a2) (w 0xa9419c817f16da 0x267445e8b510cea 0x5dc2a94b5186b2 0x121c05984bc96db)) (q (w 0x2dfe32c88e08167 0x9401180010225 0x2e0622d85548047 0x2e0e05684870979) (w 0x3e25c2c6a10cc9 0x2e1e26084b9016a 0x25e222fc50908bd 0x2df44934979854a))) (q (q (w 0x199428489791282 0x14bc2988339154a 0x1c9c4bb8b4a96fb 0x2c2e58587f10fd6) (w 0x2c2a4c6c98d102d 0x1e4a585c2a50672 0x1cfa288c5110d2e 0x56419082c50e4e)) (q (w 0x108c4bc8511029e 0xa9419c8aa50cca 0x2d2e4e1813a8f27 0x2bc5bd817f1389) (w 0x19cc33a89c70296 0x1c9c4bb82c50642 0xce43c987f10fd6 0x222c415885d054a))))) (q (q (q (q (w 0x137c59788bd06b2 0x14a449349c596a2 0xf1c1ef4b51830a 0x5a4098445b88b6) (w 0x1fdc5be867482d3 0x216444387e70e5a 0xd645858999104e 0x13845524999938a)) (q (w 0x25dc3fb83210cea 0xd643f387230e5a 0xa9419c89991216 0x294445e44e1938a) (w 0x2bda270c9c509c2 0x543c349998a0a 0x21d643a8013002e 0x2c624e2c3ab07c1))) (q (q (w 0x2cbc4674a518666 0x2c2e2ed866495ef 0xacc09d4b7b8676 0x250a159c31f0646) (w 0x15445ad833b083a 0xd9c1b486670cc6 0x138457b43238cea 0x2bde1ac8a5089c3)) (q (w 0xf7a063c2ab018d 0x249a221c9b30886 0xc7a5bec36906ce 0x90e19d86650486) (w 0xcde15283371481 0x2502520c1cf058d 0x108c49d4b898846 0x21425c5c5730ae2)))) (q (q (q (w 0x2cae01c80331656 0x2e360b080bb01cd 0xdc5c7c1db0429 0x10c2214b918066) (w 0x155420d85528887 0x2e5635986ee9727 0x2e5e1ac832d1631 0x2df25ccc70b0469)) (q (w 0xf941dd4b7d848a 0x68c4a14b9b872e 0x1f4626a87d08347 0x16ca5cec47b0971) (w 0x26ac3ae4b9f8672 0x2e8e24284b89743 0x2a925d2c9f90589 0x26943984ba793f2))) (q (q (w 0x76c164895a9753 0x2eae39382c48593 0x2e8a5cacb95035d 0x11f424a4bad878a) (w 0x2ec65d083da975f 0x1d444a081d915b5 0xe6421383ba9767 0x9b413b8216976b)) (q (w 0x2ee65438662976f 0x1e7c18d832f16a5 0x2d4a197c6d70f06 0x1dde3c186d70eee) (w 0xcec5ddc5d70cc9 0x2a7c22f8a3c8677 0x142c0d14bbd8f36 0x119453d845f0aaa))))))) (q (q (q (q (q (q (w 0x142c19e86668347 0x14242ea8662977f 0x2f0619d8bbf147a 0x28f25e1c59b0ca9) (w 0x11642b6493f927e 0x119c0308770978b 0x2f262f48672978f 0x2f2e01c8035097d)) (q (w 0x2f3605280a90ad5 0x2940548a730ad9 0x76c5b04a73979a 0x2f3e1d785ea979b) (w 0xd9e1b385f10ce5 0x2f46050809f0c29 0x1262360c94d0d81 0x76c35d4985930a))) (q (q (w 0x2f4e4ad86a48d77 0x11ec5b1c0cf16c5 0x2f5e28984aa97ab 0x22e25eccbd3124d) (w 0x1bc43fb4bdb88f6 0x1fac38984e48de3 0x13fc28086b697bb 0x2f862e7861697bf)) (q (w 0x1e225f1c0a1013e 0x2f9e08a8be58dba 0x224c41985350f25 0x249a3c9c54b16de) (w 0x19cc4e3817f04e6 0x1c8c4bb831f0642 0x143c4bc89410fce 0xa9455286650a1a)))) (q (q (q (w 0x1c445ac49798672 0x9cc35780830d1a 0x271c0e780c902fe 0xcd418f83210ce6) (w 0x1c9c4bb8961058a 0xa944bc87f10fd6 0x20cc43187930672 0xcd653b83591126)) (q (w 0xcd2164c2c9124d 0x1a7219ac4e11012 0x90411a469d88f6 0x1c444b08241837a) (w 0xc7c190817f0106 0x1fc43f5872712ee 0x19cc4e385e9173e 0xce4152867506ce))) (q (q (w 0xb120bfc84110de 0x33c3c9c63f12a2 0x23041ac817e9013 0x11f4273417f866a) (w 0x25de29b867092a3 0x28404d83e110fd 0xb401884b092f3 0x2dbe2fc859096b3)) (q (w 0x2df61e283c716f9 0x2e7e00a80170079 0x17642ed83a31275 0x18cc15385810b06) (w 0xb2c16180cb018a 0x2fa61a187271582 0x2fae06282a90589 0x2fb60fe83050451))))) (q (q (q (q (w 0x2fbe24283c5097d 0x2fc6173827505d1 0x25042208185124d 0xc041794bf38072) (w 0x15cc153872097eb 0x2fe61a48b0a97ef 0x2fac49cc1d51271 0x18da5fdc3430596)) (q (w 0x15fa5fec573054e 0x10541d946c18d82 0x30060c781b497ff 0x1604601c6330585) (w 0x2f1a602cac10e4e 0x198c1a383450836 0xd7435c4bc78cca 0xe2a603c2e717e2))) (q (q (w 0x1dba604c347034e 0x1f0a233c4671766 0x302e33c8bb393b2 0x30362b785e90afe) (w 0xd7c1518a0f1259 0xd0c0ed8c04941f 0x25264a48730981f 0x15fa608c7210e61)) (q (w 0xfea609c7f11582 0x148424c4c1588ea 0xff260bc47b019e 0x1b42f24c198b4e) (w 0x38c16b4c1b80de 0x295a60fc30d183b 0xd143364a5783ba 0x14ac42d4c218bb6)))) (q (q (q (w 0x309635287ea9847 0x309e1d883a91275 0x76c3a74c2981a2 0x281e50385529857) (w 0x4c4096818b036d 0x30be186880c985b 0x305a618c5351375 0xa5c3e44c33875e)) (q (w 0x30de3f88664986b 0x1592400c8010589 0x44a323c5690c8e 0x18c424c4c3997ca) (w 0x30f6607874e9877 0x173c49687f10b46 0x3c006867b003e 0xa5c1084c3f8022))) (q (q (w 0x310e18786529883 0x257c16386311309 0xa824c2c1db075e 0xbc114822d04f6) (w 0x24f2622c06b0056 0x812623c5710ae6 0x31262c785950bfa 0x312e075819f024d)) (q (w 0x1e52626c1db14b1 0x15dc24a4c4f8c7e 0xb1a2bbc9810e42 0x15dc33144938926) (w 0x1f743de4577934a 0x3c00684f50a0a 0x2c1c3394c518022 0x14ec02e4c5386d6)))))) (q (q (q (q (q (w 0xa3c583860e80bb 0x56c0ab831a960f 0x5540a8831a98ab 0x299262bcc55070a) (w 0xe0a62cc4190836 0x19da0a9c38902a6 0x2c0a33bc5ef0a76 0xcac5874b0386d2)) (q (w 0x3176024811298b7 0x2db23eec4f50fb9 0xe442034b6d8a5a 0x317e2e28b0e880f) (w 0x198a630c4ad0f79 0x30cc4104c638a1a 0x3426984cf0ed6 0x20b2619c011001e))) (q (q (w 0x1b6c25f4c5198a2 0x106c1ed4c658c7e 0xd245dd4c67875a 0xb9c0c1867498d3) (w 0x17cc35c418386da 0x31ae0eb894086db 0x1bda636c2050b31 0x33c1628723126a)) (q (w 0xc401684b1104a 0xd0c40c80f30546 0x33c2908a348963 0xb425884f518c2) (w 0xd0c40c82a30062 0x12c6006800f0022 0x1cac4d589d50d15 0x11ec60b82c50e46)))) (q (q (q (w 0x133c4128821019e 0xa8c1a184b1098a 0x252a258c81901e6 0xa8c1c287490e66) (w 0x12c441681ad1032 0xf1c56745218686 0x6ec1228b51124e 0x2fac16182e917de)) (q (w 0x8439387330f06 0x3cc15188070ffe 0x1c8e2948b808d17 0x1a2c3f88c511441) (w 0x20b456184c91042 0xd741ad83430962 0x2882290c8190a42 0x1a2e16287270fe2))) (q (q (w 0x1cae1a180cf0a0a 0x20b439585210f79 0x44007800d0962 0x2c62258c8190546) (w 0x1f94351834306be 0x12c43ca88190c7e 0x1486008800f001a 0x20625a8c5250d3d)) (q (w 0x318629a8b819376 0x2fbc2ec81bb1275 0xb0c5f58b0105d2 0x24d44d5866d1842) (w 0x1f6407989a513be 0x130c31f88210fb6 0x1d0428984a90686 0xc4016802118c2))))) (q (q (q (q (w 0x206415188070ffe 0x3c00684b10f2a 0x3186290882d0022 0x2094404c3431011) (w 0xa8c258879518c2 0x3400780111032 0x1ac41e38c6698c3 0x2fbc122868d124e)) (q (w 0x12a4261882103ba 0x1ffc018802d0042 0xd740dd84f5100e 0x2c041738bf105d2) (w 0x24d44d58beb0586 0x1f843ec89df1432 0x3cc1a1863f0fb6 0x12c43ca88090f7a))) (q (q (w 0x34008800f0546 0x2064290882d18c2 0x14862d186548963 0x4c4404c18b020d) (w 0xb4015800d025a 0xb0c1878c2a9603 0x34558883913ae 0x20641518011001e)) (q (w 0x2c045ac84f50686 0x203426384b1101a 0x2e2c2c149d78962 0x1ffc0108a650b0e) (w 0x3ac37b4b8b900e 0x292a37bc8190546 0xd0c37b8129033e 0x12c4406802d0056)))) (q (q (q (w 0x1f9435187d9126a 0x343ca88190c7e 0x2712525c011001e 0x12e24e2c94118b2) (w 0xe12615c53b078e 0x11262cc63f139a 0xf6c1ee841b18d6 0x841d083c514ca)) (q (w 0x1144e24c61900e 0x318412281cf03a6 0x32440387ff0042 0x277c50c82c50586) (w 0x11632087db0fc2 0x126406482bf1715 0x11419f89410756 0x276423d88070042))) (q (q (w 0x11632087db1302 0xb0a15fc341169d 0x1ac4122833f03a6 0x3d41ed83ab0742) (w 0xf1c25c84bf086e 0x11435386ab0d72 0x11ec40387ff0042 0x26ac3f08a191042)) (q (w 0x1f6c4ef82bf0fb2 0x203452584d10c82 0x3c00687950962 0xa8c4eb88250022) (w 0x10dc3bf41d39032 0x74c49383c70972 0x208423d88070ffe 0x1f644d587e11432)))))))) (q (q (q (q (q (q (q (w 0x203452584d10c82 0x3c00687950962 0x74e4eb88250022 0x1bac37686ab0089) (w 0xd6c5778389035e 0x1a8c15f8a4303a6 0x1f643f289df126a 0x134441086410fb6)) (q (w 0x3c00687951496 0x12c440682a30022 0x275c41288190a96 0x74e1a18382808b) (w 0x7bc17287330e92 0x2064151835b051a 0x134c580830f0e9e 0x34258880d008a))) (q (q (w 0x74a1d0c011001e 0x1a8c16182e50412 0x17da104c7270e66 0x1d1c2ba89a5125e) (w 0x9140cf83850e92 0xb9c37b80f50252 0xa8c016802b0042 0x1efc49386730686)) (q (w 0xd7c4e38ad50106 0x20640f688070ffe 0x2034580830f0e9e 0x44007800d0962) (w 0x277c16487208aeb 0x1ffc1a180210e62 0x15d417242c9900e 0xd7c4e38ad50592)))) (q (q (q (w 0x209423d88190546 0x2c04187874f13ae 0x12c4406804509a6 0xe84008800f001a) (w 0xb2602d81f0808b 0x2cea1d0c69b0e8d 0x27f440c44b1867e 0x1d0a022c045105a)) (q (w 0xcac16d45758cba 0x11f427e84968d37 0x1bde079876a8ddb 0xcac1c2819f0252) (w 0x3c006802f05b6 0x2054016802b0022 0x206417380eb008a 0x1efe27e86668eff))) (q (q (w 0xbc16c830d0ded 0xb4008800f001a 0x20641738045102a 0x1dfc3a489cf189e) (w 0x1bde008800f001a 0x6b441a89671059 0x1dac1c28383052e 0xc2c186832b0e9e)) (q (w 0x18f441c82d905b6 0x1ccc39c87490fca 0x3c006802f0dee 0x11440a802d0022) (w 0x1dfe1af88188def 0x3cc17546f78dee 0x15d24ebc76b138b 0x3400788190556))))) (q (q (q (q (w 0x209427e87410022 0x4437b84f516b2 0x20e22bac00d001e 0x1fc44e7863d12ce) (w 0xb6c19585750cce 0x11440a802d005e 0xa5c18588108aeb 0x1a8c31e83831072)) (q (w 0x20543f887f7139e 0x16cc40c835f008a 0xb6c1958575003e 0x2054016802f05b2) (w 0x340078011008a 0x20e40d68c2e8aeb 0x273c351863d070a 0xcac33387f10fee))) (q (q (w 0x20b416c82db18a2 0xb4017835f0aea 0x15d602288151032 0x165e39987830b2d) (w 0x13d422c819f1475 0x29944b6811516a6 0x260450c89d50dca 0x10c39887350e6e)) (q (w 0x1cbc5d08bee8b67 0x7bc15786af0d1a 0x16cc17582e703da 0x20944108043075e) (w 0x14f441684c5099e 0x84079852b0a76 0x15d432588070ffe 0xc343b5830b0e9e)))) (q (q (q (w 0x2054016802f05b2 0x44006800f008a 0x16ce5c0881906be 0x1bde1d78c3b1461) (w 0xbc2e78c5b05b5 0x1e540228815005a 0x44007800d0b66 0xb4017869a8e83)) (q (w 0x6ba518c045102a 0x82c18a810908b6 0x1bac38c8299040e 0x8451e89410d72) (w 0x1d042d988070ffe 0xbc022881505b2 0x131c4064a3b805a 0x15d40d581a7105a))) (q (q (w 0x28ec0d2882c9487 0xa641038315098e 0x1d042d9857504d2 0xbc022881505b2) (w 0x290c4a08719005a 0x1e5251dc8070042 0x3c00685b31352 0x11aa521ca310022)) (q (w 0xf742a78a4b886a 0x209410583af07c2 0x1d041348a3b0532 0x1dbc38c87e11432) (w 0x9241c281551282 0x1f943518a310706 0x342d987950c7e 0x843bf8011001e)))))) (q (q (q (q (q (w 0x153e4038a430846 0xf841ee84350d71 0x160c0ef820d051a 0xabc156868d0746) (w 0xbac17281750c66 0x1ac451e86f50a9e 0x92452181550846 0x11440387ff0042)) (q (w 0x1f8450c87db13b2 0xe141c187d9126a 0x18fc3f286a31462 0x16cc3ca877f1032) (w 0x5d6008800f001a 0x342d98b0f0f29 0x5d4106c011001e 0x16ac11341759462))) (q (q (w 0x2a0a113c02b005e 0x2054016802f0996 0x10d62d98575008a 0x1c82106ca310419) (w 0x315a240c2af0902 0x1a8c3ed89810efe 0x16cc3ca863f0fca 0x153e008800f001a)) (q (w 0x206415780f505cd 0x2cb41d24a3b8efe 0x12fc22081ed0d72 0x3cc0d0869f05d6) (w 0x206440387ff0042 0x1a321d2c47b0efe 0x15f41d4821503da 0x1b2402380d30932)))) (q (q (q (w 0x1143ff80210d56 0xe9423d87e1135a 0xa3421a88250a9e 0x5d43c58a3b0e9e) (w 0xe1410683830492 0x1dfc3f286a31462 0x26043ec89351356 0x1e5440c863f0fb6)) (q (w 0x44007800d0b66 0x107421185508883 0x110435786b10a52 0x2034268882d034a) (w 0xa34412854f074a 0x1ffc010874f086a 0x26ac3ed8981100e 0x83412487e30f3e))) (q (q (w 0x1f6449a8a3b0706 0x28c41c281750f16 0x15d431f87e50d46 0x3c00685b30f2a) (w 0x275a106c77f0022 0x89c11681eb0612 0x5d43c5820d0b56 0x1a8c51883830516)) (q (w 0x18fc3ec87e5126a 0x11440a802b005e 0x1d0441a877f1032 0x3c00685b30f2a) (w 0x1f3c25f40458022 0x9d4134838282eb 0x89e4d28746841b 0xe961c182698cca))))) (q (q (q (q (w 0x19d221ac27d0541 0x2052220c17702f2 0x10d4112452985b2 0x12fa112c1fd15b2) (w 0x3ac1e1854f88f6 0x15d602282f70b32 0xbc2d9c5a317d9 0x29923a0c0450056)) (q (w 0x1334561477f8a0a 0x47c4d081b68f9f 0x12f208fc04500d2 0x250a0dbc4830a4a) (w 0x1f74510481986c6 0x3400885450f0e 0x18fc3ed89a5001e 0x44007800d0f2a))) (q (q (w 0x1e644d2892e8fbb 0x166c00f84650aaa 0x20b441081ad0a56 0x194c32884c50992) (w 0x1f3c3b585450f0e 0x2686008800d001e 0x19524ebc54b0d01 0x15143c384c5187e)) (q (w 0x28c6007800d0022 0x6b42958c511515 0x1dac4d08a31105a 0x15143c387dd0f9e) (w 0x1f3e008800f001a 0x2d9c2a98c4b1019 0xb4015852b146a 0x1cac31a8a328fbb)))) (q (q (q (w 0x1e0c3cf87dc8e57 0x28843f887f50dae 0x1e1c3e788250a0a 0x3c00680110a8a) (w 0x1cae282872a8fbb 0x1fc43a0c7411879 0x3c00685cf125e 0x11ac1ed49a18022)) (q (w 0x1845fd8771078a 0x24bc5fc850d0a1e 0x1cb43f88c2b1442 0x1df436b89ab1432) (w 0x33c24c87730ef2 0x30cc26986350ed6 0x1ffc01083af0ca6 0x15143c38343100e))) (q (q (w 0x20b4007800d0022 0x1dae3e788250fba 0x1dac3c584cf16e5 0x20b4008800f001a) (w 0x268400f476b8fba 0x15143c3876b0cf6 0x20b4007800d0022 0xbc112476b8fba)) (q (w 0x1814022806b0056 0x25c2ff8574844b 0x7ac179837106de 0x1f9c108878d0e86) (w 0x1d3c0ed82970d76 0x1f3c4128045044a 0x26b43ed89df13b2 0x19143ec89ab0fc2))))))) (q (q (q (q (q (w 0x3c006876b0f2a 0x12c449f42258022 0x15c42118499057e 0x2d1c31886330ae6) (w 0x841d7895f0d06 0x15d60ed88070ffe 0x342ba859d0f15 0x28f23eec011001e)) (q (w 0x18d45a08423057e 0x1ffc0108499093a 0x12764ef8981100e 0x20d43ee859f1021) (w 0x27643e78825044a 0x19143ed89df1302 0x3c006876b0f2a 0x3fc04b42258022))) (q (q (w 0xbc11285288fbb 0xb641a94225805a 0xb4017806b00d2 0x4460d6811086a7) (w 0x2d9a49fc5350979 0x47c416812701d6 0xfdc1fc847509b2 0x2094018802d0056)) (q (w 0xf341b88096823f 0x3ac17a82f70406 0x11408f83c3097e 0x1f644d5847b044a) (w 0x343b587950c7e 0x1f3c4128011001e 0x20440fe8228823f 0x47c41081278aea)))) (q (q (q (w 0x1f6c4ec898113be 0x2094022802b0c7e 0x8943b587950f9e 0xbc01682d30f0e) (w 0xd4c007800d0022 0x26044ef8126823f 0xbc32287db13b2 0x1f3c41280450056)) (q (w 0x3c006876b0f2a 0x25a093c2250022 0x25e022837106de 0xac23783cd07ed) (w 0xe0a169c2250062 0x2044351822d0516 0xd5431f87a90fca 0x1dac3ca802b005e))) (q (q (w 0x15143c3832d044a 0x2074007800d0022 0x7e43ee880c86a7 0x1f9c1628811019e) (w 0xbd417987db13be 0x1e2c16983530c8a 0x1f3c4128045024e 0xcb4152876b0f2a)) (q (w 0x3400885450f0e 0x47e08f881d001e 0xf3417a809706a5 0x1141e184bf01d6) (w 0x1e5432287d91356 0x44007800d0ed6 0x25e3e7882508f6 0xfdc22c868f1671))))) (q (w 0x1dec04b80310056 0x31143a786450fc2 0x1e54112811f003e 0x44007800d0ed6) (w 0x12f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,16711917713),(5,22670015768712770910044164),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(17,18790686725),(29,13423149193),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,1491077),(35,145140366901257),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,116561655931074),(45,3252519),(46,925775),(48,15089778950057228369924),(49,14832844945),(65,14942214005766452543494),(69,873787398823231620),(70,873794545850138756),(71,932351786366419076),(75,13490389125),(85,128657424261157),(89,188022796804115),(99,170428262178838),(105,10182836931263069331474),(106,10182981046451145187346),(107,117111142907997),(115,810733705035423890),(116,954848893111279762),(124,10256632915856673923090),(129,86871620378770),(130,100065759912082),(131,100066162565266),(136,1261061223655587860),(147,101163995832373),(154,1441205211099430937),(166,132506721591405),(169,175926021586973),(174,129660688624812113319378964),(180,66801121355896757796634760),(182,118761551593629),(186,170979561619478),(191,1080962877890191413),(193,170427993702431),(195,1531274456948449353),(209,3925084978690034125631330799313099208358150148),(215,10625756950164884652056),(218,88521290514584),(219,188022998654998),(220,123156108116120),(225,127243058301481241373081635),(233,175926021627952),(239,10773132750418941878306),(243,94569275629730),(244,98967590576290),(248,1324083581899038754),(249,89471357580218671389024264),(255,130855172694179),(258,819750800968704162),(260,1072183315751320269141032976425),(262,175925887361063),(263,22818750469),(275,3121473),(280,1914088669464338473),(285,837765199746654375),(288,1342130966160039973),(289,14020939660391073857581),(290,14499438098204019703812),(296,130870204740245898366631972),(308,21542830140),(311,3252551),(332,11216124826914795126824),(335,97318457409704),(336,131953275027628),(345,6369374840931900075437192479227932),(346,120894722026998438381764626),(351,1387155418031472669),(352,3023129),(356,1787954343518199842),(393,9150544428997608276117),(397,186923151433748),(398,3473529),(401,63145469448152770123511419246613676036),(407,129672826749079889505853465),(410,8855247895676448055337),(411,1387141124380139545),(413,208914793062445),(435,7583785007),(438,117572131616617501670113286),(441,12819316918),(442,104465886896278),(464,21542699061),(466,59377789141040),(473,11953868503918762827842),(477,112163609419970),(478,113263121064130),(479,116561924366530),(480,116561924391109),(484,1468216364308684866),(488,121510263562434),(504,188421),(515,12175256455500821782597),(533,9445818464106941358256),(538,131954214576300),(542,959370086870974617),(544,270367),(545,12101564055347712565273),(549,9445818463007429746864),(553,131405062922434),(557,1477234009393668104),(558,18777313034753681551403172248500092932),(559,1585320401457225801),(563,3969679663273400637005134467466585885858988036),(564,12396716465226540220488),(565,12396716473473078771788),(571,1008921229322191048),(572,1080978823360118984),(575,14499523693536048365572),(576,1878054926387961875),(581,119989245278008415965200388),(584,107605761522903003248869412),(585,93090719587568061463805988),(590,8458094129719561315204217260228628),(600,1387137825644060713),(603,486439342995816516),(624,123157383282747),(648,1947341606001797778061369811271684),(655,12987016787981905764377),(656,136903694680233),(660,828752501322850356),(665,2695289),(673,15034212570),(679,188022193176598),(699,1878051627853299762),(715,15533230494322266660886),(729,1121496923871936648),(732,1153058409375244457),(739,484580535704268847215951552448650541056004),(751,8892398125842777112708),(752,16108069098),(753,508967238280806460),(757,195720653922372),(780,1564766),(795,231453774987314),(803,75264229467180991491211424),(827,7583948862),(828,1657386792662171689),(833,13135613054937746448420),(834,13577312604388260913200),(835,1121499673590669476),(836,1261037034668236822),(837,414364154624098324),(838,14647012050793696116740),(839,15570878575),(840,14794586003383372529668),(841,14942159955973048942596),(842,14228742341),(843,14794631044877875544068),(844,25502244924),(845,99516809379901),(846,66526762410006),(847,1540282755110592537),(848,3121509),(849,3547457),(850,227055728476210),(853,3252489),(854,1810577),(855,14610172612439680614406),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,1582216135013560243774555336785924),(860,14351918195407746891782),(861,1603343596931948585),(862,544986138151632964),(863,122103647846613067556470802),(864,486442641329258546),(865,15089787958356128956422),(866,508957341132669001),(867,3219733),(868,3252501),(871,3252503),(872,1582161660512826952449269436645382),(875,3449173),(876,25502294075),(877,3088727),(878,3547417),(879,3186971),(880,11584834533905645584410),(882,3514711),(883,170428262178841),(886,186923084324884),(888,3121467),(889,596759038655941538909793943724),(890,3252517),(891,13135613063733839470612),(893,195720251195460),(897,3449129),(898,130857454657737),(900,3547433),(901,3186987),(902,3219755),(903,3514697),(905,3383643),(906,3416379),(910,14351940706808008589316),(911,3416411),(912,229254751731762),(913,1585320400450560032),(914,8053252101),(915,3449141),(917,1531277205324603417),(918,3547445),(919,180324806451208),(921,3449143),(924,3547447),(925,1333127614860394504),(926,3219787),(928,1042420775868627566143403294773),(929,873800593164091450),(934,3984938119419493163028),(935,873790697559441448),(936,3219781),(938,3187015),(940,3088753),(944,1657386792527724585),(945,1564782),(946,3615976216347537866788),(948,3187019),(954,901217),(955,15532581899011654688793),(957,3481969),(959,186923486978116),(961,3449175),(963,873797294629208116),(965,900826588974825544),(966,1053948976305422442),(968,1121500773102297238),(969,544968543817842708),(970,1116999371088609400),(975,3514721),(976,873798394140835894),(978,1585320401457348633),(979,1585320401323122768),(980,544968544220520489),(981,1387137825644027924),(984,3121515),(985,3416427),(987,3481963),(988,3187055),(990,954869784503271508),(991,208913316880444),(995,132504641216621),(996,1441184870067265584),(1000,136902688047257),(1001,136903493492920),(1002,103915124465826),(1003,828761848514101396),(1007,959367887847751827),(1011,169328750534697),(1012,9187311813598091051032),(1014,27985322044),(1015,1071963374814904452),(1020,923340188796805266),(1022,10330505466592283009044),(1024,486421748662026260),(1025,8892393620597372223599),(1028,100066363891858),(1031,9445818460806795624623),(1036,1582216135013080628428638888443908),(1039,136901479964817),(1044,981884784526180375),(1055,11364014103497271590953),(1057,122605748281490),(1059,8265145754402283470980),(1061,123160269275311),(1063,6308716599),(1065,16108044397),(1067,195720318378052),(1069,12483739742),(1072,1080992565643952187),(1074,132507124703430),(1076,131403384914083),(1082,927840490963058740),(1092,981897980142665818),(1167,972894630655205529),(1168,66527030820914),(1169,7584178273),(1170,128656686538949),(1171,14462598659850004201478),(1172,1582191371073917402547305542893572),(1173,1008922878186094661),(1174,25502253109),(1175,25502294069),(1176,7382458423),(1177,2809977),(1178,3383607),(1179,1603340847549096009),(1180,1541626553982344917482255098626052),(1181,1541626551262151142884897198227460),(1182,14351864145614343290884),(1183,188022595928086),(1184,14499483139698522718212),(1185,1582216129875072045039775274549252),(1186,1947299502135933374493890137161732),(1187,3468402263757861470276),(1188,1400652473018236948),(1189,1396149973036711961),(1190,3481957),(1191,8264952076524132671509),(1192,12765570287955625025562),(1193,3088741),(1194,1076469725167599760),(1195,199018987479114),(1196,1630365194897940522),(1197,1769969080590188548),(1198,130857454346403),(1199,1603335349118509092),(1200,169328750534692),(1201,180325209153541),(1202,1121528813937500376),(1203,136905372737752),(1204,1121496924677259414),(1205,2924665),(1206,12101424440460393652249),(1207,544958097450631176),(1208,15973531687),(1209,66527030706212),(1210,22951903311),(1211,7382720591),(1212,180333329285137),(1213,1826878),(1214,169881795051556),(1215,1121523865061073065),(1216,3416405),(1217,202317723713616),(1218,107597534220986440384585748),(1219,1607831801718931476),(1220,3514709),(1221,100617462030486),(1222,100063678734341),(1223,3407993),(1224,170427993727014),(1225,544982289659494420),(1226,100616455241822),(1227,132506721837219),(1228,119860995301469),(1229,1153058409375244441),(1230,794686),(1231,101167352062102),(1233,229254684696636),(1234,3416445),(1235,3121529),(1236,8120926268),(1237,3383639),(1238,3481897),(1239,25502122043),(1240,1531270607113986073),(1241,663631),(1242,3468402263757861470228),(1243,1153058408301502617),(1244,22817710085),(1245,770103),(1246,745534),(1247,169328347742228),(1248,8560118013149794607240),(1249,3219739),(1250,1396149973036613657),(1251,647230),(1252,1121515067961417897),(1253,2629753),(1254,3088705),(1255,3449209),(1256,2629943),(1257,990910679573176521),(1258,3514649),(1259,17248944225),(1260,3416421),(1261,901175),(1262,1826926),(1263,3416373),(1264,2302073),(1265,1957943),(1266,193520556695584),(1267,1153058408301519029),(1268,140754200436952),(1269,2891897),(1270,927846537807249552),(1271,1585320401323122720),(1272,6752323574330410852500),(1273,140754200232137),(1274,3121493),(1275,130857454461097),(1276,3121461),(1277,72846488539929276753395888),(1278,794679),(1279,1121523865061089461),(1280,15570165799),(1281,25502294108),(1282,277332120402480537225142599686),(1283,1535780805556273184),(1284,15569764391),(1285,3121273),(1286,1564769),(1287,59377319321622),(1288,23958749276),(1289,15704367109),(1290,6510043191),(1291,1957950),(1292,3481929),(1293,9445818463007429755055),(1294,59380205322308),(1295,11363577188362316300313),(1296,25502122037),(1297,544986138151632916),(1298,1715922041267961876),(1299,117107921231941),(1300,25502244956),(1301,9187523484438033145992),(1302,3984938119419493122068),(1303,1540276157235519513),(1305,12544200348022960726041),(1306,1531274456545533977),(1307,25300926556),(1308,25234964625),(1310,14315015698961427202052),(1311,104465886945430),(1312,11363433067675876876308),(1314,175926021562405),(1315,170427993702438),(1316,208914457829461),(1317,12396716473473078755399),(1318,1603340297793282121),(1319,25502916715),(1320,1441205211233738777),(1321,486447590205325372),(1322,128655075156022),(1323,1603340848152879149),(1324,66527702040612),(1325,7584178270),(1326,901179),(1327,127556637876387),(1328,130855172759715),(1329,66527030845490),(1330,186923151433796),(1331,12986944728737794744345),(1332,3579091739247664095257),(1333,1333127614860410888),(1334,170427993604118),(1335,1387141674136051732),(1336,544988887534764057),(1337,140752589619345),(1338,3468402263757861494854),(1339,770107),(1340,12483436638),(1341,12987016787982040137801),(1342,11363577184513824161817),(1343,4464621025928227291209),(1344,12986944728738600312893),(1346,1387141674270367780),(1347,3121505),(1348,436900847075950624),(1349,436900847075893280),(1350,1950085029682249736),(1351,14698029162),(1352,14698029114),(1353,8121057372),(1354,65289853400927223680278664),(1355,1715904446934171684),(1356,414364154624098345),(1357,25300967516),(1358,8121098332),(1359,230903952162845),(1360,27985281116),(1361,188026622558290),(1362,208913383776309),(1363,208914793332796),(1364,414364154624098340),(1365,188029844250718),(1366,102266795630643),(1367,14832050236),(1368,8120926261),(1369,208914793455708),(1370,1585320401323122713),(1371,3449161),(1372,414365254269968406),(1373,120406254952559),(1374,131956093362287),(1375,3449113),(1376,3449189),(1377,14497259653),(1378,106389051217826614434390085),(1379,170428262178854),(1380,128655343566909),(1381,64079857656636174083702916),(1382,122608365813934),(1383,1540282754305286169),(1384,84633072415181350237290516),(1385,507935),(1386,450591),(1387,1414163272303042586),(1388,104465954169001),(1389,881511234947454604767563907076),(1390,508967238280642608),(1391,119860995194963),(1392,62129789435952),(1393,1121515067961442473),(1394,7382769755),(1395,27985281084),(1396,954846689523851287),(1397,208914457829467),(1398,130857454321735),(1400,208914457829453),(1401,3121495),(1402,3468303168071438483481),(1403,175928370487321),(1404,25300967484),(1405,195720318181444),(1406,188022797328454),(1407,22951977030),(1409,6510043167),(1410,6510010399),(1411,111232612894837719207133231),(1412,208913383727133),(1413,25501859885),(1414,208911236046869),(1415,8121057340),(1416,119860995285076),(1417,1896048432028991524),(1418,65289410679062857581273236),(1419,70125667467947571359850649),(1420,1441205211233746969),(1421,1396149973305188390),(1422,15034171487),(1423,1582171564033141253508066162376710),(1424,1531274456545771597),(1425,1531277205324841037),(1426,193520556818449),(1427,140754200207561),(1428,104575551794423932041486355),(1429,1477290636524396551),(1431,794683),(1432,1153058408301519001),(1433,1153058408100192409),(1434,1589821251701588036),(1435,8855491107651666583633),(1438,6308716575),(1439,6198790602642570936341),(1440,14351949740946371952644),(1441,132506923630790),(1442,7181156399),(1444,10920801280799883444249),(1445,14499546182396724600850),(1446,62266099929281262238433412),(1448,12618009845614470684697),(1449,188022797279254),(1450,1603340846676647972),(1451,106389051217816168939692064),(1453,193520556802127),(1454,1333126515751460900),(1455,136355146301539),(1456,162730472669201),(1457,12544168821175697711129),(1458,1080992568462663776),(1459,188022998605846),(1460,1080992565509873716),(1461,128654940856372),(1462,1585320401322893343),(1463,132506923630758),(1464,1540292101764956239),(1466,1153058407294894233),(1467,123160000020576),(1468,188021991923734),(1469,25501851693),(1470,1480791707594908992810576257269764),(1471,120408737923126),(1473,188022796754963),(1474,23958749244),(1475,103373414390132628451999768),(1476,118780983586204341577580548),(1478,98966449619093),(1479,1333094629511577608),(1480,162731278016519),(1481,1585320401457225760),(1482,1947304454500553425822304321011718),(1483,1441205211032363033),(1484,14352044296198253010978),(1485,128106796474565),(1486,188022797279302),(1487,62266099888742817472839812),(1489,188022797156419),(1490,1715904446934171668),(1491,169880720990261),(1492,3121463),(1493,1896048432028991508),(1494,188022797180995),(1495,1531274456948449348),(1496,1544778657552711748),(1497,3023205),(1498,13624737989),(1499,1333126515751460872),(1500,23690313820),(1501,208914793070637),(1502,1039986902383313778744964022276),(1503,208913719320605),(1504,117279824537075137372094468),(1505,136905372663992),(1506,9445746396616224669777),(1507,940867074396158300518887849988),(1508,7584178238),(1509,22951903239),(1510,162731278016529),(1511,1603343596932210761),(1512,202317723713553),(1513,124836090385375056439066628),(1514,1531270607449530393),(1515,1013430327178862740),(1516,68623058633117540774133881577303752708),(1517,116559507513384),(1518,14056842373115293614154),(1519,1886489421803133326612250664943620),(1520,202317723467824),(1521,24696987665),(1522,2810137),(1523,1544752266052026376),(1524,1042367577930015173592267931652),(1525,1387141674135920659),(1527,188021387845654),(1528,1396146124410445846),(1529,1927017100693637863179502787624964),(1530,1121500773102297254),(1531,229253677752355),(1532,25501802541),(1534,231452701007907),(1535,11953868503369007013954),(1536,122606352302232),(1537,1387163115082653732),(1538,1896074820777844772),(1539,963211045192985788600021024774),(1540,175925081907225),(1541,1607847196761096233),(1542,508966138701971497),(1543,231454445838377),(1544,170980635459634),(1545,209464213651524),(1546,72846340934460285912662152),(1547,3136252770294190981145),(1548,75264524574546076341141640),(1549,15906717853),(1550,959370087072440473),(1551,1121513417821560985),(1552,25502122029),(1553,12483739745),(1554,209463542431794),(1555,1724175665335251888982071854546948),(1556,14124447072712326717601454937149063172),(1557,188021991923785),(1558,67707815720607179921850504),(1560,745527),(1562,11806425146921314607145),(1563,28186607676),(1564,1544748417559986184),(1568,1333127614860410916),(1569,1153058408301404313),(1571,1751954682080706564),(1572,8892375587505420173474),(1574,544994935116832809),(1575,1693489812353597586),(1576,15033475165),(1577,170427993702447),(1578,186922681475101),(1579,1531399800871174173),(1580,66524614721568),(1582,84634547578176125953818644),(1583,8121049148),(1585,208914457731149),(1586,66525956980758),(1588,208914793013293),(1590,8781541991879202373794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472306,get4 s2472306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c41081270a51 0x24f204bc02d005e 0x1ffc01082a9054e 0xe8c2b88582823f) (w 0x2614319895e824f 0x120c49f422583b6 0xd2c06582ca85a7 0xea408f8a3c8197)) (q (w 0x14a606789be86a7 0xe222a2c513095d 0x842105c1150416 0xb2a2bac29103b2) (w 0x31723b5c33f03ba 0x250449e86a901da 0x201c3ff8021147a 0x1240d381168f9f))) (q (q (w 0xea408f86a7147a 0x18d424c83b1075e 0x47e06788070042 0x276424c849d15f5) (w 0xea43e7449d9302 0x75424e83b1075e 0x277c08f82c7057e 0x313a08fc0cf1302)) (q (w 0x340228097060a 0x47a15fc011001e 0xafc3ed87e313aa 0xec41a9411f9022) (w 0x18d41a0849906a7 0x26044ef82c70596 0x193a24ec8070042 0x280410846a7899e)))) (q (q (q (w 0x1f3e0ed82970c2a 0x20d423a872b1059 0xac1fe84590f9e 0x12743e187010062) (w 0x3c1d7878b0b42 0x81c18b8011001a 0x76c04b82b70212 0x314224ec0cf023e)) (q (w 0x1e2c51a849d099e 0x44007800d075e 0xadc0848207062e 0x89224ec11f012e) (w 0x1262112c3af130e 0x1276067847b093a 0x18cc1a083530b05 0x253439682c70596))) (q (q (w 0x76c24e87790efa 0x33c4038021023e 0x11d43e7801e8043 0x133c2d083fd08b2) (w 0x4d4112882d0f16 0x1d3c18b829108f6 0x26b43a387db057e 0x1dac39489df0ef6)) (q (w 0x3c0068021067e 0x25c018802b0022 0x7e06782b70212 0x18a44fd83e71585) (w 0x2d0c2c88203053e 0x1ac00883170b36 0x27da010c5f9008a 0x17e4010802b8b3e))))) (q (q (q (q (w 0x173c2e288350f1a 0x44007800d0b7e 0x1d0441c4021808a 0x3c00689cf0c8a) (w 0x25c15b80210022 0xc43f8892c8063 0x8615b80970042 0x82018c53514b5)) (q (w 0x3c00f87bd0212 0x199200fc00d0022 0x47e2ed8021868a 0xbc16d865b06a1) (w 0x1e340358069005a 0x19143ed89a50d32 0x7c40a83010f2a 0x3c0068097008a))) (q (q (w 0xb4017869b0022 0x29da00fc01f102a 0x196c3a1402d8a6a 0x19143ed89df12c2) (w 0x1d3c0ed83070f2a 0x203417f87870606 0x3c0228097003e 0x3132017c00d0022)) (q (w 0x20c4034c56f0b8a 0x1e543c3874f005e 0x203418382ff0606 0x3c0068097003e) (w 0x2582006c0450022 0x33c112400f974e 0x27ca00fc47b0023 0x169c353402f899e)))) (q (q (q (w 0x75415382c6808b 0x7640e8893a80d7 0x3c429e84bc812f 0x11d42ce83f6857f) (w 0xec41d48938867f 0xd4e1a1866c8683 0x79a24ec52b0aa1 0x19b616b82db0616)) (q (w 0x51234dc5350ce1 0x10bc1dd46a782c6 0x1d0649984b88e53 0x2b2a039c00d00e5) (w 0x342ef4743801a 0x1d3e00687ee8bbf 0xfa020c00d0081 0x34047403f801a))) (q (q (w 0xf6006803c811f 0x211a045c00d0115 0x340464787801a 0x1e2e0068b4c811b) (w 0x2e8a006c00d173d 0xa544a1478d871e 0x6ac28385528f2b 0x118c281849c8a0f)) (q (w 0x1ef615182e48a07 0x24c417285e712e1 0x254c2f547cf86ca 0x15e460147dd8c7a) (w 0xf2c10080408fdf 0x161a3ffc5910b1e 0x249a403c029004e 0x19cc4e3844104da)))))) (q (q (q (q (q (w 0x15362a68c58901b 0x24da408ca0b0cce 0x7ec2c848158bb2 0x1c9c6018582903b) (w 0x53c58f48219582 0x209627584e502fa 0x256c09c82b10e41 0x1abc49386e30d1a)) (q (w 0x2bc0a582790d66 0x254433a843f02fa 0x512359c71f09ca 0x13cc32e818902be) (w 0x1226244848a905b 0x10c6218816f00e5 0x199c2ea833d1479 0x168c4bf448b8cc6))) (q (q (w 0x20d613280729063 0x20e61a6834f00e5 0xb6416a816b1069 0x20d62e085b682d7) (w 0x211e2d483050ca1 0x24de0ed897d0fcd 0xb1a49cc33311ad 0x12aa49fc5830c66)) (q (w 0x1ab4255495181c6 0x14ac2b2888c92a7 0x257e05480a50a46 0x36c3ff835f10f1) (w 0x1ffe05280a30252 0x91444a85ef124d 0x160c2df81d10c52 0xbec0fe88710afe)))) (q (q (q (w 0x1ffc4368acf10f2 0x179c1aa82790302 0x121407586710cea 0x12e42608631090e) (w 0x1f6c3ec89d91356 0xe5c1cf83bf0c7e 0x19c1fd83fd0786 0x29c0518099100a)) (q (w 0x1ab44af883b0152 0x17bc0e889288fff 0x121433885830be2 0x20ec04c88050c62) (w 0x256c2e7857e92e3 0x20142f885ef124e 0xe7c338883b0132 0x26524bec59d112a))) (q (q (w 0x25f41fa49858b16 0x3c40768879130a 0x257c05480a301e6 0x24fa4bec0eb0d5a) (w 0x21d41cf898783b6 0x2244c282ff07ea 0x21c40548087010a 0x4a4060812f0b4a)) (q (w 0x21d24c2c0a3014a 0x126444280e3130e 0x21c042808912e2 0x1ac12249718182) (w 0x17bc071892710ea 0x11ec33888850be2 0x1e341fa83c30972 0x3dc07a8971073e))))) (q (q (q (q (w 0x4a4060898510f2 0x2014044897d10da 0x28c04c8087010a 0x257c41d80a9014a) (w 0x22542d288710d5a 0x26044ec80eb0b3a 0x1f644d587db13be 0x9123c6c7ff0c76)) (q (w 0xe7c3ab858303a2 0x12142f783f50792 0x19c41e18631090e 0x26ac3c684c1097a) (w 0x22543ed87d913b2 0x16942ce863b10e2 0xf4c356895f0ffe 0x20ec05480a3100a))) (q (q (w 0x7445be8a9087eb 0x264402839f0b06 0x276425388811076 0x1ab44af86750fb6) (w 0x167c55e47578c76 0x2224442875710e2 0xb4c5a98631090e 0x1f644d584c1097a)) (q (w 0x1ab44af863b0ce2 0xfd404380850112 0x22342958a7e8eaf 0x1e3627a80630a26) (w 0x1ffe1e1868f0ce1 0x257c49989718982 0x16fc314497d8eae 0x19c44d285e70cc6)))) (q (q (q (w 0x2254295863b0fb6 0x18c289878d111a 0x2a4053897d09ea 0x1d5e3ab83f51102) (w 0x26ac25e86ad12bd 0x221431d847b0fb2 0x25c10a47578eae 0x16540f581fd10e2)) (q (w 0x43443c83e10836 0x2e0c094886d01e6 0xf0c1e280c102b2 0xebc25c84950932) (w 0x28c04c880508f6 0x1e36075883b014a 0x163c1de8397094d 0x1e3444286710bce))) (q (q (w 0x260404486ad12be 0x1f8450c89ad0fb6 0x1d5c31f87d91356 0xad23c6c3f51102) (w 0x15d443842b58d22 0x249c0f581fd1282 0x19c41aa827905f6 0x20ec04c88050cea)) (q (w 0x43443c83e10836 0x4a443680f301e2 0x125424c80c102b2 0x28c23d83af1856) (w 0x45a086c0eb014a 0x10c10b80c106fa 0xbfc438886d12a6 0xbec17a81eb03fa))))))) (q (q (q (q (q (q (w 0xd543f189d501d6 0x26ac08688850cea 0x26043f089ad1432 0xfd43ed88810eae) (w 0x18ec3ec86ad12be 0x3d41708bd286fb 0xb1a348c83b100a 0x1a340ed80ad0552)) (q (w 0x21d40fe8bf710e2 0x1a4443c837d0b32 0x249c35783c3078a 0x20140448c2b0972) (w 0x20ec04c8087010a 0x9e42f3818113be 0x1d5c4d586750ce2 0x257c1fa87db1102))) (q (q (w 0xf1631d87d90d5a 0xe7c03580c10951 0x249c12281d50b06 0x1a4641d8099100a) (w 0x12a443880c10f55 0xf6c44a839f0b3e 0x21d434884390bde 0x214044887906fa)) (q (w 0x9e40c089df010e 0x43444286750ce2 0x1f844d68a191356 0x1f6c4ec88811302) (w 0x1f64356895f07ea 0x18d4318878d0c76 0xf1425a8485090e 0x1ab44af89bb0eae)))) (q (q (q (w 0xdf61538a40821b 0xf161d784fd0ec9 0xebc3068bb30afd 0x19c37943f588ca) (w 0x12d605480a700ca 0x12da348c4fd0cc5 0x173c50e44b78b86 0xd2c58682ca8de7)) (q (w 0x198a3abc9df134a 0x17142c047658bb2 0xbec11082f48f1b 0x21d612483828f57) (w 0x16642c782210b5d 0x254e1af894a8443 0x10de21b84450c19 0x19924bec3450705))) (q (q (w 0x10c39d49858666 0x261e23d86c48e77 0xfec1cf83c3128d 0xc267895f07fa) (w 0x2a4051863b1132 0x168444c40a388f6 0x261c44080a30c76 0x1f1c33140a39536)) (q (w 0x190426d87db134a 0x225433d8899021a 0x249a051c48d0146 0x20ec04c836106c6) (w 0x251e4d589748f8f 0x2c3a4afc44516e1 0x20144a083450bb6 0x28c286850f0132))))) (q (q (q (q (w 0x19cc2fa8a8e92eb 0xafc4ba87c7124e 0x222423d883b0132 0x21c04480a309fa) (w 0x18fc3ec89ab010a 0x175c587497590da 0x251c4ba4995868a 0x25d631f87d908f6)) (q (w 0xdae2f8836b0ce5 0xbac0d0820b03e1 0x1bf44a08bf3124e 0x28f460382ad0d6a) (w 0x82e04c883b100a 0x2b724d0c3331521 0x22244d085cf1576 0x21c04480a309fa))) (q (q (w 0x207c4388297010a 0x25d444c867b112a 0x24b460787f0937f 0xa8c4a48952943b) (w 0x82a518c0cf0686 0x12fc5bc820d052a 0x1e0417583830d3e 0x3cc36a87310e8e)) (q (w 0x21e44d087ed06be 0x226433d8895137e 0x13f4286888912ea 0x21404480a30a1e) (w 0x28e23d886d010e 0x214105c65d0a91 0x15a42918a790112 0x2a405280030fdb)))) (q (q (q (w 0x17c433849758146 0x25042b489270a46 0x31a427a850f0a1a 0x29404c8805146a) (w 0x2604051883b0152 0xafc4a387db134a 0x226431d87d91356 0x2686436847b12ea)) (q (w 0x242b886bf0e41 0x1abc041826f0792 0x12e41ac836101da 0x26433a869f097a) (w 0x9be15f83d31076 0x9bc29186ad0ad1 0x1f644d589471342 0x226426d863b0fb6))) (q (q (w 0x123405480a512ea 0x28c539847b10da 0x1a7e1aa8a1684df 0x18b42cd859d09b5) (w 0x15a429186710bce 0x29413788950d5a 0x29cc24680a9014e 0x11ec35e40a38146)) (q (w 0xa3e147879484df 0x1952356c3451775 0x25ec2b246bd860e 0x134c00180a90d7f) (w 0x2b4a3cac0a50146 0x82c43e497586c6 0x134c2b2879506b2 0x29404280890006)))))) (q (q (q (q (q (w 0x2262105c0a30152 0x12523cac20b021a 0xe2a1d5c50d0756 0x2c3c3f282490d46) (w 0x28f40d783450c7e 0x152c04c88050dd2 0x82c44c89750212 0x269458546e98146)) (q (w 0x28e24d0c3450fb6 0x9b41c4420b8416 0x1bbc3e381af0ce6 0x268434b89410d72) (w 0x20ec04c88050dd2 0x251c4ba81090a96 0x1a8c051847b0fb2 0x199a374c20b0fca))) (q (q (w 0x26fe1a389a18a1e 0x26fc4c083ab0dd1 0x11ec10587db134a 0x28c3ca84d11102) (w 0x82e55087808147 0x1ba633a81810979 0x28c442851300c5 0x2a405287ed00c7)) (q (w 0x163c0fe85ae8f2b 0x13fc4a047ed8b32 0x5642884a398a02 0x13fc4a087c69477) (w 0xd144d286630cea 0x18fc58787db068e 0x19ec44c85c50a6a 0x22442f485f3112a)))) (q (q (q (w 0x22432e865b1112 0x2640438085100a 0x197444447958f2a 0x21404486710a6a) (w 0x1e563ca8a41810e 0xe0c21182490a21 0x269435189af137a 0x21b40d387db0fca)) (q (w 0x131c62c8b0f0c7e 0x131435f4a43821a 0x18c05480a3110a 0x1e5443e8359014a) (w 0x2960aa838480c7 0x26440283591485 0xccc05188850a96 0x18c44c879510fa))) (q (q (w 0x29c33f862c80c7 0x26ea051c0630152 0x196444446bf8a4e 0x21404380890d7e) (w 0x1e5643c8063111a 0x19603280670bca 0x18a4315859b0cfd 0x18c05480a70bce)) (q (w 0x22445e488950ce6 0x19443c835f0f2a 0x19e2e98a3c80cb 0x79a3cac06309c1) (w 0x73416a4879838a 0x15bc34c85810656 0x166c0a648898b8a 0x21f20a6c5cf112a))))) (q (q (q (q (w 0x290633983591482 0x171c5c381ab16ad 0x160435785c90d9e 0x2ac2b785f312e6) (w 0x20ec04c88051122 0x2764520806505be 0x1e7c3ec89ab0fb6 0x2234295863b0fc6)) (q (w 0xd841b1810d00c6 0x29dc4ce887d0cb6 0x424031888d0a56 0x28c2ce888109ba) (w 0x4340318a410bce 0xf0c3f640a39132 0x69435786cf170e 0x119426e85550212))) (q (q (w 0xb7c41d809907a6 0x2ae44a8063111a 0x85c4a086a9008d 0x7ac43882970aea) (w 0xf0c2c785990b4a 0x11ec28385030972 0x201443684cb110a 0x26ac3f089ad0132)) (q (w 0x18ec3f1879f0fb2 0x22342958a410bce 0x11e440810d00c6 0x11743a8824b15b5) (w 0xe240ad83630f8e 0x118c30586070716 0x29c426c8555091a 0x2ac0238109035a)))) (q (q (q (w 0x28c44a85ef0be2 0x264402852b021a 0x26ac3ed89d91076 0x1a8c3f1879f0fb2) (w 0x29042f3863b0fca 0x18c446889900ca 0x2661b18674808f 0x10742ab40a38a62)) (q (w 0x93c1c540ab8846 0x82c25c410d8492 0x6ae295847b0a0a 0x221422ec4cd1785) (w 0x163c2df83c30356 0x2a4053859b0c52 0x2cca231c063111a 0x140e03184d98d02))) (q (q (w 0xf0c44085a10b1d 0x53428281ab0d8a 0x2254281888508f6 0x18c446830708c6) (w 0x19452080470bce 0x1e6c2828552829b 0x163c1e184b90f06 0x18c446852b0b42)) (q (w 0x290402385e708f6 0x22340a6886d035a 0x154a231c88500c6 0x12d434045039772) (w 0xc043ca887d0cb6 0x18c3e985a113e6 0x194231881f0992 0x118e0238a410bce)))))))) (q (q (q (q (q (q (q (w 0x8644b6857d0d09 0x1e743818ab70ef6 0xa5c23285550f36 0xbd22bac043035a) (w 0x40c25383770c96 0xef41cb801b0cb6 0x166c31684b50b1e 0x29c04380850112)) (q (w 0x15d444a80030152 0x19452085e710e2 0x22340a6886d0a56 0x11c231888100c6) (w 0x11c40f80648007 0xf0c2df81aa80cb 0x22542cd858f0c52 0x21c40018575110a))) (q (q (w 0x21b4231888100ca 0x2a4053852b029a 0x11c2f38063111a 0xa8c4a540039482) (w 0x30419582d6808f 0x15cc0dd858080c7 0xebc28286f280cb 0x21e2d683fc810b)) (q (w 0xe141c5826b0531 0x29e0e381e68113 0x2a60ed8c050fe1 0xb620a6c3390cc9) (w 0x30d20ddc0e30612 0xce440041c78666 0x1fc419787f488c7 0x12d60e28594865f)))) (q (q (q (w 0x171e29384f90aa1 0x26a2305c3431509 0x543c546a98a0a 0x1e5600189ec8f17) (w 0x1d3a3cec1fd1185 0xc0098017002a 0x2362382c7050f8f 0xa0411d47ed8d8a)) (q (w 0x20161c88bfe8477 0x20d2005c3950015 0xadc0bf481f8ade 0xd06013834082ff) (w 0x119a04bc027012d 0x172452b44678142 0x20d62e08c0c8b93 0x1f3a19ac2070669))) (q (q (w 0x266433147cf8556 0x1e2e001878a9077 0x65c4aa486d850e 0xfec21483be90e3) (w 0x25244a543f987f2 0x446067811090fb 0x28ca440c1f905e5 0x242a442c1ad140e)) (q (w 0x22364cc890309fa 0x224600180130019 0x45205ec0bd0289 0x173c4784895835a) (w 0x20fe41f88b29133 0x198a4a4c1db1169 0x266623d894b984a 0x27b646382ab1189))))) (q (q (q (q (w 0x281237dc56f0df5 0x19c42728279087e 0x16424f9c7130cea 0x7dc1144a078406) (w 0x290636b8bae9467 0x154a521ca5d118d 0x94c14f4a578eee 0x29ce07d808a94e3)) (q (w 0x1bcc53cc6310d89 0xd9415582ec94ff 0x8340e08b9885db 0x108c0a785c3147a) (w 0xcec58d8321063e 0xccc15589af130a 0x24d43ed8715134a 0x7063f286a30fb2))) (q (q (w 0xa561a282950705 0x2f22e1c27d0c51 0x6c08140bd8322 0x2a162d185909507) (w 0x103e226839b081d 0xc28d851d00e5 0x12bc26183ba951f 0x2ec425f4a918956)) (q (w 0x165443885909537 0x2612438c00305ee 0xb72113caf7044e 0xd4216ec26504c6) (w 0xc41c416f82de 0x7060e0863c9073 0x9144a082a70961 0x2ade13182da9543)))) (q (q (q (w 0x30723c6c56f0f19 0x145c039416782ce 0x164a28bc0030a32 0x14662ce85fb079a) (w 0x2552039c00300e5 0xc02749558006 0x136001804c809f 0x5a2efc0030bbd)) (q (w 0xc00940178006 0x5600180148027 0x5aa006c0030019 0xc218416b8006) (w 0xab40f68a468007 0x10c6127887483db 0x21d633989c71409 0x281616a831305b5))) (q (q (w 0x159a200c4011285 0xd5c0e0461f8c3e 0x2aee319831e8383 0x1ae44938a390915) (w 0xcec33a89c70a72 0x28e61b387db134a 0xcec5ef86b90915 0x17bc4bb433b86d2)) (q (w 0xd9c51c833b06d3 0x165219dc7db134a 0xbca229c59108a6 0x2cd43d3448b8406) (w 0x158a27bc4f7075e 0x19523d3c56d1802 0x28e62d684c9060a 0x92440681551711)))))) (q (q (q (q (q (w 0x74c1c2892d1442 0x9261a187490fe2 0x1876310861d04cd 0x3192310ca811339) (w 0x17d41b64a8188f6 0x2af614d862886db 0x12aa561c9a7135d 0xef2565c4c7151e)) (q (w 0x80c3824447888e 0x10c4b74acf8b22 0x3a403681e692df 0x96c15047438e86) (w 0xf82150c22b0452 0x1d1a1f0c3dd1496 0x268e1998a511346 0x250a525c29715b9))) (q (q (w 0xbf456c4a518342 0x1bd637a86b095a7 0x18b4312825f053d 0x18042ff889084bf) (w 0x291414882188c5b 0x2b761a1838495b7 0x39a17cc0ff05f1 0xc82073c4ad02da)) (q (w 0xce40a68aef8de2 0x1aec2e08c0a95ef 0x2bee06081308d77 0x28ca580ca0b125d) (w 0x10b42b64a3383c2 0x1f744684b0b8852 0x12da586c8d511a6 0x1f7448b44b78a0a)))) (q (q (q (w 0x296c4834b1f9226 0x25ca59ac905165b 0x214c2c34b398ade 0x18ec5e4891a9677) (w 0x245a5a3c94d0fc2 0x12dc48b4b4d8a56 0x12de48e891b1212 0x18aa5a7c52b1229)) (q (w 0x23425abc29f0cfe 0x24c1bb4b598492 0x2dce23d88e896e3 0x1b825bec47b120d) (w 0x5840a246e1854a 0x66c0c984f29703 0x2e262918618970f 0x72a19ac33511a9))) (q (q (w 0x2b043c642398472 0x13cc32c89249717 0x1425ccc19b0326 0xd425cfc3e5072e) (w 0x15925d0c06f00e2 0x10a41e04ba3905a 0x6c3fc4ba787da 0x16623fcc0510782)) (q (w 0x2e7c5d7c2850512 0x2ee642986649763 0x12da5ddc1cd0d0d 0x2e0225bc90908f6) (w 0x2b342794b818176 0xdda5e9cbb10d2a 0x2ec45e98bdf8326 0x2fb62d18c6c97a7))))) (q (q (q (q (w 0x11da5e9c65d17a5 0x23c25f9c3ed0852 0x2fee47788f30fba 0x2ab45fd885315ed) (w 0xe5c2cc4af7961a 0x2541de8598961b 0xfbc1428289161a 0x2f4c0488b810956)) (q (w 0x22d403488c6850b 0x1a627088ef11e6 0xef2144c7f31309 0x2f4e2cc8b0d872e) (w 0x254492828509e5 0x2e660498b98850b 0xa125e9c59d17a5 0xa165cc83771712))) (q (q (w 0x23ba5ccc5e91591 0x2c325ffc4e10ade 0x2e042554c0187ca 0x248c4784c0389e6) (w 0x231a605c8ef11da 0x197414249499292 0x8e011880a850b 0xcd647983351185)) (q (w 0xa12606c6030f8d 0x20e416d42858cb2 0x2d3c2f58912985f 0x5c0c6867d0ad6) (w 0x19cc29585e708ae 0x198c3f88ac10cea 0x13d41aa859d10a6 0xf041f78bb10b42)))) (q (q (q (w 0x1a545cf8ba707a2 0x25ec1cf8285085a 0x1bcc48e456b86aa 0x10b45cd8bae8bd7) (w 0xb6c0344b9f850a 0x18ac12d825d053a 0x7f42cc462b942e 0x24c31585af0c06)) (q (w 0xd541bb83730cfe 0x2ebc5b88bf2975f 0x144c5cf8517094a 0xa142168b9b0ad6) (w 0xd5433f862a96e3 0xa142898517094a 0x18ae2b58b7107da 0x180c53080bf0e9d))) (q (q (w 0xdcc04981970326 0x2dc41da862b06ee 0x10b45cd856b094a 0x16620c9cb9f050a) (w 0x24c329860305de 0x166c1bb83730d02 0x2e6c2b5849f0a26 0x64c5cf8285085a)) (q (w 0xbfc16c41938cb2 0x15ae07988a0850b 0xbfc074462b85ce 0x2c7a5b8c2db05aa) (w 0x14ac4894b1f8a56 0x2e7e2d583ba9737 0x17ae48d856f0bd5 0x2b220c9c65d0325))))))) (q (q (q (q (q (q (w 0x23ca5d7c6671452 0x25343f082890c76 0x241435489129763 0x2492354c91b1592) (w 0x144c1e84bf38126 0x16241018b569867 0x10b427980bd05f6 0xeec03780710852)) (q (w 0x23ba61ac193176a 0x26945d74c3b86b2 0x30d62ce8c34987b 0x10b427980bd0f55) (w 0x30d45cf806f084e 0x2ce447944278326 0x7345cfc3591876 0xc4c5ab82d5142e))) (q (q (w 0x1a460184ab0122 0x2f4c5cf8a168627 0x71400c81450126 0x128c16d81cd03ce) (w 0x13cc1cf80690626 0x10b45d0859f176a 0x14403780710852 0xc4e2ce84270776)) (q (w 0xfc22b81430025 0xdd42c585890406 0x1bc21480bd05f6 0x109e5da83bb09e6) (w 0x624601458b8b3a 0x2b5a50bc4f30aca 0x1c544ef883f0666 0x25242b78582907f)))) (q (q (q (w 0x20fe4ec883f11de 0x23542b785c5126d 0x24de479891b1186 0xb5c41f87db0c76) (w 0x131c2cf883f862a 0x2e840998a170946 0xeec02884f30852 0x1674619839f176a)) (q (w 0x64c1898c330b16 0x238452a88568627 0x2d5e37d88ee8b17 0x276449a858b0f9e) (w 0x1f3e31d87db0fb2 0x23cc48b8a1511c9 0xfb42b14a158f9e 0x20240964b9f87de))) (q (q (w 0x1e1a404c1310fbe 0x254406e884306ea 0x1e1e27684ab00d2 0xa1417981c50fad) (w 0x128c26e806905fe 0x2d5a034c0510f0e 0x27642c5c58b06ca 0x18ec3c3c7db0cea)) (q (w 0x23cc42788e496af 0x148c0348c3596ae 0x64c2ce859f073e 0x80c5e940698626) (w 0x1e2c17d4bd38bfa 0x15045e98013001a 0x148c61a400d8a7e 0x1a40c9839f001a))))) (q (q (q (q (w 0x30ec4ce400d8626 0x2ab44f640699226 0x27b61af88d68627 0xb6a006c6590019) (w 0x1c40f38aad9742 0x2f4c0e28aac97a7 0x16bc1f28599077e 0x1aa43ee8b4e97a7)) (q (w 0x8041cf84b716ae 0x1aa61f285990e9e 0x30fe2918a771815 0x2f4c35480bb09e6) (w 0x1aa634a83d10b5e 0x2e8c2a0853f0029 0x30d20ffc74f03fe 0x150429f8c0d0406))) (q (q (w 0x2ec2798ba38a46 0xe7c3548aad03fe 0x1a541e883ed07de 0x16bc1f2859910f2) (w 0x302a354c3bf00e2 0x19f45cf4aad89c2 0xcd25e9c5af173f 0x14fc3e3820316ae)) (q (w 0x2ab45e985230a82 0xf941cf85990d52 0x1f3a19ac3d10b5e 0x13cc05e84b705f6) (w 0x1a542d783e5073e 0xefc1e889dd00de 0x12de19a85890bce 0x16bc25b89dd173d)))) (q (q (q (w 0xcd619a85e707a2 0x13ca25bca610e9d 0xbec05e810317e6 0x37450a84b70b12) (w 0xe7c255895101ca 0x1aa658f8b4e817b 0x17ac25b874f96ae 0x2fc178874e8f9f)) (q (w 0x17ac2cc87cf0fbe 0x179c35486708bd7 0x13d425284ef0bd6 0xf941f7839f017a) (w 0x21a205ec3350b5e 0xbcc301803d059e 0x12dc2c4845505f6 0x13b425580dd142a))) (q (q (w 0xf941f7839f017a 0x2e7a05ec3350b5e 0xf941f781ff09e2 0x113c49241ff87da) (w 0x2340f181ca896f 0x285c29f86030506 0x1cc0ff8589096e 0x30cc5eb80e501ba)) (q (w 0xee41f683ef017a 0x2f655685af066a 0x16bc1cf8ba3173d 0x2e408d884283ff) (w 0x148c61a82fb05e6 0x7fc2cc84b7142e 0xe7c05e8c3317ae 0x16bc1f683e507de)))))) (q (q (q (q (q (w 0x2f60068193066a 0x46e21685a50775 0x1420ffc47b0d81 0x7dc2cc43358b4a) (w 0x244600808b0c06 0x12ac60180bb0126 0x88c16d43e589e6 0x2fea111cba105ae)) (q (w 0x4cc1118af706b2 0x12de0a688ce8447 0x13cc1f284a30445 0xe7c5da8335084e) (w 0x88e2d28c3f0776 0x148c1f2ca7717f5 0x1442213c39f084e 0x2cec0ad80270496))) (q (q (w 0x28644bc86630cca 0x1f6c3f089d9134a 0x104e20988530c76 0x239442b8365168d) (w 0x13be479891b123a 0x137c1dd84270826 0x152c2468853073e 0x46c19a82230b4a)) (q (w 0x360068193017a 0x3205ec1430115 0x2e401e400d8cb2 0x88e15588e48237) (w 0x222a0efc6f503bd 0xfb42b24335964a 0x9c411a43ed87de 0x23b2192c3250642)))) (q (q (q (w 0x1dd447644138a56 0x296c478442794ba 0x1a42f4842689e3 0x6640c884f28b13) (w 0x17ae28288e88323 0x1c3c3e546a991da 0x23bc0bf88d08deb 0x23c40bf88d28e9f)) (q (w 0x21a606082da8f9f 0x13c643084f111dd 0x2186489877f1209 0x224250ac4c712a1) (w 0xd0c4634b1f81fe 0x28844634b3b8666 0x18ea5a3c6670666 0xc340744ac39586))) (q (q (w 0x24525abc2db05aa 0xc1c3d34b9f8a0a 0x11246014ba38c92 0xb52224c4790126) (w 0x1425e9c8791742 0x122a028c00d0b42 0x2b0442b4ba39746 0x2e8e5d1885a97e7)) (q (w 0x148c29f8541181a 0x1bc2148659142e 0x16842cd8bb50776 0x1440c98c33098a) (w 0x128c3294a17801a 0x2fee5d0868105ae 0x235a425c0951095 0x244a605c8ed13fa))))) (q (q (q (q (w 0x2d3c29588bd106a 0x303634089e709e2 0x3032619c1910205 0x19345fd4c358cb2) (w 0x166c2d1839f186a 0x2ab21ddc5a10776 0x168c1dd8bfb8cb2 0x340288a170b36)) (q (w 0x14611c8014801b 0x2ee211cc1cd0b0d 0x141448243bb934a 0xb6c09282d4942f) (w 0x3632e800c986b 0x238a5cfcb9f120d 0xd7c4704c3f86be 0x312e4dd88e0988b))) (q (q (w 0x1ee62fb87b91779 0x22e2626c35f11c9 0xfd2627c8cb03b6 0xfd62e0856f0bd2) (w 0x314633384230cc9 0x15bc2e28bb10afd 0x19641cf897b1876 0x188c2b4497b8cba)) (q (w 0xbd2133c2670c3a 0x79c41f82db062e 0x1b45658c330b3e 0x1a9c5c081450ff2) (w 0x13cc099865d073e 0x188e2e288ee8c3b 0x22aa30fc61f0ac9 0x2ce447d88bf12de)))) (q (q (q (w 0x1e344a6828892df 0x25bc479891b0b8a 0x20fc0e682fb03d6 0x9b41c1426784ce) (w 0x217c61d88750ce6 0x286435189790d32 0x1f6c3f087e5134a 0x15bc52942898c76)) (q (w 0xa2448d85c5107f 0x131c03982670656 0x18141cf83b70946 0x30ec5ac42678c3e) (w 0x1bec4bc885f105e 0x1f844e789d91432 0x30d449b863b0fb6 0x136c0388ba103ce))) (q (q (w 0x8f42cf82670782 0x2440b8813f0322 0x19740c9839f0c3a 0x13cc099801d0cb2) (w 0x6c1cc882d0c3e 0x187c1f7897b001a 0x6c1cc897b105a 0xbf416b413f801a)) (q (w 0x276437d8068847b 0x29da133c63b0fb6 0x99e13388f3169a 0x4fc32c865d073e) (w 0x27642c58672827f 0x2bda144c63b0fb6 0x1664110821b05b2 0xa243c385e70cde))))))))) (q (q (q (q (q (q (q (q (w 0x30cc3d584ef0c76 0x2e043fc84ab098e 0xe7c2d788530266 0xcac16a8af687df) (w 0x1e1c33789a50cca 0x13bc31d82890fb6 0x166410d822110a6 0x64430187ab0b5e)) (q (w 0x16bc1f780930122 0x197400d8397073e 0xe6427981330cb2 0x6c1cc882d07da) (w 0xf942c48b4e8437 0x86c32c865d073e 0x340c9897b027e 0x59409081b4827f))) (q (q (w 0x4fa090c4ab0ca6 0x7c455421b8b36 0x23ec45f88d1120a 0xe5c00e8bec803f) (w 0xa2650b89128443 0xf9646f850511b5 0xfb629f8541002d 0x180a1f7c2d71559)) (q (w 0x1e4455644db88aa 0x136c5f68b331086 0x7400d85a30d02 0x2182277c3ed072e) (w 0x1fc456086d710ae 0x79c5b8832b0cca 0xf04556806f00e2 0x8842d0839f10a6)))) (q (q (q (w 0x13bc2d1801d0036 0x15b2110c3ed09b6 0x13c2090c4c50242 0x2e8c070884305ea) (w 0x48432484c50a46 0x24400d84c50956 0x2541da83b708f2 0x24404a85470442)) (q (w 0x193424540e18442 0xf040378ba310b6 0x88429185a1174e 0x2d5c556412181c2) (w 0x1c403781e71742 0x4842d083c10b46 0x7400d819301c2 0x86c0068659027e))) (q (q (w 0x11242b2406f8cba 0x19341f740e1898a 0x13cc5c086a71806 0x2fb43c88bfa8243) (w 0x24c04881910c06 0x1b433641218242 0x1b60a28b810d4e 0xedc07085a30241)) (q (w 0x6c4168397076a 0x166c1cc801d0cba 0x20b45d3864681c3 0x2ab43c88bec8243) (w 0x2440c886030b46 0x4842d087f90126 0x13cc32e859b01c2 0xe5c09f865900de))))) (q (q (q (q (w 0x3400d801d0732 0x16841e0400d8326 0x246c137890480df 0x48651088d081c3) (w 0x235209fc83916ad 0x2fcc3f841458686 0x167442980e10cc6 0x99a070c39f0782)) (q (w 0x196432e80e10a26 0x3421684f5073e 0x19646068aac81c3 0x1bc24f85130cba) (w 0x10b4070859b0b46 0x922006c39f001a 0x1be447885f105e 0x129c25780e309b9))) (q (q (w 0x64e28984a681c3 0x285210dcaf31441 0x69c4a142218a26 0xf7c20c846a84cf) (w 0xa9418f439987ba 0x1dc41cc43c18672 0x3f401e43998d86 0xfbe1998a4a81fb)) (q (w 0xeca216c1db0f19 0x57c0da43b38ea6 0x2694444415f8312 0x17642bf418993b2) (w 0x197461d41b58762 0x11ae4df88188893 0x64a053c255014d 0x11042aa41938986)))) (q (q (q (w 0x11e6284876484ab 0x25f224fc34b1341 0x29433344db8522 0x1a8c3ed89a5068e) (w 0x108c2bf40a58fca 0x142c1a3866689bb 0x14bc29889271282 0x9ac13a821089df)) (q (w 0xe22108cb5d0ce6 0x299a13ac09d013e 0x25043b8892708d2 0xd84235446980c2) (w 0x17243508bf888d7 0x14be15e849889e3 0x233a29fca77118d 0x264a2b6c8ed054a))) (q (q (w 0xebc4bc4589857a 0x1244390458b9106 0x236a248c9d913be 0x1ce417545af88f6) (w 0x191e26589508c3b 0x145a326c2bd0b05 0x6cc58a42dd85ba 0x194e268830901be)) (q (w 0x19b652e89db11ad 0x23b23a9c0c90681 0x17144c24765935e 0x1dc65d786a90512) (w 0x145a3c3c2ab0641 0x12bc3eb82d903c6 0x1fe644c86628f57 0x198c33383331131)))))) (q (q (q (q (q (w 0x137620f84dc9033 0x58e130816300e5 0x20b648981ad1155 0x22d2430c44f0821) (w 0x2bba49bc8f10cf2 0xaac199898506ae 0x25ee282899892df 0x1e323a9c0d10ea5)) (q (w 0x71401f497d839a 0x26862698b309333 0x28bc079861d0f11 0xc3426688088c3b) (w 0x97416d480981c6 0x46c3eb4a1784b6 0x144c26284a69497 0x299e32c85e094a7))) (q (q (w 0x1caa556c9fd11d9 0x1952577cb4713ea 0x5840744af3861e 0x2e840b140bb8176) (w 0x58605d82d705b2 0xaac390873112a5 0x2bde5d5824882c7 0x18dc1244b15819e)) (q (w 0x2ce6152897a9663 0x58a042ca790109 0x19ec3284a7988f6 0x228400888e696b3) (w 0x11641f94b71916a 0xa9458a4b818786 0x134c5794ba38666 0x2eae1808650974f)))) (q (q (q (w 0x240a5d8c30d0ca9 0xd645d14b2f965e 0x2fb618786569747 0x195a5f9c4d30d79) (w 0x2fb25fdc4d3061a 0x33c43e4bed89a6 0x295e2958a5690fb 0x11da38ec4870e39)) (q (w 0x236a225c62f0896 0x2382606c8a50dce 0x30945a34047808e 0x27404f838a986b) (w 0xe13280029877 0xef2203c415080d 0xa942314c5988a2 0x203604f880c88c7))) (q (q (w 0x2f1a27bc47b09ed 0x201c2334bc78142 0x11a6592846888cf 0xc8a359c0250d65) (w 0xa8c43e4323964a 0x2c561a18b1490fb 0x2c5a359c47d0d65 0x286a58bc4d108ea)) (q (w 0x286e33d85a708ea 0x216a543ca8714f5 0x1b5c24b4b258a46 0x240c4fe88da98b7) (w 0xa8c1af8b3098bb 0x31865bc83c89663 0x1354633c5ad15e5 0x31b64d58b5298d7))))) (q (q (q (q (w 0xa3a0d4c1a90aa5 0x1852637c50b0a12 0x2fa638c465051e 0x26d207dc0d901f6) (w 0x1b5c51a49b588f6 0xf401f82f698e7 0xdc43c582f698eb 0xdbc4404c7786de)) (q (w 0x22ac2ba88be86df 0x15d6489891911f6 0x1e42440c30515c5 0x2312571c9690f2a) (w 0xa8c58a4c799442 0x1a863508584962b 0x199c33285c50511 0x31f62e288d098f7))) (q (q (w 0x18bc312827f053d 0xa6c0fc822a8c5f 0x217c447894283f3 0x11041c24c7f905e) (w 0x287e1518a1e8883 0x311254dc3af1535 0xc141b74c818b8a 0x19ec2d48bec86df)) (q (w 0x113c226858e97db 0x1654436858e889b 0x32161828ad89907 0x180a643c5e91209) (w 0xa1e2ca858f050e 0x1652644c7751225 0x1642020c03f0082 0x2556641879512aa)))) (q (q (q (w 0x322e47e85e911f5 0x2b042c282bd0c6d 0x321e6438906991b 0x22b4460801111f9) (w 0xa041418590991f 0x9fc13d85908503 0x114422a858e8507 0x265e4cb801488ab)) (q (w 0x2f3a648c2030b25 0xf3c2c74bb39766 0x325618687d09927 0x320a3a1c7430fad) (w 0x23ea64bc44d0736 0x228264cc5e9130e 0x231c47488d71462 0x32764388ad89937))) (q (q (w 0x320a64fc1fd060a 0x180440e4ca1877a 0x13242d6864e903b 0xb9c4e88adc8b5b) (w 0x310e2668c4293a3 0x1cc2651c4c91391 0x1b9c573c33315ce 0x237c47688a9194b)) (q (w 0x247c0068654994f 0xc3416e84cd061a 0xb76266895101c6 0x155c342852d18dd) (w 0x1e643e187230aaa 0xa8c5d2452d88ca 0xa821a9c34306a6 0xef42c7455783fa))))))) (q (q (q (q (q (q (w 0x31be1cd858e974b 0x1e4a654c1fb0b25 0x171448d47938686 0x12de25b88ec9957) (w 0x23ba656cac711bd 0x7941164caf8d32 0xbfc17a422d853a 0x1c7638e87209963)) (q (w 0xfda659c2071409 0x1ec44ab43f7809a 0xe0018ab68f63 0x255e47681351141) (w 0x2ade4398bcd10dd 0x32a265ac31b1205 0x32b44764ca98b4a 0x242462f8904995b))) (q (q (w 0x20762d1881c98bf 0x25ba65bc0350da1 0x23b446f89130b8a 0x32ee1d788fe9973) (w 0x16ea531c2a314c5 0xd45404cbd8466 0xd5c4704a818072 0x3d45bc435791de)) (q (w 0x153a5bcc6b9127a 0x32c22a7c039006a 0x3d45f84cb181fe 0x1ac451e868d16f2) (w 0x2fc62b78a6296f3 0x32fe47082ab11dd 0x236c57481751819 0x15bc608417591d2)))) (q (q (q (w 0x244c45482ab0dce 0x168c2dc4ae991be 0x30462b78c24981b 0xeee31e83bb0fb5) (w 0x1d82660c1af0711 0x17546314bc7978e 0x228450f88c698c7 0x5cc0a48b94943f)) (q (w 0x22dc5608bce8293 0x26141f787f1117e 0xfbe65d890882e7 0x2d425cac5e9103d) (w 0x1ccc1244b518906 0x32ee1af8953179f 0x1fda661c2b7168d 0xd7c51082490412))) (q (q (w 0xe841c142098686 0x4c21d0c343052e 0x39418684cd02ce 0x2c40ab893a82cf) (w 0x1ac42448510998b 0x137415c834b0e42 0x26942b78a290d32 0x27643c681d50b92)) (q (w 0xaa406282c68573 0x2b640fe8870818b 0x7840fa82288b93 0x331e58e855283eb) (w 0x12e436880070791 0x1b0c3ad847b16a6 0xe141468266800f 0x113420842678706))))) (q (q (q (q (w 0xd5455187908793 0x1e0424185250cea 0x1b464f887d68823 0x22223adc11d17ea) (w 0x10444d2830713b2 0x27c62d18c9e8823 0x2d9c48380e30da1 0xc1c3c88bf501d6)) (q (w 0x256c0da84088da3 0x5ec07c86cd0e7a 0x26d45a980b30876 0x1de44a687731356) (w 0x1c4c27284e70636 0x31d418d838d0ee6 0x30407180d9120e 0x149441988630fae))) (q (q (w 0xc1c16f81090906 0x1b42059c4f90822 0x26743b983551356 0x1864179417b8636) (w 0x5ec06082d91332 0x13e41838525120e 0x2cc26c801d0032 0x168c2e440b38a96)) (q (w 0x2ce18380b302f7 0x2bda18dc5a30ca1 0x13ec0d444118686 0x76c2e78c048353) (w 0x740e284528877 0x19e2e8806689f7 0x231444f8b9711ad 0x196c62245d191be)))) (q (q (q (w 0x237c29388dc8c33 0x2a8e1a188008da3 0x2bde464846311cd 0x164431482830409) (w 0x244c2e28ca6972f 0x2c74653c6590cba 0x99a664c8df1376 0x23b43b283330a1a)) (q (w 0x271c56a8b1d0cba 0x1d243f884db1376 0x217441589030b2e 0x22a4079835f1116) (w 0x27fc1868cc89997 0x3336327867b0caa 0x203a1a7c34f0651 0x2dcc517480f8506))) (q (q (w 0x1ccc3c18ac71142 0x22845b9861c945f 0x2b7e23d8ade8c3b 0x97a667ca2f0fe1) (w 0xd7c46e4cd18bf6 0x33561d78a6499a7 0x19cc338853519a5 0x9941a8865d19af)) (q (w 0x2eac00c8c1b16ae 0x166c33d864f098a 0x11cc3174cd98bce 0x11ce16d8c2f069a) (w 0xd3a66dc5c51219 0x11cc05d80e90ec6 0x2fec2dc80190cbe 0x166c33d864f098a)))))) (q (q (q (q (q (w 0x3a40b2819c869f 0x15ac17540bb8176 0x15740ce40e99636 0x32ba0b2c54109e6) (w 0x1cc44d287150f0e 0x297446b447381d2 0xd644f6447388e6 0x59409984730abb)) (q (w 0xb6c1958ba10792 0x150432e83730176 0x7ac0e48cd9069e 0x16542f385fb10da) (w 0x2fec00c81050b1e 0x19ec32784c51756 0x20fa05dc59b1686 0x238446c8a55075e))) (q (q (w 0x179c336410591b6 0x2eac05d8c4882cb 0x2ee2cd867b0b72 0xef4223809519a1) (w 0x193c2678c490393 0x166c33d8bab0b72 0x16e40e480bb096a 0x166c33d864f099e)) (q (w 0x2dcc2b58a9a8177 0xd3e49c833311ce 0x111e339856f1889 0x236c46c83c511b9) (w 0x19742238adf13b6 0x189c2f385f90cda 0xb3c0f38a1704c6 0x193c26284cf039a)))) (q (q (q (w 0x2eac2dc801d0ca2 0xb3e05d859b0cf6 0xebc516832b10d1 0x236c46c8a55020a) (w 0x306c1328b56878b 0xa0c21586270bca 0x276c2f38591040a 0x2b7c167801b078a)) (q (w 0x133c26280bb003a 0x166c5d585b90c9e 0x333c33242658cf6 0x4fc0ba834f020a) (w 0x189c22c85bf1836 0x814141880f0856 0x111c2f3859103d6 0x133c5fd8adf04ca))) (q (q (w 0x7462483c30036 0x131416785b90176 0x166c33d8bab0c9e 0x189c2df8664827f) (w 0x187414187f10666 0x16440f58205145e 0x5942ae8c490786 0x7409f865d17f6)) (q (w 0x13145d585b90176 0x5962cd867b0c9e 0x19740b289390209 0x13142678bab027e) (w 0x4162cd867b0c9e 0x28bc30e87f11309 0xb446b413f8aba 0x196432d813f11ba))))) (q (q (q (q (w 0x81414186270b7e 0x4142fc859103d6 0xf0c32784c517f6 0x16e405d801d1892) (w 0x2ee2cd867b1756 0x3332082c5351739 0x2ec2cd84d71846 0x1a3407b86ae827f)) (q (w 0x30ac2b880ad03de 0x126465681ed018e 0x1b5c39987830c6e 0xaac445885d1056) (w 0x5220b2c8df11da 0xe1421389c704e6 0x1cfc3a4831f0642 0x23b419982ab02ca))) (q (q (w 0x23e446f89031256 0x308c42e888b117a 0x2ec09f81090aba 0x59623d8c5c827f) (w 0x332a0bac47b1205 0x237c4768ae90bf2 0x59409f8c95117a 0x4fe611859b0176)) (q (w 0x59646f8c311215 0x99605d813f0cba 0x2c8c610846b1339 0x205c43b88db128e) (w 0x1e6c36b8a691092 0x154c3cb8799134a 0x2c741328273835a 0x197405d888d15be)))) (q (q (q (w 0x28a44824265827e 0x2ef43f8811e859f 0x10e43bf86b90dae 0xebc27b827906c6) (w 0x325446c899d0eea 0x21dc46d889f11ba 0x9944fe8849102e 0x4fc32e80bb163a)) (q (w 0xc7e4dd88de84cb 0x4fc32e8b1d04ca 0x196c489413f8176 0x229a190ca2904cb) (w 0xa7a1a7c89f0d7e 0x18bc214844b0506 0x35e06b813e878b 0xf140388a170895))) (q (q (w 0x741cb8c48878b 0xb3406b83c50e52 0x132405d859b0ca2 0x334c33a40d7827e) (w 0xf1432e885a878b 0x10ae2f384268853 0x242c1698be515a1 0x237c4548ca701e6)) (q (w 0x13e42958428888f 0x30426484470853 0x133406b864b05b2 0x114a225c0bb027e) (w 0x1f5c43c8473803a 0x192c22582d104c2 0x4fc264859b01ae 0x98c4fd8c4881af)))))))) (q (q (q (q (q (q (q (w 0x114c43c81c504b6 0x112e32e842685a3 0x112c25acb1d0789 0x1334264844709f2) (w 0x11dc0608b970bce 0xf3c0388263095e 0x7462481e7072e 0x166c05d84f505a2)) (q (w 0x235a131c13f0992 0x111a168ca770cba 0x132426682db0182 0x4fc06b82630852) (w 0x166c66640d78176 0x10a632e890c84c7 0x19b2223c9fd11b9 0x13de2f384778cba))) (q (q (w 0x98c30ec65d1845 0x2ec27c84b501ae 0xbaa06bc0d704c6 0xd7c3c487391412) (w 0x329c485426381e6 0x237c45480f305a6 0x98e46f88a904c6 0x18be2cd80bb13fa)) (q (w 0x14ac27c82d111b9 0x2ec2cd82630c5e 0x2ec2828c5c84c7 0x166c4bf8263099a) (w 0x30443b842d181ae 0xb440ba86590512 0x197435483e50556 0x98c26680bb111a)))) (q (q (q (w 0x35e2cd80d712fe 0x804525801b1085 0x212c5668bf50f22 0x2e43a142638602) (w 0x65c5fa40b98fae 0x166c05c89970402 0x1c45e942d18602 0x8043a1801b0792)) (q (w 0x196422682d105ee 0x19740b085c909e6 0x13d406b8301111a 0x1724131859b0176) (w 0xc04446865d0b36 0x1dc2131c0bb01ae 0x163c2f382890f62 0x19641ff803f0736))) (q (q (w 0x2b341bb84f301f6 0xbdc3c882030402 0x223432e830109ea 0xb6427d87d681f7) (w 0x2f7a168cc950602 0xbdc3c880fb0406 0xc044ff82d1023a 0x98c64f888d0cba)) (q (w 0x3ee06b859b0176 0x35c08ec59b193d 0x804649803e84c7 0x40c57182f70bf6) (w 0x98c3ef859b08ba 0xb4606b830101f6 0x22a21bbcad1114d 0xf961bb84f915a2))))) (q (q (q (q (w 0xf9436989ab12e1 0x80407587d70182 0xf961808bf50f22 0x29c11d825705a9) (w 0x17e42ef839b0b7a 0x1f5c072865f1686 0x21c41b88201007e 0x117405d8b1d07ca)) (q (w 0x1f7c168859b0fa6 0x35c18080fb04c6 0x30cc5c38790814f 0x8041cd803e87cb) (w 0x10ac01fc5910b1e 0xb44053865d07ca 0x3ec22e82630fbe 0x166c27a80d70602))) (q (q (w 0x179c22540a78176 0x11345d240d78176 0x1f4c2cd80d718de 0xf9425087aa81af) (w 0x3ee3ef8091040a 0x128432e806d09e5 0x3ec2a387df0f56 0x163c2c88397079e)) (q (w 0x1284279406d803a 0x24c16c865d0d4e 0x266462c83bd05aa 0x1f4c03685910b1e) (w 0x80423b406d8fbe 0x1f4c3ef804108a6 0x19741f2866c8083 0x5c3ef87d70942)))) (q (q (q (w 0x17ec2fe8041003a 0x2ec06b806d0bce 0x1065e1845d0b36 0x237c45486e711d9) (w 0x27f40d6889e80db 0x3ee3cd80d78aa6 0x3ec3c187ff0971 0x2c741e28b1d0906)) (q (w 0xdda07dcb1d063e 0x3ac3eb82d30182 0xd545fa87910402 0x1e6c55f87830cea) (w 0x2d0c37d882c840b 0x1e0c25c83c3158a 0x19d2131c5531582 0x1fc4168c66706f6))) (q (q (w 0x228c453848304c6 0x2c741028553035a 0x11743e9804101f6 0x8162cd80bb014e) (w 0x1f5c64b84a30739 0x1e4452f837118ea 0xb4c25c80eb0786 0x992131c4830fbe)) (q (w 0x23b413187810312 0x3ec102890b14ee 0x29c05d8041163a 0x4745e1845d0b36) (w 0x267451486188083 0x29c3cc89a510b6 0x29c22e804101ae 0x11740208cc90a56)))))) (q (q (q (q (q (w 0x71405c40418176 0xb5456c8bf50f22 0x199c4ce832b06aa 0x1040538799134a) (w 0x2e4506879081af 0x47643882f281f7 0x146444841c58402 0x267c1b78371040b)) (q (w 0x71407d8ad303fa 0x154c0d68a771142 0x2f0c02084d701ae 0x35e2cd80bb014e) (w 0x35c2d78273113d 0x35e05380411376 0x3ee05d80a70641 0x304075898b0fad))) (q (q (w 0x1b5c3c18cb516a6 0x23b40e280fb0fe2 0x35c46f890314ee 0x166c05380bb1376) (w 0x105c23540d78082 0x19d427286631842 0x1c4c4a387f11216 0x23b43b986d70cba)) (q (w 0x5d44958a7714ca 0x20ac42e888b1206 0xb3c3ff89b481f7 0xcac16b80c10cb6) (w 0x166c05380410cce 0x23a45b98a7484c7 0x2d0c1e18a7711ce 0x35c64a8263175e)))) (q (q (q (w 0x98e2cd80a70082 0x153c562835f000d 0x9965b68b9d0efe 0x31743c88ad90eb5) (w 0xcd413c835504ca 0x1e7c5ad8775133a 0x1fc43fa86d70f06 0x325407d810904c6)) (q (w 0x29c5e1804101ae 0x196c47440d78176 0x98e32e8b1c81f7 0xfa132c0d70176) (w 0x172427987d70032 0x58416b826102de 0x179c64a806d05b2 0x29940608a5d1256))) (q (q (w 0x1b5c3998b1d196a 0x240c3b288ed0fe2 0x104132852b0a46 0x2ec06b859b014e) (w 0x1fc4399806c807f 0x29c05d8c230eca 0x10601f8301061a 0x140a036cb1d1375)) (q (w 0x1b43688a55035a 0xc3405d865b069e 0xfc18080410cba 0x10432e8165014e) (w 0x10601f83010176 0x1b642d865b1895 0x30da06bc4c517ad 0x2c42bb4165980a))))) (q (q (q (q (w 0xaec623872082df 0x1a5c365816f01a6 0x93c0ab8421147a 0x11f43df8663092a) (w 0x77a0abc9a51302 0xa8c15682eb03de 0x5be51e8c0706b6 0x24041d7888d14fd)) (q (w 0x99632d88ea849f 0x9ce01f8301027d 0x2882167c6b30ce1 0xc2c01f431f93ea) (w 0xd3e17d87a08643 0x10421adc5a71829 0xd6a1bbc35f0546 0xa8c65d435b899e))) (q (q (w 0xf963b182fa878b 0x105e23a85ab07f5 0xd3a215c5e70b79 0x10221a7c35506be) (w 0x14d441284b9072a 0x130c60a43958906 0xd3e1a786728897 0xd3e1a785e70f8d)) (q (w 0x198a229cc631281 0xd3a26bc50d0b96 0x1e2c00a80171122 0x173c57540138026) (w 0x5e0258086802b 0xe2a043c30105ad 0xc14470434f8c12 0xc403644fb917e)))) (q (q (q (w 0x168c0bf406d8a6a 0x9e433a45038b36 0x3943d345478ce2 0x39e00d80e68aef) (w 0x105e268804b082d 0x24d442784b3018d 0xee407280728967 0x2a2a2d3c4a70956)) (q (w 0x245429281ad09f2 0x16be48788d3115a 0x17dc331841b0ec1 0x1b0c4a087c10bb2) (w 0x219230cc9a5124e 0x12cc352462f879a 0x12ce46288c70626 0x17f62fe85fb0025))) (q (q (w 0x2dba325c4d312cd 0x2dba353c1fd0b3e 0x8ee32d85bd0476 0x8ea359cae7158d) (w 0x1c42ee8629084a 0x14d4427423b8bf2 0x23c04680128bbb 0x26f441484be811b)) (q (w 0x22c046408f9356 0x2362f4891c8117 0x18062ff86010025 0x22aa0e5c1f70395) (w 0x147425546fb8bd2 0x62c2b2451d81ca 0xf2c1da83f28e7f 0x196420785bc8e87))))))) (q (q (q (q (q (w 0x13e45ee8aea881f 0x1d8e4fa86ec8eb7 0x78c1a847658d22 0x1e1e14282d70fae) (w 0x23344858885114d 0x1e2e3d2889c8f13 0x243a3d0c3551909 0x18c3df47a7849e)) (q (w 0x1e6436b89a50dda 0x29dc47840638f36 0x9141d389408f57 0x20a450788dc874f) (w 0x233461888c48f63 0xa544df84528f8f 0x7c2229c7490fe2 0x133c34047df8ae6))) (q (q (w 0xc1432886550fff 0x2f74331480f8b4a 0x6340c582fa905b 0x20fe2628964831b) (w 0x172217cc30305f1 0x210e2cf85c985fa 0x212e0fe859f1939 0x213e22881990025)) (q (w 0x21a6253892509e5 0x26f206fc0df02d1 0x171445f416986aa 0x3a607485d090db) (w 0x23a201ec1010079 0x22a080c8d7143e 0xd6447540bf817e 0x21e629a885a8ba3)))) (q (q (q (w 0x2216466847d1195 0x226a448c99d1215 0x100c200493996c6 0x25965b888e88803) (w 0x1d8e44687631441 0x24bc1a1843b0fe1 0x82615182088877 0x325a4b8c30f0635)) (q (w 0x113c30188610122 0x113c63783c8889f 0x113e4fe88e08793 0x180e46d8c871261) (w 0x22b44718b7d02c5 0xc14290416391e2 0x237c1fa88d890c3 0x239a4ccc8db11c6))) (q (q (w 0x23a447688f107ea 0xfd665f89990556 0x2382301c60311d1 0x133c02749999332) (w 0x27d634085b893db 0x28be1908a1f8b46 0x13cc22683bd050d 0x1564267855b02c2)) (q (w 0xc8432e801b145e 0xc2c41885a30b72 0xf2620583c8850f 0x22c1e4816109e5) (w 0x133c2ad804f1466 0x16e4190865d0ab2 0x1a0418588310b46 0xa1c19085a30b72))))) (q (w 0x24b41a18a9682c3 0x27c41ab8046850f 0x28b43b9856f126a 0x11e067847b1362) (w 0x1abcb691485 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,1067474619869798548),(3,465521898100992247498580796663380750499846),(5,2767335909264548052996),(6,129758010237125),(7,50581494734884),(8,3136315827835799674905),(9,13825851550),(10,208914793373787),(11,75263602201309745218134169),(15,70729982767761952366329962),(16,25502253101),(17,18791727109),(21,132507124555945),(22,745531),(23,140754200305865),(24,7584178267),(29,13423149193),(30,873798943896756375),(31,136905372401845),(32,16712081589),(34,1153058409979584713),(35,5050899403468937591544182376669209),(36,145140367032329),(38,11275534473),(39,13423018121),(40,7600900822769125843102),(45,3252519),(46,925775),(48,15089778950057228369924),(49,1589871835678990421),(50,195720317820963),(51,14315182367881767813124),(52,128657894359146),(53,169328347734036),(54,12214739035),(55,1891640493470105653),(57,13691617436),(65,14942214005766452543494),(66,508960090381525065),(67,1121499673590669460),(68,96725281694003295951323168),(69,13020446866),(70,1117024657037189227),(71,124829634475365300221558846),(75,188186834760201105790816354310),(76,770079),(81,794655),(82,25300549661),(83,136905372377181),(84,1715930835683024937),(85,1585326998728319008),(89,616566681865619821280652697691),(92,64079857656638373778096279),(93,136905372737717),(94,986394981894971547),(95,873787398487720084),(98,1387137824704372755),(99,170428262178838),(101,1387137824704405529),(105,10182836931263069331474),(106,10182981046451145187346),(107,1121520016971964564),(111,66801121355909952204644488),(112,74961665948361060144152757),(115,7969952814328383439000),(116,6491138663699600378402310034276390),(124,10256632915856673923090),(125,129206844031034),(126,873798943896707223),(128,762635144131242374202502119482),(129,86871620378770),(130,188022595952710),(131,100066162565266),(134,175929175679008),(136,10330613577174004998166),(141,106663500767381),(142,127555698352294),(143,3113005),(144,1711496513341702236),(147,195717969240100),(154,1441205211099430937),(159,9187564032778000834728),(162,136351522422845),(164,237708063293524586463538315270),(166,208914457518133),(169,175926021586973),(171,8457992613196173527579866576240644),(174,129660688624812113319378964),(175,10805797016),(176,75264266333642040970387608),(177,72543371434134599782760546),(178,59377654865956),(179,9187437914944326279304),(180,1564763),(181,1067465274222354596),(182,118761551593629),(183,3456721686499507528603201781624180017807278084),(185,579416390875153676116215636027),(186,123159530176595),(189,136901547188393),(191,131952670105653),(193,170427993702431),(195,1531274456948449353),(196,229260523905131),(198,100616455331999),(200,990912328102043799),(201,1013430326977437892),(209,3925084978690034125631330799313099208358150148),(212,12986944728738532925465),(213,59380138156102),(215,10625756950164884652056),(218,195719647109197),(219,188022998654998),(220,123156108116120),(221,959366237774971033),(224,4464621005034888495108),(225,127243058301481241373081635),(226,127555698352291),(227,1441214007125401641),(228,77380144830924873254060200),(229,93469831102627),(233,175926021627952),(239,1541591888941272553707278082113540),(243,94569275629730),(244,98967590576290),(246,170427993628707),(248,1324083581899038754),(249,89471357580218671389024264),(250,70124486763725866201800840),(252,72846340749794557503545480),(255,486442641530585138),(258,8892235962721758331031),(260,27807323231697900381716484),(261,23019225180),(262,175925887361063),(263,22818750469),(264,162730875363364),(269,23019094069),(272,1013430326977274009),(273,1116992771199557683),(274,3136315827835799674900),(275,59380137943065),(278,72846340749793457857699976),(280,1914088669464338473),(284,195724143591492),(285,1085496718383489200),(286,846777347407683732),(288,1342130966160039973),(289,14020939660391073857581),(290,14499438098204019703812),(292,15495544274231052255236),(295,8265123246296462475337),(296,130870204740245898366631972),(298,1585320401457250335),(303,77380144857964063808143528),(305,15033917535),(306,129207246733370),(307,3568225412492302653364547103683238041672007684),(308,21542830140),(311,66526628192324),(313,1121528812594962600),(314,21475344401),(320,15570690219),(321,15570706607),(322,824258248618221716),(323,59377185079332),(324,1053965472334954589),(327,2292105426830165765949484571869188),(330,175929444253741),(332,11216124826914795126824),(335,97318457409704),(336,72544109294885952004866184),(345,6369374840931900075437192479227932),(346,1338782651207984607975840436764676),(348,1032474335071835034255357952004),(351,188021991530521),(352,3023129),(356,1787954343518199842),(359,8457997565258783759677824597884934),(360,208913518264353),(361,22951976982),(366,1121516718034165913),(374,1396148323769171990),(380,7010586999661312336025),(393,102266796671027),(397,140754199969961),(398,3473529),(399,22884876341),(400,136905372377257),(401,7708187188495211196717702544670724),(402,6369414459848786694579663816376346),(407,14056855885013754486809),(410,193529079644177),(411,1387141124380139545),(413,113945427872699460832247812),(415,8892344063958369992840),(416,210470662604424519479910858758),(423,11806425174962216599584),(425,486439340982312980),(427,1080992565913092148),(429,9187564039926101622920),(435,7583785007),(436,7584047183),(437,7583752239),(438,14352066847730554765318),(439,1121499123834806441),(441,12819316918),(442,104465886896278),(443,2029380549884491382788),(446,1387137825039998996),(458,31608786783900062795187224572630351990754033926150),(460,446469076539516715548335977590522587971590),(464,508957339588927529),(466,59377789141040),(467,7971157823259966379557825250639876),(469,1531270608053706825),(473,15052921508301967499330),(477,131957099798588),(478,113263121064130),(479,116561924366530),(480,1414164371814653994),(482,2029380552633270452228),(488,121510263562434),(496,831994842449487004186045874184),(498,100616455241838),(502,1013432526403297454),(503,1117009269243183173),(504,188421),(506,594281949282526205864828125235),(507,70125372288515545213763736),(508,70125667485961969869537416),(512,17780270328602092265278209970992627716),(515,1486237360290619461),(519,8781713157804114108586),(520,18740305784089542979010564),(521,123157785337914),(523,8892344063958369771673),(531,15033909358),(532,128655410675802),(533,1062978718233084015),(534,195720250826793),(536,175929175818285),(538,131954214576300),(539,1657386792527847503),(541,7583735849),(542,959370086870974617),(544,175926021685279),(545,12101564055347712565273),(547,119858982035546),(548,128657558159423),(549,72846340934458636645220488),(550,15570952395),(551,128655075131489),(553,126951710709331490349645828),(554,15571083471),(557,1477234009393668104),(558,1121528812662096025),(559,1585320401457225801),(561,59377587757076),(563,59152836550375828698353982977071194140),(564,32154284995056160291867726638441184718714346455044),(565,7707526122771170947082127952363524),(569,127556771954851),(571,14698332270),(572,25502163021),(575,14499523693536048365572),(576,1878054926387961875),(580,14647124667723489001476),(581,104465954169007),(584,15385025956970049716260),(585,93090719587568061463805988),(590,193520556802128),(591,208912913965085),(600,1387137825644060713),(601,15237848374482419073076),(602,123159933534298),(603,14020534404602452082784),(619,208914390622285),(620,9187559535777523622041),(621,175926021562409),(622,195719647174733),(624,123157383282747),(631,7707555838470048453009705858547716),(632,7181082669),(635,16040812726),(637,9187532492732100952104),(641,136904834506805),(643,1585320401457291293),(648,1947341606001797778061369811271684),(651,121510733455532),(652,132505044328614),(654,1013428677709832349),(655,12987016787981905764377),(656,136903694680233),(660,1387155418031357977),(662,8437762202212549519029837165019140),(663,102761830983068566870712357),(665,2695289),(671,102266661748788),(673,15034212570),(674,1013430326977396884),(675,770095),(678,4464548967234610380860),(679,22951927815),(683,72544109294890900142760072),(686,12483739711),(693,837753097467387927),(694,1008908583192756275),(698,594281949282472145074831310942),(699,5192853998051396081279730057412757),(708,36573142359167619555549221),(709,1477297239432437777),(715,15533230494322266660886),(723,8117540287063193460908),(726,1153058408100339881),(727,8855446081555964035184),(729,1121496923871936648),(737,72846562344937562891083951),(739,193520556793936),(740,127555631227049),(744,119859250413631),(750,6107390007),(751,132507057873052),(752,16108069098),(753,508967238280806460),(757,954865382094250042),(766,16175194270),(768,16040943774),(769,8855491114254105755732),(773,169328482099236),(780,38094489911156171706324259306025926593078125182980),(782,14698332257),(783,72846377827951733141864608),(784,1585320401457348669),(785,128655343591482),(789,93698613893510413106470962),(790,131407411396759),(791,132507124752585),(795,231453774987314),(803,990909029500231833),(805,136905372737689),(806,13134523170631635591189),(809,8301940156211544694937),(822,12483739758),(827,7583948862),(828,1657386792662171689),(833,13135613054937746448420),(834,13577312604388260913200),(835,1121499673590669476),(836,1261037034668236822),(837,414364154624098324),(838,14647012050793696116740),(839,15570878575),(840,208914457780309),(841,14942159955973048942596),(842,14228742341),(843,14794631044877875544068),(844,25502244924),(845,901211),(846,66526762410006),(847,1958079),(848,1715930838233284644),(849,3547457),(850,227055728476210),(851,132506923229353),(852,1008922877246545978),(853,3252489),(854,25502294061),(855,14610172612439680614406),(856,14610163604140780027908),(857,59377587773478),(858,14942204997467551956996),(859,1582216135013560243774555336785924),(860,14351918195407746891782),(861,508967238213476393),(862,1121523865061089433),(863,6510305335),(864,486442641329258546),(865,15089787958356128956422),(866,508957341132669001),(867,3219733),(868,3252501),(871,3252503),(872,1008926175513010230),(875,3449173),(876,25502294075),(877,3088727),(878,3547417),(879,3186971),(880,1414164371814653978),(882,3514711),(883,170428262178841),(884,188022797254687),(886,186923084324884),(888,3121467),(889,62128984391748),(890,3023177),(891,13135613063733839470612),(893,1053925883272618008),(897,3449129),(898,1071984268153307294),(900,3547433),(901,3186987),(902,3219755),(903,3514697),(905,3383643),(906,3416379),(910,126044868703094691049029636),(911,3416411),(912,229254751731762),(913,1585320400450560032),(914,8053252101),(915,3449141),(916,130305551278274),(917,1531277205324603417),(918,3547445),(919,180324806451208),(921,3449143),(924,3547447),(925,10920981438528873594905),(926,3219787),(927,68010268698602297355395223),(928,66526762385478),(929,8560262144832692625603),(934,3984938119419493163028),(935,8855491099960051826794),(936,3219781),(937,25692219556204164505796614),(938,3187015),(939,229251731456029),(940,3088753),(941,3984933620768272171082),(944,1657386792527724585),(945,67707889633648525634347028),(946,59379735502868),(948,3187019),(949,169328347815956),(952,1711496516295360698),(954,901217),(955,15532581899011654688793),(957,3481969),(959,186923486978116),(961,3449175),(963,460569311954187310084207616148),(964,4543799547482372717009709419896914),(965,106392113638554378795974708),(966,23891632164),(968,1121500773102297238),(969,66524010659860),(970,113262516822174),(974,1116993324109987880),(975,3514721),(976,136901479964735),(978,1585320401457348633),(979,8855446081558111010889),(980,544968544220520489),(981,131953878499422),(984,8043600154839678140469),(985,3416427),(987,3481963),(988,4683308956637000057276607498831127397684871172),(990,1396149973036736550),(991,208913316880444),(995,119858982715444),(996,1441184870067265584),(999,1080966177231274096),(1000,136902688047257),(1001,136903493492920),(1002,103915124465826),(1003,828761848514101396),(1006,66528037658692),(1007,1324112719359836199),(1011,169328750534697),(1012,9187311813598091051032),(1014,60453006104531630144766006),(1015,1387168615258095669),(1020,1711499812279124026),(1022,10330505466592283009044),(1023,1157562009539780809),(1024,486421748662026260),(1025,8892393620597372223599),(1026,1459212463790161989),(1027,23891640325),(1028,75263491403740715653734536),(1030,1765445142078300166),(1031,1121528262100967593),(1032,544988887601627196),(1034,195719647043657),(1036,208923316928604),(1038,136904969674921),(1039,1630365194897940554),(1040,1896052830545289252),(1042,3858156880637391879129872562009310750438457350),(1044,981884784526180375),(1046,3984920108869878431818),(1048,136903694655657),(1050,62129588174889),(1052,112162871140533),(1053,1711487719396180065),(1055,1121528813937500373),(1057,132503433552041),(1059,1153058409979240617),(1061,132503500677289),(1063,122608902586519),(1065,16108044397),(1067,195720318378052),(1069,12483739742),(1072,136903694672041),(1074,132507124703430),(1076,579423041886100380084134854810),(1078,128654135631912),(1080,1044940129259937958),(1082,33853833938201710994522118),(1084,12483739739),(1086,3136225748696561000473),(1088,1121515067961434281),(1090,981901279079587892),(1092,1711563583820046443),(1094,123159933780061),(1096,123159932780606),(1098,1261061223655587848),(1100,131953878474810),(1167,972894630655205529),(1168,66527030820914),(1169,7584178273),(1170,128656686538949),(1171,14462598659850004201478),(1172,1582191371073917402547305542893572),(1173,1008922878186094661),(1174,25502253109),(1175,25502294069),(1176,7382458423),(1177,2809977),(1178,3383607),(1179,111230030679463161708249146),(1180,841850007206675450817648435240),(1181,1541626551262151142884897198227460),(1182,14351864145614343290884),(1183,13135468926553383272468),(1184,14499483139698522718212),(1185,1582216129875072045039775274549252),(1186,1947299502135933374493890137161732),(1187,27716632655),(1188,837768498012176421),(1189,486442642000461874),(1190,3481957),(1191,8264952076524132671509),(1192,990910679572979865),(1193,170427993702425),(1194,127557174812830),(1195,96722330548268453457248304),(1196,1630365194897940522),(1197,1769969080590188548),(1198,130857454346403),(1199,188023938105423),(1200,169328750534692),(1201,180325209153541),(1202,524947029810927451741702537269),(1203,136905372737752),(1204,1121496924677259414),(1205,2924665),(1206,12101424440460393652249),(1207,59377587773466),(1208,140754199847065),(1209,66527030706212),(1210,31),(1211,7382720591),(1212,180333329285137),(1213,486442642336030770),(1214,23892107371),(1215,1121523865061073065),(1216,3416405),(1217,202317723713616),(1218,25502253115),(1219,62128581681225),(1220,3514709),(1221,100617462030486),(1222,100063678734341),(1223,3407993),(1224,170427993727014),(1225,544982289659494420),(1226,8121098285),(1227,1085495067370872990),(1228,72544183262027124739326006),(1229,1153058409375244441),(1230,794686),(1231,101167352062102),(1232,1153058408905498777),(1233,436899195795234841),(1234,3416445),(1235,3121529),(1236,8120926268),(1237,3383639),(1238,3481897),(1239,25502122043),(1240,1531270607113986073),(1241,663631),(1242,423388948212531220),(1243,1153058408301502617),(1244,22817710085),(1245,770103),(1246,745534),(1247,25502064669),(1248,8560118013149794607240),(1249,3219739),(1250,1396149973036613657),(1251,647230),(1252,1121515067961417897),(1253,2629753),(1254,3088705),(1255,3449209),(1256,2287643992259903619094),(1257,990910679573176521),(1258,3514649),(1259,17248944225),(1260,3416421),(1261,901175),(1262,1826926),(1263,3416373),(1264,2302073),(1265,1957943),(1266,193520556695584),(1267,1153058408301519029),(1268,140754200436952),(1269,2891897),(1270,1121520016837247113),(1271,1585320401323122720),(1272,16711606441),(1273,68623667174743592405618865853975101446),(1274,9187559540176308314281),(1275,130857454461097),(1276,3121461),(1277,72846488539929276753395888),(1278,794679),(1279,1121523865061089461),(1280,15570165799),(1281,25502294108),(1282,74961259975859206752632996),(1283,130857454461103),(1284,15569764391),(1285,3121273),(1286,1564769),(1287,59377319321622),(1288,23958749276),(1289,15704367109),(1290,1013430876733087897),(1291,99517682000020),(1292,3481929),(1293,9187564045975026213039),(1294,7248191529),(1295,1121528263644455081),(1296,25502122037),(1297,544986138151632916),(1298,1715922041267961876),(1299,117107921231941),(1300,25502244956),(1301,9187523484438033145992),(1302,3984938119419493122068),(1304,46732935602201),(1305,8560118012049813168264),(1306,1531274456545533977),(1307,25300926556),(1308,1121513418693992617),(1309,1947341606001797778061369341509636),(1310,14315015698961427202052),(1311,104465886945430),(1312,1896066026765459524),(1314,175926021562405),(1315,170427993702438),(1316,208914457829461),(1318,1603340297793282121),(1319,25502916715),(1320,12961514535936590303646308439838212100),(1321,1121520016971964612),(1322,128655075156022),(1323,15533743830464765534233),(1324,66527702040612),(1325,7584178270),(1326,901179),(1327,127556637876387),(1328,130855172759715),(1329,544989436686295093),(1330,186923151433796),(1331,16108069083),(1333,1333127614860410888),(1334,170427993604118),(1335,1387141674136051732),(1336,97318457401512),(1337,873787398823288983),(1339,770107),(1340,441399496686362649),(1341,12987016787982040137801),(1342,11363577184513824161817),(1344,8120868871),(1345,107212988154007),(1346,136905170952358),(1347,14056927944257194131529),(1348,436900847075950624),(1350,1950085029682249736),(1351,123709890928812),(1352,8302025742198999892116),(1353,8121057372),(1354,65289853400927223680278664),(1356,414364154624098345),(1358,8121098332),(1359,230903952162845),(1360,534975057619179537808024170889405196713988),(1361,59377185079316),(1362,208913383776309),(1363,208914793332796),(1364,414364154624098340),(1365,188029844250718),(1366,123157785034807),(1367,14832050236),(1368,8120926261),(1369,208914793455708),(1370,1585320401323122713),(1371,162739801882641),(1372,414365254269968406),(1373,11585001168741595570218),(1374,72846562344937562890952873),(1375,3449113),(1376,3449189),(1377,8120926267),(1380,128655343566909),(1381,1013427025690697876),(1383,1071984268153381022),(1385,104465887043753),(1386,450591),(1387,1414163272303042586),(1388,104465954169001),(1389,11807249306751695396872),(1390,175926021627936),(1391,14631469139),(1392,62129789435952),(1394,7382769755),(1397,208914457829467),(1398,130857454321735),(1399,56221691876846539156922393),(1400,208914457829453),(1401,1121523865060974745),(1402,3468303168071438483481),(1403,7379535397977806405652),(1404,25300967484),(1405,7969822190145161461781),(1406,188022797328454),(1407,22951977030),(1408,8121098293),(1409,6510043167),(1410,6510010399),(1411,111232612894837719207133231),(1412,208913383727133),(1413,9445746394416463519904),(1414,113263121064133),(1415,8121057340),(1416,119860995285076),(1417,1896048432028991524),(1418,210468547058099226118329516036),(1419,72846340934452039373889689),(1420,1441205211233746969),(1422,15034171487),(1423,927842140230459543),(1424,1531274456545771597),(1426,14966800566),(1427,140754200207561),(1428,104575551794423932041486355),(1429,1477290636524396551),(1430,1080980465982881876),(1431,123159530078267),(1432,29621708094313620784070660),(1433,1153058408100192409),(1434,1080992567657218132),(1435,8855491107651666583633),(1436,3984938126016764141621),(1437,12483723325),(1438,6308716575),(1439,6198790602642570936341),(1440,14351949740946371952644),(1441,132506923630790),(1442,7181156399),(1443,208919693000796),(1444,10920801280799883444249),(1445,14499546182396724600850),(1446,136354475212895),(1447,131956428636255),(1448,1540284404982013977),(1449,188022797279254),(1450,1603340846676647972),(1452,1121528813937500344),(1453,193520556802127),(1454,1333126515751460900),(1455,136355146301539),(1456,162730472669201),(1458,1080992568462663776),(1459,188022998605846),(1460,1080992565509873716),(1461,128654940856372),(1463,132506923630758),(1465,116560715472954),(1466,1153058407294894233),(1467,123160000020576),(1468,255943100211847720779724360998503375313814477254737924),(1469,25501851693),(1470,131955623329875),(1471,120408737923126),(1472,8560262138234816569415),(1473,188022796754963),(1474,23958749244),(1476,1827007),(1477,28253708324),(1478,98966449619093),(1479,1333094629511577608),(1480,162731278016519),(1481,1585320401457225760),(1482,199019188805706),(1484,1053944574970290237),(1485,128657893703775),(1486,188022797279302),(1487,1080987070099226717),(1488,13758865594),(1489,25691850621316092909371396),(1491,1121523865664954521),(1492,3121463),(1493,1153058409375260853),(1494,188022797180995),(1495,208922914275420),(1496,1121523865061073049),(1497,1661890392088027209),(1498,13624737989),(1499,1333126515751460872),(1500,208923317321788),(1501,1121499673590669349),(1503,208913719320605),(1504,117279824537075137372094468),(1506,9445746396616224669777),(1507,7708226807412688134203926705938436),(1508,7584178238),(1509,22951903239),(1510,162731278016529),(1511,11474154066162370002948),(1512,202317723713553),(1514,1531270607449530393),(1515,1013430327178862740),(1516,68623058633117540774133881577303752708),(1517,116559507513384),(1520,202317723467824),(1521,24696987665),(1523,1544752266052026376),(1524,1042367577930015173592267931652),(1525,1387141674135920659),(1526,1121528813467279513),(1527,188021387845654),(1528,544994384488620085),(1529,1121523865665069209),(1530,1121500773102297254),(1531,229253677752355),(1532,25501802541),(1534,231452701007907),(1535,8634085135079263502435),(1536,128106930692293),(1537,549711876443434445575661502622),(1538,1896074820777844772),(1540,175925081907225),(1541,123157786050618),(1542,140754199945385),(1543,231454445838377),(1545,209464213651524),(1547,3136252770294190981145),(1548,75264524574546076341141640),(1550,959370087072440473),(1551,1121513417821560985),(1553,12483739745),(1554,209463542431794),(1555,1724175665335251888982071854546948),(1556,14124447072712326717601454937149063172),(1557,188021991923785),(1558,67707815720607179921850504),(1559,918837140468826260),(1560,745527),(1562,6862999497235124338738),(1564,1544748417559986184),(1565,21475328017),(1566,229263879389276),(1567,131953610063935),(1568,1333127614860410916),(1569,1153058408100077721),(1570,128655075131455),(1571,1751954682080706564),(1573,128655075131486),(1574,136351656640575),(1575,954862088324022309),(1576,25501999164),(1577,170427993702447),(1578,186922681475101),(1579,1531399800871174173),(1581,1896066026362781716),(1583,1117021364676100156),(1584,103375185223521609693282326),(1585,208914793275469),(1586,66525956980758),(1587,1121515067961319577),(1588,208914793013293),(1589,136902687924377),(1590,227055460065302),(1592,4103490942438335451143823484400086621796483076),(1593,1896066026362544153),(1595,7600918848713849757846),(1596,1711467926039265334),(1597,1711496516295360572),(1598,128654940938292),(1599,579387977797812130688010534940),(1600,128655075156031),(1601,127557174870174),(1603,1080992567657357396),(1604,128657893736554),(1605,1080992566852051016),(1606,127243427452557489923858453),(1607,594271671346753880898440675381),(1608,1071984267952054447),(1610,136902688022681),(1612,8633977008551401062485),(1613,7822257256851179765818),(1615,136904768413865),(1616,1044948376670978206),(1617,1121513418693976233),(1618,59377587773465),(1620,1071967225521758377),(1621,136355146301549),(1623,1711496513743978554),(1624,855784546662342809),(1625,74961259975859206752600105),(1627,193134968324319696343904960528),(1628,8634085135079397130266),(1629,16624685599766690702344196),(1630,60153611234756722313895573175625154594),(1632,792368671343709740955441791000),(1633,208919692279861),(1634,12629004750034642023317240070635831300),(1635,12987516754061333069856),(1641,119858981978175),(1642,186923151433801),(1643,14631223406),(1645,128657491075162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c57b83af008d 0x1bec52e88a0808f 0x23a46438a5c8793 0xf261e488ac8817) (w 0x19741ab840b008e 0x2a8a023c85302c2 0xc4c1ab8559819e 0x203c42983c90816)) (q (w 0x11e0b0865d008e 0x22844548b391139 0x14ac29f4357914a 0x11ec31b856d0e56) (w 0x2cbc47443c98dae 0x15bc2e283570792 0xd5e3b887f100d2 0xd5c1e4c4cf12cd))) (q (q (w 0x11e0b080470cba 0x17141d7847b1919 0x228c12484110ade 0x20f4435880b1156) (w 0x28c452a8aa286af 0xd5e1898357019e 0x2294205ccbb11b5 0xd5c411888310aa)) (q (w 0x23121abc55d0626 0x231c44e8b6b14f2 0x102c465435786ae 0x208c4418855114a) (w 0x7a21abc31306ae 0x2704239840b84b6 0xd5c18281fd0b66 0x168c32e8047009e)))) (q (q (q (w 0x102c4e0404782c2 0x24c447641618b66 0x2664301897b16ca 0x3264644435787ea) (w 0x15bc48c8289120a 0x5ea1abc85306ae 0x19741ab417b861e 0xfd6269852086af)) (q (w 0x19742f3817b0cd9 0x267465c417b808e 0x14ac0ba440b8aba 0x1a442d856f186a) (w 0x4cc27984f50626 0xef41cd840b8816 0xc8459280930b1e 0x5ec2d1865d06ae))) (q (q (w 0x156e023830f07ea 0x102a1fac30f07e9 0xfd41ab8321089a 0x11c32e855b0026) (w 0x168c00984550b46 0x7ec54243578ab6 0x7ec4fb835683f7 0xc3c3e885a302f6)) (q (w 0xc3c2904047808e 0x32821abc4cd02f7 0x13cc1f684550a82 0x294c2898b8d176a) (w 0x2dac25943ed81ae 0x3045a38aa30fd6 0xc4c60184ad09ea 0x27ec32e85bf0e52))))) (q (q (q (q (w 0x4c22a844d079e 0xef458680e68817 0x163c10e840b0126 0xd5c1f686810b22) (w 0x193c29083051062 0x39e0fd80470b46 0xfec236846f0d01 0x87e1e68593043e)) (q (w 0x197427683730339 0x12b40b6811b0372 0x5b60458143094e 0x1fdc39986a301d1) (w 0x12da074c55d0fe2 0x19742ae80e9133a 0x5b41f186290b7e 0x21a2074c64f0d02))) (q (q (w 0x50c07485130a82 0x7dc10e83cb0116 0x4c2c8858f03d6 0xd5c07381fb043e) (w 0xc1441885a30c9e 0x11da073c0470a42 0x39c2f38521060a 0x3a629588de81cf)) (q (w 0x19c20a1c9fd119d 0x5b626289db01d2 0x8a4239829d03d1 0xa9c0e1419d8456) (w 0x28f434681dd047e 0xe2c1b686af0a16 0x2fac5d6845f0aa6 0x1e0c3cf86a306c6)))) (q (q (q (w 0x1fd43fb86750e4e 0x6b449683430fe2 0x3a42b785f50be6 0x227c46f88c511b2) (w 0x205c424887711c2 0x171403741b994aa 0x26941a1866506be 0x6e44c887310e66)) (q (w 0x50c26284c902da 0x1314264816d0372 0x11c1ab81eb03fa 0xc140b0416d81ce) (w 0x13dc2c841618b46 0x7a62fe85928387 0x5b423981610385 0x39c264804f0b46))) (q (q (w 0x161a0b0c04706ae 0xc844fa416d970a 0x168c07384c502c2 0x133457940e7808e) (w 0x7de4fe84fa8387 0x16ca0fdc0e31859 0x1964073421f839a 0xfb60cd895486e7)) (q (w 0x102e12483431625 0x23c2239c65910a5 0xa8c54c44b38cba 0x76c20544b78686) (w 0x13de15188c109db 0x26dc32b88d30b46 0xd7c44988631066 0x27f448a455b91c6)))))) (q (q (q (q (q (w 0x156e471855b09a6 0x238c1af84f711a5 0xc3441988631126 0x23c227bc55b061e) (w 0x1fc454f865d0646 0x260436b890f0f32 0x2e7c5a7877f0166 0x20cc4f384d3122a)) (q (w 0x2ccc48383af10c6 0x13dc1838b7511fa 0x141418f877e8647 0xc7c4d08914863f) (w 0x23f41d7832311a6 0xc1c5998b75120e 0x5ec3e7432389ee 0x1a0448784d30cba))) (q (q (w 0x125415b832309fa 0x251c00344f788f6 0xd843f887eb0f06 0x26f43df835f06c6) (w 0x156e1a1847b0a6a 0x238c2b08afb06ed 0xc3c40780170096 0x156c487865d0f9e)) (q (w 0xebc47e84d50d02 0x218c41984f7073e 0xadc19181091126 0x59432d8852802f) (w 0x76c15b87cf0686 0x241c27bc3571182 0x2cc4044017802e 0xd5c16e803b121e)))) (q (q (q (w 0x2992059c8d3192a 0x325447e83af173e 0x2454059890711a6 0x3ac16940b3802e) (w 0x41c00c87d68ab7 0x19740d981b10f0e 0x3044878131025a 0xebc532849909fa)) (q (w 0xec47e890716fa 0xc3405984d30a42 0x41e00b88d3192a 0x41c54a855f12a1) (w 0x2cc26985210076 0x5c4698c95061a 0x156c09640178646 0xb74071803b121e))) (q (q (w 0x1dcc4d58c95061a 0x234a059c357002e 0x2ce26980b309ee 0xd0c3df8473121d) (w 0x241c3f888d3125a 0xa340d78386820f 0x28f44a086b90dd6 0xccc53b850d0a7a)) (q (w 0x20cc478881906b2 0x1df4351889310c6 0x1b5c3f8811f137e 0x26f41b189f288e7) (w 0x243c444853509fa 0x20c446084730cba 0x2df44a38107061a 0x152c26980b3120e))))) (q (q (q (q (w 0x1dcc084889310c6 0x1b5c3f88779129a 0x1a041914017802e 0x2d3c53b4017802e) (w 0x52c1c8893a8167 0xb2a083c4e709ca 0xa8c27643239852 0x13b65e787bc88e7)) (q (w 0xa1227bc4cd0ca9 0xec404428581c6 0x243c61f89bc8ab7 0x158606083768abf) (w 0x18c4331848f0afd 0x4c2ff8704891f 0x16e623d89468adb 0x1aa22ffc47b0e81))) (q (q (w 0x2c544834603930a 0x234c45688e306be 0x20cc4318893002e 0x1aa61af88c48caf) (w 0x16ba382c0171159 0x640814729802e 0x6e00d81468033 0x22a06cc0d90115)) (q (w 0x50404540db81b6 0x4f609e808a8207 0x9ca045c0dd0115 0xc8409f40dd8642) (w 0x5060128cc4827f 0x41a0a3c2a313a1 0x4f405f4107804a 0x304376413d807a)))) (q (q (q (w 0x53437883c084e7 0x24c450082ec8de3 0xe9a176c7f10e66 0x256c2c0857f03aa) (w 0x1d0637e81f08e57 0x124631886350921 0x1e1e15480c9058d 0x55e4c081570dd9)) (q (w 0x23c23decb3b1351 0xd843394809802a 0x25d44a1480b8be2 0xdb4339480f9016) (w 0x26fc26b8a3d08d6 0x9bc210866289af 0x18fc3ed89a50a1a 0x143c0668a228843))) (q (q (w 0x174c0ec8b54819b 0x111413686b88ba7 0x1eb44c48a64888b 0x7542488bf690d3) (w 0xd5c55a88a09277 0x1b5c27c818711d2 0x18ec47987f50f3e 0x291a4aac7f1139e)) (q (w 0x25ee46b831303d6 0x168c0b086a716de 0x5844aa88ea82c3 0x273c31d88f30e66) (w 0x25ea0b0c8e70fe2 0x178c2f38a8513ee 0x168c0b088f108ca 0x18ec47987330686))))))) (q (q (q (q (q (q (w 0x231c49687f1139e 0x196447545e391ce 0x4341b0894292ab 0x13b24a1c92d15ba) (w 0x206c43d884d0aba 0x2824276497b91ae 0x21ec42688d70aba 0x274646389999036)) (q (w 0x231c39389490a51 0x31a402e846a93b7 0x23c44ed87f10492 0xbc44089e78cf6) (w 0x21344e88bf31142 0x1434463881b10f6 0xc144f3402f899e 0x228464d86550c9e))) (q (q (w 0x123440d887b109a 0x2fcc4cc49d1918e 0x2666463850d13a2 0x1c9c4ed821f0a51) (w 0x1dcc5ea49d1918e 0x92408f846b128e 0x143464d89d10fe2 0x123440d887b109a)) (q (w 0x231c02788e708f6 0x2664269802f1142 0x10ec463402f91da 0x23c42d188b51333) (w 0x249a017c02f0b36 0x1fc44a08783057e 0x5b433285f103b2 0x203a15fc29715c2)))) (q (q (q (w 0x249a407c7f3023e 0x24dc4a085f112ea 0x203c4a6877b0ba6 0x143c286889900ba) (w 0x23c440d887b109a 0x22d4476802f0176 0x274622989268ba7 0x23aa2e9c5d311cd)) (q (w 0x174e2e984fd06e6 0x249c2f3859708a5 0x25d4405866d0cee 0x235c40d887b109a) (w 0x235c2ae856b0cef 0x168464a84cf13fe 0xbc05d88f10ba6 0x2a343d7402f91da))) (q (q (w 0x17c435c80668ba7 0x11941478c710c2e 0x956298825493cf 0xbe24685eb005d) (w 0x15742ad81d3118d 0x17ae01788e906ae 0x86449f83d70981 0x231c4a480c101d6)) (q (w 0x67c54a8131025e 0x17ac183852b0aaa 0xd5c26688b50076 0xf4c476802f11d2) (w 0x6b429585548263 0x95414781311142 0x1c9c3c1879f0d46 0x1f2c3e68ac10e06))))) (q (q (q (q (w 0x206c43d884d0f8a 0x4c602e88ed08ca 0xa5c35186610269 0x1e8c12a89e6826b) (w 0x213445a8761026a 0x4d6232881b10f6 0x155c491881d11dd 0x168c4fe88d7060a)) (q (w 0x1814450804f026a 0x4c402e88ed07a6 0x1a8c26c85ea826b 0xd5c45a82970f46) (w 0x181401788e9026a 0x21344f3413587a6 0x4d412a881b10f6 0x23b4232805d0262))) (q (q (w 0x1684340864e8263 0x239c30281358992 0x142401788e90262 0x1a82098c8ed0a16) (w 0x2ffc65789490b8a 0x19641cf88ef1676 0x13e44758c9f04ab 0x23c42cd80a711da)) (q (w 0x1c8c4a143d78262 0x26943a4879b12ea 0x6b43fe86d5157e 0x133426488a111ce) (w 0xf5c25784a70182 0x21ec4268c9f116a 0x29c46384f51036 0x166c47685090a16)))) (q (q (q (w 0xbc474813111e2 0x13341e288a087af 0x231c40d887b109a 0x158425544d991ae) (w 0x13d440d887b109a 0xbc47480a7118e 0xf5c46b813111e2 0x23c405383d709b2)) (q (w 0x29e01788e90262 0x2f24477806d12a9 0x13142ae896711e2 0x4c601788e9014e) (w 0x22d44b3899911e1 0x29c262813110c2 0x161a1ebc02f11d2 0xafc4a6832b1776))) (q (q (w 0x140427f805d101e 0x23bc32c88eb0906 0x25441cf88a1106a 0x206c43d884d094e) (w 0x173c43088b509ea 0x4c41eb896711e2 0x29c01788e9098a 0x29e0cb8018805f)) (q (w 0x2a0a098c2f312d2 0xc041798969032e 0xafc0f58a6a857f 0x20c445a804311e2) (w 0x1c0c45087d311ce 0xfc44c86630fe2 0x4c21ebc301005e 0xf5c04581318402)))))) (q (q (q (q (q (w 0x19a21ebc301095a 0x15443cc89a51132 0x98428b88eb0a4a 0x128416b82d90656) (w 0x13144768465005e 0x1f4c473803f11e2 0xc0409844a18602 0x1e6c55f81128263)) (q (w 0x3ac021852b14f6 0x7f445a8a0d0f22 0x12bc060808b057e 0x131447684a10262) (w 0x23c401788a107ae 0xc043e988e7007e 0xafc266891e857f 0x59c5d08072857f))) (q (q (w 0xa1460f803b04c2 0x59e18087d306ae 0x168c56984351381 0xb6413081310faa) (w 0x59c027803f05ae 0x1fe2130c3010fa6 0xbc39d8701134a 0x7343e988e711e2)) (q (w 0x20c445a81671142 0xafc13084a3007e 0x95c21543d78602 0x2e841a8893702d6) (w 0x15bc3f988ef0ef6 0xcac44c86f30cd2 0x20c45da83d70d0e 0xe7c13084a301ca)))) (q (q (q (w 0xfc3e988f1057e 0x294212bc02f0602 0x1d841c4815308c2 0x1c0c3bd86a315b6) (w 0x17c43f887f30fee 0x226433987f90bde 0x157445a82970086 0x21ec42684c51062)) (q (w 0x228412b802f1036 0x1f4c473803f11e2 0xafe12b8c0a84c3 0x6841c4426184c2) (w 0x18cc315435186ba 0xf5e01784190de6 0x10c49381ef14d5 0x136c1eb84671282))) (q (q (w 0x302421c83510aba 0x1dec35189370ec2 0x1fdc56087030e66 0x226440c87f10fe6) (w 0xbc40d887b109a 0x152c45088d7091a 0x95c45a88f1052e 0xafc05d82610616)) (q (w 0x98664a855a83df 0x7be12b81ef06ae 0x231c46b802f096d 0x95e1ab88b503de) (w 0x231c478843b1169 0xd5c12b830708ba 0x2a4335425783de 0x166c5b788ef0b8a))))) (q (q (q (q (w 0xbc21d8b3b11e2 0x330a054c1ef118e 0xafe0f788c7005e 0x10044f943d78fee) (w 0x2c64293836309ca 0x255c476828d0522 0x206c43d884d0cf6 0x23c412b88a1005e)) (q (w 0x2fa447344018e26 0x18d42008b270833 0x32c3f887eb0586 0x1a8c62082bf1676) (w 0x7ac1eb87090e5a 0x206c43d884d0152 0x95c45a88c71142 0x1062054c1ef1292))) (q (q (w 0x100640d887b109a 0x100426482550959 0x1fc416580c101ae 0x231c39682bf1676) (w 0x7bc4a482571142 0x2a61eb80a911d6 0x5862f181611131 0x2c640b08a390ab9)) (q (w 0x23b466187f70d46 0x231c12b88a1005e 0x5860f78b3b0152 0x131443083c511ad) (w 0x21ec42680a902c2 0x22840f788c71036 0x13144b340a984ae 0x10457788c682c3)))) (q (q (q (w 0x23b405488e9005e 0x40212ac8a103df 0x259459d8529043e 0x2dcc51a877d0e5a) (w 0x13c12a80bb118e 0x2a4474802f1142 0xbc0208b468203 0xebc3bf86d70fe2)) (q (w 0x134c47680a911d2 0x7ba080c8e70202 0x40426a88a1099e 0x4044b381ee8203) (w 0x166c35e88d683df 0x5ec45a421f8202 0x87c080802f096e 0x231a080c1ef1142))) (q (q (w 0x25ea080c1010082 0x256c58386f903e2 0x1ccc3bd8b73191a 0x1fcc064875303aa) (w 0x10ec1a98aa90fe2 0x213444c8b3b125e 0x23a4017881b10f6 0xb7c08088f10152)) (q (w 0x2ab20f7c2a3056e 0x231c186865509a6 0x157433b41ef83de 0x15ac16f810111e2) (w 0x7be05488e903de 0x404478802f0d89 0x7bc2d088e7043f 0x1bca12ac0a911d2)))))))) (q (q (q (q (q (q (q (w 0x404478802f0c62 0x23a42d088e7075e 0x7be0f782550152 0x23a44738b73043d) (w 0x33c3b1421f8152 0x95e18387d084ab 0x22844748a5711d9 0x7bc46b821f04ae)) (q (w 0x198c3fa879f0fe2 0x2a401781011132 0x22044ff89da857f 0x168447482bf099e) (w 0x235c10f82571142 0x226433187f103de 0xbe054802f0202 0x1efa054c57b0925))) (q (q (w 0x14e404c41ef8686 0x87e1af82488133 0xafe31d89a7093d 0x28f403381dd0b0d) (w 0x2444293891686a7 0x1fc44e7863f0cea 0x10062e288aa87af 0x241220cc5c511f5)) (q (w 0x14f4374442b8b8a 0x12862e289128927 0x176c63f44d98a56 0x20bc3dc45178b8a) (w 0x214c30285c50bb6 0x18fc3388547139e 0x3843058c7c8ac3 0x43c1cf857d01f2)))) (q (q (q (w 0x1ac422d83db0d9e 0x20bc24384c10bb6 0x17cc4a389e5078e 0x142c2b080811366) (w 0x28644ef863907a6 0x1f6433889ab0fc2 0x13d43f1879f066a 0x26943308c7b0846)) (q (w 0x20626c863f0fb6 0xcd40408b5b0ac1 0x128431f87e30f3e 0x17f4314408189b2) (w 0x116e270802e87b7 0x121e06e865d008e 0xfa0abc4fd02ad 0x136453b450b8602))) (q (q (w 0x18a22b5c54b0ac3 0x9f40fc8ca907d6 0x267c0cb80130bfa 0x7f428c859d15b2) (w 0x189c23a867e84fb 0x4c2fe829b0c52 0xc140fe85190b3a 0xac429429b84fa)) (q (w 0x145c075868887d7 0xd541b0853b147e 0x108c4ea86730ce2 0x10043228ab10fc6) (w 0x32ac17e8c7d0606 0xa6c0b8827d060a 0x214c1f585e70b7e 0x214c2fe886484fb))))) (q (q (q (q (w 0x146626c86708537 0x1a6c27a819119b5 0x10ac34a839f04de 0xd6c225833f1956) (w 0x179c429859d0a32 0xa6c07f804d0b1e 0x64613e88530b3a 0x62c4cb811b17ad)) (q (w 0x336c26185130aca 0x167423d84830856 0x3f20c5c85308ea 0x1362137c0ff132e) (w 0x26ac26085230316 0x3ac3228c650fb2 0x13e410d84ba8317 0x197466d85250906))) (q (q (w 0x3ac250856b005e 0x30641e885628537 0x19ec0b0884f067f 0xa6c50d84cf08ea) (w 0x62c655850b18fa 0xf341e5826f009a 0x16742df81910786 0xcfa0c5c27d10a6)) (q (w 0x11d4267867b02c2 0x179c2c683e48323 0x1984511426f8316 0xd841c483830216) (w 0x3c429d84210a2e 0x11ec63285ff019a 0xa6e32287e50d46 0x336c0cf85130ac9)))) (q (q (q (w 0xa7a19fc9bd0712 0xc5c101808b142e 0xd541ba82f505f6 0xa6c21584c3067e) (w 0xa2c32287e50d46 0x644655826f0c52 0xf0c0c5859d0b7e 0x11d413e804d0802)) (q (w 0x1504009419190a6 0x120c17d8cdb0406 0x26ac33a84b906aa 0xf0c0c586450fb2) (w 0x2c2c1df426f8a46 0x5840098c19031e 0x32ac50d84cf0cf6 0x16fc23a819104de))) (q (q (w 0x63e13e804d10a6 0x120c27c821b0971 0x86e32e8cda8323 0x15ac01784d90322) (w 0x1284429850b18fa 0x1841d9897284df 0x12142ed85d9012e 0xcd401a80b50c62)) (q (w 0x17fc54f84c10972 0x27543cf802309b2 0x1f643f189cf1356 0x12841378cab0c8a) (w 0x106413e886d031e 0x3541be40618786 0xbfc363824518fa 0x3e424282f50d9a)))))) (q (q (q (q (q (w 0xd405a83f10302 0x2a7c26084b906aa 0x26ac26c899d0bfe 0x1f6c3ec89cf13be) (w 0x42416f8cab0c7e 0x9f443682570942 0xc1c5ba40b58316 0x3643de40f98cf6)) (q (w 0xdc42b2812b09ea 0x8043ca83ed0362 0x62c2ce82f505ee 0x3e465584d108ea) (w 0x60642983c3016a 0x6c40cd8aaf0ac9 0x4a0c7cc7d0686 0x16fc0c785fd0b86))) (q (q (w 0x32ac26884750b3a 0x23ba0c7c85301f2 0x66e1a185c50f52 0x9740cd81030651) (w 0x4c314829f04a6 0xdd417d82030b1a 0x60417f8c7d031e 0x2d423a80f91956)) (q (w 0x16742df83c300c2 0x62c13e886d10a6 0xdc40f440618832 0x36c1fc40b585de) (w 0x40c05f81250246 0x2d417d82030026 0xbd205ac59d14be 0x128205ac0b518ee)))) (q (q (q (w 0x4961aa818f133a 0x336c06d80bd017d 0x2ac44d284f90ee2 0x2f6250863f0fb6) (w 0x13d42b28195017d 0xfec091898f187a 0x2f423a84d10362 0xc1c1018cab0026)) (q (w 0x31f409282f505f6 0x62c05a859d14be 0xbfc3eb40b590a6 0x297c13e80b501b2) (w 0x145a05ac8530b3a 0x14ec0528383051a 0x1a8c6578a7706b2 0x2ebc21186610fca))) (q (q (w 0x9f443687db134a 0x9cc21540bd82e2 0x197466d80bf0116 0x1f6c4c080bd0206) (w 0x62c2858cab0c8a 0x40e429859d14be 0x163c66d85e70d35 0x48e429859d0cba)) (q (w 0x214c1ad85610201 0x9f40cd886c824b 0x31f409181251956 0x9f405a804d0206) (w 0x17f46488012816b 0x10642ce8061016a 0x197405e406190a6 0x320c34d864519b6))))) (q (q (q (q (w 0x16742c78cab0bce 0x13205ac8530796 0x2d428c835b01f2 0x1841e5858f0bce) (w 0x106413e88530b3a 0x1842fd862e80c3 0x336a030c8530832 0x4420040b595fe)) (q (w 0x336a008c42b10da 0x1714339869b0892 0x6c409740bd8bce 0x4407f84d3060e) (w 0x145a008c3d30076 0x7f42c940f98a8e 0x2f41f541038b3e 0x64410d802e8247))) (q (q (w 0x19ec25084d909c2 0xf4c1e183cf0392 0x31f42cd812300c2 0x2f42c788530a16) (w 0x26d2092c8530b36 0x10ac20080cf09fa 0x644250816117e6 0x31f432e8cdb0a6a)) (q (w 0x2f42c783c30a16 0x420b8c8530b36 0x13840b0842b08f6 0x281c00981710202) (w 0x142c2cd8c7d024a 0x48c05e806110a6 0x19cc2fa85168023 0x273c052806f138e)))) (q (q (q (w 0x1f6c4d28a210846 0x14044a3851680df 0x1d5a05ec4230906 0x2884211851703b6) (w 0x40631e87db134a 0x18d43c984b11475 0x4042dc8c2b12c6 0x108c0378361017a)) (q (w 0x2042a58a21179a 0x26b43ed89df134a 0x25d44d587e11432 0x1002037c63d0fb2) (w 0xf7c21580430442 0x4061e385b91366 0x10ac11087fd0801 0x145c4df815502b2))) (q (q (w 0x108c05e8cdb0202 0x28643ed89a50102 0x25d43f189d50fc2 0x2d205ec63d0fb2) (w 0x2d64d583c70202 0x2f428b83471351 0x286405a89750bb2 0x20431e87d90fc2)) (q (w 0x20bc0218944816b 0x136c13b85f5042e 0xd841c480a50ce6 0x31f405a8077051a) (w 0x26b4351897500de 0x2043f087e50a96 0x21b40088cab0c7a 0x4603085d90246))))))) (q (q (q (q (q (q (w 0x14c2e2885f10e9 0x214c30285310a2e 0x1864e386750bb2 0x1be2ec8b0501f1) (w 0x1f6449a8c5300c1 0xaac1b284a10c7e 0x1860088a550c46 0x1e7c54f8b5b00dd)) (q (w 0x149c27c87e3139e 0x4452a86430436 0x1bc2a5806080df 0x17644ba851680c3) (w 0x1be0088c81138e 0xbac1c480f3035d 0x1bc03f827704da 0x1f643f289350d46))) (q (q (w 0x295464086730c86 0x284c4a086eb0022 0x10c2030c5d900c2 0x190c03087e50d46) (w 0x145a030c0111902 0x271c030807500ee 0x1860088c810bb2 0x320403080a50c85)) (q (w 0x21f452a40618022 0xce40b0842b0022 0x32ac42980bb18fa 0x192c200406f80c2) (w 0xd942b584a100de 0x184655801114aa 0x192c429406f90a6 0x29f2040c0611956)))) (q (q (q (w 0x1df4352872d0af2 0x100406786ed0ee6 0x336c151847d0102 0x2ec215865d18fa) (w 0x214c0088a5502c2 0x184655806f005e 0x1e6c3c18b508103 0x86c0088a550b8e)) (q (w 0x27a205ac4010942 0x12dc43640bd899a 0x31f40088a5512e2 0x184655859b1336) (w 0x2f4243888d10a6 0x1bc0178081016a 0x166c2df862508b2 0x1be42980611956))) (q (q (w 0x128400889fd14a9 0x184655806f0cf6 0x4452a89e310a6 0x18632e802e8023) (w 0x294a037c5011611 0x13840304081801a 0x1fd43cf89ee816b 0x3e617f8c1c817b)) (q (w 0x1252080c3630881 0x3f409641258cc2 0x2c5c1fe839701b2 0x12c0fa847509a2) (w 0x56618481fa825b 0x1fa20b8c30708b9 0xc3c18688b3143a 0x5c4084801108ba))))) (q (q (q (q (w 0x287401f88c482e3 0x6e433841819166 0x13c58e819d03d6 0x58401f87d301ce) (w 0x440b881810b52 0xe4419b8cbc8303 0x9ac385893d0e56 0x2241c587170e32)) (q (w 0x15fc5f581d51632 0x1c9c60287b70d46 0x1fc43f987f71582 0x15bc0d684f1125a) (w 0x20fc46f418b8686 0x16a418588c50316 0x23843028011040e 0x227c424881710ee))) (q (q (w 0xc420c5c18102e2 0x5c40c0818b0082 0xc140fe819c82e3 0x168c4fb41818a16) (w 0xd6414b83828317 0x22c43fb86a31676 0x261401787cf02fe 0x63e3e7802f0b9e)) (q (w 0x23420c8c4fd0415 0x10ec462419b9792 0x196c486419d9166 0x72635486728373) (w 0x168432a84cf0285 0x166c53588d28287 0x179c2cc858f03d6 0x1b9425f86730786)))) (q (q (q (w 0x31c39a8737135a 0x26f4466865d005e 0x3cc021847b0d52 0x50e46281431192) (w 0x233446986590335 0x27f446789bd02c2 0x50c46588c50d52 0x13f43624143913a)) (q (w 0xc440a188b08337 0x15fc0a980668287 0x23242ce88d3052e 0x9142c9838f17de) (w 0x12fc49386b90786 0x26ac4a386a315aa 0x1f6c3ec87e513b2 0xabc0f582770c7a))) (q (q (w 0x7b417586330c6a 0x21cc409884512a6 0x23540e485e70d52 0x19e462889d01e6) (w 0x54e39c87e50c79 0x50c46a88b100ce 0xa04538862880cf 0x7a637388e28393)) (q (w 0x5fc12483050e66 0x20cc431870506b2 0x23020f6c02f1126 0x30416581db10c2) (w 0x1c9c2bf839f095a 0x4434c87f11582 0x7d648c856f098a 0x26435c836d12ed)))))) (q (q (q (q (q (w 0x80e1b08b4483f7 0x21a105c5a51381 0x215a043c0c10656 0x20432a421b875e) (w 0xf5457f4221898a 0x4dc274426b91f6 0x249c3b6895b0812 0x217c04c8c7f0d86)) (q (w 0x15c4318888f105e 0x9ce04c8c7e84df 0x161c0ec826f0a02 0x1d84230826b0afe) (w 0x2b043c1877b0e26 0x23ec3f887f30fd6 0x25d463f426b9232 0x198c08f850109fe))) (q (q (w 0x24342f785f104d6 0x9ae4298919117e 0x9be2d085a30bd2 0x140427f81fb1479) (w 0x20cc4318663023e 0x30c0ae427d9126 0xd1c28081a7026e 0xe8c3578a3d0d1a)) (q (w 0x2640fd81d103b2 0x2b043c68857102a 0x17cc13e87f10fea 0x23f4460890f0bea) (w 0x218c41988930e0a 0x9ac2b7885304de 0x2a1a061c5a10b46 0x57627c86630a4e)))) (q (q (q (w 0x198c3fa879f0939 0x1a1414981a284d7 0x1fcc3fa877b0f3e 0x14ac26685748347) (w 0x9ac27a8289094e 0x34429854b166e 0x30c2d185a10bc2 0x14f40ec8c7e801b)) (q (w 0x143c5648a7702da 0xebc0178c990a1a 0x244c0408c870cba 0x22fc2f885ef001a) (w 0x16842d1891911f6 0x3606188530bc2 0x1cbc3328b7b0281 0x262438787f30756))) (q (q (w 0x1b043d6894d0562 0x2df41d78a2d10ae 0x224c431856f190e 0x20405941418bd2) (w 0x30c42985e10282 0x23f42d188c10086 0x342f487050b42 0x342f480c30966)) (q (w 0x243c2f4890c801b 0x30e53b802e8167 0x2bfa0a0cbe705a5 0x7dc32841d98786) (w 0x1a042f4800d040e 0x10ec45f41f78a96 0x113a0fbc5e903ee 0x1a040fb8b691756))))) (q (q (q (q (w 0x7de2a585e9001a 0x2922137c2890109 0x154c30387770fe2 0x2ee213ec52b093a) (w 0x68463f42818686 0x17542eb834f1812 0x118c03042898c12 0x2b72146c0d70182)) (q (w 0x9420d0c3630342 0x2a840eb8009046e 0x1c441af835909f6 0xa3c0418927052a) (w 0x13fc0d0850118fe 0x2fac144828d0166 0x1fc43fb87270d46 0x17c45b483430502))) (q (q (w 0x223c417885f0bde 0x244c26286550df6 0x2600685e903ee 0x31fc56484ff0851) (w 0xa541c18c0906a2 0x243432e8ac883af 0x8de2ea84ff0cca 0x223c41782730a21)) (q (w 0x9ce1a38bb884a3 0x8dc13986ad04a1 0xa5c0eb8747134a 0xc2c4708c45117e) (w 0x17bc2f880090602 0x131432a848d0df6 0x342f481f71226 0xbac08783888013)))) (q (q (q (w 0x1c0c39986a314d6 0x214c33187f10fee 0x1bec2f3859103d6 0xc044708c450012) (w 0x195418588bf052e 0x17a40fb8913098a 0x10ec5b441d7801a 0x42c56e423783ae)) (q (w 0xd7c1bb8ab904a3 0x1fdc351823709f6 0x240eb8b690242 0x217c00684c50caa) (w 0x244c37d888f105e 0x316a004c5e903ee 0x288434587f10c6a 0x1bec090c0cf0686))) (q (q (w 0x75e5b48009190e 0x1974017885308c5 0x33c0eb84fd121a 0x321c2f486fb16d2) (w 0xd4449341d78012 0x8de14b874908a6 0xbc32e8c310165 0x71e2f488e1038e)) (q (w 0x3bc48680c700c1 0x1ab463f40618a72 0x26fc6318c4b00c2 0x1ccc0e38747134a) (w 0x17c44708c45046e 0x223c417885f0bde 0x17a437d8009190e 0x114c38181f280c3))))))))) (q (q (q (q (q (q (q (q (w 0xa5c04189270dfa 0x1bfc0758c6c81df 0xd5433781f30f22 0x25d404180ef0dfa) (w 0x27fc2678c8b0086 0x17c414b806105be 0x223c417885f0bde 0x75c0048c870df6)) (q (w 0x342f481f71226 0x326427e80b280c3 0x22fc41884cf01ce 0x2464381d700c2) (w 0x262f481f71226 0x134c645826f16c9 0x123400485e909aa 0x24187852100c3))) (q (q (w 0x345d88b688107 0xc1c62283a081df 0x197405984fd117e 0x18407782b70e9e) (w 0x19542f480830012 0x3ba030c00d00c2 0xd5c26688bf0876 0x17a40048061190e)) (q (w 0x5c0fa83108013 0x193c3408343056e 0x186004800d0caa 0x18418283c511c5) (w 0x20cc431800d0caa 0x18600487051126 0x1a0432e81ed0ca1 0xadc03084c50b5e)))) (q (q (q (w 0x1860048017001a 0x1a044fe8bab11c5 0x2400684c516ca 0x1a62041c06116d2) (w 0x2464017833305da 0x1845b489ff11c6 0x197400680830012 0x3bc4de80b281df)) (q (w 0x30fc471870501e6 0x2da4006808313fe 0x1d32030c00900c2 0x2df464587d70182) (w 0x742c783cb0316 0x341808c870bce 0x20e00489190ade 0x155c3eb80c11459))) (q (q (w 0x13c1de83af012a 0x6ac48a84cf1916 0x27fc1808c870786 0x20c48c856f001a) (w 0x4c40308b7d10a6 0x179c2c78009002e 0x5c0b1400d801a 0xb4a041c9190ade)) (q (w 0x20c32e80b30322 0x3cc0308c8710a6 0x24382800d11c6 0x13f451287be801b) (w 0x23c432e80b308fa 0x20cc4318ba30686 0x345b480cf1126 0x18464380090e0a))))) (q (q (q (q (w 0x3618384f68013 0x25b428f80c1144d 0x2754387879f022e 0x18602181ad08ca) (w 0x2ce07880ed1251 0x24604a80910a91 0x1bb204ac65b005d 0x103a043c7bf010e)) (q (w 0x724077c29f00e2 0x64632c8b1c82c7 0xa9c39383231041 0x2aa43f885db0552) (w 0x76c1a18a21143a 0x15445c08b9c838f 0x27fa0ebca65073e 0x22b20f6cbab0ffe))) (q (q (w 0x2bc4ad41e983d2 0x10220fac6f30936 0x1cf40fa84150752 0x151c2f7817d124e) (w 0x1fc436b86710cea 0x7d627385cf0cc6 0x7de2ec8a110369 0x335a11bc65b0011)) (q (w 0x16840f6826f88ee 0x240461888da84e7 0x14d432d885a8503 0x209c44389d08513) (w 0x334c46e88290b2e 0x25d4144828d90b2 0x32542d081ed0502 0x17bc2f880090bce)))) (q (q (q (w 0x9cc004865904e6 0x197432c808284e7 0x7b413980838abe 0x196400441ed8b42) (w 0xa06004867084e7 0xa262458b1f05e9 0x207c2dd85ed0465 0x1ac4388868d0722)) (q (w 0x185a14dc56f0d6a 0x3192158c63b0eb2 0x25c3aa80ed18c2 0xbb612581df147a) (w 0x26940a686590021 0xc1e2bc814c85df 0x258418384830e41 0xbbc44389df054a))) (q (q (w 0x173c15842ef934a 0x173c431871c8563 0x28f44b081bd0af2 0x277c1e082c5004a) (w 0xa9412182ef0672 0x1c541ac86e1029e 0x26944968a210846 0x22343e983bc860f)) (q (w 0x189414f867b043a 0x1c411d842504f6 0x19641cd840f089a 0x17e45b78b430b7a) (w 0x8bc18380110b36 0xd6451085bf0782 0x87638a89a5125a 0xadc3f38b3f189d)))))) (q (q (q (q (q (w 0xce415282c512c2 0x9ee22a83ec8477 0xc1e43388371251 0x2582120c2410781) (w 0x5f4120432393be 0xc9405b813b00fe 0x1b8c38a82a50d32 0x9c35a87110d2e)) (q (w 0xce4333842305de 0xc8c4d2814d049a 0x53c2bc872109c6 0xd641e086e1037a) (w 0x199c1918715054a 0x1fe4d2814d0672 0x75a05bc0dd143d 0x2a3c4e9413b963a))) (q (q (w 0x18b417b407380e6 0x173c449414d8b32 0x1f8450c89790b3a 0x224a0bec57d0c82) (w 0x1bdc43f859d0ec2 0x45c43580e31106 0x27644c0877b13aa 0x19043ed87e10fc6)) (q (w 0x30404d809d0142 0x1964443417d82fa 0x30ea0ebc49908fa 0x906195863d139a) (w 0x734120817d05b5 0x1f844d68ab716c2 0xe020bec2070c7a 0xf0c1ef87670d46)))) (q (q (q (w 0xcac1aa8197029a 0x1a1c5fa830112d2 0x27c04d809d0142 0x220c1d781d6829b) (w 0x1b7408b886b01c6 0x2743af87671302 0x45a0ebc0c10136 0x21ac30882c18582)) (q (w 0x220c2cc855b0bce 0xf7c1d7857d0786 0x28406081d712f2 0x53404f809b013a) (w 0x2b820ebc87f039a 0xf7c1e185990bce 0x21fc04f809b0142 0x45417183808647))) (q (q (w 0xc8c3b386dd0d46 0x75c16c830d10d6 0x224c04f809b013a 0x7340a688770b36) (w 0x53619585a110fe 0x5340e681d705b5 0x27c04d821716c2 0x16842cd8893040e)) (q (w 0x2f420a6c17d112e 0xf7c1e185990bce 0x1c1c381870f0f8a 0x224c04d80a1029a) (w 0x225c2d0887f0b36 0x1f145f0414d82fa 0x5340f582170e06 0x224c04f809b0142))))) (q (q (q (q (w 0x5360be88970b36 0x2f8a0ebc65b10f5 0x53455b87030f8a 0x225c2cd8893040e) (w 0x13142c5414d82fa 0x14cc4bc417d90fe 0x2f4216cc87f075e 0x1c0c3bd82171402)) (q (w 0x27c04d87490e96 0x5345b742e3829a 0x27c04d82128647 0xbbc0eb421383b6) (w 0xc8c0f582130e02 0x7ac5b7421390e6 0x173c60787c485df 0x185c43982131126))) (q (q (w 0x28410988930b9e 0xccc0eb4213813e 0x2ec44982e31876 0x197444342e38426) (w 0x1b6400a887b0647 0x173c30b87c3134a 0xb8c44580411126 0x84e109809f0142)) (q (w 0x1f844d682ef042d 0x225c04d814d0c7a 0x224a0a6c09f0426 0x1f843bd814d17c2) (w 0x225c04f80a10c7a 0x284158414d8426 0x90416d4213813e 0xac61958c3a842f)))) (q (q (q (w 0xbfc43b835f04e9 0x45c43582b105aa 0x1f8c3f289d50d46 0x30404d809d0c76) (w 0x2ecc30a4217842e 0x21fc44188930012 0xc343e880e3007e 0x1d463f809f0142)) (q (w 0x1e402b807700a6 0x53410b889700aa 0x2842e08612807f 0x27416042b1813e) (w 0xfc43580c10136 0x181400482b0807f 0x1dc029807518fe 0xac602a807900ae))) (q (q (w 0xac615880411125 0x85c44b814d007e 0x1d2c3bd82b0807f 0xfc16d832b1876) (w 0xfe0a68217112e 0x17141a182691875 0x1dc029807518fe 0x21cc02a807900ae)) (q (w 0x1e3201fc14d007e 0x31fc5b0870113b2 0x15c03b805300ea 0xfc0e6805500f2) (w 0xed4253403f829a 0x1561a18c3a80a7 0x15e29589eb0aa9 0x38c0dd81e51595))))))) (q (q (q (q (q (q (w 0x1de16c888280eb 0x4b403cc2131125 0x1e2096c03f10de 0xfc437812d0b56) (w 0xfc437807500ee 0x274050805680ef 0x278408a40579116 0x30412082d680f3)) (q (w 0x19143f189d5022e 0x21bc17e809b013a 0x15a04dc86b007e 0x21bc17e809b00ee) (w 0x1a8c02a4057807e 0x15c439863f0fca 0xd7c4e5827480ab 0x62a02ac05510ee))) (q (q (w 0x26f4191405784fe 0x2b743a3821d10f6 0x15444b809d06be 0x222c3d0899c80ef) (w 0xfc437807710ee 0xa8204dc055112e 0x19ec0278a2b00ae 0xc6c04d84d3099e)) (q (w 0x21dc182886103fa 0x15444b85a300ee 0x185a02bc03f10de 0x133c2e7817d0dea) (w 0x168c4bf809f0142 0x15c43983211126 0x15444b803f10de 0x223c1b281d680ef)))) (q (q (q (w 0xd545698a5b10ee 0x1dc445852b133a 0x15c43983211126 0xfc4378055112e) (w 0x1562868b20807f 0x15e27e89750519 0x240203bc52b119d 0xb845ec409b8f12)) (q (w 0x3d42dc86750a8e 0x27601f89ab16a6 0x27e32086db1795 0x1302050cb8f1081) (w 0x3d629580350072 0xcc01a81ad00f1 0x2124507884480f3 0x4b601a88611062))) (q (q (w 0x153a050c8610141 0xebc1ee875d1356 0x53642a80330072 0xd0c3dd86990bed) (w 0x2a7c4228bf91282 0x1e6c22f87750082 0x13043c08783134a 0xd43fd80390a56)) (q (w 0x58442e807d00f6 0x1ee01f814d10c6 0x286403d83d31655 0xe401a84c10f0a) (w 0x5f6535884080fb 0x1f442e84c510c2 0xdc0198af51092 0x1e144d6807b029a))))) (q (q (q (q (w 0x1f601c80350982 0xcc262883102f9 0x62e03d814d006e 0x21140c58b2b10b9) (w 0x1e144d68a1900fa 0xf4c01a80390982 0x299c110407d80f6 0x1d9c36e81128317)) (q (w 0x35c1cf80c107ba 0x14ac42c885d14a6 0xd401c807d0a6a 0x1a6a03ec14d0066) (w 0x21640b380d7846e 0x10ec42282dd0ab6 0xd5c420860507a6 0x1ec03e883d029a))) (q (q (w 0xf2421d886280f7 0x1f603d88511082 0x211403e889510b9 0x132400689ff107a) (w 0x168401980351472 0x1f6369807b10a2 0x44441e84d50141 0x214401b8033006a)) (q (w 0x215436986ff00f6 0x225441e407d80fa 0x217403e8845192a 0x1ec4288033006a) (w 0x173c431407d8da6 0x27fc42283c9125a 0x21442d0807d099e 0x144203ec7eb00f6)))) (q (q (q (w 0x10c421186e50a9e 0x51c39b853502aa 0x26444dd8a21125a 0x1fac01b80350ff6) (w 0x28601f835f0e8a 0x2ec4e4817d10c5 0x152c26780a1108a 0x1ec42880370066)) (q (w 0x28603e88490dfe 0x44601980351129 0xba439b86e501e9 0x20f464a88450546) (w 0x2124050885d0222 0x214401b803500fa 0x215203ec6d300f6 0x28603e89ab0a9e))) (q (q (w 0x21144ff8a6d1091 0x173c09688410876 0x133c050816110c6 0x21442d08037006a) (w 0x1ee03e893500f6 0x217403e89ab01e9 0x2a04433407b80f6 0x2b3a03ec85500f6)) (q (w 0x7f42ca40a18bfa 0x3045eb41118b4a 0x275457f811310b2 0x130c3ec87e31356) (w 0xe403c885d0c7e 0x219c03e8033006a 0x21c4144412d80f6 0xf34096883d0606)))))) (q (q (q (q (q (w 0x4460fe85a50222 0x144c2b281190951 0x21742918859098e 0x130457f839f08b2) (w 0x26ac1ee83df01ea 0x18ec3f087d91432 0x219c01980350072 0x216208cc07d00f6)) (q (w 0x1f401c8aff0a8a 0xf74089839f0182 0x1f8c50c89ab13aa 0x191442e87e10fb2) (w 0xe408c883d00f2 0x4444288033006a 0x48a08cc07b10ce 0x15a433e892d0d4e))) (q (q (w 0x2bfc29188590a26 0x45422c819f0982 0xe403c885d07be 0x269403e8033006a) (w 0x26ac3f08a190fb6 0x18f43f189d50fb2 0x1ec433811110a2 0x20f4181899e80f3)) (q (w 0x4644c5884500f2 0x21140e6828480f3 0x1f844d68b91042a 0x219c01b80330c7a) (w 0x2142088c07d00f6 0x12bc261839f07ba 0x2164060851317ae 0x28644ea84830226)))) (q (q (q (w 0x20f43f087e3013e 0xd401c81110c8a 0x1e4420807d0066 0x3d2019c07b10ce) (w 0x219c019885d1266 0x54c175403380f6 0x212401b803506be 0xce03d88670066)) (q (w 0x1fac3898a5b03e9 0x11f42e7882d0cc6 0xd601f803309fa 0xde48784fd120d) (w 0x169a01cc22311e5 0xbca03cca8f0986 0xfda03dc2f7014e 0xcc15a407d89a2))) (q (q (w 0x29e3018662813f 0x250207ac03f1479 0xfc3584111807e 0x46601f86b4822b) (w 0x1b0a091c03f0d2d 0x1ae2096c033007e 0x1aba0a3c03f0066 0x249a0a6c033007e)) (q (w 0x24f20a9c033007e 0xcc346417d8066 0x75e01982448377 0x14420fac0330d25) (w 0xcc35b4213807e 0xcc4ad4217807e 0x8de0198b408447 0x2f02120c03308fd))))) (q (q (q (q (w 0xfc5f44245807e 0xfc1a042698066 0xfc04b42758066 0xcc40640978066) (w 0xa36019848884ff 0xa86019803f1049 0xac601f80331541 0xad6019803f13e5)) (q (w 0xb0601f80330675 0xdb20e0c03f0381 0x311a16ac033007e 0xcc12442d78066) (w 0xcc43a4249807e 0xcc1cc42d9807e 0xcc27742dd807e 0xfc23542e1807e))) (q (q (w 0xcc23442e38066 0xcc01f8ba285e7 0xcc01f828e85ef 0xfc0198b30851f) (w 0xc9601f8cb68647 0xcd601f80330a59 0xcde019803f16f1 0x5220efc03f03bd)) (q (w 0xf120a4c033007e 0xae219cc03f0066 0x99a15cc03f0066 0x1042133c033007e) (w 0xdda19dc033007e 0x309a19fc033007e 0x5ba1a0c033007e 0x1a0b7c033007e)))) (q (q (q (w 0xe52003c033007e 0xb3a1a7c03f0066 0x1862167c033007e 0xe9a1a8c033007e) (w 0x135a1adc03f0066 0x8221b2c033007e 0x102a104c033007e 0x13b21b6c03f0066)) (q (w 0x11ca1bbc033007e 0x41a1bec03f0066 0x1112083c033007e 0x1caa1c0c03f0066) (w 0x203a1c5c03f0066 0x68a1c7c033007e 0x71a0d1c033007e 0x7ea0e3c03f0066))) (q (q (w 0xd4a0fdc033007e 0xfc0594353807e 0xfc0ab40b38066 0xfc10f41578066) (w 0xcc14d421f8066 0xfc176429b807e 0xfc18342ed8066 0xce019809c807f)) (q (w 0xb4a04ec78105a5 0x51c07a43079872 0x28c44de88cc872b 0x5f407a439986be) (w 0x47c4df80f482fb 0x17342e580f48737 0x236046891a8743 0x84a1d3c0110cc5)))))))) (q (q (q (q (q (w 0xece20f83ab82b6 0x2fa046c0090119 0x22c25540bf85e2 0xed61c080f485e3) (w 0x4a60d88a730251 0xe861d082d50ce1 0xefe45388270671 0x243a1e0ca03121d)) (q (w 0x48446689870642 0x173c1978662878b 0x242c58e8321121e 0xf1447b89c9099e) (w 0x20c2090c121119a 0xfd4453432f89a6 0x123412743c58242 0x31ac47b424f878a))) (q (q (w 0x93e09088a7049e 0x3352042c08511ed 0x233451087f10dae 0xf1e127890f0642) (w 0xf1c47b84d50275 0x1fd436b87830f3e 0xc844668a210fe2 0x229c127890f0b52)) (q (w 0x4861e2890b0242 0x242c23285cf04d5 0x4844808ca311ee 0x1314290413b921e) (w 0xc2c09089010276 0x944507413b8642 0x218446e8cd3067e 0x1a8c4eb890b098a)))) (q (q (q (w 0xd5c45383c10fee 0x48448088270b9e 0x93e487813b119a 0x70c45381ad198d) (w 0x242c51087f50f3e 0x240412785a90cf6 0x4ee09d88cd0242 0x194426283050969)) (q (w 0x484480813b0c9e 0x168c32741218b46 0x1ec4466413b898a 0x243c2e7883110c2) (w 0x242c262813b0cf6 0x4ee4f884470212 0x4ee09d8357114d 0x2fb443083bf11b9))) (q (q (w 0x233409d8121111a 0x28c446e424f8642 0x93c267804f0302 0xc845f688cd114e) (w 0x4ec090888d1202 0x9d44d841818b46 0x143c4538beb0a52 0x1c9c36b83431202)) (q (w 0x4ec090892f0fe2 0x168c5d38181121e 0x93e09d8121111a 0x179c2f885b300ad) (w 0x1dec5aa860f039a 0x174147838f129a 0x133c47b804f12ea 0x93c466832f1062))))) (q (q (q (q (w 0x2404287850d104e 0x4ec090888d0b46 0x13e0c0890f0b9e 0x26a02bca5d005d) (w 0x2b7c446868101ba 0x152c2468651163a 0x26a090c2570b42 0x95c0908301111a)) (q (w 0x152c58e848d15be 0x1e9c06e88cc8137 0xebc246854b063e 0x21204dc09b11ee) (w 0x152c446890f03da 0x824466813f091a 0x237402788bb104e 0x12342a5888d0136))) (q (q (w 0x26e491890c810b 0x156a090c5ef02a5 0x2c0c0a3413b82ce 0x4ec45381a3048a) (w 0x2c743ba83670bde 0x152c45d8827005e 0x13c2e780851202 0x233404d865b11ee)) (q (w 0x1814340843b164e 0x24042a5804f1176 0x104487409b810a 0x287204dc09b0277) (w 0x26c466865b19b6 0x138209fc04f1176 0x13c09f802f0136 0x1fcc496409b8a96)))) (q (q (w 0x13c45d842d129a 0xa6a09fccdb121a 0x137446e83ab0902 0x1e34331830103a2) (w 0x2b044d287b30312 0x1f143e18345068e 0xa5c41a867915c2 0x209c05d890f0012)) (w 0x26c485804f1176 0x24342b78cdb0632 0x4dc13f119a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(1,1067474619869798548),(3,6936816842868808619656872699609112),(4,136905305702511),(5,2767335909264548052996),(6,1121523864859762841),(7,50581494734884),(8,1917037),(9,13825851550),(10,208914793373787),(11,136905305038960),(12,89620802109591),(13,981891931754954907),(15,70729982767761952366329962),(16,25502253101),(17,18791727109),(21,132507124555945),(22,745531),(23,16711630906),(24,7584178267),(25,124825059245947371678580740),(26,508958441046974468),(27,1080983771564343389),(28,1116994974384062515),(29,13423149193),(30,873798943896756375),(31,614054530138126393590352691218),(32,16712081589),(34,1153058409979584713),(35,1121524964774281385),(36,145140367032329),(38,11275534473),(39,136903828775002),(40,7600900822769125843102),(41,990910679573143747),(42,186922681647181),(43,16711630958),(45,3252519),(46,925775),(48,129665152975604468362321945),(49,1589871835678990421),(50,195720317820963),(51,819754099503464500),(52,128657894359146),(53,169328347734036),(54,12214739035),(55,208913316618269),(57,8302007727800288903324),(58,1013427026294808729),(59,123157382684724),(60,1013427027637084332),(61,828762947891519640),(62,574472188312593557670917079208),(63,27984879669),(64,9187541526327622066389),(65,1121528262839156848),(66,1121516160492978261),(67,114860497770856818768830549),(68,96725281694003295951323168),(69,959373385405841557),(70,131957099790447),(71,124829634475365300221558846),(72,14967062703),(74,16712032314),(75,2804202359321729925138),(76,745503),(77,1121524964706967642),(78,27918032918),(79,163425616602537183590800834564),(80,1085495067035492510),(81,794655),(82,25300549661),(83,1711491017931702380),(84,93090940984534540164177970),(85,1585326998728319008),(89,23576488659887274802208772),(90,1121519467215880360),(91,1121519466746126505),(92,64079857656638373778096279),(93,136905372737717),(94,1715924790516867104),(95,58639728370867339409965204),(97,16711630942),(98,1387137824704372755),(99,170428262178838),(101,1387137824704405529),(102,544982289659174937),(105,10182836931263069331474),(106,10182981046451145187346),(107,136905305317467),(108,873797844385079445),(109,959373384130699413),(110,136905372631221),(111,66801121355909952204644488),(112,74961665948361060144152757),(115,136904902926505),(116,123157516902454),(119,589330793994064302261084176552),(122,1747438439814627332),(124,959370087005331609),(125,129206844031034),(126,873798943896707223),(128,21475328031),(129,1085498365369049257),(130,188022595952710),(131,470966416113736319603704212603372017197074),(134,175929175679008),(136,1769956437951479812),(138,1783467236833591300),(140,1823999633479925764),(141,106663500767381),(142,127555698352294),(143,3113005),(144,1765473183785664542),(145,1805985234970443780),(146,12544276909216626147389),(147,195717969240100),(148,557138306830746684840423358600),(150,224855362748446),(152,1121496924677234840),(154,1121528263644717257),(157,1121516166130303066),(158,7158160948402228273300),(160,409845159954661384),(161,9187298302806860169268),(162,136351522422845),(163,213860246470686),(164,3542126168214151061528),(166,217708537167902),(169,215509513912350),(171,1878051078097010692),(172,554662427453237772982267617416),(174,508966138031071305),(175,10805797016),(176,136905372737749),(177,40047821170884991263616044690163744936),(178,59377654865956),(180,1564763),(181,1067465274222354596),(182,59378191794212),(183,51509167052798085340905216062429249540),(184,9187564044874709123126),(185,579416390875153676116215636027),(186,123159530176595),(189,136903694557337),(190,22972025741072761161400324),(191,131952670105653),(193,170427993702431),(195,1531274456948449353),(196,229260523905131),(197,9187559536327682334904),(198,100616455331999),(199,1121528261094310056),(200,15772418143),(201,1013430326977437892),(205,508956791376855113),(206,819754099503145014),(208,175925417467929),(212,12986944728738532925465),(213,59380138156102),(215,10625756950164884652056),(218,195719647109197),(219,188022998654998),(220,119859317653594),(221,1787965338231652356),(224,544997681278672900),(225,1121523864859648153),(226,127555698352291),(227,414377898519371780),(228,72846562344937562890920104),(229,93469831102627),(233,175926021627952),(235,1769950939722170372),(236,22952861787),(239,188182603630526434778720468996),(243,94569275629730),(244,11438062289676250513467),(246,1121528262839312565),(247,208913316880437),(248,1324083581899038754),(249,89471357580218671389024264),(250,1823994135250616324),(251,53882244472909),(252,72846340749794557503545480),(253,213862192996398),(255,486442641530585138),(257,876591),(258,8892235962721758331031),(261,7416419880579802407048),(262,175925887361063),(263,22818750469),(264,162730875363364),(265,237712598388891330329757057028),(267,23576857671343687828996100),(269,1603340848153141321),(270,229264884981813),(271,230901133254660),(272,9187541521929172852920),(273,216060678782980),(274,3136315827835799674900),(275,59380137943065),(278,72846340749793457857699976),(280,1914088669464338473),(283,1751946989861617668),(284,195724143591492),(285,11364149204895264104501),(286,846777347407683732),(288,1769961388371099652),(289,14020939660391073857581),(292,230901603016708),(298,67707889633648525634347033),(303,77380144857964063808143528),(304,9187437915495692828825),(305,15033917535),(306,129207246733370),(307,53170702047531346281834648604441255940),(308,15532487301975714766852),(311,1491054),(313,136905305579631),(317,15571083455),(318,106389641590200916859592729),(319,215508440195105),(320,136905305702494),(321,15570706607),(322,959367338091905177),(323,59377185079332),(324,927845989192491161),(326,1787979085415464964),(327,34155032438489284604035076),(330,175929444253741),(332,11216124826914795126824),(335,97318457409704),(336,57491017589530227767376192838092308498),(344,7971749568271332052469613714358276),(345,6369374840931900075437192479227932),(346,1022572326283806449258608607262),(348,15385066495416090402820),(351,66526158168093),(352,1697919188033036292),(356,1787954343518199842),(359,126033985097092148060766229),(360,208913518264353),(361,22951976982),(362,213862461562910),(363,213861655527428),(364,504461436542894110),(366,6652907677583645515864133500911624),(368,114851531959623820379521028),(369,114851089161204858825834500),(374,31240946804657806455828516913188820054838580813828),(375,132506923630631),(376,8117540287062723698850),(377,3925083617560566441878384599419089931483684868),(379,382838407476486148),(380,7010586999661312336025),(387,409841311462621192),(393,102266796671027),(397,140754199969961),(398,3473529),(400,136905372377257),(401,441397847150469124),(402,23576045938027306682605586),(410,125732454690524183497277444),(411,3813849392709847104247277393914809455183364100),(412,30240126738436),(413,279252317310713860),(415,30240126697476),(416,25692219515670119061798916),(423,471007627008856278586197265574788331847698),(424,567652134763541396056477119118361571328004),(425,960749069052707266935260413956),(427,136903493230745),(429,118779507625996565514174468),(434,114851900849470397674143748),(435,7583785007),(436,7584047183),(437,7583752239),(438,279252317310844932),(439,1121499123834806441),(441,16711901353),(442,104465886896278),(443,279253417023815684),(446,279253417023840260),(448,1751961284318208030),(453,973128469260990032959909281796),(458,23576857594774246886965252),(460,981883680517971993),(461,1747605568333905924),(464,4021872144907870896132),(466,59377789141040),(467,25503285340),(469,237712598388891330330898038788),(473,237712598388891326482607341572),(474,274851403513696068247367155716),(477,131957099798588),(478,113263121064130),(484,136905372737737),(491,1716007812504174654),(493,8892393620597372223646),(496,831994842449487004186045874184),(503,1117009269243183173),(506,136904298537113),(515,1486237360290619461),(519,8781713157804114108586),(521,123157785337914),(523,8892344063958369771673),(528,8120868941),(531,15033909358),(536,175929175818285),(538,131954214576300),(539,1657386792527847503),(541,7583735849),(542,959370086870974617),(545,12101564055347712565273),(550,15570952395),(557,1121519465001287848),(561,59377587757076),(563,59152836550375828698353982977071194140),(572,25502163021),(583,1711563578718986323),(584,1878047779428147236),(585,22951903263),(591,208912913965085),(622,195719647174733),(624,123157383282747),(635,1121523864859771033),(641,136904834506805),(643,1585320401457291293),(645,136905372393653),(654,1013428677709832349),(656,136903694680233),(660,1387155418031357977),(663,102761830983068566870712357),(671,102266661748788),(673,15034212570),(675,770095),(678,4464548967234610380860),(683,72544109294890900142760072),(684,486435492557373465),(685,75263491484806059574755481),(686,12483739711),(694,1058473469271195806),(699,5192853998051396081279730057412757),(708,36573142359167619555549221),(726,1153058408100339881),(732,27716657231),(739,193520556793936),(740,127555631227049),(744,119859250413631),(745,1607811458002092040),(750,6107390007),(751,132507057873052),(752,16108069098),(766,16175194270),(768,16040943774),(782,14698332257),(783,72846377827951733141864608),(784,1585320401457348669),(795,231453774987314),(803,990909029500231833),(805,136905372737689),(806,13134523170631635591189),(809,8301940156211544694937),(811,9187559529178373455984),(822,12483739758),(828,1657386792662171689),(833,13135613054937746448420),(837,414364154624098324),(839,15570878575),(840,208914457780309),(844,25502244924),(845,901211),(846,66526762410006),(847,1958079),(849,3547457),(851,132506923229353),(852,100067638239284),(853,3252489),(857,59377587773478),(861,508967238213476393),(863,6510305335),(864,486442641329258546),(866,508957341132669001),(867,3219733),(868,3252501),(872,1008926175513010230),(875,3449173),(876,25502294075),(879,3186971),(880,1414164371814653978),(883,170428262178841),(886,186923084324884),(888,486422848576331818),(900,3547433),(901,3186987),(902,3219755),(905,3383643),(906,3416379),(911,3416411),(912,229254751731762),(914,8053252101),(915,3449141),(916,9187559535777859141744),(921,3449143),(926,3219787),(927,68010268698602297355395223),(928,1819479540909793314),(929,8560262144832692625603),(934,3984938119419493163028),(936,3219781),(941,3984933620768272171082),(944,1657386792527724585),(945,67707889633648525634347028),(946,59379735502868),(948,3187019),(949,169328347815956),(952,1711496516295360698),(954,901217),(957,3481969),(961,3449175),(963,1387155418031357971),(965,106392113638554378795974708),(966,23891632164),(968,1121500773102297238),(974,1116993324109987880),(975,3514721),(978,1585320401457348633),(981,131953878499422),(985,3416427),(987,3481963),(991,208913316880444),(995,119858982715444),(996,1441184870067265584),(999,1080966177231274096),(1003,828761848514101396),(1006,66528037658692),(1007,1324112719359836199),(1012,9187311813598091051032),(1014,60453006104531630144766006),(1015,1387168615258095669),(1024,486421748662026260),(1025,8892393620597372223599),(1026,1459212463790161989),(1027,23891640325),(1028,14020606462190919835706),(1029,925743),(1032,544988887601627196),(1036,208923316928604),(1040,1896052830545289252),(1044,981884784526180375),(1046,3984920108869878431818),(1048,136903694655657),(1050,62129588174889),(1052,112162871140533),(1053,1711487719396180065),(1057,132503433552041),(1059,1153058409979240617),(1061,132503500677289),(1063,122608902586519),(1067,195720318378052),(1069,12483739742),(1072,136903694672041),(1074,132507124703430),(1076,196269000269892),(1084,12483739739),(1090,981901279079587892),(1092,1711563583820046443),(1094,123159933780061),(1096,123159932780606),(1100,131953878474810),(1168,66527030820914),(1169,7584178273),(1170,128656686538949),(1173,1008922878186094661),(1174,25502253109),(1175,25502294069),(1176,7382458423),(1178,3383607),(1180,841850007206675450817648435240),(1181,229253879078947),(1183,13135468926553383272468),(1187,27716632655),(1189,486442642000461874),(1190,3481957),(1191,8264952076524132671509),(1193,170427993702425),(1196,1630365194897940522),(1198,130857454346403),(1199,188023938105423),(1200,169328750534692),(1205,2924665),(1206,12101424440460393652249),(1207,59377587773466),(1209,66527030706212),(1210,31),(1214,23892107371),(1216,3416405),(1217,202317723713616),(1218,25502253115),(1219,62128581681225),(1221,100617462030486),(1222,100063678734341),(1223,3407993),(1225,544982289659494420),(1226,8121098285),(1227,1085495067370872990),(1230,794686),(1231,101167352062102),(1232,1153058408905498777),(1233,436899195795234841),(1234,3416445),(1235,3121529),(1237,3383639),(1238,3481897),(1239,25502122043),(1240,1531270607113986073),(1241,663631),(1243,1153058408301502617),(1244,22817710085),(1245,770103),(1246,745534),(1247,25502064669),(1249,3219739),(1250,1396149973036613657),(1251,647230),(1255,3449209),(1258,3514649),(1260,3416421),(1262,1826926),(1263,3416373),(1266,193520556695584),(1270,1121520016837247113),(1272,16711606441),(1276,3121461),(1279,1121523865061089461),(1281,25502294108),(1282,74961259975859206752632996),(1283,130857454461103),(1285,3121273),(1290,1013430876733087897),(1291,99517682000020),(1292,3481929),(1294,7248191529),(1296,25502122037),(1300,25502244956),(1301,9187523484438033145992),(1304,46732935602201),(1305,8560118012049813168264),(1306,1531274456545533977),(1307,25300926556),(1311,104465886945430),(1312,1896066026765459524),(1314,175926021562405),(1315,170427993702438),(1318,1603340297793282121),(1319,25502916715),(1321,1121520016971964612),(1322,128655075156022),(1324,66527702040612),(1325,7584178270),(1326,901179),(1328,130855172759715),(1329,544989436686295093),(1330,186923151433796),(1335,1387141674136051732),(1337,873787398823288983),(1339,770107),(1341,12987016787982040137801),(1345,107212988154007),(1346,136905170952358),(1348,436900847075950624),(1351,123709890928812),(1352,8302025742198999892116),(1353,8121057372),(1354,65289853400927223680278664),(1358,8121098332),(1359,230903952162845),(1362,208913383776309),(1363,208914793332796),(1364,414364154624098340),(1365,188029844250718),(1368,8120926261),(1369,208914793455708),(1373,11585001168741595570218),(1374,72846562344937562890952873),(1375,3449113),(1376,3449189),(1377,8120926267),(1380,128655343566909),(1385,104465887043753),(1386,450591),(1387,1414163272303042586),(1388,104465954169001),(1390,175926021627936),(1391,14631469139),(1394,7382769755),(1397,208914457829467),(1398,130857454321735),(1400,208914457829453),(1404,25300967484),(1406,188022797328454),(1408,8121098293),(1411,111232612894837719207133231),(1415,8121057340),(1416,119860995285076),(1422,15034171487),(1428,104575551794423932041486355),(1430,1080980465982881876),(1434,1080992567657218132),(1437,12483723325),(1438,6308716575),(1441,132506923630790),(1444,10920801280799883444249),(1445,14499546182396724600850),(1446,136354475212895),(1447,131956428636255),(1452,1121528813937500344),(1453,193520556802127),(1454,1333126515751460900),(1455,136355146301539),(1458,1080992568462663776),(1459,188022998605846),(1463,132506923630758),(1465,116560715472954),(1467,123160000020576),(1469,25501851693),(1471,120408737923126),(1473,188022796754963),(1476,1827007),(1477,28253708324),(1481,1585320401457225760),(1482,199019188805706),(1484,1053944574970290237),(1485,128657893703775),(1492,3121463),(1494,188022797180995),(1495,208922914275420),(1499,1333126515751460872),(1500,208923317321788),(1503,208913719320605),(1506,9445746396616224669777),(1507,7708226807412688134203926705938436),(1508,7584178238),(1515,1013430327178862740),(1517,116559507513384),(1525,1387141674135920659),(1528,544994384488620085),(1529,1121523865665069209),(1530,1121500773102297254),(1532,25501802541),(1534,231452701007907),(1536,128106930692293),(1541,123157786050618),(1542,140754199945385),(1545,209464213651524),(1547,3136252770294190981145),(1553,12483739745),(1554,209463542431794),(1557,188021991923785),(1559,918837140468826260),(1560,745527),(1569,1153058408100077721),(1574,136351656640575),(1575,954862088324022309),(1576,25501999164),(1578,186922681475101),(1579,1531399800871174173),(1583,1117021364676100156),(1585,208914793275469),(1587,1121515067961319577),(1593,1896066026362544153),(1596,1711467926039265334),(1607,594271671346753880898440675381),(1618,59377587773465),(1621,136355146301549),(1624,855784546662342809),(1625,74961259975859206752600105),(1632,792368671343709740955441791000),(1641,119858981978175),(1645,128657491075162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe2e782970749 0x4fa04dc65b0135 0x13c45d85d10666 0x4ee09d809b005e) (w 0x23340ed82a506d9 0x22ec41385d10276 0x13e04d802f009e 0x26e1a2810d161d)) (q (w 0x436114825b0455 0x4ee1e6846f07f5 0x12c18480df02b1 0x5660c88b9a81bf) (w 0x15a0b3c1f50e81 0x5642d8800904c6 0x2c742d880e680af 0x60415b80b48303))) (q (q (w 0x2d40208076816b 0x15e0ac8b1d00ae 0x1de06480d102f9 0x23205ac70d02a5) (w 0x1a042d641598cb6 0x60632c804682fb 0x64604c854702a5 0x68e1d485710afd)) (q (w 0x299424b83a9059d 0x63a0fac7811302 0x82632e818103da 0x23e2114c939116d) (w 0x8ae27e847d0d8a 0x8ac41a8b77009d 0x37405b8915117a 0xb4a05bc48d1256)))) (q (q (q (w 0xd843c0895f064a 0x19c4064836306be 0x13c3b189bd02ae 0x30a115c82b091a) (w 0x5d411580c38cba 0x2dc467848d00ae 0x1d8c02742458212 0xbdc017424f891a)) (q (w 0x22a44a7824f0cba 0x20ac05b88cf048a 0x30e02b80c2816f 0x37446782550455) (w 0x13c246817500ae 0x82405b40c38186 0xd205bc0c3091a 0x30c48a882b00ae))) (q (q (w 0x2a05bc0b7009e 0x1d943f880c917fa 0x441d3875b0f8e 0x6dc1e187251686) (w 0x197402781f5020a 0x18e406e885b08f6 0x2a061c48d0a0a 0x1d945fe80250192)) (q (w 0x1fc43ad87c70356 0x13c56f80150b9e 0x216c0f6865d0e52 0x2dc24680570186) (w 0x42005c5a107a6 0x196c22d40c38cb6 0x5d632d83a6820b 0x1afc46c41ab934a))))) (q (q (q (q (w 0x1fc41688552836f 0x61c4c086d70f32 0x61e2828527036e 0x2dc0c3861d0109) (w 0x52c09c400b8016 0x33c4514085815e 0x7d45b341879192 0x2e43c841b781d6)) (q (w 0xc0433a813106aa 0x116403185c68173 0x150c20683cf08ae 0x80432c80fd009e) (w 0x243c88bf50512 0x19d433883550bce 0xc0402b80b70172 0x1722031c48d0016))) (q (q (w 0x18e00580630b46 0x2e618286810635 0x124c53d827d000d 0x1fd44a387830f3e) (w 0x19c42a387f10fd6 0x2b7c16f87291406 0x18c05c818f0cba 0x15c246800b0a0a)) (q (w 0x6042704007816e 0x123432e80dd005e 0x6dc17a4063800e 0x149c23e82df0fd2) (w 0x269451482b481bb 0x3743d287990f2e 0x149c23e80070c0a 0x2dc2828063009e)))) (q (q (q (w 0x16409c400b8016 0xaa415389c303ae 0x1014201894b02a6 0x4427284e70b6a) (w 0x1fac32d8713056a 0x2641aa800b1442 0x181457286750a8e 0x29dc017847d000e)) (q (w 0x1414031804f0a4e 0x2bc0694007816e 0x125c27387a50a0e 0x1fd436b87130f3e) (w 0x2e23e87f10fd6 0x2a02cc5050355 0xdec0a687bf0d92 0x1643cc855316b6))) (q (q (w 0x141433a85470132 0xbc00382b70a4e 0x18c027852714ee 0x25c2c04007816e) (w 0xa4012849a8017 0x16429a803480b3 0x11f450187f10dae 0x35c027403589fa)) (q (w 0xf24031c65d00b3 0x5fc01740b7800e 0x5c17b88ac81af 0xa460b40dd9066) (w 0x2b7207ec2a505ee 0xd9c4b789c70292 0x21842e78359113e 0x1d1c003854b01fa)))))) (q (q (q (q (q (w 0x35c63380dd043a 0x7b405b8b3b005e 0x3762468007099e 0x4fc02781811161) (w 0x234c1ac8a770a6a 0x2dc0178b3b01ba 0x1c1e4848d03da 0x7bc63987f0816f)) (q (w 0x30c444f40dd89fa 0xe6446240dd81ba 0x37626f80dd113a 0xc440bf850316b1) (w 0x1974023802f00ce 0x123400380dd009e 0x9ba023c0070c96 0x13a023c0470012))) (q (q (w 0x11c033c0dd0cb2 0xe1a07ec0070c96 0x14f40a486a3051e 0x29dc4b787f70be2) (w 0xbc59d898514ba 0x17432e850f0a1a 0x152c08487c7130e 0x1aa405b88c91026)) (q (w 0x3f432b85cf118a 0x2a12098c007091a 0x1acc0a4c5e703d6 0x22140cd41ab94ba) (w 0x6ac017865d009e 0x195c2e781310286 0x123446488c501fa 0x37402740fd816e)))) (q (q (q (w 0x227c2e7855881bb 0x24c40a4817e8263 0x874398813105ca 0x197401783130aba) (w 0x376246865701ba 0x374269817b01ad 0x13a06bc00701fa 0x195c06b865d006a)) (q (w 0x19c003864b091a 0x18c0c74035808e 0x1c01a89a10cf6 0xd400384d310c2) (w 0x18e5528094808f 0x323a033c9f10069 0x1b1446940d78d8a 0x2dc06b84fd08fa))) (q (q (w 0x13f423e8067008e 0x173c3b240d7809e 0x13c06b88fd030e 0x5ca06bc0b7008e) (w 0x37632c80110012 0x35c32e802f0f9e 0x8ea033c0b700ce 0x86c46440d7891a)) (q (w 0x1fc4560872701ae 0x1964008801f130a 0x2dc246865d005e 0x1c33d8847008e) (w 0x25200fc067006a 0xf843b78111067a 0x1a443df841d0bb6 0x28643f8896d074e))))) (q (q (q (q (w 0x10c24a87790dae 0x232444e88b1075e 0x11c05b854b1026 0x1c33d88470c0a) (w 0x13f423e8067006a 0xe9a04ac01f009e 0x18e02784fd00c6 0x228a06bc1db0d05)) (q (w 0x8a40ed80d70a52 0x1fc456086d70e4e 0x211c02380b700c6 0x19c01a80070cf6) (w 0x7c02784fd08fa 0x3fc097401f812a 0x2ec00340358362 0xb40174007803e))) (q (q (w 0x26044d28086808f 0x12340414063803e 0x2452e4067800e 0x1c32e802f0cb2) (w 0x13f461887ec8107 0x1234041804f15be 0xb9a033c067016e 0x20c0274087815a)) (q (w 0x3740174095937a 0x2dc246865d0302 0x18c3c040ad800e 0x2b4027406385a6) (w 0xd5417a80eb00c6 0x7c0338301012a 0xa042d882b4803f 0xdc53285350ee6)))) (q (q (q (w 0x25d41d78083009e 0x123423d801f11fa 0xdda003c007016e 0x2434d401f86be) (w 0x1a2c1548138806f 0x270c14684e7010a 0x151c1a18191029a 0x1fac389867506c6)) (q (w 0x1e9406a40639442 0x18c00282a7058a 0x1e7c3f887270686 0x6443638a210fea) (w 0x19cc1c08382800b 0x51c17186610a8e 0x26044ba85b914ca 0x1a8c3ec87db134a))) (q (q (w 0x3d2033c6410fca 0x10e43328147068a 0x1bac66040838c0e 0x3d408886730702) (w 0x1a8c3ed89a505c6 0x143408840958fca 0x2de4138901015b 0x13fc27e88230221)) (q (w 0x156c0ce40b7816e 0x35600388db06ae 0x119403087cb0ec1 0x24b44d2833480c3) (w 0x1844598c0d118a 0x1a0406a889f035a 0x152c00388db102e 0x18646c85cf0c0a))))))) (q (q (q (q (q (q (w 0x5c206ac5a90385 0x35e00388db0cb2 0x208438981070595 0x18d415382a90e4e) (w 0x31e455487f10fd6 0x35c46e86d109f2 0x76c0b285db0bb2 0x19ec46f80d51166)) (q (w 0xc3446283430c9e 0x1c46d84cd09ee 0x52c21f806281ab 0xa9c27384e50ce2) (w 0x2aa400782cb0c6a 0x17cc031400f8686 0x3a031ca770ce2 0x1a02007ca2113f2))) (q (q (w 0x356266864f01aa 0x35433d843b11c5 0xc3446284cd0c9e 0x236a06ac30f1166) (w 0x10ec00b40d7800e 0x310c459864f0b36 0x35c26689b7118a 0x133406a865481bb)) (q (w 0x19ec08240d581ae 0x287421d8a5511c6 0x148445982b701ba 0x35432480d7099a) (w 0x133429040fd81ba 0x35c06e80d50c92 0x231206ac0d704c2 0x15fa06ac0d501fa)))) (q (q (q (w 0x54c0eb82230746 0x9a440581d500ba 0x2b042e7881711b2 0x24bc3f8872717d6) (w 0xd0c06a889f11c6 0x45c0d3838a81af 0x75c2428637057a 0x2b042e781dd03aa)) (q (w 0x2fac40b8223157e 0x238c49787f10e4e 0xd0c06a889f02c2 0x236c2628831118a) (w 0xd3c46e40dd800e 0x64c02f8295172a 0xa9c1cf835b100a 0xa1c065858512c2))) (q (q (w 0x534355804901ba 0x1e0c56085cf040e 0xf4c38987f30f6e 0x1fdc35181a101ae) (w 0x1cf43a887eb1016 0x1c9c5f588170446 0x584471892f0fe2 0x23141a180d5113e)) (q (w 0x1c46d84c51062 0x236c0b088e300ba 0x202c02e8153000e 0x24bc3fb86a30342) (w 0x35444f816111c6 0x236c2628831118a 0x236c0be8049800e 0x9cc02740d7800e))))) (q (q (q (q (w 0x35c46c815d0eea 0x181402488df0b9e 0x308c32d80e681af 0x6b454484f9009e) (w 0x238c19088c50686 0x12446f80e901ae 0x41206ac0d5113e 0x236c0b8804102c2)) (q (w 0x18206bc0d5000e 0x236c46f88e3026a 0x2dfa030c0d7000e 0x13c529839f106a) (w 0x238c06a88b300da 0x35c030800711b6 0x1b60cc873e80c3 0xe5206ac5f90c51))) (q (q (w 0x18fc3ec89470842 0x143c62a8aa681af 0x1f6c4d2802081bb 0x8602789110c76) (w 0x202c4ba85b9028d 0x13c488863b0fb2 0x154413802101ea 0x26944c080dd08f6)) (q (w 0x24442e7863b0fb6 0x15f40924021809e 0x24442be8b0e81bb 0x209c07a8067009e) (w 0x13c4888b0f049a 0x39e008892c80cf 0x2d2a074ca7711d5 0x1b840a8827f015e)))) (q (q (q (w 0x174429e8383070a 0xb143f286a30e2a 0xa9419687db13be 0x1c5c14c40af91d6) (w 0x2be05780e881fb 0x3a6027863f1221 0xeaa057c319015e 0x2a742bf834109ba)) (q (w 0x209c31981bf055e 0x1f6c4ec824b0b9e 0x3fe02789110c7a 0x101c2dd81bd0465) (w 0x107c07a870b0ed2 0x1e3442b856f0bda 0xb92082c5cf1566 0x532083c065055a))) (q (q (w 0xb940c183510592 0x137417080fe822f 0x41c08b86330b02 0x202c66989bb0cc6) (w 0x2be41a38345020a 0x209c0e082df0b9e 0x1f6c3d989a513b2 0x1f6449a87e10ef6)) (q (w 0x41602789110c86 0x3fc0ef8cb31075 0x56c1958345039a 0x19942c084dd119a) (w 0x209c31982a3153a 0x26944ec82df0b9e 0x13c48886430fb6 0x1d8421c810481ff)))))) (q (q (q (q (q (w 0x1f843bd85cf0cf2 0x41e02789110c86 0xd7430780830c2d 0x41c0f882e506f2) (w 0x3fc58381110df2 0x1f843bd87d9126a 0x19941a28a9d02b6 0x190c3ed89a50b9e)) (q (w 0x20e413804f1222 0x291a07fc5ef0209 0x1f6c4ec8065055a 0x244432187d9126a) (w 0x106c0414065809e 0x3fc0328983153a 0x173c32187e10ef6 0x2442032c04f1222))) (q (q (w 0x191a041c04f063a 0x22ea06fc4cb01be 0x68c17640ff83c2 0x209c03381d101ba) (w 0x23aa033c04f1222 0x179c4ee40dd8372 0x29dc52d80dc820b 0x3a206ec90f0a46)) (q (w 0x444c24107934e 0x17dc1bc8698822f 0x4b402d87c103e6 0x18140218443029a) (w 0x28644d687db134a 0x151c4ba86750fc2 0x37431f89bb0ce2 0x49602789110a46)))) (q (q (q (w 0x4b43e088890bed 0x229c17f82890866 0x2e2456988bb024a 0x1f6c4d289d90c0a) (w 0x2374338854712ea 0x37447b863f1376 0x496291804f1222 0x1f042fb85b10021)) (q (w 0x6e2097c605025a 0x151c4ba812f0be6 0x24b453b88eb0ce2 0x49446687db134a) (w 0x13c48880dd0c7e 0x14c17841258a46 0x11ec4df80d680a7 0x4be0278911104e))) (q (q (w 0x2fc06d808b062d 0xbec17a8a3f032a 0x1144427801306ea 0x2404261874310ca) (w 0x25d42a388dd025e 0x1f6c4d2811f1376 0x11d402780911712 0x41406e81250b3a)) (q (w 0x13c488863f0a46 0x7ac576808e8123 0x20a44a982eb0c6a 0x23342f38075114e) (w 0x273c49a821f0ce6 0x209c66980e90fb2 0x8e4502408f91ba 0x19941d5832b083e))))) (q (q (q (q (w 0x2764480854b146e 0x23343ed89a5023e 0x18f44e78827043e 0x2fe027891111ba) (w 0xe240d7810f02dd 0xa2c3778b5d176e 0x1714314812305b2 0x179c05f85bf0bb2)) (q (w 0x19cc08f80a5138e 0x24d43518cd315aa 0x1f9423a89a5135a 0x243c3ed87e10fb2) (w 0x23c45d80650c7a 0x2374480854b104e 0x243a047c04f1222 0x2374047859d00ca))) (q (q (w 0x63407f805080cb 0x80423688eb178e 0x159c2b186d900ba 0x233427a89a500a6) (w 0x2c0454e877b0fb6 0x19f42e780830c7a 0x130c1e9854b104e 0x13c488890f0122)) (q (w 0x215a028c0651202 0x441d386990766 0x99202ec827121a 0x18f43ed89a5130a) (w 0x18a2041c04f1222 0x281c04185bf02c6 0x47c02e85f91686 0x18f43ed89d9134a)))) (q (q (q (w 0x13c032854b1222 0x20e028859d08ea 0x27644d2811f00b9 0x24442a5863d0fb6) (w 0x1724466405d809e 0x1a9c66d8a0b125a 0x194028859d0106 0x23aa028c04f1222)) (q (w 0x19602789111586 0x84a02ec65b00b9 0x1f6c05289a518a2 0x269438a82428107) (w 0xccc31e87db0106 0x209c47580650556 0x13c488835f0a96 0xec54a406580ba))) (q (q (w 0x229c26382ff00ea 0xcc41c2819f034e 0x2334480835900a2 0xee03288dd015e) (w 0xb64088856f1499 0x1f6c4ec82970522 0x1b6414c40658c7a 0x18f43ed89a500be)) (q (w 0x2aec2c0405f84da 0x3d45228431047e 0x51c38b806500be 0xe0c0bc827f04da) (w 0x1f6c38a89d9070a 0x29dc52e87e50d46 0xccc1ac863d138e 0x18f43f286a30076)))))))) (q (q (q (q (q (q (q (w 0x23dc0278911104e 0x174475403b80a2 0x2dc13f403b8076 0x19941c186670862) (w 0x9dc4e24051870a 0x2b54210812f012a 0x26ec4e38051068a 0x152c41389bf0ce6)) (q (w 0x24d43ed89a5091a 0x18fc3f286a30fb2 0xd7c02789110076 0xd04326899280a3) (w 0x24ec11b89210552 0x27644ef80f50fde 0x1f6c287850d0bb6 0x209c31f8ab1161e))) (q (q (w 0xd0c02789110076 0x844033809480bb 0x47c2dc812f0a8e 0x1742a5882712ea) (w 0x26ac3f089ad13b2 0x1544d289bf0fb2 0x18fc3ed898108f6 0x13c48888bb0076)) (q (w 0x25435388bb1692 0x19cc13b890d0702 0xb8c09783650cea 0x47c1cd85b912ea) (w 0x26b44df847b00aa 0x1f843ec8981134a 0x152c413863f0fb6 0x14446e89110076)))) (q (q (q (w 0xec010890f009e 0x1a6201dc8910043 0x264a028c343020e 0x29da02ec6310af6) (w 0xea02fc3590a9a 0x8fc159406586b2 0x9fc1bf89c30222 0x22240dc406786b2)) (q (w 0x276417f806511d6 0x244431e87db134a 0x334c01d4075809e 0x2c4043403b80ea) (w 0xb840558af080eb 0x1a8c1c4826d0107 0x1f8c3f283450f3e 0x209c31f881107ae))) (q (q (w 0x242c0d6804f1222 0x229c33a86730042 0x2e4c07a40878076 0x26c0a38083153e) (w 0x26943cf86a313ca 0x1f6c3f187e5139e 0x28c04383610c7e 0x6b40278911104e)) (q (w 0x84485803b114e 0x8402888cc8043 0x243403282648043 0xbc47940218042) (w 0x9401382ca8077 0x244c35d88bc809f 0x27b2028c915119e 0x21842d1855717e6))))) (q (q (q (q (w 0x212c1b783050172 0x73c0eb4065860a 0x3c0c88137080a 0x17cc00284e709ca) (w 0x28843f586710e26 0x1402088ca800b 0x844468903166a 0x2b7c48288b91046)) (q (w 0x2ca002c0071622 0x2eb425e800f039e 0x1fac3c18713128e 0x232c1018a210fe2) (w 0x268447a88a50176 0x208c59a867b008a 0x20e00389051172 0x251c5d682b10321))) (q (q (w 0x1fc43f587270f06 0x3b407883a1125a 0x19400388b91046 0x1974010850109fe) (w 0x26941d0892c810f 0x26f416981770f02 0x229402180870282 0x19ec02289a111ea)) (q (w 0x19400388b91046 0x11632e80210a02 0x24140228031120d 0x1c58880050106) (w 0x1974010806515be 0x2ec59640318632 0x2c4448280311196 0x19740328005000e)))) (q (q (q (w 0xda002c65b0632 0x196c002802102c2 0xde28580588063 0x2402885270501) (w 0xdc01089f10cb6 0xd0c46740098062 0x18a022caeb0cca 0x75445f889b0352)) (q (w 0x13c00784f903b6 0x13e43c584f90686 0xe44158404f8e26 0x32c0c882a109fe) (w 0x15bc2fa800f0b0a 0x2fac24189bd0be6 0x22a4489834303b6 0x13c467882b117a))) (q (q (w 0x27c418c80570ce2 0x14004859b001a 0x1c4c3f887271582 0x1143fa879f0fd6) (w 0x8401880c3006e 0x82002c65d0cb6 0x2d411940098cba 0x146188060801b)) (q (w 0x4fa002c65d0042 0x1b62007c8b106b2 0x4fc44d86e71752 0x108c0aa80668063) (w 0x1f241c28975137a 0x1c543a489851032 0x7a43988733134a 0xccc41980610aba)))))) (q (q (q (q (q (w 0x8201bc005005e 0x1402340458cb2 0x11c0c58020808f 0x5c01b87cf0602) (w 0xc40304017800a 0x88400789ff061a 0x442f084630102 0x13145eb80c10cb2)) (q (w 0xbc00b833306b2 0xb4010400f800a 0x14017800f002f 0x1400b802e801f) (w 0x3e0b0800f06e6 0xd64020813f120d 0x22e4002802f0666 0xdb200bc007001e))) (q (q (w 0x5c46582a5189e 0x1c00783591046 0xcfa00bc005005e 0x28aa018c0c70216) (w 0xc4024886113da 0x4241c183850516 0x1cc42d1833306b2 0x14017821d0e8e)) (q (w 0xc41fa88a48063 0x5c003800f1046 0x23432c8b10802f 0x232c0208a5d0cea) (w 0x18e40078359002e 0x1e0038005005e 0xbc1ac80570ce9 0x112002c007000a)))) (q (q (q (w 0x4b43e04007805a 0x15c42b98336801f 0x23cc4d188ae802f 0xc92017c005122e) (w 0x12f45c189bb0a8e 0x1b5c3c18947092e 0x1fc43f581ad034a 0x11ec28286671512)) (q (w 0x29dc32d803a8063 0xdc2938044806f 0x22ba01bc005122e 0x1446a4041800a) (w 0x1260028908808f 0x19fa027c00511fd 0x1448e4051800a 0x16600288e480af))) (q (q (w 0x20da030c0051235 0x1448b4063800a 0x19e00288c280cb 0xc5a040c0050cf9) (w 0x1418a4083800a 0x23e002879c810f 0x382048c0051409 0x140a24095800a)) (q (w 0x28e0028c4c8137 0x317a055c0051955 0x141f740af800a 0x2de0028b5e816b) (w 0xe201fc005007d 0x145a64039800a 0x43421a8ad8800b 0x81205cc1fd0416))))) (q (q (q (q (w 0x16944cf80b903f2 0x2ee27980208173 0x2e60fe804b0171 0x2e205fc5fd0055) (w 0xd602584d1006a 0x4ea05cc98d00c5 0xa41a040c38b3a 0x600080b2818f)) (q (w 0x1da03ec07d07e5 0x130c0394077804a 0x2ce403838a80e7 0x8200bc633002d) (w 0x145401040db8a26 0x862a0802081bb 0x197a00dc4df0035 0x18cc05440e189be))) (q (q (w 0x5e31880168153 0x3760d980dd0ac9 0x19ca074c59d0239 0x9c400640f185aa) (w 0x3fe2a381fa801b 0x112082c0090075 0x17c40904107937a 0x43627e80448217)) (q (w 0x12405a88690435 0x43e0558061009e 0xea08ec96b10ad 0x23452e4121805a) (w 0x7a447841258076 0x23b45b28a5c825b 0x4c61ac88f0825f 0x14fa006c00d12b1)))) (q (q (q (w 0x17cc2db41358a6a 0x8340b341378542 0x10dc0c2800c8277 0x3652d8bc90bd2) (w 0x1a72007c00f0bed 0x3fa07bc53d01ee 0x101401f40ff8a6a 0xb601688e8827f)) (q (w 0xaa4063852f0b05 0x248c5a787aa8283 0x204a034c12f00d2 0x24fc40940b98172) (w 0x960148025004e 0x1602013c0a30ce9 0x17416340298ba6 0x47448c405d80ee))) (q (q (w 0x232c29a8032823b 0x4be23d88ca8067 0x12641a980c905ad 0x12405a81fe8287) (w 0x2f6c0ed8490828b 0xa9c15480c68293 0x51a066c921019a 0x3d424989470422)) (q (w 0x8a45fc805503b6 0x1f6c4d289810292 0x1f644d587e1135a 0x18ec3f189d50046) (w 0x16e41b24149857e 0x232c0a5c11f12ea 0x1f643ed89a511a2 0x18fc3f189d50046))))))) (q (q (q (q (q (q (w 0x1f6c4d280e682a3 0xd0c05740e78c7e 0x5560738150815f 0x16e421082e3020d) (w 0x26943ec88cb023e 0x1f8c4ea80230fb6 0xd5412441078c7e 0x8042b6803d05ea)) (q (w 0x21945b78a070796 0x52401ec5f90b3a 0x1f8c4ea8023139e 0x41c31f86a70106) (w 0x49c0dd414982aa 0x176447a82a7022a 0xf406580c50586 0x313c1a1811f125a))) (q (q (w 0x20c0838149114a 0x275401181550d4e 0x273c4ec89a513be 0xf631f87db0fc6) (w 0x26c43b5850f018d 0xaa436b8727146a 0x24b440087f1054e 0x2aa041c0cf0686)) (q (w 0xec04180c58cb6 0x11c024804105ee 0x33201ec03d00c6 0x1ac11b84990152) (w 0x1f6c4ef8981019e 0x2fc444f406b8c7e 0x143407a806b1156 0xd2c3ed89a5074e)))) (q (q (q (w 0x2c3c05c863f0692 0xce446d406b8022 0x5440358823114a 0x1f64019804480d7) (w 0x4bc462863f01ee 0xf403588131196 0x260437680448067 0x298a041c63f0fb6)) (q (w 0x227c21080f7002e 0x5c0678082802f 0x24d44d5849f17f2 0x18fc3ed87d9134a) (w 0xcc01e806b0172 0x26ac1698044802f 0x236c079863f0fb2 0xf40358017114a))) (q (q (w 0x1045188058802f 0xf400b80470092 0xce0ab8044802f 0x16e4249811f06c9) (w 0x1f6c3ec89a51356 0x18ec09788d11026 0xd61818034807b 0xf2035c343161d)) (q (w 0x764432403d81ce 0xca041c5f9008a 0x1f6c4c089b90212 0xce01e80170c82) (w 0x1f644d5849301ad 0x1fc07d403d8c7e 0x232c057863f0fb6 0x269449640338066))))) (q (q (q (q (w 0x1e1c1d4803e815f 0x1c9c5fe89470b0a 0x24b43f887eb1582 0x76c23d84930406) (w 0xfe03380af0f02 0xd4057c32300b1 0xfe23d8063007e 0x8940a282bb02c9)) (q (w 0x2ac024847b03b6 0xbe205cc04f016e 0x7f405f802b0d3e 0x2e403380af0057) (w 0x11c0318017007e 0x184055804908f6 0xdf200bc033016e 0x4340e3403f8146))) (q (q (w 0x2be353806700c6 0x15c40ee805500ed 0xc8c1b686d717fa 0xa8c051833b0492) (w 0x18c00b80af00b2 0xcc024847b008e 0x164031803e802f 0x31c2c48972807f)) (q (w 0x3d411b89210552 0x2fe44ec82bf036a 0x24ec31d87db134a 0x50203bc6450fb6) (w 0x24ec3908bf9093e 0x2be4ec8981134a 0x2e61a481dd02c9 0xd2c28780d10d15)))) (q (q (q (w 0x31e28681f6817f 0x15cc2b8805500b9 0x1da02ec6330c62 0x2fe402e89d9004a) (w 0x1f6c4c089df134a 0x14018405d8c7e 0x12404d803180ca 0x231a00bc033002e)) (q (w 0x1f6c4d289850012 0x173c54e863d09fa 0xce02e801711a6 0xcc4658b01120d) (w 0x2a40a14033802e 0x123c4ef8981015e 0x173c331849f13b2 0x11c03189a518c6))) (q (q (w 0xcc00b80570092 0x42c4d9898280bb 0x32424d407782a6 0x2b408880b30762) (w 0xaa41d481d68153 0x143c06880bf0936 0x1da054c2410152 0x2a4056c80b0202)) (q (w 0x7540ee8ac10dae 0x26c49781650fe2 0x18c02e87470f86 0x15c2e78049008e) (w 0x3a00bc033002e 0x1a6c2498c2b04f2 0xce4d58483137a 0x160426e824b0425)))))) (q (q (q (q (q (w 0x196c09a405d82b6 0x11d42ce81c88153 0x440548044815f 0x14d44a381908153) (w 0x204c27f81110906 0x2cec004815b023e 0x1f640548a930cca 0x2a631e87db134a)) (q (w 0x185c10c83d908cd 0x276412582930b0e 0x1f844d6877b0fb6 0x2640a340b38c7a) (w 0x13fc05980f51016 0x19940ad8369002a 0x173c31e87db134a 0x44403b4015953a))) (q (q (w 0x11400840b38132 0xba43378b28817f 0x16c20487df05ca 0x1dc0a6873d0446) (w 0x18c431985710306 0x91c3c68a590c1e 0x1c7c4ec85cf0496 0x24d43f0877b0fb6)) (q (w 0x13fc31e87d906d6 0xda427f80b3153a 0x56c1b587e10ef6 0x18f43ed89a50cca) (w 0x13aa02dca9d0b9e 0x29bc16180850c6a 0x120c275407783b6 0x2240d78beb0272)))) (q (q (q (w 0x14dc338843f00ee 0x2641b084f902a6 0x1b7c1a182491442 0x44407a871b0dd6) (w 0x1a8c03780250232 0x26944ef871f00fe 0x1f6c3f289cf13b2 0x2a42ec85db0c7a)) (q (w 0x3a012c0a900d6 0x1a6c4a384930a8e 0x3e4d584830a6a 0x9405480bf00d5) (w 0x113449284a6804b 0x15940af80bb008a 0x13fc549406b81b6 0x2c04054406f8baa))) (q (q (w 0x196c0304025804a 0xbec3c18aaa80ef 0x19c04787f10206 0xec0628a1d125a) (w 0x29dc2f383550146 0x140328775133a 0xea042c025008e 0x1453b867102b2)) (q (w 0x3f2042c025010a 0xe0413681db03ba 0x74c339836d0202 0x1fc1ac87470cea) (w 0x31450e407f854a 0x4fc09b408980ce 0x26f434d85470be6 0x2fac00485350906))))) (q (q (q (q (w 0x1c4c080802b0082 0x7543a387270f6e 0xae43f887f30fd6 0x18405b892d02ca) (w 0x152c24686a70156 0x26c302807f0076 0x5c0428063008e 0x1fc01d8089004a)) (q (w 0x18c023809b0c0a 0xbbc00f402b804a 0xe4c09d407f80c6 0x15fc15c83230e8e) (w 0x1fc0558061016e 0x1ccc2cf81d500ea 0x924033836d1582 0xfc151801f067e))) (q (q (w 0x123401580590146 0x152c0238063002e 0x5e012809b010a 0xd643788bc90469) (w 0x3403b401f9016 0x1c3400f803b0f6e 0x1a8c3f9877b015a 0x5940ea892f0fee)) (q (w 0x15c2e780b90136 0x3600b8025008e 0x23b200bc0310091 0x14f459e401f9012) (w 0xda40378394804b 0xc6405803c8057 0x261201ec2b70019 0xed41c1403f817e)))) (q (q (q (w 0x2dec53b8a5d0202 0x29428689a50d46 0x18f456187db0fca 0x130c02940478666) (w 0xd640524053801a 0x26f42ec821280af 0x17c4d28b7b130a 0x2b0c02387db00ae)) (q (w 0x238a023c3330c7a 0x239a02bc8170582 0x245202fc8e90436 0x206400f84f90db2) (w 0x1be50a800c803f 0x1dd407a82d51155 0x2dec23c8bbf0106 0x269445088a9004a))) (q (q (w 0x8c3ec89ab0fb6 0x9631f87e313aa 0x38c17f81c50fad 0x1de00680df00eb) (w 0x22c1f383e30959 0x281c10083cb04be 0x17e43538b6f1686 0xbca03fc00d0b3a)) (q (w 0x109c28485470be6 0x26144768413023e 0x443328ac902b6 0x94011807f175e) (w 0x26944ea879f00ee 0xf4c31f87db0fc6 0x8e028859d0c0a 0xa7c2388253081d))))))))) (q (q (q (q (q (q (q (w 0x2d0c50386270c4a 0x1dc42ce85f90d4e 0x1f6c4d280a70b7e 0x8e02880230c7e) (w 0x964d289bd007d 0x302c2ae863f0fb6 0xd403a40238046 0x35201ac00d0b3a)) (q (w 0x4f454785df142e 0x28410080530116 0x1674261874316de 0x3a201fc00d08ea) (w 0x14600681fd05fa 0x1ac0298021132d 0x130c23a859d01b6 0x159413d837480eb))) (q (q (w 0x8044cb818d00da 0x130c23a859d00a6 0x30c070807480db 0x130c01a803f009a) (w 0x13f4016403580a2 0x35405780ee805b 0x11401686630b7e 0x16742fc8b43140e)) (q (w 0xb601a805108ea 0x26944c2814b11d1 0x1f6c4c0820f0fb2 0x1d6564803f8c7e) (w 0x26940168011161e 0x8c01a863f0fb6 0x17f455e8012805b 0x16744ae80528027)))) (q (q (q (w 0xc0e5808a80ef 0x79414e862904b2 0x19b42f38077151e 0x16742618743005a) (w 0x1de006802308ea 0x34261851d0bbd 0x97412d809080ff 0x167403f80d500f2)) (q (w 0xf6a03cc00d08ea 0x2440b5802104ba 0x78c043806b0772 0x14c50a84a700e6) (w 0x167426180db0a3a 0x1e4070800d08ea 0x86011802d00ee 0x18fc3ec800f0089))) (q (q (w 0x4a2011c6050b62 0x30c1e5801301b2 0xc2402584171466 0x3423a859d09a2) (w 0x2b24010803e8027 0x860118011161e 0x8b41fe842f0bc9 0x11d426883090096)) (q (w 0xa0c077402d801a 0x17e406a8b43015e 0x241a01fc4750b3a 0x472025c8e90582) (w 0x130c253839f0fba 0x441dd8ac900d2 0x269440c84f5008a 0x1a6010863d0fb6))))) (q (q (q (q (w 0x18f43ec85cf001d 0x2f12035c0690b62 0x179c300860d031a 0xfa42bb84a880e7) (w 0x16442cc83cd1802 0xcac07c800f00e6 0x2042d8806b0cca 0x130c3ec87e10ef6)) (q (w 0x1a400f80530402 0x1f6c4d2881909ea 0x38400680210c7a 0x4c4023405380d2) (w 0x83c2e780478042 0x226431f87db1302 0x23c2034c02100a6 0xc2023c021008e))) (q (q (w 0x26144748b73132a 0x2694549866502b6 0x201c023863d0fb6 0x1a431e87db13b2) (w 0x11443c803180a6 0x19b45cc812c808f 0x1f644d289351772 0x10f2029c63d0fb6)) (q (w 0xcac56489d912fa 0x14c31e83bb0fb6 0x340108031008e 0x269403a8bb88063) (w 0x44018863d0fb6 0x235a010c021008e 0x15a018c81b00b6 0xc631e80310bba)))) (q (q (q (w 0x201a00ac81b0029 0x208c02540478b9e 0xce01988fc8097 0x65c541811b0479) (w 0xbf44c5806f00f6 0x81c01881fd15a6 0xcc2e786650656 0x206427a84fd0096)) (q (w 0x16c402287d9003e 0x8431e87db134a 0x22d200fc00d0046 0x11c160801f002a) (w 0x27643ec85b10066 0x1f6c4d2881909fa 0x8401180450c7a 0xe7c2a58094802b))) (q (q (w 0x12342b7885700ba 0xe9c403800d09ea 0x1f6c56489d9134a 0x44010863f161e) (w 0x7e00a80e1002a 0x1994564833300bd 0x263c00889d9134a 0x5600a8021003e)) (q (w 0x3c200fc0990055 0x32010c0f5042e 0x148c06e40239086 0x364539812a8057) (w 0x177c0164031801a 0x342cf86530026 0xb600480148027 0x20ca00ac65b0029)))))) (q (q (q (q (q (w 0xdc46584033808e 0x11e006859d0142 0x12e2df803f0021 0x14e00680db1429) (w 0x3202bc1bf0429 0xd34006405b85fe 0x17e01e80d280bb 0x32034c2db0019)) (q (w 0x38c006406b859a 0x1ce072800c80df 0x3203ac8390019 0x30bc006407795a6) (w 0x1ee0c4800c80f3 0x32001c0030019 0xa14006407f942e 0x20e045800c8103))) (q (q (w 0x27a006c0f90019 0x3fc007403d807a 0x13fc1a280f5010b 0x269440383a70a02) (w 0x1f6c3ec8b0f13b2 0x44302802d0c76 0x202c00f4087802a 0xcc1a280f5010a)) (q (w 0x1f6428084ff13b2 0x18f454983bb0fb6 0xb400a8011010e 0x5606080688023) (w 0x261200fc01100c5 0x1a8c133402d9826 0xd644ce80648067 0x24031c0110076)))) (q (q (q (w 0x1fc45c58060810b 0x2040e681750cb6 0x19404284f900c6 0x21429380270022) (w 0x14a013c01100ca 0x18e00880270242 0x12a4055839f02d9 0x1d40e6851b0cb6)) (q (w 0x1bc00680810656 0x162006c011098e 0x18c006806f9862 0x36008802700a6) (w 0xd64113802f017d 0xec006804100ca 0x9439840278022 0x8c1ac80590dce))) (q (q (w 0x4401d800d0082 0xeb41188032804b 0x1fcc3fb85f30a7a 0x45c52e8a77005a) (w 0xccc03080ab016e 0x1c008801f06b2 0x340208035009e 0xec0128067004e)) (q (w 0x53c10940258022 0x26bc56b89bd0bb2 0x269438a8985023e 0x9402c86e70e62) (w 0x9c2a5833306b2 0x34020848d0076 0x2f2012c011003e 0x3140048aeb09f2))))) (q (q (q (q (w 0x340208025035a 0x92013c01100ca 0x73400a402d8012 0x2b0455f878d0226) (w 0x1fc0018802802b 0x1b454784a50ce2 0x13406183fd0a6a 0x167402884750986)) (q (w 0xe0168027001a 0x293a017c16900ed 0x79c4a680690fe6 0x2a441cf807110ae) (w 0x272019c083095e 0xc9c17a807b01d6 0x2b04005403580d6 0x13ac416878f0a02))) (q (q (w 0x2e00880b70156 0x1e141b08a1905b9 0xe741e18afd137a 0x13629a83ff0806) (w 0x13fc3da80971715 0x18441685bb0a02 0x14e00880b70156 0x1ebc01e870900ad)) (q (w 0x1341cf88570d82 0xca40f5822f00a6 0x14d416f831905f6 0x2dc05580610906) (w 0xf6008801f071a 0x2ac41684ff0015 0x186c2c7400b8022 0xe5c2b2861f0ace)))) (q (q (q (w 0x654005804d0946 0xf4099815f0036 0xd418380eb01da 0x152c30280c100e6) (w 0x10c24189750a6a 0xcc0b4838d0082 0x196c03080270156 0x13c006802f00ce)) (q (w 0x44012802d0006 0x5b41bc89bc8017 0xedc03c81cd0052 0xcc00584af073e) (w 0x19c0208043004e 0x13c016800d005e 0x2dc05580610006 0x2e00880250cb6))) (q (q (w 0x542c081d10001 0x17d43f884051582 0x198c416805d0be6 0x2c27a8a8f0ce2) (w 0x196c03080ab016e 0x120c29a8027004a 0xbc03380410086 0xc027802d001a)) (q (w 0xef453040018022 0x6434d80930bce 0x400e816906ea 0x1bc016800d0006) (w 0x5a000c011005a 0x19428280050c42 0x1e7c001c0110092 0x12428283a70fea))))))) (q (q (q (q (w 0x440328001006e 0x29741e5868e800b 0x28401d81b10062 0x134402d8047038a) (w 0x29da005c0110b3a 0xfc01d85df0056 0x4c26884750012 0x309408b400d8022)) (q (w 0x4405b803b0072 0x14005800d0012 0x44000804908f6 0x1b2c08f8122800b) (w 0x2534058805f0fe6 0x1b04063874d0a1e 0x2ac05b810f0436 0x11ec084804500c2))) (q (q (w 0x124002804f016a 0x16008801f0002 0x1a8c62b80550041 0x1fdc2f986d70462) (w 0xd6452e87f10fe6 0x184024847b022e 0x1140828011003e 0x44ba802300ce)) (q (w 0x3294082400b8022 0x1040058059017e 0x1dca002c011000a 0x12c05a8a65001e) (w 0x2ac2e286a7006e 0x12400284fd0c0a 0xa005c0110002 0x76403e40038002)))) (q (q (q (w 0x29941cf800308ea 0x1fd436b87830f3e 0x12427e86630fe2 0x44028859d0002) (w 0x1fc2001c00b000a 0x12427e86631482 0x140058003016a 0x12000c0110002)) (q (w 0x4400080591862 0x44003803a8003 0x409280038cb6 0x1a6a002c0090022) (w 0xc0088005011a 0x2 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2472306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u115 Z939 115),Z1860,(R u115 Z2845 115)⟩,⟨⟨(R u7 Z296 7),Z3992,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R u57 Z2074 57),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1405,(R u62 Z2339 62),Z3509⟩,⟨(R u7 Z703 7),(R u32 (R Z1608 u28 28) 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3718⟩⟩,⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z986,(R u6 Z1924 6),Z2903⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4018,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1213 u96 96),Z2156,Z3337⟩,⟨Z565,(R Z1451 u61 61),(R Z2380 u126 126),Z3560⟩,⟨(R u32 Z745 32),Z1695,(R u115 Z2681 115),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u7 Z1976 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z421,Z4044,Z421,Z421⟩,(R Z1290 u28 28),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3388⟩,⟨Z618,(R u32 Z1493 32),Z2412,Z3596⟩,⟨(R u1 Z804 1),(R Z1745 u114 114),(R u50 Z2754 50),Z3825⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3970,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),Z2023,(R u62 Z3178 62)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,Z1334,Z2280,Z3443⟩,⟨(R u70 Z664 70),(R u63 (R u32 Z1543 32) 63),Z2481,Z3654⟩,⟨Z873,(R (R Z1825 u44 44) u52 52),(R (R Z2800 u114 114) u126 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3902,(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,(R Z1875 u5 5),Z2863⟩,⟨⟨(R u71 Z303 71),Z3998,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z3319⟩,⟨⟨Z527,Z4120,Z527,Z527⟩,Z1415,(R u62 Z2343 62),Z3515⟩,⟨(R u71 Z714 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u115 Z2627 115),Z3724⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3922,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,(R u70 Z1944 70),Z2908⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4024,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R Z2165 u105 105),Z3352⟩,⟨Z575,(R Z1475 u89 89),(R u43 Z2387 43),Z3568⟩,⟨Z752,(R u50 Z1701 50),Z2691,Z3778⟩⟩,⟨⟨⟨Z164,Z3949,Z164,Z164⟩,(R u6 Z1073 6),(R u71 Z1993 71),Z3096⟩,⟨⟨Z431,Z4051,Z431,Z431⟩,(R Z1294 u58 58),Z2263,Z3415⟩,⟨(R u6 Z635 6),(R u62 Z1499 62),(R (R Z2434 u107 107) u127 127),Z3616⟩,⟨(R u65 Z830 65),(R Z1769 u51 51),(R u50 Z2760 50),Z3830⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3974,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),Z2034,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z469,Z4079,Z469,Z469⟩,(R (R Z1346 u28 28) u59 59),(R Z2301 u61 61),Z3469⟩,⟨(R u70 Z674 70),(R u63 Z1550 63),Z2485,Z3661⟩,⟨(R Z896 u114 114),Z1831,(R u63 Z2808 63),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z973 u28 28) u52 52),(R Z1901 u69 69),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z311 71),Z4006,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1174 32),Z2126,Z3323⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4137,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1422 u96 96),Z2351,Z3524⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3930,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1013,(R u70 Z1951 70),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z376 1),Z4032,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1234 57),(R Z2169 u122 122),Z3375⟩,⟨Z579,(R u32 Z1484 32),(R u63 Z2392 63),Z3574⟩,⟨Z772,(R u50 Z1710 50),Z2700,Z3801⟩⟩,⟨⟨⟨Z190,Z3955,Z190,Z190⟩,Z1079,(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,Z1312,Z2267,Z3427⟩,⟨(R u6 Z644 6),(R (R Z1531 u96 96) u126 126),(R (R Z2456 u44 44) u64 64),Z3633⟩,⟨(R u50 Z849 50),(R Z1794 u107 107),(R u50 Z2765 50),Z3835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3982,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),Z2049,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u43 Z481 43),Z4086,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1356,(R u125 Z2316 125),Z3481⟩,⟨Z686,Z1572,(R u57 (R u50 Z2496 50) 57),Z3696⟩,⟨(R Z921 u51 51),Z1841,(R u63 Z2815 63),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z977 u28 28) u52 52),(R u6 Z1918 6),Z2890⟩,⟨⟨Z315,Z4010,Z315,Z315⟩,Z1186,(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1428,Z2362,Z3546⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R u7 Z1968 7),Z3052⟩,⟨⟨(R u65 Z396 65),Z4037,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1274,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3382⟩,⟨(R Z601 u5 5),(R u62 Z1488 62),(R u63 Z2398 63),Z3579⟩,⟨(R Z791 u96 96),Z1730,(R Z2722 u61 61),Z3818⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3961,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1093 70),Z2011,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z450,Z4065,Z450,Z450⟩,(R (R Z1319 u89 89) u122 122),(R Z2272 u107 107),Z3436⟩,⟨(R u6 Z651 6),(R u63 (R u32 Z1538 32) 63),Z2467,Z3645⟩,⟨(R u50 Z858 50),Z1812,(R u62 (R u50 Z2770 50) 62),Z3858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3986,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),Z2060,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z495,Z4105,Z495,Z495⟩,(R Z1373 u123 123),(R u62 Z2332 62),Z3500⟩,⟨(R u7 Z695 7),(R u32 Z1589 32),(R u50 Z2548 50),Z3712⟩,⟨Z929,Z1849,(R u115 Z2833 115),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u115 Z942 115),Z1866,(R Z2856 u127 127)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3993,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R u57 (R u43 Z2076 43) 57),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R Z522 u107 107),Z4115,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1409,Z2340,Z3510⟩,⟨(R u7 Z704 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3917,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z992,(R u6 Z1925 6),Z2904⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4020,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),Z2158,Z3339⟩,⟨Z567,(R Z1452 u61 61),Z2382,Z3563⟩,⟨Z746,(R u50 Z1696 50),(R u115 Z2682 115),Z3764⟩⟩,⟨⟨⟨Z161,Z3946,Z161,Z161⟩,(R u6 Z1067 6),(R u7 Z1977 7),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z422,Z4045,Z422,Z422⟩,(R (R Z1291 u28 28) u58 58),Z2260,Z3390⟩,⟨Z619,(R u62 (R u32 Z1494 32) 62),(R (R Z2429 u107 107) u127 127),Z3613⟩,⟨Z814,Z1746,(R u62 Z2755 62),Z3827⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3971,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),Z2025,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z463,Z4073,Z463,Z463⟩,Z1339,Z2283,Z3446⟩,⟨(R u70 Z667 70),(R u63 (R u32 Z1544 32) 63),Z2482,Z3656⟩,⟨Z876,Z1826,(R (R Z2801 u114 114) u126 126),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,Z1883,Z2869⟩,⟨⟨(R u71 Z308 71),Z3999,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R u57 Z2083 57),Z3320⟩,⟨⟨Z528,Z4132,Z528,Z528⟩,Z1416,(R u62 Z2345 62),Z3517⟩,⟨(R u71 Z717 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u115 Z2630 115),Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3923,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,(R u70 Z1947 70),Z2909⟩,⟨⟨Z368,Z4027,Z368,Z368⟩,(R u57 Z1229 57),(R (R Z2166 u105 105) u122 122),Z3353⟩,⟨Z576,Z1481,(R u63 (R u43 Z2388 43) 63),Z3569⟩,⟨(R u32 Z755 32),Z1704,Z2692,Z3780⟩⟩,⟨⟨⟨Z187,Z3950,Z187,Z187⟩,(R u6 Z1074 6),(R u71 Z1994 71),Z3097⟩,⟨⟨Z433,Z4052,Z433,Z433⟩,(R (R Z1295 u28 28) u58 58),Z2264,Z3417⟩,⟨(R u6 Z638 6),(R u62 Z1500 62),Z2435,Z3617⟩,⟨(R (R Z840 u89 89) u113 113),(R u115 Z1775 115),(R u62 Z2761 62),Z3831⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3979,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),Z2035,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z474,Z4081,Z474,Z474⟩,(R (R Z1347 u28 28) u59 59),(R Z2302 u61 61),Z3470⟩,⟨(R u70 Z676 70),(R u63 Z1552 63),Z2486,Z3663⟩,⟨Z898,Z1832,Z2809,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z974 u52 52),Z1905,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,Z2135,Z3325⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4142,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1423 u96 96),Z2356,Z3531⟩,⟨(R u71 Z726 71),(R u1 Z1649 1),(R u115 (R Z2643 u113 113) 115),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1025 u5 5),Z1958,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z379 1),Z4033,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1235 57),(R u43 Z2183 43),Z3376⟩,⟨Z580,(R u62 (R u32 Z1485 32) 62),(R u43 Z2393 43),Z3575⟩,⟨Z778,Z1715,Z2704,Z3803⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3956,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z442,Z4059,Z442,Z442⟩,(R Z1316 u89 89),Z2268,Z3432⟩,⟨(R u6 Z647 6),(R (R Z1533 u96 96) u126 126),(R (R Z2458 u44 44) u64 64),Z3641⟩,⟨Z850,Z1799,(R u50 Z2766 50),Z3837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3983,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),Z2051,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u43 Z484 43),Z4087,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1370 u89 89) u123 123),(R Z2324 u105 105),Z3488⟩,⟨(R u7 Z688 7),(R (R Z1582 u96 96) u127 127),(R u57 (R u50 Z2497 50) 57),Z3707⟩,⟨(R Z924 u51 51),Z1846,(R u63 Z2820 63),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R u6 Z1920 6),Z2893⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,(R Z2142 u58 58),Z3331⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,Z1429,Z2366,Z3550⟩,⟨(R u71 Z732 71),(R u65 Z1679 65),(R u115 Z2678 115),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),(R u7 Z1971 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4039,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1275,(R (R u43 Z2192 43) u44 44),Z3384⟩,⟨(R Z602 u5 5),(R u62 Z1490 62),(R u63 (R u43 Z2399 43) 63),Z3589⟩,⟨(R u1 Z795 1),(R Z1742 u114 114),(R Z2725 u61 61),Z3820⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3962,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1095 70),Z2016,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z451,Z4066,Z451,Z451⟩,(R (R Z1320 u89 89) u122 122),(R Z2273 u107 107),Z3437⟩,⟨(R u6 Z653 6),(R u32 Z1539 32),Z2473,Z3651⟩,⟨(R u50 Z860 50),(R (R Z1820 u44 44) u52 52),(R u62 (R u50 Z2771 50) 62),Z3859⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3987,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1142 71),(R u57 (R u43 Z2067 43) 57),Z3307⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,(R (R Z1374 u89 89) u123 123),Z2333,Z3501⟩,⟨(R u7 Z697 7),(R u32 Z1590 32),(R u50 Z2551 50),Z3713⟩,⟨(R u115 Z931 115),Z1850,(R u115 Z2838 115),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3900,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1869,Z2859⟩,⟨⟨(R u71 Z301 71),Z3994,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),(R u57 (R u43 Z2078 43) 57),Z3317⟩,⟨⟨(R Z524 u107 107),Z4118,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1410,(R u62 Z2341 62),Z3512⟩,⟨(R u7 Z706 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u50 Z2566 50) u58 58),Z3721⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3918,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,(R u70 Z1935 70),Z2906⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4021,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),Z2161,Z3341⟩,⟨Z569,(R Z1453 u61 61),(R u43 Z2383 43),Z3564⟩,⟨(R u32 Z749 32),Z1698,(R u115 Z2683 115),Z3775⟩⟩,⟨⟨⟨Z162,Z3947,Z162,Z162⟩,(R u6 Z1069 6),(R u7 Z1978 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z424,Z4048,Z424,Z424⟩,(R (R Z1292 u28 28) u58 58),Z2261,Z3412⟩,⟨(R Z627 u69 69),(R u62 (R u32 Z1496 32) 62),(R (R Z2431 u107 107) u127 127),Z3614⟩,⟨(R u65 Z821 65),(R u43 Z1748 43),(R u62 (R u50 Z2758 50) 62),Z3828⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3972,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),Z2028,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z466,Z4074,Z466,Z466⟩,(R (R Z1344 u28 28) u59 59),(R Z2297 u61 61),Z3456⟩,⟨(R u70 Z670 70),(R u63 Z1547 63),Z2483,Z3658⟩,⟨Z882,Z1828,(R (R Z2804 u114 114) u126 126),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z963,Z1890,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z309 71),Z4000,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1168 32),Z2117,Z3321⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,Z1417,(R u62 Z2346 62),Z3519⟩,⟨(R u71 Z720 71),Z1640,(R u115 Z2639 115),Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3924,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,(R u70 Z1949 70),Z2910⟩,⟨⟨(R u1 Z370 1),Z4028,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R (R Z2167 u105 105) u122 122),Z3372⟩,⟨Z577,(R u32 Z1482 32),(R u43 Z2389 43),Z3570⟩,⟨(R u32 Z758 32),(R u50 Z1705 50),Z2693,Z3782⟩⟩,⟨⟨⟨Z188,Z3951,Z188,Z188⟩,(R u6 Z1076 6),(R u71 Z1997 71),Z3098⟩,⟨⟨Z434,Z4054,Z434,Z434⟩,Z1307,Z2265,Z3424⟩,⟨(R u6 Z641 6),Z1512,Z2439,Z3619⟩,⟨Z845,(R u115 Z1778 115),(R u62 Z2762 62),Z3832⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3980,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z2042,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u43 Z478 43),Z4082,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1348 u59 59),(R u125 Z2305 125),Z3471⟩,⟨(R u70 Z677 70),(R u63 Z1553 63),Z2487,Z3670⟩,⟨Z900,Z1837,Z2810,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z975 u28 28) u52 52),(R u6 Z1912 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4008,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1178 32),(R (R Z2138 u44 44) u58 58),Z3326⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4143,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1426 u96 96),Z2359,Z3534⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),(R u7 Z1965 7),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z383 1),Z4034,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1237,(R u43 Z2185 43),Z3378⟩,⟨Z581,Z1486,(R u63 (R u43 Z2394 43) 63),Z3577⟩,⟨(R Z786 u96 96),Z1721,Z2712,Z3805⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3957,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z443,Z4060,Z443,Z443⟩,(R (R Z1317 u89 89) u122 122),Z2269,Z3433⟩,⟨(R u6 Z648 6),Z1534,(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨(R u50 Z854 50),Z1800,(R u62 Z2767 62),Z3839⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3984,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),Z2054,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u43 Z490 43),Z4102,(R u43 Z490 43),(R u43 Z490 43)⟩,(R (R Z1371 u89 89) u123 123),Z2329,Z3491⟩,⟨(R u7 Z691 7),(R (R Z1583 u96 96) u127 127),(R u57 Z2505 57),Z3708⟩,⟨Z926,Z1847,(R u63 Z2821 63),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3912,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,(R u6 Z1921 6),Z2896⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,(R (R Z2143 u44 44) u58 58),Z3333⟩,⟨⟨Z557,Z4162,Z557,Z557⟩,Z1442,Z2368,Z3553⟩,⟨Z735,(R (R Z1687 u105 105) u113 113),(R u115 Z2679 115),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1056 u69 69),(R u7 Z1973 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4040,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1277,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3385⟩,⟨Z607,(R u62 Z1491 62),(R u63 (R u43 Z2401 43) 63),Z3591⟩,⟨(R u1 Z798 1),(R Z1743 u114 114),(R Z2749 u113 113),Z3823⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3963,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1097 70),Z2019,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z457,Z4068,Z457,Z457⟩,(R Z1321 u122 122),(R Z2274 u107 107),Z3439⟩,⟨Z656,(R u32 Z1540 32),Z2474,Z3652⟩,⟨(R u50 Z863 50),(R (R Z1823 u44 44) u52 52),Z2782,Z3860⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3988,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1144 71),(R u57 Z2070 57),(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1403,(R u62 Z2335 62),Z3505⟩,⟨(R u7 Z700 7),(R u32 Z1595 32),(R u50 Z2560 50),Z3715⟩,⟨(R u115 Z933 115),Z1851,(R u115 Z2839 115),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3901,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,(R Z1874 u5 5),Z2862⟩,⟨⟨(R u71 Z302 71),Z3997,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),(R u57 (R u43 Z2080 43) 57),Z3318⟩,⟨⟨(R Z526 u107 107),Z4119,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1411,Z2342,Z3514⟩,⟨Z709,(R (R u32 Z1611 32) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3921,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,(R u70 Z1938 70),Z2907⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4023,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),(R (R Z2164 u105 105) u122 122),Z3351⟩,⟨Z574,(R u125 Z1458 125),(R u63 Z2385 63),Z3566⟩,⟨(R u32 Z751 32),(R u50 Z1699 50),Z2690,Z3776⟩⟩,⟨⟨⟨Z163,Z3948,Z163,Z163⟩,(R u6 Z1071 6),(R u71 Z1991 71),Z3095⟩,⟨⟨Z425,Z4049,Z425,Z425⟩,(R (R Z1293 u28 28) u58 58),Z2262,Z3413⟩,⟨(R Z628 u69 69),(R u62 (R u32 Z1497 32) 62),(R (R Z2433 u107 107) u127 127),Z3615⟩,⟨(R u65 Z824 65),(R u43 Z1751 43),(R u50 Z2759 50),Z3829⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3973,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,Z2033,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z468,Z4078,Z468,Z468⟩,(R (R Z1345 u28 28) u59 59),(R Z2299 u61 61),Z3460⟩,⟨(R u70 Z673 70),(R u63 Z1549 63),Z2484,Z3660⟩,⟨(R Z894 u114 114),Z1830,Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z972 u28 28),(R Z1900 u69 69),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z310 71),Z4005,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1172 32),Z2122,Z3322⟩,⟨⟨Z532,Z4136,Z532,Z532⟩,Z1421,(R u62 Z2348 62),Z3522⟩,⟨(R u71 Z721 71),(R u1 Z1644 1),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3929,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,(R u70 Z1950 70),Z2911⟩,⟨⟨(R u1 Z373 1),Z4029,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨Z578,(R u32 Z1483 32),(R u63 Z2390 63),Z3572⟩,⟨Z761,(R u50 Z1707 50),(R Z2699 u114 114),Z3783⟩⟩,⟨⟨⟨Z189,Z3952,Z189,Z189⟩,(R u6 Z1077 6),(R u71 Z2000 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z437,Z4055,Z437,Z437⟩,Z1309,Z2266,Z3425⟩,⟨(R u6 Z642 6),Z1513,Z2450,Z3620⟩,⟨Z847,(R u115 Z1784 115),(R u62 (R u50 Z2764 50) 62),Z3833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3981,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z2043,(R u63 Z3231 63)⟩,⟨⟨Z480,Z4085,Z480,Z480⟩,Z1353,(R u125 Z2312 125),Z3472⟩,⟨(R u70 Z679 70),Z1571,(R u57 (R u50 Z2493 50) 57),Z3690⟩,⟨Z903,Z1839,(R u63 Z2814 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z976 u28 28) u52 52),(R u6 Z1915 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1181 32),(R (R Z2140 u44 44) u58 58),Z3327⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4144,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1427 u96 96),Z2360,Z3545⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),(R (R u115 Z2645 115) u123 123),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1030 u5 5),(R u7 Z1967 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z386 1),Z4036,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1269,(R u43 Z2188 43),Z3380⟩,⟨Z587,Z1487,(R u63 Z2396 63),Z3578⟩,⟨(R Z789 u96 96),Z1724,(R Z2721 u61 61),Z3806⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3958,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),Z2005,(R Z3103 u123 123)⟩,⟨⟨Z446,Z4063,Z446,Z446⟩,(R (R Z1318 u89 89) u122 122),(R Z2271 u107 107),Z3434⟩,⟨(R u6 Z650 6),(R u32 Z1535 32),(R (R Z2461 u44 44) u64 64),Z3644⟩,⟨Z856,Z1803,(R u62 Z2768 62),Z3854⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3985,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),Z2059,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u43 Z493 43),Z4104,(R u43 Z493 43),(R u43 Z493 43)⟩,(R (R Z1372 u89 89) u123 123),Z2330,Z3498⟩,⟨(R u7 Z694 7),(R (R Z1584 u96 96) u127 127),(R u50 Z2547 50),Z3710⟩,⟨(R u115 Z928 115),Z1848,(R Z2829 u51 51),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,(R u6 Z1923 6),Z2902⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4017,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1210 u96 96),Z2154,Z3335⟩,⟨Z560,(R Z1450 u61 61),(R Z2379 u126 126),Z3559⟩,⟨Z739,Z1693,(R u115 Z2680 115),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),(R u7 Z1974 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4043,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1286,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3386⟩,⟨Z610,(R u32 Z1492 32),Z2410,Z3593⟩,⟨(R u1 Z800 1),(R Z1744 u114 114),Z2753,Z3824⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3969,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),Z2022,(R (R (R u125 Z3155 125) u126 126) u127 127)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,Z1322,Z2276,Z3441⟩,⟨(R u70 Z661 70),(R u63 (R u32 Z1541 32) 63),Z2477,Z3653⟩,⟨Z866,(R (R Z1824 u44 44) u52 52),Z2783,Z3861⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3991,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),(R u57 Z2072 57),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨Z506,Z4110,Z506,Z506⟩,Z1404,(R u62 Z2337 62),Z3508⟩,⟨(R u7 Z701 7),(R u32 Z1601 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3716⟩,⟨(R u115 Z937 115),Z1852,(R u115 Z2844 115),Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
