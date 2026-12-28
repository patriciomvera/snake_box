import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2464319 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 101716705222823) (lf 128107132035269) (lf 8523735087)) (node (node (lf 139273) (lf 136355548954736) (lf 139273) (lf 139273)) (lf 11879702695) (lf 16040845519) (lf 2089087)) (node (lf 119309428007061) (lf 136901614280857) (lf 122060489179290) (lf 3195173)) (node (lf 14966841503) (lf 860289795624386718) (lf 136355549880488) (lf 15704563818))) (node (node (node (lf 1351813) (lf 12483723322) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 12175328513094859710530) (lf 62129722499121)) (node (lf 3025491222364862709779) (lf 132503030849709) (lf 5704933443) (lf 1153061708313116862)) (node (lf 120407060603027) (lf 279255615845777434) (lf 105181121517887267174711324) (lf 3162419)) (node (lf 3422855203) (lf 5570601027) (lf 130857723322538) (lf 12483354682))) (node (node (node (lf 6198790635083801870468) (lf 138550679928886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3020251173) (lf 5167996997) (lf 9445818464107209818288)) (node (lf 99516339658901) (lf 101167217803412) (lf 119311307415701) (lf 3326211)) (node (lf 4093911069) (lf 11658900734477227884572) (lf 8523604047) (lf 3244363)) (node (lf 99517413531813) (lf 112713432342723) (lf 7584194605) (lf 10201735192))) (node (node (node (lf 918828892453732484) (lf 139651399532616) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 1695823) (lf 141303956185305)) (node (lf 84022336846697872777953286) (lf 3825655833) (lf 119311307448473) (lf 3260687)) (node (lf 6375612447) (lf 4228341791) (lf 6174670880) (lf 3309935)) (node (lf 100616656707747) (lf 647239) (lf 1135037413930401964) (lf 15704662122)))) (node (node (node (node (lf 1204357) (lf 12080971816) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 128107668906121) (lf 132507192090799)) (node (node (lf 1187977) (lf 139654620758136) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 7583965263) (lf 8523595838)) (node (lf 7969822186296669536392) (lf 1116994424628641944) (lf 6241869853) (lf 3162407)) (node (lf 2214846489) (lf 1144019320927797406) (lf 61030211084331) (lf 17046741118))) (node (node (node (lf 188423) (lf 15704948842) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 129206509478091) (lf 62129655382064)) (node (lf 84672462880915) (lf 1080961229026328720) (lf 680003) (lf 141304224751857)) (node (lf 120409073901723) (lf 104466222637226) (lf 8523604059) (lf 3178809)) (node (lf 11208532131) (lf 13356277955) (lf 1941613) (lf 14630838362))) (node (node (node (lf 368657) (lf 119859250413626) (lf 368657) (lf 368657)) (lf 4094042157) (lf 6241787981) (lf 671794)) (node (lf 6641530511650192507012) (lf 34638441930775) (lf 118761551593620) (lf 3227913)) (node (lf 6241624093) (lf 139100906021037) (lf 139652943790286) (lf 3244369)) (node (lf 1368103) (lf 918844288368394372) (lf 8389500973) (lf 1474705))) (node (node (node (lf 9961593105864873607174) (lf 136353669906516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 7449747535) (lf 8389492828)) (node (lf 819742003801809030) (lf 66524279136281) (lf 136354006106264) (lf 3227925)) (node (lf 4228112407) (lf 8523341879) (lf 557092) (lf 3219847)) (node (lf 819750800901554310) (lf 1646665) (lf 69826572574827) (lf 16644186232)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 140203773485231)) (node (lf 1204243) (lf 1450033) (lf 7583965257) (lf 17249067231)) (node (lf 17044376608787) (lf 34638710399003) (lf 68725718605853) (lf 3195179)) (node (lf 270365) (lf 4094042145) (lf 495455339819909162) (lf 10201653272))) (node (node (node (lf 1237127) (lf 17047126142) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 120410416439491) (lf 132507057856721)) (node (lf 46731190542357) (lf 3691405331) (lf 1744981) (lf 3162371)) (node (lf 981886983952629915) (lf 1548349) (lf 778271) (lf 3309887)) (node (lf 1351717) (lf 1613893) (lf 62129722712109) (lf 16107233392))) (node (node (node (lf 630829) (lf 138550948364346) (lf 630829) (lf 630829)) (lf 7315365933) (lf 7315628109) (lf 17047683254)) (node (lf 1677910035) (lf 279253966913945638) (lf 6376022039) (lf 3195149)) (node (lf 10805813397) (lf 851282596235411612) (lf 6376104017) (lf 3318163)) (node (lf 3154452519) (lf 1630279) (lf 132507057873069) (lf 12483436602))) (node (node (node (lf 1302663) (lf 131956025983066) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 7449731143) (lf 68726725247036)) (node (lf 18143619768329) (lf 66524279021593) (lf 423388948615282714) (lf 3211543)) (node (lf 10805829787) (lf 69823216705583) (lf 901158) (lf 10201636888)) (node (lf 26940786663433) (lf 43985364631620) (lf 7584211023) (lf 17046839422)))) (node (node (node (node (lf 1597603) (lf 136350717116456) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 58829979623499) (lf 1974385)) (node (lf 1812127763) (lf 7583703085) (lf 941365585509941392) (lf 17114718431)) (node (lf 10404368998033204142098) (lf 279256166205636650) (lf 8389369933) (lf 3178801)) (node (lf 88521156264080) (lf 32989107322912) (lf 131407546245291) (lf 1474695))) (node (node (node (lf 9740061028098951421958) (lf 119858981978166) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1053937981860438178) (lf 981897982156300482) (lf 141303419117745)) (node (lf 117108257235091) (lf 103916265447573) (lf 50583239802948) (lf 3227907)) (node (lf 1946378261) (lf 68723570860077) (lf 8523604059) (lf 3293509)) (node (lf 1315075283132653602) (lf 5167980613) (lf 68726792478797) (lf 16912539772))) (node (node (node (lf 1679505) (lf 128656283091016) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 14027432133) (lf 17249018041)) (node (lf 30238650327059) (lf 12819308727) (lf 6308904982) (lf 3326221)) (node (lf 1302559) (lf 1135011022027194524) (lf 6308986960) (lf 3162479)) (node (lf 3691307043) (lf 5302198343) (lf 139104396091565) (lf 14228267092))) (node (node (node (lf 1695903) (lf 131957099724906) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 13893198023) (lf 140754468831420)) (node (lf 252219172996694024) (lf 136901614297269) (lf 14899962058) (lf 3195163)) (node (lf 12819095707) (lf 105015911309471) (lf 136905372803241) (lf 12483338298)) (node (lf 252227970163589128) (lf 128106595147973) (lf 7449960527) (lf 102264782405656))))) (node (node (node (node (node (lf 548883) (lf 136349643374616) (lf 548883) (lf 548883)) (lf 128104984289447) (lf 128107668906181) (lf 110621361578709332567638062)) (node (node (lf 270353) (lf 138554572243056) (lf 270353) (lf 270353)) (lf 12819243183) (lf 8781650092566125297862) (lf 69826438225983)) (node (lf 119309428007049) (lf 136901614182553) (lf 6241869909) (lf 3227941)) (node (lf 8191210140627843104918) (lf 1144019321196298414) (lf 131957033337000) (lf 16107217008))) (node (node (node (lf 1613957) (lf 13423247432) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 12175328519692063703115) (lf 62129789829200)) (node (lf 10134659219) (lf 132503030849705) (lf 5704933395) (lf 141304359002361)) (node (lf 120409073885339) (lf 105016045559963) (lf 1826911) (lf 3195187)) (node (lf 2886000675) (lf 5033746499) (lf 1071986469458493610) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009387) (lf 6241755211) (lf 9445818464106941382832)) (node (lf 117108525703317) (lf 103366241058964) (lf 14497259716) (lf 3350935)) (node (lf 6241394717) (lf 103916399665325) (lf 8523603999) (lf 3342667)) (node (lf 774711505958748292) (lf 117111478853827) (lf 68727060930637) (lf 11274616849))) (node (node (node (lf 385055) (lf 119860995244116) (lf 385055) (lf 385055)) (lf 15906218149) (lf 5436465227) (lf 1153058409375531192)) (node (lf 87421443301523) (lf 8120639543) (lf 136903762026649) (lf 3293455)) (node (lf 2080595991) (lf 8523341883) (lf 7315431461) (lf 3342703)) (node (lf 100617059377319) (lf 109964519030918) (lf 1135039063399170220) (lf 16107044881)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 8560262142083443769540) (lf 140203907735759)) (node (node (lf 1319057) (lf 139654889193596) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 5436448841) (lf 69826371108926)) (node (lf 7969822190145161576584) (lf 1116994424494424216) (lf 51133398294605) (lf 3227943)) (node (lf 270367) (lf 4228358177) (lf 60480388161610) (lf 1187847))) (node (node (node (lf 319495) (lf 16107602032) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 120410282221763) (lf 141303419363561)) (node (lf 1220629) (lf 1080961229026295952) (lf 679955) (lf 141304291885304)) (node (lf 120409073868947) (lf 104466222637210) (lf 6376087583) (lf 3178813)) (node (lf 11476967587) (lf 13624713411) (lf 7584194667) (lf 15704342535))) (node (node (node (lf 630801) (lf 128655343566906) (lf 630801) (lf 630801)) (lf 7315267629) (lf 7315529805) (lf 2089209)) (node (lf 7822122132367603810436) (lf 34638307680279) (lf 14295793812) (lf 3293449)) (node (lf 10805813403) (lf 139100906021021) (lf 122610177917086) (lf 3260753)) (node (lf 30239321546787) (lf 954873085387358340) (lf 110016824881924623630434348) (lf 12214255633))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 6375989323) (lf 8389492796)) (node (lf 819742003734659206) (lf 3825541145) (lf 1794139) (lf 3277077)) (node (lf 6375596055) (lf 8523341871) (lf 7248314404) (lf 1089543)) (node (lf 1384489) (lf 44535120453701) (lf 62129856929871) (lf 16912449553)))) (node (node (node (node (lf 1597575) (lf 119858042454056) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 1080995317913600174)) (node (lf 1543675923) (lf 3288719401) (lf 101553901283135817486237712) (lf 17249067199)) (node (lf 50031738724379) (lf 33539064487963) (lf 6241820749) (lf 3244331)) (node (lf 270361) (lf 34088887451696) (lf 59380809154602) (lf 11274616839))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 129206509461699) (lf 132507057856689)) (node (lf 1243008891927830546) (lf 3959840803) (lf 51132995625029) (lf 3187075)) (node (lf 981886983818403986) (lf 4094124077) (lf 8523604047) (lf 3350935)) (node (lf 2751766563) (lf 4899512387) (lf 8389501035) (lf 16643981319))) (node (node (node (lf 1207006484530167824) (lf 139650460008506) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 3984766962290204688420) (lf 14027432139) (lf 2039929)) (node (lf 30238650343447) (lf 279253966913945622) (lf 5570617367) (lf 3244301)) (node (lf 12684894365) (lf 1135011022429913260) (lf 6376103969) (lf 3178861)) (node (lf 3691323431) (lf 4899528771) (lf 139104127639757) (lf 13422362641))) (node (node (node (lf 1433735) (lf 136354072559706) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 7449862223) (lf 68726725247036)) (node (lf 18143619751945) (lf 11511308765289750265880) (lf 414381199000682522) (lf 3227927)) (node (lf 12819112095) (lf 69823216705567) (lf 7382548518) (lf 11275378728)) (node (lf 26940786647049) (lf 40136872591368) (lf 7584210991) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 58829979639883) (lf 62129856946257)) (node (lf 3422740499) (lf 7583703081) (lf 1080978823360118928) (lf 17114718399)) (node (lf 102815008792731) (lf 279256166205636634) (lf 8389369885) (lf 3211569)) (node (lf 1335331) (lf 1597507) (lf 130307900137643) (lf 12214255623))) (node (node (node (lf 9740205143287027277830) (lf 128655075131446) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1053944578930204834) (lf 1053955576194228418) (lf 9445818464107210014928)) (node (lf 99516339626131) (lf 103915996881045) (lf 50583239802900) (lf 3260675)) (node (lf 4093878299) (lf 68723570860061) (lf 6376087583) (lf 3342661)) (node (lf 95119098552483) (lf 5704851525) (lf 68726792478765) (lf 17046683655))) (node (node (node (lf 1417373) (lf 131954818023496) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 15906513101) (lf 16712016089)) (node (lf 2080563219) (lf 855785096552431766) (lf 5503500310) (lf 3162383)) (node (lf 2214846491) (lf 1564735) (lf 6308986912) (lf 3211631)) (node (lf 3691372583) (lf 598087) (lf 1135039063399416012) (lf 14630469649))) (node (node (node (lf 1695919) (lf 136355146301546) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 14966972619) (lf 17181941948)) (node (lf 252219172996677640) (lf 101717107875993) (lf 14899962010) (lf 3244315)) (node (lf 14966579355) (lf 140200551866551) (lf 132506789159081) (lf 13422862408)) (node (lf 252227970163572744) (lf 128107668906183) (lf 7449960495) (lf 116558433779736))))) (node (node (node (node (node (lf 548899) (lf 138548666662936) (lf 548899) (lf 548899)) (lf 101716168335497) (lf 119310502109321) (lf 140203907735787)) (node (node (lf 401425) (lf 139654083887216) (lf 401425) (lf 401425)) (lf 12819226795) (lf 1712209) (lf 8523726942)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 6241869901) (lf 3309861)) (node (lf 1318945) (lf 1144019321196298398) (lf 136355079848104) (lf 16644087928))) (node (node (node (lf 1105927) (lf 14228553812) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 113813212455107) (lf 62129789829168)) (node (lf 10403094675) (lf 132503030833321) (lf 6107586627) (lf 141304359002353)) (node (lf 102815008776339) (lf 103916399583387) (lf 778331) (lf 3277107)) (node (lf 3422871587) (lf 5570617411) (lf 129758144315562) (lf 14227767303))) (node (node (node (lf 7379454313395251101828) (lf 109963645616186) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234859) (lf 7315497035) (lf 9445818463007429755056)) (node (lf 117110136316053) (lf 846777897163456660) (lf 118761551593620) (lf 3178761)) (node (lf 4093878293) (lf 103916399665309) (lf 140202699612367) (lf 3178833)) (node (lf 810740302977712260) (lf 117111747289283) (lf 68727060930605) (lf 11275477032))) (node (node (node (lf 647199) (lf 128657088397396) (lf 647199) (lf 647199)) (lf 15906349229) (lf 5436465223) (lf 2072701)) (node (lf 100615582834835) (lf 31339772715033) (lf 136903761928345) (lf 3326223)) (node (lf 4228112411) (lf 4228309039) (lf 884804) (lf 3252619)) (node (lf 783718705347707014) (lf 113263121064070) (lf 1957999) (lf 16107315312)))) (node (node (node (node (lf 1597573) (lf 102265856147496) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 7969930299079227113608) (lf 140203907735727)) (node (lf 1450129) (lf 16040583343) (lf 62127843418185) (lf 69826371108926)) (node (lf 7969822190145161560200) (lf 1531963) (lf 68725718605909) (lf 3309863)) (node (lf 2214830105) (lf 4228325409) (lf 60480388161578) (lf 1105937))) (node (node (node (lf 581639) (lf 16644472952) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 129206375243971) (lf 132507192074417)) (node (lf 46730922074131) (lf 3959873587) (lf 6107586627) (lf 141304291852528)) (node (lf 837756402579759250) (lf 103366643761306) (lf 778319) (lf 3277117)) (node (lf 11476983971) (lf 13624729795) (lf 68727060930667) (lf 15704580202))) (node (node (node (lf 368669) (lf 131953878499386) (lf 368669) (lf 368669)) (lf 4094009381) (lf 6241755205) (lf 2039991)) (node (lf 1237015) (lf 30239992635415) (lf 118761551593620) (lf 3326217)) (node (lf 10537361557) (lf 139100905971885) (lf 139652943790238) (lf 3342673)) (node (lf 2751782947) (lf 954875284410613892) (lf 139104396091627) (lf 12215001142))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 7449731147) (lf 8389361724)) (node (lf 1253401) (lf 8120639529) (lf 51133398278219) (lf 3326229)) (node (lf 6375858207) (lf 8523341855) (lf 7449665575) (lf 1089553)) (node (lf 26940786663461) (lf 40136939708425) (lf 62129856929839) (lf 16912621692)))) (node (node (node (node (lf 1335443) (lf 128654135607336) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 1144046262788145326)) (node (lf 1812111379) (lf 7583703087) (lf 132505178595529) (lf 141304358887647)) (node (lf 50031738740763) (lf 34638576115739) (lf 8389369941) (lf 3260715)) (node (lf 88521290514576) (lf 34088887451680) (lf 60480320782378) (lf 11275395112))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 129207314800843) (lf 141303419314385)) (node (lf 1243039678521843730) (lf 3959840787) (lf 46734814781461) (lf 3195139)) (node (lf 1286173) (lf 4094124061) (lf 8523603999) (lf 3178821)) (node (lf 3020202019) (lf 46734412128323) (lf 7315742797) (lf 16644104312))) (node (node (node (lf 1286289) (lf 116561655005256) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 13758980293) (lf 17249018089)) (node (lf 2080579607) (lf 252231819058266134) (lf 6375923735) (lf 3260685)) (node (lf 12684861589) (lf 1135011022429913244) (lf 6376005665) (lf 3195245)) (node (lf 30239724199971) (lf 4899528771) (lf 139104127639725) (lf 13422960712))) (node (node (node (lf 1695879) (lf 138553095848026) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 14027448523) (lf 141304224653501)) (node (lf 252219172996694036) (lf 101717107974313) (lf 423388398255423514) (lf 3277079)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 573478) (lf 1474693)) (node (lf 252227970163589156) (lf 43985364631560) (lf 69826572574767) (lf 12080840728)))) (node (node (node (node (lf 1122437) (lf 139649252048936) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 58829979607107) (lf 62129856946225)) (node (lf 5570224147) (lf 91882494582086001678942224) (lf 696403) (lf 17114587327)) (node (lf 120407194837147) (lf 279256166205571098) (lf 68725718556749) (lf 3244337)) (node (lf 2617548835) (lf 4765294659) (lf 131407411765419) (lf 12214919222))) (node (node (node (lf 9740205152083120300038) (lf 131953610063926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417261) (lf 1679437) (lf 9445818464107210014896)) (node (lf 117108525670547) (lf 103366442524836) (lf 46734747664404) (lf 3285391)) (node (lf 6241361947) (lf 8389107757) (lf 69825364451407) (lf 3162443)) (node (lf 99517145063587) (lf 5704884293) (lf 8389533805) (lf 17046757502))) (node (node (node (lf 1679517) (lf 136352864600136) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 15906480325) (lf 16712016057)) (node (lf 3691175955) (lf 1515577) (lf 6308806678) (lf 3211535)) (node (lf 2214846487) (lf 4228341815) (lf 51683221176352) (lf 3244399)) (node (lf 88858040197222780681601030) (lf 5302181955) (lf 1135039063399415980) (lf 14630920282))) (node (node (node (lf 927837191354318982) (lf 138554169589866) (lf 927837191354318982) (lf 927837191354318982)) (lf 4058562945784431853606) (lf 16040714443) (lf 140754468831420)) (node (lf 119307280507029) (lf 101716973658265) (lf 122060489179290) (lf 3277083)) (node (lf 12819095703) (lf 140200551866543) (lf 136904835670185) (lf 14228168788)) (node (lf 92919941079177) (lf 119310502125705) (lf 69826438324271) (lf 119856968712216))))) (node (node (node (node (node (lf 1161964990027153414) (lf 139648178307096) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 128105521160359) (lf 128106595131529) (lf 132507192090831)) (node (node (lf 663569) (lf 138555109113976) (lf 663569) (lf 663569)) (lf 16040452267) (lf 5436465225) (lf 8523726910)) (node (lf 7969714099905612644488) (lf 1116994424628740248) (lf 8389369947) (lf 3326245)) (node (lf 2214846489) (lf 1144019321196232862) (lf 1925227) (lf 16912523388))) (node (node (node (lf 73735) (lf 14631207002) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 120410416455883) (lf 62129789599792)) (node (lf 10403111059) (lf 797232803100295312) (lf 745555) (lf 141304358969585)) (node (lf 120407194820755) (lf 105015911211163) (lf 6376087631) (lf 3309875)) (node (lf 3422904355) (lf 369335856072785987) (lf 130857655943338) (lf 14228185172))) (node (node (node (lf 237585) (lf 116560715481146) (lf 237585) (lf 237585)) (lf 3288703013) (lf 5436448837) (lf 679987)) (node (lf 117110136348821) (lf 1499191) (lf 14497259668) (lf 3211529)) (node (lf 6241361941) (lf 139100906021045) (lf 140202699612319) (lf 3211601)) (node (lf 810742502000967812) (lf 117111747322053) (lf 8389501005) (lf 1474577))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 6376005711) (lf 68726792364093)) (node (lf 711652314142883974) (lf 66524279136297) (lf 136354006204568) (lf 3178773)) (node (lf 6375596059) (lf 4228309023) (lf 884772) (lf 3187075)) (node (lf 819750800968704134) (lf 113263053914246) (lf 7584211051) (lf 16643981329)))) (node (node (node (node (lf 1204359) (lf 109962437656616) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 140203773485263)) (node (lf 1712273) (lf 8781505959783715651750) (lf 7583965261) (lf 17249067247)) (node (lf 1269787) (lf 34638710399027) (lf 68725718605901) (lf 3162411)) (node (lf 2214830105) (lf 4094107681) (lf 495455339819909162) (lf 1187975))) (node (node (node (lf 1122439) (lf 16912908412) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 129207314784459) (lf 141303419347177)) (node (lf 46731190509587) (lf 3691405347) (lf 6107586579) (lf 141304157634800)) (node (lf 981871590655615122) (lf 104466155389082) (lf 1040479) (lf 3309885)) (node (lf 93469629776035) (lf 111063963566275) (lf 62129722712141) (lf 16107044871))) (node (node (node (lf 630813) (lf 136351925076026) (lf 630813) (lf 630813)) (lf 7315234853) (lf 7315497029) (lf 2089143)) (node (lf 30238247673875) (lf 34638307581975) (lf 6376022087) (lf 3178765)) (node (lf 12684861595) (lf 139100905971869) (lf 139652943691934) (lf 3277149)) (node (lf 30239724216359) (lf 954875284611965060) (lf 132507057873101) (lf 12482723857))) (node (node (node (lf 1695889) (lf 128657491050586) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 6375989319) (lf 68726725247036)) (node (lf 18143619768341) (lf 8120639513) (lf 423388948615282762) (lf 3162391)) (node (lf 3468267126628559306774) (lf 69823216705591) (lf 901190) (lf 1187973)) (node (lf 22542605918217) (lf 44535120453641) (lf 8523751535) (lf 17046683665)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 1663051) (lf 1144045712696787118)) (node (lf 3422724115) (lf 3288703017) (lf 132505178579145) (lf 141304358756543)) (node (lf 10404224882845128286226) (lf 2287666513556575436826) (lf 6241820701) (lf 3309867)) (node (lf 88521290481808) (lf 34088618950688) (lf 131407546245323) (lf 1474567))) (node (node (node (lf 40134926082057) (lf 116560447045686) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 129207314768067) (lf 141303419314353)) (node (lf 99516071190675) (lf 11289668611578869858322) (lf 51132995510293) (lf 3219847)) (node (lf 2214830107) (lf 8389107771) (lf 6376087631) (lf 3227973)) (node (lf 3020234789) (lf 5704818755) (lf 7315742765) (lf 16912449543))) (node (node (node (lf 1417361) (lf 119860189937736) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 15906480331) (lf 17249018073)) (node (lf 3691192343) (lf 279253966913847318) (lf 6308905030) (lf 3293453)) (node (lf 846764701413228692) (lf 1135011022429847708) (lf 6241787937) (lf 3342701)) (node (lf 3154436131) (lf 5302198343) (lf 139104396091597) (lf 14227767313))) (node (node (node (lf 1433759) (lf 139652607492186) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 14966989007) (lf 17181941996)) (node (lf 252215324504653832) (lf 101717107974297) (lf 122610245001371) (lf 3162395)) (node (lf 10671579287) (lf 105015911309487) (lf 136905372803273) (lf 12214902838)) (node (lf 252224121671548936) (lf 43985364615176) (lf 8523735147) (lf 100065759117336)))) (node (node (node (node (lf 1220741) (lf 12215287862) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 12175256455500821782594) (lf 62129856716849)) (node (lf 3422773267) (lf 97318524526761) (lf 6107603027) (lf 140203773386943)) (node (lf 102814874558611) (lf 270248416591036442) (lf 68725718556701) (lf 3309873)) (node (lf 2885984291) (lf 5033730115) (lf 130857723322570) (lf 12482723847))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 5436448843) (lf 8892402629997261095088)) (node (lf 117110136283283) (lf 103366442524820) (lf 50583239688212) (lf 3318163)) (node (lf 2214830101) (lf 8389107741) (lf 69825364451359) (lf 3195211)) (node (lf 99517413499043) (lf 11953868503918762827842) (lf 7584194637) (lf 10200743953))) (node (node (node (lf 1679533) (lf 138551887888456) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 1062963875027697860) (lf 16711884985)) (node (lf 3691241495) (lf 3825655849) (lf 136903762026697) (lf 3244303)) (node (lf 4228128799) (lf 4228341807) (lf 6308888608) (lf 3285391)) (node (lf 96218610196643) (lf 581699) (lf 1080994218401956012) (lf 15704342545))) (node (node (node (lf 1187857) (lf 139653681234026) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 14966972615) (lf 16980476092)) (node (lf 119307280490633) (lf 136901614280873) (lf 14698496154) (lf 3178789)) (node (lf 14966579351) (lf 140200551866527) (lf 136355549880520) (lf 14630821978)) (node (lf 128104447402149) (lf 119311039013061) (lf 8523735119) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x534096806b00c1 0x207a446c01f014a 0xb7415e888f85c6 0x224e176880a9123) (w 0x167a44ac0c50991 0x1b7403448978756 0x1ad43b486dc9133 0x76c44dc00700d2)) (q (w 0xdbc343489d83b2 0x22862a284f8913f 0x174c03048a3886a 0x1d9c3a248a58baa) (w 0x6c42b348a78db6 0x1ac43b386ce9153 0x1a455c00700a6 0x179c2b848ad8d62))) (q (q (w 0x14c35b86d0915f 0x18236ec6dd1163 0x16842d3826508ae 0x22d61a588a49167) (w 0xb4a45bc1d305a1 0x4ac27d48b981ae 0xcac0c084fa9177 0x22fe05584ba917b)) (q (w 0x2272460c6db00d1 0x19da461c0df01ba 0x115c27f48c588ae 0x23262d9858a918f) (w 0x169a465c5ab0b19 0x9ac11048cd846a 0x234624f8648919f 0x1c52469c3bb0ad1)))) (q (q (q (w 0x135a38ac6fd0ebe 0x129c29b88d587c2 0x135c239856e91af 0x1d9438548d987c2) (w 0xf661ec856e8e17 0x1a1a46dc5070cd9 0x14a434448dd8bde 0x2386291868891bf)) (q (w 0x1402471c3c50985 0xcdc33648e5886a 0x23a61a3832a91cf 0x23ae26b84710d09) (w 0x159a476c52f0d11 0x1da437c48ef8b7a 0x1a2423986868df3 0x23ce0c0838891e3))) (q (q (w 0x130a37bc7670ded 0x176403048f5878e 0x23e6234868491ef 0x1f247dc5330abe) (w 0xdec19548fd8512 0x24062f7857091ff 0x15ba481c3db0ae9 0x175c47b49058bde)) (q (w 0x241e2ff868491ef 0x13c2484c5bd0cd1 0x157a485c4a70a4a 0x1b0c372490d8922) (w 0x119c47c46c380d2 0xcdc2de866a8dcb 0x243e1ed856e91f3 0x14bc488c3690d11))))) (q (q (q (q (w 0x24561b486869227 0x156a48bc36f11d9 0x179434249198a4a 0x24760ef82129237) (w 0xd4a48fc03701f5 0xf321a9c35500b6 0x1cf21aac3ab08aa 0xeec2b2473d8ece)) (q (w 0x248e2d686689243 0x135a492c5b30cd1 0x1acc456492787b6 0x24a61ad8328915b) (w 0x14a495c5150cd1 0x16ac490492d8d9e 0x24c62d48566925f 0x15ca499c1c90ae1))) (q (q (w 0x15ce2f281c907a2 0x15ec3218211081e 0x24d6047808d0112 0x1fc06780d31139) (w 0xd1c33d40cf8f16 0x1ac1c087c9126f 0x230c26e493980da 0x1e2c03f86a10a46)) (q (w 0x17dc3f885f90bca 0x193c3e689390ada 0x178448185f70fe2 0x15c48785e50c82) (w 0xecc047808d00b2 0x6c41d889350faa 0xb8c3e649358fc2 0x24d42b249398c9e)))) (q (q (q (w 0x15bc1ed87d4926b 0x190432285e50af6 0x23c04689350b52 0x15ec48187d48c8b) (w 0x22410782170392 0xd9c1cb4935811a 0x1a414e893b8316 0x1acc35b86db0e36)) (q (w 0x1b3c36885fb0bf2 0xcfc19e8053121e 0x19a43358565089a 0x7ac3c5807f0b66) (w 0xbd43e682dd0c32 0x24f62fb89148da3 0x103c10885730c7d 0x15943ea83b10af6))) (q (q (w 0x1fb42f085b30da2 0x1f3449e87f10d4a 0x22402c805705ea 0x1f8449a808f011a) (w 0x1634222841e8ae7 0x15cc3e446d18b2a 0x188a2b9c1b10c8a 0x2b407b46458922)) (q (w 0x1ce4003803d077e 0x1afc06786b10d8e 0x1f043e686b30d6e 0xbd437f87010e0a) (w 0xb743e481b905fa 0xfac2328247041e 0x7240ce839d088e 0x15c42b786230c4a)))))) (q (q (q (q (q (w 0x234044807f0aca 0x179c0f581b10f16 0x1f842b987e50b56 0x9341238398819f) (w 0x15ce36e806887d7 0xd9c0b746b78322 0x64406e81110a62 0x5be3b486b48223)) (q (w 0x3e235ac5ab0ac9 0xbe43e686bf81ae 0xb9435f46dd85ba 0xb9432687cc85cb) (w 0x1b3c029818f0f82 0x12ac00386b10d66 0x138c3e0878b00fe 0x19ac19882bc85cb))) (q (q (w 0x1b760c986dc8d7f 0x1f4449ac2ad0c91 0xaf43f6893f868e 0x19343e686dd0d7e) (w 0x6cc0db81b105ca 0xecc1dc85630f92 0x1f6427187c1006e 0xb9606787c50776)) (q (w 0x22aa35fc6a90ced 0x1e2c03f80ad0162 0x1f3415886488dbb 0x24406582c105f2) (w 0x1b3c35986b1000e 0x1b7425d851700a6 0x1f041de83b7093a 0x1f5426f84e50fb2)))) (q (q (q (w 0x1fc02a876f05ca 0x6cc0db81b10f16 0xb9606787c50f92 0x1fb417cc5b30cd5) (w 0x250e05582c09283 0x1f924a2c49d097a 0x16cc2d587ed0d7e 0xb943f085650b52)) (q (w 0xe640f980fa85cb 0x15924a3c2f10326 0x252e2da8949877a 0x25364a18331128d) (w 0x19fa4a7c1d30ae9 0xec426549518b52 0xb0c49f87cc92a7 0x192249fc10105ee))) (q (q (w 0xd1c00387d1056a 0x24fc4a282bd076e 0x14c36786b30d62 0x1fc28a85170fda) (w 0x1fb24a2c49d0f16 0xb0c49f83310cde 0x12ec2b180ab0582 0x6c427389450972)) (q (w 0x1f644a587d9093a 0x1f240d981b70fc2 0x19be17280cf0f8a 0x1fa24a2c0c50581) (w 0x25143e082e5129a 0x33c3e287c90cde 0x16cc338494d8362 0x6c44a682bc92ab))))) (q (q (q (q (w 0x64c07a494d8f92 0x14a4acc2dd12af 0xcfc2b28669089a 0x148c27c495b8b66) (w 0xcac2ad812f12bb 0x10ec4ad83410292 0x1cac35d80070736 0x1c9435986bd0d9e)) (q (w 0xc3c3e882b70e42 0x1bc035805900aa 0xd6c3f0878b00fe 0x1c8632787f080ab) (w 0x107427a47258a5e 0xd0429084a50622 0x1ac4396874f000e 0x1b3c36a86b30d7a))) (q (q (w 0x157c0a4844900a6 0x1fc33287250ab6 0xc4625887e10f16 0x1b3c252c4a91159) (w 0xc443f6895b0c92 0x3c44a3839700aa 0x6dc3c5807f03e6 0x1f3406880bf0366)) (q (w 0xb74055895901ae 0x1f8417287e90cde 0x33c3e287c9129a 0xecc1e983f280ab) (w 0x14861dc85648623 0x154358c19301f5 0xb0c4a682dd0156 0xb0a02ac7c90362)))) (q (q (q (w 0x1543e086bd818a 0x15633787c90362 0xd7416881ed0725 0x24fc1a386470fa2) (w 0x1f3419882dd0362 0xcc43e4894105ee 0xe541b187208cdf 0x1fb41a387d10326)) (q (w 0xcc416e830905f2 0x15433787c10f92 0x33c3e282e5129a 0x254c2b240558fc2) (w 0xb962f28570819f 0x18a2337c5f70ae1 0xab416946cf8922 0x1c9629786848e43))) (q (q (w 0x17dc2b7474f8bd2 0x25063528676927f 0x12ea4a3c1930729 0x1a9433c494d893a) (w 0x256e1b188de92b3 0x19222f4c5e90d09 0x2586156895f893a 0x19fa4b1c5b30acd)) (q (w 0x17dc34249658662 0x1fc44b4c52f12cf 0x16a42d587e51282 0x1544b187ed0ace) (w 0xd6c344496b8fc2 0x25be2f2856e92db 0x15624b8c5ab0acd 0x127425c49738a4a))))))) (q (q (q (q (q (q (w 0x25de1dd84b892eb 0x19024bcc29b0c49 0x23c04686050b9a 0x25f606b84d892f7) (w 0x156a4bfc49d09b1 0xcc433649818326 0x2616055894c9307 0x249a4c3c64f0f99)) (q (w 0x7642b84989893a 0x26360e985709317 0x15924c7c5ef0d09 0x246c32049918b52) (w 0x26561d884c89327 0xc1618280c50611 0xb021c5c38b0ab5 0x2fc16149978612))) (q (q (w 0x25be1e8896e9333 0x1ace35981db1181 0x19a2460c5e70add 0x18542cf499b8b52) (w 0x1f843028640933b 0x268634c859e933f 0x15924d1c5bd0ce5 0xec42b249a58b7a)) (q (w 0x26a620687d4934f 0x13624d5c1b10ad1 0x1a224d6c4a70a4a 0x129c26c49af86de) (w 0x129c29289269363 0x26d62f2890e9367 0x1a24dbc3db09b5 0x230c16846df8dbe)))) (q (q (q (w 0xd8c34349b985a6 0x26f625389269377 0x19224dfc5e50d0d 0x192c3f849c1894e) (w 0x2716294898e9387 0x12444e3c1930ac1 0x272e1dd83f09393 0x24824e6c5e50b41)) (q (w 0x5042ad49cf8b7a 0xf441ed89a893a3 0x18a24d4c08f0112 0x27562d489d38536) (w 0x159a4ebc1c90ae9 0xf6c4e549d98b82 0x1d7c37a49db8922 0x1bd603480e10dc2))) (q (q (w 0x132a3acc7670eb1 0x23da4eec01f0046 0x10ea4efc01f02aa 0x1d9c36d49e18756) (w 0x278e0a784fe8db7 0xd424f2c7b500f9 0x8c26449e784be 0x183432149e9803e)) (q (w 0xcc47e49eb8546 0x27b61ae82d091fb 0x116c24c49ef855a 0x27c619b884a88b7) (w 0xb0415e81550195 0x27d60c0838693e7 0x27de02e805f06a1 0x14b42af846509ad))))) (q (q (q (q (w 0x27ee2a1868893f3 0x274628d89d10cd9 0x13724fec0d709b9 0x1dc1c149ff87b6) (w 0x23140304383870a 0x13ec27c8265029e 0x177a500c67b070b 0x1772501c05d00b6)) (q (w 0x22ca2edc5db00be 0x17761978329029e 0x219a502c4a710c5 0xcc43354a078b7a) (w 0xf44242840c9413 0x283611a83289417 0x1a2507c5290d09 0x1fea453c493114e))) (q (q (w 0x141c3344a1181ae 0xfc272810a9427 0x285e11c8328942b 0x198a50cc03f0209) (w 0x1c9250dc57d09ca 0x1d9439b4a1d8bde 0x1ce63a887388e6f 0x19a20b7c16f000d)) (q (w 0xec41f84a1f8a32 0x288e28388629443 0x289629c84a709ad 0x1b5e02987510dad) (w 0x289e4be864705a9 0x28a613d827905a1 0x8e2515c24d0acd 0x1b6c0344a2d84b6)))) (q (q (q (w 0x28be2f289328db7 0x182518c22d0651 0xcaa519c5cf0ba2 0x166c27f4a3582f6) (w 0x28e601f810c946f 0x167a51dc4350905 0x10d427c4a3d886a 0x290602f8358947f)) (q (w 0x290e15781b90acd 0x27821aac02306a9 0x840e249e188aa 0x70e01081c2838b) (w 0xf3a0e3c021038d 0x8c1e443cf8046 0xf3601183cc8793 0x7a20f2c03303c9))) (q (q (w 0x22c0ca41e98066 0xaa604682a8832b 0x79a075c03101d5 0xc407441e78066) (w 0x39e01880e681d3 0x10a467c23f119d 0x22c0cc4043805e 0x10601780408333)) (q (w 0xaaa0cbc08b032d 0x23415342ab811a 0x32e00f80ca854f 0x126a064c01f0191) (w 0x23c24c449b811e 0x11601780448933 0xf921e5c0230795 0xd41f143e5806a)))))) (q (q (q (q (q (w 0xf9e01a83e687c7 0x116a4bdc6a512f5 0x21c249445b811e 0x77601581dc8927) (w 0xa72070c02901c1 0xc0c50a429d810a 0x286e1818a1a942b 0x2272522c5e7121d)) (q (w 0xa4461489d8056 0x1ae635c80069187 0x1a35dc6bb000d 0x1b5402940078d82) (w 0x1b4e36980528d83 0x1a2029c6d900a5 0x1b8c03446d58dc2 0x1b6639382b680d3))) (q (q (w 0x1bba15bc723056d 0x1d9c38446e18ece 0x1bbe3b3870e8dc7 0x1c42380c7690e01) (w 0x1da439f47098ed2 0x1c463b487548e1f 0x1b2215bc769056d 0x1d9437446c98eca)) (q (w 0x1bce3b286f28dd3 0x1ae2381c7650e05 0x1d7c3a546b98eca 0x1aee3af86ba8e47) (w 0x1b52360c75f0d81 0x1d4436546d58ebe 0x1a63a880688d97 0x1b32376c7330dd9)))) (q (q (q (w 0x1ccc38346cd8e66 0x1e39980068e0f 0x6a029c73300a5 0x1d400d40318062) (w 0x96012801a80eb 0x6a017c02f0035 0xd400d40338066 0x1c6038801a806b)) (q (w 0x6a039c0730035 0x1e3c00d47278f1a 0x1cfe3d4801a8e67 0x6a3a5c7a10035) (w 0x1e4400d47518f2a 0x1d7e3cc801a8eab 0x6a3b2c7a30035 0x1ef400d47678f5a))) (q (q (w 0x1e363da801a8ed3 0x6a3c7c7b90035 0x1e9c00d47918f3a 0x6e3d8801a8f2b) (w 0x1f2007c00f00f9 0x4c03e40118022 0xf6013803c8027 0xea01cc0270071)) (q (w 0x20401e4027804e 0xe604080388077 0x10a013c081004d 0x74020403d803a) (w 0x10e00e80448083 0xba012c76b0049 0x1db4393402f803a 0x1f63b78732808b))))) (q (q (q (q (w 0x1d2a393c77f0e7d 0x1dcc3a847338ef2 0x1d2e3b887548e7f 0x1d923a8c7750ebd) (w 0x1e043b347558ef6 0x1d963c487688ebf 0x1e3a3b3c7850f19 0x1ddc3c847698f0e)) (q (w 0x1dc63be87948edf 0x159a00dc7830035 0xb7c45b477b836e 0xe623bfc2ad06ba) (w 0x169a3c0c19305d6 0xeba3c2c59f04b6 0xb7c1c94787886e 0x9840e1478d86ba))) (q (q (w 0x2fc3c7c2c1057e 0x134e26982d48f23 0x1e560e986490aea 0x1e423ccc05d0259) (w 0x141c3934791802a 0x1ff406b88388f3b 0xbac16f87f68f43 0x202c17087f28f47)) (q (w 0x22402147a38f46 0x18ac317859e8087 0x1d4038854e8f4f 0x153403c85488f53) (w 0x8400f82c08a93 0x1eb603b854e8a9b 0x210a3d8c4810c2a 0x21e23dac81d129e)))) (q (q (q (w 0x20ca3dcc5bd0b66 0x16cc2b247bd9222 0x29260bd812c948f 0x2214525c5e70b15) (w 0x16cc43f4a4d90fe 0x1a22528c565149f 0x1ef63de8a5386c6 0x3a252ac47f07cd)) (q (w 0x11ec1d740e982fe 0x1e1411b4a5788fe 0x296603d847b0b4e 0x168252dca330b3d) (w 0x6ba52ec2351466 0x21da52fc2870516 0x16cc41d4a618a0e 0xba417387f294c7))) (q (q (w 0x202c17887f694cb 0x100c31f4a6594ca 0xd7418d4a6787fe 0x15ca535c84b14d3) (w 0x1772536c48f0912 0x11fc2094a6f846a 0x141c4394a7188ee 0x29d611385a294e7)) (q (w 0x21da53bc2ad05a1 0x202253cc52f0a4a 0x1be444c4a7b85da 0x29fe292882694fb) (w 0x12e2540c2ad0f29 0x2a162898a83877a 0x1dea543c64d103d 0x16dc1294a898b6e)))))))) (q (q (q (q (q (q (q (w 0x26409b81169517 0x29f408b413782ba 0x2a36003873a94fb 0x4c00780110e4d) (w 0x20c2af47dd8fba 0x11444964a8f810e 0x2a4e476888a9523 0x2a2a54ac36311d9)) (q (w 0x6dc19982970436 0x3be077855a9517 0x2a5e1b983710ae5 0x12ea54cc29b0d9d) (w 0x74c3374a9b8a06 0x2a7e14d8392953b 0x1cd2550c48b0ab1 0x12142ac4aa38db6))) (q (q (w 0x7440e6889a954b 0x2aa62568648954f 0x2aae2e580530ead 0x25da556c4af0d71) (w 0x2a82557c49f0a06 0x128c4564ab18a26 0x17bc44f4ab38942 0x2ade25a8568956b)) (q (w 0x2ae628b85131161 0x278a2fec5fd0d0d 0x11741e480610756 0x277426384cb09be) (w 0x29452449e384ca 0x55403088c509fe 0x9944ee8a0113c6 0x27824f1c67b0cee)))) (q (q (q (w 0xe1433b4a0188f6 0x193442043858cf6 0x148c5294abb922e 0x16d62da858c957b) (w 0x2afe2df848f0c45 0xca560c03707ed 0xe52561c013001e 0x8ac2d04ac58316)) (q (w 0x46438a8222958f 0x2b2637285588e2b 0xed625083b50971 0x24b455c83bd097d) (w 0xc6a565c6db1132 0x7d2566c331021e 0x7ea567c27104f2 0x210a568c081010a))) (q (q (w 0xd744214ad38c9a 0x6b60d6823695ab 0x1ae44968ab90769 0x2b5e36d88990dbe) (w 0x2b6625084a302dd 0x5ba56dc52f12fd 0xfca56ec92d076a 0x2bc0b74adf8776)) (q (w 0x12e41de83b7125a 0x226455c8ad90976 0x17bc4154ae18db6 0x1b6c56e889895c7) (w 0x2b262998ac895bb 0x135a572c541120d 0x15044754ae788e2 0x2ba62e4892c91d7))))) (q (q (q (q (w 0x1362575c6fd0231 0xc7a576c4ab0132 0x12ac26c4aef8346 0x2740704af18126) (w 0x2a82579c4dd09ae 0x443b34aa18a32 0x2bde008873e95eb 0x2be60b6852d1131)) (q (w 0x121e24383d707e9 0x2bee0b180990231 0x1d42511c5151445 0x1f2400780130022) (w 0x2bfe19b894695fb 0x19aa580c4530931 0x55a581c3390b92 0x17243bd4b05817a))) (q (q (w 0xdcc1b88898960f 0x19ac122831886e3 0x20c2b042458672 0x8642d04b09810e) (w 0x2c360e98a769617 0x2c3e0a680a50191 0x156a588c4170b3d 0x13fa589c55f0892)) (q (w 0x44c2784b1582f6 0x16bc31141138a12 0x1bbc111448d891a 0x2c662478558962f) (w 0x13e258dc2590b41 0x17043124b15962a 0x2c7e4c78882963b 0x652590c49d09ad)))) (q (q (q (w 0x426084810b02a2 0x135a591c08714d9 0x2ac2654b258952 0x6440a3855a964f) (w 0xf4e1e98b249653 0xfc2595c6c90da5 0x2c3c2654b2d87b6 0x11541e44b2f89f6)) (q (w 0x15c2599c3ab1663 0x2a544184b35839a 0x2ce60c98396966f 0x17143354b3b85d6) (w 0x24b259ec3390b8b 0x19b2550c9d11542 0x19a259fc51b0676 0x2cfc49685190b86))) (q (q (w 0xec435a4b41967a 0x2d16029874c9687 0x2d1e016802909b5 0x189a5a4c95f0ef9) (w 0x188a5a5c087010a 0xf6c42a4b4d8b56 0x2d462fb8686969f 0xd4256fc03715bd)) (q (w 0x1bdc57d4b5384ca 0x2d5e13a889896ab 0x2d660cf82410445 0x13c25adc0a30191) (w 0xfdc3e94b5d893e 0x130a5afc0870102 0x14f44834b618762 0x4400980308a7b)))))) (q (q (q (q (q (w 0x2d9601f841096c7 0x2d9e169827705a9 0x11bc5b4c16d1131 0x2db601688b116d7) (w 0xca25b7c441077d 0xd9c36d4b7186f6 0xe625b9c2d316ce 0x28b25bac33f031a)) (q (w 0x2dde195832d050a 0x9ce13981a30441 0x2de61958259065d 0xcac197825906b1) (w 0x2df629689fc96f7 0x13fa1d4c3a907cd 0x11740304b7f8246 0x2e0633b83490696))) (q (q (w 0x2e0e1a6834f00c1 0x2e161ef83e11135 0xafa5c3c3310585 0x2e2e1808b89818a) (w 0x2e362e4833d0ce5 0x13fa5c7c52f0f79 0x12744be4b9188f6 0x2e5628a866c9727)) (q (w 0x22aa5cbc5bd0035 0x2a9a5ccc3bd076e 0x1cfa5cdc57501aa 0x17342cf4b9d83a6) (w 0x2e8629c8910973f 0x6e23c6c29b0f19 0x2e965598ba38dfe 0x14544eec9dd0ee1)))) (q (q (q (w 0x2e9e006800b0012 0x15825d4c2330b41 0x28a43124bab8922 0x5144a64bad852a) (w 0x4fc4a64baf8292 0x2ec65d783950286 0x1126223844912e9 0x2ece1cb81410725)) (q (w 0x13ea1b9c37313f5 0x151c27c49fb8252 0x2ede28a8908976b 0x15ba5dcc0df09b1) (w 0xe7c20f4bbb87c2 0x19a2236c46d177b 0x26225dfc5c70a3a 0x1b043964bc18a5e))) (q (q (w 0x2f0e50e801a8e5b 0x6a5e2c095022d 0x14bc5c94bc7934a 0x129c292897c9793) (w 0x8cc1be832e9797 0x2f3e1468388979b 0x15d25e8c233065d 0x91c1c94bd389aa)) (q (w 0x2f5e1be832897ab 0x2f661b281db05a1 0x2f6e24f850d0975 0x19b25eec0d70e95) (w 0xb742a64bdf8a1a 0x13245a4454d8eea 0xb0a5a4c023003e 0x1dd400f80211412))))) (q (q (q (q (w 0x2e9c4c14be18b7a 0x2f8e1db84b8974f 0x7c0108b870cd9 0x35c16b4be58eea) (w 0xd1c1614be78e96 0x2fae00f802117d3 0x1df25f0cbe10ed1 0x1da45f289e90a2a)) (q (w 0x2d24156873317d6 0x2c00687750eee 0x2e9c16149e98012 0x8432f82c09693) (w 0x2e9e4f48775003e 0x2d225f2c6210731 0x2fac3b4801f0042 0x1ddc1ae87330eea))) (q (q (w 0x2d26004800d0016 0x2f725f6c3db0925 0xe4c14d877305fa 0x1de419882ad05a6) (w 0x845f582c10586 0x1ddc2a68775003e 0x3400580091692 0x34005800917c2)) (q (w 0x1584233849297bb 0x2fbe0c9898117c3 0x1dd400f8021170d 0xa740f88486970f) (w 0x24b445886db0e36 0x62c5ee876d0ed6 0x1da2243c19104da 0x1ccc3368bf197d6)))) (q (q (q (w 0x15345a4877514ee 0x1ddc006800b0012 0xe54243839297e7 0x2e1c5f9854d1692) (w 0x1d2c07882d297eb 0xb043bc82fd055a 0x1da40f88beb0ee6 0xee422585c707ee)) (q (w 0x7c0108bf317ea 0xe4c12583950eea 0x340058009170e 0x3c62a68b490eee) (w 0x92c243c4870729 0x15345a48b870726 0x1b6a3b9c0f108a2 0xa4c1fb83f308ca))) (q (q (w 0xecc2b481b903e6 0x57415882af0d72 0x1c0c3b982d705a2 0x50c22886d3125a) (w 0x1db43b5824b01e2 0x1ddc5c383950726 0x2fc2078c54d1692 0x1dd453b87330cd6)) (q (w 0x2c004854d1692 0x121c1f9c777001a 0x2d245c3839301e2 0x91c2b344878a9a) (w 0x3c42a68b490726 0x14842434773970e 0x842078c0f10ee6 0x121e00e80210af6))))))) (q (q (q (q (q (q (w 0x7c01084e1132d 0x1dce5d389e90eea 0xfcc0e484871739 0xe4c1488bdd0f06) (w 0x15345a48777170e 0x2400580f10eaa 0x128c32443f3801a 0x2d245d847798562)) (q (w 0x37416949978a9a 0x2d243bb854d0562 0x1b6c5488adc93d3 0xb5c26d846f0396) (w 0x1dac06b818712fa 0x2d243bb854d0eda 0x72c35c4a91893a 0x12f42b183b703ee))) (q (q (w 0x1b2437480270166 0x265c548849d0ed6 0x1cfc14987730efa 0x92c078875513d2) (w 0x2e1c1ca83f30726 0x243bb854d1692 0x15620e5c00d0016 0x1b4c296844b08a2)) (q (w 0x265c0c581cb0dbe 0x1cfc3b982930efa 0xfcc125876d0ed6 0xe5407887550726) (w 0x340058009170e 0x2f9a0e5c54d1692 0x121c10b81c905fa 0x3c43aa81cb0af6)))) (q (q (q (w 0x845c383930522 0x1ddc2a68775003a 0x245ee87831692 0xe4a078c00d0016) (w 0x1a220e5c27704da 0x167a0fbc15f02c2 0x121e27c83f38902 0x136a2a6c2c10ee9)) (q (w 0x181c2cf476b893a 0x14544ba476d886a 0x1dd632680f08ee7 0x1dde297864f0f11) (w 0x2c8a3bec36d0ae5 0x842a64783852a 0x14e426c401f803e 0x1536242840e8043))) (q (q (w 0x13ea010c4a70041 0x14443364789825a 0xf6c56f4997867e 0xa5c0db81f493d3) (w 0x3c417b8750852f 0x340058009003e 0x35429d897e9523 0x3400589dc95bb)) (q (w 0x149426b49dd8012 0x1ddc0784adf894e 0x135c505855e8eef 0x64c4f487550eee) (w 0x1dd4548874b09ce 0x744ee84b1093a 0x2c004873f0046 0xbd43a8401d801a))))) (q (q (q (q (w 0x340058009003a 0x19aa004c01f01e2 0x362e4800b867a 0x1dba00ec0d701e9) (w 0x6cc455401f8c9e 0x3d2078c1b70047 0x35426c877582c2 0x74456785708eef)) (q (w 0x7d412588b093bb 0x8a0facaa71132 0x7d2011c5670ef6 0x7d6078802313ba) (w 0x1a2a4f4c52f0ab1 0x1a1a505c54306da 0x240398a2d1252 0xb0c17a81c29253))) (q (q (w 0x23a43b7814d05b6 0xcc018835b06d2 0x13f2019c009068e 0x1c9c091832d0b36) (w 0xcc34588df0a46 0xd1c49485d5114a 0x2403e89bb0e66 0x1cfc14d8b3a8067)) (q (w 0x6c18082ff0e96 0x23a455a87328e4f 0xda439382bf029a 0x1c403987650712) (w 0x22941a785cd0036 0x24326876f00fa 0xb0c17f81c28e4f 0x1a8c33d4929857e)))) (q (q (q (w 0x1f4452834f0e4e 0x37c59147278012 0x9431186250532 0x34c5654a91826a) (w 0x64c1f585f301ea 0x304063874b0ee2 0x17c40d882c30156 0x4d401280450ace)) (q (w 0x22942d482e3069e 0x1d9c2e6801b00fa 0x1d9255ac0090e4e 0x3043a540338066) (w 0x2b2e16e82ef057e 0x6c3b285ef0065 0x290c5b940338b9a 0x24b436b8a910e0a))) (q (q (w 0x2afc24482950532 0x2ad4311862512f2 0x94022864f0ede 0x1f445281350b52) (w 0x2b2c00485cd0036 0x1d9c03e88a5069e 0xce01980090e4e 0xb0a393c46716d1)) (q (w 0x95c11b4a918386 0x2b2e0a7812c956b 0xaa2567c2ef128d 0x13840644b4984be) (w 0x2dce22e83c896d3 0x229245ac0091169 0x2445948a58012 0x18600480609167)))))) (q (q (q (q (q (w 0x27ca47bc00911ed 0x2451949f38012 0x177600485dc9467 0x1d201ac0090069) (w 0x2401840758012 0x1c600480708063 0x1ea252dc00914b5 0x2403947a98012)) (q (w 0x29be0048a6e80e7 0x2b0a52ec00914b9 0x241c24ac38012 0x2d8e0048b62870b) (w 0x2e025c1c0091705 0xcc41cc40098012 0x16a430e8b818cfe 0x1b340d9803a970f))) (q (q (w 0xefc39a873b115a 0x3441f68981089a 0x1e2c07a80fb09aa 0x12c4593839d0326) (w 0x35c4c343ed8762 0x2c9e26580ab01ea 0x2c9a592c39d1649 0x2a32593c3b10326)) (q (w 0x1f422683bf0336 0x29421b8981164a 0x1fc427d84f90a5e 0x1ac0378b270a9e) (w 0xfa44b584b10f16 0x194c07684c309d2 0x132c05580f501a2 0xea546c1930762)))) (q (q (q (w 0xefc39d86cd03ea 0x2604592844d0a12 0x1f74253852513f2 0xfa406a80d1151a) (w 0x2ac27480f501f6 0x1ac03784cb0986 0x194c3c5807f00da 0xec40c980ed0962)) (q (w 0x2a3614c85728d9b 0x64c4b2c9650729 0x1dfc4104b2785de 0x20a25cec809103e) (w 0x5540644ba78bce 0x64428b855a97bb 0x123c28989e897cf 0x4c007874a93d3))) (q (q (w 0x13ea5f5c7c10022 0xabc35c4b919722 0x1efc36b4bf18ef2 0x19b42a983948f7f) (w 0x3c009876e8aa7 0x14825f9c7cd0022 0xd3c33d45218b8e 0xd2c47b4bf5914a)) (q (w 0x29f25fbc67b0cee 0x13d42778165027a 0x59413d88a694fb 0x2d743448ac90ab2) (w 0x283c25c83bd0776 0xacc32441658a52 0x12b62568aac97f3 0x2ab617f83010081))))) (q (q (q (q (w 0x17fc25484ab1735 0x2e6e2b784d709ba 0x1823b1c6c30ec5 0xd140304bfb84ca) (w 0x2ffe15e8bfd8686 0xb0415e815517f5 0x300611a85a497f7 0x134a598c8971661)) (q (w 0x16ac2c544d38c8e 0x30161a383289807 0x301e20983a90829 0x1f72604c0c5098d) (w 0x12e42818c0b89f2 0x135c4d483b106aa 0x1ac03787d9093a 0x6845c249a980da))) (q (q (w 0x135c13d80d501a2 0x237c0108a0f0c92 0x30363c5807f094e 0x13ec4468347161d) (w 0x223602b80590cfe 0x27fc607c4930abd 0x1d3444c816903ee 0x23b430080531162)) (q (w 0x28744e885c715ca 0x1f7444687ed0e4a 0x15a42d4824f181a 0x1b4035806f0aca) (w 0x2d84076878b00fe 0x1bc2a789a9098e 0x2bf2446c68100d6 0x1f044d484c7018a)))) (q (q (q (w 0x1ac2a7806d111a 0x2236297868100de 0x43408580a301d5 0x26a630287e0821b) (w 0x2342d485b3133d 0x7a4108499f811e 0x304609584fe981b 0x302a609c5151245)) (q (w 0x124a605c5230a4a 0x2d142494c158e8e 0x305e05c84e8968b 0x19a260cc50f0cd1) (w 0x1ba40594c1b8b8e 0x307e095832c983b 0x187433f83310725 0x92c1c94c218b52))) (q (q (w 0x2f965f2855e9847 0x1f2612c34712a1 0x105c27c4c278336 0x30ae2d489209853) (w 0xaf2616c43709f1 0x11cc3114c2f9152 0xcdc3354c3188ce 0x309e21b8c269867)) (q (w 0x30d61b586010d0d 0x1362573c47315cd 0x26fa61bc0d50a86 0xabc32449bf86b6) (w 0x30ee24e89769873 0xe62546c2951519 0x30f619e866b0496 0x30fe19f851f0cd9))))))))) (q (q (q (q (q (q (q (q (w 0x249a620c16909b1 0xa72621c4a70a72 0x50c1ca491f923e 0x311e48987cc988b) (w 0x1aaa624c5cd0ced 0x234321863f0b9a 0x17044964c4b811e 0x313e0d481c2989b)) (q (w 0x159c19881b10579 0x314e2d982f918a3 0x14d462ac36d0d11 0x3166124829c98af) (w 0x316e228844b0ac1 0x92e12582510731 0x13843ec849d1509 0x1bcc57983db0faa))) (q (q (w 0x64c0c587c10dbe 0x31763c5807f1626 0x15ec3e282ed052d 0x2bcc2b683db0faa) (w 0x1b7c36d86f3125a 0x1fc0c881930316 0x2fb45794c5f8f16 0x1b7c36186f30e9a)) (q (w 0x157c62b878b00fe 0x312c4468c5d18be 0x1a042f285f70fc2 0x17fc30085ef0fca) (w 0x1fa462382c70e4a 0x315c36d4bed8a5e 0x13a41f484930e8a 0x317c2af8bed01da)))) (q (q (q (w 0x1fc297888d18ba 0x17fc62382c70f16 0x17bc3f28c4b0c02 0x1c942f285f70fc2) (w 0x311c32687e90d02 0x2fb600b80c8911b 0x2d82623c9510ac9 0x2d862b3856500aa)) (q (w 0x15c2625c4ab124d 0x317e3438c5d84ee 0x159a630c5ab0c49 0x22344e14c63833a) (w 0x25ae4b584c29387 0xeb46054c658786 0x1ac03783e709ae 0x302e24e83d100da))) (q (q (w 0x139c2064c678fb2 0x31ae2b28c698762 0x1f141a381ad0421 0x6c456085a10cfe) (w 0x12441dd87e10b52 0x15fc497892111a6 0x22403680570faa 0x8463298619011a)) (q (w 0x27cc2c082f50f99 0x540d5840f06ba 0x1f4411b8355164e 0x1f841a385a10b3e) (w 0x15c2d485ab0cfe 0x3b4047808900da 0x84463586530c32 0x23c0448c670f92))))) (q (q (q (q (w 0x8463ec865301da 0x24842b28c690fa9 0x194c076808f0112 0x24be2b783d10fb2) (w 0x2db431085170ac1 0x2f940e58b270732 0x170433f83310326 0x1f6403f892f0b52)) (q (w 0x179455f856f0ae2 0x1b342b242118422 0x64c5c3492f8422 0x1bc57e492f925e) (w 0x15924f9c06d00d6 0x261a1f6c56707da 0xd1c1ca87d106ba 0xfb42d4867f0662))) (q (q (w 0x27cc0c9892f0ade 0xbbc44687f10422 0x8444e187e88423 0x145436687d88423) (w 0x16f42b2890905de 0x270c3f482110fda 0x1d1c61d8bee8423 0x17242e38c3f1162)) (q (w 0x1454108807f1256 0x25021f6c7ed0fb2 0xfb4490892f8b52 0x8443f2888d0fe2) (w 0x24bc3f84ac18fb2 0x1b74358492f911a 0x15d43bd81b303de 0x10342bd83d10f8a)))) (q (q (q (w 0x1541d883b7082a 0x1f5449785670aca 0x252c04780891582 0x1fa4177897b0fc2) (w 0x22343f883ed1386 0x7be3ec82110fca 0x1541d883e70819 0x22403785670aca)) (q (w 0x1a9433b85a9011e 0x22343f8897b18ca 0x19dc2d48b6087db 0x22343f8897b0d4a) (w 0x1b760f782110fca 0xe541cc826f0539 0x270e1f08b7c925f 0xd9c38c8ac18db6))) (q (q (w 0xe541cc892f04de 0xb0c184833103d6 0xfac05587c90582 0x1f3417080d701ea) (w 0x1fc0c9864f0c96 0x3b444687f10f16 0x159a593c1b10422 0x1fb444687f1133e)) (q (w 0x15a417786cc96c3 0x1f945b086a70fd2 0x1fc436e8b270422 0x1f920f7c1ef111a) (w 0x22343f885bd133e 0xec44b587d88423 0x19dc2d485651242 0x1a9e44687f112f6)))))) (q (q (q (q (q (w 0xec402a8c0b0819 0x19dc2d485650ace 0x1a9c3ea83ed0fb2 0x1fc44bd808f0112) (w 0x30ac33b4055911a 0xbf4454894487db 0x19dc2d481ef0f82 0x1bc57e83ed0fb2)) (q (w 0x1f121f6c06d00d6 0x19dc2d483ed13a6 0xfb602a87e50922 0x22343f8878d130d) (w 0x13840628a388d4f 0xd7439046cd85fa 0x33432787cd0dbb 0xbf444687f11432))) (q (q (w 0x1c8604581ef0f82 0x1f40f089ef0f99 0x253428187dd086e 0x6b42b885e50b4e) (w 0x2dc15d820f0392 0x15c03787210156 0x234044806d00d6 0x1b343ec82fd0fa2)) (q (w 0x24e404581ef0f82 0xd1c3e886a70f8a 0x19dc33d85df0662 0x22343f8805700b2) (w 0x131a02ac0550fca 0x15457e405989c2 0x1f54037806d00d6 0x1f6202ac7e907da)))) (q (q (q (w 0x19a419885150d7a 0x1f042b381b10cd6 0x27cc108807d83de 0x1f2202ac0550fda) (w 0x26a431f407d80fa 0x23c04685a90b66 0x23e03e888d0fe2 0x132a0d6c2350b41)) (q (w 0x84628a87d9018a 0x6c425f80ab0589 0x2e243ec88d30776 0x2cc4108866d0662) (w 0x18bc2bd82fd0faa 0x1f8404787a70c56 0x1fb43f2807d0b66 0x7bc3e089f300aa))) (q (q (w 0x2acc61387dc87db 0x30fc25d8bdb125a 0x31405b87d90a2a 0x1b4035806f0156) (w 0x7bc3e0878b00fe 0x1f4411a8a908d4f 0x15c33688e70662 0x1a9c315862f0b42)) (q (w 0x16cc3f0808f0f4e 0x15403e85c90b8e 0x1f6402c8b308d9b 0x1a9c36685150422) (w 0x171c2e4862b0c5e 0x16cc3f0808f0f4e 0x1540f787c100fa 0x27cc3f287ed07da))))) (q (q (q (q (w 0x1f430c86ae80fb 0x269c261407d80aa 0x8463968340811f 0x73c1c98bb3052e) (w 0xa6c332807f06ca 0x15403e86a50fca 0x7e21f6c88d0fe2 0x1b6c0e986c5004e)) (q (w 0x11a4247893b07da 0x16a431486250d9e 0xd1c3e2867f0536 0x1e2c03f87c905fa) (w 0x1a943f281ef0f82 0x22343f8805500fa 0x1fc44c3830d05ba 0xbdc57e41f9911a))) (q (q (w 0x1f04036806b00de 0x29b44ea43ed83de 0xccc19a893b0cfe 0x1e3414d81cf0662) (w 0x1f3416e878b00fe 0x1f1417e8afc80ff 0xab41ae82d100fe 0x7e43e883ed0f9a)) (q (w 0x1b4035806f05ba 0x1a943f281ef0f82 0x22343f8805500fa 0x73e498867e80ff) (w 0x4140d887c90576 0xb4c0e480cd041e 0x2241ae82ad05a2 0x7bc3e0808d0116)))) (q (q (q (w 0x1f43f482e300fe 0x22e1a381ce8113 0x1f2046c3470cfd 0xd1c15e81b10116) (w 0x1f4403f807d0f92 0x155c4a640898112 0x3142d487d913a6 0x1f0415f867f0156)) (q (w 0xcc41cb807f03de 0x2243e2829b0726 0x1fa417186a50fca 0x22343f8805500fa) (w 0x1b4035806f15fa 0x1ae0d581c280ab 0x1f241a38c05057a 0x1541ad835d0fa2))) (q (q (w 0x1fc03e80570112 0x192c44687f1130e 0xb0202ac88d0fe2 0x1b6062805785fa) (w 0x1be1f88551124d 0x1ada03ec0150191 0x1c4444c407f8316 0x21ac56d888a8113)) (q (w 0x7be0088ac2839f 0x2ad20fcc05511f9 0xe7c5b743ed8356 0x1a9e0168b6a891f) (w 0x296235bc0870e4d 0xac55346cd8902 0x1c860168b848e23 0x1c9e02a814d00c1))))))) (q (q (q (q (q (q (w 0xa2c0f7c05503dd 0x1e2e01f82148e5b 0xf323c6c1b111dd 0x1e9e208841308b2) (w 0x44009800f0ed1 0x230c26c47c180aa 0x1f261aa84f88f8b 0x114e23a84530935)) (q (w 0x2d8a3e6cba71055 0x2bfa3e8c055001e 0x20843eac2e106ba 0x4b23ecc81f0fea) (w 0x16f442647e1814e 0x2084156881e8fcb 0x1fb61ed893e8fd3 0x1fc649686ef0441))) (q (q (w 0x24920d3c1a70445 0x105c46442238a2a 0x27e04f8116911b 0x1c247ec255054d) (w 0x11d4580493181c6 0x24ee05e80a89273 0x13cc27781671789 0x25ae5f88648928b)) (q (w 0x103c4bdc03f09cd 0x68c58b49878816 0x4f42d6892d0396 0x29dc18d831908a2) (w 0xab44738c33167a 0x290c5d6413d866e 0x24b436986db0e06 0x74c0ec81b8933f)))) (q (q (q (w 0x77437186fe9353 0x5e427d49d58372 0x1e2e2bd878a93e7 0x13c251cc5f71051) (w 0x48c1964a598626 0x23861ad88e094db 0x1f82548c18113e5 0x17bc0b247e182ee)) (q (w 0x5965078503093e 0x8e2553c11d09f5 0x19da219c0190866 0x26e255ac05517ea) (w 0x167a561c35d05c6 0x4c3994b178d36 0x2c9e02a8011001e 0x8da58ec2991639))) (q (q (w 0x2cf62d2859f050e 0x15400780130065 0x28d60c08a3496c3 0x2bde02a801315ed) (w 0x154030842b09f1 0x15445285a096c7 0x15645948b4496d7 0x2d1602a8bfc9653)) (q (w 0x221209ec2e30279 0x151c4f24b6f86d2 0x2bd24f2c0550a8a 0xb0a57ac0550026) (w 0x128c44e4b7d84c6 0x15445a4b858942 0x229602a88a4916b 0x182459c0551165))))) (q (q (q (q (w 0x15401e406180aa 0x10602a8040807b 0x277a47bc05511ed 0x15451949df80aa) (w 0x177602a85dc9467 0x3a009c0550025 0x154008400f80aa 0x296e02a8a5a8023)) (q (w 0x2972537c05514dd 0x1544f14a5d80aa 0xe1602a838493c7 0x225c1c0551705) (w 0x1545fb400980aa 0x2e9e02a8bfe970f 0x2ab25d6c05517f5 0x2e402c405580aa))) (q (q (w 0x181c304800e955b 0x2fbe1148328978b 0x308a5eac24d17a9 0xc141614bf584a2) (w 0x2e1a5fdc2bd17ef 0xd240304bfd8d4a 0x4ba605c34b17ff 0x308e194832d06fe)) (q (w 0x309e1968179025d 0x4f2118c2310021 0x175c5c1413d86ba 0x319633d86771857) (w 0x25ca633c1bd0579 0xbbc3ff49738a06 0xbbc17187f698d3 0x31b617a8bac98d7)))) (q (q (q (w 0x182637c3491461 0x13e40918c71885e 0x127c54d4c7389f6 0x18dc31782669537) (w 0x31de28684f298eb 0x1454336838b11d9 0x30447b438b8a5e 0x31e61a3808d057e)) (q (w 0x31ee30482a30c7d 0x31f642f82f910b1 0x854109825d0551 0x320619882c498ff) (w 0x236a641c4371679 0x1c0c3694c858662 0x3c0098764990f 0x322e21b859e9913))) (q (q (w 0x3f626580fd0985 0x45a646c1e305b5 0x1a946324c8f8dee 0x324e1aa840e9923) (w 0xdd264ac2ed153d 0x278427f43758e62 0x4464447319722 0x325e2fd85709913)) (q (w 0x29c0754c9983a2 0x2d1453640a782ee 0x16842e78a3314db 0x1842178a5a9937) (w 0x327e44e82d0993b 0x20a2650c34b00c1 0x21f2651c82b0d6a 0x6ba652c8830d6a)))))) (q (q (q (q (q (w 0x329e0dd82670406 0xf1c193812300c2 0x16042bf87c91722 0xc8c5c84ca98a8a) (w 0x302c33f4ca99952 0x32b628a84b89957 0x2942654c64b1951 0xbf40654caf8d12)) (q (w 0x32ba658c2bd0586 0x13e4652852306b6 0x19fc65483b11802 0x1602657cb910646) (w 0x109c0918061194e 0x2e441938323195e 0x32be3b9886c994f 0x32ce32681e7035d))) (q (q (w 0x216a65ac92710c1 0x14bc4424cb787b6 0x32ee297888a9973 0x1ec03c864d0711) (w 0xaf2653cca71952 0xbfc6334ca985fe 0xa9c3558640997b 0x120403d867f197f)) (q (w 0x13fc27c83230a8a 0xf2c02f84590af6 0x329c00c83cd06aa 0x222c656886c9983) (w 0x33042bb83ca9987 0x2e9a660cca70032 0xc140868b0f037e 0xdec0308195098e)))) (q (q (q (w 0xf2420184070af6 0x1e400c88a1084e 0x21ea182cb910246 0x294444544078bee) (w 0x2d4459c87fe94a3 0x33165a8887a9673 0x3145d382dd1671 0x331e52388289673)) (q (w 0x2ce46638b5110f9 0x1904148825d14a2 0x19fc1ad84c70d56 0xf2420180610762) (w 0x109c21a847d08ea 0xc14091801909f2 0x329c6608b910646 0xc144708a5084bb))) (q (q (w 0x11ec60083b1194e 0x2e44191867f04ba 0x1a24528425d9982 0x13e423ac523060b) (w 0x115460088a111c3 0xec412e85770792 0x19fc653801906b6 0x13fa12ecb910646)) (q (w 0xf3402e8b39825a 0x1e41aa80150032 0x12744234ca784ba 0x33262f3898c9983) (w 0x79a665c49d10cd 0x208a666c1af0c9e 0x1592667c829148a 0x131a668cca50f72))))) (q (q (q (q (w 0x240c4304cd38806 0x335e0de81ae99ab 0xf2402e812d1721 0x1e412e8019002a) (w 0x333e667882a99b3 0x213266dc14d0259 0x2cdc66ec853143a 0x2e4466d84c699bf)) (q (w 0x33642018079002a 0x2ce212ec25d194e 0x5e427e4b39802a 0x2ce659c8ca78302) (w 0x2ce2662ccc51111 0x641e6835500ba 0xa3414285a09673 0x1a1c2f78cb899b3))) (q (q (w 0x26ac0d74ce18d12 0x1ad44424ce3845e 0x339e3448ce590fe 0x1ee443e85ab1105) (w 0x440fc8ce299d3 0xec41aa84f90302 0x420c0cb3904ba 0x6ba0fcc37d06fe)) (q (w 0x338e1448b39845e 0x1cc2675c69d09f1 0x541e4805d025a 0x1cc2676c0770032) (w 0x33b420184c719b6 0x336403b8181002a 0x60612e8a910022 0x4467183b11355)))) (q (q (q (w 0x6060c0825d1522 0x15dc32084590791 0x338e0df826684bb 0xd5e02e805f06ad) (w 0xf3a676c4590c81 0x22021e7c40108b2 0x1ee43354cef943a 0xd6c34b84748f73)) (q (w 0xa341e783b10c82 0x29466d42838506 0xec41ad8ce699e3 0x13e4141869d0a46) (w 0x1a5c33b428386aa 0x33ce03d854e99cf 0xd5414184f919ce 0x1e641e6428380ee))) (q (q (w 0x1e6627f8013001e 0x339e1aa8ca71142 0x33d642586b51099 0x329c1418ce7070d) (w 0x291c3af4ce786aa 0x4c00787c119ef 0xd5465383b11142 0x1d7c35a801a99f3)) (q (w 0xd6c1d888e099f7 0x6041418cf906aa 0x2386007801a8507 0xa0c27f83230cfd) (w 0xf22141cce706aa 0x13e422a83ab19a6 0x339e398817919e2 0x116424c4cf98506)))))))) (q (q (q (q (q (q (q (w 0xbf415f4cfd8802 0x34061e4835719ff 0x21f267cc69d19f1 0x33c42634d038bee) (w 0x2ccc27c4d058e62 0xec423a8ce69a0f 0x339e67c828306b6 0xe1a67cc90f10c1)) (q (w 0x2ccc27c869719e6 0x19dc67884c70806 0xa0c5488ce70e62 0x27841d580748507) (w 0x1aac320857e870f 0xec4675847499cf 0x13e4191867f06b6 0x604398812b070e))) (q (q (w 0x17bc42642838506 0x33ae660864888eb 0x21f44208a9d1035 0x2184522888499e7) (w 0x11ec6084d0990fe 0xe1c27c4d0b801e 0x1a243b24d0d9176 0x3446146859e9a1f)) (q (w 0x13e23ccc3550f31 0x329c68887990d9a 0x33bc444479986aa 0x344666c828299df) (w 0x13ec5998cf119a5 0x2cc42cf4d1389f2 0x302459d874a9663 0x15ec148873f15fa)))) (q (q (q (w 0x15942de801b0c82 0x344a3a5c013001e 0xa0c3cc8a910d3a 0x16c59e4b3b8302) (w 0x345659984ff025a 0xd6c68a83c31a1d 0xa0c3cc8a911676 0x2cc259dc5230302)) (q (w 0x2e442408cf119a6 0x2a446898b3b001e 0x34440c082830f32 0x2cc651f800e8f33) (w 0xa36146889700e5 0x343a59dc5770c29 0x12040098d0f8a46 0x13e4146859f0d3e))) (q (q (w 0xd6c1aa8ca71822 0xa363cc82830302 0x31cc116869b0b41 0x1d9268ac2830f32) (w 0x8b468a85a1137e 0x60461688bb18e6 0x1d2a4dfc7990506 0x100c33b87c106b6)) (q (w 0x15142cf8cfd1666 0x6041d886970d3e 0x2a444df8d110506 0xc9c2d2469f851a) (w 0x343a3a5cb3309fe 0x6041ad874b0786 0x26fc6888d0b0506 0x1a7c1468a910f32))))) (q (q (q (q (w 0xa0e5a282c28303 0x2202146c97510d5 0x221a34fc887134a 0x33da3a5c87b148e) (w 0x1f040098011001e 0x26fe473884e8f33 0x21444208b0d1035 0x1f040078bc6961b)) (q (w 0x23b44184cf78022 0x344617b82c09a1f 0x1fe268ac1af00e5 0xbd41604d1781ae) (w 0x20ac49188289a33 0x346e24e886a9247 0x140268ecb3710a5 0x25d43b84d1f864e))) (q (q (w 0x169421a86149a43 0x348e66c822d0b42 0x349611686050b41 0x28ee2a2860f1475) (w 0x222a693c57b0791 0x4a694c885134a 0x2202695c37d0a8a 0xf22696c87b0d6a)) (q (w 0x17dc43c4d2f8aee 0x24944f84d318bde 0xcdc17c4d338cda 0x1f64481885e9a6b) (w 0x1a4432047d9820a 0x3c30682a31a6f 0x22845da84f9025a 0x161402e845909fe)))) (q (q (q (w 0x219269ccb330792 0x291c4f88d3b972a 0x344c03c89e09a7b 0xd745864d3f89f2) (w 0x221c40d884105ce 0x34fc3e44b0d90a2 0x2c341d88d3c9a7f 0x341669f85471a0a)) (q (w 0x34f62a285470f31 0x100c327857b1a09 0x212a682c9411a72 0x17dc4dd4d4186c6) (w 0x35161b188509a87 0x35026a3ca630ac9 0x1a246a4c6850bee 0x35361d88a509a97))) (q (q (w 0xec46a68d490609 0x34fc68283058a46 0x3536487885e9a93 0xbd468c81ff05b5) (w 0xab45344d4f8b0a 0x353c3de88531086 0x1f8419889f7014a 0x17433f810f1492)) (q (w 0x60459983c909fe 0x352469f85231a0a 0x12a41ef84d694d3 0x29245f3809101e2) (w 0xf1c27f886d0ad2 0x2e0c1a7843d08aa 0x148c1d88b370cfe 0x207442987bb0fde)))))) (q (q (q (q (q (w 0x35462918d4a9a9f 0x353a6a9c17b19e1 0x29a4682857b1aa2 0x23b2534cd491a7e) (w 0x249c42f4d059a82 0x352667882c29a83 0x2946a7cac700e1 0x354627d8d130e4e)) (q (w 0x1a44320827f11f9 0x10bc1aa84c71aa2 0x29a4302859f0b42 0x34e42bd84010806) (w 0x292400a8b3c91fb 0x17c27c8b3d89fe 0x34e61e6835500ba 0x355627c8d5309fd))) (q (q (w 0x2b1c3b28a530e65 0x355e06380bf00c2 0x18411b80bd00e5 0x35641138afc9ab3) (w 0x35662d08d570462 0x356e6448a53164d 0x344c2918d590c12 0x131c6aa8435078e)) (q (w 0x161420188fd1a72 0x2cdc4104d5994d2 0x35442918d571abb 0x24ce49981ae9aaf) (w 0x1c944294d5f837e 0x2940388d5f166e 0x35861e384fb0e4e 0x358e0638d5f00c1)))) (q (q (q (w 0x359659b868510a5 0x359405f8d630f51 0x17942ce8d610a46 0x131c6aa8d591aae) (w 0x16142018d39078e 0x18247ec8fd14d2 0x355e08e81271a9e 0x5fc0548d4f197d)) (q (w 0x10bc03b8d5709f6 0x2cf46834d4f962a 0x15ec02e805f08aa 0x23f653488fd1a4e) (w 0x1682534c17f0151 0xda44194d598462 0x343e59b8d0f1ac3 0x27826b1c8fd0b01))) (q (q (w 0x33a44d3447d88fa 0x359e50e88669acb 0x33946b4cd310d09 0xafc10582c29ad7) (w 0x35b60e082bc8417 0x24ca6b7c8fd1ac9 0x16740388d718376 0x354439380a50bca)) (q (w 0x1f241e384c71a26 0x358c47e857f0806 0x358e6b784fb09f2 0x16826b9c12700e1) (w 0x35de3088d75844e 0x18526bcc9091055 0x131c6898d5100ee 0x6ba6bdc4f9086a))))) (q (q (q (q (w 0x17c59e4d7d8376 0x2cf61e6835500ba 0x2f1e3e08011178d 0x2f1c3088d5900e5) (w 0x35dc67b4bc7817a 0x131c5e380610762 0x151c59e83c70762 0xfe42008a3b1ac6)) (q (w 0x23f46b7857f0806 0x445e18c8887f3 0x28f42a74bc3801e 0x35bc6b183f90f62) (w 0x294c4104bc791fa 0x31c694cd291aff 0xec45638061098e 0x34a26c0c3c70a46))) (q (q (w 0x1ea429184c7017e 0x1e403b86151b02 0x358c1fc8b3d178e 0x23f41d8857f0806) (w 0xa1c2d243f99ade 0x1a4433b4b3d8b3e 0x23f41d88d6b178f 0x34a61fc8d3f0a46)) (q (w 0x32326b1c3090f1d 0x64c5f24c8d85ea 0x344c34886ac97cb 0xfe447e8d390cee) (w 0x1a3c6a84d299a52 0x1e44f0842f0a8e 0x2ccc20184c70cee 0xfe46948b1506aa)))) (q (q (q (w 0xfe447e86770d5a 0x23f6156883e87f3 0x51e25e81470971 0x20f2694c35d106d) (w 0x321c0dc4d3986ba 0x26864d084f8990f 0x16c0908073046d 0x35be49388549aa3)) (q (w 0x443e08cad0ee1 0x2cb65968834995b 0x253a6c0c9271069 0x12445964d8387b6) (w 0x11409e4b2d906a 0x2c9c3e08bf30036 0x1826c2caf50022 0x361e00781211aee))) (q (q (w 0x11544f086051aad 0x151c03c8bb509f6 0x362608e8060976b 0x13ec27f854513c1) (w 0x1cb468a86149b17 0x26bc41e472d8b42 0x363617a82bc9a2b 0x1cb21f9c43507e5)) (q (w 0x10d4243472d8462 0x363e06184c6890f 0x13f26c8c49d10d9 0x14bc444417782ee) (w 0x5de0bf81769b27 0x211a6cacd911985 0x214a6cbc8510a2a 0x2ac1614ad595aa))))))) (q (q (q (q (q (q (w 0x34ee69d887c9b33 0x366e43e877310c9 0x33526cec6850bee 0x335640e884303a6) (w 0x36444ba83db00dd 0x1c46c2406f90da 0x19b419b88209b0b 0x36862f789ba9b3f)) (q (w 0x368e4288a951115 0x3696408877f106d 0xb0c15e83010195 0x36a628a88829b4f) (w 0xb0a6d5c64b07f1 0x1dfc4214dad9aaa 0x26726d7c853103a 0x33c24cecb3d090e))) (q (q (w 0x1cc44f08db180f2 0x263440f4db39aaa 0x26ac6d64db59012 0xf341d8835506ae) (w 0x15f43268b9c9b5b 0x2e766d683f90796 0x35ec3d487b1158d 0x31c03080bf1b56)) (q (w 0x2e741e38403098e 0x100c5ce84c71b66 0x36b62f7898c9af7 0x36de441881b1082) (w 0x337e6d58d7b19bd 0x1cc03a80711785 0x35ee6aa84c69787 0x337c6d5cb330cb6)))) (q (q (q (w 0x1eb266fc3f9173a 0x15dc6d547ad80f6 0x2e761fc8b9d19be 0x19da073c17701cd) (w 0xfe45ce81778caa 0x167c59e861487f3 0x2e763028c9c8c2b 0x25e259ccb390021)) (q (w 0x30d42b94cdf8bce 0x1d7c52387689b57 0x1d40388cf69b73 0x30046684dbb80e6) (w 0x30441d88dbb1b7b 0x36fe1fc808d06aa 0x3c425f81450cd9 0x32b42b484a10946))) (q (q (w 0x1da403a80710a2a 0x1cfc0398025008a 0xa0469b44a18ee2 0x6c4008860d1672) (w 0x22845da84f90ad2 0x36fc2bd84a1079e 0x30441e6843d0796 0xfe41aa83b1011a)) (q (w 0x1dc30b8cbe8e7f 0xa04320461780f2 0x2ce60088b3914be 0x1ec65f84810f91) (w 0x300430b86ab1672 0x128402f89ab011a 0xec460883cd087a 0x36fc2bd873f011a))))) (q (q (q (q (w 0xfe41e783cb06aa 0x1dc43b98768879f 0x185e28a88648943 0xf3c2bb8dbd0941) (w 0x304404683b10796 0x217a1e5c3f906aa 0xf3e445887d0fda 0x83a250c52312cd)) (q (w 0x77c15183290572 0x1cfe0de8011045e 0x36ec5a28bef00c1 0x1f261d8857f078e) (w 0xca4114822d1b71 0x298a3f6cb4500c2 0x80c16d866b1222 0x161419882b919ce))) (q (q (w 0x8346734203879e 0x29440738203057a 0x1cfc60088a10902 0x2c5422c87c9037a) (w 0x148c1e3803d0b0a 0x2fc3f6845509f2 0x23460484c7018e 0xfe41e583b10302)) (q (w 0x1d7c5ce87a881cf 0x13e40738769148e 0x1f243f6805f08aa 0xfe404681810762) (w 0xf2c26380bf018e 0x80e342876481cf 0x15c274420d8bca 0x100c26089ab0b0a)))) (q (q (q (w 0x39e1e583b101ce 0x2d140308bef1785 0x31c32583c70aee 0x35a452843cf817e) (w 0x1954153825c8e7f 0x153c03d84810af2 0x1cfc1e4805f162a 0x148c599864b1802)) (q (w 0x60426383cf1a0e 0xec41fc83cb011a 0x341c32587a901ce 0xfe40738181079e) (w 0x196c1e584c7017e 0x8d419740e781ce 0xf2e6d4886684bb 0xa3a1e7cb6f1079))) (q (q (w 0x8a40d747c983fe 0x2ce61d88cfa8fdb 0x836608820d0b3d 0x20ea5b7c3490cfd) (w 0x48c0304bb586d2 0x2fbe27c84fb08aa 0x32b62918d9d1b29 0x34345008c111671)) (q (w 0xec44a08d3c9673 0x28046088b3900e6 0x1d9259cc3f91a1a 0x30443af8b3912ce) (w 0xfe468685231402 0x328e1d88ca29673 0x331c4174ce781ce 0x25046cac3b119f7)))))) (q (q (q (q (q (w 0x33ea673cce701ce 0x2fbc11483290692 0x2ce407381810762 0x28e43424b3987f2) (w 0x36a64b3887a9b3b 0x39c2918d9d1061 0xa3a59ccb3919ce 0xdb40444ce783be)) (q (w 0x9ec2fb87ab0b96 0x15a42b2824f0d0a 0x42044c68916be 0x9843a88a6f14be) (w 0x10d40c083291176 0x8b427d812909f2 0x39c59c83f918e6 0x4ac5e68d0a94bf))) (q (q (w 0xc942d24db98a8e 0x263c3b24dbd89fe 0x29a46854dbf8036 0x8cc03081551b7e) (w 0x974291832f045a 0xcaa534cdbd09ee 0x148c1068dbf89ee 0x18146df859e841b)) (q (w 0x2ce41fc8181041a 0xfe40c08a0d14be 0x342a6e0cb39041b 0x1840aa87511a9e) (w 0xcbc11682330b3a 0x1d426a7cdbd09ee 0x11546058d4f1b72 0x13dc12e4d4f9b7a)))) (q (q (q (w 0x10046a74dc39802 0x297c6e180e70b0a 0x37040c083f91672 0x179430282028803) (w 0x304427f83250b46 0x37042008d2708aa 0x2ce452f8dc30a46 0x297a101c18107f2)) (q (w 0x10060c083f91b7e 0x167c34a867d1b75 0x121c2008c110c2a 0x2ce452f8dc30762) (w 0x1006101818107f2 0x370c5348db91b75 0xec46de84551816 0x60452f82030802))) (q (q (w 0x2f0a101cb3907f2 0xfe45068dbf1822 0x80c325820d0302 0x100659d8b32841b) (w 0x6041068a3118e5 0x5545bd420d87f2 0xd545998403098e 0x6041fc80e709ee)) (q (w 0x5dc10683f91b7a 0x10042d04a318406 0x10d4396843500e6 0x98432584551a5e) (w 0x13ec6398129064a 0x83451888bb09f2 0x243a106c20307f2 0x15dc41888231472))))) (q (q (q (q (w 0x10046638ca48803 0x39c33f864b0762 0x34ba200c20d0406 0x280427f81231482) (w 0xfe407382030802 0x148c1d8873f041a 0x5dc101864b041a 0x15f465940e78406)) (q (w 0xc94130807b1a0e 0x13ec6868bef13c2 0x83420080e709f2 0x4a073c20307f2) (w 0x80e58a8487167a 0x8941438ced00c1 0xfe6488883a841b 0x1902200c6850bee))) (q (q (w 0x18223bc4770902 0x32b423b83c5054a 0x80c6ca472d8762 0x264a39fc0e70756) (w 0xca45a28a5108b2 0x1cb400982a3041a 0x148c0c083b10b0a 0x95423b8012841b)) (q (w 0x1845a28329044a 0x60439f820d0782 0x13fc58a82030246 0x224a106c0e70756) (w 0x1f24133447785c6 0x2624432472d844a 0xda441f473f90b2 0x836355820c9127)))) (q (q (q (w 0x80c29183b11ad5 0x83610680e70756 0x1a241fc85e9079d 0x18414f8d369327) (w 0x18341e183c50b0a 0x1841508d369463 0x291c39f4a5f8c1a 0x21ac24e8d4094d3)) (q (w 0x28c452f83c114d2 0x4c67e85230762 0x80c1068b150a8a 0x39c1d584ff0246) (w 0x39c1d582031aca 0x8345b78060841b 0x39c1d584ff0246 0x22403788609463))) (q (q (w 0xf142a7852308c2 0xec4518843d0782 0x8343328203162a 0x22630c80e70756) (w 0x297e33f83c517fd 0x28c41e080890afd 0x1a54396408981ce 0x1841a4829f0cfa)) (q (w 0x2ff42bf85810782 0x60404485450026 0x13fc091820d162a 0xc12044c0e70756) (w 0x39c04483ab0406 0x199c2d98a6a841b 0xb1405387d8853f 0x7fc103820903c6)))))))))) (q (q (w 0x1614151828f0392 0x27c469d40a78c1a 0xad44af41ff948e 0x144c4968209915a) (w 0x206c14681b70366 0x21443db87eb10d6 0xf0c2bd856903fe 0xe6c0c083b1014e)) (q (w 0x52c09a8acb1aaa 0x13fc524805b0476 0x641018089002e 0x39c1d58b150026) (w 0x80c6b2820d0a8a 0x53c0e70756 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1842008533760098310),(4,1153060606049755323),(5,8389492781),(6,1024045),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,252231817850200084),(15,1148524568480202806),(16,8523571222),(17,267418020511369698041284132870),(18,106663500726279),(19,145140366901257),(23,106663500726409),(24,106663500767378),(25,76473302905768810835624082),(26,109414427410578),(28,145138219417609),(29,145140367032329),(30,13423018121),(32,11275534473),(33,13423149193),(34,106663500726289),(41,1842014031989407760),(42,136901614280841),(43,815244452293714068),(44,117111478493332),(48,13691617436),(52,14942214005766452543494),(53,94569476980901),(54,959366237774971033),(55,1144030862040965188),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,810737553594581141),(63,23576857594774247088193542),(68,74962108728771123162423483),(69,139100771754020),(70,139104060137653),(71,14497259628),(79,10404224894390134603803),(83,76171477283759818075234501),(100,810733705035423890),(101,954848893111279762),(103,14295400556),(112,10256632915856673923090),(115,1062977619862528194),(116,122607761555607),(117,100066162565266),(119,423388944185614357),(120,188186834760201105790816354310),(126,117111142949015),(132,7969822189045649948808),(134,65288783480752204265234568),(136,30238650376211),(137,423388398255300637),(155,1270046982970499095),(158,4612231016108666576912),(163,46734747664413),(178,572007186159501318),(183,1769950939722170374),(187,139104932954345),(202,10805821596),(203,10805821592),(204,10805805208),(211,10994736877532027912235),(214,1071986469458370723),(225,94569275629730),(226,98967322140834),(227,98967590576290),(229,32989107314727),(231,1144052858045300758),(238,10846928735012546469922),(242,95668787273890),(243,100067236446375),(244,100067236438178),(247,113261375971486),(250,12961514585457818947677277351336607750),(251,8523096095),(252,1148531167496462499),(257,1062978719374196931),(260,14351949731602201067526),(261,1049442079418425492),(264,37479504587904174327562256),(273,8389484629),(280,1058459173606678686),(290,562984042241605677),(293,59927142178848),(302,1058450378587398298),(313,1342104577746755623),(321,918837140468826260),(326,1135023662652162116),(331,30789345812518),(334,11216124826914795126824),(335,579412158048347010827167350810),(339,97318457409704),(340,131953275027628),(341,131953275027624),(347,14499402080404331839506),(370,1957926),(380,8389484604),(392,4899495944),(425,138551150198964),(426,14228742341),(427,138552223965370),(440,118479416146543790858043398),(441,8523309087),(442,122106156644342787438133278),(449,139650796044470),(450,140754468716763),(451,1053953926456688786),(453,8523849813),(468,13826056389),(474,50583239761987),(484,112163609419970),(485,1135039061720694877),(486,116561924366530),(487,1144046258962169919),(489,6308831299),(492,7382622281),(497,13423403202),(498,13826064583),(499,13826056386),(501,30789345779744),(502,102266259726501),(505,1062978719642771663),(508,1053942376886517854),(512,128655075303518),(515,1117021358972141679),(537,7637866384454172639403),(548,5704917069),(553,16107839691),(557,130306155331784),(566,12175351037690066329669),(570,1080966173674037306),(571,100066833408057),(574,131407344656581),(579,129758144454863),(582,508967238213673033),(583,1459212463790161989),(585,12396716465226540220488),(588,114912791199944),(589,131955422773452),(592,14966317163),(594,1751945887061524486),(598,1787979085415464966),(617,373837805493084198),(656,8389238857),(670,8523571279),(676,17047478490),(678,8560194582591139020881),(681,563002184384872504),(697,193141617416390630498019442694),(730,60480320806954),(738,68727060529197),(749,138554573168874),(750,1071985916682657962),(756,69826572542046),(766,69826169520175),(778,9372026983113165488330),(779,1053958869426716765),(802,62129789829193),(823,8523702310),(847,1135043461646319684),(851,14462675234789779685392),(856,30788003463176),(857,117570913897317607925743622),(858,7584178244),(859,14462675240287337824262),(860,1787965338231652358),(861,1805979736741134342),(862,959370086870974617),(863,139104932995308),(864,1805985234970443792),(865,15089787958356128956422),(868,3252489),(869,3318025),(870,1058468521871622306),(871,62129655324720),(872,99740438883837766401540138),(873,1783467236833591312),(874,14794640053176776130566),(875,1823999633479925776),(876,14905230450025941975058),(877,14351918195407746891782),(878,32439351566358),(879,14610172612439680614406),(880,3186967),(881,3186983),(882,8523489359),(884,3252501),(886,3350805),(887,3186987),(889,3252503),(890,1582161660512826952449269436645382),(891,3186971),(892,3219739),(896,3219749),(897,3252517),(899,3350821),(900,3219755),(901,3252519),(903,3219787),(904,23576488637372025779929104),(906,17614096474918247351157474233877225490),(912,2619644842743326457872),(913,3285329),(914,1040494),(915,112161730027669),(920,128657558904986),(921,873800593164091450),(923,3252549),(924,3318085),(926,3187019),(927,1053958874459881566),(933,1135043461243666500),(935,8523751531),(936,106664708817042),(938,900826588974825544),(940,3187055),(943,1053948976305422442),(945,13540261456164526620678),(946,1144020968852832382),(947,1116999371088609400),(948,1135013769598091388),(949,5704826902),(950,1085497268340744399),(951,873798394140835894),(952,954869784503271508),(953,8389304388),(954,3505133592628055687188),(955,369325957850538004),(956,5704704019),(957,7248125993),(958,2576059161281805732785200893657094),(959,3959873577),(960,32988570394649),(961,34155142997353788143271942),(962,130857655943341),(963,1058466322244468931),(964,8191340759310620917906),(965,72845197051658138817970329),(966,11073986673),(967,828761848514101396),(968,959367887847751827),(970,30790016974889),(972,9298212968723794608196),(974,8043654203535315148893),(976,981884784526180375),(977,100066833662009),(979,70125667485961969869537416),(980,1144036913919049874),(982,17047478447),(984,139654084813023),(986,1144014372185555014),(988,131957099831356),(990,102266796236894),(991,14942547288632491999256),(992,1135020367473262716),(994,28412782378288932481982480),(996,589329885639389040764133908645),(998,131957100281967),(1000,113261375897751),(1002,68723436609561),(1006,981897980142665818),(1008,102265051635863),(1010,1080966173539803194),(1012,102266796671027),(1014,842268249215500451),(1016,188184417093060850714365100048),(1094,111608819728491),(1095,100067638714425),(1096,846776796510625849),(1097,1116992771669819455),(1098,972894630655205529),(1099,1071986469458452675),(1100,14462598659850004201478),(1101,193138595101796557928137883654),(1102,23576488700422420563116048),(1103,69826370822199),(1104,140202431078602),(1105,140203504918735),(1106,139104127639708),(1107,2271830445472209030955562512285702),(1108,1351788),(1109,188186834870868059434191552518),(1110,1751936541212688390),(1111,7584178214),(1112,1769956437951479824),(1113,1071985916615409820),(1114,1139541013624758459),(1115,279253966913945641),(1116,279253966913945625),(1117,122060489056403),(1118,986391685037809818),(1119,81919790981202),(1120,7584178246),(1121,2877989343313283702800),(1122,140754468577483),(1123,130306826412186),(1124,68726859587658),(1125,62129789820970),(1126,1071985917487964323),(1127,1342104578082299938),(1128,6107602994),(1129,5704851492),(1130,6308905039),(1131,745551),(1132,671823),(1133,8389353532),(1134,8523751486),(1135,8523571262),(1136,72543150109230114912059504),(1137,118761551667395),(1138,1058467972921286810),(1139,8389361723),(1140,1139515171880214682),(1141,8523497551),(1142,1040446),(1143,8389533732),(1144,8523472958),(1145,1144036913717887150),(1146,118761551667401),(1147,139104396091548),(1148,8389533755),(1149,8523472928),(1150,1116992771199557683),(1151,1148521271623344282),(1152,8523751462),(1153,598054),(1154,8523751494),(1155,8523595855),(1156,8389533788),(1157,6174760986),(1158,62128715800608),(1159,901193),(1160,8523595831),(1161,1040439),(1162,8523726903),(1163,8523309111),(1164,6174760992),(1165,16040058974),(1166,70124486727690471777525896),(1167,50512935650458584662560384324313751572),(1168,7248453705),(1169,1080992565509988444),(1170,8389484636),(1171,6308905033),(1172,9187325324954648723604),(1173,8389492821),(1174,1747438439814627344),(1175,91882494631631095138156576),(1176,873787398823288983),(1177,93469495550062),(1178,5503410231),(1179,140754468430005),(1180,14027415752),(1181,959353042628690067),(1182,8523702327),(1183,8523702342),(1184,140204713058540),(1185,101167217803285),(1186,698225990808482368784529850389),(1187,34088887451673),(1188,7248453709),(1189,7181344845),(1190,6174711828),(1191,4698071081),(1192,16980082797),(1193,14295400517),(1194,68726658138172),(1195,30788003479572),(1196,1148557009375559868),(1197,8523571259),(1198,14698496095),(1199,696370),(1200,5704736823),(1201,8389484580),(1202,1139540452258021408),(1203,8523702366),(1204,1040491),(1205,14647097645578116849670),(1206,12818833502),(1207,1958087),(1208,7584178212),(1209,6107603024),(1210,6174711876),(1211,50583239802953),(1212,62129789829161),(1213,9150562458240799809673),(1214,51682549882905),(1215,6308929558),(1216,6308986905),(1217,12684599388),(1218,9999974485),(1219,614088385005442611331649274025),(1220,6308929609),(1221,7382425635),(1222,7382425641),(1223,8523751518),(1224,1941572),(1225,9372026982010096443486),(1226,118761551200325),(1227,8389353501),(1228,959370086870974611),(1229,15905824860),(1230,9372026983113165594826),(1231,1260139118661004613611700301475312683729420294),(1232,1148547663123931338),(1233,68727060791356),(1234,8389533764),(1235,1613932),(1236,1315081330715058213),(1237,1351748),(1238,745494),(1239,69825297080375),(1240,6308978710),(1241,745545),(1242,1957961),(1243,5503524886),(1244,193138595692191461224688517126),(1245,8523726907),(1246,6308978761),(1247,1116994970558857308),(1248,745522),(1249,5302050841),(1250,8523751515),(1251,6174670873),(1252,62128581582873),(1253,46734613487686),(1254,129758144053359),(1255,68727060734025),(1256,8389378077),(1257,62129655382057),(1258,16322195863432651591688226),(1259,1368134),(1260,7583670308),(1261,7583998025),(1262,30789480030244),(1263,1139543212782231701),(1264,128656686538949),(1265,9445872513348911407290),(1266,9408956492909703970936),(1267,851282596235452572),(1268,69826572361805),(1269,77380661380308926557708457),(1270,265743168031834150),(1271,32439351566374),(1272,1053944575775555645),(1273,122060489089183),(1274,1144036913717919918),(1275,112712626946228),(1276,5503574048),(1277,122060489056415),(1278,51681744576537),(1279,6308831254),(1280,128657827389637),(1281,131957302050973),(1282,119860995194963),(1283,1080980467190964308),(1284,12684599404),(1285,8523726879),(1286,1058450378654703779),(1287,8523726939),(1288,954846689523851287),(1289,8389492827),(1290,9187383865151929393302),(1291,70729171056983362311127202),(1292,60755311598650549368701076),(1293,1153058407294771353),(1294,1040497),(1295,8389492813),(1296,108307264643142),(1297,119860995530845),(1298,8523571270),(1299,3468240117675648557078),(1300,499930348655099951),(1301,7248257069),(1302,1067481766225600674),(1303,1958055),(1305,132507057873052),(1306,122608164495519),(1307,1067482319001313434),(1308,128654941085807),(1309,9408897943914786971846),(1310,1071986469458632911),(1311,129207516225743),(1312,1135019818724262044),(1313,10773384958046126833704),(1314,7584178249),(1315,8389484612),(1316,1004404981955256466),(1317,62129655603274),(1318,9372026982006338191434),(1319,1144042956669296749),(1320,1144052859521712196),(1321,8523595835),(1322,14966907074),(1323,122609439637699),(1324,28413151371725998324670515),(1325,1085498367852232860),(1326,8892402629444485013660),(1327,76473265913203121821540508),(1328,1144034160576274525),(1329,1053942376752324662),(1330,819747501359702073),(1331,72846562344929316084162736),(1333,70729023113665776215015450),(1334,8080592741425252483229),(1335,1071985916682657955),(1336,8560293671679284551816),(1337,1117012562744901725),(1338,8781713157803979694253),(1339,279255616248537126),(1340,17047437407),(1341,98967321780281),(1342,127961291594075644193300841144209903845382),(1343,14631207007),(1344,32439351566377),(1345,50583239802957),(1346,5704925261),(1347,16711581750),(1348,7181017129),(1349,58827831877673),(1350,279798025736104219476255440902),(1351,770065),(1352,14698406047),(1353,139654889177150),(1354,1040443),(1355,2576059161281805791331996049473542),(1356,62129655324713),(1357,6107602964),(1358,69826169462825),(1359,508940846780317737),(1360,14315236402833979179024),(1361,11990734953972924284934),(1362,14026522716),(1363,122060488827037),(1364,6107455538),(1365,307042983687591149205452980240),(1366,117111478493331),(1367,6107603017),(1368,51682751389769),(1369,1751946989861617670),(1370,140754468823221),(1371,46734814511125),(1372,1769965786551910416),(1373,1135044003818864699),(1374,14966317115),(1375,7584202829),(1376,117570065306552872502165510),(1377,299605065995780472142095843334),(1378,34088887451679),(1379,1071986469458256035),(1380,8523579471),(1381,851282594758877330),(1382,851265545885409330),(1383,66524614721561),(1384,30789077336081),(1385,139654687866934),(1386,1144016572148334655),(1387,14124629597067599032680484508161671174),(1388,1769961388371099654),(1389,8523522070),(1390,50033483571225),(1391,745542),(1392,210473382429295763860352008198),(1393,131953475969135),(1394,1040463),(1395,7449755727),(1396,14315236411080517582864),(1397,14757800599428658323474),(1398,6308454419),(1399,2213875028713569280026),(1400,6308405267),(1401,10256813081834014621720),(1402,9150512897751291936888),(1403,7600842277073078861864),(1404,14462675230390592077830),(1405,1270064574820999191),(1406,113261778682014),(1407,562984042241654809),(1408,114912791191752),(1409,8389091373),(1410,7859159740101682217107),(1411,8388976681),(1412,753681),(1413,130857723322411),(1414,9298276008123998470268),(1415,98966449619093),(1416,130857723322443),(1417,6308864032),(1418,14698496159),(1419,1148547663123792063),(1420,62128715956301),(1421,1071986469458387117),(1422,7584202797),(1423,1135039056016539742),(1424,6308929606),(1425,34155142983842989261160454),(1426,6308798531),(1427,927843789497942074),(1428,2271862636144544624498899939401744),(1429,1193495685648056336),(1430,900819988616085558),(1431,8191340774156578226328),(1432,8670969634168966987923),(1433,13624737989),(1434,7382310947),(1435,17047126075),(1438,129758144315567),(1439,8389091357),(1440,1747465382480273424),(1441,13221372011),(1442,112162871140533),(1443,671751),(1444,131954080358574),(1445,7584202769),(1446,62129789821008),(1447,116561655005255),(1448,8523702334),(1449,1067457028019355804),(1450,1751949734949642263),(1451,118478825850722435089956870),(1452,1342130966160039973),(1453,810733705035440277),(1454,423388948615307290),(1455,13422329873),(1456,626469297404112141561766363294),(1457,999919526887129244),(1458,70125667436420724566597785),(1459,252231819058339862),(1460,65592084932391524614971538),(1461,1139541563380416668),(1462,235231579674516340720154148880),(1463,139104060137645),(1464,1148521271623344298),(1465,130305551278274),(1466,562980742968352793),(1467,8744810636617775857818),(1468,104466155413658),(1469,9298014799895232479386),(1470,1067456477927940244),(1471,120410080764061),(1472,1139540451855302688),(1473,139101912670389),(1474,25692736177638115870228496),(1475,140754468872379),(1476,959370087072440473),(1477,1121513417821560985),(1478,8389361709),(1479,12483739775),(1480,14698537114),(1481,51682751209497),(1482,8389304380),(1483,8855310942778535420013),(1484,210470662272369615354256818182),(1485,38386863075924849274781702),(1486,9408924974309382127772),(1487,1139543212849717450),(1488,8523571255),(1489,1747420847360221218),(1490,25692736024507482068238342),(1491,918837140670292132),(1492,1071986469458370735),(1493,62128581582880),(1494,1067465274222354596),(1495,5704753181),(1496,46733405388829),(1497,34088618950685),(1498,1053942376886517823),(1499,8389533781),(1500,51682549882911),(1501,901199),(1502,12175256455500821782597),(1503,8389304397),(1504,8523522121),(1505,1144046259767885970),(1506,1085498917607686291),(1507,140204713017567),(1508,69824693067801),(1509,6107357209),(1510,1148547110146531482),(1511,1144045709810909342),(1512,1058450378587496602),(1513,6375653399),(1514,34088618926117),(1515,1148521271623278762),(1516,30790016974895),(1517,68725584338964),(1518,851279295821291666),(1519,68725584339004),(1520,101553901346193908850819104),(1521,50583239802947),(1522,4169455104698815545369),(1523,6308929565),(1524,1139513522209980564),(1525,927837191354384408),(1526,878300893853974677),(1527,999919527021469868),(1528,14647097636781285597190),(1529,927841590474686518),(1530,59927544922157),(1531,614082641722252133067079876772),(1532,5503410211),(1533,74961259975859206752632996),(1534,140204713058491),(1536,1062978718233223331),(1537,62129789821002),(1538,1139515171880214698),(1539,8560262142083779338376),(1540,118761551470745),(1541,139101912670395),(1542,574459190847246546381307134088),(1543,101553901341682612642054176),(1544,120410080764051),(1545,68727060914261),(1546,14462751801482010001480),(1547,9150562458790488350867),(1548,68726725238861),(1549,8389361741),(1550,1787944446839660562),(1551,986391685037899923),(1552,9334561469085136699448),(1553,77077064627628292944658578),(1554,139100771754093),(1555,65893504672012992762839186),(1556,14899961931),(1557,1139543212782231733),(1558,129207516225731),(1559,103366442524780),(1560,62129655504975),(1561,8389492795),(1562,1040431),(1563,69824491544601),(1564,5503377443),(1565,6174711881),(1566,68723235201056),(1567,8389304349),(1568,51682549948447),(1569,8523571273),(1570,418868854232907805),(1571,16980082756),(1572,140754468872427),(1573,6308831251),(1574,14315182367884989136912),(1575,94569275646117),(1576,101167217344573),(1577,101167217483883),(1578,8523595807),(1579,1040415),(1580,11216124833512066236456),(1581,7315496992),(1582,7382491183),(1583,8523726895),(1584,62129789820976),(1585,7248076835),(1586,140754468872373),(1587,846777897163497635),(1588,1053925883809447993),(1589,100065759666233),(1590,8744675525879773077668),(1591,1139539911093215405),(1592,1058466322579816604),(1593,1058467972921122988),(1594,77682376290325531360313508),(1595,4612095892728226332698),(1596,9335137971623916118169),(1597,72846488553457668425375913),(1598,1135035762380177468),(1599,72544109294885952004866184),(1600,828761848245551165),(1601,71335294313373298058428578),(1602,12684599387),(1603,22971214066320769101824016),(1604,1144027566728003710),(1605,1071986469458632899),(1606,7010587006258986164374),(1607,14351828114618972332050),(1608,140204713058485),(1609,70125519893996081396629640),(1610,544997681480040489),(1611,7181033510),(1612,7181033513),(1613,72846562340426815028764842),(1614,8892402629446632571036),(1615,1582191375910432450352649271918608),(1616,1139522868595876012),(1617,131957100421300),(1619,120410080796831),(1620,1121499673456353444),(1621,139104060276923),(1623,1144030862041391172),(1624,64080005230591513344573586),(1626,1144024264971370578),(1627,131954818023495),(1628,139654083772511),(1629,139654889177183),(1630,1121499673456353443),(1631,42208100647482305233536249587660325032),(1632,116560715472954),(1633,9372081013107238518852),(1634,1144050660498407486),(1635,128654941069380),(1636,62129588068393),(1637,131955623329875),(1638,9408623197396797784227),(1639,131957100445876),(1640,138554573144132),(1641,1049455824656179348),(1642,1144024268730073214),(1643,815245002385178787),(1644,129758144225455),(1645,837756402512601234),(1646,139654084378682),(1647,62129655603241),(1648,139654083895358),(1649,71333560148283137287602339),(1650,1144046262451945540),(1651,71938096822548198619160739),(1652,138554573144173),(1653,116560715268146),(1655,139654621692024),(1656,102265185853589),(1657,9298212955529252167804),(1658,1080992565912174650),(1659,76171182000725206135717956),(1660,139651399532654),(1661,138554170048580),(1663,846776247090618516),(1664,5111662455682689889434800969949332),(1665,1135035757481656431),(1666,128655343738986),(1667,122060489162949),(1668,1144046262452551806),(1669,8228234248008869593235),(1670,8634076146023091626146),(1671,1144016572148777087),(1672,824258248618221716),(1673,70428120333326306072019102),(1674,8855256880339271532603),(1675,837753097467387927),(1676,824258248953856148),(1677,138552693194835),(1678,139650460450942),(1679,8191340768108928786603),(1680,7822293274650800259140),(1681,628946084214071726511920472237),(1682,9408924974860211806381),(1684,954863182198333499),(1685,77077249234685017944711326),(1686,1117024664687673412),(1688,131957099847791),(1689,128655343722588),(1690,8389484603),(1692,1080963973643755579),(1694,77078319213410682550992964),(1695,8634125687269736620218),(1696,1135017065582411858),(1697,8523702331),(1698,1135009369202589759),(1699,1053942376751988790),(1700,6936813540762291781787),(1701,128655343738974),(1702,138551887888494),(1704,66195846798365096429199515),(1705,122608030015637),(1706,120410080755861),(1707,589330793994154389098380648603),(1708,8781713157804248031390),(1709,9371873833233950163038),(1710,17047175348),(1711,815246651719704686),(1712,837769594772381754),(1713,74960116246193741512245396),(1714,138554573144261),(1715,131955623452756),(1716,131957099847774),(1718,846777897163530409),(1719,954873078474244178),(1720,779216205366190190),(1721,986394981894971547),(1722,1071986469458272429),(1723,1148547663123570861),(1724,131953475952732),(1725,986407079945781434),(1726,779216205366214819),(1727,102266662019166),(1728,900819987341131830),(1729,4899397673),(1730,41875712499080041305602216868460118162),(1731,5172598827662191161713734290989203),(1732,986400480124199067),(1733,1148546562538381466),(1734,846777347407683748),(1735,118761551274137),(1736,139652204838995),(1737,139654620708959),(1739,1135023666812919866),(1740,103366241058837),(1741,1135035763185762372),(1742,128654941085790),(1743,102266662002780),(1744,8523751483),(1745,139654889685116),(1746,954863187835650107),(1747,75263454537274165730443410),(1748,1117021358972141662),(1749,314460346836072349175294066694),(1750,69826572116009),(1751,1144016572148678782),(1752,113811936993429),(1753,1053962722549907605),(1754,100067639099502),(1755,9298239977127016390780),(1756,9408897946114548261011),(1757,9298239983723683659844),(1758,8707921669113421209787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464319,get4 s2464319 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464319 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc58a8acb0cfd 0xeac00b8089014e 0x2b2c6a4408981ce 0xeac04484f8814f) (w 0x148c200408981ce 0x192c10183b114a2 0x39c1d580890c9a 0x60628a88368297)) (q (w 0x21aa0ffc9791035 0x836428884112c2 0x2240bb814b09f1 0x2012044c0e70756) (w 0x249441440e79302 0x203c3bf88348297 0x33244214177908a 0x35f211dc81d10fe))) (q (q (w 0x181444b430583be 0xf064ba88648757 0x1a5640881d3106d 0x369a396c0111a41) (w 0x24f441947d9968a 0x2b5244bc84b10a6 0x4a42804a3186c6 0xa1411c4a518026)) (q (w 0x4a534c32b065a 0x10c403a4b398862 0x132c06284e88863 0x18245d44b3b8986) (w 0x2ffe0078af49753 0x2da62658b690985 0x13e4091842b00c1 0xf6c42f4ca589f6)))) (q (q (q (w 0x10c621888a0995b 0x22861be837f15f9 0x2152659cd0b1175 0x2222676c85f0a2a) (w 0x34c434348939126 0x1a142f783ce99fb 0x166c19643cf8d12 0x31c2654d0b89fe)) (q (w 0xc607280309a43 0x1c8244ac4e11129 0x26ec44b4d2781a2 0x34be05f84ca912f) (w 0x34de17682ef0fe5 0x13e269dc42b00e5 0x1a14291888d911a 0x353e41788290bee))) (q (q (w 0x162c2ca85b704e5 0xade15b8003083e 0x1c243878ad90c92 0x2a7459a83631296) (w 0x1f1c40488250d4e 0x24fc237802b09d6 0x2d4413b85f70d0a 0x13845874a9d8cde)) (q (w 0x2246b5c4c30996 0x2a741c284fb0c5e 0x353c2c286850a46 0xada54ec8290bee) (w 0x351215bc70f0e12 0x353e186830f05f2 0xadc02882210b69 0x133c3248d4f056f))))) (q (q (q (q (w 0x16d623786a70e12 0x13ac2da888d0fd5 0x74c0e886850a46 0x24fc2fb8571039a) (w 0xadc32445b596a2 0x1a9c38489bb099e 0x7340e981d10bee 0x1efa0e6cb5108de)) (q (w 0x1cbc05582f701f6 0xd043e78be9057a 0xe644dd81b10662 0x20404287cb15a2) (w 0x12402380830096 0x24fc2da8665039a 0x13ac2b8868503a6 0x2db2023c2ed0bee))) (q (q (w 0x2d44126844d0292 0x249417c893f186a 0x1922024c963148e 0x1c340ee84cf034a) (w 0x11bc1b5816d00d2 0x15c449f8b51127a 0x1f0c3c9804b8bee 0x2a742fb80470d0a)) (q (w 0x7362358bbc808f 0x150c44c8c3f1161 0x30fc3be42b788de 0x1aa3dfcbbf0b6b) (w 0x2b1444c493d84ae 0x1572568c8b10422 0x22c4249851b0322 0xec44c880889a9f)))) (q (q (q (w 0x124c0fb855e9b2b 0x14c458874d1132 0x306e28c8c1a9b7f 0xfa458389d11b7e) (w 0x180448387ab0fbe 0x212a6e0c87d0d0a 0x31943178a53011a 0x11c40a852f1b82)) (q (w 0x11e2c28619153a 0xada54ec42f08bd 0x1a0c2b8856f0056 0x15d215bcbbf186a) (w 0x19b26e0c02d0056 0x2a72622c33f188a 0x8b40304dc38b9e 0x114622885649b8b))) (q (q (w 0xa3643583bd051a 0x8b40e187270585 0x2d141948a0d0656 0x15c26e3c35b1a8a) (w 0x19b26e4c1d10c02 0x22c46e5c51b067e 0x373629985351132 0xe5a6e7c4930ac1)) (q (w 0x1c7c44c829d02c2 0xadc36b88b111e2 0x30d460d8c3f001a 0x173c0448dc282c3) (w 0x158422385649b87 0x2eca6e8c19318b6 0x1b6c4588719053a 0x374e34386011132)))))) (q (q (q (q (q (w 0x1efc6eacdc7105d 0x37246e089070d12 0xca40918dc49baf 0x37665a28dc58656) (w 0x1a246eb8b071ba9 0x375e13f85a29bab 0x125c65fccbf0c82 0x179402f85cf085e)) (q (w 0x375635586851baa 0x226436d87451a9d 0x306c483868906da 0x2a3c6ea886b001a) (w 0xfa430c8dc11b92 0x375629780470b0a 0x2a5a6edc7450925 0x1efc3444a97967e))) (q (q (w 0x1a142ff8601001a 0x206c40887c30f26 0x19fa6eac52f1baa 0x31bc6504ddd9706) (w 0x37744108ca19b8a 0x10bc24b845e9bbf 0x17345298ddf1bc3 0x124a6efc68906b6)) (q (w 0x7dc36d87450892 0x37826f1c55b0ab2 0x11942b74de58b9a 0x17340448dde9bcf) (w 0x2bde0078af69bbf 0x11c2c28ddf1ba9 0x355c66d4dd58a5e 0x13ec6168d2f0996)))) (q (q (q (w 0x20c042839699b7 0x37a615a87209bbf 0x306c0068c351b99 0x125c1e3845e9bd7) (w 0x37be2e7842f1bdb 0x17fc300800d1b7d 0x2604342851b0a32 0x294c3e787f91b7f)) (q (w 0x1a241ad8dc71bb2 0x371e1f488951b82 0x20bc60d8b071a9d 0xdb444c86db0e8a) (w 0x18043e38dc10d12 0xfa46e386850bfe 0x1fcc44a88089a9f 0x1e4c3e1881b1b7e))) (q (q (w 0x7ea3c9c3e91a9e 0x5442634809804e 0x34840638cd29a9f 0x16146ca879299a7) (w 0x37546f786190a5e 0x343a3c9c585008e 0xd2454881e505b6 0x54051854f0f5a)) (q (w 0x2f7427d8b9100c2 0x138458781550616 0x19fc6ee84c30996 0x37bc3c985cd0112) (w 0x11e2c280471baa 0x2ea4196812915e9 0x13e43b38435046a 0x28e5a288bb185a))))) (q (q (q (q (w 0x59c18e81a70635 0x1b5c45887171132 0x23c43438601160e 0xd8c2c387e70f66) (w 0x26fc28f851d066e 0x21a429180a3109e 0x125c6e140a3910e 0x62c2ae40a38146)) (q (w 0x32fa0d3c8990926 0x10bc24b891b0d56 0x7964b68dd900be 0x28c0f28a53109d) (w 0x2cfc45840a39032 0x28c2c241e59132 0xd6c47640a3808e 0x294a185cdef1bb2))) (q (q (w 0xc2c427831d9b26 0x28e02385850146 0x1d9a185c36b0b69 0x2ffa2aeca6f1916) (w 0x28c41645b593f6 0x16cc2c640a3808e 0x1e4c59a82208f27 0x33141b588990e12)) (q (w 0x1f9c3d985410a86 0x21ec2fb8887160e 0x206443d85f71376 0x11c05185419b52) (w 0x37946ee882c8147 0x161402380a30112 0x1e4e0238d928147 0x22c42328747034d)))) (q (q (q (w 0x26fe5f381a78ab2 0x21ec2fb87930d09 0x21ea051c0470146 0x342a3c9c84f1a86) (w 0x48c4168af5968a 0x11c0518a330b9e 0x213a2a0c0470a82 0x28c2d48b359866)) (q (w 0x15060238541110e 0x18bc0238b870f25 0x11e2a080a30b9a 0x99a051cb830cf5) (w 0xd0c152822d0382 0x2b1c51781ae8a83 0x29b403047938376 0x28bc21785a4945f))) (q (q (w 0x322e02e8c9c94db 0x10dc3b68ba914a1 0x331628a8770997f 0x150465f88bb0ea1) (w 0x8b43c9852318e6 0x1e4e023852318e6 0x21aa600c42f1801 0x31ca65fc85f1242)) (q (w 0x1e4e29187930ba2 0xb0a685c8e70e65 0x30ec4354d0f814a 0x8ac1334c3b90be) (w 0x1c43c44d438376 0x6040f08d7c8f13 0xcc43368d97113e 0x8ac5638d430bca))))))) (q (q (q (q (q (q (w 0x35d4598489f854a 0x1e2427d8127178a 0x11c616805b113e 0x227e3c985231976) (w 0x10dc1d7896f14b5 0x1f1c3cb8daa92df 0x14cc29a88210676 0x2f1633686690b8e)) (q (w 0x16c3c483531a85 0x132a3c4cc2d054a 0x13ec59d8789014a 0x227c04480470af6) (w 0x35623c4c5230f26 0x1f3c6f5489f8c12 0x1146d54d438f3e 0x6f46584d75804a))) (q (q (w 0x320e00c8c829b53 0x227e3b6889f0021 0x171c6ba8da9154e 0x19b4334833104a2) (w 0x37aa553cc83167e 0x2a9c28a87a50fae 0x350c29185330a6a 0x13e40908c70954f)) (q (w 0x148c0238aa709f6 0x2f12553c7890f26 0x2f16336866904a2 0x2a9c5e285151049) (w 0x1c9c2654aa78f26 0x2f1627d84f9085e 0xc6436a813b15d5 0x15c434186010642)))) (q (q (q (w 0x128c5d2819d033e 0x51c5554aeb8c8e 0x14cc29a8aeb150a 0x1edc2c3861909d6) (w 0x93c1dd88510fd6 0x21ac42f88d3197e 0x7ac5e28aa715d7 0x1e4c29180470af6)) (q (w 0x36aa3c4c7890112 0x145428c87a50fae 0xce4553c5330a6a 0x2bac6a1866b0cd2) (w 0x2ccc2654aeb826a 0x13ec27c814d178b 0x11c2bd81eb15d6 0x28cc2d487930a46))) (q (q (w 0xb740b047898f12 0xeec25f80ab058a 0x1f7c3d5885910ca 0x1d421d4161924a) (w 0xd0c0e08cb08f27 0x2a9a575c8bb00b6 0x51a553c14b0a36 0x2db43538ad995b2)) (q (w 0xeec638c277033a 0x24fc5a8894b11a6 0x21f442f886b0cde 0x2bac55387b70fd6) (w 0xc62553c23d0a46 0x1c0c5ac81b90566 0xadc61a88d30dde 0x2164425892d0da6))))) (q (q (q (q (w 0x2efc2d986670fbe 0x12442c42b78a3e 0xade15b89210fa6 0x2bae43287d70091) (w 0x2d660f58d33056e 0x2b641b84cb1847a 0x9dc0ce846f16da 0x19bc49f8b5106e3)) (q (w 0x214446983bb1296 0x1fac43e885f10d6 0x8f45538cb10f6e 0x234c0d88160954f) (w 0x249433688590662 0x2b66652875e82c3 0x1b4c38181b90336 0x21644698921049e))) (q (q (w 0x2efc29188bb0fbe 0x24843e980489963 0x58428f8cb10b66 0x14540a5404995d6) (w 0x31c2024caeb0092 0x234c1dd894b0b6e 0x32fc337893f16a2 0x1fac43e885f10d6)) (q (w 0x7ac30c80490f6e 0x1263c480470af6 0x234c490824f16b1 0xada0a5caeb10b2) (w 0x258c17c8925049a 0x52e57581eb0296 0xeec4a585b706e1 0x19bc49f8b5111a6)))) (q (q (q (w 0x217c4358851197e 0x52c3db87eb10fa 0x11c2bd8aa70092 0x5ac3ba40498f12) (w 0x1ffc60d88f11ba6 0x52e3ef87ab176a 0x52c2d98c290b25 0x2ac06282dd0432)) (q (w 0x36341418ba704ce 0x148c0f583430382 0x22320b0c05f047a 0x20a20b5c5230bee) (w 0x5ac30c82a502c2 0xbd4006814a82c3 0x31401e820f05ba 0x7ac0de84cb0156))) (q (q (w 0x4415181df1052 0x4a43af8061084e 0x22ec27c8ca50246 0x18640b5816109f6) (w 0x14d40f241618a46 0x212c60d8c350a66 0x5ac0f2c7df0f56 0x31a40a542b7847a)) (q (w 0x212c58181e48297 0x36542bd816102d6 0x3140b5814a82c3 0x31b415b82830156) (w 0x20a20a5c05f03d6 0x6c430c814b02d6 0x16a43358567049a 0x178422b84f88297)))))) (q (q (q (q (q (w 0x52e29181610296 0x11a0b0c3431ad9 0x12602487890296 0x9cc2db82410acd) (w 0x1b440d181dd06de 0x1b7c384870f0e16 0x11bc35383d502da 0x19bc49f8b5104ee)) (q (w 0x21f442f8d030297 0x13ac02487b70fd6 0x1e24023857b03d6 0x7962e885408093) (w 0x221c3c4816b10f5 0x33b46f140498092 0xd6c6458dd882d7 0x79434286890bca))) (q (q (w 0x211213bc049008e 0x11c141c57b14a6 0x211a15bc2770092 0x17243df436f94a6) (w 0xf5634483719242 0x211c299cb03152d 0x37043448a8f07aa 0xadc4838c1b186a)) (q (w 0x1a2215bc2770092 0x12413b82b71a8a 0x5ae0b58854856f 0x2094344890706e1) (w 0x37044838a8f02d6 0x20bc2bd8619186a 0x5ae0248047056e 0xc9c6908af50111)))) (q (q (q (w 0xade6ec8a2f00c2 0x173c1b8c0891675 0x208c2bd81e5056e 0xa0c023857b02d6) (w 0x28ca141c049008e 0xade0448b3316fe 0x21c04083db07e9 0x10dc5bf896e8103)) (q (w 0x24ec03043d58ea2 0x27fc5bc842f019a 0xd6c1ea812b1822 0xfd60b489fe87ab) (w 0x1a241ad8a6f07a9 0x15ec15b86850bca 0xa0c0b58049008e 0x14cc410427784ee))) (q (q (w 0x241c6e086891836 0x1a246ca8b3b1a8a 0x124023857b151e 0x130a0b5c27702d6) (w 0x340c342427789d2 0xade4b388588507 0x28e20a1c143125d 0xd6c41d82db05ea)) (q (w 0x1a241e988c30392 0x15bc040893f0aea 0x241c1ed89ff019a 0x15ec024816b056e) (w 0x37744114049808e 0x148c2e684f9085e 0xfdc07980b282d7 0x128c027848b18b6))))) (q (q (q (q (w 0x248425c84bf0b96 0x2ae437587570776 0x93c36a86c31132 0xeec469892116be) (w 0x11cc3008535104a 0x37042c386650c32 0x10bc2e68ddd02d6 0x5aa079c52309f2)) (q (w 0x3ce2bd80f3121e 0x1c9c6ab834919e1 0x19dc265842f0c56 0x13ec27c867f185a) (w 0x148c07985cd0112 0x2ca079c049008e 0x2f9c3be416b8326 0x93c54788471562))) (q (q (w 0x294c422892111a6 0x1a1430089071b82 0x302c33e42b78d12 0x32846378c8a87ab) (w 0x1a1434485e506b6 0xfdc15b836e87ef 0x2c6c03042b78af6 0x18d43158155153a)) (q (w 0xadc33f86770996 0x12402385cd0112 0x18d454e40f381e6 0x17340448ddd156a) (w 0x1f5c1dd8b5e856f 0x339c008436f8296 0x329421389670ebe 0xd2460583250646)))) (q (q (q (w 0x18bc31586370cfe 0x13ec27c83850252 0x11c07988bb0a5e 0x25a442c43f78092) (w 0x122e07980470af6 0x14ce07983f71a09 0x17dc6e0836f12cd 0xb741cc436f89d6)) (q (w 0x52c16d8083010a 0x19bc4b388970392 0x1f8454883311b82 0x18bc0a68cf10cfe) (w 0x13ec69f83850996 0x122c29985f706de 0x15ec02481eb09d6 0x11e07983f7008e))) (q (q (w 0x2e1c317808d1b39 0x11c2918d4b0a46 0x9ca023c0f30092 0x5406540498dde) (w 0x53c39884ca81e7 0x312433b88f713be 0xcaa1b7c67b0297 0x293c3344285850a)) (q (w 0x28cc44f43f79116 0x283419681790246 0x22ec6168765046a 0x14ce0cf87f08917) (w 0x164c2b385190bf6 0x1fbc27c84171192 0x52419e887f061a 0xfdc4458a4f0cd6)))))))) (q (q (q (q (q (q (q (w 0xfde023848b008e 0x22b41db83df074d 0x236415a82b30846 0x1eec2758d9112be) (w 0x462245c73d10da 0x14d618c831f06c2 0x21b461f848b1259 0x171c19b82f90fde)) (q (w 0x222c4298c330b92 0x338c3b2448b808e 0x16742658d2f0e4e 0x30b40448cdb0c5a) (w 0x20c427c842f09f6 0x30cc2d48a4f0916 0x11c44583f710a6 0x1d944fd889e87ef))) (q (q (w 0xbe443f8c2d1176 0x31ca2a0c88b0662 0xbe443f854104ca 0x1d922a0c88b0662) (w 0x17942ce82bb1266 0x22466d84cb1a5e 0x19ac2d48c2d09f2 0x15041ab848b06a6)) (q (w 0xfdc19882f910fe 0x26fa1fbc0471116 0x122e2fc856f08de 0x1506046862f170d) (w 0x178633d862f0cfd 0xd84453462d87ee 0x1d1c0c58dce8cfb 0x1d5e49688b10db6)))) (q (q (q (w 0xcd42b0867d0729 0x326424587570322 0xfa42bd881d05da 0x122e3dd87ef0c32) (w 0x11c33ec3471061 0x22b23bac62d07ee 0x12cc32482b50566 0xd8444c477d876e)) (q (w 0x64c1ee83950f13 0xad407880b3074e 0x6cc55984bd0c92 0x1b4c374877d0ad2) (w 0x122c28b8ab9125a 0x20741768a8b1932 0x21b43dd87ef0af6 0x21841dd806e87bb))) (q (q (w 0xcc4444886d07ba 0x10f415b887f10a6 0x19dc31a845f082e 0x11c3ba85d70112) (w 0x1be31683f71706 0xb6c0e48d270ae9 0xe641ca826f15aa 0x66c177819301ea)) (q (w 0x1d9440381591522 0x2ac0628cf10572 0x13ec2658d2f0fc2 0x175c5b1808900de) (w 0x1fbc5c1834d069e 0x18b43ba83311112 0x11c418804707ee 0x70c0d58a6c80df))))) (q (q (q (q (w 0x122e2e78c0087ef 0x210a316c5fb0fe1 0x13846044775803a 0x124c2348de68efb) (w 0x15643f8c8b10e8e 0x21b45df851517ce 0x157a44bc5230fde 0x64c28c851b0fe2)) (q (w 0x225441847f19302 0x2c1c44b87f1100e 0x148c3f786191b2a 0x11c40e888b00de) (w 0x230a44bc58507d2 0x128c05948a78bf2 0x330c25f86e91243 0xeec4c08b8d0da6))) (q (q (w 0x1fbc436851517ce 0x222c2908b3b1116 0x24ce291857b10c2 0x24ee3208b010b45) (w 0x225c6ca89331061 0x150444bc04700de 0x117a499c0471062 0xf742eb8497082e)) (q (w 0x21fc1988b831296 0x214c68e82b70bc2 0x16146ca886d1266 0xade0238889112e) (w 0x2c942348aa3077d 0x7cc0f885690ae2 0x3ec07a816904de 0x2b3c3c08b130abe)))) (q (q (q (w 0xcc427088070326 0x132c2f084c30156 0xbb46ca82b70962 0x207429187bb0fde) (w 0x1bc44b858507d2 0x26220f9c0471112 0x2184037886d0a46 0x1be02381f30af6)) (q (w 0x2240f9857b1675 0x1bc2f0814b0c5e 0x11e0238831112e 0x1be0a88153057d) (w 0x1f8c441800d0f7d 0x1a1434485ef0c02 0x1f8c3d78deb15ca 0x32ec342414b943a))) (q (q (w 0x52c0f9c8830bde 0x20020a5c0471ace 0x37ac6df8d95112a 0x28743d787e307d2) (w 0x52c0f98a1d1056 0x6ba0a5c0470afe 0x35b403041f3846a 0xade38181b884df)) (q (w 0x12ec4d180ab1901 0x22544368d910a2a 0xbf447781b11b2a 0x11c442857f0b02) (w 0x210a1eec14b1116 0x14c4162899f05ea 0x268c4c080ab0662 0x30fc5df84bb11b2)))))) (q (q (q (q (q (w 0x1fbc0f5849d0a2a 0x2c47781b10f76 0x1dd2005c5bd05de 0xcc42658d8d0156) (w 0x2c43685bd0cd6 0xbbc47781b11b2a 0x16041ee88070326 0x11c442888b19de)) (q (w 0x2e0a588310296 0xb520a5c78518e5 0xf7626d83df113a 0x1ebc43c804b0d09) (w 0x2292025cd310fc6 0x10ac1f347758182 0x30a460147bf884e 0x2ad450e804a912f))) (q (q (w 0x11c2c081eb0d5a 0x28dc517404b8016 0x229433f49338246 0x26ec48a883292df) (w 0x1ab433b800a933f 0x191c25d49bb808e 0x28de27084c2937f 0x2572536ccb91ad1)) (q (w 0x20a460185e9082e 0x318c643495d9056 0x189455f8901048e 0x20ac57187c70ace) (w 0x16a40f588a5026a 0x1604005804b1376 0x259c43249bb808e 0x26ec698895c9517)))) (q (q (q (w 0x19ea025c0470096 0x355426548b5916a 0x2e0c22e845712bb 0x26ee33d8677068e) (w 0x77254bcab51061 0x22b436d86d70222 0x6e437f87050dc6 0xa5414c8489033a)) (q (w 0x189431188af076e 0x21b44b88ce51296 0x16ac3dd87ef1376 0x20c4442887f0bce) (w 0x16040f586ad152e 0x2e02580470016 0x1892023c1d70ae1 0x17cc025c57104da))) (q (q (w 0x75e06180588223 0x13ec6ab83270701 0x2c1c46c8b28952f 0x193c1844aa3951e) (w 0x1dc2558c2c5154f 0xdfc0fc8013001e 0x2bd63528ab495d7 0x18145ce822d1935)) (q (w 0x2fc44dc4b018016 0xedc5c688d90da6 0xb8c396849d077a 0x94022876f198a) (w 0x10d421b87690ee2 0xdfc2cf82351966 0x28bc5e688ff06b6 0x16c1a281231bb2))))) (q (q (q (q (w 0x1814580805d026a 0x2a5a396c00b15ea 0x13ea54bc69d0c9e 0x2c06687800f0a8e) (w 0x2d663b48cc51a15 0x95c580c4371602 0x16842cf8d7704b2 0x2b1c3968af50eda)) (q (w 0x2242c28de100c2 0x20da5afc00b0c0a 0x9645804b638c9e 0x1db42d0859f1aee) (w 0x2bd43028ac70382 0x1cb40058b5f173a 0x25fc6d288469603 0x148c05480cd01ca))) (q (q (w 0x8dc6a8807309f6 0x13ea11bc0c100b6 0x2d7e44f85471aae 0x1cb4641805d046e) (w 0x16c00586050b42 0x193c6b142379602 0x2d7c0058b590176 0x320c02e8af5046e)) (q (w 0x18143968b0100b6 0x2d3c26e42378016 0x2a429180cd12fe 0x2ec6a88b5909f6) (w 0x8dc2bd8b5f16b2 0x17402d8c830b42 0x2bd4302872d1602 0x151c35042378016)))) (q (q (q (w 0xb0c06083088e5b 0x28bc47f806b175a 0x174451983450246 0x30cc660406b8b9e) (w 0x3942918b0d09b2 0x48405484fb019a 0xb0a072c0c116b2 0x39421b84ff029e)) (q (w 0x228c1f340e58182 0x23fe1e6840d881a 0x355427f814f1561 0x10427388ff086e) (w 0x42072c1c301ca 0x13ec2a3869d051e 0x2ac645482c291ff 0x139c2064b018182))) (q (q (w 0x19ac1988b010082 0x641e6864f161a 0x16a42c2806b01ca 0x173c2e88a330c62) (w 0x1ae0058af5046e 0x3764072c69d18e5 0x10360608cfe879b 0x2ec6aa843716b1)) (q (w 0x166c47f420b8416 0x2eb46aa814d040e 0xf8c51d81bd0586 0x19ac198820b0032) (w 0x1ac2bd83cd197e 0x28cc31886330b52 0x181411b85cf0ba2 0x2fea035c00b15ea))))))) (q (q (q (q (q (q (w 0x82e32785a104ae 0x82a11bcd0b0ed1 0x2c03586051636 0x82c66980608417) (w 0x82e03585851bde 0xdc21e6c05f1739 0x82e035820b0af6 0x13fc0a7840d09d1)) (q (w 0x334c2638b330b0a 0x82c51980c71a42 0x3494005406b80d6 0x13ec6ab8afc8417) (w 0x1814348876d185a 0x71402f8c75044e 0x82c1a98605158e 0x1cb457e420b8016))) (q (q (w 0x16846bb8437152e 0x181402f89a10eda 0x82e005820b06e3 0x18145b5825912b1) (w 0x82e005820b00b6 0x19043e08cc51549 0x148c2a38db90d22 0x13ec21b8235054e)) (q (w 0x26843b685a11752 0x2c5ce81230c0a 0xf52105c06b0416 0x2c10586a51bca) (w 0x2c32105c5850112 0x204212cc64f1b3e 0x9640c0895f0f2a 0x29ec32787e9161a)))) (q (q (q (w 0x2504035820b0016 0x4c3a8420b8016 0x31cc2a285471b72 0x1a4c53785a10466) (w 0x39212cc6051a4a 0x2ea457e40e59a4a 0x39435085450a8e 0x1ac005860504b2)) (q (w 0x361c44f8b5881cb 0x10bc21b84fb1aae 0x966302876d0b3e 0x962101c4370405) (w 0x39400586a50d22 0x10bc21b8a9684b3 0x1a8458b85a119b2 0x1745ce43d58c0a))) (q (q (w 0x190449d8499044e 0x80c5ac800f0546 0xf542a28547113e 0x964072820b0af6) (w 0x2c4a0800b0c0a 0x96602e83cc8417 0x355c1e6ccf10995 0x181461684fb081b)) (q (w 0x37bc07280890016 0x89c63a46318416 0x55c27081968c67 0x1cb609080bd098a) (w 0x37bc039863300c2 0x227c0e2820315fa 0x15ec31885450a8e 0x3941a9820b0112))))) (q (q (q (q (w 0x71600586a500d6 0x8de0078013046d 0x30b427d8a9d0819 0x82c044800b0c0a) (w 0x1f22206c0e50c6a 0x18c631b8633044e 0x18c403080bd0995 0x80c54e8afd00e6)) (q (w 0x15142a38697113e 0xd4c0e28585081a 0x1814352863501ca 0x82c044806b0016) (w 0xf5600583d5038b 0x126432082a315f9 0x1cb45ce440d8b0a 0xd4c101807306e2))) (q (q (w 0x2242068afd113e 0x151c2a282590c0a 0x1ac10581c507aa 0x7141b780e50016) (w 0xf3427d40e58416 0x2082105cd13038b 0xdc641782599866 0xdc21e6c64f1619)) (q (w 0x3942e685a900d6 0xdf4537807287ab 0x36e421b8afd081b 0x31cc45184ff0a8e) (w 0x2c30285d100d6 0x39451983d50246 0x396327884080d7 0x9643f4829f14c5)))) (q (q (q (w 0x13ec0878d330c9e 0x20a21eac82f053f 0x1ac1ea46318b66 0x72319c00b0d4a) (w 0x1ffc41d86358326 0x2c345328c530c83 0x13a42bd864f0612 0x132c26180ab018a)) (q (w 0x1a94317808900d6 0x185a319c6330016 0x1a5e6998d971a6a 0x15d413c81470ae5) (w 0x243c1dd85b70a62 0x217c65f8d4107b6 0x23644a587eb0f6e 0x392396c86b093a))) (q (q (w 0x21ac24e8649055a 0x18cc34b87c990a2 0x18ce035800b0d4a 0x1fc2318c63104b1) (w 0x20343fc87f1960e 0x20543f887fe91ff 0x2a3c47f8d350fe3 0x2c348863291ff)) (q (w 0x2ccc59d83d48c67 0x299432043d589f2 0x1a842f2864f1192 0x132c0558cf102f2) (w 0x13e420b84fb1b2a 0xf542bd829f0efa 0xa7e005863300d6 0x18c41eacd951675)))))) (q (q (q (q (q (w 0x1df447f493b80d6 0x148c03586190c62 0x24ec2bd83e9053e 0x365459d882e853f) (w 0x15ec1e648ff853e 0x2c14f88ff079b 0x21f41e6872c853f 0x1ac005829f0d2e)) (q (w 0x4c4878754853f 0x18341e6c011001e 0x30ac2f048ff8bca 0x257c41245e19282) (w 0x2686327893b8fd2 0x18cc14f836f0bc2 0x2494417429f8016 0x2012319c8290bc3))) (q (q (w 0x366a51dc8410c6a 0x2a5e43288590776 0x30ea57ac1d905a1 0x1242ba4b01924a) (w 0xf6c19e8593125a 0x148417c85b30a36 0x1784411882f0f8e 0x1ac27c84171052)) (q (w 0x2c352829f061a 0x185e30b887c8093 0x15d458bc2cd0c91 0x1c0c4d485749637) (w 0x9343eb86d307b6 0x60429083bb0292 0x1cb452382f912c6 0x2a5c396cb0119da)))) (q (q (q (w 0x22403580491676 0x2c32786a50c5e 0x17ec3e385328093 0x11340a48593049a) (w 0xbe42d98963111a 0x20bc27c8417198e 0x14ce414830d0bc2 0x14ca2f0c2231049)) (q (w 0x2c035829f0d4a 0x19046298a3a8a67 0xc2453284cb0156 0x18bc04486a5112a) (w 0x2db254bc57b0c9e 0x135416b8c3f06ca 0x2c1c0e98aa30aea 0xb8c5df849d129a))) (q (q (w 0x219440a883b0c2e 0x1b5a551c87d0fbe 0xca438b835b1bbe 0x8640cf82750442) (w 0x223427c84170b26 0x52419885b3061a 0x249417c8963049a 0x11340c082e30e2f)) (q (w 0x2c063278a47124a 0x14c45f34b4f8016 0xabc5f887210da6 0xa5c1ef895f0ef2) (w 0xb8c64c81d30aea 0x21ac14688411036 0x1a945a787b70fd6 0x2a8c005857b0c9e))))) (q (q (q (q (w 0xfa42bd8533152e 0x1ac30c864f0092 0x12600586a5053e 0x164a14bc89d0ae9) (w 0x86439e858d08da 0x5241268329125a 0x16cc4b1844d0662 0x11b64928a4705f2)) (q (w 0x12600586910091 0x113438b864f111d 0xa7c0058925148e 0xdbc0358829105e) (w 0xdf423645338092 0x151c2a284eb15fa 0x20a44178523151e 0xdbc14f806b0a66))) (q (q (w 0xf02299c00b0092 0xf6c1dd89cb0aa2 0xf0643288590e7e 0x2a2f0c5e1105d) (w 0x1784414471797fa 0xa7c38b853300d6 0x22c41498b748a67 0x124c3a287470db6)) (q (w 0x64c5838dd10ac2 0x3d40e88bd28bc3 0x132c45880ab1132 0x64c2f085190a36) (w 0x1ffc58385310a5a 0x225440a87f118d2 0x365459d83e90af6 0x18643ef87ab10fa)))) (q (q (q (w 0x1241b7853300d6 0x314c0558a3a83a3 0x22541848a650996 0xf542bd864f1b2a) (w 0x2c024836f0a66 0x2ff439641d183a2 0x7441e0829f0c9e 0x2a8a1e0c06b0016)) (q (w 0x1ac30c864f17fa 0xfa40e8800b053e 0x2b42035c3c10af6 0x1794350835b1762) (w 0x3264544898d11b2 0xa34420849d05da 0x1edc3f5886b1036 0x2c327830d1602))) (q (q (w 0x2c024829f17fa 0x1ac1e0857b03a2 0x7e46598cc48093 0x2494236837d1a56) (w 0xf562a3854509d6 0x2a2446c80df0ae5 0x12744bf8be71932 0x21ac40d828d1082)) (q (w 0x2a3c1ea8a8f0f6e 0x1ac024864f0a46 0x15040e883c10af6 0x126005829f0a66) (w 0x20ea035c0810fa5 0x180c2b740818c9e 0xa361738a8083a3 0x219442589611075))))))))) (q (q (q (q (q (q (q (q (w 0xc642d48b0a853f 0xd7415683371866 0x21ec302864f107e 0x124443884f0016) (w 0x74c2bd88188783 0x243c2b8883f10ba 0xf5635085e50c9e 0x221c19b82f90781)) (q (w 0x1db21e0c049109e 0x17344a045339466 0x127449a884e8a83 0x20fc1b785e190d2) (w 0xf0400586a50c9e 0x10d40a543c18092 0x1fb410382bc8297 0x18441681bf199a))) (q (q (w 0x48c1918327084e 0x22ec27d84f90862 0x2c1be837f17fe 0xc9e111887a840f) (w 0x81e02482070781 0x18ac2ae846d10f5 0x81c45d83d50c5e 0xf0444387e709d6)) (q (w 0x2f32103c0490016 0xf565d48a330246 0x221c3f384eb08d9 0x27941ea887b06fa) (w 0x12400583c1040e 0x12600583c117fa 0x13ec265817919e1 0xf066a484fa840f)))) (q (q (q (w 0x211c34a8a77106d 0x1576213806087ab 0x2132315c8bb00e1 0x27c42c585e71866) (w 0x124357462f8cd6 0x1cb62f388968e2f 0x1cf64268bb7108d 0x1fc666589351079)) (q (w 0x225e0078011172d 0x4444b8cc50cd1 0x179c4464961801e 0x193c14f86690796) (w 0xcdc3f249cb99d2 0x30ca3f2c6690cda 0x2b0a44bcb27112e 0x4c4b049f1855a))) (q (q (w 0x2a5e03c820a94cb 0x1c5c35089f30415 0x35c40304aa38016 0x474217859d1b0a) (w 0x30b427d84f9024e 0x18442f280490b02 0xf843594ac38016 0x15bc3f1883d125a)) (q (w 0x15c42de85c71b82 0x2b0c10546b38bca 0x2c3278a971546 0x184c03b820a9587) (w 0x12454b8aa31586 0xcdc6cb8d78952f 0x98c132866b0586 0x258466c85a90bc6))))) (q (q (q (q (w 0x13e40bc8cf1085e 0x1a8461688a309f6 0x2a5c00587171396 0xcec35947178092) (w 0xcee33686690672 0x6c40e481af00e1 0x23bc2b881270b3a 0xf2c61684fb09f2)) (q (w 0x1cf453281590676 0x1c5c2f2860f0c22 0x2c3278a971396 0xf7c4f8433b8092) (w 0x1fac3db856f07c2 0x2a8c2f2864f1082 0x1f2419d88510016 0x1e1219dc00b0676))) (q (q (w 0x361c03943cb886a 0x183c51e459d9ab2 0x1e403b86128d67 0x10bc4528d568c27) (w 0x82c61684f9023a 0x7046c6471789f6 0x440ef8cd68e7b 0x166c08e81210066)) (q (w 0x13e42178ddd114a 0x1e1627d8c2d1146 0x2fca4b0c64f0015 0x258449d49cb86ba) (w 0xcec3c2833b0e2e 0x113422847178016 0x9ac0ad871488a3 0x2ad20adc393072a)))) (q (q (q (w 0x1a3c1c2426b8d1e 0x1c5600587170676 0x160238bc14f00c1 0x300a38ac0490e2a) (w 0x318441547858bce 0x26e441b49618f9a 0x19fa4dcc7a50fae 0x35ac4d04a3d9406)) (q (w 0x15fc0058d3f09f6 0x13624d0c0490e2a 0x236457088c30a62 0x179c4c58111115e) (w 0x20cc66085ab076e 0x21343e788471096 0x18d43fc4a658f3e 0x17e44f84a979066))) (q (q (w 0x292c3f187af107a 0x115c2c5843b0736 0x20023d7c4170b52 0x7244578d39159e) (w 0xaec15c8b49041e 0x2a5c3d7867f0662 0x10240558c6b0c82 0x132c3be807900ee)) (q (w 0x13e469f820b0986 0x2994120858e8417 0x16ac35a89710bce 0x1fc2204c84d1096) (w 0xa7e204829f0f0a 0xa7a204c2e31075 0x13e432784170416 0x15fc19d800b1342)))))) (q (q (q (q (q (w 0x82e02485810e2a 0x1ffa14fc9711099 0x1dfc40a433b8326 0x1dfc40b458f9076) (w 0x16f459a4715907a 0x82c0248881110e 0x355c2ce8bfe8f0b 0x1ebe105882c8b3b)) (q (w 0x1ebc0a681bd0585 0x229433a81210ece 0x160410583850b3a 0x13ec4518c2d0092) (w 0x2c27c842f0f0a 0x193c2f0883e8b3b 0x19d638381b88bc3 0x21ea383c4171495))) (q (q (w 0x22042ce872d8e5a 0x13ea2cec0490416 0x1eba3b3cc2d1ae6 0x1e142ce800b04d6) (w 0x2c39688808017 0x192c005c20b0092 0x21942fb886c8417 0x21642fb886084d7)) (q (w 0x1cb651c88308b3b 0x21b4135c26b0e49 0x19341ed87b48f0b 0x17fc2b947af90c2) (w 0x37044a7856f0f96 0x202a3dacdc907b6 0x2c0c1b987b5122e 0x20d23dac521167e)))) (q (q (q (w 0x21124d0c52f135e 0x1ed24d7c8471782 0x1ed600585790c9a 0x2034326894f1065) (w 0x2c2bc87b507b6 0x211432689a08f6b 0x1ed600585770f6a 0x21423d1c7a31171)) (q (w 0x1ebc00587b51576 0x2c32585770af2 0x253e65c8d148f6b 0x1fc24a1c1b11285) (w 0x33743268daf143a 0x192c00587b51343 0x19340054a398016 0x21b44e7886094cb))) (q (q (w 0x29943f849cf943a 0x15f43da8cdd139e 0x21124e7c00b1472 0x192c4e74a39921e) (w 0x19346db49cf8016 0x15f43da888b0016 0x222c2f7890f10be 0x192c3da88830016)) (q (w 0x21824e7c00b139e 0x2382551c86d0776 0x137c26148e18022 0x2aee3da800b0b06) (w 0x178c131865d1759 0x2c55d8089078e 0x21fa2c1c7b50b06 0x273a55dcd310bce))))) (q (q (q (q (w 0x196c26145838b06 0x2c2be8d070016 0x222a2c1c583139e 0x221232dc8830bde) (w 0x2874418494f929e 0x29943da8cdd129e 0x3192105c20b0b06 0x36846d745838d52)) (q (w 0x20346d688328f6b 0x26824a7c7b510a6 0x2686005820b0b06 0x37724e7cadb10c9) (w 0x160c3f84a9d953a 0x17bc6d08a389587 0x21844ed886c9473 0x2b0c4264a399472))) (q (q (w 0x2994005820b0b06 0x26842be8a389587 0x26ba4d0c00b1586 0x26be4d08d1d166e) (w 0x2c4d785771055 0x253e532894f1342 0x1fa451c895f10cd 0x2c4a7857d0af2)) (q (w 0x2c3258a651342 0x26862d58828929f 0x36ca38ac7151099 0x130c0a68089114a) (w 0x278c33084c709f6 0x2e005820b129e 0x2e52044c7e912bd 0x244c419420b866e)))) (q (q (q (w 0x21824a7c8530cc3 0x239c44549af92ee 0x253e326894f171e 0x299632388bf057d) (w 0x296052814d0195 0x14540c0891310d9 0x192c6d1894f0c9a 0xab417088b88197)) (q (w 0x1fec6948837129f 0x253e1ae894e9587 0x102c1d6847907cd 0x359c4364adb86aa) (w 0x2c061ae87f695c3 0x2c2e0ab8173032d 0xfb659e83ed0b49 0x1292162c1b10589))) (q (q (w 0x1bdc08c44a58956 0x32c3548384966b 0x22144ed88608197 0x24d45694b3790da) (w 0x2cf622b85de95a7 0x2cf433f814f06a1 0x2d264a7884286a3 0x15325a7c853100e)) (q (w 0x114c56d454d87a2 0x214a56dc4e509f2 0x192c403864d1692 0x2cdc00580cb15b6) (w 0x338256dc64b0196 0x32e45294b379462 0x17bc48a4b49909a 0x2d243268b371066))))))) (q (q (q (q (q (q (w 0x32e56d864b0196 0x15c256dc64f0fd1 0x2d262fd8b3783b6 0x1a2a18ec31d1111) (w 0x108a345c36b0c02 0x108e1d384d70a5a 0x15c25acc5f11131 0x11a5afc5f30396)) (q (w 0x62c2ad40478be6 0xe625b6c53116d7 0x2b12041c083010a 0x15543144ac586c2) (w 0x93e123824f07d6 0x24b444c80471159 0x11045de40479162 0x10ce03d843296eb))) (q (q (w 0x28c20e6c4410399 0x48c6a84a31861a 0x1036308840c96ff 0x2d825cbc30d171d) (w 0x1acc6c34b618022 0x264e34089928d67 0x33da499c93300c1 0x2a3c5944b9d8026)) (q (w 0x2b466ef8ad09653 0xb4c06f80dd193d 0x2aee30c8aba976b 0x1aca5dec49f18ed) (w 0x179c4324127824e 0x2f0600887708d67 0x3c00980110ea9 0x5fc0ba8a1497a7)))) (q (q (q (w 0xfc2be8a710a9e 0x4c5e04a1589ca 0x25f44214bc1801e 0x116c31e4c01900e) (w 0x16f44424c298c86 0x55e09081569857 0x30ee601894b083d 0x192c4368abd0195)) (q (w 0x31260c088e6957b 0x28c4549849d126a 0x35fc4184a938c9a 0x192c549858318c3) (w 0x2992549c0cb0a46 0x22ba4c1c6491306 0xf3c4424a659186 0x28546d08b4e98d3))) (q (q (w 0x192c2918c691472 0x28560658abd1526 0x192c29187b518d1 0x28540658abd1526) (w 0x1ef442947b58c9a 0x193406585230c96 0x64405940cb8f6a 0x5ac2ad47b58326)) (q (w 0x32c2f0416b97ce 0x84c14081e88bc3 0x178418e4281842e 0x2fca065c0cb109e) (w 0x293c495431d9226 0x179453745e19116 0x2856344868506b6 0x192c4188913150d))))) (q (q (q (q (w 0x2a1e3548b869473 0x282c36d8b1d1259 0x135c1f089e90d16 0xf7c1df49e9893a) (w 0x282e487856f157e 0x169a549c37d15d5 0x1844119840d086e 0x294621b8a50881b)) (q (w 0x2af603b85470c56 0x2f32575c12904ba 0x2baa206c40d0256 0x2a3c4f44b1d86fe) (w 0x63e0c7855a93d3 0x189a5a7c3df0add 0xe5a5e6c491151a 0x8e2634c365052a))) (q (q (w 0x1d8c3014c6d96f2 0x8ee11d88848ec7 0x29a2638c497081d 0x31d65a280610246) (w 0x24ca315c5470c55 0x24ce0e0808d0ba6 0x70c1318d2318dd 0x196415e49339266)) (q (w 0xd1c55a893318ef 0x320621b899c9267 0x2c54641ca570a9d 0x32042f1845d185a) (w 0x231c2f14c81886e 0x28d42178b44918f 0x31cc1f9854f0c2a 0x32045e1812b118e)))) (q (q (q (w 0x322e32980cb0382 0x98c1308d230651 0x32c64581c3127a 0xfcc30a4c8b8ca6) (w 0x2f0c09588c70a02 0x2d141a1842f1902 0x8cc548838887e7 0xc04052832d0656)) (q (w 0x322c1f982bd0586 0x32c51c864d1266 0x348c1fb43f38ca6 0xcb409188a51b4e) (w 0x541a38c05197a 0x36dc4454615846a 0x2f3c50683310cd6 0x23343d884fd0252))) (q (q (w 0xfdc51785a908ae 0x8d40de81bf0c9a 0x32c51c83f30c2a 0x1ec463943f78ca6) (w 0x32a41a183451166 0x177230ac6530196 0x19340f382890516 0x8d41fb81af0c2a)) (q (w 0x194c0658a3907e6 0x70c1308c1e83cf 0x3a42804289927a 0x2d1415c842f0152) (w 0x7e4575428b8256 0x79a1f9c40d0022 0x1c418e41e78c96 0xc763b2807300ea)))))) (q (q (q (q (q (w 0xe24299805d1bb1 0x194c0658b150026 0xfde21b8a3903ce 0x185630482331935) (w 0xc723b2c913106d 0x79c30a864d07ee 0xc7632980cb1472 0x38e05b80e30151)) (q (w 0x4ac05480e91175 0xaec51a8c7287ef 0xfde09580e307ee 0x2e9c2e7842f1b79) (w 0xc7465983f71952 0x185432682ff03ca 0x194c0658a3903ce 0x2e9c2178c1087ef))) (q (q (w 0x231c14588bc918f 0x4ac659828901c6 0x193430a83f7063a 0x28e40f386530196) (w 0xcb42458b4481c7 0x326c30380110252 0x38a144c2350c2a 0x28e40f382890c96)) (q (w 0x1ea2071c6530196 0x115c09484f91906 0x31d4534808d08ba 0x32c1a38ca90382) (w 0x24f43ec41e78ca6 0x29a4196805f00b6 0x70c131808c8517 0x79c14581231b4e)))) (q (q (q (w 0x32c51c834701c6 0x31dc33c41e78ca6 0x307c5348b7704ae 0xd1c07181e70256) (w 0x79e32980cb1472 0x19342f0852f079d 0x38c0f3828b95c2 0x30141ad8cfc83cf)) (q (w 0x2345018da70356 0x32c1a380e3002a 0xc760f38a390ca6 0x221440e8abb12f1) (w 0x32f4046831d0b52 0x194c0658a39068e 0x220a0f3c1e701c6 0x79c14541ff83fe))) (q (q (w 0xac435c41e781c6 0xc7645d8ad88517 0xa0a0f3c64b03cd 0x260a141c88b1976) (w 0xa0e24e82830a2a 0x16cc1fbc52f07f1 0x73446a43f9949e 0xbfc14141cd883e)) (q (w 0x28e40f3858301c6 0xa0e071864b0f0a 0x24aa20fccf31115 0x38c326841f07f2) (w 0xa0c51c81e70b06 0x25a443641e78c96 0x38c0f388650c96 0x79e2978d6881c7))))) (q (q (q (q (w 0xd62141c8b50ced 0x16ac41e43f984ca 0x2684415441f9076 0x19fc22f8c0a8917) (w 0x16a41d88a9c8bc3 0x126a30ac5670ad2 0x1046209841108b2 0xa02329c74d0925)) (q (w 0x16cc30b41c7838e 0xcb23c2c66d0cd6 0x78c10a4285850a 0x1f7c2b941e38546) (w 0x1e452842158f56 0x974038457380ee 0x15ce2b981291176 0x1ca3d4ca1d1001))) (q (q (w 0x22ec1178225194a 0x95412f83288fb3 0x19a44454255854e 0x1e459c84f884bf) (w 0x2a7c40e42a780f6 0x231e02e8a40916b 0x174611685d10b41 0x235644289791039)) (q (w 0x2102499cc6d065d 0x1bc0ca4a0d86d2 0x23962a288e480df 0x582517cd8b0995) (w 0x2ccc2d34a3985fe 0x20f43ea884c9483 0x272c5934a519002 0x2bf409588e49397)))) (q (q (q (w 0x18ae206862b0ea2 0x6523a8c0791579 0x4c01748e59a9e 0x183c0a54a69801e) (w 0x103457e8a9d8a8a 0x151c00947518ea2 0xea42084a9f8a8a 0x436472810c8753)) (q (w 0x2c9a208ca511105 0x29465f98beb129e 0x221a55ecb010ff1 0x18fa56cc87b0b66) (w 0x305c2614aeb8932 0x2f0e352836e9603 0x1ec03b89e10389 0x2433d4bcf89f2))) (q (q (w 0x333a004c3b119a2 0x1a440048c179676 0x192c60b40098c96 0x2d4e5018b52983f) (w 0x1a4433b867b1376 0x2460f83b119a2 0xb6c46188408013 0x15d42fc81c907a6)) (q (w 0xf6c4ff837d0ade 0x1fac42f887d0f82 0x8bc0fc8328983f 0x360c40a422f8022) (w 0x2284236881590b2 0x231c11781c718db 0x18fa63bca8f00be 0x31b4152821704c6)))))))) (q (q (q (q (q (q (w 0x31dc24c8a8f11fe 0x126640f8c7700c2 0x243c1e988a70ae9 0x21f442083db13fe) (w 0x2a7c21d48a790be 0x48c0aa84ff050a 0x20546a348ff8a8a 0x205603588a708da)) (q (w 0x30c07f8499183d 0x130c274810101fa 0x148c2758b3b0996 0x1245e185470a8a) (w 0x126632780090c96 0xec440a82a31a79 0x2f0c29184eb0932 0x1a64614869d0c9e))) (q (q (w 0x151432580490d22 0x23fc51744998012 0x18c6318882e8d33 0x3444453469d9676) (w 0x20563f585690362 0x11a468889f11a8d 0x15bc0d883f107a6 0x216442583db0ad2)) (q (w 0x205452387ab0fbe 0x36cc31884c709d2 0x192c291869d0762 0x126624c80091786) (w 0x1d2a34ec64f17e5 0x12644168b3b0762 0x260048bc30c96 0x13e403d89e1182d)))) (q (q (q (w 0x2baa24cc64b0012 0xfe41ac88c70542 0xdf409187d90652 0x2cec0e2860d00f6) (w 0x1ec4f0807709f6 0x1245e1800909f2 0x305a1acc4990c96 0x192c00484f91666)) (q (w 0x164c0a4862c87f3 0x20a417c85b31192 0x20bc319806b08a2 0x10c4030819b047a) (w 0xc3420b8afd084e 0x13ec09481231176 0x2cec00484f906b2 0x2ccc32583f91786))) (q (q (w 0x2cec318800909f2 0x2ccc32583f91786 0x2e22004c00909f2 0x70410b435985ba) (w 0x2cec41643f9854a 0x18b61b3889c8933 0xa5a3a5cb2d1079 0x15bc04e80df08d2)) (q (w 0x27fc1e9892707e2 0x1ac3a5829787b6 0x5545e284fe8e97 0x19dc33d88a5029e) (w 0x2bf240ac0090d22 0x151c2a28859881a 0x184444b8d4c914f 0x35dc6c24a2f8bca))))) (q (q (q (q (w 0x96403085a9158e 0x132c41780b90186 0x25742178a2f0c9e 0x151c3258815114e) (w 0x242a283e50f0e 0x4f4327883492bb 0x216c42f87d3108a 0x192c4ae8276827b)) (q (w 0x1d2e327874a84ef 0x229c09e85230762 0x9de13b88150012 0xf6c2488a211675) (w 0x2a7c0078bd30036 0x1514004840d07e6 0x34023e9c64b0a8e 0x148c3a5485b818a))) (q (q (w 0xec440a87d3027a 0x4f632582771676 0x12441f883b10931 0x4f442e888107b6) (w 0x2c04265413d8c96 0x126613f863e84ef 0x227c57e827700e5 0x1e1c41782590b52)) (q (w 0x151c59d885907ca 0x151409e864b1786 0x29ec1cc42778012 0x31ec33385570522) (w 0xfc42428d9f0c7e 0x181412c85a907b6 0x229c4178afd1046 0x192c0248bc30a8e)))) (q (q (q (w 0xec40048545027a 0xa5c34e425984ee 0x2a7c5e9804507cb 0x148c20683f31966) (w 0x190a3a5c5470a8a 0x116c13f86438d22 0x10dc1018a9f0b4e 0x4f42a286050092)) (q (w 0x39213fc0090c96 0xa5e3f5885f052e 0x2a431f84f71bad 0x27fc1f880cd090a) (w 0x1cc05f852307b6 0x1242b285a9113e 0xec412c827f0c0a 0x242a3813d04ee))) (q (q (w 0x193c0bb43f18c96 0x2fc26384e910b6 0x30cc2d4889f0eaa 0xa5c13f874b108a) (w 0x2f0c13b83b104b2 0x148c2a3864b027a 0xf920bbc3f10012 0x148c0bb8bd300d6)) (q (w 0x151413b83b10a8e 0x168c22c849880d7 0x26441018b330792 0x27944168b3b0762) (w 0x4f4302804900d6 0x712035c64b0012 0x1dc206813d9a0e 0x2dba0bbc00900d6)))))) (q (q (q (q (q (w 0x52c45042598baa 0x31cc12c86af0d42 0x52e325800900d6 0x17943078b1d0799) (w 0x52e00481770296 0x474452868f1aad 0x13e409e842f04ef 0x241c284fb185a)) (q (w 0x27cc1c0427f80d6 0x5dc035864f0d42 0x52c13f864b0d5e 0x2cea0a5c823136a) (w 0xec459d41779a0e 0x1ac0bb814a84ff 0x2d9c560414b8c96 0x31ca0bbc0d705d2))) (q (q (w 0xe0630282978ba2 0x4f21e4c00900d6 0x4f60a583c900d6 0x10bc08e8a331aad) (w 0xf2661684f909f6 0x52c302806b027a 0x2c745ff40098012 0xf0c5b4406b953a)) (q (w 0x35ac27f413d802e 0x1ca0a5c3c708ae 0x10ec6058c11045e 0x1514004813d0296) (w 0x91c4d4413d8a8e 0x52e2f388af0c4a 0x2fea1e6c6b10fed 0x1a444dd43e583d6)))) (q (q (q (w 0x176c501813d07e3 0x4ac5b4413d978e 0x116e02e83c716f6 0x4ac09189a716d1) (w 0x126434c8b7a8933 0x33a41be800908b6 0x1384262445b827a 0x1902262c0b90933)) (q (w 0x193c6358a3b08da 0xf1c26580ab151e 0x4f41be852309d6 0x31d209ec0090efa) (w 0x2d141178329044a 0x15141be845b027a 0x17447f413d8a8e 0x3c00484cb16d2))) (q (q (w 0x116e1d885470a8a 0x2ac31ac2e90c69 0x116c3be84cb17d6 0x1d7c2d585650762) (w 0x3c008869d0036 0x1514004813d153e 0xf1c5b4413d8a8e 0x104207445b80ba)) (q (w 0x18bc41745818b02 0x280c20b867f19d2 0x132c5b48d5502aa 0x3342317c009027a) (w 0x29245658a030cfe 0x151c31783b10e62 0x27dc33f462f827a 0x1b4c19c88208d33))))) (q (q (q (w 0x20bc49187b90a36 0xe8454783bf0e6e 0x12c43f48cd10c92 0x10f422b86990c9e) (w 0xfa42658d550876 0x2400b85450a46 0xce609e862f1946 0x113622684470ab1)) (q (w 0x107c2d5894f1001 0x1a661d68a548c5f 0x1902358c3f10671 0x105c2088c6b1496) (w 0x4f426580ab1aaa 0x33a400483390efa 0x2b2c558474b8d62 0x151c3a58db30e62))) (q (w 0x4f43588ce90672 0x2e0c5be413d8c9e 0x18466886b19bba 0xec41e387310242) (w 0xce409e8d2f017e 0x13d8012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1842008533760098310),(4,140202431127752),(5,128108004597946),(6,1024045),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,252231817850200084),(15,1148524568480202806),(16,8523571222),(17,267418020511369698041284132870),(18,106663500726279),(19,145140366901257),(23,106663500726409),(24,873798943896707223),(25,76473302905768810835624082),(26,109414427410578),(28,145138219417609),(29,145140367032329),(30,13423018121),(32,11275534473),(33,13423149193),(34,106663500726289),(35,18776927656597856405909387647742246918),(36,136355616989403),(37,62129789829167),(41,1842014031989407760),(42,136901614280841),(43,815244452293714068),(44,117111478493332),(48,13691617436),(52,14942214005766452543494),(53,77078171643959491331211384),(54,959366237774971033),(55,101167217778846),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,810737553594581141),(63,23576857594774247088193542),(64,140203436884022),(65,4026990609),(68,102266796671061),(69,139100771754020),(70,139104060137653),(71,14497259628),(79,10404224894390134603803),(81,140754468569269),(82,116558635663509),(83,6863004037123065208978),(100,810733705035423890),(101,120410751844472),(103,14295400556),(112,10256632915856673923090),(113,16711901396),(114,140204644991030),(115,1134990677303345244),(116,122607761555607),(117,100066162565266),(119,423388944185614357),(120,188186834760201105790816354310),(121,954852741670437013),(126,117111142949015),(132,7969822189045649948808),(134,65289853400927773301874824),(136,7584186415),(137,423388398255300637),(147,77077728922101723442667667),(155,1270046982970499095),(158,77077876491552913522073721),(161,752701397239825061232456826909),(163,46734747664413),(165,10773407505185080008741),(171,8080520668986196787347),(173,144294678647088453969743795054987790475282),(176,842274297536159913),(178,572007186159501318),(181,10183026117635884621842),(183,1769950939722170374),(187,963153922599436240987824979974),(192,954863184950042678),(199,51683220758553),(202,10805821596),(203,10805821592),(204,10805805208),(211,152462120675700776578307898578888133050374),(214,1071986469458370723),(225,94569275629730),(226,8191340774156578275486),(227,574459795531544305827776315528),(229,32989107314727),(230,99739700901477130552516674),(231,1144052858045300758),(232,110621361578706581909454894),(235,117111478526105),(238,10846928735012546469922),(241,72846340749794557503545480),(242,8892389092256921264297),(243,16108044415),(244,100067236438178),(247,113261375971486),(249,1058448727910678691),(250,12961514585457818947677277351336607750),(251,8523096095),(252,1148531167496462499),(255,9298239969427482067052),(257,129758144454851),(259,8191340774156578316474),(260,14351949731602201067526),(261,8389304379),(262,1135023666813649020),(264,37479504587904174327562256),(266,579387977797812130688010534940),(273,8389484629),(279,9408767322481753350302),(280,1058459173606678686),(283,76169927532045205417214044),(285,9372026982010096779390),(290,562984042241605677),(293,59927142178848),(295,508958988453650469),(298,855786745417285800),(300,139103993028781),(302,1058450378587398298),(303,1144052852273807452),(309,1144042962440675412),(311,7527118359970660556956),(313,1342104577746755623),(315,5213210694031743889635062523879579),(319,1117009818999496773),(320,70124486759215669169111176),(321,140754468823227),(322,103366643802266),(324,8892389109849510027427),(325,14647012062340783030278),(326,66524413354025),(331,8892402629446834282683),(334,11216124826914795126824),(335,1080966172331425828),(339,122060489220291),(340,131953275027628),(341,131953275027624),(347,1787953244006555682),(354,846777897163325477),(370,1957926),(380,8389484604),(386,788225053955530915),(389,2576175530366135190104603596292102),(392,4899495944),(398,70730351788215668036616298),(403,1117021358837923925),(413,128653061865505),(424,626470204061569856336527982747),(425,138551150198964),(426,14228742341),(427,138552223965370),(428,959370086870884409),(439,1153060609002791125),(440,138550948823148),(441,8523309087),(442,122106156644342787438133278),(448,9408924974309583839419),(449,139650796044470),(450,140754468716763),(451,1053953926456688786),(453,8523849813),(468,72544109439018734414504072),(469,9408924974860211888323),(474,50583239761987),(480,67103463509295200654885022),(484,8892402629446834282655),(485,1071985918628978861),(486,6715299420763586723848),(487,1144046258962292830),(489,6308831299),(490,64079931448118263008444472),(492,7382622281),(494,1663350723072556335735950884880400),(497,13423403202),(498,74961259975859206752600105),(499,13826056386),(501,30789345779744),(502,1062978718233215141),(504,9408979010907841142965),(505,9408897943914652590243),(506,51681945968671),(507,128655075303530),(508,72846340749793457857699976),(512,128655075303518),(515,1117021358972141679),(516,1053942376483864633),(518,1148547112294113455),(520,9298239979326979375216),(527,1080992565644075062),(529,817072465783354039329855406147),(536,1148538315395580050),(537,932356736383549611),(548,5704917069),(550,6308864069),(552,761933),(553,16107839691),(557,959379434062119058),(566,7010604989866606018576),(570,1080966173674037306),(571,100066833408057),(574,131407344656581),(579,129758144454863),(581,131957100281965),(582,508967238213673033),(583,1459212463790161989),(585,12396716465226540220488),(588,959377234703098004),(589,131955422773452),(592,14966317163),(594,213860581916678),(598,1787979085415464966),(610,959377234703098003),(617,373837805493084198),(656,8389238857),(665,1085496717511090332),(666,698225385201770832913307500562),(670,8523571279),(672,140204713058539),(676,17047478490),(678,8560194581487600410695),(681,563002184384872504),(686,986402131472122012),(697,8670969634170040967327),(704,614090802709476361153528791192),(705,139104932995253),(711,1053942379637981243),(718,1144042961635237960),(730,74961592156877316515283064),(738,68727060529197),(744,1085498367852109997),(749,138554573168874),(750,1071985916682657962),(752,9335115465171859439803),(756,69826572542046),(766,69826169520175),(777,131957436268703),(778,9335110967619948552228),(779,1135035763185762397),(789,77077691956542236949643426),(790,23576488736460014279082000),(791,72544183072842948933410875),(792,138554170097844),(793,138554170048604),(794,66524144672788),(800,8633895965198249295892),(801,77077913403060407521378480),(802,62129789829193),(809,15053047611840715653192),(813,1144052859924349039),(816,102266796236858),(823,8523702310),(826,1841996439535001634),(830,1144053406258126974),(837,8523595823),(842,954863187835650087),(843,1135035763186417789),(844,14966939847),(846,1148531166355374134),(847,1135043461646319684),(851,14462675234789779685392),(856,1139522868058890388),(857,1053958868621451348),(858,7584178244),(859,14462675240287337824262),(860,1787965338231652358),(861,1805979736741134342),(862,959370086870974617),(863,139104932995308),(864,1805985234970443792),(865,15089787958356128956422),(868,3252489),(869,3318025),(870,1058468521871622306),(871,62129655324720),(872,99740438883837766401540138),(873,1783467236833591312),(874,14794640053176776130566),(875,1823999633479925776),(876,14905230450025941975058),(877,14351918195407746891782),(878,32439351566358),(879,14610172612439680614406),(880,3186967),(881,3186983),(882,8523489359),(884,3252501),(886,3350805),(887,3186987),(889,3252503),(890,1582161660512826952449269436645382),(891,3186971),(892,3219739),(896,3219749),(897,3252517),(899,111608014405739),(900,3219755),(901,3252519),(903,3219787),(904,23576488637372025779929104),(906,1080966177365491824),(907,112162871017627),(912,2619644842743326457872),(913,3285329),(914,1040494),(915,112161730027669),(918,139653681676399),(920,128657558904986),(921,873800593164091450),(923,3252549),(924,3318085),(926,846777347407716521),(927,1053958874459881566),(935,8523751531),(936,9408897943913377464482),(939,18611058115813976549962639217795399686),(940,3187055),(943,1053948976305422442),(945,2555860942180512953954578804637702),(946,116560447397972),(947,1058467972920918175),(948,1135013769598091388),(949,5704826902),(950,1085497268340744399),(951,873798394140835894),(952,954869784503271508),(953,8389304388),(954,9335119983613484146837),(955,369325957850538004),(956,5704704019),(957,7248125993),(958,117111478722713),(959,3959873577),(960,32988570394649),(961,34155142997353788143271942),(962,1135035763185918012),(964,118477608298068373015756806),(965,72845197051658138817970329),(966,11073986673),(967,828761848514101396),(968,959367887847751827),(969,8633995072433504403602),(970,30790016974889),(972,9298212968723794608196),(974,8043654203535315148893),(976,981884784526180375),(977,55012323583055625770647577),(979,70125667485961969869537416),(980,131951596920856),(982,17047478447),(983,1144051207972913278),(984,139654084813023),(986,151734819397650),(988,131957099831356),(990,102266796236894),(991,120410282221767),(992,1135020367473262716),(994,28412782378288932481982480),(996,1148556457673179260),(998,131957100281967),(1000,113261375897751),(1002,68723436609561),(1004,999919526350282923),(1006,981897980142665818),(1008,102265051635863),(1010,131953878605916),(1012,102266796671027),(1014,842268249215500451),(1016,1080980471016194107),(1028,79791760677940109869613080),(1094,999919522189000811),(1095,100067638714425),(1096,846776796510625849),(1097,1144050657008746559),(1098,959377234703327385),(1099,72543150109236712787132541),(1100,14462598659850004201478),(1101,193138595101796557928137883654),(1102,23576488700422420563116048),(1103,8892393622247377756318),(1105,140203504918735),(1106,139104127639708),(1108,1351788),(1109,188186834870868059434191552518),(1110,1751936541212688390),(1111,7584178214),(1112,1769956437951479824),(1113,1071985916615409820),(1114,76772988219053398620078136),(1115,279253966913945641),(1116,279253966913945625),(1117,122060489056403),(1118,986391685037809818),(1119,81919790981202),(1120,7584178246),(1121,2877989343313283702800),(1122,140754468577483),(1123,138552223965364),(1124,68726859587658),(1125,62129789820970),(1126,1071985917487964323),(1127,1342104578082299938),(1128,6107602994),(1129,5704851492),(1130,9372026945722454491244),(1131,745551),(1132,671823),(1133,8389353532),(1134,8523751486),(1135,8523571262),(1136,8855365003568129228912),(1137,118761551667395),(1138,118761551306910),(1139,8389361723),(1140,1139515171880214682),(1141,8523497551),(1142,1040446),(1143,8389533732),(1144,8523472958),(1145,1144036913717887150),(1146,118761551667401),(1147,139104396091548),(1148,8389533755),(1149,8523472928),(1150,1116992771199557683),(1152,8523751462),(1153,598054),(1154,8523751494),(1155,8523595855),(1156,8389533788),(1157,6174760986),(1158,62128715800608),(1159,901193),(1160,8523595831),(1161,1040439),(1162,8523726903),(1163,8523309111),(1164,6174760992),(1165,16040058974),(1166,70124486727690471777525896),(1167,50512935650458584662560384324313751572),(1168,10182985580287610781717),(1170,8389484636),(1171,6308905033),(1172,9187325324954648723604),(1173,8389492821),(1174,1747438439814627344),(1175,91882494631631095138156576),(1176,873787398823288983),(1177,8633932013241286017178),(1178,5503410231),(1179,140754468430005),(1180,14027415752),(1181,116560716284084),(1182,11476992165),(1183,8523702342),(1184,140204713058540),(1185,101167216762901),(1186,698225990808482368784529850389),(1187,34088887451673),(1188,7248453709),(1189,7181344845),(1190,6174711828),(1191,3959873561),(1192,16980082797),(1193,14295400517),(1194,68726658138172),(1195,30788003479572),(1196,1148557009375559868),(1197,8523571259),(1199,696370),(1200,1080992565509840944),(1201,8389484580),(1202,1139540452258021408),(1203,8523702366),(1204,1040491),(1205,14647097645578116849670),(1206,12818833502),(1207,139103993036956),(1208,7584178212),(1209,6107603024),(1210,6174711876),(1211,50583239802953),(1212,62129789829161),(1213,9150562458240799809673),(1214,51682549882905),(1215,6308929558),(1216,6308986905),(1217,6789217039383320502354),(1218,9999974485),(1219,614088385005442611331649274025),(1220,6308929609),(1221,7382425635),(1222,7382425641),(1223,8523751518),(1224,1941572),(1225,1080992565644222558),(1226,118761551200325),(1227,8389353501),(1228,959370086870974611),(1229,15905824860),(1230,9372026983113165594826),(1231,102266796236910),(1232,128654940971117),(1233,68727060791356),(1234,8389533764),(1235,1613932),(1236,1315081330715058213),(1237,1351748),(1238,745494),(1239,9371846778645333581906),(1240,6308978710),(1241,745545),(1243,5503524886),(1244,524941585881198023626862297138),(1245,1153060607526346933),(1246,6308978761),(1247,50583239548948),(1248,745522),(1249,5302050841),(1250,8523751515),(1251,6174670873),(1252,62128581582873),(1253,7600896327966262542399),(1254,129758144053359),(1255,1053958869560934422),(1256,8389378077),(1257,62129655382057),(1258,16322195863432651591688226),(1259,1368134),(1260,7583670308),(1261,7583998025),(1262,30789480030244),(1263,1139543212782231701),(1264,128656686538949),(1265,9445872513348911407290),(1266,9408956492909703970936),(1267,851282596235452572),(1268,38387564232372776417329158),(1269,77380661380308926557708457),(1270,265743168031834150),(1271,32439351566374),(1272,36572884032688045915504646),(1274,1144036913717919918),(1276,5503574048),(1277,122060489056415),(1278,51681744576537),(1279,6308831254),(1280,128657827389637),(1281,131957302050973),(1282,119860995194963),(1283,1080980467190964308),(1284,12684599404),(1285,1459228409057673285),(1286,1135007170179334207),(1287,8523726939),(1288,954846689523851287),(1289,8389492827),(1290,1058448727709048926),(1291,70729171056983362311127202),(1292,60755311598650549368701076),(1293,1153058407294771353),(1294,1040497),(1295,8389492813),(1297,119860995530845),(1298,8523571270),(1299,3468240117675648557078),(1300,499930348655099951),(1301,7248257069),(1302,1067481766225600674),(1304,139650191056955),(1305,132507057873052),(1306,122608164495519),(1307,117111478845593),(1308,1121499123700572329),(1309,9297978751853001113620),(1310,1139542662825083037),(1311,129207516225743),(1312,1071985917353828522),(1313,10773384958046126833704),(1314,7584178249),(1315,8389484612),(1317,62129655603274),(1318,9372026982006338191434),(1319,1144042956669296749),(1320,7600896327966262542488),(1321,8523595835),(1322,14966907074),(1323,122609439637699),(1324,28413151371725998324670515),(1325,1085498367852232860),(1326,8892402629444485013660),(1327,76473265913203121821540508),(1328,1144034160576274525),(1329,1053942376752324662),(1330,34156102358662106539286544),(1331,72846562344929316084162736),(1332,927837191622869129),(1333,70729023113665776215015450),(1334,1144046262451953776),(1335,1071985916682657955),(1336,8560293671679284551816),(1337,1117012562744901725),(1338,8781713157803979694253),(1339,279255616248537126),(1340,17047437407),(1341,98967321780281),(1342,127961291594075644193300841144209903845382),(1343,14631207007),(1344,32439351566377),(1345,50583239802957),(1346,5704925261),(1347,139104932995259),(1348,7181017129),(1349,1053958869560836180),(1350,279798025736104219476255440902),(1351,770065),(1352,14698406047),(1353,9408794353975390855252),(1354,1040443),(1355,6863008534118911115284),(1356,62129655324713),(1357,6107602964),(1359,1148540515224412334),(1360,14315236402833979179024),(1361,1144030867007455301),(1362,14026522716),(1363,1148554256837836952),(1364,6107455538),(1365,307042983687591149205452980240),(1366,117111478493331),(1367,6107603017),(1368,103366240927852),(1369,1751946989861617670),(1370,140754468823221),(1371,46734814511125),(1372,1769965786551910416),(1373,139653681127535),(1374,837769596450103320),(1375,7584202829),(1377,954863186761908283),(1378,32989308715039),(1379,1071986469458256035),(1380,8523579471),(1381,851282594758877330),(1382,851265545885409330),(1383,66524614721561),(1384,20604616150800907321958445277981671430),(1385,1144051203006152763),(1386,1144016572148334655),(1387,14124629597067599032680484508161671174),(1388,1135043461243666541),(1389,140200216264755),(1390,50033483571225),(1391,745542),(1392,139654084591700),(1393,131953475969135),(1394,1040463),(1395,7449755727),(1396,14315236411080517582864),(1398,6308454419),(1399,2213875028713569280026),(1400,6308405267),(1401,10256813081834014621720),(1402,279253966913945635),(1403,927837192025522216),(1404,14462675230390592077830),(1405,1270064574820999191),(1406,113261778682014),(1407,562984042241654809),(1409,8389091373),(1410,7859159740101682217107),(1411,8388976681),(1412,753681),(1413,7047502999208993161364),(1414,9298276008123998470268),(1415,98966449619093),(1416,130857723322443),(1417,6308864032),(1418,14698496159),(1419,45083668045847),(1420,62128715956301),(1421,45084674809879),(1422,9408897943914652590239),(1423,1135039056016539742),(1424,6308929606),(1425,34155142983842989261160454),(1426,6308798531),(1427,927843789497942074),(1428,277326981951238357482775871509),(1429,1193495685648056336),(1431,8191340774156578226328),(1432,8670969634168966987923),(1433,13624737989),(1434,14351972229807048187922),(1435,7382425647),(1436,986399931912011934),(1437,1117009818999619765),(1438,1080994218401947820),(1439,8389091357),(1440,1747465382480273424),(1441,13221372011),(1442,112162871140533),(1443,671751),(1444,7181099055),(1445,7584202769),(1446,62129789821008),(1447,901187),(1448,8523702334),(1449,8855504637147817132212),(1450,1751949734949642263),(1451,118478825850722435089956870),(1452,118478899786319166898831366),(1453,810733705035440277),(1454,423388948615307290),(1455,62126433959983),(1456,76473302905775407905489054),(1457,140201960308790),(1458,70125667436420724566597785),(1460,7859218306689590853778),(1461,6308986911),(1462,753695),(1464,1148521271623344298),(1465,130305551278274),(1466,1486237360290619461),(1467,8744810636617775857818),(1468,104466155413658),(1471,8080547696631610581147),(1472,1139540451855302688),(1473,139101912670389),(1474,25692736177638115870228496),(1475,140754468872379),(1476,959370087072440473),(1477,1121513417821560985),(1478,8389361709),(1479,12483739775),(1480,14698537114),(1481,51682751209497),(1482,8389304380),(1483,12214853691),(1484,210470662272369615354256818182),(1485,38386863075924849274781702),(1486,9298239990321558831172),(1487,1139543212849717450),(1488,8523571255),(1489,1747420847360221218),(1490,25692736024507482068238342),(1491,918837140670292132),(1492,1085497268340482223),(1493,62128581582880),(1494,1067465274222354596),(1495,5704753181),(1496,46733405388829),(1497,34088618950685),(1498,23576488731956965481529360),(1499,8389533781),(1500,51682549882911),(1501,901199),(1502,562999986905235482),(1503,8389304397),(1504,954876382378442836),(1505,1148557009375420629),(1508,69824693067801),(1509,6107357209),(1510,2292184655598139257930257312907270),(1511,8634076146024165359791),(1512,1058450378587496602),(1513,927851486079336520),(1514,34088618926117),(1515,1148521271623278762),(1516,30790016974895),(1517,68725584338964),(1518,851279295821291666),(1519,68725584339004),(1520,101553901346193908850819104),(1521,50583239802947),(1522,4169455104698815545369),(1523,6308929565),(1524,1139513522209980564),(1525,927837191354384408),(1526,878300893853974677),(1527,999919527021469868),(1528,14647097636781285597190),(1529,927841590474686518),(1530,59927544922157),(1531,614082641722252133067079876772),(1532,5503410211),(1533,74961259975859206752632996),(1534,140204713058491),(1535,1117005968963780728),(1536,9371765728147973849170),(1537,62129789821002),(1538,1139515171880214698),(1539,8560262142083779338376),(1540,118761551470745),(1541,139101912670395),(1542,574459190847246546381307134088),(1543,101553901341682612642054176),(1544,120410080764051),(1545,68727060914261),(1546,14462751801482010001480),(1548,68726725238861),(1549,1024077),(1550,1787944446839660562),(1552,9334561469085136699448),(1553,77077064627628292944658578),(1554,139100771754093),(1555,65893504672012992762839186),(1557,1144046255204180077),(1558,129207516225731),(1559,103366442524780),(1560,62129655504975),(1561,8389492795),(1562,1040431),(1563,69824491544601),(1564,5503377443),(1565,817074582141520725567565578306),(1566,68723235201056),(1567,8389304349),(1568,51682549948447),(1569,8523571273),(1570,68723637944349),(1571,16980082756),(1572,954863184949764150),(1573,6308831251),(1574,14315182367884989136912),(1575,94569275646117),(1576,101167217344573),(1577,101167217483883),(1578,8523595807),(1579,1040415),(1580,11216124833512066236456),(1581,7315496992),(1582,7382491183),(1583,8523726895),(1584,139650460450910),(1585,7248076835),(1586,140754468872373),(1587,846777897163497635),(1588,508937547909816352),(1589,100065759666233),(1591,1139539911093215405),(1592,72846340844380046826700936),(1593,1058467972921122988),(1596,9335137971623916118169),(1598,1135035762380177468),(1599,72544109294885952004866184),(1602,12684599387),(1603,22971214066320769101824016),(1604,1144027566728003710),(1606,7010587006258986164374),(1607,14351828114618972332050),(1608,140204713058485),(1609,70125519893996081396629640),(1610,544997681480040489),(1611,7181033510),(1612,7181033513),(1614,8892402629446632571036),(1618,999919526887252140),(1619,120410080796831),(1621,139104060276923),(1622,138551887888455),(1623,1144030862041391172),(1626,1144024264971370578),(1627,131954818023495),(1629,139654889177183),(1630,1121499673456353443),(1632,116560715472954),(1634,7822293274650800529501),(1636,62129588068393),(1638,9408623197396797784227),(1640,138554573144132),(1642,1144024268730073214),(1645,39549320105166630940858935885182746805),(1647,62129655603241),(1650,1144046262451945540),(1651,71938096822548198619160739),(1652,138554573144173),(1653,116560715268146),(1654,1135023667752443976),(1655,139654621692024),(1656,102265185853589),(1658,1080992565912174650),(1659,76171182000725206135717956),(1660,139651399532654),(1661,138554170048580),(1663,846776247090618516),(1665,1135035757481656431),(1668,1144046262452551806),(1670,8634076146023091626146),(1672,824258248618221716),(1675,837753097467387927),(1676,824258248953856148),(1677,138552693194835),(1679,8191340768108928786603),(1680,117111143178397),(1684,954863182198333499),(1686,1117024664687673412),(1687,117111143178387),(1688,131957099847791),(1689,128655343722588),(1690,8389484603),(1691,92369178271801),(1692,1080963973643755579),(1693,8080597253820570157202),(1696,1135017065582411858),(1699,1053942376751988790),(1701,128655343738974),(1705,122608030015637),(1706,120410080755861),(1708,8781713157804248031390),(1709,9371873833233950163038),(1710,17047175348),(1711,815246651719704686),(1712,837769594772381754),(1713,74960116246193741512245396),(1714,138554573144261),(1716,131957099847774),(1718,846777897163530409),(1719,954873078474244178),(1725,986407079945781434),(1726,779216205366214819),(1728,900819987341131830),(1729,4899397673),(1732,986400480124199067),(1734,846777347407683748),(1735,118761551274137),(1736,139652204838995),(1737,139654620708959),(1739,1135023666812919866),(1740,103366241058837),(1741,1135035763185762372),(1742,128654941085790),(1749,314460346836072349175294066694),(1751,1144016572148678782),(1752,113811936993429),(1753,1053962722549907605),(1754,100067639099502),(1757,9298239983723683659844),(1760,7),(1762,8670956115124821655739),(1764,8523210793),(1765,1024029),(1766,314474552415573219854302445574),(1767,101553901332675413387313184),(1768,6174646297),(1772,8670956115124821647541),(1773,14315177848892333588552),(1774,139104060276917),(1775,4161208337),(1780,21460610243669237623406608),(1782,8892393610151810646217),(1783,8892389109851255054537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464319 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ba19cc7071aa9 0x192c416422f968a 0x4f46964707827a 0x221a3a5c3b10c96) (w 0x11b44434755934a 0x1f9c275837d07e2 0xce4325887b13ca 0x21ec44085ab0996)) (q (w 0x4f6383813d0c96 0xce66ee86b10bbd 0x3da09ec74b0279 0x18d434e40f781ae) (w 0xb8400e43f197d6 0x302c62347078326 0x48c5b483b108b6 0x334400488bb09f6))) (q (q (w 0x22ec0048b690762 0x116e09e84fb0246 0x13e469784570f25 0x8842c8474b811a) (w 0x20022c8c5e70222 0xec1e6859101ee 0x1bfc38286ef0d96 0x1d2c2b3819b0372)) (q (w 0xdf40f58b390c82 0x105c11e832917f6 0x2cf412d82630156 0x13e40948c6b0b52) (w 0xd1c04684cb0c9e 0x225418683e909f6 0x192c09e845b0012 0xc74525801a81ef)))) (q (q (q (w 0x1f640d7431d994a 0xc7400881df037a 0x1c9c21387bf0b02 0x34bc67488950c96) (w 0x114c20b84cb0012 0x77e27d812909f2 0x35f218ec7d917ad 0x99c2c082018402)) (q (w 0x8a40df8479174e 0xc7459c87930876 0x4a40ef805f0686 0x13e427d8d2f08a6) (w 0x4f422d8009112a 0x3de07b85db0c96 0x3dc1d889910119 0x80415541df88b6))) (q (q (w 0x8a40df8267174e 0x2d146868bef063a 0x77c2ed8009078e 0x3de22d813d01ee) (w 0x77e0558707107d 0x225440184cb0c9e 0x3dc22d864b0012 0x193c0ef86b08403)) (q (w 0x192c3be8bef1006 0xec43aa8009078e 0x192c07b88810402 0x2cba07bc45b027a) (w 0x1c409641df946e 0x22100c05d0856 0xd0e09e82ab83be 0x31fc38a86b50b1d))))) (q (q (q (q (w 0x193c18381e919ea 0x1e402d812d002a 0x101420189e106a2 0x131c27c8bcf00b2) (w 0xec409e864b09f6 0x241a180f71b66 0x1646b2834280b3 0xd0e2c5864080b3)) (q (w 0x17e437f87e30db5 0x9040dc8dc11496 0x67e2c98275033e 0x33345fd82011705) (w 0x6c410c819f03d6 0x18bc1a185670b26 0x193c6358a970c82 0x2f3c0ac80ab082e))) (q (q (w 0x71426584f91a5e 0x3dc09e864b09f6 0x67e0048059112a 0x81c30986af0d41) (w 0x67c07b813d038a 0x36cc19c413d8c96 0x1641e38d65033f 0x4f6004813d01ee)) (q (w 0x2254100c94f1005 0x213c41f864b0012 0x192c09e80f700b2 0x67c3aa42078c9e) (w 0x220410383b1078e 0x192c07b8059027a 0x1a4414140598012 0x1fd4383881e81ef)))) (q (q (q (w 0x213c100883e827b 0x2ac327813c833f 0x34844528ddc8403 0x3dc6aa842f0402) (w 0x2426184cb09c2 0x62444e40f780b2 0x12ac1d284d307c2 0x2fac4be89fd003a)) (q (w 0x130c26584e10156 0x741748bea803b 0x1a7400487510efa 0x11402c840d07e6) (w 0xfcc4f28a9f001e 0x148c02c864b081a 0x4f20c4c5470a8a 0x2ac00484c309c2))) (q (q (w 0xc1209ec64f0996 0x1f02100c073044e 0x192c2c08201112e 0x151c2a280590012) (w 0x10bc229869900c2 0x34bc2658d55086e 0x2409e877d1a42 0x3de0c480f700b2)) (q (w 0x6262a3854515f9 0x2d02103c88f1059 0x3dc155417782ee 0x1dc206812c844f) (w 0x4a41f88bfe860b 0xb9466d43398c96 0x103c0e48205175a 0x2c1f38ccd035e)))))) (q (q (q (q (q (w 0x71403881bf0456 0x18405583050672 0x1df46908d2f0996 0x13ec2178453044e) (w 0x244518c2d09f2 0x19ea07bc0f700b2 0x26446ac42278d22 0x15140c4861100e6)) (q (w 0xec400483c30a8e 0x4b2172c05901ee 0x311a182c06104b2 0xec402c8305029e) (w 0x13ec07b8009078e 0xe1427d827705ca 0xb941e383c300b2 0x168213bc00901ee))) (q (q (w 0x4411886111322 0xf0c1d880591b76 0x8c613b800901ee 0x36d2182c991158d) (w 0x18401f83050bca 0xec427081d70752 0x13ea1a1c00b078e 0xc1c10943519b12)) (q (w 0x5dc40b41bb8376 0x207c0e987c30fe6 0xae01587e91042 0xac0dd8405098d) (w 0x17942b881c9105e 0x2c0ac83b1060a 0xd0a015c3c706a2 0x1c43278b1d05ca)))) (q (q (q (w 0x2407b83c30462 0x324015417780b2 0xd4402d869f02ee 0x8c458e80710c9e) (w 0xf0c1d8805904ee 0x2407b82e5078e 0x1641728a3f0c96 0x20ac5f287f48057)) (q (w 0x15942d4867f0662 0x193c41683b1111e 0x3dc004864b155a 0xaa0bbc02b0a46) (w 0x20ba0ddc009155a 0x6ec20885650b7a 0x151c007840d02ee 0xec402c85450056))) (q (q (w 0x301a0bbc64f01ee 0x49c27d41bb807e 0xac1e38991024f 0xec4004817700b2) (w 0x1a4455a402b81ee 0x2eb41008bf682ef 0x193c2f1826504c6 0x192c30880731ab2)) (q (w 0xac0bb85470a8a 0x2407b83c3078e 0x1640bb8cf700b2 0x2407b83c30762) (w 0x8062a385450056 0x2ab40cb81571149 0x2fc0048ddd1706 0x994131899882af))))) (q (q (q (q (w 0x4840308a750463 0x2ab407480a909ee 0x2fc00786110c9e 0x1642a285470402) (w 0xac00480f7078e 0xafc0de830881d3 0x31c32782c30403 0x2e0c3be88a50066)) (q (w 0x9de004864b1bba 0x178c13180a709f5 0x103430880731ab2 0xf1c13b8a3f00ee) (w 0xb9602c80090786 0x333426082050751 0x22cc15e82c3035e 0x2c02d822b037e))) (q (q (w 0x2e7458e807106a2 0xf1c13b8a3f0762 0xb9402c80090786 0xc1607b802b01d2) (w 0x9dc51f83b11739 0x2402c83c3078e 0x3dc01580e905ca 0xd441158d5e84ef)) (q (w 0xc142f2827700e2 0xac1e383c300b2 0x8ae00480f701d2 0x55e00a876702ad) (w 0x55c09382310bc5 0xac115805901d2 0xae00480f7078e 0x2f740a682850c61)))) (q (q (q (w 0x130c5b484cb09c2 0x1660158bc30012 0x20a43e3846d105d 0xbec01f81e281d3) (w 0x151402c8afc81ef 0xdf407440598a8e 0x3a60158bc309d6 0x291c6a3866714d5)) (q (w 0x1fa44178d330aca 0xec45e180e90c9e 0x164398810f0056 0x2f0c02c83b10f32) (w 0x1662a385450056 0x28ec074ca8f08d9 0x200a093cc6b0c82 0x193c093883f0e0e))) (q (q (w 0x2a5a093c0ab06fa 0x31ac3208a3b1a6a 0x49c0a6c64f033e 0x148c0158bc309d6) (w 0x2ac00488950c96 0x72093c0590996 0x148c3278bf305d2 0x22545f5864b13ca)) (q (w 0x1142a285470012 0x15140938a9f0022 0x29a00ec0590a8e 0x1df43278acb0402) (w 0x8bc6d9864b0e62 0x241e383c300e6 0x7402c85450a8e 0x2f0c00e83b10f32))))))) (q (q (q (q (q (q (w 0x762a385450056 0xdf419588c70875 0xac5e1812b1822 0x2ac0a64059802e) (w 0x13140158bc30996 0x1643258009003a 0x151400e8547001e 0x190a093c01d1a5e)) (q (w 0x18346bd83ff0806 0x18415080591402 0x49c1e387310242 0x151c00e800f0012) (w 0x299a02cc02b0a8a 0x48403082a10462 0xf1c3988c111af6 0x18340938a0100b2))) (q (q (w 0x15142a3801d001e 0xaac00ec0090056 0x49e2708b6480b3 0xec40158bc319f5) (w 0x22ec075405980b2 0x34ec5a240eb8c9e 0x1f6418e82a319ce 0x2ffc31a8bf282af)) (q (w 0x1efc207419f97d6 0x55c5a28041092e 0xac325819f063a 0x24697877d09f2) (w 0x13ec09484cb0156 0xdf40cf41e38c9e 0x243be864b03c6 0x13ec09484cb0156)))) (q (q (q (w 0xadc389419f8c9e 0x164c2fd822112c6 0x16a451d8641111a 0xa9413381eb05ba) (w 0x8a4020823d1ada 0x1845a2819b037e 0x109c23c8075081e 0x2f0c0cf8495054e)) (q (w 0x105c325802b0092 0x3484697877d09f2 0xc3426580ab0012 0x53400e864f00b2) (w 0x1df4325802b1786 0x16426580ab0012 0x182c19c814c833f 0x132c055819f0c1a))) (q (q (w 0x13ec325802b1786 0x164004877d003a 0x104c10287ec829b 0xb0c15e8bfb0982) (w 0x2fbc3278b45037e 0x12541e380491a1a 0x5344f084790056 0x164004801d09f2)) (q (w 0x54606419f8c96 0x18409681c1054a 0xe1c0de80a6825b 0x1ec03c812d0242) (w 0x1e4456540a793c2 0x193c0538309057e 0x241e3802b0c96 0x10146d989e100f2))))) (q (q (q (q (w 0x5340cf8db3098e 0x12427c84fb0efa 0x7432580090056 0x484582401d80b2) (w 0x741f9862a80b3 0x2409e83c30a8a 0x184150863c814f 0x16a41b8412d9466)) (q (w 0x65c02c8073113e 0xd4c09e83c30a8e 0x1a440968bc3014e 0x246f7864b0092) (w 0x75c015801d0c0a 0x37bc3028691025a 0x243258049003a 0x299a02cc1890056))) (q (q (w 0x29e51980610542 0xc2415f8a091619 0xffc31d89eb0b52 0x4b40638d21098e) (w 0x2f0c3be86910c9e 0xac0248def0c0a 0x103402c864b0012 0xa441cc412d803a)) (q (w 0x15942d4866714ce 0x12142078c070762 0xbbc4c081930abe 0x41a09ec01114d2) (w 0x2fac06284e111ca 0x445348a55027a 0x279454f87d10f82 0x18145e18059025a)))) (q (q (q (w 0x240158049003a 0x151c2a285230c96 0x103403b81c500b3 0x264444f4107803a) (w 0x131c053812100e6 0xec403b8cf11bde 0x746168605081a 0x41c015805909f6)) (q (w 0xe0401540a78012 0x272a083c01d00b2 0xf2457e41218c9e 0x29c02c802b0c0a) (w 0x2be2096c01d1146 0x146412588b106be 0x8dc6198b3f15fe 0x4f40c98107164e))) (q (q (w 0x114012804905de 0x2ffc01a8bc30f82 0x2cc40088c2d0c96 0x24096877d17d6) (w 0x18141e480a71146 0x2600e80590056 0x7633d8b530ced 0x318c49680db1159)) (q (w 0xf844bf8299151a 0x2afc5a7856f17ce 0x1f344d089610ae2 0x2a3c41288290f2e) (w 0x148c02cc82b0057 0xa6433a40a78012 0x25e43128c630e76 0x1ad42f388af1416)))))) (q (q (q (q (q (w 0x219443385ab12e2 0x4b646c8a64820f 0xd1c113413d81ca 0xdf4236813d029b) (w 0x20ca09ec0a709d6 0x734525412d825a 0xad415980070e86 0x4b65a3812d0c92)) (q (w 0x1ad41db813d0c9e 0x2a3c275894b0b56 0x148c083897f093a 0x193c3f8413d8012) (w 0x220c0a68189909a 0x29c083813d0446 0x6d42b340a78012 0x11c39085c1027b))) (q (q (w 0x5361ef80df01ba 0x2f9c46c8a850102 0x25fc5a380a710f2 0x9a4083849d1642) (w 0x29e0048523151e 0x191c171862d1769 0x2449d41978956 0x219417c886a833f)) (q (w 0x17e40cb8b62836b 0x15bc2ba892707a6 0x1f5c432885507b6 0x262467641c590d2) (w 0x2ff429181c50c66 0x67a0e2c009014e 0x21aa0cfc1c50c9e 0x7163eb886508da)))) (q (q (q (w 0x29c64881cd89d6 0x75e1be819f0012 0x127439f82231a81 0x29c648852303c7) (w 0x75e0eb819f0012 0x191c18f8b551541 0x19ac6b785890b76 0x27fc1ed856f13a2)) (q (w 0x211c42a886b066e 0x75c0f187d710ca 0x148c053819f1922 0x22b20cfc4eb0012) (w 0x16dc09e41d787be 0x37c44c87211162 0x252c07283e101ba 0x4f6134887d17ce))) (q (q (w 0x2f9c5df8b8d034d 0x2a3c09e80e90c2e 0x9a4590897f168e 0x13ac1be81c5093a) (w 0x67c1f486190a46 0x3a600480a717fa 0x20844f8864f103d 0xf7c1f0849d168e)) (q (w 0x32444128a8f1642 0x148c05380e90196 0x87c29a40a78012 0x1bdc32384ab094a) (w 0xad415981d6827b 0x24b409e864909ae 0x274461985bb0b72 0x2194423886b066e))))) (q (q (q (q (w 0x24b209ec7d70f4a 0x2f9c5b686db067a 0x2554226819f8a2a 0x9a43e485150ee6) (w 0x21f20d3c3e1005a 0x2a3c0d3884b0416 0x13ac053813d1642 0x192c00480e90a46)) (q (w 0x3a63f8884c814f 0x135c2f884a913e1 0x37406f87210ade 0xab453b82d303b2) (w 0x1f5c41b8d2905c6 0x211c327813d8f4a 0x9a429181a790ce 0x29c20680090196))) (q (q (w 0x1c84157895e83af 0x135c26c80dd01be 0x2c820f1ccc11066 0x5dc40f42018a46) (w 0x78c1f083df13e2 0x29c20680cb151e 0xb4004852304d2 0x5de0eb864f0402)) (q (w 0xf841ef89f1103d 0x29c2a0817683af 0x219c09e884682ef 0x2c8c0cf85c48403) (w 0x1dcc5b68559089a 0x21344288d9717ce 0x8166248840833f 0x2a3c0cf820b93e2)))) (q (q (q (w 0x2c8401683e107be 0x67e134864f0402 0x29dc0d18aed02b5 0x311412283190636) (w 0xcdc69482e3055a 0x89e4358847106e 0x1564361844d0ca5 0xf841ed877316da)) (q (w 0x1f3c4288d971642 0x2a3c10542298f3e 0x2c8401683e107be 0x89c30c82690452) (w 0x32c327820b8b0e 0x2429180a7081a 0x1ae43ae422989d6 0x5dc114819e8457))) (q (q (w 0x148c053840d0196 0x5344bf40a78012 0x5de590849d11b2 0x15c20cfc0290de9) (w 0x1274542814d0be6 0xf841ef80df113a 0x945f3814d81ba 0x114291897f1642)) (q (w 0x3c00880091782 0x8a654f85470a8a 0x6c117cc9115f9 0x2a7c0078bf30452) (w 0x193c2a285470022 0x4fc0a64229814e 0x25344bf8b210ab6 0xec4552840e827f)))))))) (q (q (q (q (q (q (q (w 0x12744c484b917a6 0xbc09f801b0092 0x3c01a8045004a 0x1a740048bc10022) (w 0x148c11487c1198a 0x4454f800f0012 0x192c2a38545014e 0x22c412789d8806b)) (q (w 0xe4a024c84d150a 0x377c54688b10666 0x144c05984ba814f 0xc5a09fc6d50dd6) (w 0x5361998393047e 0x5344a7813f1259 0x1bf408c8049055a 0x377c36a88990db6))) (q (q (w 0x12741718b471762 0x29a024c52d0a62 0x127454280a79762 0x183435286a08233) (w 0xf840cb87c48453 0x1034083423187be 0x2401a837d0452 0x69e13481a68453)) (q (w 0x2411bcc911049 0x8a40048869034e 0x9162298c92834f 0xf9c42a803f09f2) (w 0xf5401c839b0622 0xb8c3bf894f13e2 0x193c41b8ac31a52 0x14c436f86c900f6)))) (q (q (q (w 0x14b43eb82690f4a 0x211c01a800b034e 0xe600488690452 0x1b44324821f1bd1) (w 0x179c4608b4f099e 0x87e5a789f0834f 0xe4114c6a50709 0xa444b04039806a)) (q (w 0x20ac45781c9051e 0xc741a387d91052 0x92e206837d006a 0x93e4b8824f0371) (w 0x1c1440f8cc91316 0x12745a38b4b00d2 0x23644158531111e 0x20a43278267893a))) (q (q (w 0x17941438c0500b2 0x103400482690496 0x2f3202cc03906fa 0xd1c18e424b891a) (w 0x16601a8059105a 0x107c2b2894b0259 0x127426c864f0462 0x2d2c46083df115e)) (q (w 0x52c0ee412d8bce 0xa7c2d58c6312f2 0x1c143868743034e 0x4b429880690d86) (w 0x9a42f388af1696 0x32c27588d9168e 0xe424e800900b2 0x2f9c0bb8080825b))))) (q (q (q (q (w 0x1f7c24e8b4704d2 0x4661ae81188103 0x226432784091076 0x212c54280810a62) (w 0x9a446c812d0fbe 0x127402c80cb168e 0x1640c480090072 0x75c0f140818012)) (q (w 0x12745a38a8f09ae 0x33ac08c881e825b 0x1fa424e8b471132 0x1f1c2968531111e) (w 0x29c44c4119825a 0xfc48e8280814f 0x6c4078880b05fa 0x157c3fb84850c2a))) (q (q (w 0x4b60c580d501b6 0xec44058485130d 0x17042b2877b0c52 0x4b444c8a8d1162) (w 0xf844f88d81150a 0x2f9c0f183d107be 0x2d1c00584d909ae 0x32c01a864f093a)) (q (w 0x4b613480090072 0x1c840bbc3b70845 0x1de40c4c2af17e2 0x12744198a8519d6) (w 0x27c40018048834f 0xafa024c52d06ba 0x102c27380ff0206 0x10bc1f38b83048a)))) (q (q (q (w 0x13e42298355086e 0x276c41a80ff8012 0x1b7c3a181a70092 0x4b4298852d0d86) (w 0x46424e8b4700f6 0x32c040864f0b0e 0xe402c80350016 0x20627582690012)) (q (w 0x18a4171835d1841 0x2145a587cb0f9e 0x32c3278081010e 0x135a040c00900b2) (w 0xab44f680490462 0x1f8c426883d05c6 0x13ac5a3864f0102 0x164065849d04d2))) (q (q (w 0xd411480390012 0x15d40bb889c8073 0x14c424e84d501ba 0x20634b820c80b3) (w 0x15d2042c5311771 0x732043c4db059a 0xe41be840d0012 0x21f44d188788207)) (q (w 0x25ac36f41198c2e 0x2d1c17180850106 0x20e5a7849d11b2 0x20c0728c131079) (w 0xca419882690232 0x1a8432785e5050e 0x1034004837d0d5e 0x20e0818039006a)))))) (q (q (q (q (q (w 0x24b4096c2511455 0xbf450c4177975e 0x24b44028a891036 0x15840c281910326) (w 0xeec0558c7d0926 0x1fac24e84b9129a 0x55c40d41859296 0x61455c84f91512)) (q (w 0x1b6c3a68177105e 0x2144a586c31132 0x103413487eb1082 0x3ac32786191176) (w 0xdf401a860d00ee 0x88c24e88d91b82 0x1d340c88dce82af 0x2db45c686c3042a))) (q (q (w 0x185c43e83bb077a 0x23640ab87df1b36 0x127413480091b82 0x40c041840d0c32) (w 0xf0441240838072 0x23bc33581b10662 0x1dc01a88670b7a 0x24041803910d6)) (q (w 0x55e17185528207 0x20dc69483370416 0x211c081864f0d2e 0x2401c84eb10d6) (w 0x2edc07441038106 0x2401c864f041a 0x87a0e6c1030106 0x210429685310ec6)))) (q (q (q (w 0x75e3f587b710a2 0x1665f8805907b9 0x1b7c17180af0e86 0x1f3c41987570d86) (w 0x14c429688e7171a 0x14544a6849d168e 0x1dcc1db83bd0776 0x161c10581d703c7)) (q (w 0x73430c864f0102 0x9a434084eb0206 0x20e04180090072 0x221a081cafb0299) (w 0x32c434840d064e 0xe600480390106 0x114c122897b0815 0x192c01c408386aa))) (q (q (w 0x5362f58b4c8073 0xa601680290ed5 0xb6425835d1075 0x16ac5a687830c49) (w 0x17b45738898839b 0x12745d881cd1162 0x25c45ea894b1bbe 0x28a457380a6839b)) (q (w 0x29e156835d093a 0x41a0ebc52d1641 0x18c568420b8c32 0x25c44a581cd17aa) (w 0xaa031cbb1061a 0x16ac312829504ce 0x82c00485e70c32 0x1124546402b8012))))) (q (q (q (q (w 0x7365a586250c46 0x2be4106c701049d 0x26344c581db00c6 0x2fcc5a5823105c6) (w 0x179c46088af11b2 0x199401c803513f6 0x83444c4063893a 0x33244c581db0462)) (q (w 0x22bc460849d010a 0x2752106c5e71696 0x25e43128c630532 0x83420f85670222) (w 0x83630c85e7115e 0xb8c448841f1151 0xd1c0318461041a 0xa40048619020e))) (q (q (w 0xac30c8009020e 0xa642d886248057 0x19c296813c80c7 0x211c41b85e7043e) (w 0x25c2033c7d70f4a 0x226438085ab0296 0x2364457808503b6 0x41e2f38b4b093a)) (q (w 0xacc35c87411875 0x41c4198649056a 0xa42f38b4f11b2 0x13ac0158067093a) (w 0x2a140c4402b8012 0x1f7c3d586490ef2 0x226436f870f093a 0x1eac27585f300cf)))) (q (q (q (w 0x219424e80850fbe 0x1eac033413d8012 0x2cdc24e80850fbe 0x2443284eb027a) (w 0x4f61f081d680cf 0xac432883b00ce 0x8dc433402b8012 0x1c8404340678012)) (q (w 0x1f8c4af82b1055e 0x2d245fe849d010a 0x20f2043c02b00ce 0x21e015808717fa) (w 0x240748c910111 0x19e015808700ce 0x19c43c8c911051 0x145c0e6402b8056))) (q (q (w 0x6c45f480ab129a 0x179c3d985ab0ace 0x214416800910d2 0x32c0048869093a) (w 0x20fc43d84610012 0xac00480cb0b6a 0x2202033c0350072 0xac065806717fa)) (q (w 0x95c11c402b8012 0xae327802a80cf 0x21e60981071081 0xcf45df81110429) (w 0x21f408c8b6d067e 0x127446c80870c2e 0x1864674820b0052 0x164a043c0090056))))))) (q (q (q (q (q (q (w 0x2dd404288c916ae 0x24b40cd8743094a 0x22ec21888b100a6 0x24942b2833d0a32) (w 0x1f5c27581b50b66 0x24432886b0f4a 0x374059408988c2 0x1bac5f882d31172)) (q (w 0x2e341db86c10da6 0x2ec4074c49d150a 0x2a4c0a48088820f 0x13ac0e281b5124a) (w 0x20dc004886b10ca 0x1f02044c009006a 0x46601c803513f6 0x13e411e81230ab9))) (q (q (w 0x3ac0c28ab909f6 0x1e43a2887d0fd6 0x1b6c0bb882f0232 0x2144a58b491132) (w 0xd43f5887d027a 0x162075c029093a 0x85436f870f015e 0x12ec042836515f2)) (q (w 0x2e3424e8a850fbe 0xb8c3b983b70a2a 0x2e341dd8b29020e 0x12ec11187df150a) (w 0x127446c85150ee6 0x13ac01480eb05c6 0x2104111883a80b3 0xac043808900b2)))) (q (q (q (w 0x193c004802b0102 0x145456c866880b3 0xac443800910d2 0x6a40f4402b80b2) (w 0x31cc3498c6e80b3 0x20601a802b0506 0x245e08bb70f81 0x31ca043c6050036)) (q (w 0x4404385dd045a 0xac2b980390026 0x228c04080351176 0x9407440878056) (w 0x3c0088013008a 0xd6c5d8849d0976 0x24549877305c6 0x44662837f0f82))) (q (q (w 0x1f045f9800f0026 0xdfc00480810072 0x347c2d34081810e 0x21c34d8081086a) (w 0x1ac327802b006a 0x29a035c02b0072 0x76c06e821f027e 0x27b4169813d010a)) (q (w 0x1141718bb1129e 0xab424e801b004a 0x2c9c5e0800f0022 0x2152040c9cb17e6) (w 0x26e41d380830766 0x804390852d09a2 0xf5416981db01ba 0xb8c1ae82ad14ee))))) (q (q (q (q (w 0x105c3eb8847106e 0x1b7c38781a68107 0x21e1ae83651132 0x276c42280ff1041) (w 0x2262a0800b109a 0x76c2b680491641 0x4f40438a77043e 0xd746ef404985c6)) (q (w 0x161c17180890092 0x1d9c0cd80830052 0xf9c01c808102b2 0x150427c800b086e) (w 0x24035802b006a 0x3fc40f404989d6 0x12441e89db106a 0x5643b3819b0106))) (q (q (w 0x2c21b83e70102 0x1ac004803909f2 0x193c01580350a82 0x2e01a802b147e) (w 0xb8c25d81070ee5 0x1f3c4288d971066 0x55a024c49d0f3e 0x211c41b8d29066e)) (q (w 0x78a040c86b044e 0x22c40bb8be71346 0x1241b288990db6 0x25d41de8b8d027a) (w 0x365c4198b2702b2 0x1263cf87cf10a2 0x37437c810315ad 0xb4c0ed81d91132)))) (q (q (q (w 0xd744f68ddf1762 0xa409e8085055a 0x812014c49d040a 0x204024802905c6) (w 0x1262f98b368053 0x161c01c84eb0051 0x24005806b0056 0xac01a8a3f0c9e)) (q (w 0x192c004806b0196 0x3c008875e8013 0x4c470400b8026 0xae17088028053) (w 0x18201aca7912f9 0xafc5d380c704c6 0x136c04287208073 0x1ae32382b1055e))) (q (q (w 0x20604b81451155 0x2b7c2ac83b10a99 0x784109408392ea 0x140c43a4087837a) (w 0x149404140899446 0x12ea053c5030107 0x153a044c49d0112 0x284a057c54b0012)) (q (w 0x10b42cf40cb8b7a 0x3a60bf80ae81bb 0x1332075c9430979 0x140c43540ff878e) (w 0x321a081ca2310ea 0x1894631824703da 0x14240c741078ace 0x4fe07188768233)))))) (q (q (q (q (q (w 0x6520a5c5bf1899 0x29da0a9c15302e2 0x127450241579462 0x5de1b4883882e3) (w 0x5fe43a85b310dd 0xb5a0c2ca4f1115 0x21020c4ca771a2e 0x28c46b0418f94c6)) (q (w 0x240b8419595aa 0x1e8c40341a79b22 0xd20d4c1951086 0x6a201ac877094e) (w 0x6a64218853055a 0x149442180091071 0x11ac21041b58a5e 0x2545de8b5d038b))) (q (q (w 0x25c32441cd8006 0x113c36086eb0166 0x19a425c8251028a 0x1fba0ebc49f17be) (w 0x20e20f1c7db0012 0x17e42c541e98c9e 0x2c425d41ed8836 0x21b428a888a8403)) (q (w 0x82e4618574840b 0x18e43c58059042d 0x43403c8077180e 0x138c01f8a1b0606) (w 0x2c14b879c80b3 0x17dc4c085e50052 0x153c29787250bde 0xb6c39982f717d6)))) (q (q (q (w 0x3c476835b06c6 0x1f44009801103de 0x4dc278410d8d02 0x226437c8021094e) (w 0x94564855b02be 0x3c0088013008a 0x283c46f827b0a52 0x29f2106cc890fba)) (q (w 0xf7c32484210136 0x9ec0b488990e1e 0x23ac46f802115be 0x94507820d0a0a) (w 0x3c0088013008a 0x3224294830d0b0e 0x3222106c7dd094e 0x19345f9864b1226))) (q (q (w 0x1dbc0868afc8427 0x4c008800f1222 0x1f72086c7c10a5e 0x1d142498c731366) (w 0x1b6c589855f18de 0x2b942f781930016 0xbec0578beb12d2 0xd6c1b6836b05b6)) (q (w 0x7bc48886890ede 0x3c02280250fa2 0x1c9408680130022 0x436340852f1ab6) (w 0x29f426b83a30841 0x2ba210fc4a70a72 0x19b433585110a1e 0x322400487dd008a))))) (q (q (q (q (w 0x3c0088013021a 0x13cc22286688447 0xcac496810f0a1e 0x88c198833d067e) (w 0x11401288d70db6 0x129c0088013001e 0x43464480090fba 0x16c1a28a168447)) (q (w 0x3c57e8933025e 0xd9c11142278022 0x32241ad869d06ca 0x4346448121021a) (w 0x89c019808c8447 0x2bf40098011001e 0x3c11187690242 0x322400480130022))) (q (q (w 0x25aa019c35b021a 0x1b4c37b8945073e 0x1a74128844f125a 0x30fc47386690cda) (w 0x1140128bdb0972 0x127c0098011001e 0x43464480090fba 0x51402282108243)) (q (w 0x75416842238976 0x1be435c889917e2 0x251404a81670df6 0x12e41da844109e6) (w 0x64c5f541d5893e 0x2bf41cb822799fe 0x8a619880330492 0x94111853703a9)))) (q (q (q (w 0x4c008800f008a 0x12ec0a281210066 0x127c1098bff05c6 0x43464480090fba) (w 0x127c25d80ab0452 0x43464480090fba 0xc341098bff05c6 0x2bf41a3822683ab)) (q (w 0x1da401981d5072a 0x44009800f0242 0x1f7424f84bb0156 0xb8c0868c890012) (w 0x1cca090c21317fe 0x1f7424f8121126a 0x3c0868c890012 0x3c00f80110026))) (q (q (w 0x43464480130022 0x2446887dc8243 0x3e20eac10d1912 0x2cc01d818702c6) (w 0x1bec37586c5022e 0xeec5f886bb115a 0x13c42778139073e 0xac415784bb0972)) (q (w 0x3c012830d03aa 0x127c0f580130022 0x43464480090fba 0x84c5ff82e30242) (w 0x1ccc15681d48243 0x4c00780110242 0x4c008800f003e 0x1f74281810d1912))))))))) (q (q (q (q (q (q (q (q (w 0x4860868c890012 0x58e086822f1911 0x36345b08b7714a1 0xd346ee812f00da) (w 0x2402f805b0382 0x43464481210ee2 0x61e008800f0026 0xe546318335190d)) (q (w 0x2fcc0c98bd514ee 0x83c6c68beb05ba 0x10f40d8873300da 0x280c2ef89711846) (w 0x16a45b0800b145a 0x11401781ef0cfe 0x1dc4019800903d6 0x6c0868c890242))) (q (q (w 0xaa4008800f0026 0x6e0b18afd030e 0x84c5ff8033159d 0x314037810482c7) (w 0xcc40b18beb05fa 0xbc3e88afd0036 0x3c00981210ee2 0x9c42b8401b8022)) (q (w 0xbe1c9829d0396 0x13bc0ed84730c05 0xe741cf85750ade 0x15a432482b1115a) (w 0x1d6438181b9095a 0x1bc1578af480df 0x1c6c01786670d3a 0x16f4369892d1162)))) (q (q (q (w 0x942e38bf50b66 0x4400981eb008a 0x243ee8c45001e 0x6c3e0810d1912) (w 0x290c324402f8066 0x1b4c381869d03d6 0x311402286690a1e 0x129c335833d0066)) (q (w 0x3c00d87c1005e 0x243ee80110026 0x7a00dc10d1912 0x44007801b05c6) (w 0x32241098bff0026 0x1e74336401b821a 0x1dfc0468732805f 0x3c009801117e6))) (q (q (w 0xce327801b15ee 0x2c66f8c910051 0x2bdc01985a916c2 0x19c2019cafd0036) (w 0x12e41db85630102 0x1be2868bdb177e 0xb1c5fd8331005d 0x6cc03787710d3a)) (q (w 0x2c1c02280250362 0x192457e801b15ee 0x243ee80330f82 0x4c008800f0426) (w 0xe741158602805f 0xabc4ee857508e2 0xb9c0e9898d0562 0x258c2b488ef003e))))) (q (q (q (q (w 0x6c57b8025005e 0xcc3e086490d02 0x44007821317fe 0x243ee84a70026) (w 0x6c4768c888037 0x2dfc05784fa803f 0xa42e885dd193a 0x17dc00585e50bde)) (q (w 0x6c64483630e66 0x3c008801f06b6 0x17dc005820d0026 0x6c64483630e66) (w 0x4c0078011003e 0x6c3428c888017 0x6c644852f0016 0x3e2dc86688017))) (q (q (w 0x218a008cc271809 0x261415f4013929a 0x38c43b886d0a06 0x1a8c18083471712) (w 0x461a380108037 0x1d403980710425 0xa141c4832a803f 0x246c2cf4025825e)) (q (w 0x1dc11c88a5085a 0x193400d8a79004a 0x7c12b80610d46 0x38c06080110356) (w 0xafc05b82bd1712 0xd1c33d83470602 0x131c22e87268023 0x195c261401b8986)))) (q (q (q (w 0xd1c32c803908ba 0x130a012c937011a 0x196449b402988ba 0x2f2446f87fc805f) (w 0xcc46f88388067 0x20dc50880208067 0x5c4600803310c6 0x19341ad80e314f2)) (q (w 0xbc15f80a50656 0x1a8c0088347004a 0xf0c2614011926e 0x184014867e804b) (w 0x29e44c9823a805f 0x32f433f8b910baa 0xbc05f8025003e 0x301a00fc4c7018e))) (q (q (w 0x17c24d80550cba 0xce26380c7005e 0x10433c8655180d 0xcc15e8d6d04c6) (w 0xbc02f8b8b0936 0x7a017c4c7018e 0x131c017807919e2 0x219a00fc64b0022)) (q (w 0x263440b402f8d66 0x1b44034033907a 0x116286886c8073 0x32ba02ac11d09fd) (w 0x1cc005406f9546 0x21c2038c07100ea 0x24d2039c86f12e2 0x210c4298075894e)))))) (q (q (q (q (q (w 0x47611a832c821b 0x221205ec0bd00e1 0xdf400541219392 0x1704083412f86fe) (w 0x214c24e8ad2820f 0x23d45c141638022 0x21b432684df003e 0x24d200fc6a902c6)) (q (w 0x198c42184df034e 0x44429801f0c9a 0x7e418857d05fe 0x21da0b1c9b310ed) (w 0xddc5e841878a06 0x169c22b843883ab 0x283c43a41db8b42 0x7be198866b1116))) (q (q (w 0x7ba106c6871115 0x7be2f285a9194e 0x16a42f28c330419 0x1a1c429420d86b6) (w 0x8341bc85e506b6 0x16641968382841b 0x2c0f7820d02f2 0x17342cb86090c0e)) (q (w 0x11a44e941798c0a 0x7be30c88d5103a 0x83630386090015 0x3e407d80930169) (w 0x3e624080ae816b 0xafa05dc0bb00e1 0x20c2111c0c105ee 0x29fc29782278012)))) (q (q (q (w 0x19240d285748453 0x7c4d7886c8457 0x20ec5d0886e845f 0x29e4326868d0bee) (w 0x8e666a82378c96 0x71a054c0a900e1 0x138c01e8b730032 0x131c26f84cb0cbe)) (q (w 0x35bc0c3822e838f 0x5c40ca8a79046e 0x19ec4ef81c701c6 0x192c632864d0bb2) (w 0x1afc2e686a9170e 0x61c11b801e830f 0x192c0ca81c701c6 0x2e1c2ec85cd0c9a))) (q (q (w 0x1aa433d89df18ca 0x8dc6d741878d7e 0x1934325819501c6 0x131c26f8238838f) (w 0x19340ca81c706de 0x277c5c385cd0c96 0x61c35f86a90cf6 0x1aa41b780e2830f)) (q (w 0x8be493880e838f 0x20e211bc4a710ed 0x360c41c4239894e 0x71c25388571026) (w 0x19340c385770af2 0x160c54387e90c92 0x46c19741878c9a 0x183c308800a838f))))) (q (q (q (q (w 0x9163d48806847b 0x1eb42a78a911265 0x2409588bb1722 0x95e5a184c2849f) (w 0x3260648bdd1479 0x132c0648015049d 0x61c12b84e31686 0x29b444240158022)) (q (w 0x5600a81870012 0x2443f818703cd 0x195c2634015802a 0x32600a89e31b66) (w 0x130c00a865713c5 0x377200ac0e30192 0x2182064c05d1406 0x20c20f3c81d1532))) (q (q (w 0x138c604424f86d2 0x17dc32683f684af 0x99e0c8855e84c7 0x9a600485f71061) (w 0x193413483f710fd 0x314c44542698012 0xbfc004887f002a 0x3354487826304d2)) (q (w 0x1c9a131c00910c2 0x130c2638731078e 0x14ac257811284d3 0x1b6c4568053119e) (w 0x44e39a873b0dde 0x38a13bc64b1109 0x31468842818efa 0x5040a4855a850f)))) (q (q (q (w 0xa3e5898c0e8283 0x19a4148c4b30ac9 0xa8624e88ea853f 0xa8e2cd896d065d) (w 0xa96445865b0d0d 0x2012153cc331b2d 0x93c40f42ab8326 0xade506888a849f)) (q (w 0xb363428a5308e9 0x25fa170c52510e9 0x2daa172c53b01be 0x5c09942e78a06) (w 0x2460488070802f 0x1c2095c12b00e1 0x2e403840b7816e 0x49609280708173))) (q (q (w 0x1c208fc11f00e1 0xb1c0ab4071817e 0x4ce28a8672817f 0xf3a0abc0091339) (w 0x12c404442e98d02 0xa9e33282a68113 0x41a0cbc4a9032d 0x3704023405180a2)) (q (w 0x41e0eb8bda808f 0x36aa0ebc5f518bd 0x147c10042fb9836 0x45c03284208607) (w 0x127c27884ef039a 0x73613886da80cb 0x124432286291862 0x73623981cc860b))))))) (q (q (q (q (q (q (w 0x1982183c64d133d 0xb52188c8530c9a 0x192c188406b80d6 0xc5e29f8c548623) (w 0x1fa18ec5ff07b1 0x1fe2ac855b0896 0xc7e0d889530ad1 0x852193c287018a)) (q (w 0x41a10ac5b30b92 0x11e427c41078a1a 0xc4c647433388fe 0x13c40ae809b125a) (w 0x5042ad8b090c92 0x19b412884a709b2 0x5fc0a0c5250a0e 0x1a220aec5c70012))) (q (q (w 0xbdc5c4431387ea 0x15d413c856e8673 0x315c6e5821484f3 0x85661a85c715ca) (w 0x6121a1c5c70281 0x576332821502ba 0x129c29d80d509b1 0x1934489818e842b)) (q (w 0x61656c864b030a 0x63e40f8c531075 0x63e0c782ff103d 0xecc28d8c4b0045) (w 0x15942908669036a 0x23a1a2c79b0f96 0xd1441a835189be 0x63e0ae818f1016)))) (q (q (q (w 0x237a1a2c5f316b1 0x3bc4d64353849e 0x80c09540ef8a4a 0xa2421785cf09fe) (w 0x14ec36f42899bb2 0x4a445e43558a6e 0x13fc23d800a86cf 0xd9e1b3828509f6)) (q (w 0x218205dc0bb0151 0x143409f41218242 0x9de6988276827f 0x9de13b864b1575) (w 0x19a2075c0eb0ad1 0x22142d684b1027e 0x9dc67c413f90fe 0x7c326823a86df))) (q (q (w 0x4fe09f888b06de 0x20c449a80110621 0x34444d423b9086 0x193411d436f81aa) (w 0x21da11dc015046e 0x16b432243718196 0xddc1a8886086ef 0x222c2d6886d04ee)) (q (w 0x21fc442813f0476 0x8ee4868884827f 0x297a13bc0e302c5 0x1240354351914a) (w 0x29e411b8c0080d7 0xb7c0e9806a86ef 0xccc209406b81ae 0x15dc07184df180e))))) (q (q (q (q (w 0x894094800a8667 0x3714194832b04d2 0x8941ad82d6844b 0xccc24b8495168a) (w 0x137c0d4806b110a 0x201c06b837701c6 0x74c3d787ef0082 0x2074326884305be)) (q (w 0x13241e38b448083 0x21b2035c0c51712 0x2a04188806b1306 0x139416f888b14c2) (w 0xc42035c2370602 0xa04035801113de 0xb7c0e987af0082 0x20c440e864d1086))) (q (q (w 0x20044a7883c8023 0x15421b80a88083 0xe7c4a2405582aa 0x1b0436986fd0d72) (w 0x1ab433e867a80d7 0x17b410e827c8353 0x89614a81cb06be 0x22d411281ef0f11)) (q (w 0x5bc19882dd05ea 0xad416182c11086 0x12d432482ad0566 0x6c43f787bb0156) (w 0x7be1db85ab0ace 0x18c2c985eb16e9 0x145c3a18b990482 0xacc15a89bf000e)))) (q (q (q (w 0x1e1db85ab0ace 0x19220a6c4890299 0x33940f78007034e 0x2ad44dd887f10da) (w 0x22143f787bb09d6 0x20c40d488530d5a 0x1c4688876800f 0x89629582e683df)) (q (w 0x824373852502d5 0x12ec5fc81ef056a 0x140c24f84b9076e 0x214c00388770f76) (w 0x318c089416b8352 0x18c312839f091e 0x15c40888abf1196 0x1fbc3dd8abb149a))) (q (q (w 0x53443f88850b56 0x21fc442887707d2 0x1ab40b58ab519ca 0x24b2003c0071062) (w 0x8ec284852b060a 0x1fbc3dd81930242 0x221443086cf0532 0xee40f381b10072)) (q (w 0x21fc67285ab12e2 0x20c44dd8ab510ee 0x1c43088850d5a 0x2a8c55a8ce48073) (w 0x1ab441880070072 0xec459d8830800f 0x222c1f489a51546 0x222a01cc007110a)))))) (q (q (q (q (q (w 0x2c92031c0071856 0xec1df89d30aa2 0x3ec36986c90e6e 0xbbc0c980ab001a) (w 0x1fbc44a88070996 0x146c28a83b110c2 0x222c10288310a32 0x222c44485651212)) (q (w 0x2214003803900c6 0x2c5405784f8800f 0x18e1cf84208073 0x44e24485270ab1) (w 0x15e412b803d07f1 0x214c51c88308243 0x210c02c88070faa 0x61c008888b0af2))) (q (q (w 0xe84324416b8012 0x79e13b88608353 0x210a0f7c0e306e1 0x201c32680e3006a) (w 0xdda01ac1e709ca 0x1eb447941e78c9a 0x1f544298c730512 0x26cc43b884304c6)) (q (w 0xbfc1fc8861100e 0xd426f84e3007a 0x222c32680110af2 0x31cc291823a846f) (w 0x210c3ea88531472 0x21dc11b813f0c9a 0x2184008888b1366 0x138c403819309be)))) (q (q (q (w 0x195c55a4035806a 0x20c401a8187027e 0x131c0558706806b 0x8de3268843006a) (w 0x8d40948a91065d 0x121c5d480b90426 0x201c6c78a330406 0x80e01a84c7046e)) (q (w 0xbfc326816b0241 0x10bc41880c700c2 0xd426382031af6 0x26f443041218022) (w 0x15e453c864d00b2 0x79c09088770022 0xec452340598242 0x222c02c887f0986))) (q (q (w 0x41a02cc035030e 0x21b444587ef01da 0x1640718877030e 0x16602c80e303ce) (w 0x218400f81ef1115 0x4402c888504ee 0x48401a808e8243 0x164442888b0b7a)) (q (w 0x23341a8812a82d7 0x13fc6bd87b10246 0x58c2618b3309f2 0x440b5801f10c2) (w 0x48402c813f006a 0x7e09183668023 0x19a419f85c70dad 0x143c36b40358cda))))) (q (q (q (q (w 0x156a01ac0350a22 0x340c2b7405997c2 0x57433441219116 0x58e0ae866a827f) (w 0x2a3c292852f03c5 0x47e08f806082d7 0x78e0b58b2b0075 0x1820f3c51d1505)) (q (w 0x8b4092811b085a 0xabc145411b846a 0x7be3a78866824b 0x213a101c917108d) (w 0xa9c334421391fa 0x2efc21084ee846f 0x2c8429c850d07be 0x1a2c18b86c30e86))) (q (q (w 0x3704572853912ce 0x20e40b8823b82d6 0x192c00880e3106e 0x287400840e38c9a) (w 0x105c27742418c96 0x141c11c81b504af 0x167a131c64d1072 0x20e428382631336)) (q (w 0x90441e818f0c0e 0x2dca131c64d01c6 0x132c36684df0032 0x13e439381230036) (w 0xf2c21a85cf09fe 0x181c131876d0a66 0x38c120883d031e 0x48c15142638c9a)))) (q (q (q (w 0x28cc01c8c330622 0x192c00881b50b52 0x38c120883d031e 0x2cca01cc2630c9a) (w 0x98e26584c709be 0x167c13180c7103d 0x1934071818f0072 0x18411687bc84c7)) (q (w 0x16842cf842f04c6 0x63c3258011036a 0xe601c864d01c6 0xe4131c5e50e49) (w 0x239a01cc64b0022 0x193401c88390a0e 0x5e40e3820c84d3 0x5e62d285a71466))) (q (q (w 0xcc440f80c71251 0xe441c85070cda 0xc440bc8235045a 0x90441e818f04d2) (w 0x296a0bcc64d01c6 0x192c008817904c6 0x38c120883d031e 0x8e428382570c9a)) (q (w 0x19340da80391072 0x38e4e288388073 0x54217825900c1 0x20f4325801101c6) (w 0x193401c8841030e 0x54452815682f3 0x440bc80e3030e 0x21040c3883d0c96)))))))) (q (q (q (q (q (q (w 0x7a00ac64d0072 0x271441e401f8696 0x61c00a801f1072 0x4432680391082) (w 0x20f42f783070c96 0x193401c8841030e 0x44489864b0022 0x5ac44e40158c96)) (q (w 0xe60b58710803f 0x22c2071c16b1259 0x5ac369415782d6 0x14e0b5805282f3) (w 0x1b020c3c16b0dad 0x5ac034418f82d6 0x370436d40699b82 0x5ac36f41c782d6))) (q (q (w 0x5ac44c42419b82 0x370445642579b82 0x98e6e086b884b3 0x1aea0b7cdc102dd) (w 0x5ac57c42699b82 0x370459142779b82 0xa060b58ab884fb 0x1c82144cdc11565)) (q (w 0x5ac353428b82d6 0x5ac6e080228547 0xa9e6e086b68047 0x7d60b58dc103e9) (w 0x3c66e0816b01e1 0xb9e0b58dc11735 0x59217fcdc10959 0x8420b2c16b1b82)))) (q (q (q (w 0x5ac5c2421182d6 0x5ac6e08dcc8603 0x37040b5830a860b 0xc2e6e08ba4860f) (w 0x2a32104cdc10411 0x27a2197cdc102d6 0x5ac55543339b82 0x11e0b5804686a3)) (q (w 0x67a1b3cdc10949 0x5ac125419f82d6 0x5ac118424b9b82 0x65e0b581968463) (w 0x2e621b8c16b190d 0x82a1bbcdc102d6 0x370410f420b82d6 0x5ac040421f82d6))) (q (q (w 0x5ac0a540819b82 0x1460b580508297 0xbee0b58dc105f5 0x7360b58dc10399) (w 0xd166e0816b0689 0x1fe6e0816b00fd 0xdbe6e0816b06dd 0xd52083c16b020d)) (q (w 0x1aa1aacdc102d6 0xd2035cdc102d6 0x3704092403582d6 0x5ae4d48568824b) (w 0x85a1bec4a7104d 0x215a10bc2bb0572 0x24f42d042bb924e 0xe064e6868486ff))))) (q (q (q (q (w 0x38a1c1cb1b09b5 0xe160c8818b166a 0x364c292800910e5 0xe861098648870f) (w 0x72400f81f30121 0xe9e1cd8070874b 0x10bc12e805500c1 0x156094832b16f2)) (q (w 0x17bc312826d0cdd 0x90c221815684bb 0x163433586690292 0x5b412b85ef1496) (w 0x90e2f4825d11ba 0x90c2f78c310d09 0x209c60288488487 0x36e06d825884bb))) (q (q (w 0x62c197426d838e 0xed648686cf0753 0x21ca1dcc70f04ad 0xf06291852909f2) (w 0x131a1e4c5d71bd9 0x6f468c43cb80e2 0x6440c5824a879b 0xee61dc84208497)) (q (w 0xf3e29184fd14f1 0x7721eac6470705 0x2ba1ecc2410e16 0x7a203bc07b00ee) (w 0x42a03dc84906ba 0x29c407480af02ea 0x5d64ca85688217 0x1c7a1eec6f30481)))) (q (q (q (w 0xb8c41e43e7830e 0xefc136873487e3 0x9b62b28111089a 0xe621f9cb490515) (w 0x71c6ed43f5865e 0x7ca1fcc6e507ef 0x1a2c12b41f383c2 0x142c4ba43ff862e)) (q (w 0x5440cc4403877a 0x10165d0883482a3 0x45e04a8139022d 0x4e605982690dd5) (w 0xee2049c09305a5 0x2b9461b84ef07be 0xb9e29c82e71b92 0x71a1dcc2630e81))) (q (q (w 0x3a204c3170a7a 0x6442ad400f8a32 0x2fd45ea85668817 0xe4c0af8398881b) (w 0x103e632882c82bf 0x104600482391b01 0x2104209c3431425 0x15d413c83d88847)) (q (w 0x20f41f58046885b 0x10c62d485cd0ace 0x250419883f51079 0x64c58984310cfe) (w 0x3441ef842305de 0x2b7c10a88d70232 0x20e400a883f135a 0x4660da80090fee)))))) (q (q (w 0x13841fac1b50821 0x50450941198232 0x32445fe87e88283 0x10c62f682568847) (w 0x502211c4230c91 0x8e428384ef0832 0x5060048839036a 0x8e40a084231081)) (q (w 0xe7413641418012 0x25c40a681a10d6a 0x20ec2588649083e 0x20e456f89ad07d2) (w 0x136c83d0012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,139654621692030),(4,2089179),(5,13825851550),(6,1024045),(7,8389484621),(8,17047691390),(9,981901273174065172),(10,249),(11,981891933634003099),(13,1067471873238204571),(14,9445872508402115494068),(15,2877989343313283760146),(16,8523571222),(17,3984839029779578716178),(18,118761551634627),(19,145140366901257),(20,130306625151181),(21,1116976278525124663),(22,1053944579600760895),(23,1080992567657357396),(24,873798943896707223),(25,1080963977402253422),(26,222659493978156),(28,2877989335616702365714),(29,145140367032329),(30,13423018121),(32,1080963976328511547),(33,13423149193),(34,9371900821843076685915),(35,279798025736180788366636449810),(36,7583752239),(37,62129789829167),(40,508967234052612124),(41,224855228514332),(42,71032472490598939309105302),(43,815244452293714068),(44,12396716471273719922720),(48,13691617436),(49,12175328513094859710533),(50,30146615845181663144001649294737274715635636731925),(51,1053937981793280162),(52,222656339492894),(53,125239032658703183214094897747641415933970),(54,959366237774971033),(55,1144030867007455357),(56,959373385405841557),(57,1080992568059838500),(58,6107390007),(59,1826991),(61,1148537764229890111),(62,810737553594581141),(63,4021813597016424824876),(64,22972025817643301749407765),(65,8560194548499298869333),(66,5503377439),(67,70124486763725866201800840),(68,138553095528468),(69,139100771754020),(70,139104060137653),(71,14497259628),(72,13020446739),(73,2287648496959042527251),(79,10404224894390134603803),(81,140754468569269),(82,116558635663509),(83,1044945623596097621),(84,873787398487720084),(87,14966964382),(90,83418980858632969457442824),(91,873797844385079445),(92,959373384130699413),(93,7158151941202839290006),(94,959373384130732181),(95,1143946744703672358),(100,1139542662825025693),(101,8389533787),(103,14295400556),(109,1751936541212794903),(110,1071986469458518211),(112,10256632915856673923090),(113,213310356422684),(114,140204644991030),(115,1134990677303345244),(116,14966964375),(117,828761842943410244),(119,50583641989141),(120,2804202359321729925138),(121,954852741670437013),(123,72846340826355751168843929),(124,16040845470),(126,117111142949015),(127,972894631259349140),(129,138553096568925),(131,68725584338968),(132,7969822189045649948808),(133,70125925758393399372882056),(134,1144016572148334683),(136,7584186415),(137,62128581730383),(139,1270046982769172501),(140,9408897942815610683446),(141,8670884048183659585691),(142,1058449279075770522),(143,7527145383217088184475),(144,1144052859521695814),(146,218257487749171),(147,70125556755956282309288089),(149,986394983572717723),(150,499757),(151,140201558532283),(153,68726725189692),(155,1270046982970499095),(156,2435123355511764983826),(158,696399),(159,15704498268),(160,1148550408345313334),(161,752701397239825061232456826909),(163,46734747664413),(165,213312839983132),(166,7584178255),(168,10805772437),(169,12684894363),(171,216059135492124),(173,144294678647088453969743795054987790475282),(174,15704498285),(175,32989107322911),(176,842274297536159913),(177,15704498236),(178,8523571285),(181,1315088478278877223),(183,216058464321554),(184,14631469139),(186,118761551200292),(187,981884782848458815),(188,217708402933788),(191,1135035763588440154),(192,954863184950042678),(194,138554169557101),(195,222656205258780),(196,6862873376651932524582),(199,220457182003228),(202,139650460467263),(203,544981189879324711),(204,10805805208),(207,23576045938027306682605586),(211,14228111443),(212,4631060530),(214,1071986469458370723),(218,12214591542),(221,70125667467950320340246681),(225,94569275629730),(226,12175328522440708546626),(227,213860246470686),(229,32989107314727),(230,1751961284318208030),(231,1144052858045300758),(232,110621361578706581909454894),(234,1058448729051619482),(235,8523751471),(237,8781708644858772078762),(238,10846928735012546469922),(239,8191340774156913901748),(241,2804229382568962916361),(242,8892389092256921264297),(243,68725181661261),(244,140202363011126),(246,59380809293903),(247,1080980467325165652),(249,8670811988390464225443),(250,193141618154314442689378222098),(251,8523096095),(252,1148531167496462499),(255,9298239969427482067052),(256,414377900465430553),(257,954865384107442231),(258,1144052858045317213),(259,136351657132089),(260,1751946988720971810),(261,351319258271506455),(262,132507192090782),(264,4575134837390646280220),(265,1116994974384062515),(266,6107160601),(267,70124671222156655263391880),(271,54833230954618237788357117338695614482),(273,846777347407585433),(274,6107602975),(275,14698315902),(276,1474655),(277,5503500323),(279,900812290759737384),(280,544987236723515431),(283,116560715817068),(284,119858981920822),(285,572025878260392018),(286,140203773485214),(288,217708537167902),(289,572025879736975467),(290,139654084100120),(293,4169459615446476595233),(295,139650192015423),(298,855786745417285800),(299,215509513912350),(300,213859441066002),(302,9335034390480813768762),(303,1144052852273807452),(305,218257487577106),(307,6308888605),(308,220456510832658),(309,1144042962440675412),(310,5172608730880052606393294615363638),(311,7527118359970660556956),(313,1342104577746755623),(315,215510654902318),(316,573487),(318,4169328977519896150044),(319,1117009818999496773),(320,216060276678700),(321,140754468823227),(322,103366643802266),(323,959367338091905177),(324,213860716535842),(325,319780864592691218),(326,66524413354025),(327,12396716472373365768224),(328,59379869720659),(331,8892402629446834282683),(334,11216124826914795126824),(335,68726725189715),(336,8523522127),(337,1765463285496799278),(338,1144052859924348990),(339,1765463286167887918),(340,131953275027628),(341,138548666662945),(347,1144052856032034879),(349,981894676238516306),(354,846777897163325477),(358,131953878622302),(368,138553095848031),(370,50033483767839),(371,314468809907317159711232827417),(372,131953610186846),(380,8389484604),(381,4686035987559553941532),(383,218259165700130),(384,3136320334184340316190),(385,562996688168656921),(386,4686035996907550392364),(387,38388006841631758065590316),(389,3136320315491635994658),(392,16711630906),(393,69825297195039),(395,8523571231),(398,8523472969),(399,14295539860),(403,117110270763161),(407,4169315483214023999516),(409,4685981961959567433756),(412,959370087005331609),(413,128653061865505),(417,8389501019),(418,215511863255070),(424,37480832969676653955743772),(425,1144014372990869595),(426,217709678387246),(427,138552223965370),(428,959370086870884409),(435,26106028066),(439,2877989338365145849879),(440,2804103279580172009500),(441,8523309087),(442,122106156644342787438133278),(443,3136257265096450080786),(446,14631206995),(447,1071986469458215077),(448,1062978716085248094),(449,5503500343),(450,3320756231030870073362),(451,16643981407),(453,8523849813),(464,1116994974384062546),(466,4766846634116718227531414072778782),(467,959366237305086019),(468,4169315483214024024092),(469,9408924974860211888323),(474,34156139324214446475780124),(476,181973603860498),(480,1117003766786097247),(484,9335137985918976737481),(485,972894630520987810),(486,824258248953847956),(487,139651533979743),(489,6308831299),(490,4698071091),(492,23576045938032805247467550),(494,153387106943006),(497,13423403202),(498,74961259975859206752600105),(499,167680623869980),(501,30789345779744),(502,1062978718233215141),(504,1080963974248136761),(505,3947923017586239062034),(506,140201155805238),(507,33852911673072115048103966),(508,38387527208270343327563806),(511,1765480879226576974),(512,128655075303518),(513,6107603021),(514,900819989555798088),(515,1117021358972141679),(516,213863535173678),(517,6308986909),(518,4161208365),(519,1153060609472733304),(520,1148527868356837430),(521,1024091),(534,2878007357162104569886),(536,14462756321576257962014),(537,932356736383549611),(550,6308864069),(552,761933),(571,100066833408057),(574,131407344656581),(581,131957100281965),(583,1459212463790161989),(585,12396716465226540220488),(588,959377234703098004),(592,14966317163),(672,140204713058539),(676,17047478490),(681,563002184384872504),(718,1144042961635237960),(744,1085498367852109997),(752,9335115465171859439803),(756,69826572542046),(766,69826169520175),(779,1135035763185762397),(802,62129789829193),(813,1144052859924349039),(837,8523595823),(842,954863187835650087),(856,1139522868058890388),(858,7584178244),(862,959370086870974617),(868,3252489),(869,3318025),(872,99740438883837766401540138),(876,14905230450025941975058),(878,32439351566358),(880,3186967),(881,3186983),(884,3252501),(886,3350805),(887,3186987),(891,3186971),(892,3219739),(897,3252517),(899,3691192340),(900,3219755),(901,3252519),(903,3219787),(907,112162871017627),(913,3285329),(914,1040494),(915,112161730027669),(918,139653681676399),(923,3252549),(924,3318085),(926,846777347407716521),(940,3187055),(946,116560447397972),(949,5704826902),(950,1085497268340744399),(954,9335119983613484146837),(955,369325957850538004),(956,5704704019),(957,7248125993),(958,117111478722713),(959,3959873577),(960,32988570394649),(962,1135035763185918012),(966,11073986673),(967,828761848514101396),(970,30790016974889),(976,981884784526180375),(979,70125667485961969869537416),(986,151734819397650),(988,131957099831356),(990,102266796236894),(998,131957100281967),(1008,102265051635863),(1010,131953878605916),(1012,102266796671027),(1028,79791760677940109869613080),(1097,1144050657008746559),(1106,139104127639708),(1108,1351788),(1111,7584178214),(1115,279253966913945641),(1119,81919790981202),(1122,140754468577483),(1125,62129789820970),(1129,5704851492),(1131,745551),(1132,671823),(1133,8389353532),(1134,8523751486),(1135,8523571262),(1137,118761551667395),(1139,8389361723),(1140,1139515171880214682),(1141,8523497551),(1142,1040446),(1144,8523472958),(1145,1144036913717887150),(1146,118761551667401),(1147,139104396091548),(1148,8389533755),(1149,8523472928),(1152,8523751462),(1153,598054),(1154,8523751494),(1155,8523595855),(1156,8389533788),(1157,6174760986),(1161,1040439),(1162,8523726903),(1164,6174760992),(1167,50512935650458584662560384324313751572),(1168,10182985580287610781717),(1170,8389484636),(1171,6308905033),(1173,8389492821),(1175,91882494631631095138156576),(1176,873787398823288983),(1177,8633932013241286017178),(1178,5503410231),(1180,14027415752),(1182,11476992165),(1183,8523702342),(1186,698225990808482368784529850389),(1187,34088887451673),(1188,7248453709),(1189,7181344845),(1190,6174711828),(1191,3959873561),(1192,16980082797),(1195,30788003479572),(1196,1148557009375559868),(1197,8523571259),(1199,696370),(1201,8389484580),(1202,1139540452258021408),(1203,8523702366),(1204,1040491),(1206,12818833502),(1207,139103993036956),(1208,7584178212),(1209,6107603024),(1210,6174711876),(1211,50583239802953),(1212,62129789829161),(1214,51682549882905),(1215,6308929558),(1216,6308986905),(1220,6308929609),(1221,7382425635),(1222,7382425641),(1223,8523751518),(1227,8389353501),(1235,1613932),(1237,1351748),(1238,745494),(1240,6308978710),(1241,745545),(1243,5503524886),(1248,745522),(1249,5302050841),(1251,6174670873),(1255,1053958869560934422),(1256,8389378077),(1257,62129655382057),(1259,1368134),(1260,7583670308),(1262,30789480030244),(1264,128656686538949),(1267,851282596235452572),(1271,32439351566374),(1274,1144036913717919918),(1276,5503574048),(1279,6308831254),(1280,128657827389637),(1281,131957302050973),(1283,1080980467190964308),(1287,8523726939),(1289,8389492827),(1290,1058448727709048926),(1292,60755311598650549368701076),(1295,8389492813),(1297,119860995530845),(1298,8523571270),(1299,3468240117675648557078),(1305,132507057873052),(1306,122608164495519),(1312,1071985917353828522),(1314,7584178249),(1315,8389484612),(1321,8523595835),(1323,122609439637699),(1324,28413151371725998324670515),(1326,8892402629444485013660),(1327,76473265913203121821540508),(1331,72846562344929316084162736),(1335,1071985916682657955),(1337,1117012562744901725),(1340,17047437407),(1341,98967321780281),(1346,5704925261),(1348,7181017129),(1349,1053958869560836180),(1354,1040443),(1355,6863008534118911115284),(1356,62129655324713),(1357,6107602964),(1361,1144030867007455301),(1363,1148554256837836952),(1364,6107455538),(1367,6107603017),(1368,103366240927852),(1370,140754468823221),(1371,46734814511125),(1374,837769596450103320),(1378,32989308715039),(1382,851265545885409330),(1383,66524614721561),(1389,140200216264755),(1390,50033483571225),(1391,745542),(1392,139654084591700),(1393,131953475969135),(1394,1040463),(1398,6308454419),(1399,2213875028713569280026),(1400,6308405267),(1401,10256813081834014621720),(1405,1270064574820999191),(1407,562984042241654809),(1409,8389091373),(1411,8388976681),(1413,7047502999208993161364),(1415,98966449619093),(1416,130857723322443),(1417,6308864032),(1419,45083668045847),(1420,62128715956301),(1421,45084674809879),(1423,1135039056016539742),(1424,6308929606),(1426,6308798531),(1433,13624737989),(1437,1117009818999619765),(1439,8389091357),(1442,112162871140533),(1447,901187),(1448,8523702334),(1453,810733705035440277),(1454,423388948615307290),(1455,62126433959983),(1457,140201960308790),(1462,753695),(1464,1148521271623344298),(1465,130305551278274),(1467,8744810636617775857818),(1472,1139540451855302688),(1473,139101912670389),(1476,959370087072440473),(1478,8389361709),(1479,12483739775),(1481,51682751209497),(1482,8389304380),(1483,12214853691),(1487,1139543212849717450),(1489,1747420847360221218),(1493,62128581582880),(1496,46733405388829),(1497,34088618950685),(1501,901199),(1503,8389304397),(1509,6107357209),(1514,34088618926117),(1516,30790016974895),(1517,68725584338964),(1519,68725584339004),(1521,50583239802947),(1523,6308929565),(1524,1139513522209980564),(1526,878300893853974677),(1530,59927544922157),(1532,5503410211),(1533,74961259975859206752632996),(1534,140204713058491),(1537,62129789821002),(1538,1139515171880214698),(1540,118761551470745),(1541,139101912670395),(1546,14462751801482010001480),(1548,68726725238861),(1549,1024077),(1550,1787944446839660562),(1554,139100771754093),(1557,1144046255204180077),(1558,129207516225731),(1559,103366442524780),(1561,8389492795),(1562,1040431),(1564,5503377443),(1566,68723235201056),(1567,8389304349),(1568,51682549948447),(1569,8523571273),(1570,68723637944349),(1575,94569275646117),(1576,101167217344573),(1577,101167217483883),(1579,1040415),(1580,11216124833512066236456),(1581,7315496992),(1582,7382491183),(1584,139650460450910),(1585,7248076835),(1587,846777897163497635),(1588,508937547909816352),(1589,100065759666233),(1591,1139539911093215405),(1592,72846340844380046826700936),(1596,9335137971623916118169),(1602,12684599387),(1606,7010587006258986164374),(1608,140204713058485),(1610,544997681480040489),(1611,7181033510),(1612,7181033513),(1621,139104060276923),(1622,138551887888455),(1623,1144030862041391172),(1626,1144024264971370578),(1627,131954818023495),(1629,139654889177183),(1636,62129588068393),(1652,138554573144173),(1655,139654621692024),(1663,846776247090618516),(1665,1135035757481656431),(1668,1144046262452551806),(1677,138552693194835),(1688,131957099847791),(1691,92369178271801),(1692,1080963973643755579),(1701,128655343738974),(1705,122608030015637),(1710,17047175348),(1713,74960116246193741512245396),(1716,131957099847774),(1729,4899397673),(1739,1135023666812919866),(1740,103366241058837),(1742,128654941085790),(1752,113811936993429),(1764,8523210793),(1765,1024029),(1768,6174646297),(1772,8670956115124821647541),(1774,139104060276917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464319 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b21bac06906e9 0x20ec0a080090472 0x4641fa8141836a 0xf1c05e80608473) (w 0x29e205ec4c3098e 0x2ca0efc52303be 0x25fa136c4bd028e 0x49432443f582da)) (q (w 0x36644134419876e 0xcc40d88419097a 0x5c4126833f02f2 0x1ff220fcbbf0962) (w 0x7a443b44238326 0x318c15782d08873 0x110657282fa8877 0xc7c036444386e6))) (q (q (w 0xbbc3fe8449818a 0x112e413801510e6 0x314335833119fd 0x2ac1628ab688a7) (w 0x162162c4b9097e 0xb1402983bb0e9a 0xb74198833f071e 0x19a42de85c70cda)) (q (w 0x19940818827171a 0x204a162c44b10c6 0x5443982c505da 0xe3e47183ca858b) (w 0x289a1e5c5c702ad 0x112e41c87fd0f42 0x2c2148433023d 0x46e119822d0236)))) (q (q (q (w 0x15bc26e85f10415 0x204a08fc3d307b6 0x72401c82db05ea 0x241c25580cd0aea) (w 0xf4c15d89ff07b6 0x9405e403990ae 0x2f64548be8804b 0x2d2105c40d01c5)) (q (w 0xf6c58d4037806e 0x5a41fa42bb936e 0x22e0d8808a87eb 0x10ce00a82e310e5) (w 0x115e3fe806d1025 0x301222dcab5104d 0x65c3244469846a 0x20e423082ad13de))) (q (q (w 0x64347864f03b6 0x212422d801510e6 0x7a20cbc82708d2 0x253c22b41db8866) (w 0x6ac32788390efe 0x11a442481db032e 0x2a5443b4197904e 0x76e0cb82351092)) (q (w 0xe02219c98f10ed 0x21dc21988710b9a 0x65c53c81db032e 0x1b44a787fc832f) (w 0xa344138813037a 0x20e400a88731092 0x1e341d241db8c9e 0x2d3c0ac887107c2))))) (q (q (q (q (w 0x8f430285710ade 0x20e40ed8a6f0bca 0x65c43a80190c9e 0x21dc53c8a1483b7) (w 0xdcc59f82fa847b 0x2b9411e88491606 0x65c43a81db10ee 0xd6c4768876832f)) (q (w 0xf9441341db832e 0x146419881b106e2 0x16a4334866b0ace 0x183c2d08c45081a) (w 0x66c11a81f906f6 0xb140ed819706b6 0x6f403641f9802a 0xa3416988130f42))) (q (q (w 0x209c3278839055a 0x65c1ad81f91092 0xb1400a887303b6 0x1a4c55a41f990ea) (w 0x76c0fc8197104e 0x76e08d8b9e832f 0x2ac06287070ff9 0x11341df41f997d2)) (q (w 0x1cd40dc84d11532 0x10ec04e82590dfe 0x21241ae86dd17aa 0x15940d881a903f2) (w 0x21c432484b10ace 0x7e643b88271922 0x52c12b848904cd 0xd9c06f84d102de)))) (q (q (q (w 0x2a206fc09d0952 0x8f603882c3159a 0x52c06f819118d1 0x67411e839b04b2) (w 0x3344f7835d0362 0x96206fc6dd013a 0xe140a583210346 0x25942df85c10322)) (q (w 0x27406f85690352 0x19241ae89ef0dba 0x234424409d8b52 0x16ac4378197013a) (w 0x324443881f90b52 0xea04ec877104e 0x1c1412c86cb0766 0x6e40c980fb0dfe))) (q (q (w 0x2ac06281eb0ffa 0x6c45ea8be917f6 0x5461285670aca 0xee4138347058e) (w 0x2ac06289570ff9 0x37c0458be881bf 0xac4424803b0596 0x209c04e82af055a)) (q (w 0x1ff201dc87703d2 0xb8c1778839064e 0x5443988270076 0x3140f58aa68077) (w 0xec412684cb06e2 0x314c2b289630cd6 0x21dc334800f0a36 0x209c0cd8875002a)))))) (q (q (q (q (q (w 0xec0cb817f10de 0x24bc0368422801f 0x15942b486670362 0x55c38d81eb058a) (w 0x9fa036c51b0a32 0x1b2045c01507d2 0x1b62b285bd0b92 0x64c07d8c3d03c5)) (q (w 0x132c05580c50ffa 0x146403683b10116 0x21d40f582c50a36 0x33fa036c8270076) (w 0x9e40e8409d818a 0x158402c846707de 0x1ff40c98981016a 0x1ba43ac874d013a))) (q (q (w 0xcfc0bc80e300a6 0x19b45c685c70662 0x1b448489250cd2 0x21d416284b1104e) (w 0xdc249406d8076 0x14c23386e90e9a 0x26046e8856102f2 0xde0c98c3d1212)) (q (w 0x22c16183a7077d 0x159c2b287370362 0xdc28c866702f2 0x209c2588331067e) (w 0x204c0c98c3d001e 0xec43a82c500da 0x9dc327844a801f 0x55c37480b503e2)))) (q (q (q (w 0x146c28c829302f2 0x3c3368781072a 0x21dc3fe8193187a 0xb1403688130962) (w 0x20e2007c03b10ea 0x168c49e8d83050e 0x21c442b8b330c0a 0x5fc2de877d0996)) (q (w 0x204c43b866b0b52 0x31401d887500da 0xb0a01bc827001e 0x31401b8331063e) (w 0x7ea007c827001e 0x234c02c80270722 0x192404084ba804f 0xde33485c70512))) (q (q (w 0xdc00080b30111 0x1ba40718665076e 0xcf419f85c702f2 0x12fa000c0ed0cd2) (w 0x1ba400084b91242 0xcfc33485c702f2 0x3b44318a23067a 0x934128856a8003)) (q (w 0x128c05986eb031e 0x204a01bc4b9097e 0xee4138cff0ef6 0x4c25a8bf90411) (w 0xedc096821101c6 0x218c00080ed006e 0x5140094037801e 0xdc0b88a848027))))) (q (q (q (q (w 0x4e00788630026 0xde2b283b70411 0x38c01b829117f1 0x218c28985170422) (w 0xcc433f85a9001e 0x1dd4039403790ea 0x1a9401b824d0076 0x4c33f867b0b52)) (q (w 0x21d4413833110ee 0x7a2009c00f0002 0x54439887705c6 0x62c1fa8394806f) (w 0xddc374826c8077 0x2fd40c8806d82f2 0x2562039ca85072a 0x170443a8871068e))) (q (q (w 0xa9a040c5a90b92 0x51c2b083b702de 0x1b40c88be70a2e 0x212403983650102) (w 0x20e41568779055e 0x21dc54286490c9e 0x218c00980ed104e 0x3c0b88037001e)) (q (w 0x21c45c18958806f 0x10f42e385bf10ea 0x252c1c240738b52 0x64404c823f02b6) (w 0xe4c18d83190876 0xab41ae86dd072a 0x4c01b843905c6 0x54439800f10c6)))) (q (q (q (w 0x22616e8c2e8103 0x9f410c81b704a5 0x9ec1ad819104ba 0x274c64a839902be) (w 0x54439829b12f2 0x22c64888708117 0x22461782fd1026 0x21d40408849068e)) (q (w 0x21dc00980370266 0x4e0078863104e 0x26c28b80f106e1 0x5c432484bb0342) (w 0x3d42b283bd076e 0x6c41f582c30156 0x64c17788270ace 0x5443980130ffa))) (q (q (w 0xde4a8800f10c6 0xcc41a3807b0729 0xbbc4138877006e 0x21cc00987fd0326) (w 0x107c4694037802a 0x193c3a6883900b2 0x19b4334807300a6 0x40c61f8c3d1212)) (q (w 0xbbc413887710ea 0x21cc00987fd0326 0xdc0078863002a 0x8fc04c8384801f) (w 0xc6418d83950726 0x4e156835d0dba 0x9ba01bca95001d 0x19b2039cb830446))))))) (q (q (q (q (q (q (w 0x1ab2000c1030002 0x541a3867b18f2 0xdc424800f0d02 0x443a407b85ee) (w 0x1a241ad80388003 0x315c000877d0a5e 0x23b2000c00f00f6 0x6007800102ee)) (q (w 0x124a01cc0970125 0x5242b0861f123e 0x1d141a0804f028a 0x73412487190e56) (w 0x19941cb839504e2 0x64c00a887305de 0xc1462d8a1e809f 0xcf41cb827100f7))) (q (q (w 0x21cc177800f0aa6 0x21d2040c193002a 0x1a1c4788081009e 0x43fe80370d12) (w 0x3a027c00f18ae 0x28540ed40818a5e 0x259c2f7886f10e2 0x23a404086850bca)) (q (w 0xd6c01b884904ba 0x38a01bc00f009e 0x71c03d89d11626 0x21d447d8c3d00f7) (w 0x315c027836b006e 0x5443982ef001e 0x600087fd0326 0x7740d180050da1)))) (q (q (q (w 0x60008826801f 0x156426b846500fd 0x13e60e8178806f 0x2dc2040c1571829) (w 0x17b40254089927a 0x1a142ff83fe8097 0x4600888888117 0x2a049c311109d)) (q (w 0x129c27740b58906 0x19e0d5806681bf 0x207dc1910751 0x2745fd412d8012) (w 0x2c41bb4133802a 0x3920a2c4b90976 0xaac14740e5858e 0x21ac0818b5c82b7))) (q (q (w 0x284a0afc0090002 0x29cc277416f82ba 0x42538387110e 0xe820b8c0150012) (w 0xac41f4177802a 0x6ea015c01518d6 0x9e4301417f8af6 0x5c65888170832f)) (q (w 0x16a40048a730cd1 0x68e00a8541110e 0x26b422682cb0415 0xf7c0d082b104b2) (w 0xb8c1c185670c92 0xb844208565094e 0x24000864f1426 0x28cc09a85a90a82))))) (q (q (q (q (w 0x9645d141a38346 0x192455488b7095e 0x2de05b8a188357 0x1fe20ddc0810ac1) (w 0x7364c0880511ce 0x262c2ba84710c05 0x19245ec82ff03b2 0xce41bf813283a3)) (q (w 0x73629281cc8267 0x1c46b180890585 0xcc409981cd035a 0x5400480010cda) (w 0x26421f81f48113 0x64427784f107be 0x26b45b6855905da 0x156c2538adf11b2))) (q (q (w 0x404482e11036 0x2fd41a840898012 0x26c0fa802302d2 0x26b417683df0c92) (w 0x206c284850515be 0x2d3a011c8d7094e 0x8a04cc3df032e 0x42c380890a0e)) (q (w 0x2bb427840898012 0x171c5094133894e 0x249c1df856882d3 0x5e439b84a701e2) (w 0x65c1ef8ade832f 0x4cc0b48b8d0816 0x221c1c3881914e6 0x2400084b10112)))) (q (q (q (w 0xb840734089802a 0x25f442040e78826 0x129c17080e5100a 0xb5a072c0090002) (w 0x4ce145801f06ca 0x1504073850701c9 0x2b7a073c0090002 0x11240734169995a)) (q (w 0x68c30286190112 0x141c41740898a82 0x4209882e81cf 0x150404481978012) (w 0xb8c09281d08113 0x1d840bc84c30232 0x19a401a85c70c9e 0x161c336833f067a))) (q (q (w 0x46600480010d02 0x408c82e101bd 0x15ec09340df8012 0x18640b4802301ca) (w 0x37c28380090002 0x167c20b83ad02e2 0x1864044839b0756 0x181400480010b0e)) (q (w 0x27a011c1a30a82 0x22627784f302ce 0x38c32486f71622 0x239c33481a70b8e) (w 0x40c336833d067e 0xbb41ef81f4813f 0x235c2018be715da 0x57c40d822515be)))))) (q (q (q (q (q (w 0x1a0404f82e110d6 0x27e0b880090002 0x20a040c081138d 0x5a4072857b007e) (w 0x40c000841310d6 0x68c011809f0012 0x8ea011c6050a82 0x20e0118011093a)) (q (w 0x54416896d1bb1 0x315c34581c6813f 0x27c21e80e315ca 0x20c0008b95067a) (w 0xe1c20588e70126 0x21a428a80230022 0x1612041c015110e 0x542bf409f802a))) (q (q (w 0x39600a865081bf 0x21a2081c0151005 0x542744119802a 0x57e00a885c824f) (w 0x1aaa0b3c015110d 0x544404171802a 0x73600a883e8347 0x1ab20e8c01510f5)) (q (w 0x5440c41db802a 0x7a600a830883c7 0x33ba0f8c01517f5 0x5459d41f9802a) (w 0x82e00a889283f7 0x1a109c0150425 0x546b14007802a 0x8ee00a83c08447)))) (q (q (q (w 0x81a11ec015070d 0x542074207802a 0x5600a8406847f 0x20a400489691061) (w 0x283c32788308493 0x1cb2126c2070002 0x924103824d0c9e 0x93632782068493)) (q (w 0x2129c0091ab9 0xe342ad80e7052e 0x8a439288ed0bca 0xfc2bd82dd0216) (w 0x924011883114f6 0x9b61c5882484bb 0x94c1b188df0001 0x20c412e82539042))) (q (q (w 0x9b212ec2490046 0x8c418825d09c2 0x13fa124c82f0492 0x2c1bc812900aa) (w 0x25fc06685cd0eda 0x3dc12981650002 0x8a41038a7b0af6 0x8a46ce84e1104a)) (q (w 0x24053800080ab 0x138441280551062 0x2653d803f0af6 0x41e88c2d0f4d) (w 0x15625881651642 0xc2053c4971955 0x181c1e18109035a 0x29c0bf841500f2))))) (q (q (q (q (w 0x20a42e68055104a 0x8a40858d5d12d2 0x193c418803f0af6 0x81c53d82490012) (w 0x18041ee400985ba 0xf6c2b78af30bfe 0x15628080008063 0x20ac126898f1061)) (q (w 0x1fd411480098012 0x240c411407985de 0x89a03cc1c900f2 0x249c1ad837d11da) (w 0x8a44ff80cd05b6 0x1e603c820705ba 0x8a403c80091045 0x2004c2ef0fea))) (q (q (w 0xfc40d1407989f2 0x42611a811a814f 0x21a07bc57b01ed 0xbdc039408785ea) (w 0x42e332878480e7 0x19208dc5ef0665 0x10bc00040658a1a 0x81e21b800082ff)) (q (w 0x2113c4270001 0x10ac0004249886a 0x4a6094800084a7 0x2091c1230001) (w 0x13ec000412b8256 0x627f800084bb 0x4c2136c4eb0a91 0x13ac00b413189d6)))) (q (q (q (w 0x90e2d68242802f 0x222137c05f0d61 0xac54b40898c8e 0x136026805084fb) (w 0xc4a028c52f0235 0xb7c0f1411b8a86 0x4b213fc477039a 0x24c4005428d9382)) (q (w 0xa46284832e851f 0x2820e5c1cb192d 0x12bc158803901b2 0x774110811506c2) (w 0x1b8c37781c704b2 0x25e40dc841d0dfe 0x13460188cb03da 0x15c42b3819d0222))) (q (q (w 0x20a441587cd0916 0x2861868ada8073 0xe40508bfd1041 0x286126812d0c92) (w 0xbfc10d871d0539 0x27bc0ec83190726 0x207c0e5835d0efe 0x19ec32788210662)) (q (w 0x20a4050864717fa 0x93401c86a50c32 0x39c3344039825a 0x4b401c882f02ba) (w 0x2860d089c08073 0x6aa065c0cb0259 0x36616881d917aa 0xefc0c885091755)))))))) (q (q (q (q (q (q (q (w 0x159c2b485bf0296 0x76412c873501b2 0x12bc24f8aa905a2 0x45616780e78c92) (w 0x11342ad850906e1 0x1bfc0e3818b0a56 0x159c2b281a10372 0x6ae14d82950532)) (q (w 0x7b6096852b0abd 0xac400f839d02d5 0x7b412083d90e06 0x3ec2b8856f034a) (w 0x6ac2df861d0c42 0x4b414c82950536 0xa3401c80231056 0x9345c08196803f))) (q (q (w 0x155452c40fb8b52 0x2d7c31383410aae 0x6443238257068a 0x55c0c3872f0316) (w 0x16fc2e080fb0322 0x9340cb8665025a 0xa3401c80231056 0x1c3c03140fb803e)) (q (w 0x155c2aa825709de 0x117a031c4470316 0x4d40308109114a 0x84463783290656) (w 0xd6c18783311042 0x18c1cb839907d6 0x18a41d88485088e 0x3ec2b381110aca)))) (q (q (q (w 0x19942c3812d003e 0x8c415824d032e 0x7e14686470072 0x20ac00f85f11775) (w 0x10c200fc0390046 0x16bc0c8824b02ae 0x141414840398b62 0xed42f5864480c7)) (q (w 0x36a07dc49104ce 0x71c1aa84d9164a 0x36e25386ff0e06 0x4260e885ab0345) (w 0x8fa088c3df1641 0x42608481850d4a 0x97209ac3470671 0x7420b5c93300ee))) (q (q (w 0x65e008818592d2 0x1a220d5c4e111e9 0x53c4f341ed8476 0x11f412e8ddd14ce) (w 0x86e50084551666 0x86c049836303d9 0x4433f84cb098e 0x27846d8825c83db)) (q (w 0x354c00042219402 0x2a54049423b80f2 0x2d440e8423f8022 0x92e008809306c6) (w 0x802084c109032d 0xe8c49f42018a2e 0x95c38785950da2 0xcb41428066849b))))) (q (q (q (q (w 0x99e476801080cf 0x2146c41700f1 0xc1c5a842918256 0xa56095825c8527) (w 0x1e214bc1230001 0x284c096429982fe 0xa9e0bf8060853b 0x167a155c59f0ba2)) (q (w 0x81c2cf42a7854e 0xb1452e812a858b 0x5fc2d242cb8246 0xb4e6338070859f) (w 0x1e412e88c50e2d 0x99633b867b04ca 0x3102118c5250461 0x117405142d782da))) (q (q (w 0x1df40ed81fb0cee 0xb7e1a38b888147 0xb8611e82e30369 0x1a0417fc1950d12) (w 0xc265cb8092860f 0xac16e82df060d 0xb8c2088842860f 0xc1c01582e10efa)) (q (w 0xc461ac802a861f 0x84c04982c90635 0x43c19882df039a 0xb7416081bd0152) (w 0xc445c183c5019a 0xac13f80c50996 0xb844d8812c8057 0x42015c30f0056)))) (q (q (q (w 0xae187802b060e 0x76c07c859f03d9 0x403c867702f6 0xd1c5c18b3308ba) (w 0x7b616e82bf0996 0x40b0801b0119 0x49c0fd8b330476 0x40c17581e3018a)) (q (w 0x6e16e81ed018a 0x1cf20b0c0110042 0x193c0b041ed869a 0xf1c5c141618056) (w 0x8ea109c2bf0996 0x9fe33d88c5068e 0xf24046817f0495 0x8413f81db0bae))) (q (q (w 0x4410980c700c2 0xac16e81ed0c9e 0x3fc5c1424b82c2 0x40c062833909c2) (w 0x58412581e305d6 0x2a5400840ff8056 0xd1c049802b0c9e 0x92e0ed867a82c3)) (q (w 0x19fc02e88f70c9e 0x131a0b0c02b02c2 0xafa109c213024e 0x5845c18061018e) (w 0x40c17581e303da 0x6a0b0c02b05ba 0x3840ac8131025a 0xf1437080910152)))))) (q (q (q (q (q (w 0x6f417984cb0e52 0x33416381eb0efa 0x2e0c09a80ed01fe 0xac19c8287069e) (w 0x99a00dc161018a 0x313c16d864f06b6 0xa1c19c82610036 0xb7407f80cd02c2)) (q (w 0x70469b401b8056 0xafc15e80c700c2 0xac16e8b830672 0xc9c01540918036) (w 0x3fe1e3849881c3 0x2032098c2ed1039 0x19da09ac2ed152a 0x21c10780df0c6e))) (q (q (w 0xe3c01481e1037a 0x201a014c03d024e 0xbbc01ec7f912b6 0xbbc4768806810f) (w 0x89c074825c81bf 0x1743f080870476 0x9b40c1800a810f 0x1741298425002e)) (q (w 0xff410b867a802f 0xebc0ed82a907f6 0x78403880170792 0xd6c04382db191a) (w 0x1740cc805f01be 0x84c01483c70986 0x6c0708d370122 0x76a00bc2dd0056)))) (q (q (q (w 0xd1c046867b11ee 0x193c00b809100ba 0x244c0e640178056 0x7345e581028037) (w 0x6c0088029825a 0x68c522815e8057 0x9bc03040879922 0xac062808701fe)) (q (w 0x4464881d10192 0x234184401b8036 0x6c64885cd0022 0x2ad401481da8057) (w 0x132a014c02b0036 0x1af40e1801916e6 0x25bc02d80c5013a 0x4b200cc77d0cfe))) (q (q (w 0x2e0c07f815f1366 0x76c01480c50032 0x66015801b156a 0x65a00dc17f0475) (w 0x17a400840299922 0x8f401481a30c9e 0x19fa014c1d10032 0x193c0ed402b8b9a)) (q (w 0x64014802b156a 0x132c59983ec8053 0x21e327823e8057 0x21a048c0c501fd) (w 0x6600c8029068e 0x283a014c0411099 0x14a46a540419a62 0x16a44d381fa810f))))) (q (q (q (q (w 0xec40fd409d8cfe 0x34e415680d88193 0x16a406740d9909a 0x33e33f896f018e) (w 0x6fc16181c10445 0x237c08640df8586 0x3a608a86dc81c3 0x3fe11d82210985)) (q (w 0x352a086c8f70cfd 0x43412541158a5e 0x9720acc0c7021b 0x2ac20afc0011402) (w 0x5660ac867f0b52 0x138435e81b102e9 0x18a44004161818a 0x91c1f585570326))) (q (q (w 0x1ffa0bac50906e2 0x30e40ba41bf8e0e 0x6fc2c9890b09da 0x96c0878727087a) (w 0x2ac602832b0432 0x9d406d41758b52 0x1ce424785930b16 0x11845ea81b90e0a)) (q (w 0x5d41ad812f0876 0x2ac2d481bf0aca 0xab407440db825a 0x36c014827d115e) (w 0x16a40968567037e 0x5c25881eb0156 0x2740a08c9107d2 0x7a4617402982b2)))) (q (q (q (w 0x56432785a90052 0x37c2ef40298cfe 0x27433f84cb078e 0x193c01481591922) (w 0x33c04e816102b2 0xab41ae80e68053 0x33e5e587f8813b 0x201a06dc0ff098d)) (q (w 0xcc400c88ed159e 0x37e0148347032a 0xb601680c90d69 0x33a064cd391099) (w 0x129c58b40cf86ba 0x64c3fb89ad0312 0x27e403140e7872a 0x6d44c084a7042a))) (q (q (w 0x3240c98399019e 0x4b464880e7157a 0xd1c198801701be 0x34410f40638052) (w 0xd8c12b870f0042 0x131a010c36d06d6 0xf200dc0db0036 0xf5c1b740cf928e)) (q (w 0x149456f89ad07a6 0x36e429886106be 0x66c067803d022a 0x842388a2481bf) (w 0xf406d8021941e 0x6c06f8587019e 0x5c093838f0336 0x2e0c21e83470662))))))) (q (q (q (q (q (q (w 0x64c40340db8052 0x37e1ca833b16a2 0x34416d828b13ad 0x2b140c980f5019a) (w 0x454403885306be 0x1c40cd80df06b6 0xae411d817f04a6 0xcc400b84cb0156)) (q (w 0x36c1e38063068e 0x13d2038c0291706 0x14943248417062a 0x214c00384a70792) (w 0xfdc2af40cd822a 0x129c292819313f2 0x214c30c835f158a 0x161c55a802103b6))) (q (q (w 0x5c067803d019a 0xfa421e83470662 0x1c40148b8301b6 0x214a010c0630c9e) (w 0x148c3de88430026 0x132c2eb821b00f2 0xcc400b80a30036 0x84062843d068e)) (q (w 0x65407080291706 0x167a01ec029068e 0x1e4000817b041a 0x76c07085d302fe) (w 0xd1c0ca803d156a 0x10a01ec0291706 0x27d408282db03fa 0x1e40a987e100ee)))) (q (q (q (w 0x132c2eb821b02be 0xd3c1a380a30036 0xa45c18091018a 0x8401e82f7050e) (w 0x129c0438cb48037 0x2441a3801b0a4a 0x6e0148b830042 0xa1c00d85d30055)) (q (w 0x2440628347007a 0x6e0148b830042 0x21140a6803901f5 0xae0c5884d1096) (w 0x129c60489350471 0x10f4292802b025a 0xae0488395025a 0x244015802d0191))) (q (q (w 0x20cc08f88448057 0xb60968525109a 0x2ccc1f68057045d 0x149425380c503f6) (w 0x2b7c65b8c95025a 0xd1c01585d3025a 0x84048801b1922 0xa419880191706)) (q (w 0x26cc41a4017802e 0x5c096802d06ba 0x24400d8c91068e 0x193c0148b830042) (w 0x16c01240178036 0x9200cc96f023a 0x640aa834900fa 0x169200cc4c7161e))))) (q (q (q (q (w 0xde40c1401b9666 0x7542f084290016 0x302c58784c116b6 0x2010c67f0696) (w 0x5540a784cb1666 0xa66b48d08804b 0xa2015cc431045 0x76c14182650a46)) (q (w 0x76c14180070082 0x7600b801c8053 0x24a016c2cd000d 0xf3c016403994a6) (w 0x5540a784cb1666 0x7433d8677114a 0x49a00ec02903b6 0x57c26584c30186))) (q (q (w 0x57c26140298246 0x1a22016c127161e 0x15c201ec229049e 0xc42ce40418d06) (w 0x724020868518ae 0xb1c476835b05b6 0x130c07e8101007a 0x1a12016c02d01da)) (q (w 0x2ccc03c85230e5a 0x6ba016c017005a 0x27c31f403d83c2 0x26ac01e404184aa) (w 0x1dc07c84010082 0xc94094812b0a46 0x297c22c80790646 0x132c1d88b3302be)))) (q (q (q (w 0x23dc0868c0b005a 0x5c015801d0052 0xae00b83528053 0xa600b80291061) (w 0xb616581290419 0x2d201ec17f0002 0x1164520823307c6 0x2d6c26181831666)) (q (w 0x49c0a88b0f17da 0xa3a020ca6f0172 0xc941f180a90906 0x2ccc22c8a410466) (w 0x10426384cb024e 0xd6c2f28a6f01ba 0x10601e88df141e 0x9b402089b310c1))) (q (q (w 0x19fc605834b007a 0x7400b80290b9a 0x7400b8d5c803b 0x302c1e381de803b) (w 0x148c12e8123021a 0xf46054029802e 0xa0c0ed85cd0cfe 0x434091832a8083)) (q (w 0x2c3c03e816a8087 0xd2c1e381ab0996 0x10400b80431816 0x302c061810c8083) (w 0x10e27081ab098e 0x74014896d0081 0x1064b488288053 0x125c0cc80210995)))))) (q (q (q (q (q (w 0x19fc605834b078e 0x76c02180190b9a 0x9b401580410506 0x660148017003a) (w 0x6400ec0171061 0x642978c608033 0x246200cc01d002e 0x6200ec1910a12)) (q (w 0x2dda00bc017003e 0xa9a00cc0f3014a 0xbf400c4021914a 0x661a38be9057a) (w 0x2522014c1a503b9 0x95c0e381570296 0x8402f8ddc8057 0x31641ca4021914a))) (q (q (w 0xb8c4214041872e 0xdd413d8c5c8087 0x7bc432405785ae 0x21e202dc007002e) (w 0x2f9c028405f92d2 0x1c02f805b0a5e 0x38c2898b1880a3 0x2ad4028405b97ce)) (q (w 0x1c940038ae303b6 0xdac0154051800e 0x2a24007402b86da 0x1c24387870d04e6) (w 0x3e1518069049a 0x67a02fc3f90abd 0xfe404d855f0326 0xea031cc570c92)))) (q (q (q (w 0x2a14031403b8422 0x127409e80639312 0x259c34582c7139e 0x14430c8a8b0802) (w 0x2d72038c52f002e 0x1d3203bc4bb022e 0x106c24980b30dda 0x21e17e8c7880fb)) (q (w 0xf543bc8c3907e5 0x72c0e340918c92 0x10345d8821101c6 0x1b4202bc94b00ae) (w 0x98c10e85fb0e82 0x512049c3df0516 0x67c12b8a890502 0x24c3b58279085a))) (q (q (w 0x4f432482b50566 0x21c40340938122 0x199402b813105de 0x5c436813d00a2) (w 0x24c114805790a6 0x21b40d385310122 0xfac2b34091802e 0x24443f40a38b6e)) (q (w 0x35402b409180e2 0x15e00b886d1726 0x2074544803b03e9 0xc3402b8807010e) (w 0x252c5f380510cca 0xf7c4bf809b027a 0xee00b886d1642 0x62c06a80a300d9))))) (q (q (q (q (w 0xec429809317f2 0x69c324897f0136 0x5c436894b17ce 0xee038809110fe) (w 0xf442bd803f18e1 0x3ac59083b11546 0x201c4218073034e 0xb7409882ef05c6)) (q (w 0xec00b886d00a2 0x1c4418809100e2 0x13bc03e85588077 0x18642928be71302) (w 0x12ec04b8503093e 0x140c55784030c92 0x21fc028803b093e 0x65c00b807110da))) (q (q (w 0xfe39184928077 0xc5c37c849f00ed 0x15e28185290116 0x20da036c5cd0119) (w 0x2f8c09240718406 0x1b45c740738c8e 0xa5203bc0510076 0x179429182c5035a)) (q (w 0x93c2e686870d12 0x1f601d805100ee 0x192440f830105a1 0x243f48c5711e2) (w 0x1dc03e819500e2 0x1b44184009802e 0x15a41de85ca80e3 0xa2418587530ace)))) (q (q (q (w 0xdc41a8856680ef 0x64419a839480fb 0x1dc542807c810f 0x2fc3bf81d9010e) (w 0x1c40ca8853081a 0x24436884305c6 0x14430c80170cca 0xa5a004c03b0b0e)) (q (w 0x8b400580610492 0x302c195832d06f2 0x1734016803d03aa 0x173414c8ddc80e3) (w 0x377402e802080ef 0x173434285e50043 0x23b41b188210a5e 0x14401d800900e2))) (q (q (w 0x862e680208013 0x84106817b0001 0x17346ee807702fe 0x24418803b00a2) (w 0x82c344823d0003 0xe2004c0010022 0x14401d800900e2 0x411e80010022)) (q (w 0x2603986488003 0x86028806d0075 0x5944ad808d108d 0x14401d85cd002e) (w 0x2541dc40398002 0x2d742ac84630842 0x214c5fc852509de 0x161c54283b70042))))))))) (q (q (q (q (q (q (q (q (w 0x127c25c8a9b0076 0x5c01c886d0a06 0x15c41240218002 0x5c010800112b6) (w 0x1ed2000c0211062 0x1d2413480590dd6 0x100c25c8073076e 0x25dc61c87790c92)) (q (w 0x20f424f85031536 0x3324408402190ce 0x5c4328a030032 0x1d44234019811a) (w 0x20dc4b881b10032 0x4096802110ca 0x2ac54d4019802e 0x644b881b117d2))) (q (q (w 0x5c000812d0042 0x12c11282408073 0x20cc0a684190077 0x127c2d586b50072) (w 0x409680210032 0x243a04039802e 0x19c08784f30842 0x12e40898be9076e)) (q (w 0x2a6c28183470156 0x127c01c883b1096 0x4b401080190806 0xea004c0170002) (w 0x16ac32482b504c6 0x140c25c83b70226 0x24d441d4039893e 0x127c0048bf90072)))) (q (q (q (w 0x409680210032 0x32440004009802e 0x193c00040098012 0x2f2010c0090033) (w 0x14944be87fb0182 0x25bc00b8001025a 0x69c04685a9068e 0x5c00080210d02)) (q (w 0x4b201cc017106e 0xee01c80010a06 0x15c4375861b007d 0x236457882310166) (w 0x2f2c56f8973003a 0x25dc2b3849f0a4a 0x7624f84bb0806 0x2f9c57889d9008d))) (q (q (w 0x7441e81b50226 0xedc0558be90362 0x100c25c84bb044a 0x8c096849f0076) (w 0xe601c80010042 0x20dc42382e30139 0xee011812d10ce 0x8409680170a06)) (q (w 0x90201fc0390002 0x36408980490832 0x89424f84b9003a 0x4096802305c6) (w 0x2f9c5788138803b 0x20cc5fc81b51302 0x12e425d83b7003a 0xec000812d093e))))) (q (q (q (q (w 0x40108017007e 0x263200cc0190072 0x33fa00ec811005e 0x140c24f8347117e) (w 0x409680170232 0x25f408181770032 0x5c08c849f039a 0x8f400c8001025a)) (q (w 0x6dc02d40218032 0xac415782590ace 0x9642e0805a805f 0x257c15882af005e) (w 0x2401181a30222 0x73411e802103c6 0x6400080170232 0x400f80010c9e))) (q (q (w 0x2600e88368003 0x5e03c82070529 0x660918a330059 0x17f200ec9390b3d) (w 0x7431d402186d6 0xb62e18c18803b 0xbe204899701c5 0xcfc38f81430cd9)) (q (w 0x2b9461a844100d2 0x31141f380408073 0x3401c81f706da 0x15201ccc351836) (w 0x173c01e403b8492 0x315c6e58440807b 0x4417803f801a 0xf2a00fc01f1062)))) (q (q (q (w 0x442840418b92 0x12e000881a808f 0x222a028c00110bd 0x444140578002) (w 0x16e000886a80b3 0x59a02ec0011009 0x442040678002 0x1b6000817080d3)) (q (w 0x73a038c00110f9 0x41ab40778002 0x1f60008ce880f3 0x340a043c0011b2d) (w 0x465d408b8002 0x2460008616811b 0x7fa049c0010cb5 0x468d40958002))) (q (q (w 0x276000825e8137 0xa92051c001056d 0x410240a58002 0x2ae00081208153) (w 0x5a2059c00102b5 0x404140b58002 0x60008b1e8107 0x26c03b891300c5)) (q (w 0x162a031cae5011a 0x2cfc2214077851a 0x14408d80308173 0x4dc48c4031811a) (w 0xd1205ec90b135a 0x7644c582d501a6 0x3060e28064817f 0xbe61a8b07005d)))))) (q (q (q (q (q (w 0x1fa061c04104ad 0x1fe11b8087060a 0x191c1b38afb15dd 0xf8446c857509ba) (w 0x1bdc1af827704ae 0x1df41ed8860810f 0x2bfc2a9880715e6 0x10407186f1010e)) (q (w 0x236c0098b3f158a 0x30cc4738451066e 0xfc429801f001a 0x1d6c04c82088027) (w 0x147c46c804101c6 0x4c0d3886d17f2 0x23e461982f9001a 0x214c19b88e708a2))) (q (q (w 0x2345294013807e 0x4c01fc04700ae 0x21e0b7812c8027 0x32600980230026) (w 0x1a2066c1070ff5 0x11c096864f00ea 0x1d606480478026 0x1d409685070fc9)) (q (w 0x1df400f40138026 0x4e009804680eb 0x1de425f8bbf009d 0x210c551886d001a) (w 0xbc440340478152 0xc402b404f903a 0x182064c2c701da 0xa1c03c81c1004a)))) (q (q (q (w 0x9600f877d0672 0xbbc4038a950ff1 0x96009802500f3 0x239a03cc0790025) (w 0x1fa067c8530152 0x171c61a8ae50172 0x1fe06782370b92 0x321419c4025804a)) (q (w 0x1fc012801f00f2 0x4d40094025807e 0x9600980250262 0x1a201fc2ed0095) (w 0xbfc021407985c6 0x7a012c0250026 0xbbc12240438176 0x2e6327802480ff))) (q (q (w 0x2ee00f8c510cd5 0x4b4009816f00f1 0x2e40128023004a 0x1e414e8024819f) (w 0x33c05385bd0026 0x4e00980b900f2 0xe341b6836b00bd 0x14bc01c86891836)) (q (w 0xf4085402590da 0x7c0098331168a 0x2c291803a80bf 0xcac1ad83790d12) (w 0xa4a005c0130032 0x1474006803b95ca 0x17c005813f0122 0x5e404b8c1c80f3))))) (q (q (q (q (w 0x1724324894d03ce 0x2a40d3809d187e 0x3dc01280ed00f2 0x1df41f481eb0c32) (w 0x1df43b24079803e 0x81c05b40a7803e 0xe240b9805502fa 0x17c142832b11e6)) (q (w 0x643be807905fa 0xb3a05bc01f0026 0x8d408e8b450b9e 0x4c00c80b70173) (w 0xdc44b140b7803e 0x3417183690876 0x147c28e81810122 0x29c05b815d027e))) (q (q (w 0x7c03c877d03d6 0x166c02182aa814f 0x1cc4af4043840e 0x30fc5c685c702f2) (w 0x2a4421886d013a 0x7c3be8079014e 0x57c1e2812a80e7 0xf345a2803d0996)) (q (w 0x1e600f80c50672 0xbec053c30513a1 0x306c18e8c57186a 0x2a05bc855001a) (w 0x4c00c81d500be 0x7c0de81f28017 0x4fc6298090819f 0x1bc005801f01a3)))) (q (q (q (w 0x1cc17e801300f2 0xf40b14079803e 0x4c5c48331168a 0x10a069c01f05fa) (w 0x1a1c02a817d0bca 0xcac1ad88f30712 0x6402f832d050a 0x6405c40438026)) (q (w 0x4c0218055803e 0x258c228837080bf 0x24417183690876 0x4fc19f833d0302) (w 0x2e602f815d0cd6 0x21b45ca833f008d 0x1cc03c80d30172 0x18a023c1eb01da))) (q (q (w 0x18e046868906d6 0x1df402d80570c32 0x23b2039c0c9003e 0x1ce02b80730146) (w 0x41c0124047808e 0xfa40f5861901da 0x9600f80470efa 0x1e608380b710d9)) (q (w 0x7c17e8c851711 0x3b408380b68173 0x9601280470172 0x41c1988b8910d9) (w 0x3b401285070cda 0x1cc00f804705fa 0x306c0538440804b 0x204462b8dc9160e))))))) (q (q (q (q (q (q (w 0x29e00580d0808f 0x2de00f82f700ea 0x11c02f815d1255 0x9403a80b700bf) (w 0x129c0068036816f 0x9ec3418a130a0e 0xde05b88df141e 0x158c0d982890971)) (q (w 0x38c3638747004e 0x2e343368c3f0082 0x306c054886d013a 0x20740988075004f) (w 0x9430c80ed006e 0xcc402a8162806f 0x4c17b83390f1e 0x94072801f018a))) (q (q (w 0x20740988026813b 0xbdc053402781da 0x1864012809d004e 0x274013805f003e) (w 0x132a013c0250c32 0x19ac2d4815d0036 0xa1c19c893d0662 0x101200dc01f018a)) (q (w 0xdc013801b1886 0x179400e409d804a 0x284c4c6813f0b52 0x27440e88430a0e) (w 0x9c00d806d013e 0x9c03c8025006e 0x204200ec0ed006e 0x96286850f005e)))) (q (q (q (w 0x7a00ec01d00e5 0x8c043402788a6 0x2141f9402f803a 0x192461c82b115be) (w 0xbc0388069094e 0x74011864f025a 0x15d41ce80f0803b 0x1a544b18a470562)) (q (w 0x1924408883710ca 0x19a4286850f0a22 0xbd400f402f82ba 0x1b615f801e806f) (w 0x7a039c2bd003d 0x31c00f4079818a 0x21e5a2801e810b 0x7a04ec1f1003d))) (q (q (w 0x79400f409f83f6 0x2de19c801e814f 0x7a05cc73d003d 0xb4c00f40c5879a) (w 0x5fc1e28290803f 0x1f433685070996 0x1e400e8027018a 0x4c05b80870662)) (q (w 0x9c03a801a804f 0x1c29782e88037 0x11140c74027825a 0x4ec37e825109de) (w 0x2f43368525094e 0xc342838a131216 0x6c01380798026 0xe2c570401b803a))))) (q (q (q (q (w 0x4b400e80070036 0x172417d401b80f2 0x9ec5d98178804f 0xf7c301812504e2) (w 0x74c3b0857508e2 0x17242e380350f2a 0x161c40b883d0066 0x6841b8403380fa)) (q (w 0x21b4121886480f3 0x1d4018800680fb 0x6c00e80ed025a 0x1d401840b7858e) (w 0x6c02b82c701da 0xa42b840318c9e 0x90438586490126 0x26c1508c5703ae))) (q (q (w 0x16c163805903d6 0x4b402b801d0062 0x158c40440298036 0x1b240a581470776) (w 0xa8462b8241038e 0x12c14d81d70136 0x4b402b8029007e 0xc402d805901da)) (q (w 0x2014c01b003a 0xc632780570a72 0xa6014801b003a 0x15c42b3819d03b9) (w 0xb1c00d801d0126 0x25201fc1eb0052 0x904385803f0126 0x26c47581d718ae)))) (q (q (q (w 0x1640968057016e 0xc400d8029003a 0x2372014c01b003a 0x16409680570146) (w 0xc600e801b0052 0xb9401fc28b07a9 0xabc158807500b6 0x12415d864900a2)) (q (w 0x74014806900b2 0x6e018801b094e 0x18419580851615 0x29c01e8019010e) (w 0xe200ec0130036 0x6c00e8c2b00fe 0xa61a1815d03d6 0xf52018c2ef0071))) (q (q (w 0x35c15782b10266 0x1d8404c864f107a 0x235c10a82ef006a 0x20042e484a70c92) (w 0xa4340812d0046 0x16f40ae85870036 0xf1452b80ae8053 0x21400f8a3500c2)) (q (w 0x33c05c806d002e 0xfa41df4017806e 0xdc40938737000a 0x15942b3808f02f2) (w 0x524258801b001a 0x146400fc6690cd6 0xa601481eb0cd2 0x159c00680a106e1)))))) (q (q (q (q (q (w 0xd633485110a1e 0x21b201bc4210111 0xc600d87fb0062 0x79c4bb88d90101) (w 0x201c0548303171a 0x1864018800b034e 0xe60f580290036 0x1bf4032846f006d)) (q (w 0x1411586490e86 0x113c0358053031e 0xcf425c8669015a 0x2f6c5ef80cd187e) (w 0x4c18684a70a1a 0x79c0dd40058036 0x270c10083e9171a 0x201c05488430326))) (q (q (w 0xe4021806f034e 0x1864018800500aa 0xa42c381eb0026 0x23ac01340058036) (w 0x12743348c2b18ae 0x2b8428a8ae1187e 0x1922002c029000a 0x79c006856700f2)) (q (w 0xc4013c149053e 0xa40f586690cd6 0x19a2018c00502ba 0x186403e87b9004e) (w 0x7ac002815d0062 0x2fc5b140058052 0x340ab83710342 0xb448485670a22)))) (q (q (q (w 0x1fec4338a0705de 0x8c09681eb0036 0x302013c029000a 0x1d0c37e8945073e) (w 0x19a42278053031e 0x12e419f833d17b6 0x1434009830d0cda 0x161c0138029893e)) (q (w 0xd2013c005025a 0x9c09681eb02ba 0xb640394005800a 0xcb4195893d013a) (w 0x6601e8019010e 0x9e00980050826 0x9c002800b00bd 0x9601280448017))) (q (q (w 0x257c1db809703e9 0x30fc09e8b6d1ba2 0x201c0548caf129a 0x9c005886d103a) (w 0x2e002801b1a6e 0x277456e88d70185 0x2c405680f10ace 0x25d44a683bd076e)) (q (w 0x2074403804f0a1a 0xb600d800510da 0x204460d802505cd 0x129c01680290ff6) (w 0x1400d80270016 0x30d403d400b8b0e 0x64c62b8c3d11f6 0x34dc00d8245000e))))) (q (q (q (q (w 0x1e00580050036 0xefc00186d90351 0x1cdc00f83e90366 0x5e40c3809f058e) (w 0x2ec22883b103d2 0x52419e85650ace 0xc3425886690cd6 0x1c0ae80050036)) (q (w 0xec02340038026 0x19ac19e86690122 0x9aa005c00502ba 0x19a4048800b1296) (w 0x2e001800702ba 0x23640ab877704ad 0x69c28e8c99096e 0x2074403856510fe))) (q (q (w 0xcf40a4800b10da 0xc69b86690cd6 0x1c0ae80050036 0x1e454809c8007) (w 0x2e327866b0662 0xc011815d000a 0x7c253802e803f 0x4b400280230c9e)) (q (w 0x193c019401f8006 0x7c09686810b7a 0x14001801b1a6e 0x2e00180050016) (w 0x2c5098029140d 0x7c001812d0b0e 0x143400380088017 0x193c3dc86690662)))) (q (q (q (w 0x1400f800b02ba 0x62001c003025a 0x2d2002c013003a 0x6c29480b307d2) (w 0x8c002861900ae 0x30d457284090e8a 0x14001802300ae 0x2d440b6800e800b)) (q (w 0x15c461a80ab15ca 0x15c04589150d0a 0x1c4009830d025a 0x283a003c003000a) (w 0x2600180570116 0xf54158821507e5 0x1742538649055e 0x193c03480030036))) (q (q (w 0x1403880070012 0x23434240058006 0xfa003c0570126 0x192402482af0562) (w 0x193c253821500d2 0x4b402c801b00ba 0x160018005000e 0x15c002806300b5)) (q (w 0x3d2003c6190006 0xac0c680b109aa 0x240457280a5009a 0x15c0008093120a) (w 0x16c177800700b2 0xc00d805d000a 0x2a6c28180ee8003 0x1402d8001025a)))))))) (q (q (q (w 0x600d800300ba 0x24940e8400380ce 0x1e000823e800b 0x61401e8087002d) (w 0x1c48981cd0002 0x742004c0010022 0x400a810900ee 0x2400c81d10942)) (q (w 0x1e00080070022 0xa004c0010105 0xa0409f400b801a 0x400181190016) (w 0x2c01082568017 0x240e88c5715ca 0x1e0008011000e 0x104004cc5704ad))) (q (q (w 0x55c004400b8006 0x2600185110a1e 0x19a4336833f0015 0x342ff86010012) (w 0x40088a0f0006 0x8c0024007800e 0x4003812d0a0e 0x40d140058006)) (w 0x32c0fc4007800a 0x1c00280030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h2 h26 h32 h43 h44 h48 h50 h51 h52 h58 h59 h61 h64 h110 h114 h123 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u112 := (R u48 Z2435 48)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464319 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,Z1837,(R u51 Z2824 51)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4162,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R u71 Z2004 71),Z3211⟩,⟨Z569,Z1417,(R (R Z2328 u105 105) u125 125),Z3489⟩,⟨(R u71 Z732 71),(R Z1581 u96 96),(R (R Z2695 u114 114) u115 115),Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4049 u26 26),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),(R Z1875 u5 5),Z2875⟩,⟨(R Z391 u137 137),Z1193,(R u57 Z2072 57),(R Z3261 u125 125)⟩,⟨Z613,(R (R Z1454 u61 61) u157 157),Z2354,Z3553⟩,⟨(R u1 Z800 1),(R u1 Z1649 1),(R (R Z2748 u113 113) u125 125),Z3952⟩⟩,⟨⟨⟨Z188,Z4075,Z188,Z188⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2909⟩,⟨Z459,(R (R Z1319 u89 89) u122 122),Z2158,Z3327⟩,⟨(R u6 Z647 6),(R Z1506 u26 26),(R u43 Z2399 43),Z3665⟩,⟨Z882,Z1720,(R u50 Z2766 50),Z3980⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4112,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),Z1958,Z3095⟩,⟨Z495,(R u32 Z1381 32),Z2264,Z3386⟩,⟨(R u7 Z695 7),(R u32 Z1537 32),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3824⟩,⟨Z926,(R u51 (R u43 Z1763 43) 51),(R Z2804 u114 114),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z987,Z1845,Z2836⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4166,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u48 Z2019 48),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z577,(R Z1426 u96 96),(R u48 Z2333 48),Z3498⟩,⟨(R u48 Z746 48),(R Z1585 u96 96),Z2704,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,Z1881,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1213 u96 96),(R u57 (R u43 Z2078 43) 57),Z3301⟩,⟨Z622,(R (R Z1476 u89 89) u125 125),(R u48 Z2385 48),Z3581⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),Z2753,Z3962⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4081,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1071 6),(R u6 Z1920 6),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z468,Z1328,(R (R Z2167 u105 105) u122 122),Z3353⟩,⟨(R u6 Z653 6),Z1516,(R (R Z2429 u107 107) u112 112),Z3691⟩,⟨Z898,(R Z1742 u114 114),(R u50 Z2771 50),(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4120,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R u7 Z1968 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z525 u107 107),Z1385,(R (R Z2274 u107 107) u112 112),Z3415⟩,⟨(R u7 Z703 7),(R u32 Z1541 32),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3868⟩,⟨(R Z950 u115 115),Z1799,Z2808,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1849,Z2847⟩,⟨Z368,Z1163,(R u48 Z2028 48),(R u123 Z3243 123)⟩,⟨Z581,Z1431,Z2339,Z3519⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1601 32),(R (R Z2724 u61 61) u181 181),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4062 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,Z1889,Z2897⟩,⟨Z434,(R u57 Z1232 57),Z2117,Z3317⟩,⟨(R Z630 u69 69),Z1481,(R u48 (R u43 Z2389 43) 48),Z3611⟩,⟨Z845,Z1693,Z2757,Z3972⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4088,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u6 Z1925 6),(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨(R u43 Z478 43),(R (R Z1344 u59 59) u155 155),(R u43 Z2183 43),Z3373⟩,⟨(R u70 Z670 70),(R Z1528 u96 96),(R u48 Z2437 48),Z3756⟩,⟨(R u51 Z905 51),Z1746,Z2783,Z3988⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4136,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R u7 Z1977 7),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z532,Z1395,(R (R Z2299 u61 61) u173 173),Z3424⟩,⟨(R u71 Z714 71),Z1549,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3904⟩,⟨Z957,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u51 Z2812 51),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4045,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1860,Z2859⟩,⟨(R u1 Z379 1),(R u32 Z1178 32),(R Z2059 u112 112),(R u123 Z3254 123)⟩,⟨(R Z602 u5 5),(R (R Z1450 u61 61) u157 157),(R u48 Z2343 48),Z3545⟩,⟨(R (R Z791 u96 96) u112 112),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2730,(R Z3948 u26 26)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4068,(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z1053 u69 69),(R Z1900 u69 69),Z2905⟩,⟨Z451,Z1307,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u6 Z638 6),Z1490,(R u43 Z2394 43),Z3639⟩,⟨(R (R Z866 u2 2) u26 26),(R u50 Z1705 50),Z2761,Z3976⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4108,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),(R u70 Z1944 70),(R u123 Z3085 123)⟩,⟨Z486,(R u123 Z1355 123),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3380⟩,⟨Z686,(R Z1533 u96 96),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3818⟩,⟨(R u51 Z913 51),(R u51 Z1752 51),Z2794,Z3994⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4158,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u71 Z1997 71),(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z552 u44 44) u140 140),Z1405,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3443⟩,⟨(R u71 Z726 71),Z1572,Z2691,Z3912⟩,⟨(R (R Z976 u52 52) u148 148),Z1828,(R u51 Z2818 51),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4029,(R u1 Z16 1),(R u1 Z16 1)⟩,Z984,Z1839,Z2830⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4163,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),Z2005,Z3231⟩,⟨Z573,Z1421,(R u48 Z2330 48),Z3491⟩,⟨Z735,(R Z1582 u96 96),(R (R Z2696 u114 114) u115 115),Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4051 u26 26),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),(R Z1876 u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z396 65),Z1196,(R u57 Z2074 57),Z3291⟩,⟨Z616,Z1457,Z2382,Z3555⟩,⟨(R u1 Z804 1),(R u1 Z1653 1),(R Z2750 u125 125),Z3956⟩⟩,⟨⟨⟨Z189,Z4076,Z189,Z189⟩,(R u6 Z1065 6),(R u6 Z1914 6),Z2910⟩,⟨Z460,(R (R Z1320 u89 89) u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3328⟩,⟨(R u6 Z648 6),Z1512,(R u43 Z2401 43),Z3670⟩,⟨(R Z894 u114 114),Z1721,Z2767,Z3981⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4114,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R Z3104 u122 122)⟩,⟨Z501,(R u32 Z1382 32),Z2265,Z3388⟩,⟨(R u7 Z697 7),(R u32 Z1538 32),(R u50 Z2560 50),Z3825⟩,⟨Z929,(R (R Z1796 u107 107) u115 115),(R Z2805 u114 114),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,Z1846,Z2840⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4167,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u48 Z2022 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z578,(R Z1427 u96 96),Z2334,Z3501⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1590 32),(R (R (R Z2721 u49 49) u61 61) u181 181),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z1883,Z2890⟩,⟨Z421,(R Z1214 u96 96),(R u57 (R u43 Z2080 43) 57),(R (R Z3313 u96 96) u112 112)⟩,⟨Z625,(R (R Z1477 u89 89) u125 125),(R u48 Z2386 48),Z3598⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),(R u50 Z2754 50),Z3969⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4085,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),(R u6 Z1921 6),(R u123 (R u121 Z3026 121) 123)⟩,⟨Z469,Z1334,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3357⟩,⟨(R u70 Z661 70),Z1517,(R (R Z2430 u107 107) u112 112),Z3692⟩,⟨Z900,(R Z1743 u114 114),Z2777,Z3985⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4121,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R u7 Z1973 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z526 u107 107),(R u32 Z1392 32),Z2276,Z3417⟩,⟨(R u7 Z704 7),(R u32 Z1543 32),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3897⟩,⟨Z951,Z1800,Z2809,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1850,(R Z2855 u115 115)⟩,⟨(R u1 Z370 1),(R u32 Z1168 32),Z2034,(R u123 Z3244 123)⟩,⟨Z590,Z1434,(R u48 Z2340 48),Z3521⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R (R Z2725 u49 49) u61 61) u181 181),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1890,Z2898⟩,⟨(R (R Z442 u2 2) u26 26),(R u57 Z1234 57),Z2122,Z3318⟩,⟨(R Z631 u69 69),(R u32 Z1483 32),(R u48 Z2390 48),Z3613⟩,⟨(R u50 Z849 50),(R u50 Z1696 50),(R u50 Z2758 50),Z3973⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z4089,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R Z1079 u150 150),(R u70 Z1935 70),Z3052⟩,⟨Z480,(R (R Z1345 u59 59) u155 155),(R u43 Z2185 43),Z3375⟩,⟨(R u70 Z673 70),(R Z1529 u96 96),(R u48 Z2439 48),Z3810⟩,⟨(R u51 Z907 51),(R u43 Z1748 43),Z2787,Z3991⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4137,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),(R u7 Z1978 7),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z538,(R Z1399 u26 26),(R (R Z2301 u61 61) u173 173),Z3425⟩,⟨(R u71 Z720 71),Z1550,(R (R (R u51 (R Z2617 u49 49) 51) u52 52) u179 179),Z3906⟩,⟨Z963,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u51 Z2813 51),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1866,Z2862⟩,⟨(R u1 Z382 1),(R u32 Z1181 32),(R Z2061 u112 112),(R u123 Z3255 123)⟩,⟨Z609,(R (R Z1451 u61 61) u157 157),(R u48 Z2345 48),Z3546⟩,⟨Z792,Z1640,Z2736,Z3949⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4072,(R Z163 u2 2),(R Z163 u2 2)⟩,(R Z1055 u69 69),(R Z1901 u69 69),Z2906⟩,⟨Z453,Z1312,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u6 Z641 6),Z1491,(R u43 Z2395 43),Z3641⟩,⟨Z872,(R u50 Z1707 50),Z2762,Z3977⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4109,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u70 Z1947 70),(R u123 Z3086 123)⟩,⟨(R u43 Z487 43),(R Z1369 u89 89),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3382⟩,⟨(R u7 Z688 7),Z1534,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3820⟩,⟨(R u51 Z916 51),(R u51 (R u43 Z1754 43) 51),(R Z2800 u114 114),Z3997⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4159,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u71 Z1999 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R (R Z553 u44 44) u140 140),Z1409,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3445⟩,⟨(R u71 Z727 71),Z1573,Z2692,Z3916⟩,⟨(R (R Z977 u52 52) u148 148),Z1833,(R u51 Z2819 51),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4030,(R u1 Z17 1),(R u1 Z17 1)⟩,Z985,Z1840,Z2834⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4164,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),Z2011,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z574,(R Z1423 u96 96),(R u48 Z2331 48),Z3495⟩,⟨Z739,(R Z1583 u96 96),(R (R Z2697 u114 114) u115 115),Z3934⟩⟩,⟨⟨⟨Z88,(R Z4052 u26 26),Z88,Z88⟩,Z1032,Z1879,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z399 65),Z1202,(R u43 Z2075 43),Z3292⟩,⟨Z618,Z1462,(R u48 (R u43 Z2383 43) 48),Z3559⟩,⟨(R u1 Z806 1),(R u1 Z1655 1),(R (R Z2751 u113 113) u125 125),Z3957⟩⟩,⟨⟨⟨Z190,Z4078,Z190,Z190⟩,(R u6 Z1067 6),(R u6 Z1915 6),Z2911⟩,⟨Z463,(R Z1321 u122 122),(R (R Z2165 u105 105) u110 110),Z3351⟩,⟨(R u6 Z650 6),Z1513,Z2422,Z3689⟩,⟨(R Z895 u114 114),Z1724,Z2768,Z3982⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4118,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R u7 Z1965 7),Z3158⟩,⟨Z503,Z1383,Z2269,Z3390⟩,⟨(R u7 Z700 7),(R u32 Z1539 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3854⟩,⟨(R Z947 u115 115),(R (R Z1797 u107 107) u115 115),Z2806,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,Z1847,Z2841⟩,⟨(R u71 (R u70 Z344 70) 71),(R u71 Z1156 71),Z2023,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z579,Z1428,Z2335,Z3505⟩,⟨(R u32 Z751 32),(R u32 Z1593 32),(R (R (R Z2722 u49 49) u61 61) u181 181),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4060 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1884,Z2892⟩,⟨Z425,(R u57 Z1229 57),(R u57 Z2081 57),(R (R Z3315 u96 96) u112 112)⟩,⟨(R Z627 u69 69),(R (R Z1479 u89 89) u125 125),(R u48 (R u43 Z2387 43) 48),Z3602⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),Z2755,Z3970⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4086,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R u6 Z1923 6),(R u123 (R u121 Z3029 121) 123)⟩,⟨Z474,Z1336,(R (R Z2169 u110 110) u122 122),Z3359⟩,⟨(R u70 Z664 70),Z1525,(R (R Z2431 u107 107) u112 112),Z3696⟩,⟨(R u51 Z902 51),(R Z1744 u114 114),Z2781,Z3986⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4122,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R u7 Z1974 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z527,(R u32 Z1393 32),Z2281,Z3420⟩,⟨(R u7 Z706 7),(R u32 Z1544 32),(R u51 Z2613 51),Z3901⟩,⟨Z952,Z1803,Z2810,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1851,(R Z2857 u115 115)⟩,⟨(R u1 Z373 1),(R u32 Z1172 32),Z2043,Z3245⟩,⟨Z596,Z1440,(R u48 Z2341 48),Z3522⟩,⟨(R (R Z789 u96 96) u112 112),(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R Z2726 u49 49) u61 61) u181 181),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4065,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,Z1892,Z2902⟩,⟨(R (R Z446 u2 2) u26 26),(R u57 Z1235 57),Z2126,Z3319⟩,⟨Z633,(R u32 Z1484 32),(R u48 Z2392 48),Z3632⟩,⟨(R u50 Z852 50),Z1698,(R u50 Z2759 50),Z3974⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4102,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R u70 Z1938 70),(R u123 Z3083 123)⟩,⟨(R u43 Z481 43),(R (R Z1346 u59 59) u155 155),(R u43 Z2188 43),Z3376⟩,⟨(R u70 Z676 70),(R Z1530 u96 96),(R u48 Z2444 48),Z3811⟩,⟨Z909,(R u51 Z1749 51),Z2788,Z3992⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4138,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),(R u71 Z1988 71),Z3199⟩,⟨(R (R Z550 u44 44) u140 140),Z1403,(R (R Z2302 u61 61) u173 173),Z3427⟩,⟨(R u71 Z721 71),Z1560,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R Z3908 u26 26)⟩,⟨(R (R Z973 u52 52) u148 148),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2815,(R Z4016 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4047,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,Z1869,Z2863⟩,⟨(R u1 Z383 1),Z1186,(R u57 (R u43 Z2067 43) 57),(R u123 Z3256 123)⟩,⟨Z610,(R (R Z1452 u61 61) u157 157),Z2346,Z3547⟩,⟨(R u1 Z795 1),(R u1 Z1644 1),Z2742,Z3950⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4073,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1057,Z1905,Z2907⟩,⟨Z454,(R (R Z1317 u89 89) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3324⟩,⟨(R u6 Z642 6),(R u32 Z1496 32),Z2396,Z3661⟩,⟨Z873,(R u50 Z1710 50),(R u50 Z2764 50),Z3978⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4110,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u70 Z1950 70),(R u123 Z3087 123)⟩,⟨(R u43 Z490 43),Z1375,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3384⟩,⟨(R u7 Z691 7),(R u32 Z1535 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3821⟩,⟨Z919,(R u51 Z1758 51),(R Z2801 u114 114),Z3998⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4160,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1132 u151 151),(R u71 Z2000 71),(R (R Z3208 u110 110) u125 125)⟩,⟨Z557,Z1415,(R (R Z2326 u110 110) u125 125),Z3446⟩,⟨(R u71 Z729 71),Z1575,Z2693,Z3918⟩,⟨Z980,Z1834,Z2821,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4031,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z986,Z1841,Z2835⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4165,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R u48 Z2016 48),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z575,(R Z1424 u96 96),(R u48 Z2332 48),Z3496⟩,⟨(R u32 Z745 32),(R Z1584 u96 96),Z2700,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4054 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,Z1880,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z405 65),(R Z1210 u96 96),(R u57 (R u43 Z2076 43) 57),Z3295⟩,⟨Z619,Z1468,(R u48 Z2384 48),Z3560⟩,⟨(R u1 Z809 1),(R (R Z1661 u49 49) u161 161),(R (R Z2752 u113 113) u125 125),Z3958⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4079,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1069 6),(R u6 Z1918 6),(R u57 Z2928 57)⟩,⟨Z466,Z1322,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3352⟩,⟨(R u6 Z651 6),Z1514,Z2424,Z3690⟩,⟨(R Z896 u114 114),Z1730,(R u50 Z2770 50),(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4119,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R u7 Z1967 7),Z3178⟩,⟨(R Z522 u107 107),Z1384,(R (R Z2272 u107 107) u112 112),Z3412⟩,⟨(R u7 Z701 7),(R u32 Z1540 32),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3866⟩,⟨(R Z949 u115 115),(R (R Z1798 u107 107) u115 115),(R u51 Z2807 51),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,Z1848,Z2846⟩,⟨(R u71 (R u70 Z345 70) 71),Z1158,(R u48 Z2025 48),(R u123 Z3242 123)⟩,⟨Z580,Z1429,Z2337,Z3517⟩,⟨(R u48 Z752 48),(R u32 Z1599 32),(R (R Z2723 u49 49) u181 181),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4061 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,Z1886,Z2896⟩,⟨Z428,(R u57 Z1231 57),(R u57 Z2083 57),(R (R Z3316 u96 96) u112 112)⟩,⟨(R Z628 u69 69),(R (R Z1480 u89 89) u125 125),(R u48 (R u43 Z2388 43) 48),Z3603⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1687 u105 105) u113 113),Z2756,Z3971⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4087,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R u6 Z1924 6),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z477,Z1339,(R u43 Z2181 43),Z3372⟩,⟨(R u70 Z667 70),Z1526,(R (R Z2433 u107 107) u112 112),Z3746⟩,⟨Z903,(R Z1745 u114 114),Z2782,Z3987⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4135,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z528,(R u32 Z1394 32),(R (R Z2297 u61 61) u173 173),Z3422⟩,⟨(R Z709 u143 143),Z1547,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3902⟩,⟨Z954,Z1806,(R u51 Z2811 51),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1852,(R Z2858 u115 115)⟩,⟨(R u1 Z376 1),(R u32 Z1174 32),Z2049,Z3247⟩,⟨(R Z601 u5 5),(R Z1449 u157 157),(R u48 Z2342 48),Z3524⟩,⟨(R (R Z790 u96 96) u112 112),(R (R (R u32 Z1612 32) u64 64) u160 160),Z2729,(R Z3947 u26 26)⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,(R Z1051 u69 69),Z1895,Z2903⟩,⟨Z450,(R Z1237 u26 26),Z2135,Z3320⟩,⟨(R u6 Z635 6),(R u32 Z1485 32),(R u43 Z2393 43),Z3635⟩,⟨(R u50 Z858 50),(R u50 Z1701 50),(R u50 Z2760 50),Z3975⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4104,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),(R u70 Z1941 70),(R u123 Z3084 123)⟩,⟨(R u43 Z484 43),(R (R Z1347 u59 59) u155 155),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3378⟩,⟨(R Z682 u110 110),(R Z1531 u96 96),(R u48 Z2450 48),Z3817⟩,⟨(R u51 Z911 51),(R u43 Z1751 43),Z2793,Z3993⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4139,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u71 Z1993 71),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R (R Z551 u44 44) u140 140),Z1404,Z2317,Z3441⟩,⟨(R u71 Z723 71),Z1571,Z2690,Z3910⟩,⟨(R (R Z975 u52 52) u148 148),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u51 Z2817 51),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4048 u26 26),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,(R Z1874 u5 5),Z2869⟩,⟨(R u1 Z385 1),Z1190,(R u57 Z2070 57),Z3257⟩,⟨Z612,(R (R Z1453 u61 61) u157 157),Z2348,Z3550⟩,⟨(R u1 Z798 1),(R u1 Z1647 1),(R (R Z2747 u113 113) u125 125),Z3951⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,(R u6 Z1060 6),(R u6 Z1909 6),Z2908⟩,⟨Z457,(R (R Z1318 u89 89) u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3326⟩,⟨(R u6 Z644 6),(R u32 Z1497 32),Z2398,Z3663⟩,⟨Z876,(R Z1715 u2 2),(R u50 Z2765 50),Z3979⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4111,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R Z1952 u110 110),(R u123 Z3088 123)⟩,⟨(R u43 Z493 43),(R u32 Z1380 32),Z2263,Z3385⟩,⟨(R u7 Z694 7),(R u32 Z1536 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3823⟩,⟨Z925,(R u51 (R u43 Z1760 43) 51),(R Z2802 u114 114),Z4005⟩⟩,⟨⟨⟨Z315,Z4161,Z315,Z315⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z568,Z1416,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3488⟩,⟨(R u71 Z730 71),Z1576,(R (R Z2694 u114 114) u115 115),Z3922⟩,⟨Z981,Z1836,(R u51 Z2823 51),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
