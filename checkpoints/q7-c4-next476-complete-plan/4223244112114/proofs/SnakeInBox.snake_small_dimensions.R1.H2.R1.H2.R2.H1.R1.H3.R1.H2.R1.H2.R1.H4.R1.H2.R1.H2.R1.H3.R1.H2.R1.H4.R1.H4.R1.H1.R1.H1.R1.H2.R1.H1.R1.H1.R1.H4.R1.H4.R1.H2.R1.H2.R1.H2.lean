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
private def s2268193 : Store4 := (node (node (node (node (node (lf 286739) (lf 15906218149) (lf 7583965263) (lf 3252619)) (node (lf 1543675923) (lf 8120639543) (lf 68725718605853) (lf 3309933)) (node (lf 2214830101) (lf 8523341871) (lf 131407411765419) (lf 16643981329)) (node (lf 3154452519) (lf 43985364615176) (lf 62129655382064) (lf 136355548954736))) (node (node (lf 1613957) (lf 12819243183) (lf 6107586627) (lf 3211535)) (node (lf 5704425491) (lf 136901614182553) (lf 8523604047) (lf 14228168788)) (node (lf 6375612447) (lf 4228358177) (lf 68727060930637) (lf 100066832859176)) (node (lf 26940786647049) (lf 12175328513094859710530) (lf 2089143) (lf 26940786647049))) (node (node (lf 630813) (lf 132503030849705) (lf 6376022039) (lf 3211559)) (node (lf 3691175955) (lf 103366643761306) (lf 6376005665) (lf 13422362631)) (node (lf 2214830105) (lf 4899512387) (lf 7584211051) (lf 138550679928886)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 140754468831420) (lf 10994736874783114616866))) (node (node (lf 1433735) (lf 32989107339300) (lf 423388948615282762) (lf 3227973)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 573478) (lf 11274616849)) (node (lf 1351717) (lf 1630279) (lf 140203907735787) (lf 139651399532616)) (node (lf 3020251173) (lf 5302214727) (lf 17114718431) (lf 3020251173)))) (node (node (node (lf 1335429) (lf 3288719403) (lf 101553901283135817486237712) (lf 3350935)) (node (lf 3422740499) (lf 66524279136297) (lf 8389369933) (lf 3342703)) (node (lf 6241361941) (lf 69823216705567) (lf 129758144315562) (lf 17046683665)) (node (lf 3691372583) (lf 114912455598217) (lf 141303419314385) (lf 139654620758136))) (node (node (lf 319495) (lf 12819226791) (lf 46734814781461) (lf 3326223)) (node (lf 10182981046451145187346) (lf 1531963) (lf 69825364451407) (lf 16644087928)) (node (lf 6375858207) (lf 32989107322912) (lf 110016824881924623630434348) (lf 128654135607336)) (node (lf 128104447402149) (lf 120410282221763) (lf 17249018041) (lf 128104447402149))) (node (node (lf 1417349) (lf 450611) (lf 6308904982) (lf 3195179)) (node (lf 819742003734659206) (lf 4094124077) (lf 51683221176352) (lf 14630838362)) (node (lf 88521290481808) (lf 5167980613) (lf 8523751535) (lf 119859250413626)) (node (lf 102815948431523) (lf 14027432139) (lf 2089087) (lf 102815948431523))) (node (node (lf 1695919) (lf 32989107224596) (lf 122610245001371) (lf 3244363)) (node (lf 10404369013426501156891) (lf 103916332482716) (lf 136904835670185) (lf 12482723857)) (node (lf 303139) (lf 5302198343) (lf 140203907735727) (lf 136353669906516)) (node (lf 7315267629) (lf 7449862223) (lf 1153061708313116862) (lf 7315267629)))) (node (node (node (lf 1597575) (lf 3154468903) (lf 1080978823360118928) (lf 3326217)) (node (lf 3025491222364862709779) (lf 991289) (lf 105181121517887267174711324) (lf 1089543)) (node (lf 12684861595) (lf 105015911309471) (lf 68727060930667) (lf 102264782405656)) (node (lf 100617059377319) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 100617059377319))) (node (node (lf 1368199) (lf 1450033) (lf 46734747664404) (lf 3277077)) (node (lf 702645114753925252) (lf 279256166205636634) (lf 140202699612367) (lf 1105937)) (node (lf 14966579355) (lf 5570601027) (lf 139104127639757) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 129207314800843) (lf 1153058409375531192) (lf 8560081976655523119240))) (node (node (lf 918828892453732484) (lf 3959873587) (lf 119311307448473) (lf 3178801)) (node (lf 252219172996677640) (lf 8389107771) (lf 884804) (lf 16107233392)) (node (lf 2885984291) (lf 112713432342723) (lf 69826572574767) (lf 138550948364346)) (node (lf 129204361715875) (lf 15906513101) (lf 8523595838) (lf 129204361715875))) (node (node (lf 270353) (lf 279253966913945622) (lf 14698496154) (lf 3342673)) (node (lf 120407194820755) (lf 1564735) (lf 1925227) (lf 14227767313)) (node (lf 368677) (lf 109964519030918) (lf 1144046262788145326) (lf 131956025983066)) (node (lf 11879686315) (lf 14966972619) (lf 141304291885304) (lf 11879686315)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 5704933395) (lf 3260685)) (node (lf 84672462880915) (lf 8120639529) (lf 6376087583) (lf 11275378728)) (node (lf 1302559) (lf 860289795624386718) (lf 7315742765) (lf 131951596797976)) (node (lf 819750800901554310) (lf 8560262142083443769480) (lf 679987) (lf 819750800901554310))) (node (node (lf 9740205152083120300038) (lf 7583703081) (lf 14497259668) (lf 3195163)) (node (lf 2080579607) (lf 103916399583387) (lf 139652943790238) (lf 11275395112)) (node (lf 1318945) (lf 13624713411) (lf 1135039063399416012) (lf 119858981978166)) (node (lf 1400875) (lf 5167996997) (lf 8389492796) (lf 1400875))) (node (node (lf 1302673) (lf 3959840787) (lf 136354006106264) (lf 3309887)) (node (lf 6789122479188201341064) (lf 499741) (lf 7449665575) (lf 16912539772)) (node (lf 225203073663139875) (lf 918844288368394372) (lf 69826438324303) (lf 128656283091016)) (node (lf 1053937981860438178) (lf 5436465227) (lf 17249067231) (lf 1053937981860438178))) (node (node (lf 1319057) (lf 1515577) (lf 8389369947) (lf 3318163)) (node (lf 1286173) (lf 8523341883) (lf 495455339819909162) (lf 15704342545)) (node (lf 94569275629700) (lf 44535120453701) (lf 62129722499121) (lf 131957099724906)) (node (lf 11879686309) (lf 8781650092566125297862) (lf 3187075) (lf 11879686309))))) (node (node (node (node (lf 548883) (lf 15906349229) (lf 5436448841) (lf 3260675)) (node (lf 1812111379) (lf 3825655849) (lf 6241820749) (lf 3342701)) (node (lf 4093911069) (lf 8523341855) (lf 130857723322570) (lf 16644186232)) (node (lf 3691323431) (lf 128106595147973) (lf 141303419363561) (lf 138554572243056))) (node (node (lf 1105927) (lf 16040468655) (lf 6107586579) (lf 3244303)) (node (lf 1946361877) (lf 136351858475176) (lf 8523603999) (lf 14630821978)) (node (lf 2080595991) (lf 34088887451696) (lf 68727060930605) (lf 102265856147496)) (node (lf 252227970163589156) (lf 12175328519692063703115) (lf 2039929) (lf 252227970163589156))) (node (node (lf 630829) (lf 132503030833321) (lf 5570617367) (lf 3227943)) (node (lf 3691241495) (lf 104466155389082) (lf 6241787937) (lf 13422878792)) (node (lf 270365) (lf 46734412128323) (lf 69826572574827) (lf 139650191573046)) (node (lf 10994736881380318609451) (lf 6241755205) (lf 17181941948) (lf 10994736881380318609451))) (node (node (lf 1695879) (lf 32989107339284) (lf 423388948615282714) (lf 3342661)) (node (lf 1269787) (lf 8389107741) (lf 136905372803273) (lf 11275477032)) (node (lf 2751766563) (lf 4899528771) (lf 132507192090831) (lf 119860995244116)) (node (lf 7315234859) (lf 7449731147) (lf 17114718399) (lf 7315234859)))) (node (node (node (lf 1597573) (lf 3288719399) (lf 132505178595529) (lf 3178761)) (node (lf 5570224147) (lf 66524279136281) (lf 8389369885) (lf 3252619)) (node (lf 6241624093) (lf 69823216672815) (lf 130857655943338) (lf 17046839422)) (node (lf 88858040197222780681601030) (lf 128107668906181) (lf 141303419314353) (lf 139654889193596))) (node (node (lf 581639) (lf 16040452263) (lf 51132995510293) (lf 3178773)) (node (lf 117108257235091) (lf 33539064487963) (lf 69825364451359) (lf 16912523388)) (node (lf 14966595743) (lf 1597507) (lf 139104396091627) (lf 131952670539816)) (node (lf 128104984289447) (lf 129206375243971) (lf 16712016089) (lf 128104984289447))) (node (node (lf 1417373) (lf 483379) (lf 5503500310) (lf 3244331)) (node (lf 1253401) (lf 8389107771) (lf 6308888608) (lf 15704342535)) (node (lf 88521156264080) (lf 5704851525) (lf 7584211023) (lf 128655343566906)) (node (lf 129204227498147) (lf 13758980293) (lf 69826438225983) (lf 129204227498147))) (node (node (lf 927837191354318982) (lf 1499191) (lf 14899962058) (lf 3342667)) (node (lf 120407194837147) (lf 138551150198956) (lf 136355549880520) (lf 12483436602)) (node (lf 3020234789) (lf 598087) (lf 140203773485263) (lf 138552693194836)) (node (lf 4094009381) (lf 14027448523) (lf 141304359002353) (lf 4094009381)))) (node (node (node (lf 1335443) (lf 4228243499) (lf 696403) (lf 3178765)) (node (lf 10134659219) (lf 8120639529) (lf 1826911) (lf 1089553)) (node (lf 10805813397) (lf 140200551866551) (lf 62129722712109) (lf 116558433779736)) (node (lf 100617059360931) (lf 7969930299079227113608) (lf 9445818464107209818288) (lf 100617059360931))) (node (node (lf 1630343) (lf 7583703087) (lf 50583239688212) (lf 3227927)) (node (lf 954848892909928580) (lf 270248416591036442) (lf 140202699612319) (lf 1187975)) (node (lf 14966579351) (lf 5033746499) (lf 139104127639725) (lf 102266795671606)) (node (lf 8560118005452542083208) (lf 129207314768067) (lf 2072701) (lf 8560118005452542083208))) (node (node (lf 385055) (lf 3691405347) (lf 136903762026649) (lf 3211569)) (node (lf 119307280507029) (lf 68723570860077) (lf 884772) (lf 16643981319)) (node (lf 3422855203) (lf 117111478853827) (lf 8523735147) (lf 139650460008506)) (node (lf 129205167055019) (lf 15906480325) (lf 69826371108926) (lf 129205167055019))) (node (node (lf 401425) (lf 252231819058266134) (lf 122060489179290) (lf 3178845)) (node (lf 120409073901723) (lf 4228341815) (lf 61030211084363) (lf 14228267092)) (node (lf 95119098552483) (lf 113263121064070) (lf 1974385) (lf 136354072559706)) (node (lf 11611234469) (lf 16040714443) (lf 141304291852528) (lf 11611234469)))) (node (node (node (lf 1122437) (lf 7449600047) (lf 745555) (lf 3293453)) (node (lf 1220629) (lf 8120639513) (lf 778319) (lf 12214902838)) (node (lf 2214846491) (lf 1144019321196232862) (lf 8389533805) (lf 136349643374616)) (node (lf 1384489) (lf 8560262142083443753096) (lf 671794) (lf 1384489))) (node (node (lf 110512261243017) (lf 91882494582086001678942224) (lf 118761551593620) (lf 3244315)) (node (lf 3691192343) (lf 105015911211163) (lf 139652943691934) (lf 12214919222)) (node (lf 2214846489) (lf 13624729795) (lf 1135039063399415980) (lf 128655075131446)) (node (lf 58827831877675) (lf 7315497035) (lf 8389361724) (lf 58827831877675))) (node (node (lf 1433745) (lf 4094058533) (lf 1794139) (lf 3350935)) (node (lf 7969714099905612644488) (lf 1024061) (lf 901190) (lf 17046683655)) (node (lf 11208532131) (lf 954873085387358340) (lf 8523735119) (lf 131954818023496)) (node (lf 1053944578930204834) (lf 5436465223) (lf 17249067199) (lf 1053944578930204834))) (node (node (lf 1450129) (lf 466999) (lf 6241869853) (lf 3178861)) (node (lf 2214830107) (lf 4228309039) (lf 59380809154602) (lf 15704662122)) (node (lf 1368103) (lf 43985364631620) (lf 62129789829200) (lf 136355146301546)) (node (lf 12685025453) (lf 1712209) (lf 3195139) (lf 12685025453))))) (node (node (node (node (lf 1161964990027153414) (lf 8707709976289488486564) (lf 7583965261) (lf 3293443)) (node (lf 5570207763) (lf 3825655833) (lf 8389369941) (lf 3162479)) (node (lf 6241394717) (lf 69823216705591) (lf 130857723322538) (lf 16912449553)) (node (lf 3154436131) (lf 119311039013061) (lf 141303419347177) (lf 139654083887216))) (node (node (lf 73735) (lf 12819226795) (lf 1744981) (lf 3260687)) (node (lf 5704458261) (lf 136351858475160) (lf 6376087631) (lf 15704563818)) (node (lf 4228112411) (lf 34088887451680) (lf 8389501005) (lf 116559507521576)) (node (lf 252224121671548936) (lf 120410416455883) (lf 17249018089) (lf 252224121671548936))) (node (node (lf 1207006484530167824) (lf 797232803100295312) (lf 6375923735) (lf 3309863)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 6308986960) (lf 14227767303)) (node (lf 270361) (lf 5167947843) (lf 62129856929871) (lf 109963645616186)) (node (lf 102816082665643) (lf 7315497029) (lf 140754468831420) (lf 102816082665643))) (node (node (lf 1433759) (lf 30789681315860) (lf 423388948615217178) (lf 3162443)) (node (lf 10404224882845128286226) (lf 139100906021037) (lf 136905372803241) (lf 12214255633)) (node (lf 2751766563) (lf 4899528771) (lf 132507192090799) (lf 128657088397396)) (node (lf 3288703013) (lf 6375989319) (lf 17114587327) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 132505178579145) (lf 3211529)) (node (lf 3422773267) (lf 466985) (lf 68725718556749) (lf 3187075)) (node (lf 3394471143134332141588) (lf 96114251522628260181950494) (lf 1941613) (lf 92369177608216)) (node (lf 96218610196643) (lf 119310502109321) (lf 141303419117745) (lf 96218610196643))) (node (node (lf 1122439) (lf 16040583343) (lf 50583239802948) (lf 3195157)) (node (lf 117108525670547) (lf 2287666513556575436826) (lf 8523604047) (lf 17046741118)) (node (lf 10671579287) (lf 4765294659) (lf 132507057873101) (lf 136350717116456)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 16711884985) (lf 6789194545579406164104))) (node (node (lf 1679517) (lf 417827) (lf 6308806678) (lf 3260715)) (node (lf 13745439023113) (lf 4094124077) (lf 6174670880) (lf 15704580202)) (node (lf 1335331) (lf 5704884293) (lf 7584210991) (lf 131953878499386)) (node (lf 129205167038635) (lf 15906480331) (lf 8523726942) (lf 129205167038635))) (node (node (lf 1187857) (lf 30239992635415) (lf 14899962010) (lf 3178833)) (node (lf 120407060603027) (lf 138551150198940) (lf 136355549880488) (lf 13422362641)) (node (lf 3020234789) (lf 581699) (lf 140203773485231) (lf 139652204838996)) (node (lf 7315234853) (lf 14966989007) (lf 141304358969585) (lf 7315234853)))) (node (node (node (lf 1597587) (lf 7449468971) (lf 6107603027) (lf 3195149)) (node (lf 10403094675) (lf 8120639513) (lf 778331) (lf 1187973)) (node (lf 12684861589) (lf 140200551866543) (lf 8389501035) (lf 119856968712216)) (node (lf 783718705347707014) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 783718705347707014))) (node (node (lf 9740061028098951421958) (lf 3288703017) (lf 14497259716) (lf 3277079)) (node (lf 1237015) (lf 105016045559979) (lf 139652943790286) (lf 10201653272)) (node (lf 14966841503) (lf 369335856072785987) (lf 139104396091597) (lf 109963377180726)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 68726792364093) (lf 8560118009301034123400))) (node (node (lf 647215) (lf 3691405331) (lf 136903761928345) (lf 3244337)) (node (lf 119307280490633) (lf 68723570860061) (lf 557092) (lf 16644104312)) (node (lf 2886000675) (lf 117111747289283) (lf 7449960527) (lf 116561655005256)) (node (lf 129205167022243) (lf 1062963875027697860) (lf 69826371108926) (lf 129205167022243))) (node (node (lf 663569) (lf 105015642742935) (lf 6241869909) (lf 3277149)) (node (lf 120409073868947) (lf 4228341807) (lf 60480388161610) (lf 14630469649)) (node (lf 92370051022980) (lf 113263053914246) (lf 62129856946257) (lf 138553095848026)) (node (lf 12684992683) (lf 14966972615) (lf 141304157634800) (lf 12684992683)))) (node (node (node (lf 1220741) (lf 11879702699) (lf 680003) (lf 3326221)) (node (lf 1677893651) (lf 66524279021593) (lf 1040479) (lf 12483338298)) (node (lf 2214846487) (lf 1144019320927797406) (lf 7584194637) (lf 138548666662936)) (node (lf 26940786663461) (lf 1663051) (lf 2089209) (lf 26940786663461))) (node (node (lf 7379382255801213173892) (lf 97318524526761) (lf 14295793812) (lf 3277083)) (node (lf 30238650327059) (lf 104466222637226) (lf 6376104017) (lf 12482723847)) (node (lf 270367) (lf 111063963566275) (lf 1080994218401956012) (lf 131953610063926)) (node (lf 58827831861283) (lf 5436448837) (lf 68726725247036) (lf 58827831861283))) (node (node (lf 1695889) (lf 3422855189) (lf 51133398278219) (lf 3178821)) (node (lf 7969822186296669536392) (lf 8389107757) (lf 901158) (lf 17046757502)) (node (lf 11476967587) (lf 954875284410613892) (lf 8523735087) (lf 136352864600136)) (node (lf 1417261) (lf 6376005711) (lf 141304358887647) (lf 1417261))) (node (node (lf 1712273) (lf 3825655849) (lf 68725718605909) (lf 3195245)) (node (lf 1946378261) (lf 4228309023) (lf 60480320782378) (lf 16107044881)) (node (lf 2751782947) (lf 40136872591368) (lf 62129789829168) (lf 138554169589866)) (node (lf 15906250925) (lf 62127843434573) (lf 3219847) (lf 15906250925))))) (node (node (node (node (lf 1204357) (lf 1433647) (lf 7583965257) (lf 3326211)) (node (lf 1812127763) (lf 8120639543) (lf 6241820701) (lf 3285391)) (node (lf 4093878293) (lf 69823216705583) (lf 1071986469458493610) (lf 16912621692)) (node (lf 3691307043) (lf 128107132035269) (lf 141303419347153) (lf 138555109113976))) (node (node (lf 188423) (lf 16040452267) (lf 51132995624981) (lf 3293455)) (node (lf 5704491029) (lf 136351858360472) (lf 8523604059) (lf 16107217008)) (node (lf 4228112407) (lf 34088618950688) (lf 8389500973) (lf 119858042454056)) (node (lf 252227970163572744) (lf 129206509478091) (lf 17249018073) (lf 252227970163572744))) (node (node (lf 1286277) (lf 1080961229026328720) (lf 6308905030) (lf 3162411)) (node (lf 87421443301523) (lf 499771) (lf 6308986912) (lf 14228185172)) (node (lf 88521290514576) (lf 5704818755) (lf 62129856929839) (lf 116560715481146)) (node (lf 129204361732267) (lf 7315628109) (lf 16980476092) (lf 129204361732267))) (node (node (lf 1695903) (lf 32988704571412) (lf 423388398255423514) (lf 3195211)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 132506789159081) (lf 12215001142)) (node (lf 3020202019) (lf 5302198343) (lf 140203907735759) (lf 131955623329876)) (node (lf 4094042157) (lf 7449731143) (lf 140203773386943) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 941365585509941392) (lf 3227913)) (node (lf 5570256915) (lf 466969) (lf 68725718556701) (lf 3219847)) (node (lf 10537361557) (lf 105015911309487) (lf 7584194667) (lf 100065759117336)) (node (lf 100616656707747) (lf 128106595131529) (lf 9445818464107210014896) (lf 100616656707747))) (node (node (lf 1237127) (lf 8781505959783715651750) (lf 50583239802900) (lf 3227925)) (node (lf 117108525703317) (lf 279256166205636650) (lf 8523603999) (lf 1187847)) (node (lf 12819095707) (lf 5033730115) (lf 132507057873069) (lf 138549740404776)) (node (lf 8560118009301034123428) (lf 120410416439491) (lf 141303956185305) (lf 8560118009301034123428))) (node (node (lf 1679533) (lf 417811) (lf 136903762026697) (lf 3309867)) (node (lf 252219172996694036) (lf 4094124061) (lf 7315431461) (lf 16107044871)) (node (lf 2617548835) (lf 11953868503918762827842) (lf 69826572574799) (lf 136351925076026)) (node (lf 102816082649251) (lf 14027432133) (lf 8523726910) (lf 102816082649251))) (node (node (lf 139273) (lf 279253966913945638) (lf 122060489179290) (lf 3211601)) (node (lf 120409073885339) (lf 138551150084252) (lf 136355079848104) (lf 13422960712)) (node (lf 335909) (lf 647239) (lf 1080995317913600174) (lf 128657491050586)) (node (lf 7315365933) (lf 13893198023) (lf 141304224751857) (lf 7315365933)))) (node (node (node (lf 1597603) (lf 4228243495) (lf 5704933443) (lf 3244301)) (node (lf 10403111059) (lf 3825541145) (lf 8523604059) (lf 10201636888)) (node (lf 846764701413228692) (lf 140200551866527) (lf 7315742797) (lf 128653061865496)) (node (lf 819750800968704134) (lf 8560262138234951729288) (lf 9445818463007429755056) (lf 819750800968704134))) (node (node (lf 9740205143287027277830) (lf 7583703085) (lf 118761551593620) (lf 3162395)) (node (lf 1677910035) (lf 105016045559963) (lf 122610177917086) (lf 11274616839)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 139104396091565) (lf 116560447045686)) (node (lf 8560118009301034107016) (lf 1679437) (lf 8389492828) (lf 8560118009301034107016))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 136354006204568) (lf 3309873)) (node (lf 119309428007061) (lf 499757) (lf 7248314404) (lf 16912449543)) (node (lf 3422871587) (lf 117111747322053) (lf 7449960495) (lf 119860189937736)) (node (lf 837765199746654370) (lf 1695823) (lf 17249067247) (lf 837765199746654370))) (node (node (lf 1187977) (lf 855785096552431766) (lf 6241869901) (lf 3342685)) (node (lf 837756402579759250) (lf 4228341791) (lf 60480388161578) (lf 14630920282)) (node (lf 94569074278532) (lf 1646665) (lf 62129856946225) (lf 139652607492186)) (node (lf 15906218155) (lf 16040845519) (lf 3162371) (lf 15906218155)))) (node (node (node (lf 1351813) (lf 11879702695) (lf 679955) (lf 3162383)) (node (lf 46731190509587) (lf 101717107875993) (lf 778271) (lf 13422862408)) (node (lf 4228128799) (lf 4228358193) (lf 7584194605) (lf 139648178307096)) (node (lf 26940786663433) (lf 12175256455500821782594) (lf 2039991) (lf 26940786663433))) (node (node (lf 368669) (lf 132503030849709) (lf 6376022087) (lf 3162407)) (node (lf 2080563219) (lf 104466222637210) (lf 6376103969) (lf 12483354682)) (node (lf 2214830105) (lf 1613893) (lf 1957999) (lf 136351656640566)) (node (lf 10994520702001000833058) (lf 6241787981) (lf 17181941996) (lf 10994520702001000833058))) (node (node (lf 1302663) (lf 4093943829) (lf 51133398278171) (lf 3195205)) (node (lf 7969822190145161576584) (lf 8389107741) (lf 7382548518) (lf 10201735192)) (node (lf 93469629776035) (lf 954875284611965060) (lf 110621361578709332567638062) (lf 138551887888456)) (node (lf 3288703019) (lf 7449747535) (lf 141304358756543) (lf 3288703019))) (node (node (lf 1204243) (lf 3825655833) (lf 51133398294557) (lf 3244397)) (node (lf 6241361947) (lf 8523341879) (lf 130307900137643) (lf 16107315312)) (node (lf 30239724216359) (lf 43985364631560) (lf 62129789599792) (lf 139653681234026)) (node (lf 12684992677) (lf 5436465225) (lf 3227907) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15a3c6c3390a05 0x1a3c310478f8c42 0x1e4600280570bf6 0x16e23c9c1870312) (w 0x1e5e28d879585b6 0x11aa3ccc3050b9d 0x1e761d8879b8962 0x14c6299853100a1)) (q (w 0x1e7e30f868d0cd9 0x184a3d0c16109a5 0x1142fb87a38d1a 0x29c3d3c0050f4b) (w 0x17de2fb80048f53 0x18523d5c54109b9 0x18843d6c0450bfa 0x80c1e680508f5f))) (q (q (w 0x14c23d8c5050a16 0x5c43d247b385ce 0x60c13747a5800a 0x1ede05d82708f6b) (w 0x11b23dcc0f508d9 0x15a3ddc2bf026a 0x3043c947bd8c3e 0xf342df47bf8186)) (q (w 0xf340fb80508f83 0x1f1628a87948f87 0x142a3e3c51509e9 0x10542cd47c983aa) (w 0x1f361a584d48f97 0x1f3e124827d04c9 0x1f4612582d104c1 0x193631e86870c99)))) (q (q (q (w 0x106c252836f088d 0x111c1f484da894b 0x1a2c32147d386de 0x1f5e23c85ba8fab) (w 0x17423ecc4970ba1 0xb2c2dd47db8926 0x1f7e20984308fbb 0x1f8622383e70b99)) (q (w 0x134a3f1c49d0ba1 0x1a3c31c47e58a36 0x1f9e16285c28c73 0x1fa62e883e90b9d) (w 0x10d231bc68d0c6d 0x14dc02847eb86ae 0x1fbe1ef85cc8fdb 0x1aa3f8c4a10996))) (q (q (w 0x152426e47f38452 0x1fde1b584e08feb 0x1fb23fcc54909b5 0x156c2e647ed8a6a) (w 0x1ff620383808ff7 0xe023ffc51b0b6d 0x166421848018986 0x201620384ca9007)) (q (w 0x18a2403c2d10561 0x1fba304c0570c12 0x146c2dc462987ba 0xdac26d47ef8596) (w 0x202e17f85d09013 0xbfc2e7480d893a 0x204618287e2901f 0x1732409c495098d))))) (q (q (q (q (w 0x12c17548158a7e 0xf2c1ae42eb85da 0x1a3433242ed8672 0x205e1a584d08ccb) (w 0x98a40cc5110b6d 0xb6c2dd481b814a 0x207e28a85b6903b 0x17da410c36b088d)) (q (w 0x208e12785f78bf2 0x10ba412c4850b6d 0x184c0224827814a 0x20a628684d28c27) (w 0xa4412582c704c1 0x20b60bd84dc9057 0x14fc0bd836109bd 0x139c2ca81b1072a))) (q (q (w 0x20be03e807b00ee 0xdac29f817b09bd 0x1dc27285950362 0x9c226fc07d00f6) (w 0x1abc03682490f7e 0x1132418c2f10dce 0x1b42f484930f7e 0x1c2c2aa853f0d5e)) (q (w 0x1b9c41884d90aa6 0x154c38585550b42 0x20ce16383249063 0xd0440488310fed) (w 0x58419f882f0dde 0x51426548318df6 0x168414386e6906b 0x137437d85530e16)))) (q (q (q (w 0x20c413c81ad02f6 0x20bc37784df0e06 0x1ec03b84d1067e 0x2943ef44df82c2) (w 0x20be1b586ee8fbf 0x136a418c0a304c5 0x165c29f84e7105e 0x1ec26f850d0b26)) (q (w 0x154c40744df80fa 0x17ac3e287068b2f 0x13dc1dd839e905f 0x6fc21183bb89fa) (w 0x62c12783050b36 0x19243338643000a 0x188c2fe86010bf6 0x85c09480570c42))) (q (q (w 0xd941b485cd0b9e 0x5ec0d884e70dde 0x1dc03684dd09b6 0x154c0cd86af00f6) (w 0x5a40b8882f0e16 0x137e0b086fb09be 0x30c300c24904e1 0x190402b818b05fa)) (q (w 0x82c357806d0c42 0x98c085842e8c43 0xd3c127809f0832 0x185432f8005008a) (w 0x9e431085fd0bf6 0xef41bc83db035a 0x15ec2be817b065a 0x1dc03684dd09b6)))))) (q (q (q (q (q (w 0xde60cd86af00f6 0xde22fec4070af5 0x13742be814f03ca 0x143c2a0816109a2) (w 0xde637d84df0dfe 0xca226fc0bb04e5 0x112a30ac1eb03ca 0x1e8c31f46218176)) (q (w 0x1ebc02b4643808a 0x17ea3d7c1430f47 0x1432085fb8d1e 0x4fc05180ce905f) (w 0x20e628784d0906f 0x137a41dc2ff04dd 0x9442cd44df8492 0x20fe2f785be907b))) (q (q (w 0xde61bc816f0dc5 0x1342420c5150b71 0x1e9a421c517069a 0x121c422c4170832) (w 0x1382424c431108f 0x14342e3484b8306 0x213e19f843c909b 0x33a428c2f304e1)) (q (w 0x124c2354853828a 0x215e2d0870a90ab 0xdf242cc41d0bed 0x21761a0885b86c6) (w 0x34242fc34909a1 0x213c2684861828a 0x218e2a984dc909f 0x1ff2432c25104e1)))) (q (q (q (w 0x12742e647fd8696 0x136a434c54310cf 0x17ac2df486b8aa6 0x21be0a2832490db) (w 0x1702438c413085d 0xbe43ec48738bd6 0x21de2a185cc90eb 0x94443cc4130b35)) (q (w 0x4ee09d84ca90f7 0x171a43ec51509a5 0x154c2e6487f858a 0x1c2c441c49d1103) (w 0x143428786ff10da 0xde443e870709a6 0xbc42e848858df6 0x222629f84da910f))) (q (q (w 0x10b2445c50f09a5 0xb14130488d8826 0x22461a5842c911f 0x164a449c2390af9) (w 0x1f403d85610a56 0x225e05d8448912b 0x131a44cc4130891 0x5bc26a489b828a)) (q (w 0x227e0b78268913b 0x2082450c5a10dcd 0x9242cd48a38826 0x229e16382b0914b) (w 0x982454c18709b9 0x101c26248ab82de 0x22be0c184dc915b 0x1342458c5490b99))))) (q (q (q (q (w 0x22d62c988b38a1a 0x134a40ac8150b25 0xcfc21d48b782de 0xd8444448b98136) (w 0x22ee12482609113 0x17e62fc81890f79 0x16da3dec54109b5 0x15c428148bd8a1a)) (q (w 0x1bec2b08592917f 0x230e2f085029183 0x16f2462c0b50891 0x146c26848c78a36) (w 0x232e19f84d09193 0x1352466c3930ddd 0x125422448cf82c2 0xc142e848d18836))) (q (q (w 0x106c24a882091a7 0x235e29f880891ab 0x9ba311c62300ad 0x173a46cc2710f7e) (w 0x106c41048db85f2 0x237e29f85ce91bb 0x924470c41b0b35 0x23962ce870a91c7)) (q (w 0xe641cd835306e9 0x1f403b86b300ba 0x23a624b88b091cf 0x10ca475c34b06f5) (w 0x14fc28248ed8696 0x924140827091df 0x23ce08184c691e3 0x233247ac36b0ff1)))) (q (q (q (w 0x1f403b836106d6 0x23de11c8580919b 0x23aa47cc51f09a5 0x982475c40706d6) (w 0x1a1c31a48fb8496 0x18d602b80c50c4a 0x10f2342c68d0d09 0x1fb247ec01d0042)) (q (w 0xed247fc01d022a 0x1a3430f49018672 0x240e125859a8c3f 0x1aa482c11108e1) (w 0x92439949078daa 0x7ec17449098496 0x9042b485949217 0x1fce01887f2921b))) (q (q (w 0x944487c2f304dd 0x244e1e8840e9223 0xba248ac2cb0e95 0x111a48bc04d009e) (w 0x246624d84cb07b6 0x16ea48dc4af0ba1 0x1132479c48b11e6 0xdac226491d8176)) (q (w 0x4443e08050923f 0x2486236846b0406 0x12c29e49238b86 0x13c29d4925809a) (w 0x187c30545398a72 0x4443d8453b80ae 0x1d8a493c2c3057a 0x25c23649298836))))))) (q (q (q (q (q (q (w 0x24b640487549257 0x24be118817b0359 0x1732498c1d50579 0x1e7c02b4933892e) (w 0x11e42db479f8812 0xec22a80de926b 0x24e601d80d8926f 0x16c20aec15d02ed)) (q (w 0x219a49dc4e908aa 0x1a3c32f493d8a92 0x24fe16282bc8cbf 0x185c330c68b0cc1) (w 0x124a0c045069e 0x106c22345fb8bf6 0x19e430d4943894e 0x21342c0461b808a))) (q (q (w 0x86c10c826e928b 0x122c17185ba928f 0x187e30f80569293 0x20b24a5c1090b75) (w 0x73415e494d8a7e 0x254629885c0929f 0x254e296852f00a1 0x1eda4aac131057d)) (q (w 0xec41fc495784fe 0x256e1d8850292b3 0xbba4aec3b108d5 0xa3c192495f809e) (w 0x841764961828a 0x24061e5890085db 0x5da0bac01f02e9 0x841af4177803e)))) (q (q (q (w 0xd66010835886bf 0x6521aec02106b9 0xc40cc41958062 0x51e03c81468333) (w 0x91a0bcc01f02f1 0xbc064424780f6 0x3260188196805f 0x52a01ec02d0079)) (q (w 0x1e40a4414b80f2 0x65e03d82448293 0x2c2059c01d0165 0x1f420840b1803a) (w 0x103e03e840e848b 0xdca1adc02106b5 0xcc1b843738066 0xdd6019837486e3))) (q (q (w 0x244a208c5eb1129 0x7cc0ae489580fa 0x7ce03a840882bb 0x3120c5c0290315) (w 0x1cc11d40c5804e 0x102615089368477 0x2022489c2a11275 0xa3c41b49378a82)) (q (w 0x1e4e0148792906f 0x123dfc0270f7d 0x180c00245ff8bfe 0x181630280048c07) (w 0x112002c6070009 0x185c02246078c32 0x11630e80448c2f 0x15a30cc62500ad))))) (q (q (q (q (w 0x1a3431f40578c4e 0x189634686468c3b 0x1922313c68f0c59 0x1a3c333462d8d1e) (w 0x191e347867c8c7f 0x18ba307c68b0c1d 0x1a2c319462f8d16 0x17fe34585fe8c67)) (q (w 0x181a301c6870c05 0x1a1c30c46078d0e 0x181633c86048c33 0x184202bc67900ad) (w 0x196c00246118cb6 0x11632d8044800b 0x62031c0630031 0xb400c40238046))) (q (q (w 0xc60188018805b 0x62019c0330031 0x18400c405f80be 0x1926358801880c3) (w 0x6232dc6b30031 0x1afc00c46678d92 0x19f635c80188cf3 0x62343c6b50031)) (q (w 0x1b3400c468b8d86 0x1a3e36e80188d1b 0x62358c6d50031 0x1aec00c46b38db2) (w 0x1ae636380188d6b 0x1aa00cc6d10031 0x3c035400d801a 0x46008806a801f)))) (q (q (q (w 0xd201cc0250071 0x9401b4035804a 0xde0378038804b 0x9201ac06f0069) (w 0x6c01e402580de 0xf600f815c8073 0xb2011c6910045 0x1a4c324402d8036)) (q (w 0x57634a865a80d7 0x19e2324c6a30ccd 0x1a6433e465b8d3a 0x19e634b86868ccf) (w 0x1a3233ec69f0d15 0x1ab434746878d4a 0x1a3635486b08d17 0x1ad2347c6ab0d65))) (q (q (w 0x1a8435c46958d36 0x6635380188d47 0x1ed2352c16d09a5 0x94417982838506) (w 0x51414b83288d53 0x140c0fb850a852f 0x1aae1d9833c83ef 0x1ac6125828d1155)) (q (w 0x9ca359c16f0fa1 0x60c2cd84e10886 0x1ae602680f68d6b 0x12d625c80670969) (w 0x15c425cc0650975 0x212c3a146bb87ee 0x14543bc46bf8e62 0x202c39946c38a36)))))) (q (q (q (q (q (w 0x1b2628a84d08d8f 0x13d2366c13101ed 0x14543bf46d18a82 0x174236cc4d10dab) (w 0x1b1e36386dd85f2 0xfc428581f703ad 0x254c281493b80d2 0x7544a9850492c7)) (q (w 0x89c115815e92cb 0x25a623c877692cf 0x1c324b5c5150e75 0x1c3a4b6c28b0512) (w 0xa764b68721053a 0x16424b6c8410d0d 0xac24b7c3850716 0x1e8a4b8c74b05e6))) (q (q (w 0x249a4b9c4050802 0xfd41cc497583aa 0x94413743f587da 0x127424a877692ef) (w 0x1ac616386b092f3 0x25ee14982810e41 0x1e3a4bec24b11c1 0x92c43c497f8c72)) (q (w 0x120c1a6842c9303 0x261628685be9307 0x47404380fb01c9 0x9342ff863a81f7) (w 0x1124091859b01ca 0x25fe4bf80e4930f 0x19224c4c0050cc5 0x1bdc008800d001e)))) (q (q (q (w 0x1bde4c384628c93 0x261e03a80710995 0x1f8a4c5c62f0c2d 0xc1c3d1498d85f2) (w 0xa3419143078612 0x11d4217498f8472 0x264e11c857e9323 0xb340b5c16b04c1)) (q (w 0x265e20184c4932b 0x187c32e499988ee 0x26761fd84c49337 0x267e0c0817d0f21) (w 0x5bc26a88b904c9 0x14a402286829173 0x268621185fe8d07 0x17da4d1c483132d))) (q (q (w 0x1e624d2c4170832 0x10a426a49a78a92 0x265612589948853 0x26a624384830f59) (w 0xd6402883391209 0x10e421e844f07a6 0x1b32482c20311fa 0x1443e08471012a)) (q (w 0x23f44918905022a 0x24162e185bf0406 0x16fa491c3f11201 0x1c92490c5c31242) (w 0x167c3a049ab8d62 0x5bc47d49ad9022 0x135e0b784d6935f 0x13da4d8c6270151))))) (q (q (q (q (w 0x10142bd49b38a2e 0x3401849b58a3a 0x29c13140318022 0x26e612582cf136f) (w 0xb1c4ddc13d0649 0x26fe0e58504937b 0x1936073864d0381 0x10b24e0c6290989)) (q (w 0x10ba1a1c4170686 0x17fc4e1c4190142 0x1e3c30989a90686 0x10ca4e2c61f0c46) (w 0x1e3c30989a9069a 0xd3430949c78c3e 0x27262178433134a 0x272e10782190345))) (q (q (w 0x27360378073034d 0x1d0a4e7c59f0e85 0xb1c4b049d185e6 0x5f401281a493a7) (w 0x184c30b85f70c1e 0xd0a0d2c0a70142 0x188c2ff86131352 0x17ea4eac61f0f1e)) (q (w 0x209c4ebc4170832 0x20a42df49d99352 0x127444c49db82de 0x184c1a185fa93bb) (w 0x184c04f85fa93bf 0x10bc216834d068e 0x187c3c789a913ae 0x187c4ef878e93c3)))) (q (q (q (w 0x270625089c093bf 0x275a4f1c4850fb9 0x12b43fd49e582d2 0xf9e1f3844693cf) (w 0x26ba3f0c4ad0fc1 0x47c26349af8526 0x107c043844893d3 0x27b60b187a693d7)) (q (w 0x132a4cac8fb132a 0x405449ef87fe 0x20420f844893e3 0x111c04580c493e7) (w 0x12244cb40c5889a 0x262e4c580a8932f 0x199a4fac00f0d19 0x18e407349f7801e))) (q (q (w 0xffc1b3837e93f3 0x48c04380e693f7 0x27fe2a4876693fb 0x103a500c2cb10dd) (w 0x149c2dc4a038792 0x45a503c2d3140b 0x149c3524a09815a 0x16e40f182ae9417)) (q (w 0x1c426641e385a6 0x6e42824a0d80ea 0x92c1678830941f 0x58e0b18264859f) (w 0x25da418c3c70f59 0x2540584a118306 0x10742cd4a13821e 0x132c1df84c6942b)))))))) (q (q (q (q (q (q (q (w 0x28660988470942f 0x21c250dc6250381 0x141250ec487014e 0x18bc0544a1f83ea) (w 0x286650c846a9443 0x15f2511c2c504c5 0xb1c4c74a258a3e 0x289e2098446931f)) (q (w 0x111a514c07512e5 0x26c21e4a2b883a 0x50c08484c6945b 0x28c61b18a2a945f) (w 0x28ce20283c50af5 0x185a51ac1210999 0x1ac43984a378c1e 0x28ee1b5837a9473))) (q (q (w 0x26ba51cc98d1471 0x284c21e4a3d85a2 0xf2c1ac4a3f88da 0x1372521c3391483) (w 0xd042fd417d82fa 0x291e29185b8948b 0x265c3094a4985a6 0xb542dd4a4b91e6)) (q (w 0x14842db4a4d8916 0x292452686130912 0x293e19f88388a43 0x29461a6851d09ad) (w 0x294e01580270895 0x273252ac16f0f99 0x21e435049cd82de 0x1d4039857e94af)))) (q (q (q (w 0x296e287857a94b3 0x173a52ec16f1115 0x80c1744a5f8aa6 0x298e10a878e94c3) (w 0x29960a881e10381 0x24c0584a67855e 0x29ae20a846294d3 0x10a613284290b35)) (q (w 0x1d403783810dd9 0x29be19f843494db 0x1fea538c41d0bf5 0x93c13144a98952) (w 0x112a53ac09d14e7 0x9ca1b1c41d06c6 0x1e3a53bc271042e 0x29ee1f28a798252))) (q (q (w 0x29ea53ec2d104c5 0x166a53fc02b0f5a 0xb845024a81849a 0x1e960b487a4940b) (w 0x8461088155037d 0x26c052843b0ed9 0xafc0fa82c28877 0x2a1616d82629507)) (q (w 0x167c3a1824904f2 0xb0c0fa82ee950f 0x2a1c3c54a89857e 0x2a1e2d6871f0876) (w 0x10ec3f3c7e704c5 0x1cc221dc2490e3e 0x10ea545c50d116e 0x16a42d682790542))))) (q (q (q (q (w 0x2a2c21dc59f0e86 0x2a2c44785c09517 0x1d0c12485a904f2 0x10ec398816f0b3e) (w 0x5bc16d82608877 0x1e2c54382a10e62 0x1d0c12482790876 0x2274398443b8b3e)) (q (w 0x2a1e24d891c911f 0x26c05284390ed9 0xcde19b83749517 0x1c7c16d8a8b04c5) (w 0x16b413c888f0542 0xcfc2cf87430492 0x11c2545c78b0876 0xf4c0284a8d81de))) (q (q (w 0x2a3e2df82e505ce 0x1d4c54788b30b81 0xcfc38586ad10a2 0x16a413c80bb0492) (w 0x2a2c21d859f0e86 0xa8419f888e8b53 0x10ee21d85a90e3e 0x16a61b6836f0f21)) (q (w 0x16f2545c17109a5 0x1b1a2dec52705ba 0xfc42384a91893a 0x2a5620988969527) (w 0x6254bc4850b75 0xd1c3d34a998a36 0x2a760538a9b869a 0x2a7e4e1817102d2)))) (q (q (q (w 0x2a8627080b9133d 0x68a551c4a71015 0x87c1234aa58306 0x6c00f81b3036e) (w 0x26942cd4aa78092 0x2aae47e86a29553 0x982556c1d30a09 0x1332557c17105ae)) (q (w 0xb442dc4ab1880e 0x153c25085cc9567 0x42c08388708a9f 0x4140808870956b) (w 0x223255bcab5064a 0x15fa1dfc3bd077e 0x206a55cc233128e 0xc2448d4abb852a))) (q (q (w 0x246e17b89bc8613 0x11aa4dec0f308d9 0x12143ff4abd8966 0x2b060618448957f) (w 0xe7a4f4c49f13d1 0x2b161f18ac3865e 0x1236292848d0b6d 0x70a563c49d1145)) (q (w 0x61c0ac826f0426 0x2b2e49e80189593 0x149426b83c30b6d 0x94052834e89af) (w 0x62012c65d0c16 0xbcc4194acd9192 0xb644db483384f6 0xbf40618270936f)))))) (q (q (q (q (q (w 0xc8a567c24904f6 0x9241414ad185b6 0x74c18a82c28507 0x28de51b803495a7) (w 0x207256ac1d30585 0x50c1924ad7890a 0x2ac411d4ad985b2 0xb6413183290212)) (q (w 0x2840484ab1807e 0x1a6c1248a5695b7 0x794191469b91fa 0x2b7616b826114af) (w 0x9ba56fc3150579 0x5aa570c2fb0312 0x101c2bf416b85ae 0x2b961a3842c95c7))) (q (q (w 0x7ca573c5790651 0xf740f94ae986d6 0x2bae0a2889b099a 0x2bb612a84190b35) (w 0x62a577c20b0645 0x53c13046438c86 0x85c5774af182ae 0x2bce127859a95df)) (q (w 0x174257ac221048d 0x140a090c11f0242 0x112a57bc46b07ee 0x1fd43564af98826) (w 0x1a6c13b817b0b42 0xec42b1850295f7 0x2bfe242888c95fb 0x1a32580c59f0d35)))) (q (q (q (w 0x240038b010522 0xc0c3d14b038016 0x1a5c09c8938960b 0x92c163881b064a) (w 0x1fd435683130d3a 0x2bd40d6817b04ea 0x7400d801f05e2 0x762b9869b0092)) (q (w 0x2d42d089dd0d59 0x1a6c275801d15f6 0x2c0c58088fd0d42 0x2c042b984ed0ae6) (w 0x5ac05281a4803b 0x5bc349869104ca 0x6940f481a68273 0x1a4c34880a5004a))) (q (q (w 0x961a3834d02de 0x9a416b82d90c2d 0x9342fb85ff004a 0xd341a38139049e) (w 0x5bc52a88b709aa 0x184a012c6930d22 0x16644d283c7136e 0x1a4c34884310866)) (q (w 0x17dc01a885a8273 0x1a443d686130c1a 0x182c01a41a58d26 0xf1c1a183810bee) (w 0x29405381a50782 0x7b40b481390142 0x1a7c1a584d10f9a 0x1a9c012869909ce))))) (q (q (q (q (w 0x23f43508691003a 0x129c224401d9606 0x6542c681b6834b 0xd8433e8277072a) (w 0x27742238821016a 0xad40e985bf093a 0x154c343852b0a0a 0xbbc20988670a7e)) (q (w 0x6c00f85a10d5a 0x1a6c02480470042 0x2400388fd0d42 0xe5200fc01d0016) (w 0x19f42e185c70b0e 0x1a3c223882106c2 0x8400d8ad7093a 0x104c2d086ad003a))) (q (q (w 0x2c00480070d36 0x7c0d3c8fd0d42 0x7c17481a6803f 0xe5200fc049008e) (w 0x264c1b0867d07f6 0x1ab42a487f906d6 0x2c00480070b42 0x199c34d80210036)) (q (w 0x7400f8019154e 0x6e0058009000e 0x1a44127824d0bed 0x7e20d81a4803b) (w 0x16ea010c0f708d9 0x68a023c2df0902 0x92024c23502da 0x2400386671606)))) (q (q (q (w 0x2455540258016 0x111a0d2c0070016 0x6920d3c41b092a 0x5c41344025804a) (w 0x4fc06841a585ae 0x743058613006e 0x10c41a6834b068e 0x7605286930b32)) (q (w 0x1eb4306803710c1 0x4fe349834d0696 0x5a409f813909a1 0x2940d2801d136e) (w 0x23f43508b030336 0x6c012829f0cf2 0x1c00580090d36 0x2940d2801d04ca))) (q (q (w 0xa7c33c88fd0d42 0x2400380250336 0x6c581869b0016 0x2605d80ce800f) (w 0x2e0b4824d04c9 0x6e12485a10d29 0x134c2ff81ef0c2d 0x994134824f156a)) (q (w 0x10c40b7800b068e 0x5b44f6401d8826 0x6044e584dc804b 0x68c0f487ac8273) (w 0x27b209fc99f0f1e 0x4fa0d1c4d30d4a 0x9601281a30272 0x1f4c1b683a30669))))))) (q (q (q (q (q (q (w 0xd341a387a4827f 0x9d624e84c48347 0xd0e25783030ba5 0x22ea1eec3dd14f1) (w 0x44407b44818502 0x1a4614d886e8b0f 0xd62349c4510161 0x12144a0469787a6)) (q (w 0x16dc4a483310912 0x2a7c43846998b36 0x276430680368d37 0x51400581a501a2) (w 0x1abc036869d814a 0x1a8612488788d3f 0x14c2353c0070f65 0x1c3d84531800e))) (q (q (w 0x14600380508d5b 0x1fb23d2c0070f85 0x1c4a947b1800e 0x1f0e00389268f67) (w 0x18a019c0070065 0x1c02f4063800e 0x1fb6003896280bf 0x25d2030c00700c1)) (q (w 0x1c4b2485b800e 0xc6003803090c3 0x2542437c0071241 0x1c54748fd800e) (w 0xa7c35086e6800f 0x66c1bb869f0dbe 0xb14194469f84f2 0x14342bb89218b8e)))) (q (q (q (w 0x33c05d88a0924f 0x28aa4a0c43d0136 0x5144a04951865a 0x5344c44941867e) (w 0x25440ae83c3069e 0x127404a83b31136 0x12ec385846d08d6 0x1abc02c805d1282)) (q (w 0x11641bb8885084a 0x2dc2d180cb086a 0xcfc21e809b019e 0x9401b415d828a) (w 0x11ec1a786630c22 0x246444d89510786 0x574324841b092a 0x3441bb80b9016e))) (q (q (w 0x10d404d8459019e 0x16c02c805d087a 0x10942d186af00da 0x57619f81450196) (w 0xc92442c2370f45 0x246614d814510fe 0x131a4a0c1150161 0x9d24a9c143090e)) (q (w 0x9ba13ac4050906 0x19e24b1c24904f6 0x1b7c0078011001a 0x2596549846c8cf3) (w 0x25d657682530bfd 0x1fa4090820f0f1d 0x12fc192420f8b9e 0x4434a44bf8b76))))) (q (q (q (q (w 0x1a56373800f001a 0x131c1ff81030f45 0x217a4c4c997098a 0xb9c3d8485f8a4a) (w 0x25fa4c9c5c30b7e 0x119c230812501fe 0x49410d879e92ff 0x29ac2e889c1098a)) (q (w 0x24cc216834d0696 0x10844d0479f892e 0x107420f8aa09343 0x136c223844d0ab6) (w 0x74c2b685049397 0x1a26304868893b3 0x29024f6c1d50a11 0x143c27a4a2b8f1a))) (q (q (w 0x1fd427386fe9483 0x2956270836b0dde 0xe6e1cc83370735 0x11d453cc46b0c91) (w 0x233419f82ed085a 0x1743798413088e 0x16a2547c05b00b2 0x86c05c80b702a6)) (q (w 0x7c499859b088e 0x1abc036841b0fb2 0x2e6509846c816f 0x19220a9c1f30995) (w 0x17426a80b70172 0x29bc065805b00b2 0x17425d8a8f0872 0x188a05bc5c900b2)))) (q (q (q (w 0x156c3f185ff024e 0x136c20f841d0432 0x1b4223844d09c2 0x139c2f940b98d5e) (w 0x2e41b586ef11ce 0x17240b4816f0dc6 0x1bfa537ca6f09aa 0x14fc2a4833f116a)) (q (w 0x1ec22685cd119a 0x1efc373444d80fa 0x5bc371829f14aa 0x1bbc19f88e709aa) (w 0xdb41b5836f119a 0x37c13c800b0172 0x10e404d844d016a 0x2dc36f8a8f14de))) (q (q (w 0x1e403b806d0b46 0x172402e80590976 0x24c01740b7893a 0x58a05cc0e101be) (w 0x158437d4163849a 0x143428a88c0889b 0x11c245ac07d00f6 0x121440c48c181ea)) (q (w 0x233616282689033 0x29e2473c47d0b6d 0x7ca52ac493092a 0x2ac22c4a6f8cde) (w 0xb8c4a5826894f3 0x2a3e29285b69297 0xc8a549c0f50581 0x2944014a9f83d2)))))) (q (q (q (q (q (w 0x132a401c2951036 0x143440b481b95ce 0x2a9e1d9846a9543 0x173a473c51b11cd) (w 0x2ad61808aab8aba 0x291a1f3c3e907cd 0x83c1924ae785ba 0x237e17888de95eb)) (q (w 0x15f257dc4131121 0x2212291c523046e 0x123c2dd48858466 0x49c224448f85be) (w 0x98a581c5d11603 0x9241314b07945a 0x2c2e04d82629613 0x1b9a586c1050649))) (q (q (w 0x14ac2df4b0f901a 0x164429585f09623 0x2c4e03e807b0b2a 0x128c58ac3030ba1) (w 0x27be25089ee962f 0x13320f3c1e70475 0x260a58cc3c70782 0x1bbc22886f30826)) (q (w 0x188c31980c506d6 0x285c0a2813d0dbe 0x12258dc6af00da 0x1bbc27386e30532) (w 0x184c06284d906d6 0x4f4311861f0c66 0x1abc0368143028a 0x19c457480c48093)))) (q (q (q (w 0x1b431186090c66 0x1242658b170d5e 0x1bec58980b71636 0x1bfc2e4853f0aa6) (w 0x219c2ad855d0a92 0x12743818b0f04d6 0x19b458b861e95d3 0x32c22c837703e6)) (q (w 0x2c6c02484cb15d2 0x1abc036849d016e 0x15742ad8b0f04d6 0x1bec2a486ff1626) (w 0x1724433853f0aa6 0x126587859f0e06 0x255a05bc0150161 0x21342684ae98492))) (q (q (w 0xde61bc84d2961f 0x1372589c09b0871 0x62a58dc5cf042e 0x53c269482f905e) (w 0x239602488e4963b 0x295258fc24904e5 0x1741ba84470676 0x104c1b0805b00b2)) (q (w 0x115c1c94a558de6 0x1bec28182ed0727 0x1f403b850d0a1e 0xe4a37dc5a30196) (w 0x1bec2688393867e 0x168c065807d00ee 0x147c42446fb94aa 0x205c1a588ed0a3a))))) (q (q (q (q (w 0x29400586fb0dde 0x1bee37986af00da 0x205c26883930ddd 0x168c065807d00ee) (w 0xd8626d83610de6 0x29fc2bc84870999 0x206c57789190652 0x147c2e382c5028a)) (q (w 0x1bcc03683610a1a 0x14fc4da84db09ba 0x4a42d443618df6 0x51440d8aef12c2) (w 0x171c1628a7515e2 0x1374357806d0a1a 0x2f441b439389b6 0x17dc30f80450316))) (q (q (w 0xd3c32e86630c3a 0xcb420384010416 0x15ec2be8b1d02e2 0xe4c45b84d309a2) (w 0x1b426e84db136a 0x2f61b084250d5e 0x1b9c2e182491445 0x15e61258b068727)) (q (w 0xd8437dc15d09a1 0xd840a2892686c3 0x1c0a05ec29b017a 0x1bca05ec0bd11ca) (w 0x1ffc14d848502ba 0x2f4383851b09a2 0x2baa05ec8e50e06 0x123c3d6866f15f6)))) (q (q (q (w 0x1b441285270a4a 0x1c1c3798485017a 0x1c2c286886c86c3 0x206e20883790092) (w 0x1bfc024870b06c2 0x14341bc4361817a 0x206c38543798b7e 0x206e05e86ff0092)) (q (w 0x1eb410686530475 0x8ea412c3250652 0x20de1928329041a 0x5bc16d89491049) (w 0x1494293814500da 0x22d42f687030536 0x124385881b0e0e 0xd8437d80bd0dfe))) (q (q (w 0x1c0c2d086e7050a 0x1bee024870b0b3a 0x187c424c36f150d 0x1c2c45a84d291cb) (w 0x572476c7070092 0x17b438184d50536 0x1bec05e86ff11da 0xd84024870b1036)) (q (w 0x57628d88b6817b 0x1c2c28d88b50dfd 0x10441bc43618092 0x16fa1bcc0490e16) (w 0x92458344119542 0x6dc14f86e70bdb 0x134c2688161067e 0x1044379829109d6))))))))) (q (q (q (q (q (q (q (q (w 0x2f436f807b00ee 0xde42df850d06ee 0x104638185c3058a 0x143420888f70dc5) (w 0xde437f84070b7e 0x1bee17988648823 0xba40dc04910ad 0x124c324881b1256)) (q (w 0x1144379889911a2 0x1dc49c80e1016a 0x16405e86df00f2 0xe4a02cc05d00b6) (w 0xa4402c881b0136 0xa4404d87e680b3 0x176554861280b7 0x2c0d289c90906))) (q (q (w 0x3864db86af00da 0xe4e26881a309a5 0x206e357806d0142 0x9244db850d01c2) (w 0x206c28e805c90af 0x1204131817102d2 0x26dc42b85c5058a 0x1bfc12486af00da)) (q (w 0x10e202ec29106f2 0x174379837988a2 0xa7c373824900b6 0x16605e86df00b2) (w 0x1bbc02c89db0dc5 0x1e5202cc7030822 0x16602c870706c2 0x143428a844d0b21)))) (q (q (q (w 0x124385807d00f6 0x754282405b8f2a 0x121431880a880bb 0x9a42dd8607049e) (w 0x2f4036894b04c2 0x200203ec5250a4e 0x195c3068837006a 0x16ec4a4861b0f5a)) (q (w 0x149429380bd00da 0x1b8c27386ef099e 0xa4416d807d02de 0x1bfc02d87950e06) (w 0x15cc2fa405b8e0e 0x10d202dc05900b6 0x171c286807d9196 0x35c427436180b6))) (q (q (w 0xd84208c0bd0dbe 0xd8602d85c70a1a 0xe041b3853b0069 0x2ae420884cf06f6) (w 0x11443778acf080e 0xb142408b0b0872 0x1b7c357806d06c2 0x1c0c2f586ff017a)) (q (w 0xa8c0cd824904f2 0x1c2c02c805b04d6 0x1ff437743618092 0x1eb430680350d3e) (w 0x38440d851d0a3e 0x17ac37f80bd00da 0x26dc13582a30336 0x1c2c02c805b04f2))))) (q (q (q (q (w 0xd8437982490092 0x386024870b1142 0x5ec0d681611055 0x1dc179825104de) (w 0x1c0c14380e100f6 0x36404d826486c3 0x1b7c03c8271016a 0x5843818287017a)) (q (w 0x1dc03d80e1035a 0xf449f848086cf 0x584124836705e2 0x1c0c03d8077035a) (w 0xf61b086eb01c2 0xb6418f89731289 0x26c0d28263058a 0x92413980b501b2))) (q (q (w 0x1abc03c807700da 0x17ac37f80bd0dbe 0x5ec381828701c2 0x16c17e82fb007a) (w 0x258c024870b00b2 0x2a9201ec03d02f6 0x8e4381828702de 0x17ac37f803d0dc6)) (q (w 0x124385805900b6 0x1674024870b1142 0x208201ec0490e16 0x2c2024c37b097a) (w 0x4f43d740598026 0x1b6323878e80b7 0xb6c03bc27b1175 0xc6007803080f3)))) (q (q (q (w 0x10ea03dc03d0fe5 0xac53d40bd8b3a 0x38603a83dc81b3 0x5aa18fc3f71275) (w 0xa44cf416b851a 0xd9e01585a886c3 0x1421eec41b0ded 0x2a2a208c03d021e)) (q (w 0x172451c443b8a32 0xc601e8030889b 0xec0da422b8456 0x44006868e8a77) (w 0x11222d4c03d001e 0x454177469f8f7e 0x44c01d80dc8d5f 0x214a36fc1470292))) (q (q (w 0x11aa371c0a5051e 0xf2412246e785da 0x5a43d446eb87d6 0xbcc50046ef882e) (w 0x25c07b46f3850a 0x1bfe28d874c8def 0x1c8a381c6b30e41 0x574391470782de)) (q (w 0x9ec428415d8e9a 0x1ea61b5886a8e17 0x1ebe3098625037d 0x207a3f9c1ff0579) (w 0xe743e347fd890a 0x23604680e49003 0x17a40dc1f1032d 0x2b404c40c7818e)))))) (q (q (q (q (q (w 0x21464ba859a909f 0x286a22bc03b08ad 0x14443098aef02aa 0xac415783c701fe) (w 0x1f745598a4912ee 0x11b207fc2cb04a2 0x139c29d4853825e 0x1f6e17887da8a77)) (q (w 0x1bda42bc13510a5 0x15243cf46f7825a 0x1e7e4998475082a 0x2196179828711b1) (w 0x196a450c5e30a05 0xf4007800d0022 0x22ee11b8a24916b 0x1424281822703ad))) (q (q (w 0x23de17f85d291db 0x27da48cc13512a9 0x11aa493c03d0022 0x24ae01e80510752) (w 0x24e601e85310a09 0x1e1207fc28701fd 0x9340b5493b85fe 0x241a4a2c5fb0f5a)) (q (w 0x241e01e84b10966 0x252e01e801113e9 0x1e4a4aac1ff02ed 0x1a9a4b9c4170832) (w 0xf429846a7807a 0x1ab601e86ac8a63 0xe2028c03d00a1 0xf43d24039807a)))) (q (q (q (w 0x1ec601e87b08f4b 0x1eca47fc03d11fd 0xf43e147b3807a 0x4601e80108f87) (w 0x3a006c03d0019 0xf43f6400f807a 0x216e01e885a8fdb 0x2412430c03d10c1)) (q (w 0xf44374905807a 0x23f601e88fc90df 0x264a003c03d000d 0x2ac1bc403d807a) (w 0x158c2b2800c9327 0x27260e482bc933f 0x2a7a4edc1eb14ad 0x17ac01e49f583de))) (q (q (w 0x2806172805093ef 0x7440074a1b85ce 0x3fe17980fe83a3 0xa6e14d82870e1d) (w 0x20c2387c2e5129d 0x20740f4820f020a 0xb6c56883250f2a 0x288e1d680509063)) (q (w 0x2896236846b01de 0x8124c8c4151321 0x164252ac58b0b0a 0x1d6252bc5650482) (w 0x91a53ac75f1082 0x7e60da81b303f2 0x1a2a123c3b311d9 0xc9253dc00d0022))))) (q (q (q (q (w 0xecc2814a7f85b6 0x10f40698434950f 0x2a7e0c8827681a7 0x20da550c1690bed) (w 0x2aa60a282db0f2e 0xe5255cc63701c9 0x19641864ad185da 0x2bee306803495d7)) (q (w 0x28de0a18145146d 0x2c2e4b2890108e1 0x270c21986ef0859 0xd2c42186ef8f9a) (w 0x29ee0078a7a9643 0x2c8e0c0855709b9 0xbe0968097005d 0x25e02883ad0fd9))) (q (q (w 0x142096c79304dd 0x20e43be426f85ce 0x6ac0af4b258f06 0x1440d5c173040a) (w 0x25941ab82bb01de 0x12c427684eb0dce 0x2c9c15b8964964f 0x2ca612487b4964f)) (q (w 0x2c9a595c4850859 0x174436c4b278b3a 0x2cbe445877c965b 0x2cb2598c5f30b7d) (w 0x11ac592849305e2 0x171c593833f13da 0x13b2596c965056e 0xe9407780510356)))) (q (q (q (w 0x259415d82b7165a 0x167c064815e8357 0x2cce1b5875a965b 0x1e1259ac9370ef9) (w 0x12743c54b37893a 0x2cee44e872e9673 0x1a4033859f0639 0x21aa0d5c1ab164e)) (q (w 0xc763c287791666 0x2c9e3af8b350f05 0x2cd60cb85f10b25 0x12c41fb80690b8e) (w 0x139c238846b056e 0xbb41ad804f079e 0x2cf60d5801706ba 0x2cae3c58b2b0ed9))) (q (q (w 0x5c59e84e306b5 0x2e45094b3d8356 0xc4c0a384390546 0xd641c5838f09ce) (w 0x19c00b879b074a 0x1e2a151c96501de 0x297c3bd46d98db2 0x1be43658830967f)) (q (w 0x297c3be4b418d92 0x1b6459f82911682 0xec419f85c705e2 0x259415b82a308d6) (w 0x1b625a0c1ab167a 0xcfc0d582a30fb6 0x171c5a083f113da 0xa8e59e8965056e))))))) (q (q (q (q (q (q (w 0x1354364816f0e51 0x2cf62e886d88fb7 0x2d0e2358b418926 0xd641e589ed0f36) (w 0xbc419f82a309c6 0xadc2e381ab002e 0x3dc23841ab92ca 0x5c1ae804d0547)) (q (w 0x6ac03382ed0026 0x2d1e2098746968b 0x1f7e3b387df0e31 0x1d9a5a4c541115d) (w 0x44c0594b4b8826 0x32206ec0dd01be 0x201a064c15f0b42 0x1b0c26840df8496))) (q (q (w 0xe2c21c4807964a 0x2d3e3fb8760969b 0xd6402680f712c9 0x19c0d580170026) (w 0x2d4e08780f696a3 0x2d563a9893d0e99 0x2d4c21c4b579472 0xe2c033801312ca)) (q (w 0x6ae0d58b4516a2 0x11ba151c0130545 0xa8c5a2c135025e 0x2cfe59f87888547) (w 0xd74176804d0545 0x1ed43a142a3802e 0x1cc43c482930e62 0x8b411285048f6b)))) (q (q (q (w 0x173c2a48b3696a3 0x233c0af4b598ba2 0x20e43c24b5b839e 0x2d7e2e88b5d8efe) (w 0x1b0c3be850f0f05 0x3c03d8b5a96c3 0xcfc176846b026a 0x3a03dc2a30356)) (q (w 0x57a151c315062e 0x8a61148b5b839e 0x2c2a5b1c5e508d5 0x4c1ac804d01ee) (w 0x2c2a5b2c065002e 0x2d941c5843916a6 0x2d44032807b0026 0x1d7449b877a80f7))) (q (q (w 0x1ec0074b658f02 0x233a03dc1ab10ae 0x215c0078229067e 0xd7a03dc07b0356) (w 0x1e020d5c387079e 0x1b0c2dc4229927a 0xbc42ef8b4086bf 0x8b40d5833f0b26)) (q (w 0x2545a941ab8442 0xcfc1788b5e8443 0x11ac0d585e50926 0x177c2df41ab85da) (w 0x2d4e03484ba8d87 0xbb40d5846b0d86 0x1ae41ae41ab80ca 0x1ae62388011001a))))) (q (q (q (q (w 0x1b0e1768b450f36 0x2d7e3a588390e99 0x2d140d586c30635 0x9ec39f46c385da) (w 0x1b243434b678522 0x4400685a916d3 0xbb45a2833f0f36 0x1a1c41c801896d7)) (q (w 0xbc419f8b4296db 0x1ec0d58b6b05da 0x2d0e00680188357 0x6ac23882b70b8d) (w 0xd620d5c6c305da 0x11ac1e58339169a 0x1b0e585812f0442 0xf3c2074b6b8356))) (q (q (w 0x17945b54b6f870e 0x2dc62a9877c96d7 0x2dce58582210871 0x1b0a5baca4308d5) (w 0x6ac178833f1682 0x20243b046c396d6 0x1d04574871c96d7 0x177c5a9831a96ef)) (q (w 0x10e41c58a4308d6 0x1b0c58585bf0442 0x18a0d5c1ab10ae 0x2d0218dc9010672) (w 0x171c178833f16c6 0x3d418d846b056e 0x6ae0d5807b1616 0x1d9a361c24b114d)))) (q (q (q (w 0x1d945a0c755126e 0x1d2c288874c96a7 0x2de62a4874c96c7 0x1d4c3a182510f69) (w 0x2dee5a3859a8f6b 0x1dfc3b089370f09 0x341f888c096fb 0x1ee418d846a96ff)) (q (w 0x2e062e8868a8637 0x1ae25c1c22d0a05 0xc7c23546b985da 0xbb45a28b830d72) (w 0x2e0e11487888d73 0x2e163a9824b04c5 0x2d325c3cb510355 0x11ac2368a430442))) (q (q (w 0x28ae51585029713 0x64273816f0ccd 0x3426a84d10a36 0x17945c44b8b8022) (w 0x1ec0d586b910ae 0x3dc02588ec971b 0x2e025c7ca4308e2 0x2e341788b8f06a6)) (q (w 0x1ec0d586b910ae 0x2d345154b8d8926 0x344b283f70442 0x1ae442b8b89171a) (w 0x1ae65c3807b0356 0x182515c95d0019 0x15c2116c22d0f1a 0x124c5c0478d89c6)))))) (q (q (q (q (q (w 0x179c1fb8011169b 0x2304235822d0a06 0x1ec17882ed168a 0x1412116c6b90356) (w 0x1ae451281cd0bc6 0x237c3454b458356 0x28940e68b450a0a 0x6ac03d8aa70f72)) (q (w 0x2e2c2d448df8d72 0x12c42818a430b7e 0x1ec19f85df0bce 0x215c46f8b870356) (w 0x11c415d85088bcf 0xd4c5a64b459486 0x6ac03d82f1168a 0x1ae446f8b8716fe))) (q (q (w 0x1ee2f3822d10ae 0x1e020d5c88d0ed5 0x1e1a116c7871192 0x2da22f3c77b0d92) (w 0x16a4008800f001a 0x1d04508872e8d73 0x3456648df8ea2 0x1ed2508c00f0b52)) (q (w 0x2ba438d47b58fc6 0x57c0304b458e7e 0x1f745b185b6969b 0x1db4413871e96c7) (w 0x2e0651c875296d3 0x14125c3c2bb08e5 0x25625c5c1cd0ac2 0x1cea4acc4b10ad6)))) (q (q (q (w 0xd625c6c7291652 0x23243c54b8f89ce 0x20e43b248c98f0a 0x2e4e27183589723) (w 0x2e562a485530ef1 0x2e5e2dd881f1229 0x1d7a5ccc2cb1081 0x1fdc3a24b9b8fee)) (q (w 0x2e644b8873a8fef 0x2e6c48487f70596 0x2e6e2ec85928fef 0x3dc00685690482) (w 0x11c43cd8abd08d6 0xd64277804d079e 0x2a5c3b24b9d9486 0x2e7e3648915152f))) (q (q (w 0x11ac5c480671201 0xa2417988de9743 0x1d443c3872f0e82 0x2e865d086e691bf) (w 0x2dcc46f833f173d 0x1ae25b9cba10966 0x2dca5cfc4b10966 0x2e741c585a109ce)) (q (w 0xbe43a54b7390da 0x2e9617c87509747 0x2e8a5d3c96b09a1 0x17445d4c5cd0aa6) (w 0x2eb619f86d89757 0xcfc5d68ba91679 0x2e845b98ba98926 0x2ebe404875e975b))))) (q (q (q (q (w 0xd6448bc9170b8d 0x124c5d54359975a 0x4c60988220975b 0x2dcc2738bad1701) (w 0x1f8a1accba106b2 0x17dc5254b739746 0x1d7a5d6c1871747 0x26fc02f4bb19042)) (q (w 0x2e2420880951767 0x87440d4bb588da 0x10e45da85d90b26 0x140c28283ad05da) (w 0xe1c1c583590ac2 0x135210ecb9d09ce 0x28f44a5481b8e0e 0x2e760068927116a))) (q (q (w 0x11c4366801311d9 0x134027846b11db 0x11c25dbc35d05da 0x16a2098c46b0262) (w 0x28e440d4bb9973a 0x20b40af4bbb867e 0x87610e8bba905b 0x3ac0788bb300a1)) (q (w 0x2645d98b349777 0x1945dd846d0266 0x2dd25d9ca19075a 0x13402783cb11da) (w 0xd6410e8b8f09ce 0xd660998098843b 0xaca5dec1d10a09 0xbfc3994bbf85a2)))) (q (q (q (w 0x1ed651c87b51783 0x24025e1c21d09d9 0x2d8446543f387e6 0x2f1e49e8766978b) (w 0x2d745e4cb950b99 0x2f2e10e8bc496bb 0x20b25e6c9bf00a1 0x140402f882d82e6)) (q (w 0x2ed420880950a7e 0x1b9c1ab84391712 0x2f0c10e84eb0716 0x1b9e5e5846d08d6) (w 0x14125e1c0f100bd 0x2f462b68bcf838e 0x1ffe3ff87dd0e99 0x1e2a5e9c17302bd))) (q (q (w 0x23b25eac783127a 0xd74176804d009e 0x16a40078acc86bb 0x15b45de806091db) (w 0x2842476c0ad11da 0x23b4028833f17a2 0xd741ab833f0872 0xe1c4ac86e70966)) (q (w 0x2f2c275838b0706 0x2b2c53d435d843a 0x1e521c1c00d001e 0x124c46486dd0dfe) (w 0xcfc373835d17aa 0x89c284435d843a 0x17642df46e78a06 0x23b654a871a8dff)))))))) (q (q (q (q (q (q (q (w 0x87419f86ff16b9 0x25661ae8ba10926 0x16fc5c485d90be5 0x25641ae821d176e) (w 0x1da4476873e92b3 0x12cc2eb8bb491db 0x16fc0338901075a 0xbb4521838b0872)) (q (w 0x17cc1ae89591432 0x8761ae821d0b7e 0xd7621881090859 0x11aa4acc2f30e6d) (w 0x1aa439f48c39186 0x75a54ac74f0e5a 0x75e02580ed00c2 0x1cd2565c8210ea9))) (q (q (w 0x208439a4acd9476 0x2ede1b5884a976b 0x2b3639a84071599 0x1a5400c806b01fd) (w 0x252c00788b50b52 0x1cf449b873a9797 0x2f440284bd78e6a 0x2eea5ecc00d01da)) (q (w 0x11b41e589010ac2 0x2af62598067157a 0x7025edc0eb00a1 0x70615982b10426) (w 0x7a62bf81e90af5 0x11b423884b11201 0x8ac5a6857097bb 0x234c39e4b4d8a0a)))) (q (q (q (w 0x2f860e88b4c97bf 0x10e257bc3b115ed 0x104c3b64be3815e 0x2f9e24e878897cb) (w 0x1d1a595cbe51655 0x1d4a5f4c751090a 0x2a5c3be49d193a2 0x1df457f8764952f)) (q (w 0x2fb62e6855317d7 0x2d3a5f7c2f90e89 0x2fc639887430306 0x2f94446836b0091) (w 0x17c5e540498eda 0x2f2e2a488da911b 0x2fce3a8898d0f15 0x1e0a4c4c9e91311))) (q (q (w 0x167410e49e9890a 0x1cc4354874297eb 0x2bdc45f4bf78ea6 0x19c11048bf8dce) (w 0x2fe60988b0b1202 0x1d443c189a70e81 0x1cf44c78720934f 0x269c226815c931f)) (q (w 0x2fd419f859f1192 0x8741ad84e909c6 0x22be2a488ae889b 0x8742748bf516ad) (w 0x18c02f83829193 0x4c421c438380c2 0xc725fac5ab134f 0x2fd218ec6d9127a))))) (q (q (q (q (w 0x11344648bf59486 0x1a425c48c9843a 0x23242718bf48973 0x16fa226c21d089a) (w 0x87422685a58b4a 0x140c3738570843b 0x15c62b08096889b 0x1e8a464cb5b001d)) (q (w 0x17c5084b5b956a 0x164a5fac06100c6 0x3c4648967043e 0x2fee24287649193) (w 0x1e2c3be87a90ebd 0x2ff62e6868a8f53 0x2f2436c4bff8a7e 0x300e0ea82c29803))) (q (q (w 0x1cf24f4c9e90ecd 0x22dc397493b9276 0x301e0b7872e980b 0x199a0d4c1a9045d) (w 0x22943a14c09913a 0x2db619f8b6c9817 0x1ca439d816f0901 0x14546034c0d8ef6)) (q (w 0x29c2607c4d509a2 0x30463c78a71883e 0x2ffe4608bff0a05 0x2894609c2e50b8d) (w 0x3bc0284c15843a 0x305e235846d0796 0x24040e480690191 0x232260cc46b182e)))) (q (q (q (w 0x306425885d916de 0x2caa464c21d157a 0x2db255ec49317da 0x2cae18d89231182) (w 0x18419f886d173d 0xc6c49188c11656 0x22043454b2b843a 0x248c46086871656)) (q (w 0x2cae10e831b0926 0x72415e82e5100d 0x1c5a5b6c33f182e 0x1f7c5c888031072) (w 0x168401780db11da 0x1440a383570166 0xaf41628bc505ca 0x124c258800f039e))) (q (q (w 0x13ac1c5838f16da 0x2cac009807b067e 0x8745ee80ef01e6 0x7243f988c8805f) (w 0x2ce10e807b182e 0x64c59d86c91819 0xb14177823f045e 0x2e7c2b481cf057a)) (q (w 0x21b45ee80ef067e 0x874595807b0166 0x90411740b3805e 0x3c2b481cf031a) (w 0x2cc2738a430f36 0x1ec5ee80f3005e 0x2f12017cb2b043a 0x1e1a059c02f1662)))))) (q (q (q (q (q (w 0xe3e3bd80db8f8a 0xb943efc7db1675 0x305c27381c9057a 0x2cac03d833f16ea) (w 0x1f7a3f9c0b3043a 0x22c2fb48c9867e 0x247c51888211496 0x145429386cb0eb2)) (q (w 0xbba476c5b914da 0x26243ac4b6d81de 0x86c29385b50d96 0x29b42e684d10d92) (w 0x1b6459e87a911da 0x53419f88c909ce 0x124c059802f1656 0x154c39448c98fe6))) (q (q (w 0x23b62e684d502de 0x223a4c4c8810ef5 0xbc249833f11da 0x22c41748ed8fe6) (w 0x28c441087bf15de 0x12ec5a783d7123e 0x1d8436d87090926 0x2cf60c6822e905f)) (q (w 0x20be3c48291105d 0x1b25c8c143106d 0x154c36585290606 0x7b42e6806d8436) (w 0x174453684d509a2 0x3c1eb882f17db 0xae42c1858b167a 0xedc2e38007058a)))) (q (q (q (w 0x23b40cd84e7171e 0x11c450c88c90b66 0xcfc3f984931246 0x2cac0a6821d00f6) (w 0xbe0598573005e 0x302442d8967001d 0xcfc15e87b903fe 0x3cc23583b100f6)) (q (w 0x87451281cd08da 0x276450840b3805e 0x1ee40ff8b4d01e6 0x2e3c15e81cd01e6) (w 0xf2c1d881cd0166 0x11ac2368a25182a 0xbc10e807b067e 0x3d45698b7e8167))) (q (q (w 0xae428447f38966 0x22c4345482f88e2 0xd645bf48c98032 0x74c02881151192) (w 0x300c24982c3039a 0xafa1acc82f08d2 0x124c5ff88c988d2 0x1584464850291db)) (q (w 0xbc10e807b11da 0x87403d89310166 0x2ecc5bf48ed805e 0x140402881151812) (w 0x11a416181cd03a6 0x1fcc6044967905e 0x20bc1e58a1b12ce 0x11a46014967867e))))) (q (q (q (q (w 0xe1c4b349d993da 0xbc05989d909de 0xe1e476807b043a 0x141c29f856117f9) (w 0xf2c46084710572 0x124c4768387171e 0x87401780b313b2 0x2324059438780f6)) (q (w 0x2fd2476c07b043a 0x113428185dd0b8a 0xcfc57b88ed1182 0x87401780b313b2) (w 0x2fd2226c38700f6 0x286c4ec83590fe6 0x113419f882f0796 0x87403d80b3070e))) (q (q (w 0xcfc44e402f805e 0x290c46084e50cce 0x24c4017821d09c6 0xe0a059c07b043a) (w 0x87449888c91182 0xbc2ce80b300f6 0xd663c68a428167 0x1ec059894f1449)) (q (w 0x45454440b3843a 0xbb4521838b0872 0x20bc03d821d08d2 0xbc2d280b3043a) (w 0x1841ac85048707 0x2e4c1d88be10762 0xae40ff859d0796 0x11ac2368a2501e6)))) (q (q (q (w 0x87405983830f72 0x1f3c39d40b3805e 0xd662e6855302de 0x1b641ac88810e51) (w 0x167c2d584390136 0xcfc27184e506b6 0x1f6c59243598926 0xcfc1ac831d09d2)) (q (w 0x272460b431d8b3a 0x1ec2e3831d0636 0xc76059802f043a 0x11c4077895f1725) (w 0x874017831d1246 0x124c19f8c010166 0x1694017859d0166 0x13a45964359805e))) (q (q (w 0xae40ff806916ea 0x11b418d8c171202 0x2cc18e835908d6 0x42017c02f043a) (w 0x2ce50c8af70dce 0x154c10ec80b0e75 0x139c3ef431d8b9a 0xfb41fb859286b3)) (q (w 0xe0e120881486b7 0xd6c1aa824300a1 0xe0a1c3c33f157a 0x1b641c3801116de) (w 0x3bc249833f09de 0xce42388a190166 0x2cc19f8359005e 0x8121acc02f0672))))))) (q (q (q (q (q (q (w 0x1d921c1c1c50352 0x22041c3c7591146 0xbfc39f43ed8926 0xd662f88358889b) (w 0x2cc249833f16b9 0xd661ac802f0672 0x174410e88771275 0x14411e8b9a88d3)) (q (w 0x15a41a9835509de 0x14411f8b9a8b57 0x1b241c346e78ad2 0x1dac2098bb08f1b) (w 0x16ac37383510f1a 0x445b78493067e 0x2cc1ac8a190962 0xbc19c847101de))) (q (q (w 0xbc19c80b3178a 0xd64609805086b3 0xbc19c847101de 0x2fb402487608b57) (w 0xd5425d849307ae 0xcfc2d583b706a2 0xd642d980b31432 0x1262b9802f0672)) (q (w 0x1b9e2e383551401 0x13aa3c6c16f0e49 0xbc2d583510092 0x17142ee83828093) (w 0xd4402882e5047a 0x444fb84eb09da 0x286403d80490962 0xce423880ef06b2)))) (q (q (q (w 0x2cc5d44049805e 0x8f601780490672 0xd462da851512e1 0x8bc0bd81910fed) (w 0x15a407184ef0482 0x1b2448a8a968323 0x17dc12c887886b3 0x5b40b284830c26)) (q (w 0x1c143b5872f0356 0x13541ac87510dae 0xcfc0c8835309ce 0x76c07c832b00f6) (w 0x5423886cd0096 0x4400b80b30092 0x12c401783391432 0xce40598bc5047a))) (q (q (w 0x161c2e3407b805e 0x12403d84711432 0x11ac0178339002a 0xc72024c02f0672) (w 0x2cc19f86d90926 0xce4024859f0b3a 0x121439b407b805e 0x1d0443d876a82cb)) (q (w 0x1ec235416d8ea2 0xbc19c80490b4a 0x12609e878e805f 0x1cc43bf8b490e85) (w 0x1c940c1873680f7 0x1d4c2cb87328323 0xbe44e841db8e96 0xce644e872c847b))))) (q (q (q (q (w 0x11ca1acc81d0ef9 0x2ca21c1c01101e6 0x1e1c3a082898512 0x20c43be45a58e5e) (w 0xa4452f86f90d96 0x1b661d780108b57 0x2ab21d7c3af00c5 0x344a547cf8aca)) (q (w 0x10f434984348fef 0x3bc1d480508d27 0x3a1d4c46d08d6 0x2056161822f01e6) (w 0x1a544a58289124d 0xebe1d7879a8513 0xbc418a83170511 0x1e6e5bf87b88513))) (q (q (w 0xa22417c4850ea9 0xc5c1898315001a 0x20be417875e8513 0xaba226c44d0f11) (w 0x23ba44ec2d10496 0x232615785cf0372 0x1e4a0edc8db03b5 0x1b0c3858123010e)) (q (w 0x2004235408784a2 0x154c2e684930247 0x1eb44f3878e8e17 0xb6c0b782690212) (w 0x2ad41818a0509ae 0x1be43658729103a 0x135e2d582910e16 0xcb4108839f09f9)))) (q (q (q (w 0x135428b862d0c7e 0x22dc1f2870b81b2 0x301c15483010876 0x22045b8886310d6) (w 0x1c143be8ba50e5e 0x135e22d85ab09ae 0x21042d5c25b0d31 0x145421d87db10fa)) (q (w 0x2006331834e8d33 0xbe445b816f0e15 0x10ec10b83e5139a 0x29c005818a8e17) (w 0xbfc42186130c8a 0x1b84392861f00ae 0xf94014843b0e16 0xa4422d82170252))) (q (q (w 0x297c2a985cd10d6 0x114450942ff90c6 0xbc385c435087a 0xbfc437846d0b0a) (w 0x135c27785cd0926 0xb6413442ff8aa6 0x26c46648ed814e 0x2bca466c43d0b8e)) (q (w 0x4a406c836113ae 0x13742e685cf07ca 0xd1c09c817d09b6 0xd860b7829309aa) (w 0x186c09082d90649 0x14a433d86810c3e 0x93c01248ef93ea 0x19ec294803f155e)))))) (q (q (q (q (q (w 0x23ba4a5c2930c3e 0xd842ad894b0606 0xd1c45b83c50272 0xd860b7829309aa) (w 0x29c0b1882304c9 0x14a433d86810c36 0xd843b248ef8526 0xa4c286802f119a)) (q (w 0x1b2c39488b702de 0x135c2d982ff0df2 0x55c2cd42ff8ae6 0x15c322818b087e) (w 0x165c1f283010252 0x154c26e886b14be 0x135e0a184cc82af 0x2c122cbc9f50d49))) (q (q (w 0x233624686a5891e 0x7cc24581430991 0x22cc017494b8f5a 0x484265494f867e) (w 0x1eb4338878f03e6 0x12245474967808a 0x27661d683d49393 0x1382149c2931399)) (q (w 0x16ea500c02b0052 0x142547c2df161a 0xf1c2684a97839a 0x1dac1a681ab155b) (w 0x6042ae84dc8357 0x1e3c4a487ac8303 0x2bce25084a3157b 0x1342586c1f30999)))) (q (q (q (w 0x51458c84cd077a 0x174446683609633 0x60450084f10ff6 0xaf40778a969653) (w 0x282c1b04a97857e 0x15cc50084f11652 0x187c336894a9653 0x1fec2e883030f1e)) (q (w 0x2ca43b58a051392 0x15cc5008181130e 0x127417f84ef06ee 0x2cae33681f29653) (w 0x1742596ca4d060d 0x156c2ae8a05119a 0x1c9437086b70b9a 0x233624e8b290e5e))) (q (q (w 0x9be54b870f04dd 0x2ca61d6840d07a9 0x16cc278857306c1 0x19b41df81f286c3) (w 0x131c26281210c3e 0x2ca62958b28877f 0xd86500898706c1 0x1d1c2e882f104dd)) (q (w 0xd8659483610dba 0x1a0a5a4c3db09b5 0x5ac26a82d9078a 0x5ae45b829904c2) (w 0xd86295802f06c1 0x1c8c02882e70b8d 0x121c4b38a3903ba 0x1fec2ae83bf0906))))) (q (q (q (q (w 0xefe37086b70b9a 0x1c92493c00d124d 0xddc2b98361077e 0x2334295802f1652) (w 0xd8624e82ff09de 0xc9a1dfc1cd0a09 0x2bca466c07100e6 0x2d364e48a05156a)) (q (w 0xeb4206835707a9 0x282c4a543d58a5a 0xa5c054440d9392 0xfc11a81a51297) (w 0x93c54b8529058a 0x22dc26a816b078a 0x19b42068751180e 0x1e3c30f86270c8e))) (q (q (w 0x174417884f10606 0x156c2ae82931402 0xddc51c82910b9a 0x281455e403f884a) (w 0x157441889c90606 0xa44149c5cd0ab6 0xfc35b86e10e5e 0x10360898438807f)) (q (w 0x13ba323c8b70e45 0xf542b9849d007e 0xfe27782ff06c2 0x215c0ca82770f69) (w 0x24c25d84b905ca 0x11b44b280510026 0x284c08a82a71282 0x171c21a843d08a2)))) (q (q (q (w 0xf5401f852b005e 0xfe27782ff06c2 0x1e3c0f9813d0991 0x65636e874e8127) (w 0x19c43c781f30275 0x1cfa09dc0450f5a 0xc0435242a780ee 0x123450582ff9062)) (q (w 0x1c04369828d095a 0xd8639687690f0e 0x1b4c24687fb05fd 0x282c3b487870e02) (w 0xfc3968787051a 0x141a1b0c03f06c2 0x1fdc1d88563170e 0x1a32264c311061e))) (q (q (w 0x1fda352c85b150e 0x1a942b18565137a 0x2cd235bc4c90f72 0x102c1ad850703e2) (w 0x17c62f883b10ac6 0x2a0c17781150879 0x12ec09a80f31232 0x1d3c35b84b90be2)) (q (w 0xbc16d86b1054e 0x1cb40b783610f0e 0x13da153c4ef007e 0x5f40df43618a2a) (w 0xc043c7862d06c2 0x1b4c25684af167e 0x154c3c38a0b0e02 0x1dec2a988db0ef6)))))))))) (q (q (q (q (w 0xfc15389890e5a 0x1cfc226828282fb 0x132413742838e5a 0x13bc0178b290506) (w 0x1fda153c03f02fa 0x9bc09a830f15fa 0xbc59482a70506 0x654277803f02fa)) (q (w 0x2f9a0bec03f17ce 0x19bc0494195807e 0x13143d683db0507 0x17321b0c953054f) (w 0x5f43bd8553032a 0x22dc396417d807e 0xfe01f817d0a1a 0x5840b987cd0cf9))) (q (q (w 0xe020bec2051526 0x57a0cac0350782 0xf060b989bf129a 0xe0a256c04d012d) (w 0x13261d98afd0f9e 0x2d6a2f8c4850d45 0x128c4e486b79292 0x8c035868f0942)) (q (w 0x28940ee84c90f72 0x28940e683c10926 0x27b21e0c03f0926 0x205c3b547b5875a) (w 0x14bc51249198ebe 0x196a1e0c4930782 0x1f743a2494d8fba 0x27b601a83809313)))) (q (w 0x10cc29480a50329 0x2694268867f0c16 0x5a420c84170bfe 0x1dac1a587cd085a) (w 0xcac6d70ebe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008533760098310),(3,1153060606049755323),(4,252231817850200084),(5,3758383124),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1148524568480202803),(14,25692477824134194277777414),(15,8523571222),(16,8191340759310620917906),(17,106663500726279),(18,12961514585457818947677277351336607750),(22,106663500726409),(23,129758010237125),(24,113261375971486),(25,109414427410578),(26,145138219417609),(27,145140367032329),(28,13423018121),(30,140754468872379),(31,76775940216085130530586751),(34,1842014031989407760),(35,8389353501),(36,14462598659850205528070),(40,13691617436),(43,14942214005766452543494),(44,89620667891861),(45,23576857594774247088193542),(46,1071986469458370723),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,106663500726289),(54,318525399447727610314521274080838445006864),(59,4026982436),(60,8389058596),(61,9371999931824090366065),(62,14497259628),(67,23576488731958614748880912),(70,10404224894390134603803),(73,533618581179717113321777968848444403613702),(75,8892402629446632571036),(88,85772108734610),(89,1062978719374196931),(91,107212853936277),(92,65288783480752204265234568),(94,16711622782),(98,10256813081834014621720),(99,873787398823288983),(100,9408623197396797784227),(105,117111142949015),(108,14462675234789779685392),(109,138555109081195),(110,65289816507423682427240584),(111,68723637968922),(112,14462675240287337824262),(125,1270046982970499095),(127,4612231016108666576912),(144,8523096095),(145,999919522189000811),(150,1582191375910432450352649271918608),(152,120410080755861),(156,30789480030244),(157,152462120391747042126262166423945588375558),(159,99740291233319584879116355),(163,10805821596),(164,10805821592),(165,10805805208),(169,101553901341682612642054176),(171,4685954932111841558534),(174,1080966176425615418),(177,30789077327892),(178,954863184950042678),(181,307045703881365732269500956688),(182,1135023666813649020),(186,11275640994),(187,11544076450),(188,11544101029),(190,321262946046712819873436580369767649845333),(192,8523210793),(197,10846928735012546469922),(200,954863187835650087),(202,5111692167147744225794441813000232),(203,97318457409704),(204,100067236438178),(209,25692219484141622464217094),(210,3758465044),(211,745542),(212,589329885639389040764133908645),(213,138552693194829),(224,737844302162181460226912567322),(232,1058459173606678686),(235,66195846798365096429199515),(237,9371999934024053153902),(241,562984042241605677),(243,11216124833512066236456),(244,62129789599789),(249,12396716465226540220488),(251,130857655943341),(252,72544109294885952004866184),(263,118479416074478498493890566),(264,1342104577746755623),(270,1053942376886517854),(272,102265185853589),(276,136355549012088),(277,131405465313438),(278,1135043461646319684),(285,11216124826914795126824),(286,1144016572147818555),(290,131955422773452),(291,71335294313373298058428578),(311,9335110967619680190651),(314,69826572361805),(321,65134443656097022316911044853810462726),(324,9408956483561976193192),(329,4686035996356452155398),(331,32988570394649),(333,100065759666233),(334,819747501359702073),(337,1148531167496462499),(339,152462120675700776578307898578888133050374),(359,32439351353369),(373,16912982202),(374,14228742341),(383,2576175530366135190100755305594886),(387,2576059161281805791331996049473542),(388,8523309087),(397,8634076146023091626146),(398,128655075303518),(399,1058468521871622306),(411,13826056389),(412,136350717116484),(417,8523726879),(424,579412158048347010827167350810),(428,138554169442396),(429,9445818463006825767088),(430,46734747664413),(431,131957099831356),(432,152462120675723060707977861117704180727814),(433,4899495958),(435,2619644842743326457872),(440,13423403202),(441,13826064583),(442,13826056386),(444,117111478493332),(449,67103463590368790980288686),(451,1053958874459881566),(455,138555110015096),(457,3984879541283960520710),(461,8560262142083779338376),(468,999919526887252140),(471,1148538315395580050),(477,99740438883837766401540138),(479,1071986469458370733),(480,42208100647482305122842280394706903135),(490,8892389109851255054537),(494,232760536037107319030314844166),(499,7449755727),(502,1053964922579910783),(505,131407344656581),(506,8560293671679284551816),(516,9187383865151929393302),(518,118761551306909),(519,114912791199944),(520,112161730027669),(532,46733002686500),(541,876589),(550,1144050657008746559),(555,9150562458240799809673),(564,9372026982010096443486),(576,66524480462884),(582,8389304397),(583,8389304349),(594,745551),(596,8523571279),(598,8892402629446632841388),(602,17047478490),(604,17047478447),(607,563002184384872504),(612,72846488553452171605598395),(619,6174670877),(623,30790016876569),(656,1747465382480273424),(657,68727060938797),(664,139104127639708),(668,138554573168874),(669,72845197051658138817970329),(679,8523751503),(696,9408924974309382127772),(700,959374476796452920),(707,851282594758877330),(715,34088618926121),(722,9298276005924035330110),(724,1135020367473262716),(725,309517653475116592239019859984),(734,8389361709),(755,1135043461243666500),(758,959374476796428343),(760,7822293274650800529501),(763,1751936541212688390),(764,117570913897317607925743622),(765,1769950939722170374),(766,62129789829193),(767,1787965338231652358),(768,34088619008022),(769,1805979736741134342),(770,1823994135250616326),(771,1805985234970443792),(772,15089787958356128956422),(775,3252489),(776,3350793),(777,1747438439814627344),(778,30789345779744),(779,1783467236833591312),(780,14794640053176776130566),(781,1823999633479925776),(782,3186983),(783,14351918195407746891782),(784,45084674809881),(785,14610172612439680614406),(786,3186987),(787,3219733),(788,8523489359),(790,3219755),(791,3252501),(793,3252503),(794,1582161660512826952449269436645382),(795,3186971),(796,3219739),(799,3219787),(801,1541596841306040192501830006308880),(803,102265856557114),(804,981897980142665818),(806,17614096474918247351157474233877225490),(813,873800593164091450),(815,3219781),(816,3252549),(818,3187019),(819,873790697559441448),(828,927837191354384408),(830,900826588974825544),(833,307042983687591149205452980240),(834,3187055),(835,1053948976305422442),(836,13540261456164526620678),(837,1144020968852832382),(838,1116999371088609400),(839,1135013769598091388),(840,66524614721561),(841,959377234703122578),(842,927841590474686518),(843,130305551278274),(844,8633832899960126373904),(845,3394583753466518306822),(846,25692330250181055181094918),(847,28412782378288932481982480),(848,696375),(849,954869784503271508),(850,5030626912499608419520319648317560),(851,1139541013624758459),(852,3959873577),(853,1058466322244468931),(854,1071985916615409820),(855,138551150084245),(856,483369),(857,68723436617769),(858,30790016974889),(859,314474551788383920247726538758),(860,9298212968723794608196),(861,139654084813023),(863,1144014372185555014),(865,4161232922),(867,102266796236894),(868,8389484612),(870,1004404981955256466),(872,62129655603274),(874,1144042956669296749),(876,986399931912011934),(878,8523595835),(879,65289410679062857648423062),(881,5704458262),(883,76473265913203121821540508),(885,16107839691),(887,227806659706410680814399520774),(889,68723436609561),(891,102265051635863),(893,32439351566358),(895,140204713017567),(897,6715371516291111649334),(899,102265856147493),(901,117111478845595),(903,1139539911093215405),(966,116559507521573),(967,14462598659850004201478),(968,193138595101796557928137883654),(969,23576488700422420563116048),(970,1024108),(971,1024113),(972,69826370822199),(973,986391134409572499),(974,140203504918735),(975,572007186159501318),(976,1351788),(977,193141617416390630498019442694),(978,130305752391836),(979,188186834870868059434191552518),(980,1144052859522318460),(981,7584178214),(982,1769956437951479824),(983,188184417093060850714365100048),(984,139104396091548),(985,132507057873052),(986,8707921669113622519971),(987,279253966913945625),(988,122060489056403),(989,986391685037809818),(990,7584178246),(991,2877989343313283702800),(992,140754468577483),(993,1071985916682657962),(994,1024107),(995,68726859587658),(996,1071985917487964323),(997,6107602994),(998,5704851492),(999,1085497268340482223),(1000,68723436617764),(1001,671823),(1002,3252519),(1003,8389353532),(1004,8523571262),(1005,128654135763012),(1006,8389361723),(1007,138554169950276),(1008,8523497551),(1009,1040446),(1010,8389533732),(1011,1153060596586266644),(1012,8523472958),(1013,118761551667401),(1014,1085498367852232860),(1015,8389533755),(1016,8523472928),(1017,9408897946114548261011),(1018,8523751462),(1019,1117005968963780728),(1020,8523751494),(1021,8523595855),(1022,8389484629),(1023,131953878605916),(1024,15052921508301967499330),(1025,544982288719904793),(1026,62128715800608),(1027,138554573144132),(1028,901193),(1029,8523595831),(1030,1040439),(1031,8523726903),(1032,8523309111),(1033,6174760992),(1034,4827755765672994872631162500858019),(1035,7248453705),(1036,68727060914261),(1037,102265856229434),(1038,1024092),(1039,8389484636),(1040,6308905033),(1041,1751936542353670150),(1042,2271818060630911993019945885859856),(1043,50583239802905),(1044,1941540),(1045,8120655908),(1046,779216205366190190),(1047,1135023667752443976),(1048,4686035978764266110982),(1049,3959873568),(1050,6308888601),(1051,91882494631631095138156576),(1052,7584178244),(1053,571987942693027878),(1054,5503410231),(1055,139104932995308),(1056,8389484604),(1057,7181344845),(1058,210474894693374926569259270150),(1059,230282540043249356000202981382),(1060,5302050841),(1061,4698071081),(1062,16980082797),(1063,959353042628690067),(1064,14647097645578116849670),(1065,122060489089183),(1066,14698496095),(1067,14698406047),(1068,1751945887061524486),(1069,1071985916682657955),(1070,4899495944),(1071,8389238857),(1072,8892402629444485013660),(1073,8523702310),(1074,299605065995780472142095843334),(1075,1040494),(1076,8523751531),(1077,8523702342),(1078,140204713058540),(1079,140754468716763),(1080,6174711828),(1081,1148557009375559868),(1082,8523571259),(1083,69826572542046),(1084,696370),(1085,5704736823),(1086,8389484580),(1087,16980475965),(1088,8523702366),(1089,1040491),(1090,279798025736104219476255440902),(1091,12818833502),(1092,1958087),(1093,7584178212),(1094,41875712499080041305602216868460118162),(1095,139649252048964),(1096,50583239802953),(1097,62129789829161),(1098,130306155331784),(1099,51682549882905),(1100,6308929558),(1101,6308986905),(1102,68723637968938),(1103,32989107265556),(1104,1148547663123792063),(1105,6308929609),(1106,671799),(1107,34088820293658),(1108,7382425635),(1109,32989107339305),(1110,62128715956297),(1111,69826572116009),(1112,8523751518),(1113,1941572),(1114,927843789497942074),(1115,884777),(1116,972894621258891305),(1117,7584202797),(1118,15905824860),(1119,9372026983113165594826),(1120,120410080764051),(1121,1148547663123931338),(1122,10134208594),(1123,68727060791356),(1124,71335293898969006360453170),(1125,1613932),(1126,4161208337),(1127,1351748),(1128,745494),(1129,69825297080375),(1130,745545),(1131,1957961),(1132,193138595692191461224688517126),(1133,8523726907),(1134,6308978761),(1135,9298276008123998470268),(1136,745522),(1137,745527),(1138,117570065306552872502165510),(1139,68727060783189),(1140,8523751515),(1141,7583998025),(1142,46733002571805),(1143,11327987036863621980947512240648147790584543838214),(1144,66524614680598),(1145,8389378077),(1146,8523751497),(1147,69826371108919),(1148,7583670308),(1149,32989308715044),(1150,1153060608599883932),(1151,1139543212782231701),(1152,128656686538949),(1153,671803),(1154,9445872513348911407290),(1155,9408956492909703970936),(1156,12483739699),(1157,103916332523676),(1158,77380661380308926557708457),(1159,265743168031834150),(1160,32439351566374),(1161,1153058407294771353),(1162,1053944575775555645),(1163,139104060285114),(1164,1135023667752697964),(1165,3959881759),(1166,51681744576537),(1167,6308831254),(1168,1139540451855302688),(1169,128657827389637),(1170,131957302050973),(1171,927837192025522216),(1172,119860995194963),(1173,999919526887129244),(1174,116561655218260),(1175,6789163017631221293095),(1176,1058450378654703779),(1177,8523726939),(1178,8389492827),(1179,7584178249),(1180,1139541563380416668),(1181,1144046258962169919),(1182,1040497),(1183,104466155388989),(1184,103914050592914),(1185,8523571270),(1186,973043842904036454733784940550),(1187,499930348655099951),(1188,1024029),(1189,683368291341567303126112968722),(1190,7158174459200237707356),(1191,15638159557),(1192,6308798531),(1193,6308929565),(1194,12684927138),(1195,34088551858201),(1196,954863182198333499),(1197,1071986469458632911),(1198,129207516225743),(1199,138552223965340),(1200,4161241113),(1201,4161200166),(1202,14698537114),(1203,172882053494517372623247604062450549391366),(1204,1144034160576274525),(1205,1053942376752324662),(1206,8633950013894020800572),(1207,72846562344929316084162736),(1208,70729023113665776215015450),(1209,25692736177638115870228496),(1210,14647097636781285597190),(1211,279255616248537126),(1212,17047437407),(1213,100066833408057),(1214,745531),(1215,127961291594075644193300841144209903845382),(1216,696379),(1217,5704925261),(1218,17181941869),(1219,770065),(1220,900822188444844104),(1221,207996897813956156608928170000),(1222,1040443),(1223,8855256902875904172086),(1224,6107602964),(1225,117111478493331),(1226,12629004747561180239139095594032824326),(1227,68725785600073),(1228,51683154042953),(1229,11990734953972924284934),(1230,14026522716),(1231,1085498917607686291),(1232,1787979085415464966),(1233,51682751389769),(1234,1751946989861617670),(1235,986407079945781434),(1236,1769965786551910416),(1237,116559507521595),(1238,1135044003818864699),(1239,66524480495657),(1240,14499519159699180265490),(1241,60480320806954),(1242,7584202829),(1243,46733002686493),(1244,46733204062237),(1245,34088887451679),(1246,122060489056415),(1247,1071986469458256035),(1248,8523579471),(1249,6174711827),(1250,1724197948860790897544004456546310),(1251,1724197948860790879528505898565638),(1252,1024077),(1253,38386863075924849274781702),(1254,3758432273),(1255,139654687866934),(1256,1144016572148334655),(1257,4161232921),(1258,14124629597067599032680484508161671174),(1259,1769961388371099654),(1260,8707921669113823994052),(1261,34088618926117),(1262,8523522070),(1263,125238035656502422153554536019398863486982),(1264,210473382429295763860352008198),(1265,8389304379),(1266,1769961388371124230),(1267,1040463),(1268,1135039061720694877),(1269,6308454419),(1270,9740241199025571037208),(1271,69824290562080),(1272,10182981050299704344597),(1273,6308405267),(1274,59927544922157),(1275,140204713058491),(1276,14499546182396724600850),(1277,5302198280),(1278,1270064574820999191),(1279,1080980467325198420),(1280,7),(1281,114912791191752),(1282,1024045),(1283,8389091373),(1284,7859159740101682217107),(1285,8388976681),(1286,753681),(1287,130857723322411),(1288,76171182000725206135717956),(1289,10403119253),(1290,548914),(1291,6308864032),(1292,14698496159),(1293,139101912670395),(1294,696349),(1295,1071986469458387117),(1296,14647093112288856678418),(1297,1058466322579816604),(1298,1058467972921122988),(1299,6308929606),(1300,34155142983842989261160454),(1301,8670969634168966987923),(1302,14295793685),(1303,6308470805),(1304,6308831299),(1305,62129789575237),(1306,52232976990239),(1307,2804103279579903426569),(1308,17047027771),(1309,5369307204),(1310,68727597391913),(1311,999919528095285400),(1312,62129789821002),(1313,13624737989),(1314,14499469642643938623494),(1315,68727060529197),(1316,68727060521005),(1317,14315236402833979179024),(1318,8389091357),(1319,13221372011),(1320,62128111853609),(1321,671751),(1322,77682376290325531360313508),(1323,72846488553457668425375913),(1324,7584202769),(1325,62129789821008),(1326,7584178217),(1327,8523702334),(1328,130304812990620),(1329,118478825850722435089956870),(1330,1342130966160039973),(1331,737844302235972945069583220773),(1332,85772108750997),(1333,423388948615307290),(1334,13422329873),(1335,14462751801482010001480),(1336,216059605172230),(1337,32989107093523),(1338,1135035762380177468),(1339,252231819058339862),(1340,9150562458790488350867),(1341,1144027566728003710),(1342,562982392772837396),(1343,68723637944352),(1344,671779),(1345,104466155413658),(1346,68723235242004),(1348,1135011572252639386),(1349,884781),(1350,120410080764061),(1351,68723637944349),(1352,12483739775),(1353,986391685037899923),(1354,1116994974384455800),(1356,8855310942778535420013),(1357,210470662272369615354256818182),(1358,210470662272369611505966120966),(1359,7010591510958125162646),(1360,1751936541414014982),(1361,8523571255),(1362,252231818924072996),(1363,129207516225731),(1364,11216183377558107389977),(1365,8523333679),(1366,6241755204),(1367,3758506029),(1368,752689608847979715649396277277),(1369,8389492795),(1370,1040431),(1371,46733405388829),(1372,14351828114618972332050),(1373,544982288182951961),(1375,8389533781),(1376,51682549882911),(1377,12175256455500821782597),(1378,12175351037690066329669),(1379,8523522121),(1380,6044420522708016954428408249745443),(1381,954873078474244178),(1382,900819988616085558),(1383,450591),(1384,70125519893996081396629640),(1385,1148547110146531482),(1386,1058450378587496602),(1387,1024085),(1388,4161208349),(1389,3136315815189603860499),(1390,34088618967085),(1391,1148521271623278762),(1392,30790016974895),(1393,62129789542448),(1394,50583239802947),(1395,8389533741),(1396,4161200153),(1397,122106156644342787438133278),(1398,5704704019),(1399,32989107314727),(1400,32989107249187),(1401,314474552415573219854302445574),(1402,970583376482177411904450985990),(1403,129758144454863),(1404,5704826902),(1405,215506963595273),(1406,1085497268340744399),(1407,8389304388),(1408,51682549948447),(1409,69825297268767),(1410,2576059161281805732785200893657094),(1411,959374476796428338),(1412,32989107380244),(1413,128657558904986),(1414,101553901332675413387313184),(1415,16980082756),(1416,140754468872427),(1417,14497259541),(1418,8523595807),(1419,1040415),(1420,6174646297),(1421,8523726895),(1422,7248076835),(1423,30790016876566),(1424,32342160258446996434714630),(1425,7181033513),(1426,1135039063197188164),(1427,1135039063197810812),(1428,76473450479735146018316484),(1429,14315177848892333588552),(1430,2576175528250441160253713523277830),(1431,1135035757280239652),(1432,1144053410217984236),(1433,131954818023495),(1435,139654083772511),(1436,139654889177183),(1437,138549740404804),(1438,71938096822548198619160739),(1440,1080980472224112724),(1441,72543150109230114912059504),(1442,1116992773347541054),(1443,116560715472954),(1444,7382638671),(1445,131955623329875),(1446,572025878528262150),(1447,139651399532582),(1448,129758144225455),(1449,1080992567658086484),(1450,139654084378682),(1451,139654084378792),(1452,139654083895358),(1453,314460346836072349175294066694),(1455,1080992565912174650),(1456,138554573144173),(1457,1080992565912641628),(1458,1117024664688328824),(1459,16644489273),(1460,9371900836136794947666),(1461,139651399532654),(1462,9298145405384407744667),(1464,1135035757481656431),(1465,128655343738986),(1466,122060489162949),(1467,1135007171857055806),(1468,1080966173674037306),(1469,116560715268146),(1470,1144046262452551806),(1472,139650460352638),(1473,139654621692024),(1474,9371783728248402673684),(1475,8191340768108928786603),(1476,70428120333326306072019102),(1477,9408924974860211806381),(1478,8633895973994342367288),(1480,91882494631631095138156573),(1482,131957099847791),(1483,128655343722588),(1484,8389484603),(1486,74961001712430576645161085),(1487,77078319213410682550992964),(1488,8634125687269736620218),(1489,2535533955249175830846876055371782),(1490,1135009369202589759),(1491,1053942376751988790),(1493,128655343738974),(1494,20771094161401248812171025808495869958),(1495,138551887888494),(1496,1135017065582411858),(1498,900819987341131830),(1499,4899397673),(1500,76171477148625987442114718),(1501,589330793994154389098380648603),(1502,8781713157804248031390),(1503,562982392370118682),(1504,837769594772381754),(1505,986394981894971547),(1506,138554573144261),(1507,131955623452756),(1508,131957099847774),(1509,8523751483),(1510,8781713157804113813660),(1511,1071986469458272429),(1512,1148547663123570861),(1513,779216205366214819),(1514,139654890127484),(1515,1080992566852632630),(1516,5172598827662191161713734290989203),(1517,986400480124199067),(1518,1148546562538381466),(1519,8855256880339271532603),(1521,118761551274137),(1522,139652204838995),(1523,139654620708959),(1524,1135023666812919866),(1525,1135035763185762372),(1527,900822188578897983),(1528,1144024268730073214),(1529,139654889685116),(1530,9298239983723683659844),(1531,1144016572148678782),(1532,1053962722549907605),(1533,1053958869426716765),(1537,1058450378587398298),(1538,138549740404844),(1539,138549740404773),(1541,139650191573074),(1542,9150639002939575582780),(1543,138549740265540),(1544,25088088656263330635317254),(1545,139104060137645),(1547,999919527021469868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268193,get4 s2268193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8160b981cb0409 0x2f4a010c05f0041 0x2fa43cc8165031e 0x81429f82c50b76) (w 0x105e12181cb137e 0x3c44cf8bcf1455 0x12c20b802108da 0x124c59c803f154e)) (q (w 0x22243f644178782 0x1ada19ec3b3067a 0x1f74305c6bd0dd2 0x16dc29284a10946) (w 0x8417582048cff 0x8655382430096 0x11b401080950879 0xf0420b802f007e))) (q (q (w 0x15945de40218926 0x91e00b8246812b 0x3a20bc35d0c35 0x288a04acafd012a) (w 0x1ade236846b01da 0x16ec2db81ef0cfd 0x187c50286128cff 0x122436286f1156a)) (q (w 0x4642508a4d090a 0x2fa435b85f1012a 0x8412384930cfe 0x104421e42478782) (w 0x19fe236846b075a 0x26941e3867b0a51 0x92c0b481950b36 0x1d443e6891903da)))) (q (q (q (w 0x91c36b875f0ed6 0x139c0cd85730cfe 0xf042788493007e 0x2fa2010c021005e) (w 0x91e48c85b71566 0x43c33fca430879 0x139c123846d08d6 0x14341e08493007e)) (q (w 0x48a010c0210f66 0x2d32123c4930aa6 0x8412386f90d96 0x14640f084d2848f) (w 0x5540c583050422 0x18b431f87d50776 0x3641b281290c46 0x21ac52f821707ca))) (q (q (w 0x1d7c5b881e190c6 0x91c36b87050efa 0xfc273819b08b6 0x29c42240218042) (w 0x1bba123c433085a 0x1b743a343058696 0xf065038b2c8777 0x261c4798a051609)) (q (w 0x2ad450087fb0ba2 0x269420b44339392 0xf1c294867b0d02 0x1f340b88169032a) (w 0x1d7c3b589190696 0x15cc21986d70e0a 0xfc27884e70336 0xd9419a41958042))))) (q (q (q (q (w 0x17342ae8966882f 0x252437686c10ff6 0x842b989c9140a 0x19ee01f84e70ebe) (w 0xdfa35bc36b1239 0x1be03a806f06d6 0xcf61d98a8d0679 0x187c360c127123d)) (q (w 0x28043fd8a051496 0x17342e889870436 0xbba377c67b0042 0x12e43cd8133109e) (w 0x3d43dc8a83057e 0x14fc178885b0d1e 0x253c19e85cd0ba2 0x6560ca80210dde))) (q (q (w 0x281448f81270c15 0x28042e889c90782 0x261c2e88ba50ff6 0x6560ca867b0042) (w 0x1a343d983b31519 0x10d219ec85b0d4a 0x22043ac43c188b2 0x41608288368c17)) (q (w 0x195c3d6881d05b6 0x9dc02b878f04f2 0x5ec17881270e76 0x13842e88a310f7e) (w 0x28140378ab510d6 0x247c05a80271392 0x66c30587fb06d6 0x1bbe20f859a8cf7)))) (q (q (q (w 0x840ca867b0f51 0x862b9803f09ce 0x8140be8a930d45 0x28941728243039a) (w 0x1b0a0bec52b0992 0x136a0cac46d01c6 0x166c0ca85cb087e 0x124c0be87450496)) (q (w 0x1f344f2842c8993 0x1d1a33dca010696 0x1e6623680e30d86 0x7b43c789a90cf5) (w 0xd2c3e6881714da 0xfa42ae84a30f32 0x13240be8a010b96 0x2024264417d8926))) (q (q (w 0x8820bec4e702fa 0x160c2088bbb05ca 0x2a9c2df843d075a 0xbc236846b0b8e) (w 0x5f6249817d0a56 0xfa616382910645 0x5f6010817d007d 0x13262cd89e509a9)) (q (w 0x1d1c4d189531609 0x205c3e681ed130e 0x1fec50086dd0e8a 0x19ee2e885cd0aba) (w 0x12b22e2ca1b0b89 0x14fc178826f0e1e 0xeea256c5cd0ba2 0xeee27384ad0cf6)))))) (q (q (q (q (q (w 0x4544ec8a1f00a1 0x16fc21e85890b06 0x14ac01783bb0b8e 0x5f60be8021007e) (w 0xeee201860d13d9 0x784378834b14d9 0x1a1c59e800e895b 0xadc1d483a51102)) (q (w 0x171c1728a1b0572 0x3cc2c285830b16 0x1274236846b10de 0x8401f817d0f72) (w 0x139c44187588cf7 0x2dca3ccc17d007e 0x22023cdc17d0cf6 0x116c2a98a01095a))) (q (q (w 0x1cc13c8328895b 0x5ec0f0827700e2 0x2804431888103b6 0x171c37b8857058a) (w 0x10f42c2810f0442 0x12b42368ba110de 0x116c3cc879b0aa6 0xfc27380210336)) (q (w 0x166a0edc17d0cf6 0x92c0b48305108e 0x1e3c52284d083c3 0x1fec181830100da) (w 0x69412785d10b9a 0x28041488b070016 0x26c1db860b130e 0x171c21e82c51436)))) (q (q (q (w 0xfb401e8585005e 0x124c2d984e70ae6 0xfc0ed84931756 0x2202010c17d0042) (w 0x8401fc77b17ce 0x2c2c21e402182fa 0x16fc3d888ff0222 0x5f62e1806d9622)) (q (w 0x16da0edc225057d 0x252112c78b0daa 0xb0409780ef0f66 0x2a9c34581d51262) (w 0x5443d742798f72 0x13ec26984890aae 0x1c24235839d0f8e 0x42c16e877f0552))) (q (q (w 0x8943c586d50b72 0x89601082790042 0x17dc1a3836d0669 0x1f4c12c82570746) (w 0x1b6c22d8be510f2 0x39a13cc6650eda 0xabc182c2b305ee 0x412b815107db)) (q (w 0x123c13c8612895b 0xb2c42087090eda 0x1d4c55985270a4a 0x70213cc0210f16) (w 0x92c1318aa913e2 0x18bc3298291135e 0x184c30b87ad0c4a 0x109423680e3149a))))) (q (q (q (q (w 0x2104292852704f2 0x8943a982cb1566 0x843c587890e12 0x1a2c4de8094844b) (w 0x21043bf8aa70f72 0x289213cc78b058a 0x21043bf82790406 0x894175878b058a)) (q (w 0xf941b042258042 0x24a13cc55509b6 0x1eb4012866f093e 0xd1c13c88ed004b) (w 0x1cc4447816f1646 0x270c590876109ce 0x10ec36d87090ae6 0x17fa049c77f1086))) (q (q (w 0x10ac0b18265049e 0x1cc4447816f068e 0xe7420b41638db6 0x10c4050846b0bee) (w 0xd2c3e68169134a 0x185c0b184e70ec2 0x210c04984870c26 0x10ec36d87090eda)) (q (w 0x16142e342798efe 0xf9611283618b86 0x1d8426483bb048d 0x139c55d81a302d2) (w 0x270c358882b1372 0xa445c082c70496 0x1db43a986db0e12 0x19bc09e8b0c8777)))) (q (q (q (w 0x105e30987ad0c3e 0x1ed43c4829104f1 0xb9449587b90d16 0x9e650d853505ce) (w 0x160c2c58b3d14f5 0xadc07984ef074a 0x1a4c235886f0572 0x286c29a802f08da)) (q (w 0x24ac01087b90d16 0x8941f282e705ca 0xf94112802104f2 0xeec24181e0844b) (w 0x1d8436d87090eda 0x10f43a9882b09ce 0x1cc404d894f155e 0xa4412589af04c6))) (q (q (w 0x8943a982c50f12 0x1eba112c02107ca 0xf7c5a442798aae 0xeee3d6866f03e6) (w 0x12342428953098a 0xf9624987090eda 0x122424583bb0995 0x10da1ddc89b028a)) (q (w 0xb6c0b782690136 0xf941dd871f08a2 0x15cc14c894f1416 0x89424987890e12) (w 0xddc01087310f16 0xb6c58343bb89de 0x13262aa87be87cb 0x141e2c98a030a0d))))))) (q (q (q (q (q (q (w 0x28c4578841f1745 0xb6c5028b4f1042 0x1e2c36d87090522 0xeec27387610f12) (w 0xeee01082250926 0x14d613180850151 0x185a137cb2904dd 0x1dfc049843b02c6)) (q (w 0x223c1e282990e12 0x24e3c48731116e 0x9bc47782f10b2d 0xf141a3809309e2) (w 0x15cc447816f116e 0x253c2d986db0e12 0xa64249876d12a6 0x8941dd84ef0e62))) (q (q (w 0x845c080210f12 0xf7c4cd834e8127 0x67c26a84dd12a2 0x33c093820d0342) (w 0xa5c50b84cb01a2 0x114438f81450d22 0xd8421a809b058a 0x253c0498425087a)) (q (w 0x124c36d87090532 0xeec27783770e62 0x24e0108789044a 0x8943b684931145) (w 0x8404984e70ec2 0x67e2cc882082c7 0x16140178291160e 0x58c1b082c500da)))) (q (q (q (w 0xeec11284930f12 0x8404984e70ec2 0x1f340b881e08043 0x152459c85cc80db) (w 0x2d3414940938f06 0x24f437e86cf0522 0x845c180938126 0x68612e84d482c7)) (q (w 0x7863c287970f15 0x16e20b1c1630042 0x7dc51242258b56 0xdb43c9827284df) (w 0x55c44042738896 0x1de40ab85cc8527 0x55e5ca86fd0d9e 0x232214bc8db0e9d))) (q (q (w 0xa6617c82c70496 0x5a44eb8af507d1 0xbe412584290b36 0x1b3c3b3874d0522) (w 0x14c42e343618dfa 0x236c40787328777 0xd84163874c8b2f 0x842f985c286c3)) (q (w 0x10f41b045ab82c6 0x16fc29886a7022a 0x58c010894f0be6 0xa7c2cb43618b56) (w 0x16fc0b1460b8a92 0x24ba33dc0210be6 0xec2be87f50c16 0x13ac27687a10a92))))) (q (q (q (q (w 0x19ec28686a70042 0x182e0b185ab06c2 0x16fa14bc549052d 0x16ac2f982970d4e) (w 0x58c010860b0f02 0x182e2288434852f 0xf6c3b2834313c1 0x2bbc03a87f90526)) (q (w 0xa4426e857b0052 0x134c349816902e2 0x1443e083d31182 0x1434101892505d2) (w 0x55c5ca81630cf6 0x13b40cd84eb052e 0x842f985ab058a 0x1d414b803e80eb))) (q (q (w 0x1d659b8bc8807f 0x290443b839d10a9 0x68c06089dc852f 0xa4c38b43db89a6) (w 0x209c21f88b08b57 0x10fc1498764887f 0x296450087f90b56 0x55e0cd8b9502ae)) (q (w 0x19141a783db0315 0x11430d832d0cc6 0x1fd40b481710416 0x15f45198a010ff2) (w 0x152426984d114b2 0x14c407c83610527 0x58c33d850d0336 0x8427684eb06ee)))) (q (q (q (w 0xf6e440876486c3 0x15ec0ab8487097a 0x55e5ca819b0526 0xd3c01b86110cc5) (w 0x504051832d01a2 0x1c5c26887f9052a 0x109414982970082 0xd845ca807502ae)) (q (w 0xfc33d850d0336 0x8427684eb06ee 0xfe31f80e0806f 0x170a020c9810e9d) (w 0x8411440a38d4e 0x16644db4037806e 0x386098843c81a3 0x187430f8acf0315))) (q (q (w 0x55e28e82468283 0x1db2114c0a10345 0x2e1404d8229087a 0x134407c8753058e) (w 0x143429880a309a6 0x1c24148894f0b7e 0x2b3c3a142478db6 0x1c7c01d81ad053e)) (q (w 0xddc0cd89e10d3a 0x19720d6c6db0e12 0x6b41a781418282 0x1ef41188233065a) (w 0x5ec20284010afa 0x15ec0b0816902e2 0xa4441c84d309ba 0x91c3bf850f0a82)))))) (q (q (q (q (q (w 0xddc276819b0be6 0x1b6c384816309d6 0xdc01087850f12 0xde0c284dc8043) (w 0x9944d284cf0861 0x4fc2fb41638016 0x6b61678612830b 0x58e28e81630c25)) (q (w 0x153426e820b0af9 0xa4e0578378848f 0x11b45dd82bb0631 0xaee4c4875e852f) (w 0xa8c008800d0d45 0x168414b4361862e 0x17c44a642978bca 0x168439b443f8d1e))) (q (q (w 0x16ae25985e8897b 0x1a3a308c5e51449 0x13c2b8461d929a 0x19ee5c580208c8b) (w 0x2a9c2368bbb1739 0x16842ec8afd11be 0x13c52a81c70ac2 0xbac2b089bf02ea)) (q (w 0x2e72345c0210cf6 0x237c1d982970b56 0x230c57e850517a2 0x16ae2b0804f0b42) (w 0x1a2e010867b0d16 0x158449c81f510e5 0x1a2e010868b0096 0x164c2d485f11339)))) (q (q (q (w 0x124c25987f30bb2 0x11b41d981d5032e 0x230c57e85050f9e 0x6c45546918ac2) (w 0x15c407786908d3b 0x1712345c68b0042 0x8434585eb1652 0x237a2e2c4ef005e)) (q (w 0x1c92345c5a1103a 0x1a2c0b288790d6a 0xa442d0890911be 0x21b42e280210d17) (w 0x17c440e45c58042 0x1bde00686918b52 0x12cc3f980110d21 0x14140e98a250962))) (q (q (w 0x15845c585db10b6 0x18465c586108d23 0x12cc3e780110ded 0x184442d85e90962) (w 0x21b401085610d22 0x25421f46118042 0xecc2368bbb17b2 0x158457e8503075a)) (q (w 0x2ce1d980b28d23 0x1a4237bc8a30ed5 0x184401085eb0bb2 0xeb41d982968d23) (w 0x17a4450850516a2 0x1342b842978ac2 0x164c283840f038e 0x2cc21f800d0482))))) (q (q (q (q (w 0xa5c25884b3012a 0x1a4430885c509ce 0x8443680210ac2 0x141e0268644887f) (w 0x199c34782db0d39 0x1fcc05984b3012a 0x84148867b144a 0xefe1df8a248b8b)) (q (w 0x53c5d146118ac2 0x28c4270841f04c2 0xa4416d801b140a 0x8c347836b1042) (w 0x1fcc059867d0c8b 0x124c2598095130e 0x17ac2e284e70c22 0x88421e46118042))) (q (q (w 0x11b433dcbbb0ccf 0xbc0108561154e 0x1a3e21f83d50c22 0x522348c1c714a9) (w 0x2b421b811708a2 0x1a44028811781da 0x2cc5dc83d500c2 0x12c4259809502ea)) (q (w 0x10fc01784e70d1e 0x842f5861105d6 0x34008861c82eb 0x11b44ec867a8c3b) (w 0xbc0108561154e 0x19ee3088589087e 0x1a3e0b4841f0bed 0x28c44108a051496)))) (q (q (q (w 0x19f401182910fa2 0x6a234ec00d116a 0x6a62c58691038e 0x6a402880ad0879) (w 0x1a742d441a980c2 0x261c05989d90352 0x12c425985df012a 0x5d4277867b0926)) (q (w 0x17ac2c4861105d6 0x10fc01780210ac2 0x6a6010829702eb 0x9042d489870d39) (w 0x71e277840f0b26 0x1842d581170ae1 0x2ee404a82eb0166 0x158401781c709ce))) (q (q (w 0x25425884930a0e 0x5d40d480b30966 0x191208bc021087e 0x1fcc04a867d00d6) (w 0x2cc1df84930966 0x5f408b85c509ce 0x10fc010856102ea 0x5d6333846c822f)) (q (w 0x1a2a0d4c81d1231 0x5d20d4c1a909ce 0x11b407581c79712 0x5a41a487a6852f) (w 0x92c557841d083e 0x2ec426984d10522 0x1e5436b87510ebe 0x168446f443f930e)))))))) (q (q (q (q (q (q (q (w 0x139c3238ab30a0f 0x143414b8493087e 0x1ecc07c80210a56 0x139c48c4297822e) (w 0x6a45f48ab311be 0x84295850d0b42 0x1820d4c297022e 0x16a214bc31510b6)) (q (w 0xecc14b843f8f2a 0x1e7423884b30fe6 0x14bc295850d144a 0x6a407780210ac2) (w 0x1d0208bc1170f66 0xd444b541a98b42 0x2e5c2d087951212 0x15e21a8c46d01c6))) (q (q (w 0x1d442b8c2c70522 0x1d922c4c3510af3 0x2fa4559851513c6 0x139c3af458b972e) (w 0x1ac4421806d0e5e 0x1c143a8877d0ed6 0x45c2c4858b0dae 0x842f58585005e)) (q (w 0x16260a2800880db 0x1e8a2d5c7170e76 0x127c270821906ba 0xdac404834b0a32) (w 0x1b5c3af89191762 0x104c3e988430e0a 0x9440d4435d8ed6 0x1d443b584130b36)))) (q (q (q (w 0x292c518868e8b8b 0x1b2c3a588211056 0x261c53a85150a4e 0x18465cb87950b6a) (w 0x191637486990e95 0x2acc16584cf11f5 0x139c14887db0c8a 0x1b2308c61106ee)) (q (w 0xd42036c0210bb2 0x18421a8c021022e 0xd461a88493022e 0x246c2cd8af11821) (w 0x18461258291058e 0x202427085550aae 0x1c1436b875f06d6 0xd44322c77d0ea2))) (q (q (w 0x139c2834647822e 0xd4601083510c8e 0x19f2283c06d10de 0x3c00680111012) (w 0x199e29f85690c8f 0x19ee3a28b471041 0x21a345c9810ea9 0x24b439b84e10aaa)) (q (w 0x166c43c844312b2 0x28c448f85a11212 0x261c1c3867b0d16 0x5f408b85070926) (w 0x21e010806d06a2 0x242443c878d1051 0x21c27385a110da 0x84036835102fa))))) (q (q (q (q (w 0x258c0c4805a80db 0x1d6439d8a7f10be 0x16e3be86f90d96 0x166c20e841f0f25) (w 0x924567855509c2 0x1d7c3a0880906d6 0x21e1ac881f0e0a 0x1c721a8c5eb0b42)) (q (w 0x2c82221c7410b12 0x1dac3af89190a32 0xd6440f86d70e0a 0x157c51b89fa86b3) (w 0x1a143298219106e 0xdac30987ad09c2 0x28141a8848b1012 0x1d6416d829110be))) (q (q (w 0x15cc2e4877d0df2 0xd46277819b0bd6 0x166c3c7818714e1 0x2b3c4a3855509c2) (w 0x1d04404836b0492 0x1f1436b87050ebe 0x2d9c08b83510a0f 0xd4601085eb0b42)) (q (w 0x303233dcbfb0ef9 0x1a2e3be868585b6 0x1d0439782490d69 0x168434582910f8a) (w 0x21f43fe878c8d17 0xd44273868a8d1f 0xd4601081170bd6 0x193c17888cd0c35)))) (q (q (q (w 0x54410a81bf057a 0x11ac1ce84fb0372 0xb1428a82a90246 0x210443e81eb0216) (w 0x107c5d64215903e 0x2814518882109c2 0x1b2c3ac873b06d6 0x1382348c9870efa)) (q (w 0x107c2aa86998f26 0x20241b58acf1462 0x1a763af87411762 0xd6441787c50ded) (w 0x19ec40e4359870e 0x2b1427d46b58efa 0x184c0dc866509ee 0xb1408581eb057a))) (q (q (w 0x210428a887d0786 0x16a0f5c81f0d92 0x168417886910936 0xa4429f8a050bd2) (w 0x16e3be87591012 0xf0c10a85a116cd 0x1b4010881f0d92 0xa442d08506842b)) (q (w 0xd440be811700b6 0x168434845078042 0x10fc18a81ea8d23 0x12cc258845b0a2a) (w 0x1a7221fc493130e 0x261c348843f0b42 0x1b408b85070926 0x10fe010835102fa)))))) (q (q (q (q (q (w 0xd440be81170d15 0x10fe21f84e70042 0x45c02d821506b9 0x27dc21f802106a2) (w 0x1ad202dc02100da 0x29c012421593ee 0x743e980a10856 0xd1c209843b1646)) (q (w 0x1c143b5872f0356 0xa443478c0f0dae 0x6ae4fb8020804b 0x45c2b980250429) (w 0x6ac1bb843f0042 0x16e036805b09ce 0x1b408b89f706b1 0x8421f805b0926))) (q (q (w 0x251421582828357 0x260c1278347003a 0x5ac26a81390fa6 0x5bc4a984130b66) (w 0x1b2c3b287290d6a 0x9209cc291130e 0x15cc249813913ee 0x16c0d5837709ce)) (q (w 0x840368117087e 0x16e03786ec804b 0x1cea036c5670ccd 0x45e3b2874b10f6) (w 0x2acc157850d141d 0x1cfc17982510596 0x843bd85610b42 0x4e601287870e9e)))) (q (q (q (w 0x1d740c184e70e59 0x168440484dd0e7e 0x4e20b5c5e90a7e 0x1d3c3c382cb1082) (w 0x1ecc57e4139804a 0x107c24f87928357 0xa0e295886c842b 0x1da4209883d0e9d)) (q (w 0x17ac2d0873f02fa 0x4e601281390042 0x28b2137c3b104dd 0x2d9c2f38263067e) (w 0x9bc124878705b6 0xc5418b87f70e7e 0x1ff43bd43518042 0xd443b4879d06b3))) (q (q (w 0xc5418b87f70ace 0x8409c85a10f0e 0x7ac3bd4351804a 0x5ac2c285830d4a) (w 0x1c0422d83510f72 0x9401081390f0e 0xc543f9833c82d7 0x2b4a19ec9070ad2)) (q (w 0xd463e787b301de 0x1e1c380845b03d5 0x241c1a8877b062a 0x94010813902d6) (w 0x96010813913ee 0x1cda09cc2d11169 0x5ae3a3819112ee 0x1e0a0c8c7b900bd))))) (q (q (q (q (w 0x2acc3a64351965e 0x16e448a84f50a82 0x10fe01285f486bb 0x13d63a68abf0e8d) (w 0x141e5a5883d0e79 0x1616006800f1531 0x3c2c285f10b6d 0x150409145e7801a)) (q (w 0x168408b85b713d2 0x1614559411796c2 0x9444324123916a 0x1a3e00885e68d17) (w 0x71a348c067038d 0x8421f85e910a6 0x223441680508d3b 0x3c407583ad0a02))) (q (q (w 0x13b4553846d08d6 0x842b6853f004a 0x184c1b785f889db 0x280426d86fd0e7a) (w 0x14fc26e851b0a4a 0x1a7427681c68bf3 0x13b601085a10d22 0x13b42b78065038d)) (q (w 0x13b601286910d3a 0x16e41658be90ffd 0x4bc2f38b510a1a 0x17a4553879d08da) (w 0x13b4010843f022e 0xb542fc443f804a 0xb4e2dd85b705a6 0x5840bd815f00bd)))) (q (q (q (w 0x1f9426e80f10a02 0x27a4553846d08d6 0x13d4347811905a6 0x10fc29f856b0ada) (w 0x842d084ed022e 0xdb43454117804a 0x1c1436b84db06de 0x1a7429f85a10e82)) (q (w 0x171408b87510042 0x7da08bc021022e 0x2a9439941f78762 0x15ac4ad42d38e46) (w 0x1d1449b874a85ab 0x14c45dd443f8e9a 0x2a9c23580eb075a 0x820e3c46d038e))) (q (q (w 0xbcc34a44ed8b42 0x2dec43c895889eb 0x24245bd81950a03 0x65608b81c709da) (w 0x19320e3c3c31559 0xc8c19282090236 0x140628082b089db 0x65408b85d710dd)) (q (w 0x20ac45a41958042 0x1c8c11c82d28adf 0x44402842d38e9a 0x179e4db83928b8b) (w 0x1d1c3a5850f1386 0x17e635e874d0dd2 0x1b1437888d90e6d 0x1a3e49285c68c9b))))))) (q (q (q (q (q (q (w 0x1d1c3a5850f0bcd 0x179e35e874d0dd2 0x98a280c9090a01 0x1d1c5af85f90856) (w 0x14065b389090a02 0x134c12f80c10121 0x24243998b470bce 0xb142e3850d058e)) (q (w 0x1c2c2d08b670a02 0x845d0846d01c6 0x940ca84eb022e 0x1ccc2c48710822f) (w 0x97e5a58902832b 0x1ca2280c7b70e2d 0x1caa2c4c73b0d52 0x229a2f3c73d0d52))) (q (q (w 0x1cfc179825101c6 0x84236874f0b42 0xe743684021822e 0x17e60538228822f) (w 0x1a465538bc308d9 0x1d8234ec59d0041 0x1afa352c7590aa6 0x1ad63b0859f06d6)) (q (w 0x136c372855b0f45 0x6041b58a011096 0x60440887208303 0x217c5268a070612) (w 0x127446987348303 0x1d1c56387448613 0x13942cf81808d7f 0x212c39941818042)))) (q (q (q (w 0x6041b587230b3e 0xc220c0c02109ca 0x138c0c087450b3e 0x26b43a841818042) (w 0x139435a80210302 0x606010859d09c6 0x82184cb3717bd 0x20243a246f78b3e)) (q (w 0x1c960078b428e2f 0x1e365ca85410efd 0x1e0c3af88f50f15 0x1e0c2a4878a8f33) (w 0x1ace13e86b28f37 0x2d543f783090f09 0x6043cc86f70302 0x16745ab43098d3a))) (q (q (w 0x840c0830909d2 0xc265e58bf68303 0x1d4c39188af0e65 0x27743b243098612) (w 0x15245e587168d3b 0x1d84475876c8e2f 0x28e435f47178e2e 0x97c3a646bf9702)) (q (w 0x8435f84e304bf 0x1d9a184c6f70612 0x1394484871710f2 0x1bdc010830909d2) (w 0x1d32184c0210b3a 0x14c45fc45e78bce 0x11b421a810f005e 0xc2448285af0872))))) (q (q (q (q (w 0x21e2010c0210302 0x203439941819212 0x1d822d7c7530613 0x1f743c546bf9122) (w 0x16be2cf85af1522 0x59437bc80d0ed9 0x2fcc2d7859f090a 0x9444ab45af8b3a)) (q (w 0x1c4c4ac87370e2f 0x1c5e17987168e27 0x1c8e5e3859d0ed9 0xe4419d83ef06e9) (w 0x107c42c433b85da 0x16bc2f7886e8f33 0x1e8647587608b5f 0x14f23d3c76d0f0a))) (q (q (w 0x44417447a9879a 0x1d0a3d7c7a90b8e 0x1bac19d47b58e2e 0x1d4a19dc45508d6) (w 0x167438f859f0f6a 0x1e9c01085af0676 0x2d623d3c59d0b5e 0x2cdc36e47b5847a)) (q (w 0x152440747d18e9a 0x1f442cf87b50e66 0x16be3d3859d0b5e 0xe4a3d3c0830381) (w 0x2a23dacaaf0d06 0x1e6431586511722 0xa444d78aaf02d2 0x107c41582c70496)))) (q (q (q (w 0x1f460c484dc8c57 0x184c30f85578aae 0x1f6e4c18aaf0fa6 0x174e180855d0ba5) (w 0x114309866b0309 0x260c55781690452 0xe4a0c2c0a10826 0x1e0438086d30a1e)) (q (w 0x111c24d83a28453 0x152c3c743a3866a 0x153457784dc8fe7 0xde2a680368feb) (w 0x127c3fcc13d098d 0x1c403983288fff 0xbde17b89ba901f 0x7b430a84c10b01))) (q (q (w 0xdc2fb41e583ca 0xde3d686130f1e 0x8f22c0c3b91585 0x92c5df423d8552) (w 0x75e07781d68c2b 0x2b6a14bc56d052d 0xa4456c44198832 0x209e1258a7c902f)) (q (w 0x2f622c2c0110b09 0x1cc10742d585aa 0x83e2e4846880e7 0x2aa2234c0111421) (w 0x261c09d4829851e 0x20b60a18ab08277 0x18420b1c51f02c5 0x30409646118052)))))) (q (q (q (q (q (w 0x1e32096c2710186 0x93c20c478d8ae6 0xb5607882d48833 0x2a2a41ec5c916b1) (w 0x29c21748458a3e 0x21143d689a9108f 0x121c217484b9306 0x1043b4484f814e)) (q (w 0x7022d7c5af0083 0x192e31d864b13fa 0x242242ac6dd0ed9 0x1a8a42ccb7b0b3e) (w 0x167442a46a3801e 0x3c33e48558926 0x102233ec00d0022 0xfd425d81330256))) (q (q (w 0x4ae22a803b09d2 0xfd62d7898110a9 0x16be00680110d45 0x1a8e38f88970e85) (w 0x21562ca88950b1d 0x21622d8c0bd0b61 0x2a7a020c04107ea 0x61c1b3429f853e)) (q (w 0xfd65678963088e 0x21665208843073d 0x6620b2c1650fb9 0x87e0db81b3043e) (w 0x1d0237bc6f70e6d 0x982432c76b0d42 0x167c37b486d8bf2 0x219237bcad70b3a)))) (q (q (q (w 0xf237bc6f70b3e 0x10437b88658bde 0x2afc3c245a38b46 0x2b5c5e346f78eda) (w 0x22ec30946f78dee 0x9d42e983430c3e 0x9d6209844706de 0x136c4da836d069d)) (q (w 0xc541b0487b9012 0x21ec1b7814086c3 0x142a0a0c4db09ba 0x15b40e982970766) (w 0xe0e1d98382852f 0x300c03284b30322 0x3d4569419181e6 0xc5c0c84297852e))) (q (q (w 0x167437b8bd490f7 0x168c39146f78b46 0x21f62cf893a8e47 0x4ae274812b0675) (w 0x168c3c2887d1079 0x2ec4e7433b8b3a 0x9d2371c71f0dc6 0x15244a98275930e)) (q (w 0x4ac371883d893a 0xcec52985a30b3a 0x1e82095c7230826 0x294c2ce812b107a) (w 0x4ae39184130676 0x184c2cd8a811045 0x26d4223851f06da 0x254c2098a53116e))))) (q (q (q (q (w 0x1eb402484ca8b47 0x22dc52888450aea 0x254c2d1854d0a96 0x2482024c41314a6) (w 0x22dc2bf850d0982 0x1eb211cc239051a 0x147c2ba89a909ae 0x15343c788b70a3a)) (q (w 0x12424d849f0472 0x104c52987090e62 0x1bdc529812b107a 0xcec39184130b3a) (w 0x4ae09e84ca8093 0x3a211cc36d09b5 0x2a0c0ec40e98c7a 0xa36344855e83b3))) (q (q (w 0x64203dc07b0f09 0x64614b800f0546 0x17fa19dc80d0e6d 0x12745e444c184aa) (w 0x28e05185be89af 0x6d228ec20305dd 0x7fc0bc42238446 0x1cec287873c82f3)) (q (w 0x15d613d86008abf 0x9122bfc03103f1 0x9161cc8397079e 0x87a2d1c67103e5) (w 0x76c160417782ee 0x1b2c37c87a283b7 0x19403383828c03 0x1ee4601805e8707)))) (q (q (q (w 0x1821c1c38301e6 0x1ee40e781c50752 0x7c40fd82bc838b 0x74c3e14197832e) (w 0x1d0c574871e83e3 0xb0c0fd8b6c8753 0x257a344c815057a 0x14bc28246e3809a)) (q (w 0x764161452f839a 0x1bde5a5844683b3 0x142a391cbdd0879 0x274c38e47a19486) (w 0x1bcc3a648158ea2 0x2052411c7190e7a 0x20563a8874105e6 0x88e2bf822b0445))) (q (q (w 0x249c34a86a91169 0x13d627a88b48457 0x184c2bfc1690f31 0x51e2068146907b) (w 0x103600680110059 0x21f6258856b04dd 0x42444c7990c25 0x912447c4b10966)) (q (w 0x51c05c4337866e 0x51e41187828173 0x208e2d482db12d9 0x22463bd85150f0d) (w 0x1a1244ac40f0b21 0x29e421a4685903e 0x222647988889143 0x1202453c7991495))))))))) (q (q (q (q (q (q (q (q (w 0x1e8a455c741180e 0x205c567817f0692 0x1cbc4b18c0709aa 0x1c1436b87410ebe) (w 0x1b0c3a8417f8d0a 0x1d3c359873e8693 0x5f2342c7870e5a 0x24040ba46b38bd6)) (q (w 0x1cb6235806900ca 0x1cbe34389370031 0xcfc40380070b85 0x2f5c1488b08800f) (w 0x170c16288af96ca 0x9241408a849177 0x22ec5b28bd7164e 0x1684003843d0136))) (q (q (w 0x10fa003c59d0bb2 0x167421fcb650ae2 0x249453048bb800e 0x1764461c5bf0b86) (w 0x1c45d833f100e 0x2c9c12483e4800f 0x1efc3a043e58522 0x15540bd8a3104ee)) (q (w 0x247c18a84db09c2 0x1d7c3be85a906d6 0xa8c15e48bb8e0a 0x1ca2151c00f039e) (w 0x7ac394c759176e 0xa8c0bb88c98512 0x13e4c3804f0dc6 0x90c0db82010b21)))) (q (q (q (w 0x261c33388c911a7 0x13c028804f081e 0x13c3e2873a809f 0x28c426484e0809f) (w 0x1d041b5891f1012 0xed2264c75f0efa 0x45423881db111e 0x2e9a333c4b101de)) (q (w 0x16c26481eb0e52 0x35402788ba8993 0x116406b80d3015e 0x124c22d843d086a) (w 0x9435984b30962 0x13e2d080070b3a 0xcfc2648241173d 0x1acc249845b009e))) (q (q (w 0x178442a85e50b42 0x12c42ce80250bb2 0x199c391404f800e 0x17960f586868993) (w 0x138426d85550c21 0x1df43a8872386d6 0x98a394c7050ebe 0xa4454248098522)) (q (w 0x22ee3e2874b0496 0x1b2c3a5862b1205 0x10dc22c80cb0f8a 0x109439488bb0136) (w 0x18441ef837a9177 0x1d2c1b584e109b6 0x1ca43e286f90eb2 0x1a1a308c8bb067e))))) (q (q (q (q (w 0x3c45a85a91732 0x1844103888f001a 0x15cc2ce84b30962 0x13e02780070d66) (w 0xe3a308c5a10d29 0x1c359859d009e 0x168449f88ae800f 0x5d404d81c5062a)) (q (w 0x2404032859d087a 0x13e034800708d6 0x22521f2c3e517ad 0x147417786e3047e) (w 0xc5407781c5057a 0x11b40ba856900d2 0x11ac034890100ca 0x167401286b3000e))) (q (q (w 0x1e942e3404f809e 0x3c39742ef8572 0xaf450d83a50cfa 0x3cc17785db0db2) (w 0x11b423587b901de 0xbbe003886f009e 0x11ac1778a43087d 0xf92177c59d000e)) (q (w 0x1c23585a11486 0x1bc2f242ef85de 0x1be33e800f0b52 0x234c15e81790191) (w 0xfac1d780510392 0x35c06a806f074a 0x116c21e84351426 0x1b6407787b9004a)))) (q (q (q (w 0x1c235846d01e6 0x208a037c59d0d66 0x42c13c40c9801e 0x210428a87c709f6) (w 0x5fc02d81c7171a 0x16520bcc2910b4a 0x7740bc82430bb6 0xfac1d78051029a)) (q (w 0xbc406483d7074a 0xe7403685a100de 0x3bc3dc82a9004a 0x13c23680f30db2) (w 0xbbc359800708d6 0x1c2358a430b3a 0x1e542da8808809f 0x15e42d08909172e))) (q (q (w 0x1acc027843d0136 0xbcc1a4404f85de 0x13a036c7410ea2 0x13e003846b1486) (w 0x2d92037c81d0c89 0x1c2ce886f0bd6 0x13c2ce838f009e 0x13e5738036800f)) (q (w 0x1cf20bcc2fd0f25 0xf7c34c417f959a 0xdec26d808b0186 0xdac48f8a311042) (w 0x5fe02d817f038f 0x44408a867f08e1 0x17642df85c30a62 0x4f40274279800e)))))) (q (q (q (q (q (w 0x136c518854b0996 0x22b404081090912 0xa4400d8a85080e 0x8c00c836b123e) (w 0x3433e85a900d6 0x124c14b8191111e 0x2eba027c4b30962 0x48e29f856d0246)) (q (w 0x14344df8bd11119 0x2ac057879500a2 0x48c2d0843d0af2 0x9e402780e1075a) (w 0xdcc35584b30b3a 0x1cd2070c0070962 0x1bb43a280ff0b42 0xf0207fc75b0ebe))) (q (q (w 0x5fa070c59d01c2 0x3fc249833f0b42 0x38413c8007009e 0x1842988bcc809f) (w 0x11641d680ab015e 0x10f421a86ab0262 0x9c405d803481c3 0x122c52487ad0c1a)) (q (w 0x1c043ee8b670912 0x1cfc12882f30f0e 0x3842d08a950336 0x1d3c1bf837b067e) (w 0xa5c2b6836b080e 0x13c3ae89070f02 0x16742588373000e 0x7b40a788a6809f)))) (q (q (q (w 0x98441085b909c2 0x8c1b5829105b6 0x19f42d4801b00d6 0x38614b8191001a) (w 0x98c2ff8a2f0c95 0xa44163817102d2 0x28c42cc841f1056 0x1b5c5d88751123e)) (q (w 0x184450843c81ff 0x2084502883c8247 0x15bc52689970046 0x25409188b5001a) (w 0x116c07f87950a1a 0x16c1b986ab09e2 0x48e04a812281ff 0x1d7c33e87950a1a))) (q (q (w 0x3841b986ab01fe 0xdcc25984930d56 0x12c4027859d0d66 0x223c07040ff800e) (w 0x12cc2588493052e 0x5fe45980b281c3 0xdf41ff80cd0c69 0x98c17b808106f6)) (q (w 0x81c14882c70496 0x1d440e3836b123e 0x1c1436b875f0b52 0x8c41488328819b) (w 0x20742c885b50986 0x14341b5837b07f6 0x18520e3c5610f2a 0x193c31e8a6501ce))))) (q (q (q (q (w 0x7b44f9861b0c0e 0xaec41582630912 0x92c3ca82f711e6 0x1bb43a28291058e) (w 0x13c422d8207038e 0x130c4ca8824838f 0xdec518899703da 0x204479861d1056)) (q (w 0xa4412585b904c6 0x1ac011836b123e 0x3433e800f0272 0x5fc06681c7116a) (w 0x15cc259849301c2 0x13c2ce80250d66 0x3fc19f80070962 0x3862ec8594819b))) (q (q (w 0x3e426981711079 0x48c42f850d0f66 0x1c0436986ab0b36 0xce207fc24b0eba) (w 0x22cc1bd83fb14ae 0x3fc19f875d004a 0x1d741b5874f06e6 0xcf435987870966)) (q (w 0x12c402780cd120e 0x5d2027c59d000e 0x19414b80cd96ea 0x304a07fc007009e) (w 0x6c414441238a66 0xa8c275840d0062 0x7f4100831704de 0x12c1df85e90a3a)))) (q (q (q (w 0x13c51281230bea 0x191a018c59d000e 0xc429f856b10f6 0x2eea018c00701fe) (w 0x4e607585310bae 0x2a9c23580cd075a 0x13c003886f08da 0x17a4429831882ff)) (q (w 0x17d407f804f0b42 0x3fe018817f0b3a 0x22d42d485851565 0x7f646b80fe838f) (w 0x11b425680e30381 0x293412586370c4a 0x148429182c71056 0x7f43ad875f0e8a))) (q (q (w 0x14fc278845b00b6 0xc40bf800701fe 0xda430f4031809e 0x26d426d820b0c26) (w 0x101c0f48ae309ba 0xa2c53b88e480b7 0x14bc51240ff8176 0x13c0fec56102ff)) (q (w 0x13c0664201800e 0x80601882010417 0xeb407587b31775 0x9be553846b08da) (w 0xc42b0804f0402 0x5fc0664031800e 0x1fda066c56104de 0x167414b887d10f6))))))) (q (q (q (q (q (q (w 0x8061058031000e 0x4bc2f489390be9 0xeb407580510396 0x11b4078868d08d6) (w 0xc40278aa70b3a 0x8043ae88d7000e 0x13c066859d0062 0xd4c3494007800e)) (q (w 0x1c2c2384031802a 0x182027c357079a 0xed450d88c10546 0x12c40038031009e) (w 0x1bfc29c89250966 0x2a2407a86928063 0x1a4a066c04d06ae 0x3ae07a80ef1196))) (q (q (w 0x33407584c91511 0xc45b08315000e 0x2ac22884368063 0x1a4c0268666819b) (w 0x12c40068007087a 0x143c268833f0966 0x3400780190d0e 0x12cc2588031111e)) (q (w 0x1341ab86928063 0x2d841ae8578809b 0x454492839d0b8e 0xc421e86930262) (w 0x171c40340eb800e 0x2c2c3668587124a 0xc425980eb067e 0xd4436b8aa081d7)))) (q (q (q (w 0x122c170861681e3 0x19840788b6306be 0xcc44c3834f0cba 0x109448488070b36) (w 0xedc1e689170b42 0xddc21e8131076a 0x1fc00a84b10926 0x137c38640f1800e)) (q (w 0x26bc11781b702f6 0x7ec0ff81f50bbe 0x157c2e385bf058a 0xa945af84d10a1a) (w 0x201c2ce85a10536 0x3b41c5838d00a2 0xd5c5fc8b0b0872 0x3ac4c980f1067e))) (q (q (w 0x1312075c031000e 0x240a078c3c3077a 0x45c098412f8afe 0x143c268833f087a) (w 0x3400780190d0e 0x12c401880eb111e 0x80c29e40318966 0x13e2df85c3009e)) (q (w 0xc2075c3e10b01 0x176402740318bc2 0x167406d404f800e 0x1674018877b009e) (w 0x13e2b8874a8063 0x260a282850011 0xcfc0268a1b161d 0x1ee423680ef0d26))))) (q (q (q (q (w 0x1a4c19f8807000e 0x11b407787b9000e 0x6fc27c404d8062 0x2b7a06dc541048e) (w 0x182c51f4117838a 0xc40e2c0070263 0x179c41c85888397 0xa940cc8b5f03f2)) (q (w 0x12c07b80130b42 0xe2c48087af00ce 0x11ac3968379071a 0xc42ce846d0872) (w 0x72c0268bf9067e 0x2f140e54031800e 0x1c5c38d40318062 0x72e2ec80a2809b))) (q (q (w 0x7e614885710329 0x1363a7804d0e7d 0x26c2d081f983f2 0x10d421e84510396) (w 0x80601880070b3a 0x11a43f28a050449 0x16a400383770b0a 0x640358031052e)) (q (w 0xa5c0c8888f001a 0x80425984b10062 0x11442ce81f88403 0x10f404d8007086a) (w 0x71a100c5a10402 0x14820e3c4b30962 0x8040e2420b81fe 0x6be15281ae8403)))) (q (q (q (w 0x3fc4da82950359 0x1c143a8871d0e82 0x3207fc9090f06 0xb20d6c87d10f6) (w 0xbc2ee8337177a 0x114414985310b7e 0xc41a984b30962 0x17642e14225800e)) (q (w 0x1c1c584391282 0x2ef2117c201044a 0xa2603082799166 0x19e427a87b70d29) (w 0xa2e48482910512 0xcfc14582790d19 0x2504587427986a6 0x15b4111822a8517))) (q (q (w 0xa2c21c838d04f2 0x89411785a1054a 0x12cc258833f0396 0x167400380310402) (w 0x12c414b8a108397 0x15b414442238966 0x88c25984b1038e 0xcfc00383530396)) (q (w 0x3da0e3c0310402 0x2c3a07bc0510246 0xcfc01880f70222 0x11b4100800706ae) (w 0x1c5c38640f7838e 0x72e47d816f0e42 0x21bc236813901ed 0x71c1ab83530062)))))) (q (q (q (q (q (w 0x141207bc0070402 0x3c0e8856d1166 0xd4c19f803117ea 0x4e607b80070402) (w 0x301a0e8c8b3137d 0x1354131870705a2 0xde2111c97b1212 0xec34282230136)) (q (w 0x8419f8451066e 0x8965ed846c8447 0x5ce0b982a50365 0x1b84386820b0e55) (w 0xa740ae87030306 0x10e20aec0291212 0x3fc0ae8173071a 0x14fc26e817b0052))) (q (q (w 0x8408c833f03a2 0xa61ab822503ba 0x21ec0e3859d0445 0x80409c85a101ee) (w 0xa207fc031000e 0x12c11680ff0162 0x21ec02f85a1044a 0xcfc01880f70272)) (q (w 0x8040e3835706a6 0x71c4ae859d000e 0x72c40d40298062 0x171c1628955043e) (w 0x13414884d10a1a 0x2c4c131404b854a 0xbc162804b071a 0xa44268850d0b8e)))) (q (q (q (w 0x16840268909067e 0x804003859d1326 0x12cc00682970026 0xbe01884b10052) (w 0x12e00389930051 0x51c268851b1029 0x3414b802f0096 0xc425880290966)) (q (w 0xbe2d08201067e 0xd5c45982d508d9 0x1c01780310052 0x13a014c201067e) (w 0x209a017c5790f8a 0x1d3c3c3871b051e 0x250408781db005e 0x1a4c21e84510136))) (q (q (w 0x1acc003859d086a 0x2734370402f8052 0xc40f588aa8063 0x322018c291181a) (w 0xa4359802f111e 0x1dea017c4b30962 0x63459d80311082 0x73c16286890326)) (q (w 0x1acc22d83150546 0x15a419f84b30962 0x25c2018c59d0052 0x13443648ba70b6a) (w 0x12e484806d172e 0xcfc35980310b42 0x1c1a980610052 0x1ae40178b0b01c6))))) (q (q (q (q (w 0xa4359802f067e 0x7aa017c4b30962 0x2e640ca4031930e 0x13414d85ab0886) (w 0x1b8c1da404d8b42 0x3d44608315057e 0x13e00a80290d66 0x1acc21e809b0099)) (q (w 0x1c01780cd0052 0x12cc006804f0b3a 0x3012026c4b1005e 0xe2c070406d8f2a) (w 0x248c2b489a7070a 0x3b4028823f009e 0x1c02683571616 0x12c4259802f001a))) (q (q (w 0xec0d8402f8052 0x13e01781c4809b 0x11441cc803b0fbd 0x7ec4b78438819b) (w 0xa400382bd0406 0x38660b831b0392 0x13542d5825d0a01 0xa445bb8ba70d92)) (q (w 0x284c07082f1168a 0x24041f7840b019a 0x1acc012846b08da 0x13c19f859d0052) (w 0x33601785a1000e 0x11cc3dc80f30191 0x3341f985690ace 0xd4c01780290d66)))) (q (q (q (w 0x12a064c007009e 0x32419f80290d66 0xbc027846d01c6 0x20d433c402f8b42) (w 0xe541cb83fb08a2 0x6b4447840d0066 0x9401782970322 0x124c2ce80070052)) (q (w 0x1a025c4b30962 0x3b4504404f8c16 0x10f404d81f88193 0x12c2ce804f0b42) (w 0x17dc3cc813e8097 0x27cc0b486130cca 0x12042928527145e 0xa1c16d84d104c6))) (q (q (w 0x16a4011806b0036 0xa5c0c881ad0c22 0x13c4359845b067a 0x124c2ce8029005e) (w 0xd4c19f84b30962 0x163a027c0070096 0x3363d98051047e 0x9040c683890369)) (q (w 0x254286806d121a 0x52415280c900c2 0xbac02583530966 0x3342d086b3009e) (w 0xf542ce80250bb2 0xa40178561000e 0x15842ec80cd0526 0x1674012802f07aa)))))))) (q (q (q (q (q (q (w 0x166a027c029000e 0x149429381691112 0x8c03584d109aa 0x342d4800f0036) (w 0x1acc25984b10926 0x12c1a9833f0052 0x25ba025c04f000e 0x13e3d98051047e)) (q (w 0xa5c032804b02e9 0x22cc04a406d805e 0x10e402780ed00c2 0xcfc032822107aa) (w 0xbc5538561052e 0x1b4014804b08da 0x7f40144007800e 0x13d2027c02f0096))) (q (q (w 0x13c45a80df0b42 0x1acc2d4846d01c6 0x12c014856104de 0x1e017879d000e) (w 0x16845a986a117ad 0x3ac2684029800e 0x10ac26a402f89f2 0x50200ec16f003a)) (q (w 0x222c41c854102d2 0x12e362850f116e 0x271c0df8545005d 0x184c05f86250cca) (w 0x22642fc8a1d0346 0xaa42098a53144e 0x143c421843b1072 0x261c025888b02d2)))) (q (q (q (w 0x2fc54085f6809f 0x260c1b686130c02 0x289c44c884506de 0x1d943658a1d0826) (w 0x1cf2027c987009e 0x187c395829f159e 0x2d4309801d0e32 0xa4421d82a70276)) (q (w 0x28744c184490fa6 0x1b3c5a587790dee 0x81c18a804f0ece 0x62c3d5401d930e) (w 0x26a40d186410182 0x294c44c869b109e 0x297421d81690826 0x261c025888b1072))) (q (q (w 0x92c0c282628097 0x20ac50e8291058e 0x12c3b286cb0e96 0x81c00e825f130e) (w 0xddc003849308b6 0x6fc01740298052 0x11430d866b0c9e 0x8a421d88430002)) (q (w 0x1e0428785410e02 0x81c22d8447005f 0x1da424989530826 0x1dec02082a9000e) (w 0x190a014c0070052 0x15f458e87bf046e 0x143c2a087ab1126 0x210c3e98b3306da))))) (q (q (q (q (w 0x104c513889912a6 0x12e4c383871682 0x147c036c16709a5 0x30c060803706ce) (w 0x5e4096403786da 0x25620f8599050e 0x1d1a014c59d0051 0x2d600381811356)) (q (w 0x2fe3b288410ed5 0x28c42aa80950979 0xdac26d84e11042 0x1da437887650eaa) (w 0x21c451882e8193 0x27dc24980c90b42 0x1d52043c0070052 0x1bc43b287470e46))) (q (q (w 0x9042d080b48193 0x15a425885eb10aa 0x2d60438029004a 0x2d4394848500dd) (w 0x81c04380410192 0x7ac3b5406f800e 0x116c043c6f10eca 0x3260a28836816b)) (q (w 0x19c43c781f30255 0x210c21d80450f5a 0x1eb428c806c819b 0x304061878f06ce) (w 0x254c42181a906de 0xa9a036c2070efa 0x19ec4a9848d0b7a 0x294c4c3806d0062)))) (q (q (q (w 0x104c1038a271132 0x124c22d8315010e 0x27dc03783770ae6 0x322018c0070052) (w 0x10ec097862b0ca2 0xb1c131882b0d62 0x92c2cd824b0522 0x15cc36287650e8e)) (q (w 0x81c4a980cc80db 0x289c1b7841314a6 0x1bc1bb8573130e 0xa4018804100da) (w 0xfd2037c0070926 0x1cec44c82f30182 0x168403786f90e96 0x81c249806d0826))) (q (q (w 0x1c01880410052 0x1e640de83ec8053 0xc631b8599083e 0x1ffc30f82dd0c25) (w 0xa2037c48512a6 0x141c3a640298b3a 0x152c20e868a8193 0x30c1b384db088e)) (q (w 0x25dc13881870182 0x1cdc4ac828704a2 0x1684066c6c50de2 0x124c070c7670e8e) (w 0xa5c0038041040e 0x94c43c40eb8052 0x112406080c306ce 0x3de5a38733088e)))))) (q (q (q (w 0x18d207fc493144d 0x2aec131891b13e6 0x22644848291058e 0x3dc1b7836d0d16) (w 0xa5c020898701ef 0x1c24982070052 0x3ac2d080ff0056 0x1d1a075c0290506)) (q (w 0x291a07fc767019a 0x13140788a2900de 0x2fa44a98aff0ffe 0x1d02037c74d0ea2) (w 0x4ae345810f82ca 0xdbc1b6898700de 0x168407f8a270056 0x27ac276406f840e))) (q (w 0xabc158897702aa 0xa1c1288a8f03c6 0x1d1c39b82cb12b2 0x3c42d1412d8ed6) (w 0x2bfc3ff84c50c12 0x2fa4513836f06d6 0x4be35e86e90ea2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008533760098310),(3,17114554581),(4,3691192340),(5,3758383124),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1148524568480202803),(14,42374010723369088203578621414718783560),(15,8523571222),(16,128108004597946),(17,106663500726279),(18,136355616989403),(20,1148546562806997167),(22,106663500726409),(23,41210935944775219975882501787813789724),(24,963149692650488310228041564166),(25,109414427410578),(26,145138219417609),(27,18776927656599367969084333150194237446),(28,13423018121),(30,140754468872379),(31,12212172463294772527110),(32,120410751844472),(34,1842014031989407760),(35,8389353501),(36,16711901396),(37,8855491114255044558894),(38,70125113921492577663877273),(39,70729982709178318604419118),(40,13691617436),(43,14942214005766452543494),(44,89620667891861),(45,34156213016588757638447110),(46,1071986469458370723),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,106663500726289),(54,8892384602401524359252),(55,631425591217571682604473589854),(57,14462819345029113585670),(58,1144046262451953776),(59,4026982436),(60,8389058596),(61,9372026982010096779390),(62,14497259628),(67,76170960666815721233924180),(70,10404224894390134603803),(73,1144052859924373625),(74,36573068554175826830352400),(75,8892402629446632571036),(81,140754468823227),(88,85772108734610),(89,129758144454851),(90,76170960698353013455544404),(91,107212853936277),(92,65289853400927773301874824),(94,16711622782),(95,1135035763185582140),(98,10256813081834014621720),(99,873787398823288983),(100,1080980471285203056),(102,524941587246414726462966292526),(104,46734814674973),(105,117111142949015),(108,14462675234789779685392),(109,737846419553469402881278181410),(110,65289816507423682427240584),(111,68723637968922),(112,631421963406978041259338924078),(116,14757800614821955338267),(117,1148557008167461039),(120,6308864069),(123,35228314867133297616942234743456530438),(125,1270046982970499095),(127,594275298788430624376736088110),(130,752701397239825061232456826909),(135,1135023666544205878),(139,9408839397118288814255),(144,8523096095),(145,139103993028781),(149,5111692161707467203919788491538438),(150,5111692162918643719988186790445140),(151,623985859730964484156387967022),(152,999919528095326404),(159,99740291233319584879116355),(160,2292184657411269611343477163032582),(165,10805805208),(169,101553901341682612642054176),(171,2292182183949633074703935245254662),(177,2292182181832942898148468710309894),(181,64079931448118263008444472),(182,1135023666813649020),(187,70124486759217318772097160),(190,1153060609002791125),(191,8892402629446834282683),(192,12483739733),(197,10846928735012546469922),(203,855786745417285800),(204,100067236438178),(207,6308831283),(208,4563820565),(209,25692219484141622464217094),(210,3758465044),(211,745542),(212,140204644991030),(213,1085496717511090332),(215,614088383898493834126666530968),(224,737844302162181460226912567322),(235,8080547696631610581147),(236,8633932013241286017178),(237,103366643802266),(240,139654890127486),(242,508958988453650469),(243,11216124833512066236456),(244,62129789599789),(248,1071985916682657967),(249,12396716465226540220488),(251,1071985918628978861),(258,71335294173751263377039523),(263,1080992565644222558),(264,1342104577746755623),(266,28715050726680737194762256),(270,1053942376886517854),(276,74962255793753174277586962),(284,901187),(285,11216124826914795126824),(286,139650191056955),(290,72544109439018734414512264),(291,7584186415),(313,1663350723072556335735950884880400),(314,38387564232372776417329158),(321,140204713058539),(326,2555860942180512953954578804637702),(331,1148547112294113455),(332,129758143701051),(359,32439351353369),(361,72542412185420665486508068),(373,16912982202),(374,14228742341),(379,32989308715039),(383,2576175530366135190100755305594886),(386,5719862356479637961961729977188370),(387,2576059161281805791331996049473542),(388,102266796236858),(398,128655075303518),(399,1058468521871622306),(411,72544109439018734414504072),(413,116560447397972),(417,8523726879),(428,1117021358837923925),(429,9445818463006825767088),(432,9408794353975390855252),(433,4899495958),(435,2619644842743326457872),(440,13423403202),(442,13826056386),(449,8670969634170040967327),(457,3984879541283960520710),(461,8560262142083779338376),(465,817072465783354039329855406147),(468,1144014371111813182),(471,1148538315395580050),(477,139103993036956),(493,1053958869560836180),(494,232760536037107319030314844166),(499,7449755727),(500,66524614713392),(516,9187383865151929393302),(519,114912791199944),(520,112161730027669),(523,18611058115813976549962639217795399686),(524,46730989191187),(532,46733002686500),(537,8523849822),(541,876589),(550,1144050657008746559),(555,9150562458240799809673),(582,8389304397),(583,8389304349),(594,745551),(596,8523571279),(602,17047478490),(604,17047478447),(607,563002184384872504),(608,14647012062340783030278),(619,16108044415),(630,144294678647088453969743795054987790475282),(634,7600896327966262542399),(663,1085498367852109997),(664,139104127639708),(666,683368292190171581960094449688),(669,72845197051658138817970329),(679,8523751503),(683,7181099055),(698,4161200150),(704,1486237360290619461),(709,1135035763186417789),(715,102266796236910),(724,1135020367473262716),(727,954876382378442836),(728,1153058409375531134),(734,8389361709),(738,112162871017627),(745,8523595823),(758,959374476796428343),(760,7822293274650800529501),(763,1751936541212688390),(764,3136257261247286870022),(765,1769950939722170374),(766,62129789829193),(767,1787965338231652358),(768,579387977797812130688010534940),(769,1805979736741134342),(770,1823994135250616326),(771,1805985234970443792),(772,15089787958356128956422),(775,3252489),(776,1148531166355374134),(777,1747438439814627344),(779,1783467236833591312),(780,14794640053176776130566),(781,1823999633479925776),(783,14351918195407746891782),(784,45084674809881),(785,14610172612439680614406),(787,3219733),(788,8523489359),(790,3219755),(791,3252501),(793,3252503),(794,1582161660512826952449269436645382),(796,3219739),(799,3219787),(804,981897980142665818),(806,524941585881198023626862297138),(813,873800593164091450),(815,3219781),(818,3187019),(829,1135035763185762397),(830,927851486079336520),(833,307042983687591149205452980240),(835,1053948976305422442),(837,36572884032688045915504646),(839,1139542662825083037),(840,1058467972920918175),(842,927841590474686518),(843,130305551278274),(846,1053958869560934422),(847,28412782378288932481982480),(848,696375),(849,9371765728147973849170),(850,1144042961635237960),(851,1139541013624758459),(852,3959873577),(854,1071985916615409820),(855,138551150084245),(858,1144051207972913278),(859,51681945903129),(861,139654084813023),(863,9371846778645333581906),(864,51681945968671),(865,4161232922),(867,102266796236894),(868,8389484612),(872,62129655603274),(874,1144042956669296749),(878,8523595835),(879,65289410679062857648423062),(883,76473265913203121821540508),(885,16107839691),(887,409619),(889,68723436609561),(893,32439351566358),(899,102265856147493),(903,1139539911093215405),(905,954863186761908283),(907,3959873561),(914,8855365003568129228912),(966,139653681127535),(967,14462598659850004201478),(968,193138595101796557928137883654),(969,23576488700422420563116048),(970,1024108),(971,1024113),(972,213860581916678),(973,1144052859924349039),(974,140203504918735),(975,572007186159501318),(976,1071985917353828522),(977,193141617416390630498019442694),(979,6044420523312590522178867751460883),(980,1080994218401947820),(981,7584178214),(982,1769956437951479824),(984,139104396091548),(985,132507057873052),(986,168798665334872357465466871379727973744646),(988,122060489056403),(989,986391685037809818),(990,7584178246),(992,140754468577483),(993,1071985916682657962),(994,1024107),(995,68726859587658),(996,1071985917487964323),(997,6107602994),(998,5704851492),(999,1085497268340482223),(1000,7382425647),(1001,671823),(1002,3252519),(1003,8389353532),(1004,8523571262),(1005,17780148651478653625718469423483977734),(1006,8389361723),(1008,8523497551),(1009,1040446),(1010,8389533732),(1011,1153060596586266644),(1012,8523472958),(1013,118761551667401),(1014,1085498367852232860),(1015,8389533755),(1016,8523472928),(1017,118478899786319166898831366),(1018,62126433959983),(1020,6308986911),(1021,8523595855),(1022,8389484629),(1023,753695),(1024,15052921508301967499330),(1025,544982288719904793),(1026,62128715800608),(1029,8523595831),(1030,1040439),(1031,4026990609),(1032,8523309111),(1033,6174760992),(1035,8120680477),(1036,68727060914261),(1038,1024092),(1039,8389484636),(1040,6308905033),(1044,1369163009150484505),(1045,8120655908),(1046,91881055767575648882982941),(1048,4686035978764266110982),(1049,3959873568),(1051,91882494631631095138156576),(1052,7584178244),(1053,571987942693027878),(1055,139104932995308),(1056,8389484604),(1057,7181344845),(1058,925741),(1059,50583239802909),(1060,5302050841),(1061,1769976781668499472),(1062,16980082797),(1063,5704925213),(1064,14647097645578116849670),(1067,14698406047),(1068,817074582141520725567565578306),(1069,1071985916682657955),(1070,4899495944),(1072,8892402629444485013660),(1073,8523702310),(1074,139104932995259),(1075,1040494),(1076,8523751531),(1077,8523702342),(1078,210470662862764516999593852934),(1079,140754468716763),(1080,6174711828),(1081,1148557009375559868),(1082,8523571259),(1083,69826572542046),(1084,696370),(1087,16980475965),(1088,8523702366),(1089,1040491),(1090,279798025736104219476255440902),(1091,12818833502),(1093,7584178212),(1095,1148540515224412334),(1096,1135043461243666541),(1099,51682549882905),(1100,6308929558),(1101,6308986905),(1102,68723637968938),(1103,32989107265556),(1105,6308929609),(1106,671799),(1108,7382425635),(1110,62128715956297),(1112,8523751518),(1113,1941572),(1114,927843789497942074),(1115,884777),(1116,972894621258891305),(1118,15905824860),(1119,9372026983113165594826),(1121,1153060608935805114),(1122,10134208594),(1123,68727060791356),(1125,1613932),(1126,4161208337),(1127,1351748),(1128,745494),(1130,745545),(1133,8523726907),(1134,6308978761),(1136,745522),(1137,745527),(1139,68727060783189),(1140,8523751515),(1141,7583998025),(1144,66524614680598),(1147,69826371108919),(1148,7583670308),(1149,32989308715044),(1150,1153060608599883932),(1151,1139543212782231701),(1153,671803),(1154,9445872513348911407290),(1155,9408956492909703970936),(1156,12483739699),(1157,103916332523676),(1159,265743168031834150),(1160,32439351566374),(1161,1153058407294771353),(1165,3959881759),(1169,128657827389637),(1172,119860995194963),(1173,999919526887129244),(1177,8523726939),(1178,8389492827),(1182,1040497),(1184,103914050592914),(1185,8523571270),(1187,499930348655099951),(1188,1024029),(1189,683368291341567303126112968722),(1193,6308929565),(1196,954863182198333499),(1198,129207516225743),(1200,4161241113),(1202,14698537114),(1204,1144034160576274525),(1205,1053942376752324662),(1209,25692736177638115870228496),(1210,14647097636781285597190),(1211,279255616248537126),(1212,17047437407),(1214,745531),(1215,127961291594075644193300841144209903845382),(1217,5704925261),(1218,17181941869),(1219,770065),(1221,207996897813956156608928170000),(1222,1040443),(1223,8855256902875904172086),(1224,6107602964),(1228,51683154042953),(1230,14026522716),(1232,1787979085415464966),(1234,1751946989861617670),(1235,986407079945781434),(1236,1769965786551910416),(1240,14499519159699180265490),(1241,60480320806954),(1243,46733002686493),(1244,46733204062237),(1248,8523579471),(1249,6174711827),(1250,1724197948860790897544004456546310),(1252,1024077),(1253,38386863075924849274781702),(1255,139654687866934),(1256,1144016572148334655),(1257,4161232921),(1258,14124629597067599032680484508161671174),(1259,1769961388371099654),(1261,34088618926117),(1263,125238035656502422153554536019398863486982),(1267,1040463),(1271,69824290562080),(1273,6308405267),(1274,59927544922157),(1275,140204713058491),(1276,14499546182396724600850),(1278,1270064574820999191),(1279,1080980467325198420),(1280,7),(1282,1024045),(1286,753681),(1289,10403119253),(1290,548914),(1291,6308864032),(1292,14698496159),(1293,139101912670395),(1294,696349),(1296,14647093112288856678418),(1298,1058467972921122988),(1299,6308929606),(1303,6308470805),(1304,6308831299),(1305,62129789575237),(1306,52232976990239),(1308,17047027771),(1309,5369307204),(1310,68727597391913),(1312,62129789821002),(1313,13624737989),(1318,8389091357),(1319,13221372011),(1321,671751),(1324,7584202769),(1325,62129789821008),(1326,7584178217),(1329,118478825850722435089956870),(1330,1342130966160039973),(1331,737844302235972945069583220773),(1332,85772108750997),(1333,423388948615307290),(1335,14462751801482010001480),(1337,32989107093523),(1341,1144027566728003710),(1344,671779),(1345,104466155413658),(1351,68723637944349),(1357,210470662272369615354256818182),(1358,210470662272369611505966120966),(1361,8523571255),(1365,8523333679),(1367,3758506029),(1369,8389492795),(1370,1040431),(1371,46733405388829),(1372,14351828114618972332050),(1375,8389533781),(1376,51682549882911),(1380,6044420522708016954428408249745443),(1381,954873078474244178),(1384,70125519893996081396629640),(1386,1058450378587496602),(1387,1024085),(1388,4161208349),(1390,34088618967085),(1392,30790016974895),(1394,50583239802947),(1397,122106156644342787438133278),(1398,5704704019),(1399,32989107314727),(1400,32989107249187),(1401,314474552415573219854302445574),(1403,129758144454863),(1404,5704826902),(1405,215506963595273),(1406,1085497268340744399),(1407,8389304388),(1408,51682549948447),(1409,69825297268767),(1411,959374476796428338),(1414,101553901332675413387313184),(1416,140754468872427),(1418,8523595807),(1419,1040415),(1420,6174646297),(1421,8523726895),(1422,7248076835),(1423,30790016876566),(1426,1135039063197188164),(1429,14315177848892333588552),(1432,1144053410217984236),(1436,139654889177183),(1444,7382638671),(1453,314460346836072349175294066694),(1456,138554573144173),(1459,16644489273),(1460,9371900836136794947666),(1461,139651399532654),(1468,1080966173674037306),(1469,116560715268146),(1470,1144046262452551806),(1472,139650460352638),(1473,139654621692024),(1475,8191340768108928786603),(1482,131957099847791),(1493,128655343738974),(1498,900819987341131830),(1499,4899397673),(1504,837769594772381754),(1508,131957099847774),(1521,118761551274137),(1522,139652204838995),(1523,139654620708959),(1525,1135035763185762372),(1527,900822188578897983),(1528,1144024268730073214),(1531,1144016572148678782),(1532,1053962722549907605),(1537,1058450378587398298),(1541,139650191573074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc1b689870255 0x81c0978a270056 0x4ae278812d0ae6 0xa414b80410b42) (w 0x1bc22d80070926 0xa414b804101d6 0x18d2014c0070926 0x153426e406f804e)) (q (w 0x1e4c2098983006e 0x3041b7836d0186 0x289c0118953006f 0x16bc03584931132) (w 0x12c4006800f000e 0x1ed2075c88f0966 0x30406189830fb6 0xa04124884f1132))) (q (q (w 0x104c249869501d6 0x223c006806b0046 0x12c425985af001e 0x241c2d085b3000e) (w 0x40401b40c38052 0x21c444c8a27098e 0xcfc4ce8394806f 0x104c451842d0cfa)) (q (w 0xb401b8019004a 0x34019806b0046 0x184400385af001e 0x124c06185a90be2) (w 0x3c447800d000e 0x167425984b10052 0x1eb40f288f8804b 0xc8a014c74d1306)))) (q (q (q (w 0x233444287ad0592 0x277c0a7882a805b 0xab2019c0430906 0xde164832303be) (w 0x25dc01b80330c25 0x18f4073802904a2 0x233430c878f0c3e 0x104c1438a53156e)) (q (w 0xb2014c49b093e 0x13c3b3402d956e 0x15a42f585e88087 0xdbc04a869e8187) (w 0x116c021409586da 0xc540618297040e 0x382021c007004a 0xa0c03640e1840e))) (q (q (w 0x1c3b480e1000e 0x50426840438086 0x222c2878a5d02d2 0x1d9c2a086c50de2) (w 0xc54061806d8eca 0x81c0038025052e 0x3863758ad08187 0xdd43aa803b08d6)) (q (w 0x5ac01a832b10ba 0xa1c35487170d16 0x168439b871312b2 0x127c311860f00d2) (w 0x126c37882070d8a 0x1d1c01280210086 0xd600387690186 0x21ba021c2390d15))))) (q (q (q (q (w 0x9401a80c38bd6 0x12c1bb801c806b 0x10641b3401d840e 0x12e10387bd088a) (w 0x1f6a075c6a10e75 0x1cf4124812f943a 0x7424f80eb0096 0x38c4078061029a)) (q (w 0xb9423682911256 0x1ee408b82c505ce 0x94003845b0b42 0x762098a53052e) (w 0x2964025c84b0f1d 0x3ae24f841314a6 0x1cf43118975025d 0x1f4c24f80eb0dfa))) (q (q (w 0xa442098a530472 0x7600e803481d7 0x104c223884f005d 0x126c025402f8552) (w 0x1b4c209802f093e 0x743bd87810e02 0xd4103845b052e 0x261c07b8446803b)) (q (w 0x12a017c41314a6 0x126c24f841314a6 0x1b9441986e881ef 0xbe01780f700e2) (w 0xe8a016c02d0f1d 0x25d41b38071868e 0x2dec57680f784a6 0x45e20987331306)))) (q (q (q (w 0xbcc34580030051 0x168401740298936 0x1c01a801d0082 0x254223412f840e) (w 0xa1c128890f0052 0x4bc37e874d0e7a 0x81c22d8a530b42 0x1c00e80410826)) (q (w 0x7601280c3006a 0x30427080710f25 0xd624f8413088a 0x2b02038c58b02d9) (w 0x9b427040c3893e 0x1c05a412f8896 0x2d600e8315052e 0x19ec3be88c70ef1))) (q (q (w 0x203c42886228273 0x1f4c52982870186 0x1cf209dc2390826 0x4e409d81a91032) (w 0x89c15e82c5040e 0x17d42f485a10a7e 0x9414b8007062a 0x1eb209cc0b5003a)) (q (w 0x1e3c421843b143a 0x1c143a080c30277 0x1f4c50085a1040e 0x2c320a0c7fd0826) (w 0x182430086710286 0xd2c1a687ff0b7a 0x1be45f5867b0efa 0x1c50087d30282)))))) (q (q (q (q (q (w 0xa5c2b98413040e 0x2d600e80b50272 0x743b587ef0ecd 0x4e600380b50e8e) (w 0x4ac0a0c287097d 0x162c39b89590596 0x1dac3a381390b42 0x2d4003801d08b6)) (q (w 0x5b455f80c88273 0x2d4003801d0b42 0xa3402140c98272 0x1d443a0849b093e) (w 0x9ca0a3c7050dae 0x27c3358975006a 0x105c3048623050e 0x1f742de86e90e66))) (q (q (w 0x104c529849f0936 0xd341a5848510e2 0x4ac0a38aff068e 0x15cc2d0807109e2) (w 0x172422d81390192 0x2d4003801d040e 0xde4fe8036806b 0x1da414b83590f0d)) (q (w 0x1c00e80350082 0x38422b8390803b 0x7201ac2ed0dd6 0x151452d401d8b3a) (w 0xac0138af8813f 0x251c1f3802c804f 0xae12882f30826 0x1f42016c49b144d)))) (q (q (q (w 0x15cc39b806d0a82 0x8cc075804e80db 0x15042b9850f0afa 0x1c036800708b6) (w 0x8dc289857c809f 0x15424d80cc80db 0x1d1c39b85410086 0x12a02ac6f10d8a)) (q (w 0x1f4c3d580c30312 0x12e2a08a590826 0x95c2ff866910b1 0x12c399859b04b2) (w 0x9c2a082390fa6 0x116c02780550826 0x260c07b404b800e 0x1be4365859b15da))) (q (q (w 0x1e3c311863f0826 0x1b2c22d854d009f 0x1d9420980c30df2 0x1b2c0274055800e) (w 0x1f4420980c30df2 0x1c3b2845b00aa 0xb61b7802c809f 0x12c3b2873b009e)) (q (w 0xc4328404b800e 0x2b741f481890476 0x1aa448182c7102e 0x27dc3a382f312ee) (w 0x1d9c39b82870492 0xc6003845b0d8a 0x9541298367025d 0x104c06186fd10f2))))) (q (q (q (q (w 0x12c018855713ee 0x13c4fb873c809f 0x604018404f8096 0x1d92018c04b009e) (w 0x1cec124800710f2 0x3a404840318062 0x210c06080a10c0e 0x104c3808229108a)) (q (w 0x116c06182490ae6 0x104c42780410552 0x1cfc3bd80070ed2 0x27dc3c0404b8062) (w 0x1c01880410096 0x298c27d40318b42 0x1e642c080c30f8e 0x114309814d0cd6))) (q (q (w 0x12243dc83af0f5a 0x145440f84d105ba 0x1b14378845b017e 0xf5c00387650ed6) (w 0x2fc40f83610216 0x1dac3b2845b010e 0x1c0128737000e 0x30c2ab813a8097)) (q (w 0x104c382877d005a 0x1cea027cad7004e 0x12c02787410ffa 0x1c01880710062) (w 0x39c15940318b42 0x184c31d81bb059a 0x662025c5f70bfe 0x176c387404f82b6)))) (q (q (q (w 0x9401880a3144a 0x16bc55f85a880ab 0x1c62b08019000e 0x1c43e181cd1449) (w 0xe0c00e8011001e 0x15401287b90062 0xd82038c0310f3a 0xc5c2d4800715ae)) (q (w 0x1560388055003a 0x1541d88b870a15 0xc401280710bc6 0x10c019802a80ab) (w 0xb406181890182 0xa1c55b890f04e2 0x104c00c802300d6 0x16bc006800f04a2))) (q (q (w 0x6627a8695116a 0xcd401a83410ea9 0xd9c24d84410c9a 0x9c40c480c101fe) (w 0xbcc128897702d6 0x1bc43a38737050e 0x18fc08b402b873a 0xbcc17d878f0c46)) (q (w 0xd438382d28067 0x1c3a688eb0e8a 0x11ac1d983750042 0xa451340718506) (w 0x25dc021818909b2 0xa6143802d0066 0x1c401482f31199 0xac01384f1050e))))))) (q (q (q (q (q (q (w 0x6408c8691029a 0x841d98375003a 0xc4012828308d6 0xa622d800700aa) (w 0xd401782f5131d 0x1cf439988eb0e6a 0x1a440a6802b0052 0xecc1ba80190232)) (q (w 0x1c00e846b0042 0xc4012828300aa 0x94018895d0b42 0x256416581408033) (w 0x1dac09687470e6e 0x8656b8750803b 0x30431c803713a9 0x9c40c481870f1e))) (q (q (w 0xbcc48788cd156e 0x9c01680c304a2 0x43a012c413021e 0x740108025050e) (w 0x15401884f108b6 0x662d080070032 0x10200ec86d0859 0x167400380550032)) (q (w 0xb406187a2800f 0xa045578a1d1306 0x3c34340198826 0x6fa010c011001a) (w 0x4439240258c9e 0x136c04a84dc804f 0x1c38487430f1a 0xa6249820f0926)))) (q (q (q (w 0x1e1439e8b9511ed 0xa624980070052 0x1c014820f0f11 0x1c2f940298926) (w 0xfa014c02910de 0x21dc2e785810426 0x296c1ec8b2509ee 0x2d8436b845b1482)) (q (w 0x1e2c3c1877d0a86 0x225a014c029000e 0xbcc1d4402b92f2 0x33a017c7430ea6) (w 0x12422784390136 0x5143a180bb050a 0x16cc05180288063 0x1dda014c0310be6))) (q (q (w 0x2741324031882a 0x12ea019c295049e 0x24d201ac4b7000e 0xeac28140378a36) (w 0x1060998034807f 0x10e1b283690f21 0xafa02ac0490eed 0x24a2038ca830d5e)) (q (w 0x14543b740878826 0x1b543c540918eea 0x2764b58740812b 0x2d64e8823d1781) (w 0x3065f28007010d 0xaa061c9690f15 0x1ce2015c7770836 0x127424a8743000e))))) (q (q (q (q (w 0x1bd400387088193 0x33e2d08738819b 0x163429d804f036d 0x2e403380650736) (w 0x114c01d89130542 0x106c07d8462809f 0x47c3c78639003e 0x1ac01189c1098e)) (q (w 0x125c006800f0022 0x192449987d90436 0x2244bf40e194f6 0x18fc1b6859b0742) (w 0x69c10d81270f1e 0x11dc3f087d9003e 0x1ac011893301c2 0x13c4006800f0022))) (q (q (w 0x106c53d84970552 0x6c2cd401f8c92 0x16744068a7a8037 0x6a011c59f0d2a) (w 0x6e00386490836 0x6a035c2911061 0x6e008800f001a 0x38600d87e314f5)) (q (w 0x25c0eb803508d9 0x1524013852f0f86 0x196c2a980210a7e 0xbc400d8a7b05f2) (w 0x44006800f01c2 0x196c2a98021003e 0x38400d8a7b05f2 0x36008800d001e)))) (q (q (q (w 0x3400d85cd14f5 0x3600d8a7b093a 0x10d421c83d30821 0x462bb8328801f) (w 0x2c13081071315 0x6ba00dc1690002 0x42c0b1401f809a 0x9e23e881c8043)) (q (w 0x32026c3c90a05 0x17e02f806300c2 0x10545b44061815a 0x1ddc23a84250eee) (w 0x19c1ba824480c7 0x37420480150dbe 0x231422a803b09d2 0x12403189130bde))) (q (q (w 0x10940608979084a 0x5605e84250092 0x1c7c0158029005d 0x16c42f7859f0e86) (w 0x543b6844f09d2 0x19c19b84348053 0x2f4014803b0172 0x167c22785b10bde)) (q (w 0x5627480150eda 0x1dda014c8d50eed 0xc3c56a402f88ea 0x7e273801e8077) (w 0x18e2fd83450f59 0x19e2a58b490af5 0xcc134810b1535 0x29414a800b099e)))))) (q (q (q (q (q (w 0x200c2cc80208067 0xa5428f80330862 0x15940064021814a 0xfdc01a40338ac6) (w 0x5435f876c812f 0x1cec551876e815b 0x25e42cf85d50aa6 0x2f65f880b98b3a)) (q (w 0x1d4a018c0310ed9 0x26402f40dd8496 0x1a5c00b81768133 0x10f42d684530072) (w 0x2b201cc439089e 0x25e405c8acb005e 0xe40248087016a 0x167c29b85c311fe))) (q (q (w 0x14ac2f7803d0b3a 0x2e400a402f907e 0x2d401c8049005e 0x14dc295859f0b3a) (w 0x17bc2e188ff007a 0x2e45fb402f907e 0x167c2ce80b50092 0x10e422780bc8073)) (q (w 0x167c05a803902fa 0x23fc01e852b0b3a 0xbc41f85ef0b86 0xe617c8748805f) (w 0x2b62f7817d0091 0x1ce205cc41b0eed 0x2edc39c40bd8836 0x2b420d87570e4e)))) (q (q (q (w 0x167c01784e309ca 0x167c43289090b36 0x15ac2b6800c805f 0x12ec42b81d8815b) (w 0x3d43dc89650972 0x293c21a40e1800e 0x2c44a0868e81d3 0x2c400980e08163)) (q (w 0x3a42298a4f087a 0x1d43c24013805e 0x4e009802f000e 0x1c3bf802f09ad) (w 0x169c21c40138026 0x1d6009890517f2 0x10d400985a71209 0x132a009c04900ea))) (q (q (w 0x16743c240758286 0x92413e88b88163 0x40c08584c681c3 0x3ae20987e081d3) (w 0x3de27f88870585 0x2de2076c0ed00bd 0x1fe207dc5cd0dba 0x1fc02f40ff88ea)) (q (w 0x3d607a805e80ff 0x22fa02fc0ab00bd 0x5a403140ab800e 0x10a2031c4d309a2) (w 0x5143f841038b32 0x45e2a88b1a821f 0x2a02093c9c916b5 0x165a081c1690206))))) (q (q (q (q (w 0x167c184412b8b3e 0x2a72096c59d0ea6 0x4be438842d1386 0x166c3f2825b0b71) (w 0x4e62558b148267 0x180209dc4af1605 0x2ae20a0c5150a4e 0x47404486130556)) (q (w 0x131c506859b08c6 0x7bc20d844901d2 0x24424a84790b76 0x1742048c525000e) (w 0x86426d40e98d82 0x25240a0411d89c2 0x2ad429289e7162e 0x50404880948283))) (q (q (w 0x203404e40918b66 0x22442ce80950b3e 0x5060488794813b 0x1d8a0a3c44f00f9) (w 0x1fca052c715014a 0x43d341498a9a 0x3cc3dd415b8152 0x11c41f8800c82bb)) (q (w 0x5760ae81db08da 0x1520b1c34709a9 0x2e54058405588fa 0x2c42ce878c8163) (w 0x109402a85b68163 0x1563bf87850a22 0x1ea0b2c0b116d5 0x1e2c0b280150b3e)))) (q (q (q (w 0x167c605405580aa 0x59600980b900f7 0x1d820b3c5110bf9 0x1db40588167028e) (w 0x1540b2878b0a22 0xa202ac77f0f0a 0x14c437340b18092 0x25e405c86a2828f)) (q (w 0x124018807a8173 0x1cc407089ce8063 0x1ee35a8031089e 0x30e06185bb0f15) (w 0x121c2158a730345 0x13ec2a381be81c3 0x17fc19780da82cb 0x36e30d86170c9e))) (q (q (w 0x124c22888050ec1 0x21bc21a84711426 0x11ec0a18777087a 0x1db4583824f01b6) (w 0x20e40b8816901c2 0xedc1e9829109a6 0x80c1628a1b0f52 0x16fc2e1877f0a1a)) (q (w 0x1e1438486db0146 0x15a070c2a90f12 0x196427d84f707c6 0x494161830d0372) (w 0x434178823301c6 0xaa40a183250652 0x9427d410d8a1e 0xd141dc85470c0a)))))))) (q (q (q (q (q (q (q (w 0x96c08680db1466 0xaa4124824f04ba 0x960b481710a1e 0x43651983b902c9) (w 0xd3c19482331059 0x36c16c89b70286 0x193c32b8663021a 0x5c445b8605000a)) (q (w 0xcc428784d302d2 0x36e14888390b36 0x166c06d80850fcd 0xa4415487090db6) (w 0xa4441c84d3004a 0x1e1428787090db6 0x962f980e10f12 0x17cc01280a30efd))) (q (q (w 0x36e0ab84d0804b 0x1b6c0d1898509a1 0x1e244dc882b0e12 0xb1c13180a10ea6) (w 0xcfc45940e18ea6 0x26c21e8b31021b 0xb1c070876d04c6 0x17cc3c4829101ba)) (q (w 0x3fa012c0250ea6 0x940f040e18932 0x286401a846a804b 0x55e1ab8b0681ff) (w 0x261a0b2c3310b35 0x59e22d80cd093a 0x59e0b3897d0de9 0x1e54048850d0531)))) (q (q (q (w 0x167c379874282d7 0x5b60b584530e3e 0x98c2cf827b0e85 0x1240b684390136) (w 0x5ac00382d10496 0xb442d980c282db 0x30e2ce816d02d6 0x56a0b5c2d10fad)) (q (w 0x18bc14882631052 0x186c30b86530c9e 0x21041e384850f5a 0x252455985bb140a) (w 0x92c0b58773147a 0x1c061816705a2 0x1c4be877282b7 0x5b6532889c82d7))) (q (q (w 0x59c3188a050c0d 0xb442dd8ab3078e 0x11b44b2803482e7 0x117c07387730232) (w 0x38e303863d01c6 0x38c15889e7060d 0xa543698789140a 0x109c04281730152)) (q (w 0x56c06181671206 0x42455983c711f6 0x92c16882670b76 0x14c092816c8187) (w 0x21040e0808f01ce 0x193c303863d0496 0x16ec1e381670c36 0x30c55981ed05a2))))) (q (q (q (q (w 0x37c0a8845f00a7 0xb442dd80c3113a 0x40a88304811f 0x18f42cd808f00a6) (w 0x16ec0f683c70c0e 0xb4412587d71566 0x652680c302ce 0xd8c35b88490429)) (q (w 0x2ec13f8b1f0c42 0x1c24227876106d6 0x1d82029c71f0e86 0xac3a1408f8162) (w 0x115438f859f0092 0x167c05c402b811e 0x114c2cf8052811f 0x26c004402b8056))) (q (q (w 0x167c3a1802b0872 0x3cc42b82c28013 0x1f3c02f802303aa 0x2f8c3d980b315ee) (w 0xac21c80090e3e 0x14412182048013 0x2f8c02f82eb0f66 0x20cc3a14023805e)) (q (w 0x8c38f81450b3e 0x1d4c4d383ad0766 0x1ec01584390012 0x13c46e87608013) (w 0x1ec27289790b3e 0x2404780090eee 0x10d419f86c88013 0xbc3c580090efe)))) (q (q (q (w 0x9c3c540098056 0x1243bb802f0eda 0xac03e40098012 0x1e143c5851b0062) (w 0x51c07a40238012 0x269c35d80ef0f92 0x10d4521846b08e2 0x8c00a87610052)) (q (w 0x2402a802b00f6 0x3bc0ae40098062 0x125424e80cc802b 0x15042bd4023930e) (w 0xae07680988053 0x1d9a018c2530981 0x20443a3404f90d2 0x12341d0846080a7))) (q (q (w 0x289c253847d06da 0x174c09c86090cd6 0x28044f384a71102 0x1cdc39c80870046) (w 0x167c2ce80090092 0x167449e80088093 0x3241ce846080ab 0x167c39c8479017a)) (q (w 0x1ec45e850280f7 0x5042b1873908f2 0x1ee2cf80550e7a 0xc7c22780170d2d) (w 0x1044077800f087a 0xec4296847108d6 0x1ec57e81ab03ee 0x15439e81410ac6)))))) (q (q (q (q (q (w 0x3da007c59f0092 0x3fc559812d01de 0x24064850d0f66 0x15439e81410b3a) (w 0xaa00bc00f0b3e 0x5fc0ea804100c2 0xac14c812c8057 0x1414007859d0012)) (q (w 0x50400b85030766 0x167c02480550e7a 0x1440e686c6801f 0x141428183ad001e) (w 0x5042ce80090192 0x219a007c0170b3e 0x1674004800f0a7e 0x5e23c881c801f))) (q (q (w 0x3e2cf800f0e72 0x142015c8e90e71 0xac00983ad0246 0xbc39e859d0012) (w 0x1262cf800f0e82 0xbc00985310155 0x167400480490056 0x3c3a0802f0e7a)) (q (w 0xb9c00a40138b3e 0x1ce4474873c802b 0x1d040178013002a 0x1674004859f001e) (w 0xbc39e85490256 0x242cf800f0e82 0x1674004880d0b3a 0x4e50083dc801f)))) (q (q (q (w 0x1eb200ac0230c25 0x8c30b402b8046 0x1160118044805f 0x181a024c0230c35) (w 0x8c02b40558046 0x8c30c40579402 0x280430f40619402 0x8c311407b8046)) (q (w 0x8c3c7407d9402 0x28042fb40879402 0x2ae50085fe811f 0x180a058ca010bf5) (w 0x280400240b39402 0x280401189c4800b 0x2ee01189a88173 0x275a05eca011349))) (q (q (w 0x8c1b340c39402 0x36601180d8819b 0x37e50080230345 0x272a039ca0100e5) (w 0x2682071c0231402 0x8c4bf40ed9402 0x28043cf40f79402 0x8c4b940ff8046)) (q (w 0x8c50088308247 0x8c5008af2824b 0x280401182fe8257 0x8c50083928283) (w 0x8c50085f8828f 0x2804011888482b7 0x59e500827482bb 0x1e620b6c0230d05))))) (q (q (q (q (w 0x8c03741739402 0x2804011801880df 0x8c500801c8033 0x8c500805a803b) (w 0x8c500804a80b7 0x28040118a9a8097 0x8c500806a82eb 0x2804011804280d7)) (q (w 0x6e011801a8087 0x8650080230041 0x49e0118a01024d 0x18e0118a0100c5) (w 0x52650080230291 0x4be0118a01025d 0x8e0118a0101b5 0x52018ca010061))) (q (q (w 0x2cc31e40db811e 0x5e6410875682ef 0xba0bec0cd09b5 0x119c23280ed08f6) (w 0x1254003877282ff 0x31c04c418197ce 0x61633280148307 0x61e249846f12f1)) (q (w 0x62603e87d50315 0xd20c5c7cb0ed1 0x1f201ac06900ca 0x12432b40658c66) (w 0x1354002880080d3 0xeea002c24d049e 0x1ec59540f981f2 0x174c043418d8c52)))) (q (q (q (w 0x44c0a541918272 0x20c07e80e48227 0x3f6055866881cb 0x52e4fa89db09a5) (w 0x28820c9c0570cad 0x23c44b0802f0102 0xa1c124826315ba 0xc8c08f8328832b)) (q (w 0x5262bb8149023f 0x14ac28282b50b81 0xc5c18a800d0ace 0x27dc0b5874e8333) (w 0x5e00b874082d7 0x476270811d0311 0x25e20d1c05715d5 0x5e2098c4930262))) (q (q (w 0x8ec00f865102e6 0x67457782310e4e 0xc8c0b0817b029e 0x15cc415891115ba) (w 0x1ce41798251050e 0x7e0078773058e 0x7c36e85a10eed 0x1104481401f8e92)) (q (w 0xa442d087390df6 0x53e3a4800f0ee6 0x404039808313f1 0x12bc19183250d86) (w 0xb1c13187770072 0x1dcc14887490496 0xaa400f814f001e 0xff404f401f8ee2))))))) (q (q (q (q (q (q (w 0x39c31e805500c2 0x46c041820909da 0x20ac15786c302a2 0x40400f832315ba) (w 0xa44192824b04c6 0x7e163800f0ee6 0xe417980cf0eed 0x49a00fc2a9003e)) (q (w 0xf44026403993ce 0x1860c2839e809b 0x136a039c1a10861 0xc2c55540438086) (w 0x27e12480ce8107 0xe0401080bb15f5 0x5bc0b881690046 0xd2c20387cd09a2))) (q (q (w 0xe7c31f80d88043 0x21ac26e82170666 0x154c2e789b309fa 0x8e3bb84a10ede) (w 0x166c067c24f0155 0x36a06cc173027e 0x13841308af103da 0x28c41b58599083e)) (q (w 0xddc148849302f2 0x362073c00f0ee6 0x543358169099e 0x1e40f6802f008a) (w 0xb6c2dc85a10e72 0x1f1440e84890916 0x28d445640798eee 0x19dc0a4849100b6)))) (q (q (q (w 0x11620380450056 0x1dc2a6854b0345 0x8dc0f681e9023e 0x1dc4203804513ea) (w 0x1d243bb80a30bd6 0xa443b78775003e 0x17a2022c00f0ee6 0x15842f5819901ce)) (q (w 0x1ddc02280210ee2 0x1dbc3ba801f0e92 0x103a010c00f0ee6 0x17a42c9835b009a) (w 0x10a022c5610bd6 0x424131824d049e 0x201400884cd0252 0x8340228771080e))) (q (q (w 0x50c17883290462 0xa441bb850d15b2 0x28ea008c00f0ee6 0x440108403078a) (w 0x463b787750eee 0xb1428685c70ee9 0x166a008c0110043 0x31c0524043817a)) (q (w 0xf2c04c800d160e 0x140c15c83a70756 0x98c04d81f10d5a 0x1434148885b013e) (w 0x8442682e71436 0x1dcc00f87490ede 0x10a022c775001e 0x7b44db801502d2))))) (q (q (q (q (w 0x10c0ab87628087 0x286c1db829104c2 0x1dcc00f87490eea 0x1fd40be4043801e) (w 0x464021824d049e 0x2134022853f015a 0x1dcc148876f0eea 0x26c2021c021001e)) (q (w 0x21c05c82630102 0xf5c12488a90aea 0x1ce41198577027a 0xc8c19289f50c92) (w 0xc5c189896115b2 0x8402182f1062a 0x1dcc00f87490522 0x1f043f64021801e))) (q (q (w 0x10e4398a1b05ce 0x843b885610bd6 0x1ddc28680110eae 0x1e43ba801f0e92) (w 0x14ac02140118ede 0x292010c5610bd6 0x98c583809b0306 0xa442d087390492)) (q (w 0xf2c006800f0ee6 0x74c15c83a70756 0x216c16286ad0a06 0x1a9c3bb801f0e92) (w 0x7c3a482e71436 0x13440b2834e8087 0x197c0d18249136e 0x10040ae808715b2)))) (q (q (q (w 0x17f42bd857d0232 0xedc021853f015a 0x4414882471436 0x1dd43b780210ee2) (w 0x1dcc00f874900f2 0x2c1a021c777001e 0x3c3b982911196 0x1d8c0508146808b)) (q (w 0xa4413180f9008a 0x11604f800f0ee6 0x21c00a849f01e1 0x5a42688063011e) (w 0x59420f804d89a6 0x134c033825b0b36 0x11416b82d909a2 0x1dc400882470086))) (q (q (w 0x1e43ba876f0042 0x10e3bb801f0e92 0x132022c08b0b35 0x2b7402284d102ca) (w 0x1ce41eb82490aea 0xc5c1898ad90c92 0x91c02182f1062a 0x1dbc00880210ee2)) (q (w 0x7c3a482910eee 0x1e43ba800f0ee6 0xe7c0aa80fc8023 0x13dc3de87ab0666) (w 0xa420284010da2 0xb6403040218a82 0x21413186d100da 0x8420284010006)))))) (q (q (q (q (q (w 0x1dc42cd85410052 0x7c3a4829113ee 0x8604f800f0ee6 0xa600f89f70e91) (w 0x84014850f0ee1 0x1e43ba87770022 0x1242010c49d0023 0xa60f984c500ea)) (q (w 0x10ec43182110045 0x7c2e4876f1102 0x2ad44f380870c5a 0x136a011c011162e) (w 0x172c26a80b1065a 0x2abc0a58171049e 0xf140b640438522 0x2abc51784d5008b))) (q (q (w 0x9340058169163a 0x38c062404d8522 0x22c426c804d0312 0x16cc010880b0b9a) (w 0x2ad44f3807d0c66 0x3c3b98011162e 0x1bba010c02309e2 0x1384026c0cd049e)) (q (w 0x440108b17156a 0x56455781c280b7 0x8402d824d02d2 0x21c316802309e2) (w 0x4458b89e7156a 0x3c3b98291003e 0x7c40e8774803f 0x4ac3fd807a8043)))) (q (q (q (w 0x281458b8301002a 0x442458489024a 0x1dcc148801f0eea 0x29ba008c021001e) (w 0x27bc02b401f8056 0x50c34083030602 0x860b6852915b2 0x642011c291155d)) (q (w 0x125c02dc5cd0ab6 0x5140a180a880c3 0x1d4c163883704c6 0x2c4059863100c2) (w 0x3b421084230caa 0x5a40b7859b082a 0x1e22030c57302e2 0x4b43a740098012))) (q (q (w 0x19e1fc800c80c7 0x1b60bf847708c9 0x111a03ac0070021 0x24449a40779672) (w 0x166c124801680f3 0x44141841b0b42 0x174c03d4007800e 0x2b5c3b44017962e)) (q (w 0x13ba03dc00f0f0e 0x3c3b44081801e 0x22e0078458810b 0x1e02048c00f0f0d) (w 0x3c39f409f801e 0x2a6007877a814b 0x2e0a056c00f0be5 0x3c22640b3801e))))) (q (q (q (q (w 0x96007802481b3 0x2d9a071c00f0301 0x3c0c540e7801e 0x3e007816a81e3) (w 0x19207cc5a101cd 0x136c062855b0aba 0x11ac008406586d6 0x406148800881fb)) (q (w 0x59a00ec01d04c5 0x92c02541198a92 0x46e1d680108097 0x4208fc3b30021) (w 0x3cc00841258762 0x3be077801081e7 0x4207ac0f50021 0x11c4008412788da))) (q (q (w 0x4b622d84b48023 0x6200dc24d0035 0x127408c40198492 0x3a625780e88233) (w 0x3209ec8e100e9 0x242409e40c7818e 0x2a4287809e827b 0x4fc007809c827f)) (q (w 0x76401a8126801f 0x2444180a8813b 0x4fe22887ea8153 0x2a20a4c98d00c5) (w 0x1fa4043400f801e 0x3d4093414f962e 0x1c6038809882a3 0x3f20aac0ef0021)))) (q (q (q (w 0x3bc09341578236 0x57649a807482b3 0x140a0b0c037013d 0x218407a4165823e) (w 0x17120b3c0ef02ca 0x80c07e81270f82 0x19d20b5c5bf0b86 0x8202ac49100aa)) (q (w 0x1d642e480ad0ae6 0x4a60948b008043 0x25604a87950f15 0x24ca0b9c0ad0b85) (w 0x1ec42e34179972a 0x5fe24e8baa82fb 0x49a0b9c17d02e5 0x14220bec0111246))) (q (q (w 0x290c00841819486 0x60e08a8111087a 0x5ac2498bc916f9 0x940bc80ad0146) (w 0x920b5c0ad0146 0x1b74031417981f6 0x290c0c38178830b 0x14c408a8111087a)) (q (w 0x2b446185c30b7e 0x2bc045411182d6 0x3bc0be843d086a 0x284c0be8434822b) (w 0x17b4064416b8116 0x61e037844882f3 0x1664124824f0606 0x17342e9855904c6))))))))) (q (q (q (q (q (q (q (w 0x5e40c4c21d0ba2 0x5e6065809b0522 0x1a920c5c5cb09b9 0x62c2e68b1700ca) (w 0x1f8c178827702f6 0x34c06b817904d6 0x1960b580cb086a 0x61a069c2910311)) (q (w 0x98c2cc824f0276 0x9ac0bcc2910ba6 0xd400683d701a6 0x5f407e80f30926) (w 0x5ac06580651486 0x4540b982c50136 0x34e0c7815e80cb 0x2060cb80810b21))) (q (q (w 0xc7404088cf01a5 0x3d42498035012e 0x3f415b82b901e6 0x290c0be86e7079e) (w 0x286c032843d067e 0x44408a87b102e6 0x13cc2cc80f6806b 0x13440b8802104c6)) (q (w 0x16403f89e709aa 0x286c17383b706aa 0x10d419f82bf058a 0xaa42d9808b1426) (w 0x172c10d8111007a 0xd43ec82f11266 0x5e2010c09b0522 0xb140c4826b13ce)))) (q (q (q (w 0x8406580af02e6 0x1f6449985cb0136 0x2382010c291006a 0xb140c4803d84ba) (w 0x1354268850d0b8e 0xa443ec89330b96 0x5e401e84d480cb 0x4342e382c513ce)) (q (w 0xcfc065806504d6 0x8421c843d0116 0xd449987d90b96 0x1f4c24f811c8043) (w 0x1664124882106d6 0xd60058263113e 0x28c451789f301b5 0x32c07e801b0926))) (q (q (w 0x10e421e808b1486 0x286c1db80350136 0x109408a8173058a 0x1dfc14887610876) (w 0x28bc01a403d8042 0x2a04055802f05b2 0x106c4708a310112 0xf424a899911a2)) (q (w 0x843bf87610876 0xca010c0a90522 0x44019c16701e6 0xdc403340358236) (w 0x290c1e787a103a6 0x2dc5348435026e 0x17c04581131426 0xfe4063403d90b6))))) (q (q (q (q (w 0x74c15c83710132 0x22c52183cf0f42 0xfc01e8439087a 0x24cc178853f10b6) (w 0x1d8201ec0350fb2 0xd4096803d11aa 0x14ac2e38a1b05ce 0x5fc010c1110042)) (q (w 0x18c1488268807b 0x160c0db8a390e0e 0x22c06a80d70d5a 0x60421e84350136) (w 0xba448581f503fe 0x14ac2e382c50306 0xfe01081111622 0x145c2498a2f0095))) (q (q (w 0x20ac26880fd02d2 0x285419f8a43083e 0xbdc583859b04c6 0x3743a9877f058e) (w 0xfc01e80090202 0x21fc130403f8042 0x2fbc2e5819f00c2 0x8414889330fb2)) (q (w 0x44401e852b007e 0x23ea01ec0210292 0x3743a982c700c2 0x8401f803d0202) (w 0x285c02a40218222 0x11dc58c403d898e 0x286c1ab8130807f 0x124c09380ef02e6)))) (q (q (q (w 0x171c01a8a1a8097 0x15605180ad0a56 0x1960b980ef057d 0x10f450980590139) (w 0x286c1738357027e 0x5ca02ac05500ca 0x4fc21c8a1b015e 0xb5c01e405988a2)) (q (w 0x12c443805480cb 0x2a0402640678042 0x86c20d89430252 0x3da03fc7d91266) (w 0x19a001c0030666 0x1944b0406780fe 0x51402a82f1102e 0x16cc02580590e3e))) (q (q (w 0x54a025c009084a 0x1c7c3378145007e 0x166c12780590162 0x942b983771502) (w 0x69c24a84a506da 0x19c010804b0836 0x51450b8028807f 0x5c388866d0ce6)) (q (w 0x53402f40178dba 0x18cc0628439009a 0x5c03e80cb08a2 0xddc212830313ce) (w 0x17342a485d10ba6 0x9ac07d852b02ca 0x16cc2e686c70a7e 0xfc24e802102fe)))))) (q (q (q (q (q (w 0x126c0c9401780fe 0xb3c01e883705ea 0x114438f814513a6 0xb1c21285b30872) (w 0x2e040cd80611236 0x8c41580250ae6 0xb1c131809b0012 0x5c06e81010ea6)) (q (w 0x1d200bc021007e 0x204a010c017092a 0x2ed2014c14308f6 0x168403a841b114a) (w 0x1201ec0170042 0x23c23b801502e2 0xdb42cd824f0026 0xddc15484251502))) (q (q (w 0xa403a841b088e 0x5c03a8021007a 0x5c2d08017027a 0x4e12680ce800b) (w 0x3ac08b807d0b36 0x5e11c83430826 0x8619381e70649 0xa620a847f108d)) (q (w 0x1ca01ec43b0029 0x4a01fc24f02ea 0x8c021811d0006 0xe03e80871502) (w 0x92c1638a671055 0x1402787648087 0x30c427404b804a 0x153c08180870172)))) (q (q (q (w 0x1364228117162e 0x462027c8830ef1 0x13c025849d12a6 0x52c05c404b804a) (w 0x128c2e5810315b2 0x1d32027c55d0ab6 0x2b402786dd0146 0x144ff804b0522)) (q (w 0xa444ff804d004a 0x944338005004a 0x13e068884e809b 0x13404f85490049) (w 0x12c05688fc80ab 0x18c0ab81591436 0x94249849711b6 0x173402680550096))) (q (q (w 0xf2025c055004a 0x514037403d9086 0x166c0c680890996 0xb44518983162e) (w 0x174c135869d0826 0x15cc1ed831d1102 0xb624e80050096 0x13621780e514d5)) (q (w 0x2f401fc03f0b35 0xf421d810300ab 0x1dfc148804f007b 0x2a4002802d0eda) (w 0x1665518736805b 0x18e4026c4150099 0x11d424b805b0272 0x14e029873680bf))))) (q (q (q (q (w 0xc62cc8ae50061 0xc42cd81231075 0x53c0a5807d0176 0x20c2e884a10946) (w 0x542018c733050e 0x14fc249816500ba 0x17629585cf0ba2 0x166c0b881630025)) (q (w 0x13c08180c30172 0x4e4f3807d010e 0x2c5c19d805d0602 0xb402580050522) (w 0xc43168042809f 0x2c5c3f4855d010e 0x13c05a80530b2e 0xc601684f1000a))) (q (q (w 0xa1c1248ae10031 0x10e0b684d28033 0xc43b680190e85 0x4940aa4019800a) (w 0xc440e6800d00a2 0xec50d82bf0582 0xc62958033006a 0xc0c3a382910025)) (q (w 0x143f182f90602 0x12c01680190062 0x5b40608982806b 0xb1c13180a1028e) (w 0xa4406e8023136e 0x16cc01a876d0ea6 0xc42788573000a 0x66025802d0032)))) (q (q (q (w 0x2406c85d101c6 0xc40c240358032 0x24025802d006a 0x6600c80e30032) (w 0x10a018c0ff00b1 0x10b406f82d7069a 0x92405380a1003a 0x1d0c20a899108ea)) (q (w 0x13c42b980310eda 0xb400285b301ce 0x18a00ec0190096 0x8d44a5402d90ea) (w 0x93c0d282d70006 0x16c2cd86270056 0x174c3ec826b0952 0x21d402f8139092e))) (q (q (w 0x642001c47708f6 0x1b4015801b021e 0x166422f845d0046 0x125c23d84770006) (w 0x166a001c87500be 0x14d200dc463011a 0x18e4313801b0b32 0x131c0c881430642)) (q (w 0x17c00189c11136 0x125c3ec813910ea 0xe00e80190522 0xd1c54081770099) (w 0x20ac24a8415085a 0x264405080e102b6 0x1db420a8475085a 0xe00c80050006))))))) (q (q (q (q (q (w 0x2401682a900bd 0x1400c8003010a 0x1cda00cc5a10007 0x254c01e401b914a) (w 0xa44124873b0192 0x1724060801b0b36 0x4ba00dc003000a 0x92439e8475108a)) (q (w 0x1cda00eca810b36 0x105400e402d91c6 0x6c0038075005a 0x6600c8003000a) (w 0x6e0148a81007d 0x1684052824901e1 0xc00280750032 0x16452873c8007))) (q (q (w 0xc3b582db017d 0x123402a80148033 0x560818a05091e 0x7607787b30065) (w 0xa62cd82490351 0x1e2c55a8b170025 0xa2009c0150006 0x1d4003841500f2)) (q (w 0x21a009c0030026 0x1ac180812b0ff6 0x27244a4802b162e 0x64003876d140a) (w 0xa4400180130ed6 0x1e2a009c00300f6 0xc3cd8783002e 0x27244f38140802b)))) (q (q (q (w 0x543cb8a050f0a 0x211400d40158522 0xc03a84150f06 0x4c00a8075004e) (w 0x1dac3cb8766802b 0x560018013002a 0x24404288e700e9 0x54059809f0006)) (q (w 0x42c13440138026 0xc01440158212 0x41c02240178836 0x8c13084d309aa) (w 0x2e12681690016 0xb7c32b81050b75 0x279c55a803900ae 0x2a3c03480208033))) (q (q (w 0x281400c81210606 0x4ca00ccab51392 0x332002c0050a36 0xc3c580770276) (w 0x6e2cd8a81049e 0x16ec00c816f0029 0x3a400f401585c6 0xe409084a30996)) (q (w 0x15cc50289c9002a 0x2c058401593ce 0x6c441841d083e 0x15cc00a8b17010e) (w 0x652005cab513ce 0x74c3a182c305e2 0x43a982db0076 0x1c200ac0030f16))))) (q (q (q (w 0x3402081351806 0x49c08f8125002a 0x1d4c23c801d0022 0x25244e4881d012a) (w 0x1094005878b0002 0x92005c0030026 0x2e001800b0126 0x1d40038079002d)) (q (w 0x5a4564400d8016 0x1439e859901da 0xbc024864f0b42 0x281400089c9006e) (w 0x1e42788075008e 0x6006800b00ea 0x2c03a841b0051 0x242000c0030002))) (q (q (w 0x38c21940038006 0x4002c0030012 0x3c0ae80028013 0x5840008009000e) (w 0x400480750006 0xe00282910003 0x180f90001 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1269 26)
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
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268193 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1102 70),(R u48 Z2019 48),Z3322⟩,⟨(R u1 Z370 1),(R u26 Z1379 26),Z2339,Z3816⟩,⟨(R u6 Z644 6),(R u32 Z1543 32),Z2742,Z4009⟩,⟨(R u51 Z905 51),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4162⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1144 71),(R u57 Z2081 57),Z3384⟩,⟨(R u26 Z431 26),Z1421,(R u48 Z2390 48),Z3918⟩,⟨(R u7 Z695 7),(R u32 Z1590 32),Z2767,Z4033⟩,⟨Z963,(R Z1875 u5 5),(R u123 (R u121 Z3038 121) 123),Z963⟩⟩,⟨⟨(R u6 Z262 6),Z1196,(R u43 Z2183 43),Z3500⟩,⟨(R u43 Z490 43),(R (R Z1479 u89 89) u125 125),(R u48 Z2444 48),Z3955⟩,⟨(R u48 Z752 48),(R u50 Z1696 50),(R u51 Z2807 51),Z4075⟩,⟨(R Z1027 u5 5),(R u6 Z1921 6),(R (R Z3206 u122 122) u125 125),(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3635⟩,⟨Z579,(R u26 Z1499 26),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3981⟩,⟨Z845,Z1746,Z2834,Z4112⟩,⟨(R u6 Z1063 6),(R u7 Z1971 7),(R u123 Z3254 123),(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1113 7),Z2034,Z3328⟩,⟨(R u1 Z382 1),Z1384,(R u48 Z2343 48),Z3825⟩,⟨(R u6 Z651 6),Z1550,(R (R Z2751 u113 113) u125 125),Z4013⟩,⟨(R u51 Z916 51),Z1838,Z2902,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1153 71),Z2126,Z3390⟩,⟨(R Z443 u2 2),Z1428,Z2396,Z3934⟩,⟨(R u7 Z706 7),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2777,Z4043⟩,⟨Z981,Z1883,(R u123 Z3085 123),Z981⟩⟩,⟨⟨(R u70 Z275 70),(R u57 (R u26 Z1220 26) 57),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3519⟩,⟨(R Z526 u107 107),(R u32 Z1483 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3962⟩,⟨(R (R Z790 u96 96) u112 112),(R u50 Z1705 50),(R u51 Z2811 51),Z4081⟩,⟨Z1035,(R u70 Z1935 70),Z3211,Z1035⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R u26 Z1295 26) u58 58) u154 154),Z2317,Z3665⟩,⟨(R Z604 u5 5),(R (R Z1528 u90 90) u96 96),Z2693,Z3987⟩,⟨(R u50 (R u26 Z854 26) 50),(R u51 Z1752 51),Z2841,Z4120⟩,⟨(R u6 Z1073 6),(R u7 Z1978 7),(R Z3261 u125 125),(R u6 Z1073 6)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1122 7),(R Z2061 u112 112),Z3359⟩,⟨(R Z391 u137 137),(R u32 (R u26 Z1388 26) 32),Z2354,Z3897⟩,⟨(R u70 Z667 70),Z1572,Z2755,Z4018⟩,⟨Z929,Z1846,Z2908,Z929⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1163,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3417⟩,⟨(R Z468 u90 90),(R (R Z1451 u61 61) u157 157),Z2422,Z3941⟩,⟨(R u71 Z727 71),(R u1 Z1649 1),Z2787,Z4047⟩,⟨Z1000,Z1892,(R Z3104 u122 122),Z1000⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1229 57),Z2264,Z3545⟩,⟨(R (R Z553 u44 44) u140 140),(R u26 Z1488 26),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3972⟩,⟨(R u1 Z798 1),Z1720,Z2815,Z4088⟩,⟨Z1043,(R u70 Z1947 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1043⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1345 u59 59) u155 155),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3696⟩,⟨Z619,Z1534,Z2700,Z3993⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R Z1796 u107 107) u115 115),(R Z2857 u115 115),Z4136⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),(R (R Z3313 u96 96) u112 112),(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1129 7),(R u57 Z2074 57),Z3376⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 Z1393 32),(R u48 Z2386 48),Z3906⟩,⟨Z686,(R Z1581 u96 96),(R u50 Z2760 50),Z4028⟩,⟨(R Z950 u115 115),Z1850,(R u57 Z2928 57),(R Z950 u115 115)⟩⟩,⟨⟨(R Z164 u2 2),(R u32 Z1181 32),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3443⟩,⟨(R u43 Z481 43),Z1462,(R (R Z2431 u107 107) u112 112),Z3946⟩,⟨Z739,(R u65 Z1673 65),(R Z2800 u114 114),Z4068⟩,⟨Z1004,(R u6 Z1912 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z1004⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1235 57),(R (R Z2274 u107 107) u112 112),Z3611⟩,⟨Z574,(R u32 (R u26 Z1493 26) 32),(R u51 Z2613 51),Z3976⟩,⟨(R (R Z814 u49 49) u145 145),(R Z1742 u114 114),Z2820,Z4108⟩,⟨(R Z1053 u69 69),(R u7 Z1962 7),(R u123 Z3243 123),(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1375,(R u48 Z2332 48),Z3756⟩,⟨Z633,(R u32 Z1538 32),(R (R Z2724 u61 61) u181 181),Z4005⟩,⟨(R (R Z897 u90 90) u114 114),Z1800,Z2875,Z4158⟩,⟨(R u70 Z1095 70),Z2005,Z3318,(R u70 Z1095 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1103 70),(R u48 Z2022 48),Z3323⟩,⟨(R u1 Z373 1),(R u32 Z1380 32),(R u48 Z2340 48),Z3817⟩,⟨(R u6 Z647 6),(R u32 Z1544 32),(R (R Z2747 u113 113) u125 125),Z4010⟩,⟨(R u51 Z907 51),Z1828,Z2890,Z4163⟩⟩,⟨⟨Z88,(R u71 Z1146 71),(R u57 Z2083 57),Z3385⟩,⟨(R u26 Z433 26),(R (R Z1423 u90 90) u96 96),(R u48 Z2392 48),Z3922⟩,⟨(R u7 Z697 7),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2768,Z4034⟩,⟨(R (R Z973 u52 52) u148 148),(R Z1876 u5 5),Z3052,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z263 6),Z1202,(R u43 Z2185 43),Z3501⟩,⟨(R u43 Z493 43),(R (R Z1480 u89 89) u125 125),(R u48 Z2450 48),Z3956⟩,⟨(R u48 (R u32 Z755 32) 48),Z1698,Z2808,Z4076⟩,⟨(R Z1028 u5 5),(R u6 Z1923 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z1028 u5 5)⟩⟩,⟨⟨(R u71 Z310 71),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3641⟩,⟨Z580,(R u26 Z1500 26),Z2690,Z3982⟩,⟨(R u26 Z847 26),(R u43 Z1748 43),Z2835,Z4114⟩,⟨(R u6 Z1067 6),(R u7 Z1974 7),(R u123 Z3255 123),(R u6 Z1067 6)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1116 7),Z2043,Z3351⟩,⟨(R u1 Z383 1),Z1385,(R u48 Z2345 48),Z3854⟩,⟨(R u6 Z653 6),Z1552,(R (R Z2752 u113 113) u125 125),Z4014⟩,⟨Z919,Z1839,Z2903,Z4167⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1155 71),Z2135,Z3412⟩,⟨Z451,Z1434,Z2398,Z3936⟩,⟨(R u71 Z721 71),Z1640,Z2781,Z4044⟩,⟨Z984,Z1884,(R u123 Z3086 123),Z984⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u26 Z1223 26) 57),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3521⟩,⟨Z527,(R u32 Z1485 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3969⟩,⟨(R (R Z791 u96 96) u112 112),(R u50 Z1707 50),(R u51 Z2812 51),Z4085⟩,⟨Z1037,(R u70 Z1938 70),Z3231,Z1037⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1322,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3670⟩,⟨Z610,(R (R Z1529 u90 90) u96 96),(R (R Z2694 u114 114) u115 115),Z3988⟩,⟨(R u26 Z856 26),(R u51 (R u43 Z1754 43) 51),Z2846,Z4121⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),Z3292,(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1124 7),(R u57 (R u43 Z2067 43) 57),Z3372⟩,⟨(R u65 Z396 65),(R u26 Z1390 26),Z2382,Z3901⟩,⟨(R u70 Z670 70),Z1573,Z2757,Z4021⟩,⟨Z935,Z1847,Z2909,Z935⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1172 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3425⟩,⟨(R Z472 u90 90),(R (R Z1453 u61 61) u157 157),Z2424,Z3942⟩,⟨(R u71 Z730 71),(R u1 Z1653 1),Z2788,Z4063⟩,⟨Z1001,Z1895,Z3158,Z1001⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1231 57),Z2265,Z3546⟩,⟨Z557,Z1490,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3973⟩,⟨(R u1 Z800 1),Z1721,(R u51 Z2817 51),Z4089⟩,⟨Z1045,(R u70 Z1950 70),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1045⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1346 u59 59) u155 155),(R (R Z2328 u105 105) u125 125),Z3742⟩,⟨Z622,(R u32 Z1535 32),Z2703,Z3994⟩,⟨Z872,(R (R Z1797 u107 107) u115 115),Z2859,Z4137⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),(R (R Z3315 u96 96) u112 112),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1130 7),(R u57 (R u43 Z2076 43) 57),Z3378⟩,⟨Z421,(R u32 Z1394 32),(R u48 (R u43 Z2387 43) 48),Z3910⟩,⟨(R u7 Z688 7),(R Z1584 u96 96),(R u50 Z2764 50),Z4029⟩,⟨Z951,Z1851,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),Z951⟩⟩,⟨⟨Z187,Z1186,(R (R Z2167 u105 105) u122 122),Z3445⟩,⟨(R u43 Z484 43),Z1468,(R (R Z2433 u107 107) u112 112),Z3950⟩,⟨(R u48 Z746 48),(R u65 Z1679 65),(R Z2801 u114 114),Z4072⟩,⟨Z1013,(R u6 Z1915 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z1013⟩⟩,⟨⟨(R u71 Z302 71),(R u26 Z1274 26),Z2276,Z3613⟩,⟨Z575,(R u32 (R u26 Z1494 26) 32),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3977⟩,⟨(R u65 Z821 65),(R Z1743 u114 114),(R u51 Z2823 51),Z4109⟩,⟨(R Z1055 u69 69),(R u7 Z1965 7),(R u123 Z3244 123),(R Z1055 u69 69)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u26 Z1376 26) 32),(R u48 Z2333 48),Z3810⟩,⟨(R u6 Z635 6),(R u32 Z1539 32),(R (R (R Z2725 u49 49) u61 61) u181 181),Z4006⟩,⟨Z898,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4159⟩,⟨(R u70 Z1097 70),Z2011,Z3319,(R u70 Z1097 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1105,(R u48 Z2025 48),Z3325⟩,⟨(R u1 Z377 1),(R u32 Z1381 32),(R u48 Z2341 48),Z3818⟩,⟨(R u6 Z648 6),Z1547,(R (R Z2748 u113 113) u125 125),Z4011⟩,⟨(R u51 Z911 51),Z1836,Z2896,Z4164⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1150 71),Z2117,Z3386⟩,⟨(R u26 Z437 26),(R (R Z1424 u90 90) u96 96),(R u43 Z2393 43),Z3930⟩,⟨(R u7 Z700 7),(R (R (R u32 Z1610 32) u64 64) u160 160),(R u50 Z2770 50),Z4037⟩,⟨(R (R Z975 u52 52) u148 148),Z1880,(R u123 Z3083 123),(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R Z1210 u96 96),(R u43 Z2188 43),Z3505⟩,⟨Z495,Z1481,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3957⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1699 50),Z2809,Z4078⟩,⟨Z1032,(R u6 Z1924 6),(R (R Z3208 u110 110) u125 125),Z1032⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R Z2300 u61 61) u173 173),Z3661⟩,⟨(R Z601 u5 5),Z1516,Z2691,Z3985⟩,⟨(R u50 Z849 50),(R u51 Z1749 51),Z2836,Z4118⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),(R u123 Z3256 123),(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1118 7),Z2049,Z3352⟩,⟨(R u1 Z385 1),(R u32 (R u26 Z1386 26) 32),Z2346,Z3866⟩,⟨(R Z656 u142 142),Z1560,Z2753,Z4015⟩,⟨Z925,Z1840,Z2905,Z925⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1156 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3413⟩,⟨Z454,(R Z1449 u157 157),(R u43 Z2399 43),Z3938⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2782,Z4045⟩,⟨Z998,Z1886,(R u123 Z3088 123),Z998⟩⟩,⟨⟨(R u70 Z278 70),(R u57 (R u26 Z1225 26) 57),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3522⟩,⟨Z529,(R u26 Z1486 26),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3970⟩,⟨Z792,(R u50 Z1710 50),(R u51 Z2813 51),Z4086⟩,⟨Z1039,(R u70 Z1941 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1039⟩⟩,⟨⟨Z315,Z1336,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3689⟩,⟨Z613,(R (R Z1530 u90 90) u96 96),(R (R Z2695 u114 114) u115 115),Z3991⟩,⟨(R u50 Z858 50),(R u51 (R u43 Z1760 43) 51),Z2847,Z4122⟩,⟨(R u6 Z1076 6),(R u71 Z1993 71),Z3295,(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1126 7),(R u57 Z2070 57),Z3373⟩,⟨(R u65 Z399 65),(R u26 Z1391 26),(R u48 (R u43 Z2383 43) 48),Z3902⟩,⟨(R u70 Z676 70),Z1575,(R u50 Z2758 50),Z4023⟩,⟨(R Z947 u115 115),Z1848,Z2910,(R Z947 u115 115)⟩⟩,⟨⟨(R Z162 u2 2),(R u32 Z1174 32),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3427⟩,⟨Z474,Z1456,(R (R Z2429 u107 107) u112 112),Z3944⟩,⟨(R u71 Z732 71),(R (R Z1661 u49 49) u161 161),Z2793,Z4065⟩,⟨Z1002,(R Z1901 u69 69),Z3178,Z1002⟩⟩,⟨⟨(R u7 Z297 7),(R u57 Z1232 57),Z2269,Z3547⟩,⟨Z568,Z1491,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3974⟩,⟨(R u1 Z804 1),Z1724,(R u51 Z2818 51),Z4102⟩,⟨Z1048,(R Z1952 u110 110),(R (R (R Z3237 u59 59) u61 61) u191 191),Z1048⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1365,(R u48 Z2330 48),Z3746⟩,⟨Z625,(R u32 Z1536 32),(R (R (R Z2721 u49 49) u61 61) u181 181),Z3997⟩,⟨(R (R Z895 u90 90) u114 114),(R (R Z1798 u107 107) u115 115),Z2862,Z4138⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R (R Z3316 u96 96) u112 112),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1139 71),(R u57 (R u43 Z2078 43) 57),Z3380⟩,⟨(R u26 Z424 26),Z1395,(R u48 (R u43 Z2388 43) 48),Z3912⟩,⟨(R u7 Z691 7),(R Z1585 u96 96),(R u50 Z2765 50),Z4030⟩,⟨Z952,Z1852,(R u123 (R u121 Z3026 121) 123),Z952⟩⟩,⟨⟨Z189,Z1190,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3446⟩,⟨Z486,(R (R Z1476 u89 89) u125 125),(R u48 Z2437 48),Z3951⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1687 u105 105) u113 113),(R Z2802 u114 114),Z4073⟩,⟨Z1022,(R u6 Z1918 6),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R u71 Z303 71),(R u26 Z1277 26),Z2281,Z3632⟩,⟨Z577,(R u32 Z1496 32),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3978⟩,⟨(R u65 Z824 65),(R Z1744 u114 114),(R u51 Z2824 51),Z4110⟩,⟨Z1057,(R u7 Z1967 7),Z3245,Z1057⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u26 Z1377 26),Z2335,Z3811⟩,⟨(R u6 Z638 6),(R u32 Z1540 32),(R (R (R Z2726 u49 49) u61 61) u181 181),Z4007⟩,⟨(R u51 Z902 51),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4160⟩,⟨(R u70 Z1099 70),Z2014,Z3320,(R u70 Z1099 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1110,(R u48 Z2028 48),Z3327⟩,⟨(R u1 Z379 1),(R u32 Z1382 32),(R u48 Z2342 48),Z3823⟩,⟨(R u6 Z650 6),Z1549,(R Z2750 u125 125),Z4012⟩,⟨(R u51 Z913 51),Z1837,Z2899,Z4165⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1152 71),Z2124,Z3388⟩,⟨(R u26 Z440 26),(R (R Z1427 u90 90) u96 96),(R u43 Z2394 43),Z3932⟩,⟨(R u7 Z703 7),(R (R (R u32 Z1612 32) u64 64) u160 160),(R u50 Z2771 50),Z4039⟩,⟨(R (R Z977 u52 52) u148 148),Z1881,(R u123 Z3084 123),(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z274 70),(R Z1213 u96 96),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3517⟩,⟨Z501,(R u32 (R u26 Z1482 26) 32),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3958⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 Z1701 50),Z2810,Z4079⟩,⟨Z1034,(R u6 Z1925 6),(R (R (R Z3209 u110 110) u122 122) u125 125),Z1034⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R Z2302 u61 61) u173 173),Z3663⟩,⟨(R Z602 u5 5),Z1517,Z2692,Z3986⟩,⟨(R u50 Z852 50),(R u43 Z1751 43),Z2840,Z4119⟩,⟨(R u6 Z1071 6),(R u7 Z1977 7),Z3257,(R u6 Z1071 6)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1120 7),(R Z2059 u112 112),Z3353⟩,⟨(R u1 Z386 1),(R u32 (R u26 Z1387 26) 32),Z2348,Z3868⟩,⟨(R u70 Z664 70),Z1571,(R u50 Z2754 50),Z4017⟩,⟨Z926,Z1841,Z2907,Z926⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1158,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3415⟩,⟨Z460,(R (R Z1450 u61 61) u157 157),(R u43 Z2401 43),Z3940⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),Z2783,Z4046⟩,⟨Z999,Z1889,Z3095,Z999⟩⟩,⟨⟨(R u70 Z279 70),(R u57 (R u26 Z1226 26) 57),Z2263,Z3524⟩,⟨(R (R Z550 u44 44) u140 140),(R u26 Z1487 26),(R u50 Z2560 50),Z3971⟩,⟨(R u1 Z795 1),(R Z1715 u2 2),Z2814,Z4087⟩,⟨Z1041,(R u70 Z1944 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1041⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1344 u59 59) u155 155),(R (R Z2326 u110 110) u125 125),Z3690⟩,⟨Z616,(R (R Z1533 u90 90) u96 96),(R (R Z2697 u114 114) u115 115),Z3992⟩,⟨(R u50 (R u26 Z860 26) 50),(R u51 (R u43 Z1763 43) 51),(R Z2855 u115 115),Z4135⟩,⟨(R u6 Z1077 6),(R u71 Z1997 71),Z3301,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1127 7),(R u57 Z2072 57),Z3375⟩,⟨(R u65 Z405 65),(R u32 Z1392 32),(R u48 Z2385 48),Z3904⟩,⟨(R Z682 u110 110),Z1576,(R u50 Z2759 50),Z4027⟩,⟨(R Z949 u115 115),Z1849,Z2911,(R Z949 u115 115)⟩⟩,⟨⟨(R Z163 u2 2),(R u32 Z1178 32),(R (R Z2165 u105 105) u110 110),Z3441⟩,⟨(R u43 Z478 43),Z1457,(R (R Z2430 u107 107) u112 112),Z3945⟩,⟨Z735,(R u65 Z1670 65),Z2794,Z4066⟩,⟨Z1003,Z1905,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z1003⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1234 57),(R (R Z2272 u107 107) u112 112),Z3550⟩,⟨Z569,(R u32 (R u26 Z1492 26) 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3975⟩,⟨(R u1 Z806 1),Z1730,(R u51 Z2819 51),Z4104⟩,⟨(R Z1051 u69 69),Z1958,(R u123 Z3242 123),(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1369 u89 89),(R u48 Z2331 48),Z3749⟩,⟨(R Z627 u69 69),(R u32 Z1537 32),(R (R (R Z2722 u49 49) u61 61) u181 181),Z3998⟩,⟨(R (R Z896 u90 90) u114 114),Z1799,Z2863,Z4139⟩,⟨(R u70 Z1093 70),(R u71 Z2004 71),Z3317,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1142 71),(R u57 (R u43 Z2080 43) 57),Z3382⟩,⟨Z428,Z1409,(R u48 (R u43 Z2389 43) 48),Z3916⟩,⟨(R u7 Z694 7),(R u32 Z1589 32),(R u50 Z2766 50),Z4031⟩,⟨Z957,(R Z1874 u5 5),(R u123 (R u121 Z3029 121) 123),Z957⟩⟩,⟨⟨(R u6 Z261 6),Z1193,(R u43 Z2181 43),Z3498⟩,⟨(R u43 Z487 43),(R (R Z1477 u89 89) u125 125),(R u48 Z2439 48),Z3952⟩,⟨(R u32 Z751 32),Z1693,Z2806,Z4074⟩,⟨(R Z1025 u5 5),(R u6 Z1920 6),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 Z308 71),(R u26 Z1286 26),Z2283,Z3633⟩,⟨Z578,(R u32 Z1497 32),(R (R (R u51 (R Z2617 u49 49) 51) u52 52) u179 179),Z3980⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1745 u114 114),Z2830,Z4111⟩,⟨(R u6 Z1060 6),(R u7 Z1968 7),Z3247,(R u6 Z1060 6)⟩⟩,⟨⟨Z368,(R u26 Z1378 26),Z2336,Z3813⟩,⟨(R u6 Z642 6),(R u32 Z1541 32),Z2736,Z4008⟩,⟨Z903,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4161⟩,⟨(R u70 Z1100 70),(R u48 Z2016 48),Z3321,(R u70 Z1100 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
