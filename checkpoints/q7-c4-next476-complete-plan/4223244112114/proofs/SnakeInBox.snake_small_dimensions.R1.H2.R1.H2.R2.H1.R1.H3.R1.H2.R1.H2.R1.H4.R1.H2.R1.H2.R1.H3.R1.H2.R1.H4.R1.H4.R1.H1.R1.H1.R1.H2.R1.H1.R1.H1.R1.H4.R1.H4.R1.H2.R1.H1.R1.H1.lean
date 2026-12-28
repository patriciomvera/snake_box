import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2464785 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 17047142454) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 128106595147973) (lf 62129856946257)) (node (lf 1187977) (lf 11745452199) (lf 16040714443) (lf 141304224686305)) (node (lf 119307817394327) (lf 3825655849) (lf 51133398278171) (lf 3211601)) (node (lf 12819095703) (lf 4228341815) (lf 1925227) (lf 12080783412))) (node (node (node (lf 1351813) (lf 138551887888456) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 58829979623499) (lf 9445818464107209818288)) (node (lf 10403111059) (lf 132503030849705) (lf 132506252353737) (lf 3211529)) (node (lf 50031738740763) (lf 136901614280857) (lf 68725718556749) (lf 1089543)) (node (lf 2617548835) (lf 4094107697) (lf 68727060930667) (lf 16644186232))) (node (node (node (lf 6198790635083801870468) (lf 16107962480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 1053955576194228418) (lf 1153058409375531192)) (node (lf 117108525670547) (lf 31339638579237) (lf 46734814781461) (lf 3227925)) (node (lf 1286173) (lf 104466222637226) (lf 1144037465621381278) (lf 16912523388)) (node (lf 95119098552483) (lf 46734412128323) (lf 132507057873069) (lf 98967321215016))) (node (node (lf 9961593105864873607174) (lf 8707709976289488486564) (lf 15906480325) (lf 17249067231)) (node (lf 3691241495) (lf 846777897163456660) (lf 5503500310) (lf 3244331)) (node (lf 1302559) (lf 8389107741) (lf 884772) (lf 1835015)) (node (lf 88858040197222780681601030) (lf 4899528771) (lf 7449960527) (lf 119858847760436)))) (node (node (node (node (lf 1204357) (lf 15033909306) (lf 1204357) (lf 1204357)) (lf 128105521160357) (lf 128107668906181) (lf 62129655382064)) (node (lf 1204243) (lf 16040452263) (lf 8781650092566125297862) (lf 1157564758855909600)) (node (lf 101715094446217) (lf 3825639465) (lf 423388398255423514) (lf 3342685)) (node (lf 1318945) (lf 4228309023) (lf 59380809154602) (lf 13422362641))) (node (node (node (lf 188423) (lf 128657088397396) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 12175328513094859710530) (lf 671794)) (node (lf 46730922074131) (lf 1080961229026295952) (lf 696403) (lf 3195149)) (node (lf 102815008792731) (lf 1116994424628740248) (lf 12839492372788570325020) (lf 10201636888)) (node (lf 3422871587) (lf 32989107322912) (lf 7315742765) (lf 2080913))) (node (node (node (lf 630829) (lf 131957099724906) (lf 630829) (lf 630829)) (lf 7315234853) (lf 7315497035) (lf 8389492796)) (node (lf 117110136316053) (lf 33538661720085) (lf 46734747664404) (lf 3195163)) (node (lf 4093911069) (lf 1548349) (lf 141302345490593) (lf 1105937)) (node (lf 774711505958748292) (lf 5704851525) (lf 139104396091565) (lf 116559507521576))) (node (node (lf 1302663) (lf 4228259887) (lf 5436465223) (lf 17114718431)) (node (lf 711652314142883974) (lf 30239992635415) (lf 123709622493337) (lf 3211569)) (node (lf 6375612447) (lf 103916399665309) (lf 901158) (lf 16107044871)) (node (lf 100617059360931) (lf 581699) (lf 132507192090831) (lf 136351522422836)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 128107668906121) (lf 132507057856721)) (node (lf 5570207763) (lf 3288719401) (lf 12396576851988690042896) (lf 3195139)) (node (lf 119309428072601) (lf 66524279119897) (lf 122060489179290) (lf 3162479)) (node (lf 10625473221738958618640) (lf 140200551866551) (lf 131407411765419) (lf 14630469649))) (node (node (node (lf 1237127) (lf 17047388244) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 120410282221763) (lf 17047683254)) (node (lf 46732801155093) (lf 3557187603) (lf 745555) (lf 3326221)) (node (lf 120409073885339) (lf 2287666513556575436826) (lf 1576312102422429726) (lf 12483338298)) (node (lf 1351717) (lf 5570601027) (lf 7584194637) (lf 116558433779736))) (node (node (node (lf 1679517) (lf 136355548954736) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 6241755205) (lf 141304224653501)) (node (lf 7822230220957683957892) (lf 270245118056103956) (lf 118761551593620) (lf 3178789)) (node (lf 6241624093) (lf 8389107771) (lf 1153045214564909264) (lf 12080701492)) (node (lf 1368103) (lf 117111478853827) (lf 1135037413930401964) (lf 131952670539816))) (node (node (lf 1695903) (lf 7449468971) (lf 7449731147) (lf 1153061708313116862)) (node (lf 1253401) (lf 279253966913847318) (lf 136904298930377) (lf 3350935)) (node (lf 6375596055) (lf 139100905971885) (lf 136905372803273) (lf 16912449543)) (node (lf 26940786663461) (lf 113263121064070) (lf 140203773485263) (lf 109963377180726)))) (node (node (node (node (lf 1597603) (lf 15034024008) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 8560262138234951729288) (lf 132506789224625)) (node (lf 3422773267) (lf 7583703081) (lf 132506252353743) (lf 3293443)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 68725718605909) (lf 3309935)) (node (lf 725166411895472272) (lf 860289795624386718) (lf 129758144315562) (lf 15704342545))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 129206509461699) (lf 16712016089)) (node (lf 10182981059645553156114) (lf 3959840803) (lf 6107586579) (lf 3260687)) (node (lf 120409073868947) (lf 270248416591036442) (lf 140202833862863) (lf 1835141)) (node (lf 3020234789) (lf 13624729795) (lf 8389501005) (lf 131951596797976))) (node (node (node (lf 385041) (lf 17047683192) (lf 385041) (lf 385041)) (lf 15906250925) (lf 13758980293) (lf 140754468831420)) (node (lf 2080579607) (lf 103366442524836) (lf 6376022039) (lf 3211559)) (node (lf 10805813397) (lf 4094074925) (lf 9445746397715736690848) (lf 13422878792)) (node (lf 3691323431) (lf 954873085387358340) (lf 62129856929871) (lf 100067638165556))) (node (node (lf 139273) (lf 11879702699) (lf 14027448523) (lf 141304358969569)) (node (lf 252215324504653832) (lf 3825655861) (lf 1117015867454554264) (lf 3162443)) (node (lf 14966595743) (lf 1135011022429913244) (lf 136355549880520) (lf 10200743953)) (node (lf 252227970163589128) (lf 43985364631620) (lf 1080995317913600174) (lf 128655075131446))))) (node (node (node (node (node (lf 548883) (lf 109963645616186) (lf 548883) (lf 548883)) (lf 101716168335497) (lf 119311039013061) (lf 62129789829200)) (node (lf 1319057) (lf 12819226795) (lf 14966972615) (lf 141303956250849)) (node (lf 88520954912905) (lf 3825655833) (lf 423388948615282762) (lf 3244369)) (node (lf 14966579351) (lf 4228341807) (lf 60480388161610) (lf 12214255633))) (node (node (node (lf 1613957) (lf 17047289928) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 58829979639883) (lf 9445818464106941382832)) (node (lf 84672462880915) (lf 132503030833321) (lf 8265082710607389065360) (lf 3227913)) (node (lf 50031738707987) (lf 136901614182553) (lf 68725718556701) (lf 1106053)) (node (lf 2885984291) (lf 34088887451696) (lf 62129722712109) (lf 16912449553))) (node (node (node (lf 7379382255801213173892) (lf 16644833400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 1053962173398212802) (lf 2072701)) (node (lf 117110136283283) (lf 33538661834789) (lf 51132995510293) (lf 3277077)) (node (lf 1946378261) (lf 104466222637210) (lf 1144036915530023070) (lf 2080901)) (node (lf 99517145063587) (lf 5704818755) (lf 139104127639757) (lf 100066832859176))) (node (node (lf 1302673) (lf 1433647) (lf 1062963875027697860) (lf 17249067199)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 6308806678) (lf 3260715)) (node (lf 2214846491) (lf 68723570810925) (lf 557092) (lf 1835143)) (node (lf 96218610196643) (lf 4899528771) (lf 7449960495) (lf 15033860148)))) (node (node (node (node (lf 1335429) (lf 128655343566906) (lf 1335429) (lf 1335429)) (lf 101716705222793) (lf 119310502109321) (lf 141303419363561)) (node (lf 1543675923) (lf 16040583343) (lf 1712209) (lf 1157563659344281824)) (node (lf 119307280490633) (lf 3825639449) (lf 122610245001371) (lf 3244383)) (node (lf 2214846493) (lf 11732412989545260630046) (lf 60480320782378) (lf 13422960712))) (node (node (node (lf 319495) (lf 131955623329876) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 12175328519692063703115) (lf 2089209)) (node (lf 46732801122323) (lf 3691421747) (lf 6107603027) (lf 3244301)) (node (lf 120407194837147) (lf 1116994424628641944) (lf 1826911) (lf 11275378728)) (node (lf 11476967587) (lf 1597507) (lf 68726792478797) (lf 92369177608216))) (node (node (node (lf 1207006484530167824) (lf 136355146301546) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 7315365933) (lf 5436448837) (lf 8389361724)) (node (lf 117110136348821) (lf 270246767524986916) (lf 50583239688212) (lf 3244315)) (node (lf 6241394717) (lf 4094124085) (lf 141302345441489) (lf 1187975)) (node (lf 810740302977712260) (lf 5704884293) (lf 1135039063399416012) (lf 119858042454056))) (node (node (lf 1433735) (lf 7449485359) (lf 6376005711) (lf 17114718399)) (node (lf 819738705199775878) (lf 279253966913945638) (lf 136903762026697) (lf 3244337)) (node (lf 2080595991) (lf 139100906021045) (lf 573478) (lf 16107233392)) (node (lf 819750800968704134) (lf 647239) (lf 132507192090799) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 17047175226) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 132507057856689)) (node (lf 1812127763) (lf 7583703087) (lf 12396716465226540220432) (lf 3219847)) (node (lf 6789122479188201341064) (lf 8120639529) (lf 14698496154) (lf 3211631)) (node (lf 123705863954589) (lf 140200551866543) (lf 130857723322570) (lf 14630920282))) (node (node (node (lf 1368199) (lf 15034171482) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 129206375243971) (lf 17249018089)) (node (lf 46732801187861) (lf 3959873587) (lf 680003) (lf 3162383)) (node (lf 102815008776339) (lf 279256166205636650) (lf 123710025195727) (lf 13422862408)) (node (lf 2751766563) (lf 369335856072785987) (lf 7584194605) (lf 119856968712216))) (node (node (node (lf 1679533) (lf 138554572243056) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 7315497029) (lf 17181941996)) (node (lf 1237015) (lf 270246767524872212) (lf 14497259668) (lf 3227941)) (node (lf 10805813403) (lf 33539064504349) (lf 1013431976446263456) (lf 12214919222)) (node (lf 30239321546787) (lf 117111747289283) (lf 1135039063399170220) (lf 136350717116456))) (node (node (lf 1695919) (lf 4228243495) (lf 6375989319) (lf 141304359002361)) (node (lf 18143619768341) (lf 12819308727) (lf 123709622395033) (lf 3178821)) (node (lf 6375858207) (lf 139100905971869) (lf 136905372803241) (lf 16912539772)) (node (lf 26940786663433) (lf 113263053914246) (lf 140203773485231) (lf 116560447045686)))) (node (node (node (node (lf 873787397950718084) (lf 128656283091016) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 8560262142083443769480) (lf 9445818464107210014928)) (node (lf 3025491222364862709779) (lf 91882494582086001678942224) (lf 123709085556937) (lf 3326211)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 51133398294557) (lf 3252619)) (node (lf 1008894837821505680) (lf 1144019321196232862) (lf 130857655943338) (lf 16107044881))) (node (node (node (lf 9740061028098951421958) (lf 138553095848026) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1417261) (lf 129207314800843) (lf 16712016057)) (node (lf 99516071190675) (lf 3959840787) (lf 1744981) (lf 3293455)) (node (lf 837756402579759250) (lf 105016045559963) (lf 140202833862815) (lf 15704563818)) (node (lf 3557105701) (lf 111063963566275) (lf 8389500973) (lf 136349643374616))) (node (node (node (lf 647185) (lf 17047715964) (lf 647185) (lf 647185)) (lf 12684992677) (lf 15906480331) (lf 16980476092)) (node (lf 3691192343) (lf 103366442524820) (lf 5570617367) (lf 3227943)) (node (lf 12684894365) (lf 4094074909) (lf 1153045214162190496) (lf 14227767303)) (node (lf 30239724199971) (lf 954875284410613892) (lf 62129856929839) (lf 102266661453876))) (node (node (lf 270353) (lf 11879702695) (lf 14966989007) (lf 141304358904033)) (node (lf 252219172996694024) (lf 31339772813353) (lf 1117012018828214424) (lf 3244363)) (node (lf 10671579287) (lf 1135011022429847708) (lf 136355549880488) (lf 10201735192)) (node (lf 252227970163572744) (lf 40136872591368) (lf 1144046262788145326) (lf 131953610063926))))) (node (node (node (node (node (lf 548899) (lf 116560715481146) (lf 548899) (lf 548899)) (lf 128105521160359) (lf 128107132035269) (lf 62129789829168)) (node (lf 1450129) (lf 16040452267) (lf 16040714439) (lf 1157564759124410608)) (node (lf 101715631349909) (lf 8120639543) (lf 423388948615282714) (lf 3342673)) (node (lf 14966841503) (lf 4228341791) (lf 60480388161578) (lf 12215001142))) (node (node (node (lf 1105927) (lf 119860995244116) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 58829979607107) (lf 9445818463007429755056)) (node (lf 1220629) (lf 797232803100295312) (lf 8855378520966094717072) (lf 3293449)) (node (lf 10404224882845128286226) (lf 833265998702641304) (lf 12839352759550854397980) (lf 1089553)) (node (lf 3422855203) (lf 34088887451680) (lf 8389501035) (lf 16912621692))) (node (node (node (lf 368657) (lf 16913268860) (lf 368657) (lf 368657)) (lf 7315267629) (lf 1679437) (lf 68726792364093)) (node (lf 99516339658901) (lf 33538661834773) (lf 50583239802948) (lf 3277079)) (node (lf 6241361947) (lf 103366643761306) (lf 123710025179345) (lf 139271)) (node (lf 99517413499043) (lf 46734412161093) (lf 139104127639725) (lf 102265856147496))) (node (node (lf 1433745) (lf 3288719403) (lf 1695823) (lf 141304358887647)) (node (lf 100615582834835) (lf 34638307680295) (lf 123709622493385) (lf 3309867)) (node (lf 2214846487) (lf 68723570810909) (lf 7248314404) (lf 15704342535)) (node (lf 100616656707747) (lf 5302198343) (lf 13503521126143666798638) (lf 128654940913716)))) (node (node (node (node (lf 1597573) (lf 131953878499386) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 128106595131529) (lf 132507192074449)) (node (lf 1812111379) (lf 8781505959783715651750) (lf 62127843434573) (lf 3162371)) (node (lf 119309428007061) (lf 8120639541) (lf 14899962058) (lf 3318163)) (node (lf 2214846489) (lf 105015911309487) (lf 131407546245323) (lf 14227767313))) (node (node (node (lf 581639) (lf 136353669906516) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 120410416455883) (lf 2039991)) (node (lf 29139004497941) (lf 3959857203) (lf 5704933443) (lf 3260685)) (node (lf 102814874558611) (lf 1531963) (lf 6376087631) (lf 12080685108)) (node (lf 11476983971) (lf 4765294659) (lf 68726792478765) (lf 100065759117336))) (node (node (node (lf 1286277) (lf 138554169589866) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 6241787981) (lf 68726725247036)) (node (lf 6641530511650192507012) (lf 270246767524986900) (lf 119311307415701) (lf 3277083)) (node (lf 4093878293) (lf 4094124077) (lf 141302345441441) (lf 10201653272)) (node (lf 810742502000967812) (lf 11953868503918762827842) (lf 1135039063399415980) (lf 15033761832))) (node (node (lf 1695879) (lf 3154468903) (lf 7449747535) (lf 17114587327)) (node (lf 819742003801809030) (lf 279253966913945622) (lf 119311307448473) (lf 3162419)) (node (lf 6375596059) (lf 139100906021037) (lf 7382548518) (lf 16643981319)) (node (lf 819750800901554310) (lf 113812943986883) (lf 140203907735759) (lf 17047126068)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 141303419314385)) (node (lf 3422740499) (lf 62125695672361) (lf 123709085573321) (lf 3227907)) (node (lf 7969714099905612644488) (lf 8120639513) (lf 122060489179290) (lf 3244399)) (node (lf 123705863954585) (lf 140200551866527) (lf 130857723322538) (lf 1835025))) (node (node (node (lf 1630343) (lf 128657491050586) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 129207314784459) (lf 17249018073)) (node (lf 10182836931263069331474) (lf 3691405347) (lf 679955) (lf 3211535)) (node (lf 120407194820755) (lf 279256166205636634) (lf 140202833862875) (lf 14228168788)) (node (lf 3020202019) (lf 13356277955) (lf 68727060930637) (lf 15033630744))) (node (node (node (lf 918828892453732484) (lf 17047617648) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 7315628109) (lf 140754468831420)) (node (lf 1677910035) (lf 103916265447573) (lf 118761551593620) (lf 3309861)) (node (lf 10537361557) (lf 68723570860085) (lf 1153045214564909216) (lf 12482723847)) (node (lf 2751782947) (lf 117111747322053) (lf 1957999) (lf 138549740404776))) (node (node (lf 927837191354318982) (lf 7449468967) (lf 7449731143) (lf 141304359002353)) (node (lf 18143619768329) (lf 855785096552431766) (lf 136904298930329) (lf 3227973)) (node (lf 10805829787) (lf 851282596235411612) (lf 132506789159081) (lf 2080775)) (node (lf 26940786647049) (lf 1646665) (lf 1144046262788374734) (lf 119858981978166)))) (node (node (node (node (lf 1122437) (lf 131954818023496) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 8560262142083443753096) (lf 9445818464107210014896)) (node (lf 10134659219) (lf 97318524526761) (lf 132505178579145) (lf 3350935)) (node (lf 1269787) (lf 101716973658265) (lf 68725718605901) (lf 3187075)) (node (lf 1008894837821472912) (lf 1144019320927797406) (lf 1941613) (lf 16107315312))) (node (node (node (lf 9740205152083120300038) (lf 17047437402) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288703019) (lf 129207314768067) (lf 16711884985)) (node (lf 117108257235091) (lf 92484965266054652776169490) (lf 51132995625029) (lf 3326223)) (node (lf 981871590655615122) (lf 103916399583387) (lf 140202699612367) (lf 16107217008)) (node (lf 3557138469) (lf 1613893) (lf 139104396091627) (lf 138548666662936))) (node (node (lf 385055) (lf 15906218149) (lf 14027432133) (lf 140754468831420)) (node (lf 30238650327059) (lf 101167217803412) (lf 6308905030) (lf 3309863)) (node (lf 12684861589) (lf 8389107765) (lf 7315431461) (lf 14228185172)) (node (lf 3691307043) (lf 954875284611965060) (lf 7584211023) (lf 109963242962996))) (node (node (lf 401425) (lf 12819243183) (lf 13893198023) (lf 141304224751857)) (node (lf 252219172996677640) (lf 31339772813337) (lf 1117015867454455960) (lf 3342667)) (node (lf 12819095707) (lf 1135011022027194524) (lf 131957033337000) (lf 11274616849)) (node (lf 128104447402149) (lf 43985364631560) (lf 1144045712696787118) (lf 136351656640566))))) (node (node (node (node (node (lf 1161964990027153414) (lf 119859250413626) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 128104984289445) (lf 114912455598217) (lf 62129789599792)) (node (lf 1712273) (lf 12819226791) (lf 16040845519) (lf 1157564759124410592)) (node (lf 119307817394325) (lf 66524279136297) (lf 414381199000682522) (lf 3277149)) (node (lf 8191210140627843104918) (lf 4228309039) (lf 495455339819909162) (lf 12482723857))) (node (node (node (lf 73735) (lf 15034122324) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 12175256455500821782594) (lf 679987)) (node (lf 29138736029715) (lf 1080961229026328720) (lf 8855446076609906966672) (lf 3178765)) (node (lf 10404368998033204142098) (lf 1116994424628740264) (lf 12839492372788972978204) (lf 1187973)) (node (lf 2886000675) (lf 34088618950688) (lf 7315742797) (lf 2080785))) (node (node (node (lf 368669) (lf 2080992) (lf 368669) (lf 368669)) (lf 4094009381) (lf 5167996997) (lf 8389492828)) (node (lf 117108525703317) (lf 29140480991253) (lf 50583239802900) (lf 3162395)) (node (lf 2214830101) (lf 104466155389082) (lf 141302345490649) (lf 1187847)) (node (lf 99517413531813) (lf 5167980613) (lf 139104396091597) (lf 109962437656616))) (node (node (lf 1695889) (lf 3288719399) (lf 5436465227) (lf 141304358756543)) (node (lf 100615985504407) (lf 34638307680279) (lf 136904298930389) (lf 3178801)) (node (lf 4228128799) (lf 103916399665325) (lf 901190) (lf 15704580202)) (node (lf 100617059377319) (lf 598087) (lf 140203907735787) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 128107668971721) (lf 141303419347177)) (node (lf 3422724115) (lf 1450033) (lf 62127843418185) (lf 3187075)) (node (lf 101715631349897) (lf 66524279119913) (lf 14899962010) (lf 3342687)) (node (lf 2214830105) (lf 105015911309471) (lf 130307900137643) (lf 14228267092))) (node (node (node (lf 1122439) (lf 138552693194836) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 129206509478091) (lf 2089143)) (node (lf 46731190542357) (lf 3557187619) (lf 5704933395) (lf 3293453)) (node (lf 120407060603027) (lf 33539064487979) (lf 6376087583) (lf 12214902838)) (node (lf 93469629776035) (lf 5033730115) (lf 8389533805) (lf 102264782405656))) (node (node (node (lf 1417373) (lf 17047568490) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 7315529805) (lf 68726725247036)) (node (lf 7822122132367603810436) (lf 252230719546621972) (lf 14497259716) (lf 3211553)) (node (lf 6241361941) (lf 4094124061) (lf 141302345375905) (lf 11275395112)) (node (lf 810742502202318980) (lf 112713432342723) (lf 1080994218401956012) (lf 128654135607336))) (node (node (lf 1433759) (lf 4228243499) (lf 6375989323) (lf 140203773386943)) (node (lf 819742003734659206) (lf 252231819058266134) (lf 136903762026649) (lf 3309887)) (node (lf 4228112407) (lf 139100906021021) (lf 7382548518) (lf 16644104312)) (node (lf 1384489) (lf 109964519030918) (lf 140203907735727) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 119860189937736) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 141303419314353)) (node (lf 5570224147) (lf 7583703085) (lf 132505178595529) (lf 3260675)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 51133398294605) (lf 3285391)) (node (lf 123705863938201) (lf 140200551833775) (lf 1071986469458493610) (lf 1835153))) (node (node (node (lf 1122313) (lf 131956025983066) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 120410416439491) (lf 17249018041)) (node (lf 10182981046451145187346) (lf 3691405331) (lf 6107586627) (lf 3244303)) (node (lf 120409073901723) (lf 279256166205571098) (lf 123710025195679) (lf 14630821978)) (node (lf 3557072931) (lf 13624713411) (lf 68727060930605) (lf 128653061865496))) (node (node (node (lf 253969) (lf 138555109113976) (lf 253969) (lf 253969)) (lf 12685025453) (lf 14027432139) (lf 17181941948)) (node (lf 30238650343447) (lf 103915996881045) (lf 14295793812) (lf 3162407)) (node (lf 12684861595) (lf 68723570860077) (lf 1153045214564843680) (lf 12483354682)) (node (lf 3154452519) (lf 918844288368394372) (lf 7584211051) (lf 17047027752))) (node (node (lf 1187857) (lf 7449600047) (lf 7449862223) (lf 141304359002337)) (node (lf 252219172996694036) (lf 1515577) (lf 136903761928345) (lf 3342661)) (node (lf 12819112095) (lf 1135011022429913260) (lf 136904835670185) (lf 2080903)) (node (lf 252227970163589156) (lf 44535120437257) (lf 1144046262788374702) (lf 15033876534)))) (node (node (node (node (lf 1220741) (lf 136352864600136) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 1663051) (lf 8892402629997261095088)) (node (lf 10403094675) (lf 132503030849709) (lf 132506252353741) (lf 3178761)) (node (lf 50031738724379) (lf 136901614280873) (lf 68725718605853) (lf 3219847)) (node (lf 1335331) (lf 4228358193) (lf 7584194667) (lf 16643981329))) (node (node (node (lf 110512261243017) (lf 15705309290) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 981897982156300482) (lf 141303956185305)) (node (lf 99516339626131) (lf 1482805) (lf 51132995624981) (lf 3195157)) (node (lf 981886983952621714) (lf 105015911211163) (lf 140202699612319) (lf 16644087928)) (node (lf 10773132750418941878306) (lf 4899512387) (lf 132507057873101) (lf 17046896664))) (node (node (lf 647199) (lf 15906349229) (lf 15906513101) (lf 17249067247)) (node (lf 3691175955) (lf 103366241058964) (lf 6308904982) (lf 3162411)) (node (lf 846764701413228692) (lf 8389107757) (lf 884804) (lf 14630838362)) (node (lf 3691372583) (lf 1630279) (lf 7584210991) (lf 116560312827956))) (node (node (lf 663569) (lf 16040468655) (lf 14966972619) (lf 141304224751841)) (node (lf 119307280507029) (lf 66524279136309) (lf 1794139) (lf 3178833)) (node (lf 14966579355) (lf 1564735) (lf 136355079848104) (lf 12080021521)) (node (lf 101716705222823) (lf 43985364615176) (lf 1974385) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2176182830d0fb1 0x1f0a42fc2f705b2 0x32426a48618626 0x21961db859290c7) (w 0x1ad2433c6b500c1 0x1c03086910e3e 0x21ae0ee81df10d3 0x16bc436c35d0c91)) (q (w 0x21c629e850c90df 0x170c02a48738876 0x1c7437f48758b8a 0x1b7a43cc6f910ef) (w 0x6c42b0487790ee 0x1a3438e86a690f7 0x21fe003887d8096 0x1a3400348818166))) (q (q (w 0x220e2eb85688d1b 0x1a4e02586930d51 0xa1c0d746a98d6a 0x97c22d80548d6b) (w 0x21d2442c5950b36 0x6f443e488786de 0x764175487d800e 0x222e06d82ec9113)) (q (w 0x143a446c1390a1d 0x21aa447c343030a 0x194a448c0e101be 0x116c289489388b6) (w 0x116c1298054912b 0x22662d2886c912f 0x161244dc5a50b05 0x994110489d8b3e)))) (q (q (q (w 0x22862558628913f 0xb2a451c3c90ac5 0x1b8a452c2ad06aa 0x1372371c6cd0e2e) (w 0x12c429688a787d6 0x137423b85669153 0x1c6c36d48ab87d6 0x22b618c82f48db7)) (q (w 0x192a457c43b0a29 0x12a426448b186a2 0x22d62d785609167 0x195a364c71f0d91) (w 0x1c7436348b78692 0x22e61ea84ce8d8f 0x1d245dc5c900a9 0xe441a148bd850e))) (q (q (w 0x23061f3856a917f 0x191a45dc5c71175 0x189c26448c38b5e 0x18434e86bc918b) (w 0x1af62d786488d3b 0xf9c2b348c786a2 0x232e2ce85649193 0xdde1bc804f06ed)) (q (w 0xde61db845907b5 0x157a37cc71d0df1 0x168432348cd8792 0x234605882cc919f) (w 0x191a469c35d0c95 0xf9c26e48d58b4a 0x1a36347868c91af 0x12a347c5a51199))))) (q (q (q (q (w 0x167c46646a78d4e 0x236e2ce856091b3 0xc34156834b0595 0x237e0e8856891bb) (w 0x22ca470c34b0749 0x2b416648b38162 0x16142248426815b 0xaac176458b8b16)) (q (w 0x239606d82ee91c7 0x1382473c0db09c1 0x1aa403048e987be 0x1a4638f86908d53) (w 0x157a475c0070db2 0xaac47248ed8b3e 0x23be06d80fa91cb 0x1922478c2b30c51))) (q (q (w 0x29416e48f38b4a 0x23de1e5855e91eb 0x7642b545a78b4e 0x23ee2ce865a91f3) (w 0x197247ec3bd09ad 0x1a04329465d8d02 0xbb2480c59d11ff 0x169432649038702)) (q (w 0x241e31787a8920b 0xfea484c4b30d19 0x157a485c3bf07c2 0x32416f490d878e) (w 0x244647e855e921f 0xbb2489c5d50ad1 0x19d432949158566 0x246625484c6922f)))) (q (q (q (w 0x18a248dc6750ca9 0x247e159891d8952 0x1582490c5a50ac1 0x12a426249238b3e) (w 0x249e29a8556924b 0x1312494c3490595 0xa64302492b8792 0x24be06d84de925b)) (q (w 0x7e2498c4a909bd 0x6ec2b149338532 0x24bc3178784926b 0x12a446b49378ef6) (w 0x24ee15586289273 0x15a249ec34b0669 0x6ec165493f83ba 0x250e0ec85689283))) (q (q (w 0x15824a2c59d0abd 0xef426a49478376 0xc9c064832a9293 0x252e19582dc864f) (w 0xb2a4a6c0c305bd 0x175c2b3494f8556 0x254e1aa864a92a3 0x164a4aac8c30f39)) (q (w 0x16bc30249578cd2 0x256e258892e92b3 0x157a4aec5af0abd 0x10543c5495f877a) (w 0x258e0d8856292c3 0x13824b2c5d51191 0x1adc030496787ce 0xbb444882ea8d6f)))))) (q (q (q (q (q (w 0x25ae1fb81fa92d3 0x18a24b6c4b111ad 0x25c6155896f8962 0xbb24b9c5af1199) (w 0x25824bac2ab05fe 0x21c04083df07ce 0x25de14c860892c3 0xb2a4bcc5b30ac1)) (q (w 0x1c5c362497b855a 0x38e03080e30d72 0x135a362c71d0e21 0x22ea388c01f0046) (w 0x11024bec01f02ba 0x1c74359497f876e 0x260615686288d67 0x1d24c1c1570a25))) (q (q (w 0xaac3f749858ede 0x8c26a4987855a 0x17bc3114989803e 0xcc45e498b8542) (w 0x26361c082ea917b 0x117c251498f8566 0x264e1a8880a9323 0x2656028805306e9)) (q (w 0x138a4cbc46909b9 0xf9c271499981b6 0x55c44980549337 0x2676287850d04be) (w 0x13c2e7499f8cae 0x14c2e649a180a2 0x55c44245cb8b96 0xbd22e6c3470682)))) (q (q (q (w 0x12c441249a381a6 0x269e2d7882a934b 0x20524d4c3490c91 0x74410649ab9192) (w 0x26be11a8340935b 0x26c601f84f70231 0x26b24d9c2390681 0x13dc32049ad8362)) (q (w 0xd241a044f78aee 0x26de1198340936b 0x9a6134826705d5 0x1aac37ac71b0de9) (w 0x1a4dcc04b079a 0x117c31146918d22 0x168432449bb8c3a 0x26fe25884dc937b))) (q (q (w 0x1abe025870d0d5d 0x192c4e0c14f0599 0x9d417549c386ca 0xd9432549c584ee) (w 0x27261298238938f 0x192a359c6b300c1 0x8b41a049cb829e 0x16fc2e08054939b)) (q (w 0x27460bf8342939f 0x222a4e9c03f0235 0x10ec24449d585fa 0x276601f841a93af) (w 0x14324edc43b0b25 0x14c1be49dd8876 0xad40df856093bf 0x70c0e3823893c3))))) (q (q (q (q (w 0xde6011837893c7 0x72a4bfc45912fd 0x840e441cb8042 0x73601081cc8393) (w 0xf5a1eec02307b9 0x8c1ed43d78046 0x7b601981ec87b7 0x73a0cdc0830335)) (q (w 0x21415341cf8042 0x3be01880ee854f 0x3aa0f5c03303d5 0xc407640eb8062) (w 0x3a601880e881db 0x10a44fc23d113d 0xbc0204043805e 0x676041819c8083))) (q (q (w 0xaa20ccc0830331 0x21415242a9810a 0x34600f80d0810b 0x332067c01f019d) (w 0x21c25240cd803e 0x129604384a6854b 0xf62251c0870945 0xd41f843d98046)) (q (w 0xfbe01a83ee87e3 0x264201ac03507e5 0x1fc24943f3810e 0x124603f84908927) (w 0x6420f0c02b03c1 0x1f414d419180f6 0x129e19189b08537 0x232227bc32309ed)))) (q (q (q (w 0xac43549918bae 0x2246014889090d7 0x1a34ac695000d 0x1a6400346978d2e) (w 0x1e34d80068d33 0x12a34dc6ad0095 0x1ac402546ab8d56 0x1ab635c80608097)) (q (w 0xaf2030c6bb00c1 0x1c7436b42bd8dda 0x1ae638e86de8d63 0x1afa15ec71d0579) (w 0x1c6c35146bb8e3e 0x1afe38d86c08d47 0x1a52360c71b0da5 0x1c5c34b46958e36))) (q (q (w 0x1a6e38b869a8d2f 0x1a92356c7170d59 0x1c3434c46a58e1a 0x18638680608d33) (w 0x12a003c6f1000d 0xc400d404b8de2 0x1b6036801a8063 0x6a012c0250035)) (q (w 0xcc00d402f805e 0x1a6034801a8067 0x6a035c06b0035 0x1d2c00d46d38e92) (w 0x1b7e3af801a8daf 0x6a376c7570035 0x1d3400d46f18e9e 0x1c5e3a8801a8e1b))))))) (q (q (q (q (q (q (w 0x6a38dc7590035 0x1ddc00d471d8ece 0x1d263b7801a8e3f 0x6a3a5c7630035) (w 0x1d4c00d474d8ee6 0x1d463ae801a8e9f 0x1d200dc76b0035 0x4403a400f801e)) (q (w 0x4e00980748023 0xf203ac72300e9 0x9c01d403d804e 0xee03c803c804f) (w 0x10a013c079004d 0x74020403d803a 0x9639080248083 0x1b4a017c01d005d))) (q (q (w 0x1c9c36b40438e4a 0x1d639380748da7 0x1bb236bc7370dbd 0x1cac37846df8e62) (w 0x1bc6394870c8ddb 0x1c6a386c72d0e2d 0x1cec38e47178e66 0x1c763a1871e8e37)) (q (w 0x1d2a38fc73f0e91 0x1d043a647238e72 0x1cce397874e8e4f 0x6a39bc7350ea1) (w 0xaac4f0401b8e7a 0x1cfe0dc85608e77 0xacc1c083011111 0x164c129859a8e83)))) (q (q (q (w 0xeee21e83ba8e93 0x1d2e1c083010745 0xc2615683091281 0xb7416d825b0391) (w 0x22923a7c0c30e9b 0x1d242e947518376 0x136c17747538b26 0x1d5e0ec86290ad6)) (q (w 0x1d3a3acc0510275 0xf4c3a9474f802a 0x9342ca475d876e 0x1ecc06d87f48ebf) (w 0x1d9e2eb883e8ec7 0x1dae03680690a81 0x1dbe010801f05b9 0x20023b9c06f0a81))) (q (q (w 0x21223bbc7d711f2 0x157a452c5af0b4a 0x5fc09d49b18b4a 0x27962eb858293c3) (w 0x213a4f3c84f10aa 0x27ae2af89e98b4a 0x3b24f6c4830069 0x1d2411b49ef8306)) (q (w 0x27c6039847f0b36 0x16524f9c9cf0b25 0x6ba4fac235139e 0x4f24fbc2850512) (w 0x16943fc49f982fe 0x27f6479871a93f7 0x27fe20184090c3d 0x202c500c3810669))))) (q (q (q (q (w 0x281611a85cc9407 0x281e1c083510745 0x11ee23d84830835 0xbaa241c2270b2d) (w 0xd2c1844a098566 0x1f0417f87c28613 0xc1c18787d89417 0xc343e04a0b9416)) (q (w 0xab448e4a0d8626 0x284634a86fa941f 0x1312509c2b30ead 0x16a439f4a158796) (w 0x3c00886d6942f 0x1a9a3c9c7930026 0x48c43f4a1988aa 0x287614c86069437))) (q (q (w 0x21a250fc2990745 0x18a2510c1d703aa 0x12e434a4a23896e 0x288e5118629144b) (w 0x289e25684af0d19 0x260a260c4c10ac5 0x11841eb8055076e 0x1c4426984d709d6)) (q (w 0x27c4f0498384be 0x57402a88930a26 0x97c388899f1306 0x25fa4c1c6570ca6) (w 0x2674329499f88fe 0xc243e4499d8cae 0x28ae0dd897a9453 0x7e2516c1bb0ac9)))) (q (q (q (w 0x3c0194a2f8072 0x2cc16640338026 0x28ce15683531463 0x88a51ac22b0b29) (w 0x1592371c1270dc6 0x4742874a378792 0xf042624a39866a 0x2ac26343c1895a)) (q (w 0x9d40fb4a3b895e 0x1f40fd4a3d84d6 0x18b440041fb80f2 0x29061c08800947f) (w 0x1a420d6c1ad046d 0xfea521c6a70782 0x2bc07e4a458792 0x1acc5218866815f))) (q (q (w 0x291e23a84dc9487 0x1a9a187c30f1455 0x16ec3534a2b8d8e 0x12d404984de9493) (w 0x2936008871e9497 0x1c1a527c0110dd9 0x49a292c5250d36 0x1c32528c16b0126)) (q (w 0x1e0400780130022 0x294e22b84a28f03 0x57a52ac5bb0c91 0x16ec39f4a578182) (w 0x1924120833294b3 0x8642ca424186ae 0xab41a980ac94b7 0xab41a989c0815b)))))) (q (q (q (q (q (w 0x27060ec8a0886a7 0x29760aa809f0199 0x18a252fc41f0b25 0x5fc2894a618966) (w 0x299635c822294c7 0x1432533c2510b29 0x11f42204a6394c6 0x29ae1a482cc94d3)) (q (w 0x1812536c4a909b9 0x137214ac2950b6e 0x29426b4a6f8966 0x29ce1f08a6e94e3) (w 0x21a253ac4ab0989 0x1f5a53bc383070a 0xf9c1fc4a798612 0x29f61aa830e94f7))) (q (q (w 0x143c53fca5d09ad 0x2a0e39f86929503 0xedc542c45907ad 0x7560ea8568950f) (w 0x7e253cca790fc5 0x1922544c26b04ea 0xd5e1ab8a8b8b6e 0x1c12546c3bd11d9)) (q (w 0x1562547c4910096 0xa42704a91892a 0x21c2ad4a93805a 0xf141fc4a958106) (w 0x20c0438556878b 0x2a660dd81fa952f 0x181a54dc91d0e69 0x180a54ec07f00fa)))) (q (q (q (w 0x1bfc2484a9f8b3e 0x2a8e1f388149543 0xdd2522c0391489 0xa4c1d14aa584be) (w 0x2aa62478602954f 0x1fc03e85af0c11 0x2ab634086569557 0x18a2557c4ab0a09)) (q (w 0x1e22558c2cf0982 0x2ace03f807907fe 0x1a4255ac3bd099d 0x4c0184ab78966) (w 0xfc20c4ab98022 0x29c15882cc9577 0x12cc1f084e0814f 0xbb413982ee87c3))) (q (q (w 0x2afe0b98866957b 0x2952560c2af0c51 0x6dc43e436386c6 0x44007872290fb) (w 0xe441a04a558f2e 0x2b160bc81989587 0xd841af844d151d 0x1aca547c6490c8e)) (q (w 0xbb455e8ac78712 0xd840c783a89593 0x124454187009597 0xd1414189c89507) (w 0x69c11049c98686 0x5d42a9426d84da 0x2c426a8830959b 0x9441a34acf814a))))) (q (q (q (q (w 0xd741664ad18686 0x200415582f715a7 0x9441be4ad58c5a 0x216a56bc343068e) (w 0x18f43df8acf15aa 0x2b66129834495ab 0x1efc56788b70599 0x251c3eb48b78556)) (q (w 0x22da56dc59d159f 0x18dc31e82f70646 0x2b6c45bc62d1002 0x2b6c494865495b7) (w 0x2004155863705ee 0x22dc3eb81bb0c5a 0x6ec1ae82ca916f 0x2b5419187d71253))) (q (q (w 0xaac17b88b710b6 0x1f5a45bc62d1002 0x134c4184ad5926a 0x156a56dc0a50162) (w 0xed401a4add8942 0x2b86250841a95bf 0x1efc1ae8adb0599 0x18f417b8ad50646)) (q (w 0xef431688010556 0x144a56dc85b116e 0x118402a4ae38262 0x2b96329836d06de) (w 0x194a573c9830cae 0x251432a4ae988c2 0x1d0c481881315ca 0x36c15583bd0f52)))) (q (q (q (w 0x18b4400863705ee 0x2b5232acadb116e 0x19543df8323077a 0xdcc02a4655916e) (w 0xfac43448b786e2 0x15c420e4adb87d2 0x2bb61f388e695d7 0x6c4577c34905bd)) (q (w 0x14402785d095e3 0x2bd606482da95e7 0x193a57bc1bd0ac1 0x144a327c5bb06be) (w 0x12a44974af988fe 0x2bf62d7801a95f7 0x2bfe1e583c310fd 0x7643764b018166))) (q (q (w 0x1d2e14c874a9607 0x18fe2ab863f0aa5 0x18a203ac53b00e9 0x8cc2ca4b05897a) (w 0x6f41ac82ca960f 0x2c2e1aa86489613 0x2c3614989c50c09 0x2c3e0a8814d1231)) (q (w 0x2c460a581471231 0x2492589cb0f074a 0xe8a58ac44b089a 0x143a0a4c3a70292) (w 0x2c6629f8b17826e 0x109a58dc53f0a19 0x2c7e2388b1d875e 0x16e4590c5210c8d)))))))) (q (q (q (q (q (q (q (w 0x2c9604681249647 0x16e451684510c8d 0x2ca64ae801a964f 0x2382595c6770cad) (w 0x28c2470c2f90702 0x3841764a3186b6 0x2cb615582f90712 0x27e2597c2390689)) (q (w 0xe4c1a349f98a6a 0xa2c1ce4b318466 0x2cd611983469667 0x1c4439782ab1535) (w 0x2cde12183a28e23 0xd021acc3590596 0x77c1754b398726 0x131a59ec3871677))) (q (q (w 0x1bc259fc4ab0a32 0x14643254b4181b6 0x1cb417b876e9687 0x14e403a476f8e22) (w 0x7c26a8a9a80eb 0x26a416f40238046 0x1c44396801f0042 0xf0c2624a9b8b5e)) (q (w 0x84577864a968b 0x2d1e388872d003e 0x2d2637880db05e1 0x845a5c36b05bd) (w 0x19ec2aa4b4d803e 0xe942d781890e7a 0x2d34393876f0c92 0x1cb439782b30dbe)))) (q (q (q (w 0x24005800d0e22 0x7c01082de969f 0x2d3a5a8c7110e5a 0x2a6c3934b4f8a6a) (w 0xacc36f8b4d1537 0x34388872d0e5e 0x2d4e01180090016 0x1cf433d89130ce1)) (q (w 0x2d3c1bf82e516a6 0x1b5c29a8b510692 0x262439a85190e72 0x1b7c5a68727168e) (w 0x1cb439780230566 0x24005800d0e22 0x18f416e40238e86 0x1c44396801f0042))) (q (q (w 0x1af439342e58046 0x1cb41c086df169a 0x2c004872f0e22 0x244fe463d801a) (w 0x19c236bc00d0016 0x2cc203ac67b00ea 0x19ec03a867113f2 0x1cf436b85e70e72)) (q (w 0x1d0c1bf804d0c7a 0xe0436f8b4d0e4e 0x34388872d0e5e 0x8457780090016) (w 0x136388872d003e 0xa64395831d1681 0xd2415982ed0746 0x2d3416e82df0e62))))) (q (q (q (q (w 0x1c44396801f0042 0x24026872f0ede 0x2454d800d0016 0x2bba03ac00d0016) (w 0x1c44396801f0042 0xbac0d086948c7b 0x12bc25684c10d56 0x132c26281470c4e)) (q (w 0xe9439287210792 0x1dbc026872f0c7a 0x1ce427487288983 0x1ce236bc023031e) (w 0xa6c0f7832b09d2 0x1d4172802304ce 0x84388872d05ba 0x1b5c34986e9003e))) (q (q (w 0x2d3439346d78e4a 0x282436f864b1313 0x1dbc02687110e5a 0x1cbc006800b0012) (w 0x130436b873693f3 0x1dbc02683a50746 0x2c004863d13f2 0x3d417644c1801a)) (q (w 0x1cc418e82b30de2 0x7cc5a6872b05ba 0x113c2dc83ff0e4e 0x844fc84c1078e) (w 0xe94388872d003e 0x2431e83a3048a 0x134397800d0016 0x11a4249472b8ede)))) (q (q (q (w 0xf24398c3ff07f6 0x1b5c14d873503e6 0x1c04374807504ce 0x9141d2814b0d26) (w 0x1dbc026863d0746 0x7ce392872b08aa 0xffc1fd84690d65 0x158c0df81f50522)) (q (w 0xadc15a8695077e 0x7cc17882eb02ca 0x115435586a70d82 0x1c84122872b0296) (w 0xe941d187110e4a 0x1dbc026872f0c7a 0x1b7c324898883e7 0x134388872d1412))) (q (q (w 0x3400580090ede 0x7c451b41f58e5e 0x1ba436b829b0e6a 0x1c94260814b0d26) (w 0x7d413383a500ea 0x13431e83a303e6 0x90c2b043ff8ede 0x7cc3b7804d0746)) (q (w 0x24341ff44c18c7a 0x8420f9c1f30982 0xffe00e80210aea 0x7c01084ed1295) (w 0xb9401187110e5a 0x7441ff8b02803f 0xa3c03a873d03ea 0x134397863d0746)))))) (q (q (q (q (q (w 0x2c0f987170ede 0x18a20fac00d0012 0x12be15b82e5895e 0x13063b7804d1625) (w 0xadc36bc0df05d9 0x1cae026872f0ede 0x74c3598a191485 0x24bc17884e108e6)) (q (w 0x1c9439080db031a 0x12a4026872f0ede 0x1ca4279873883a7 0xa4439a84c103a6) (w 0x7d412286ed003e 0x7cc38b872b0746 0x24011863d074a 0x1dbc026800d0016))) (q (q (w 0x74418e8b48803f 0x7c2ba83ff042e 0xe8c14781f30e2e 0x1cb400e80210c7a) (w 0x134397876f0e22 0x2c00480750e7a 0x99c1d14009801a 0x121c2c9400b84e6)) (q (w 0x12a4270400d8a1a 0x243178742803b 0x10ec2f485928013 0x8634f8026803f) (w 0x18a404781a50579 0xefc2b14023897e 0x1d628c84c4809b 0x29120e9c51f0c95)))) (q (q (q (w 0xd7c32441f387ce 0x36c07b41f58b76 0x6dc15782ce8523 0xffe3178732857b) (w 0x92c35544c18556 0xac458785610d2a 0xaf41e182cf05a6 0xaf625484c90376)) (q (w 0x6e431ec1b310fd 0x137c0b480f68e23 0x28f42b4472181b2 0x914349472583ae) (w 0x1ca6510886703ee 0x18f62b0873f0c79 0x1cae270847309bd 0x1c4431e87250e51))) (q (q (w 0xfa421583b28e53 0xf0c43e472d9156 0x19dc329472f8796 0x195c33b87228e6b) (w 0x24369887506e6 0x11ac55f46d38e3a 0x1cf617f894e8e73 0xa9a3a1c1570275)) (q (w 0x116421f476f84ae 0x21f62768114887f 0xf5a4a5c4ed0199 0x20c493498988c2) (w 0xaac48e4927810e 0x221e004888693f3 0x221243ac00910e9 0x2402a48858012))))) (q (q (q (q (w 0x225e004889680ab 0x273a45dc0091175 0x242e649cf8012 0x1b6004806c8b9b) (w 0x1a2018c0090061 0x244f940698012 0x1dae004876a93e7 0x2812035c00900d5)) (q (w 0x244fa4a058012 0xce004803293eb 0x2ae24cec0091339 0x2445b4a198012) (w 0x28f60048ae4916f 0x29ba004c00915cd 0xa5c3544a43875a 0x249e33b8926948b))) (q (q (w 0x1f043ec87410fb5 0x2a6e2eb87e494df 0x1bc255cc15d0199 0x1dec0088013001e) (w 0x2b9657c850e957f 0x2b9e25782b50d29 0x2bbe408898d0ffd 0x4400780130e65)) (q (w 0x16e44864af98f0a 0x12842728550921b 0x21d41b986569607 0x194c1b788ba9683) (w 0xae43144b478cae 0x12de25b8a249693 0x289618f83210081 0x2d3611985f30b29)))) (q (q (q (w 0x163412e86b50b99 0x1ad612f80548b1b 0x2d3e1b3836900a9 0x57435a4b5185b2) (w 0x166235ac2dd05b2 0x21945424b53846a 0x2d562cf8582950b 0x1fba5abc36b0681)) (q (w 0xee42c94b5986a2 0x2b7c20e4b5b806a 0x3242694b5d8836 0x46404e80ee96bf) (w 0x7b4108409d8236 0x2d8609c85128237 0x1e4a5b1c5190c8d 0x19c28c87970a6a))) (q (q (w 0x13f25b2c06500c6 0x272c1694b67817a 0x147432349cb86ca 0x2dae09c834496d3) (w 0x23125b6c2450745 0x231618888d10162 0x24da5b7c41f0a19 0x20c2ab8b718a56)) (q (w 0x249c3c984b1010e 0x2dce031806500ce 0x2dcc27988d70f15 0x20c2ab852b152a) (w 0x249c3c984b1010e 0x1ea4031806500ce 0x2dce21e850c924f 0x249e49386770f51))))))) (q (q (q (q (q (q (w 0x2dd623584770c05 0x29d25bbc3510c91 0x19ec4aa4a758a32 0x255649387a50f52) (w 0x291a5bcc67b0f51 0xd7c5454a4788ee 0x1a7438785309517 0xe8c1c3838916f7)) (q (w 0xe925bec74700ee 0x1c3c298818d0712 0x1dc5be82450096 0x24bc49387a50c92) (w 0x2b9a122c0db0e56 0x1aac5648b7d87d2 0x1cac122835f0d4e 0x241c3c280db09c2))) (q (q (w 0x12a43bd874700ee 0x255429085190a46 0x1dec18a89270f4a 0x1e8433c87a8848b) (w 0x12a449b4245848a 0xad431449078f52 0x241c2958a96926f 0x2d942ab4245848a)) (q (w 0x249c3d280870106 0x2556254892a920f 0x2a5454bc4f30f16 0x452483c907048a) (w 0x246427080a501a6 0x206041808112c2 0xef40408a970489 0x20612284a9124a)))) (q (q (q (w 0x154c27989730f15 0x20c040808716ca 0x1e94122867b0f3a 0x2912040c907124e) (w 0xc1417842458526 0x20604087a88f4b 0xd84483c5230c95 0x25860b784de924f)) (q (w 0x155c2a184e916e1 0x1e4c25880870106 0x2a54031806500ce 0x1ea2031c0810f1e) (w 0x20c2ab80630a6a 0x114453d4063810e 0xb32032c525089a 0x5cc435406794e2))) (q (q (w 0x189c25a856b12d2 0x36c4cc88e707c2 0xf9c18284e90ef6 0x19843c285530bba) (w 0x21c04180770c5e 0x1e84040878f0e8e 0x149203bc0630cf2 0x1dc3d44679829e)) (q (w 0x2de403140778f3a 0x1b14353407780ee 0x18c33087a88e8f 0x18e04180870aa6) (w 0xd74041c2ab0599 0x1de03b88c8810f 0x18a3bdc14b0749 0x1e3c03b878b09ca))))) (q (q (q (q (w 0x194a031c7970102 0x16cc35340778b7a 0xd240d882d88103 0x1e162d288f30ac2) (w 0x3323c5c3b507b5 0xaac4ea478f802e 0x1e7647d855e8f2f 0x15a23d0c0a509a5)) (q (w 0x23ac0f047a984e6 0x23ee0d0856091d7 0x19a4eac2ab05dd 0x16bc4a34a45855a) (w 0x24561c08914952b 0x2a5e2af872f0ac1 0x1e025b2c4ed09a5 0x8d42ca4b7190da))) (q (q (w 0xdac46d865a96f3 0x2e061b5865a96ff 0xb720d5c1ab0391 0x2e160648b83863a) (w 0xbf605882fd0599 0x253a5c3c0150199 0x2e261ae894f85f2 0x22f2019c0110065)) (q (w 0xa040d648bd80c6 0x19563158654835b 0x27c239cc07f0e71 0xac51049f1890e) (w 0x2b6e0168ada9443 0x17da541c07f1505 0x1522fac5f500e6 0x2bda2fbc06302aa)))) (q (q (q (w 0x18c0194b8b8b52 0x1c9a5c6c2890067 0x18c0088013001e 0x2e4644884de971f) (w 0x12925c9c3790a19 0x22025cac47908ae 0x20ca256c4ad036e 0x1f9a440c8270a32)) (q (w 0x3c50c4a9b9536 0x16bc4064a1980c6 0x2e660dd87c4972f 0x1f625cdc2f91205) (w 0x1aa5cec7db0566 0x4c409c80550b1a 0x2e7e031843d086a 0x2e8635386b90441))) (q (q (w 0x226a5d1c25b0681 0x2640924ba5883e 0x93612680848133 0x141c281816d1649) (w 0x2e9e5738628964b 0x1a9c00581a714c9 0xccc22a81450b42 0x2ddc1ab8a09066a)) (q (w 0x5161a882b31162 0x1acc360873b1619 0xe8a532c6a70d56 0x143a5d4c35f052e) (w 0x4c41a24bab82fa 0x2ebe0c28baa975b 0x6625d8c5a10fc9 0x4ac2874bb382b2)))))) (q (q (q (q (q (w 0x2ed6031843500aa 0x2ede00c84390471 0x2ee60318b410ca5 0x25a25ddc283046d) (w 0x164a5dec381060a 0x4c36f4bbf8cd6 0x2f060318011001e 0x16642c98285046d)) (q (w 0x3c00986d29787 0x13941eb4bc580c6 0x27425e3c4d309ae 0x4c52749d1830a) (w 0x21d42ca4a4f80c6 0x1aec3674bc980c6 0x2d3e0318b4e8d77 0x1fda0a2c3050289))) (q (q (w 0x14fc4c24bcb83b2 0x29324c2c0630a7a 0xb7a526c0630026 0xc2c0534bcd84ba) (w 0x2f3e12d81cc8617 0x21d2443c063110d 0x18c442487580c6 0x1560318054910b)) (q (w 0x10201ec0630079 0x18c44b404180c6 0x22ee03188ba912f 0x273a4bec06312f9) (w 0x18c2e649cf80c6 0x4e03180128b9b 0x42007c063001d 0x18c4f9401180c6)))) (q (q (q (w 0x28160318a0493e7 0x260a4fac06313e9 0x18c4ce498380c6 0x22de03188b6933b) (w 0x2251ec0631479 0x18c5a3400980c6 0x2d060318b40968f 0x1ad25a8c06316a1)) (q (w 0x18c51246b580c6 0x18e031858c944b 0x293a2c6c0bd16c9 0x164c2cc82850bd2) (w 0x2f4e114834097a3 0x2db259bc247166d 0x1a045a34b6d8496 0x2f5e19382de97ab))) (q (q (w 0x19d45a34bd985b2 0x2f7621086a897b7 0xdbc5efc36d00a9 0x8c6118801097c3) (w 0x5125f1c59d0c91 0x171c45b41458702 0x2f9632b86530b8f 0x15425f3c1c305b1)) (q (w 0x1eda562c55b158a 0xc143d64be9862a 0xc6435a4beb862a 0x4c421a805497db) (w 0x9825f7c50f0a1a 0x141a5f8c6170c1e 0x2c541e24bf38a32 0x17ac150861e878b))))) (q (q (q (q (w 0x2ed629b8bb497eb 0x3e25fbc4e909a5 0xa9a5fcc3170072 0x95610a821304aa) (w 0x2f0a5fdc15b0331 0x1b043554bfd887a 0x186c12c808497ff 0x63c0574c018c46)) (q (w 0x300e009871c815f 0x171c5564c05801e 0x9f43104c078ca6 0x302e21e85929813) (w 0x133a606c547099d 0x1a3207fc4d701fe 0x19d45f24c0f836e 0x16742ca89fa9823))) (q (q (w 0x287e1898a1e9827 0xe2a50dc11f1435 0x25fc289438b8dde 0x12b426246ef95ca) (w 0x169c4518a3b0996 0x4460244ad8792 0x30162f185688997 0x2840774c1583ae)) (q (w 0xa1c1ce40a182f6 0x2eb65a78bac81df 0x305e2ca85bf139e 0x306602a843513e5) (w 0x154a60dc86b05d5 0x139425084d31766 0x1f9c47687e4983b 0x214c476884c983f)))) (q (q (q (w 0x98410081ae9843 0x4c402a82018382 0x2e4c57283d5067e 0x308e29e857b0af2) (w 0x308e611833b15c9 0x196a444c2ab1111 0x18ac6114c2597c2 0xb7c18e80ce9847)) (q (w 0x248c4264c2785b2 0x30ae34486529853 0x3082616c1b10ac9 0x308c1de8b5313d6) (w 0x30be572833b0cb6 0x4c402a82010af5 0xcfc19d8c2f085a 0x2644426420195ca))) (q (q (w 0x1f5c54a87ec985f 0x1f5449a87ea9863 0x1c4316839c9867 0x8061008c2300e6) (w 0x308e4108c2f10a5 0x18825f3c31f17cd 0x196c617c0850d0e 0x14cc29e848700e6)) (q (w 0x30d6289850d0676 0x30d256acad50fd9 0xf64029845d0aea 0x80400c83db06f2) (w 0x30d42b883d8986b 0x2d4261ac2010032 0xc9c04e8a5d038a 0xe4402a819b09a6))))))))) (q (q (q (q (q (q (q (q (w 0x30de33d8550864f 0x10242068575064e 0x21c4216847907ae 0x4c403880190a7a) (w 0x27ac42d432795ca 0x10ec1de865b1873 0x2b9419d83270a1a 0x30e261dc201186a)) (q (w 0x2d4c1de8201064e 0xcec32d8c3b08fe 0x1f3a193cc3515ca 0x158c4d887e50376) (w 0x2d4c4388c38986b 0x15c41eb84591877 0x80400c83bd064e 0x806572833b0cb6))) (q (q (w 0x144193c13b0a25 0xde400a801907b6 0x201261ec20100e2 0x22cc3dc4c3f8952) (w 0x1f32459c82b0fce 0x175c4a14bcb9796 0x310e254882a9883 0x31160d7862f03d5)) (q (w 0x311e3f289910fb9 0x312661088a50abd 0x208a625c40909a5 0x70c0d748c19182) (w 0x14409d8ae4989b 0x80400c801507ae 0x311c3f34c4f80e2 0x31460aa813a988f)))) (q (q (q (w 0x134a629ca791025 0x1c400a8ae518a2 0x80461e8c4f0812 0xc9e00a83268403) (w 0x30f60c2817d0a21 0x175c4ac4327864e 0x216c42788550532 0x14419349598fae)) (q (w 0xc9e00c83db06f2 0x313e14582830b29 0x31561178963035d 0x315e42788ed10a9) (w 0x2294426859f10a5 0x4445e8c5498b3 0xef41bc850d030a 0x420c2c3270402))) (q (q (w 0x6ba193c393072a 0x316e1438c55845e 0x1bba62ec66d0a19 0x541eb80510276) (w 0x1bba62fc06f0032 0x317c20484d318a2 0x313c0378185002a 0x207c4c8884a830b)) (q (w 0x6140084c5f90a2 0x258a0c2c201175e 0x2ebc0088c5b077a 0x9820c2c1850402) (w 0xed41ec4201838a 0x14c1bd4c618802 0x11741ee4c6380a2 0x27a446643dd880a))))) (q (q (q (q (w 0x319e452864898cb 0xef431086671871 0x31a613e828b07ba 0x315a635c09f18a1) (w 0x31a43368c6d877a 0x194a634c3790a1a 0x1a042a04c6f8cce 0xf741de8c570c42)) (q (w 0x31bc13e828b00e6 0x1bc1bc8c690a1a 0x3c3ac83da98d3 0x21c43acc5130026) (w 0x2032637c379187a 0xe6a638c80b11da 0xde461e8c6918de 0xc3417c87fc98df))) (q (q (w 0x31d64d8871a98e7 0x21c4009800f171e 0x31de1bc8c3d077a 0x31e638d88ed0035) (w 0x31dc63dc3bd1871 0x6a634c18518d2 0xcec32d4c77801e 0x31bc1bc8c690a26)) (q (w 0xedc62583d698d3 0x5f4635850d08b2 0x128a637cc690dde 0xb6a63ec40508ba) (w 0xf5c6318c7f863a 0x31be3368c6e9903 0x1882641c34918cd 0x15022a2c5450a8e)))) (q (q (q (w 0x2a1c2864c8580e6 0x31be6378c7a990f 0x1ef2644c8c91045 0x322e3ff87eb0f2e) (w 0xe6a5cccb990fb5 0x14343338547190a 0x31ac2698409150e 0x2ebc63786ef0ca6)) (q (w 0xedc036439b98d2 0x317461c4c6992fe 0x31a419d865b077a 0xe6c0c286ef0272) (w 0x317603983988737 0x31be4098a0f0fd9 0xab449e4c859062 0x20544c8882a991b))) (q (q (w 0x168442a4c8f9052 0x24e44114c91909e 0x325661f86289927 0x213c411899110a9) (w 0x3c23f8b60992f 0x2234634850c88ff 0x326e14585929933 0x14323acc3790eb1)) (q (w 0x30f464d875913e2 0xab4166475986f2 0xe6a4f8c8130fda 0x31ac6254c9b989e) (w 0x3276286850f150e 0x2952542ca850b25 0x19b464e4c9f8026 0x6141cd8759175e)))))) (q (q (q (q (q (w 0x4ec0278bc29943 0x1c72651ca870a26 0x32846518ca587a2 0x6141cd8759175e) (w 0x31ac6258a849943 0x32840078ae5090e 0xe6c3ac8baf193a 0x1aa3accc9b030a)) (q (w 0x17ea542c28b10ca 0x121c6014ca18ae2 0x143454285930cde 0x6141bc8c3d16c2) (w 0x1652337c7590736 0x1d645f7822d0cd6 0x2dcc446871d0736 0x2a163ac839b030a))) (q (q (w 0x327a601cc3110a9 0x2a1464d853d0a6a 0xcfc2cc4c3d975e 0x6146528a870a26) (w 0x2a1464d847f0736 0x30f43378baf0eb2 0xe6e5a782de830b 0x191a337c925105d)) (q (w 0x26c442b475998b2 0x3c63a4a859096 0x30f65c780130022 0x1f52604c28b1811) (w 0x270640887ff1382 0x445c7800f1651 0x326e18d82dc98eb 0x2062651c1af00d5)))) (q (q (q (w 0x36c3d74a7b94f6 0x329e18c82dc994b 0x32a63fc85a10ff5 0x17ea655c33f0a29) (w 0x8b42ca85990876 0x179c2ca4cad989e 0x17c44eb4caf845a 0x22243fc49d78a7a)) (q (w 0x15d41eb4cb18f9e 0x21544ae885a9967 0xe4c29e801292bb 0x212c4768850996b) (w 0x32e64768828996f 0xf5a597c38d165d 0x14cc2444cbb8ae2 0x192c46a8992997b))) (q (q (w 0x33063308620997f 0x4ec00785ef0542 0x144c4388b1b0a1a 0xf5c2bf805108ba) (w 0x26c441f4cc3950e 0x331e038897e998b 0x2702664c50d193a 0x1f543ff83070702)) (q (w 0x2e4a4e0c81110ae 0xef46624cc99992 0x14d461b4ccb9382 0x3336007813a986f) (w 0x30f629e853f1879 0x30dc31785751995 0x245c6618409080a 0x333e0dd87ea9997))))) (q (q (q (q (w 0x2d7c2868cc71839 0x331e4fd855e983b 0x334620484050aa1 0x334e1828c730fb1) (w 0x208266acccb18f5 0x7f417a4cd79192 0x329e2bf8319194e 0x31aa500c2b31401)) (q (w 0x332c423417f82fe 0x2e72665ccd511fe 0x235c4104987930e 0x335663582de973b) (w 0x27c66cca3500d1 0x336e2878c9d0bee 0x198431082790499 0x10d41bc84d319b6))) (q (q (w 0x332c2f385930b2a 0x330c2ba84050812 0x330e5cc8562849b 0x2f045268a7d0f01) (w 0x2f0a53ec00f149e 0x144c4f08bc3802a 0x144029850d19bb 0x144a66fc3db06f2)) (q (w 0x1c72670c50d02fe 0x32c0618055146a 0x8dc060806a99c7 0x29f45c74ce580aa) (w 0x8c4672822719cf 0x132a672c59519c6 0x10ec1ea8ce50bd6 0x93466f84d319c2)))) (q (q (q (w 0x3396665857f0812 0x14dc6718a791985 0x6ba53cc3bd19b6 0x330e0e288df91be) (w 0x17dc04f806918a6 0x338e1ea850f19a2 0x1dac0658cc300a9 0x338c29b8c530186)) (q (w 0x29e42ea85910c16 0xf542698ce119ca 0x332c2bf840919be 0xde42c9424d849a) (w 0x4d466c805494f3 0x33646174ce38256 0x143c0c185370146 0x298c21a806f19c6))) (q (q (w 0x116466e8c8699b3 0x32cc2ba805100a6 0x936665824d19cb 0x1652674c1830145) (w 0xd5419c4ceb8462 0xdd41288bc899db 0xf5426988b702ba 0x1dc32d860b14f2)) (q (w 0x332c2bf8409049a 0x15ec126cccb19ca 0x14dc299801094f3 0x1206240897e9997) (w 0xb7a672cc5912bd 0x1f8a104c2db0412 0x71c16c4cef9616 0x33ce1268ce499e3))))))) (q (q (q (q (q (q (w 0x1a467ac1c111bd 0x17dc04f85d50b22 0xf542698c9d19b6 0x9342bc84091726) (w 0x33cc287850d14f2 0x33de09a806894f3 0x33e62f982270b29 0x337267dc1c1035d)) (q (w 0xf6c1bc805100a6 0x2e3c0088b2899bb 0x33f6675806a9653 0x2ca60608b290be6) (w 0x1fec3f382ff0599 0xef467c8c7499ff 0xef42698b2900aa 0x29e429f8cdd07aa))) (q (q (w 0x1024200840513ae 0x10061268cf30af2 0x257253cc3bd12b9 0x100612683bd0802) (w 0xde42a981751939 0x14342878409080a 0x1662594c535190e 0x194a66ec593050a)) (q (w 0x2bec3dd4cf38cc2 0xef46798c569a03 0x340e2008cc9049a 0x1a22682c32b0e99) (w 0x337c3298c9d0cc2 0x337e6818401049a 0x20c44008afb0f7d 0x20b468087fc9a0f)))) (q (q (q (w 0x144c5e1813a9a03 0xf6c1bc805100a6 0xbdc4f84bc39a06 0x15ec5e48b8d041a) (w 0x103412b825b04a2 0x10d45438055116e 0x134c0528ce102ba 0x32741a485470a66)) (q (w 0x2ca45e1865b0ca6 0x10041268d0319be 0x14fc32f8cda9653 0x194c038897f086a) (w 0xde4543840909a6 0x2f0e2008b2914c6 0x1a2429b8acd0a1d 0x102420286531786))) (q (q (w 0x9345948a63150e 0xacc3fe424d8802 0x13240a784c48803 0x2ca61c087f2959b) (w 0x6fa5e1c3810ff5 0x157c2d98bff97fe 0x255c2864cdb8ac6 0x1f4c3a087fc92af)) (q (w 0x1ac11b4cdf901e 0x1fc2681c04f025e 0xf9c47c4d0991ae 0x6c02181449a17) (w 0x445e08b8f15f2 0x179c3384d0d949a 0x1fec4c887f89a1f 0x33e402a4d118fe2))))) (q (q (q (q (w 0x338a689c00f025e 0x143c22c897f0bce 0x2c6e29f80711636 0x88a68ac12b00a9) (w 0x9be19c833504de 0x143c289853d12fd 0x2e3465185fa9a2f 0x14cc2864ca38b2a)) (q (w 0xd4c2924d198876 0x347618c82d89a37 0x328a68fc30d0fd9 0x10ec0064d218462) (w 0x348e06384d2801b 0x182c692c60d0aad 0x14dc2878ce302ea 0x34a625488309a4f))) (q (q (w 0x2dda0bdc17b0a21 0x3246409885b1922 0x204a0bdc18302f5 0x2ec43f341839482) (w 0xcc50c82f49483 0x34ae0a583a89763 0x3432696c4e916bd 0x22c44064d0d80d2)) (q (w 0x192c32389930b42 0x1d043f94d2f9846 0xc840674d318f92 0x932699c2df05b2) (w 0x1d044004d358c56 0x31aa69bc8130fae 0x1bbc4bf8d3980e2 0x250c3ec4d3b99c2)))) (q (q (q (w 0x18ec16e4d3d8f82 0x324e64988309a7f 0x15c453ccd3514f1 0x2b1269ac24d07b2) (w 0x33842694d418c66 0x351654386391a87 0x35123b9c0730ee5 0x93469a8a790ae2)) (q (w 0x3a60bd80e894f3 0x194a0bdc9350f89 0x93453c8d358c66 0x164c66e85fa849b) (w 0x30662f38c1894f3 0x24b262acc550021 0x14d42864d458bae 0x31540f184ca9a8f))) (q (q (w 0x4dc29b85109a93 0x17d465e8d489a97 0x351c38e8b530386 0x31841ee8b610af6) (w 0x318612683791a96 0x1bf4011872d15cd 0x1aac02586a70c52 0x158c29184c90372)) (q (w 0x10c39389250952 0x2d4c5e88737004a 0x8e19684ff0b02 0x6e638d89b10e4d) (w 0xf740118c371871 0x352c63083d90aea 0x2e045b083db088a 0xef412682bf06f2)))))) (q (q (q (q (q (w 0x1b40348c748047 0x2d4c6244bd180d6 0xde45b083bd17a2 0x3302630c24d1702) (w 0x442f78c5504f6 0x2c6c28685630362 0x318439183dd10e2 0xde41de8b610046)) (q (w 0x17f46174d49849a 0x31522fec07100de 0x18826a6c01103d2 0x4462a89f704f6) (w 0x30bc2438b929a9f 0x17f43438d4f00e6 0x14c4b18b8116a6 0xef45b083db0e46))) (q (q (w 0x8c63085751a92 0x9341ee83d906f2 0x1c745a989588047 0x15dc5b08b810c56) (w 0xde41ec80230ae2 0x43416c4023849a 0x10241ec43dd85be 0x14d464c40238046)) (q (w 0xd0411682290e3a 0x15e41ea8b4f00aa 0x1c721ecc0c30196 0x2d3c02a83410452) (w 0x10141ea8c37090f 0x134c1ec80c30196 0xd0416a820c8bfb 0x4411781e30542)))) (q (q (q (w 0xc645d846878386 0x1bc44cd80db0e66 0x14cc343871700d6 0xf46438a630a56) (w 0xf642fe8a870afe 0x61426980c316be 0x1521ecc023049a 0xf545e88b4f17a6)) (q (w 0x6e22fec3bd0af2 0x1541a08229045a 0x30ec34341b9969e 0xf42bf8a630bfa) (w 0x30c0dc845907aa 0x2e045af84d30196 0x93401183bd030a 0x1c6c60c876a8d0f))) (q (q (w 0x143434387271362 0x17f40dc805308b2 0x9345c08185077a 0x8c26980c30196) (w 0x351c31841b987b2 0x2a1c5b080e9194e 0x6e420484cd1a5a 0x3a60c28023049a)) (q (w 0x258c2bf8b8309f9 0x6e420484cd01d2 0x121a074c023077a 0x11746a041b987aa) (w 0x34b412681b907ae 0x30c06581850c56 0x8c07484e709a6 0x32c31581b887b3))))) (q (q (q (q (w 0x2d4c61c41b98186 0x134c0dc8a870c56 0x9340118b81030a 0x18ac3b580e9077a) (w 0x3a40c281b9190e 0x134c06183d9049a 0x8e07486390046 0x26f2074c235068d)) (q (w 0x251c3f541b986ba 0x81c14643d98faa 0x121e66787d4840f 0x1bb20fec1fd0519) (w 0x20022fec70d126a 0x2bb43df46879276 0x1bc611481ae8ddb 0x1cf2399c3bd18f1))) (q (q (w 0x1f943e787f90376 0x12d455b476b9096 0x258e5b0871c92b3 0x2fbc55bc36d0cb5) (w 0x4c402a4b93849a 0x2ec6286850f08b2 0x25fc11480731889 0x353a5e9c50d1762)) (q (w 0x14f429a866118fa 0x2c6e1268b1b17a6 0x1cca5e9c533108d 0x1cce64c899f16c2) (w 0x1ac1de89171879 0x32644cf8b610e66 0x267c5b0871d049a 0x3122399c24d1932)))) (q (q (q (w 0x2ec4114834106da 0x23b43db4c2f877a 0x34044598cb9118a 0x18bc0508c1f022a) (w 0x1540cd83d501a2 0xd041a48ce506da 0x14f429a8011045e 0x10242068c2f0a56)) (q (w 0x8c0c283bd0af2 0x4c409b8733002a 0x2c6a068c24d1a2e 0x6145d882291746) (w 0x26c43b54115849a 0xa7c14681e91866 0x8bc1a0834906fa 0x4c41de8c3d0bde))) (q (q (w 0x61408a89171a2e 0x34412687330046 0x78c150828c822b 0x21c400885ef045e) (w 0x34408a8575150e 0x9340c28d17026e 0x81c6a640d18e66 0x14cc008863103c6)) (q (w 0x17d42bd833d1856 0x267c531851319ca 0x93439980d1185e 0x456672865b030a) (w 0x1fa4425889910ad 0x81e61a8c3283d3 0x15d4114834106da 0x6141de8c871762)))))))) (q (q (q (q (q (q (q (w 0x45412687330046 0x8c1de8206881b 0x18c62d2883e8beb 0x267c289813106f9) (w 0x14c011824d081a 0x17d608a85f51966 0x442998cc510b5 0xef42fa8341045e)) (q (w 0x298c0688733030a 0x17d6126840d133e 0x34401183bd15a9 0x2c04b88ea9167) (w 0x266c53988d71122 0x14ac2a088c108ca 0x23ae41187750f4e 0x23aa58dc1e30519))) (q (q (w 0xd245ea88591a3e 0x22cc0f785750cb6 0x10344cf8a630bea 0x1ccc0cf824d0046) (w 0x42068c11501a2 0x96c2fe8a0513ee 0x6141de8341111a 0x143c09b850d0876)) (q (w 0x3441268bef045a 0x2d3463a41158046 0x223412d8ca3026e 0x32cc1a0822d026e) (w 0x116421d822d022a 0x14342878bef1726 0x3441268185077a 0x4e4598847e822b)))) (q (q (q (w 0xcf42cc440d8a7e 0x33a423f45f58a26 0x8cc02a815d0e3a 0x142c0748347045a) (w 0x142c1a147338bea 0x164a475c9631167 0x61447585e71166 0x26bc08a80d1049a)) (q (w 0x258e068824d030a 0x5742fe8cd908fd 0x8b4119859100aa 0x27de2fa850b068e) (w 0x2f844fb840d0bf9 0x17f61de85f508b2 0x27de5a9850b01d1 0x8c2bf84050bf9))) (q (q (w 0x934068811513ee 0x1c722fec963030a 0x144c19e85970bce 0x17f4659845916c2) (w 0x34408a89f712c6 0x4522fec185049a 0x22ce0c2824d1166 0x164c332865917a1)) (q (w 0x344598b6114f2 0x34408a89f7077a 0x22ce2fe8185049a 0x27dc399840d17a1) (w 0xef42fa845917c2 0x61408a85fd1166 0x23aa068c0d1049a 0x18ac0c2824d135e))))) (q (q (q (q (w 0x3284543411581a2 0x4544e68bee8bfb 0x2b5a08ac24d030a 0x2a1c20484d302ba) (w 0x934011850b06f2 0x45412685f5030a 0x1652011c0d11a6a 0x348421d806b0bfa)) (q (w 0x18ac22c8cbb0876 0x2fbc09b833d04b6 0x8c446850d0a1e 0x31ec068824d022a) (w 0x34469a80d10c56 0x3466e80128047 0x34663d800d94c6 0xd0208ac023076e))) (q (q (w 0xc14430424d844a 0x8940fe82608beb 0x206c49c88288bfb 0x21860f3828c8e67) (w 0x15fc02a829d1981 0x22ce2f783d107a6 0x17bc02a829f1981 0x258e4d8873291d7)) (q (w 0x258c41784a91739 0xef445988eb079e 0x14f40098c7d0a56 0x3408a853514c6) (w 0x8c1db85130262 0x8c1db800d19ca 0x22cc55b80549167 0x8c1db85130262)))) (q (q (q (w 0x2f4c5ea854091d7 0x8c1db88b314c6 0x196c1e98bde92c7 0x1f7c0dd87c8939b) (w 0xf3c4b1857893ef 0x17f2475c02311d6 0xdb414e86590cca 0x15e42bd83cf00aa)) (q (w 0x23ac29e801317b6 0x4c44598a63030a 0x61601183b70a26 0xa7632285a51405) (w 0xf3e34682bb1239 0x341de8cc51089 0x45429a8023076e 0x192c22a8648822b))) (q (q (w 0x298c3a1865a8bfb 0x5c0c281150a26 0x155a08ac023076e 0x6161308bf10c32) (w 0x143230cc74319a9 0x45601183b7022a 0xedc08a862b01a1 0x247c41740238046)) (q (w 0x8a068c8110ffe 0x1f92011c1151a6a 0x22c4404411591aa 0x1f1c3a087f09167) (w 0x310440047c79006 0x33ea475c7d7109e 0x233c38d496383c6 0x179c4324b4d8036)))))) (q (q (q (q (q (w 0x2e8e12b828c9727 0x1fca5e9c9251051 0x34ca5efc7c903b2 0xd743f44c2b969e) (w 0x30ee2f78670985f 0x24d63e989350fd1 0x318600981370a29 0xdf263cc3071111)) (q (w 0x31e43f54c7b84b6 0x31f63ea88570ffe 0xd0c1a282830471 0x328e21b80129943) (w 0x13f2653c43700d9 0x32ce26784d70192 0x26da65cc5ad10fd 0x17ac58349b7989e))) (q (q (w 0x32ee2548966960f 0x1552660c00f1499 0x133a207c557081e 0x1524a5c4d71296) (w 0x143c28681310862 0x165414485fa999f 0x2d4c11a81af0876 0x33565a783428513)) (q (w 0x1e02658ccb10fc9 0x2be45268a4f18f2 0x21c66538870949b 0xdfc1c983951499) (w 0x11fe23f888c949b 0xe441c9800f1499 0x112c2494a4d872a 0x1a7438283fb07fa)))) (q (q (q (w 0x31e606584d687f7 0x218a018c0e50061 0x14dc287486389da 0x5ac049886a994f) (w 0x2e6e1598c8d1736 0x1eaa66cc0c309ad 0x1aa66ec313062a 0x2e942864ce98862)) (q (w 0x290c37b83cc974b 0x13b452e46f78096 0x662680c4cf09ae 0x133a68bc17502a6) (w 0x11bc58e4c1d983a 0x301e3408c069a43 0x6aa60ec4e51839 0x25140114d35849e))) (q (q (w 0x13942674d41877a 0x241e1b289069a8f 0x1da6a4c43508c5 0xac2b54d4d8d02) (w 0x1dec325402b805a 0x16fc6a4477b86c2 0x354611680549a9f 0x19bc6a9c4550abd)) (q (w 0x353a337c82f0796 0x24926a7c5bf0046 0x4c46a84d5588aa 0x35465a783430682) (w 0x196a6abc2790b2d 0x12742314d59916e 0x11a42b34d5b886a 0x293e0078a4e9abb))))) (q (q (q (q (w 0x31426afc22d0b29 0x2dcc66c84d719c6 0x1f41d34c518a1e 0xf542314d6180f6) (w 0x358e2df8435093a 0x312e63c80cb1895 0x35963ed89470f89 0x1c7a100c22b0401)) (q (w 0x203a605ca051816 0x22dc32b4d6796ee 0x8b40e382609ad3 0x1526b5c3670546) (w 0x10d45a94bad975a 0x35be0ad85569adb 0x35c641088cd105d 0x20ba6b9c09f05bd))) (q (q (w 0x2f1a4aac82112aa 0x143c5b98d2718d6 0x254c3f14d2780a6 0x17ac67549539012) (w 0x2ff600c8bfc9aeb 0x35d600f8d750021 0x143421a85f709ad 0x54c2874d778a1e)) (q (w 0x2a1c26b4d798aae 0x11026bec1551af7 0x9c3984d7f80da 0x231434986a10e02) (w 0x206c41483c90a46 0x16942dc86450f32 0x1cc63c68524804f 0x1432462cccf0e35)))) (q (q (q (w 0xd9c6784d8188b6 0x35ae2e08d6a9b07 0x36163088d79139d 0x26626a7c49f1a9d) (w 0xf9c1fe499987ce 0x15121fec07f00f2 0x273c02a8c510546 0x361e26784d70196)) (q (w 0x1c7c4e7843d15c5 0x133a571ca051816 0x9b42c54d8989fa 0x362e24f862084db) (w 0x120a6c6c015019d 0x6626c7c9cf0bd6 0x103c2a8817509e6 0x1bbc26b4d918942))) (q (q (w 0x194c45d897d02ae 0x365632b8d9380ee 0x22ea6cbc2830685 0x191a6b7c6111ade) (w 0x35d26ccc85b13d2 0xd140be8131139e 0x2dcc38e8235135e 0x178421349af911a)) (q (w 0x69411085850b12 0xf0c25e86290ac2 0x148442789e91872 0x23344114d9b90b6) (w 0x20c442d89e90aea 0x1f5c60a8d9a9b3b 0x1ae437c8d9d109e 0x13fc41885210d4e))))))) (q (q (q (q (q (q (w 0x366442d832d0f4e 0x149448688229b37 0x12ec3d384ff183a 0x36760d18ba0983b) (w 0x1fb46cd8c1d108d 0x19240a8835f10da 0x26bc6cc885b13d2 0xf0c1f483b2935f)) (q (w 0xaec15c842b0d1a 0x13fc694891d1156 0x1a9c37c88310eea 0x23cc3d38831124e) (w 0x2ddc2dd85b906a2 0x35da1d9c85b1026 0xecc42380231a4e 0x204c5bb859d13d2))) (q (q (w 0x35d2215c85b135e 0x2dcc446871d162e 0x216c1a488f3109e 0x26bc12f8bee935f) (w 0x216c1a488f3109e 0xb5c46f871c935f 0x135c66c85d50b22 0x2dcc286802318a2)) (q (w 0xecc1bb86490b3a 0x23cc42789af18c6 0xece42d842b0692 0x10ae5c0860f168d) (w 0x237e32b860f0cb5 0x2f5442349af8766 0xae43464c1d8766 0xf0c25e86290576)))) (q (q (q (w 0xecc60388469a4f 0x18a425f84ac9aef 0xab43ba87a7109e 0x353442344ad9026) (w 0x15d44118831095a 0x350458484d70fda 0xc3c16687d7014a 0x35dc3f68d1f055a)) (q (w 0x3074409834910b2 0x2e821d9c3b3135e 0x26c439644ad8bc6 0x1a9c37c8d270d1a) (w 0xae415d8b230a46 0x26b4460472d8c52 0x13b45af48c18ac2 0x142c0988d8e935b))) (q (q (w 0x353c1198345175a 0x18a404a863c935f 0x1dd43d389e9124e 0x130c15e4ba19646) (w 0x1e9c3f68ad511a6 0x1f5c42c83130eea 0x2d3c4d742bd9646 0xfa45d08d4f057a)) (q (w 0x20c4694893109ba 0x14dc26587d70a56 0x211c42d8d470a66 0xaf62bf83b31a82) (w 0x1cb24d7c9cb1371 0x1e9c27f88311a52 0x211c6a388130eea 0x192c32485bb1a82))))) (q (q (q (q (w 0x204c42d857f06a2 0xc6446042bd857a 0x151406d859d1002 0x34b426787bf007a) (w 0x1cb61ae80668a8b 0x34a42a287ed1a3e 0x350446b85d50c4e 0x216c295899b0ace)) (q (w 0x15d441183e710b2 0x14cc29b84cb0542 0x224215ec2bd0766 0x294c2cb45458bc2) (w 0xaf442348c18c42 0xc245a38812857b 0xc2660387ed0d02 0x1f5a4dcc97d0ca5))) (q (q (w 0xc2615e88470612 0xecc418852b1271 0x272e18485751046 0x1a0418485751965) (w 0x237c6c9860f0046 0x235a529c2bd1396 0x1fb468f80670c4e 0x364c307802314a6)) (q (w 0x21644e588df0692 0x208c15e83b30a56 0xb6a15ec3090aea 0x2b12184c15902b6) (w 0x134c26780cb080a 0x6ba1d9c4e51a5a 0x1c2429349cb846a 0x33c402a4a538096)))) (q (q (q (w 0xb1e163856295ab 0xb0c2288b050a49 0x6f4324864706ca 0x1b040df4b058fda) (w 0xd7c35581a51743 0x307632489270c52 0xecc4188d291646 0x15e42bd81ef0d0a)) (q (w 0x215445a85af0f4e 0x2c1415f885b057a 0x1e9c27f895d116a 0xaf442a885b0b5e) (w 0x1d245f743b3908e 0x31fc06288748d0b 0x126c6a4495d8cb6 0x2ee445b8651160b))) (q (q (w 0x3140cb89d29a4f 0x196a4e9c4f3063a 0x349e43a80231a4e 0x35de21684310069) (w 0x1b4c288858f035d 0xb7c10280bf02aa 0x1446ac837305b2 0x3474683852b16e6)) (q (w 0x27226c7c87b06e6 0x309e61380150272 0x349a5b7cb6f16a9 0x349e5dc868913a6) (w 0x8326c9c8750cb5 0x13b42674d9983ca 0x367e20f8b549b37 0x1bba6d0c22d16d5)))))) (q (q (q (q (q (w 0x221c32b4da394ba 0x126c6cf84629b4b 0x8c5828c249b3f 0x36a624d84149b4f) (w 0x116c6d5cce109ad 0x194c1b588b708c2 0x5940c84dad8cae 0x1c2429389249b5f)) (q (w 0x2a5c39785b10096 0x28cc58489f10156 0x204c156834b11ba 0x1e9c32184ff1b4e) (w 0x347c6a388310eea 0x8c5828d590fda 0xd2c4f840ab90aa 0x312c6c745279026))) (q (q (w 0x21d42ce857b1a4e 0xaf42bc88590156 0xac417247098766 0x35046a38831152e) (w 0x21d40a087090fda 0xecc2bc80ab0b3a 0xaf442c87750f4e 0x175c6cf8d588157)) (q (w 0x2cb40f042e5909e 0x124437f86b10d66 0x18144a8829308d2 0x180c0db83cb0e13) (w 0x1fb42b088ed0ad2 0x8c6a3883105ca 0x167c3ba87a707ea 0x309a172c84f0bae)))) (q (q (q (w 0x167c1b585610362 0x27c64d08855109e 0xaec4558a11084d 0x248c31489e7034a) (w 0x34a462b83cb0786 0x2154427859f0eea 0x13fc4f888131062 0x279c5468d4693cf)) (q (w 0x1c224f3c84f10aa 0x15a430181b70896 0x279c3f6856111da 0x213c2cf85d705ca) (w 0xfd42bd81ef0156 0x1dd43d383b30af2 0x2ae42382bd10aa 0x99e2b482670c09))) (q (q (w 0x31c5b242bd8bbe 0xece63684ce85cb 0x143c671833f0731 0x313c2ca843d0e13) (w 0x1dd63178671177e 0x361433d85e70a6a 0x2ac29a867b1a9e 0xb84317832a93cf)) (q (w 0x284633a8bb893e3 0x179c60c822d182d 0x10f43914b058156 0x164c11a847f184f) (w 0x35445d68b31072a 0x2c14028804f0262 0x2c164f380ab0bce 0x1c26336862f0e11))))) (q (q (q (q (w 0x35cc007853f0a1d 0x93c636c43d0e46 0x16542c98cf904a2 0x15451a89e7003e) (w 0x179c011857f1ab6 0x18bc3f94d278156 0x33e41288c6c9ae7 0x71c00f85950b26)) (q (w 0x349c60c85e7146a 0x2012636c9e70156 0x34c07289311a62 0x1ac287852b0146) (w 0x31402782371a06 0x14fc671850e9a4f 0x1446938d319aea 0x179c2ca8b0517fa))) (q (q (w 0x349e636804f0156 0x1c8c05f862f1a09 0x279c6938d310156 0x31b40278bfd00a2) (w 0x349e05585e7160a 0x34c4988aa309c5 0x1c8c28780a30a56 0x34c439180bf1a06)) (q (w 0x2ff42ca8d270aea 0x2c146368051009e 0x2a8e4f380ab0bce 0xcaa582c53f0ce1) (w 0x6ac35a82df018a 0xda40988bad117e 0x6ae2df85c1139e 0x270426f8b77187d)))) (q (q (q (w 0x143c06980e50a56 0x314391812f0146 0x144c0ab82de81cb 0x39606280e5087a) (w 0x22fe20a88730069 0x55c4f84bad87b6 0x2eb421e8ce10a26 0x724072804109f2)) (q (w 0x19b4146801081cb 0xb7a4f8c50f0a7e 0x2ff60628bad90f6 0x2ff402084f9117d) (w 0x18bc4e086490692 0x6ac072801907b6 0x273c308859d0afe 0x279c55185bf0b82))) (q (q (w 0x2fba072c0ab1422 0xf6e6a881ab8cda 0x338227cc0c518fd 0x2fe10480bf184e) (w 0x554102858f13e1 0x70c16f86b519c2 0x2fc00c83ef13ae 0xf6c6b886490692)) (q (w 0x184c2ce80e50aea 0x16fc2e089cf0c22 0x28444f385e71546 0x93c5ec40bf8156) (w 0x179c533862f0b2a 0x152072c0ab017e 0x15fc6b180e51896 0x361c65940e5817e)))))))))) (q (q (q (q (q (w 0x8262f380551ad6 0x824127c0531831 0x31e42ba80230156 0x39605f802301ca) (w 0x55c29a84f909f9 0x2a1c2bf85130a1a 0x32c63c8c4b09a6 0x2ac05f80e5139e)) (q (w 0x39665780aa817f 0x2dcc2878ce314f9 0x18bc330801f1382 0x14c5f882270bce) (w 0xddc2f38a350396 0x29f2104c0ab01ca 0x270421e8709160a 0x255c00f859519f2))) (q (q (w 0xf6e2f380530c5e 0x39605580e50412 0x179c5e482511235 0x39605580e5009e) (w 0x10f429f853514a9 0x255c00f8b070a1e 0x3940558c190262 0x1d5c3e44209817e)) (q (w 0x18bc4c387f7123a 0x12846bc43ef941a 0x1541f785350cf6 0x15fc01180ab1ab6) (w 0x39605f80e50412 0x1c8a104c00f0e45 0x14f429f840d0026 0x28142ca823317de)))) (q (q (q (w 0x179c33d8caf0cc6 0x6ae65781aa87df 0x14d458380130411 0x2814338853d0a7e) (w 0x2aa0d5c3ef0356 0x35d439142098cc6 0x10f42878ce31a26 0x179c00f8593086a)) (q (w 0x3621e800c803f 0x2ac33d8661003d 0x184e21e8708803f 0x7c29a8d4f0ee9) (w 0x184a384c0ab0bce 0x2efc2ca8c4f086a 0x3062309c5e70ce2 0x2304251822700a2))) (q (q (w 0x1c8c00782a10c42 0x14f429f8d75001a 0x3942ba87090c26 0x7e05585e7003e) (w 0x2fba072c051049d 0xfbc055424f9abe 0x1c2663584d687df 0x2dcc287877599c6)) (q (w 0xfbc01180ab0bce 0x2fc245fc01f1ac6 0x13b40ce48c1844e 0x4bc06084d102be) (w 0x1ac46080551237 0x72c0068ce71ac6 0x22fc29e853f1aea 0x19ec00f80230aea))))) (w 0x19d405f83ef06ee 0x1cb8156 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1842008533760098310),(4,9445872513348911407301),(5,32989107314727),(6,129758144454851),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,5704826902),(15,614091105974102074568885305465),(16,213307940339721),(17,129758010237125),(18,106663500726279),(19,318539524036678144386644618259941218943016),(21,7),(23,106663500726409),(24,873798943896707223),(25,113261375971486),(26,13826056386),(29,145140367032329),(30,13423018121),(32,11275534473),(33,106663500726289),(37,1842014031989407760),(38,4899495972),(42,13691617436),(48,14942214005766452543494),(49,586854610503392973041473765539),(50,28110846098315899857764368),(51,7859195713916340969522),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,562999986905301060),(59,140754468872427),(64,14315182367884989136912),(65,270246767659229204),(66,97318457409704),(67,562980743438311444),(76,10404224894390134603803),(78,65288783480752204265234568),(80,12215083159),(83,270246767524782099),(85,139654621634779),(86,265743167897444377),(87,382836756598431752),(95,9150670557278388314293),(102,810733705035423890),(103,954848893111279762),(104,1135023666813649020),(113,1582161660512826952449269436645382),(114,1148550411903000781),(116,1058450378587398298),(117,100065759912082),(118,100066162573463),(119,1144019320927740062),(127,117111142949015),(138,1053941277240557620),(141,574459190847246546381307134088),(162,4612231016108666576912),(164,34088618950685),(189,837761894231523381),(191,122608030015637),(193,139650460467263),(194,40047780598635121040988910812470214816),(200,1297054836638056472),(204,88521290514584),(205,123156108132508),(206,123156108132504),(213,77077913403062607350030523),(214,102266125508775),(220,68727060914229),(228,94569275629730),(229,5213193359244453401029012465721465),(230,98967590576290),(231,98967590600869),(233,68725584134173),(234,7382310947),(240,10846928735012546469922),(244,1135043461244158072),(245,100067236446375),(246,100067236438178),(249,46734143463449),(250,1024045),(253,30789077336081),(254,589329885639389040764133908645),(256,71335294173754012357468323),(259,1135035761038786628),(260,1157561459314221247),(280,1058459173606678686),(288,562984042241605677),(290,279798025736104219476255440902),(294,855787295844196525),(295,8781713157805322231995),(298,72544109294885952004866184),(307,62129789829167),(308,252231819058356271),(310,54836699256568818684291979652108746791),(311,737844302162181460226912567322),(324,628946084214071726511651848355),(328,252231817850200084),(330,563012083210625065),(333,11216124826914795126824),(334,579412158048347010827167350810),(338,1080978823360118984),(339,131953275027628),(340,131953275027624),(350,7584186415),(355,37386952531989),(370,117111478526105),(382,3136216738748392947737),(388,101167217778845),(389,32988905807891),(391,544968544220520489),(403,1148531167496462499),(425,418867204697006109),(427,68727060521005),(428,279253966779727917),(433,8389042221),(443,138551150198964),(444,14228742341),(453,14905252970223303507998),(461,918837140468826260),(473,1144046262452682965),(477,1058466322244468931),(480,50583239761987),(482,46734412161094),(487,14351949731602201067526),(491,112163609419970),(492,1135006073419169900),(493,2854842515301891620914294421600292844722299048),(494,977384485380456601),(496,4899495958),(503,636376142485895190555299373243),(504,13826064583),(505,1067476271016558792),(509,2271823016320594566124354790293510),(510,598033),(511,1148524568480202806),(512,1116992771199557683),(518,9408897946114548261011),(519,9445782428162425692320),(533,1139543212513779893),(543,981897982089142466),(573,8560293671679284551816),(575,986391134409572499),(576,131407344656581),(577,8781713157803979694253),(579,1135006073419169829),(584,1513254010252525640),(585,1513271052884099148),(593,1008921229322191048),(594,1080987069898670284),(595,9187383865151929393302),(598,2251612408145473081609503318966288),(599,5704704019),(603,1787979085415464966),(608,9408713264989821378611),(613,139651802579102),(635,1153058407294771353),(636,846776247090651289),(658,28110846098317549125206032),(659,9371783757934948163604),(674,33551639394805548035792912),(709,99740438883837766401540138),(710,117111478493331),(723,7181344845),(739,1139543212782231733),(741,138554573168874),(742,1071985916682657962),(762,100066833408057),(763,112161730027669),(766,8389238844),(777,77380661380311127393288411),(780,6863004037123065208978),(792,128657893859437),(798,267418020511369698041284132870),(799,9187528011130492027040),(807,8389361709),(810,16711622709),(814,1139543212715417788),(823,138552693194829),(828,28110846098317549125148688),(834,8781708647058667815099),(835,139650191212597),(838,1751936541212688390),(839,68726658080841),(840,1769950939722170374),(841,1769956437951479824),(842,1787965338231652358),(843,1805979736741134342),(844,1823994135250616326),(845,1805985234970443792),(846,15089787958356128956422),(849,3252489),(850,3318025),(851,1747438439814627344),(852,193141617416390630498019442694),(853,1783467236833591312),(854,14794640053176776130566),(855,1823999633479925776),(856,3186983),(857,14351918195407746891782),(858,1067465274222354596),(859,14610172612439680614406),(860,3186987),(861,2367765),(862,8389533756),(863,3252501),(864,3252517),(866,3187055),(867,3186971),(868,3219739),(873,76473302905768810835624082),(875,279253966913945619),(877,3252519),(879,873800593164091450),(881,17614096474918247351157474233877225490),(886,1143997873739341879),(887,128657558904986),(888,842268249215500451),(890,3252549),(891,232758117632092795206830882832),(892,3187019),(900,959374485252980891),(902,873797294629208116),(904,188186834760201105790816354310),(907,900826588974825544),(909,1053948976305422442),(910,139650997174418),(911,1116999371088609400),(912,369325957850538004),(913,123158322757778),(914,30789480030244),(915,1135013769598091388),(916,12961514585457818947677277351336607750),(917,5503574038),(918,7859195749650468872242),(919,210470662604424519479910858758),(920,64076499939343207288373276),(921,1053958874459881566),(922,140204713017569),(923,954869784503271508),(924,14462675240287337824262),(925,10773384958046126833704),(926,544968543952085028),(927,7248125993),(928,3959873577),(929,851282594758877330),(931,1652862847639846928),(932,130857655943341),(933,508939747201572905),(934,828761848514101396),(935,959367887847751827),(936,562982392772861993),(937,9298240007917838893258),(939,30790016974889),(940,1135039063197196380),(942,76171182144862936817508547),(943,1071986469458288813),(945,981884784526180375),(947,128657893761135),(949,74962034712087604405026876),(951,131954080358574),(953,139653010940079),(954,39549320105165724025092759233960034459),(955,139650191917126),(957,68723637944349),(960,927840490963058740),(962,101167217483883),(965,116561924382917),(967,878300893853974677),(969,981897980142665818),(971,34088551882777),(974,16980082756),(976,14497259541),(978,544969643463589910),(980,7382491183),(995,900822192270671944),(1070,100067638714425),(1071,846776796510625849),(1072,71938096854073946102120617),(1073,959377234703327385),(1074,1071986469458452675),(1075,14462598659850004201478),(1076,193138595101796557928137883654),(1077,23576488700422420563116048),(1078,8389492789),(1079,8389533749),(1080,1148538315395580050),(1081,140203504918735),(1082,139104127639708),(1083,2761003),(1084,2761035),(1085,1351788),(1086,64382716206256697879199880),(1087,188186834870868059434191552518),(1088,1008926177526521949),(1089,7584178214),(1090,1071985916615409820),(1091,1139541013624758459),(1092,279253966913970217),(1093,279253966913945625),(1094,122060489056403),(1095,986391685037809818),(1096,2877989343313283702800),(1097,140754468577483),(1098,130306826412186),(1099,130305752391836),(1100,8389484597),(1101,68726859587658),(1102,62129789820970),(1103,1342104578082299938),(1104,6107602994),(1105,5704851492),(1106,131957099831405),(1107,6308905039),(1108,745551),(1109,671823),(1110,7010587006258583486614),(1111,1058467972921286810),(1112,8389361723),(1113,123157785583708),(1114,8389533732),(1115,139101912670389),(1116,118761551667401),(1117,139104396091548),(1118,113262516822174),(1120,636374026644336399428430962852),(1121,8389533788),(1122,579423041849062752555961041002),(1123,8389533755),(1124,901193),(1125,15905357860),(1126,7248453705),(1127,68727060914268),(1128,3136216739298148761625),(1129,8389361717),(1130,8389484636),(1131,6308905033),(1132,62129588314185),(1133,1941540),(1134,66524413337636),(1135,139104396058812),(1136,32439284441120),(1137,279253966913970198),(1138,252231819259592729),(1139,45084674809881),(1140,13355335702),(1141,1144042960427745393),(1142,7584178244),(1143,252231817850200072),(1144,5503410231),(1145,8389484604),(1146,101167217803285),(1147,7248453709),(1148,4698071081),(1149,7248076835),(1150,14295400517),(1151,139104396083425),(1152,139104395993197),(1153,265743168031834134),(1154,68726658138172),(1155,68725181423645),(1156,1751945887061524486),(1157,4899495944),(1158,8389238857),(1159,959370086870974617),(1160,14295400556),(1161,1957926),(1162,32439351566358),(1163,140204713058540),(1164,6174711828),(1165,4543802033337897539930116559446163),(1166,696370),(1167,5704736823),(1168,8389484580),(1169,7584178212),(1170,6174711876),(1171,8389304349),(1172,562980743304069161),(1173,50583239802953),(1174,62129789829161),(1175,51682549882905),(1176,6308929558),(1177,508937546970218504),(1178,1116991674909655108),(1179,5503377443),(1180,6308929609),(1181,5503377461),(1182,279255616047169562),(1183,7382425635),(1184,270246767524986921),(1185,7382425641),(1186,1941572),(1187,7248191529),(1188,118761551200325),(1189,7859218306689590853778),(1190,959370086870974611),(1191,32989040255012),(1192,7584178246),(1193,1008908583192993884),(1194,1135023667752697948),(1196,216059605172230),(1197,51683153862681),(1198,9335110950575706284185),(1199,1613932),(1200,51682549948447),(1201,788225053955530915),(1202,1957961),(1203,5503524886),(1204,193138595692191461224688517126),(1205,24483441382610166218039332),(1206,6308978761),(1207,745522),(1208,6107357237),(1209,68727060734025),(1210,544969643463712790),(1211,62129655382057),(1212,7583670308),(1213,270248416993779748),(1214,1139543212782231701),(1215,128656686538949),(1216,5503410229),(1217,9445872513348911407290),(1218,9408956492909703970936),(1219,102266796671027),(1220,130305551278274),(1221,77380661380308926557708457),(1222,265743168031834150),(1223,32439351566374),(1224,7584178249),(1225,1053944575775555645),(1226,112712626946228),(1227,51682550095951),(1228,51681945903129),(1229,6308831254),(1230,140754468716763),(1231,128657827389637),(1232,131957302050973),(1233,855785096552431639),(1234,119860995194963),(1235,1080980467190964308),(1236,12684599404),(1237,116561655218260),(1238,117111478722713),(1239,170155141896066387447942451470395689435152),(1240,8389484612),(1241,70729171056983362311127202),(1242,104466155388989),(1243,1062978717293699247),(1244,1153060609002545301),(1245,9445818464106941358256),(1246,68727060914236),(1247,6308978758),(1248,9298276008123998470268),(1249,562980743304069149),(1250,499930348655099951),(1251,68725651185693),(1252,8744810636617775857818),(1253,1058448727910678691),(1254,76473265913203121821540508),(1255,132507057873052),(1256,122608164495519),(1257,8301940156211544694937),(1258,252231819259592726),(1260,70125667467947571359850649),(1261,1071986469458632911),(1262,129207516225743),(1263,1135019818724262044),(1264,1004404981955256466),(1265,8633891473697612832933),(1266,62129655603274),(1268,139653681225837),(1269,139653681225796),(1270,14966907074),(1271,122607761555607),(1273,1085498367852232860),(1274,8892402629444485013660),(1275,954862088324022309),(1276,5704704053),(1277,1053942376752324662),(1278,8633950013894020800572),(1279,72846562344929316084162736),(1280,32989308706842),(1281,70729023113665776215015450),(1282,1071985916682657955),(1283,562982392772878384),(1284,279255616248537126),(1285,819754099503210553),(1286,98967321780281),(1287,5704736821),(1289,32439351566377),(1290,50583239802957),(1291,7181017129),(1292,113261375897751),(1293,1845887460767726324000140757696518),(1294,62129789599785),(1295,544997681480040489),(1296,23576488637372025779929104),(1297,1787979083200872454),(1298,136901614280841),(1299,1751946989861617670),(1300,954855485616906293),(1301,1274560478940725264),(1302,59378191736873),(1303,2693476862731758125081),(1304,382836758209249309),(1305,382838407678042141),(1306,1071986469458256035),(1307,59379332751396),(1308,8191340691134322532402),(1309,50583239565331),(1310,1153060606049755323),(1311,17047691318),(1312,8855491096657825472564),(1313,6308798531),(1314,7859195713916542320693),(1315,7449755727),(1316,14315236411080517582864),(1317,6308454419),(1318,77078171513339708974727336),(1319,927837192025522216),(1320,1270064574820999191),(1321,37480131907816965250711568),(1322,1008919579249197214),(1323,7859159740101682217107),(1324,8388976681),(1325,130857723322411),(1326,98966449619093),(1327,130857723322443),(1328,548914),(1329,14698496159),(1330,1260139118661004613611700301475312683729420294),(1332,1053954476615459010),(1333,851211119455780884),(1334,6308929606),(1335,837769598330011700),(1336,14295793685),(1337,6308831299),(1338,68725584339012),(1339,193138595729098448623970156550),(1340,9372026983113165488330),(1341,123158724739140),(1343,959374484850303128),(1344,8191340774156578226328),(1345,32643985853457485873356828),(1346,1135043461243666500),(1347,13624737989),(1348,499930348118155272),(1349,8389533741),(1350,13221372011),(1351,4612172451722599923728),(1352,77379554490087314904653984),(1353,671751),(1354,68727060471849),(1355,32644133314793692962357254),(1356,30789882683409),(1357,1080992565509873716),(1358,7584202769),(1359,62129789821008),(1360,1747441190875791432),(1362,1067457028019355804),(1363,508940846780317743),(1364,508967238280781897),(1365,8389533713),(1366,139104395993276),(1367,423388948615307290),(1368,382836758209249316),(1369,13422329873),(1370,14497259589),(1371,139104060137645),(1372,851279295821291666),(1373,70125667436420724566597785),(1374,252231819058339862),(1375,927837191354384408),(1376,5503361059),(1377,1148521271623344298),(1378,9445746394416664510616),(1379,117570913933355202111471622),(1380,963140926683791400864667795462),(1381,562980742968352793),(1382,46734747664413),(1383,139649251901493),(1384,104466155413658),(1385,562980743304069140),(1386,7527118359970660556956),(1387,9298014799895232479386),(1388,1067456478330593434),(1389,2619644842743326457872),(1390,9445818456959042003104),(1391,13826056389),(1392,72846340934460285912662152),(1393,5030634340744307041609283630415992),(1394,14698537114),(1395,14647097636781285597190),(1396,140754468577477),(1397,75264524574546076341141640),(1398,45084876136473),(1399,76169189644240363620548646),(1400,99515734925349),(1401,138554371817629),(1402,959370087072440473),(1403,7248191533),(1404,927841590474686518),(1405,51682751209497),(1406,8855310942778535420013),(1407,210470662272369615354256818182),(1408,1724175668055703945019708854632454),(1409,9445818456959444754633),(1411,1085497268340482223),(1412,30789882757165),(1413,68726724976693),(1414,4169450580208131653679),(1415,5704753181),(1416,5704523805),(1417,46733405388829),(1418,5704917069),(1419,122060489056415),(1420,140202430914719),(1421,71938096822548198619160739),(1422,12175256455500821782597),(1423,12175351037690066329669),(1424,68726725189709),(1425,8389304397),(1426,698225990808482368784529850389),(1427,68724644552745),(1428,954863182198333499),(1429,140204712927420),(1430,3691421727),(1431,579413671530262612657850040474),(1432,1148547110146531482),(1433,1144045709810909342),(1434,1058450378587496602),(1435,34088618926117),(1436,1148521271623278762),(1437,279253966913945647),(1438,30790016974895),(1439,68725584338964),(1440,1153060608734486709),(1441,68725584339004),(1442,50583239802947),(1443,140754468872379),(1444,5503410211),(1445,1139513522209980564),(1446,72544183126891644503171164),(1447,112162871140533),(1448,918837140670292132),(1449,1062978718233223331),(1450,62129789821002),(1451,1139515171880214698),(1452,837769594638147638),(1453,1071986469458526407),(1454,8560262142083779338376),(1455,118761551470745),(1456,120410080764051),(1457,68726725238869),(1458,117111478493332),(1459,74961665934850261261656211),(1460,68726725238861),(1461,986391685037899923),(1462,59927544922157),(1463,999919521383694443),(1464,7600869301969377796204),(1465,129207516225731),(1466,62129655504975),(1467,8389492795),(1468,1071986469458370723),(1469,28715308981086772334297094),(1470,14647097639530064666630),(1471,139100771754020),(1472,139104060137653),(1473,815244452293714068),(1474,959366237774971033),(1475,810737553594581141),(1476,68723168157732),(1477,7181082669),(1478,131405465313438),(1479,1135020367473262716),(1480,28412782378288932481982480),(1481,9408924974860211888323),(1482,131956429430987),(1483,1080966173539803194),(1484,837768498012176421),(1485,193138595692204972023772143632),(1486,1135017065582411858),(1487,586854611093760847591421329563),(1488,14646949005897947717666),(1489,71938096881094993976311974),(1490,999919522189000811),(1491,14647097645578116849670),(1492,563012079989489709),(1493,122060489089183),(1494,103366240927852),(1495,14698406047),(1496,999919527021469868),(1497,88521290481813),(1498,8670983144969795371167),(1499,7637866384454172639403),(1500,140754468823221),(1501,860289794953273506),(1502,299605065995780472142095843334),(1504,927843789497942074),(1505,1080963973643755579),(1506,626469297404112141561766363294),(1507,1013427027838517396),(1509,123157517500455),(1510,1067456477927940244),(1511,103915929772194),(1512,9298239983723683659844),(1513,1053958868151533636),(1514,139104395993275),(1515,614082641722252133067079876772),(1516,74961259975859206752632996),(1517,140204713058491),(1518,17780270336038497287032725471842402310),(1519,954863187835650087),(1520,139101912670395),(1521,15905824828),(1522,140754468872373),(1523,1121499673456353443),(1524,1053925883809447993),(1525,100065759666233),(1526,8744675525879773077668),(1527,1058467972921122988),(1529,4612095892728226332698),(1530,72846488553457668425375913),(1531,123709353566356),(1532,4464440851152175808532),(1533,103914654646424),(1535,188182603630526434778720469008),(1536,77380144857964063808143528),(1537,1144046258828411005),(1538,7181033510),(1539,139104395993269),(1540,9445818463005819003055),(1541,5030626912499608419520319648317560),(1542,1157548814259364036),(1543,14351864156060978921478),(1544,140204713058485),(1545,8781469927684805861430),(1546,7181033513),(1547,72846562340426815028764842),(1548,9408924974309382127772),(1549,1582191375910432450352649271918608),(1550,2535568621197643720273904617693200),(1551,1080992565509521460),(1552,1135039063197188164),(1553,1135039063197810812),(1554,139104060276923),(1556,1135035757280239652),(1557,616558220159672806966648078482),(1558,11073847364),(1559,1116991672023973949),(1560,1144013272673919089),(1561,1135006073419169860),(1562,1053941280126509124),(1563,9408924968811824349392),(1564,139654890078276),(1565,9445881516150320775343),(1566,77078319213410682550992964),(1567,116560715472954),(1568,62129588068393),(1569,131955623329875),(1570,9408623197396797784227),(1571,1080992566852616244),(1572,138554573144132),(1574,815245002385178787),(1575,129758144225455),(1576,39549320105166630940858935885182746805),(1577,1144037463138140328),(1578,7600900822769125843102),(1579,139654084771908),(1580,138554573144173),(1581,860290344910356643),(1582,932350138709885086),(1583,1117024664688328824),(1584,67103463590368790980288686),(1585,138552223965370),(1586,1144042956601860169),(1587,131957099831356),(1588,1053953926456688786),(1589,102265185853589),(1591,139650460450901),(1592,1080992565912174650),(1593,136351656124469),(1594,76171182000725206135717956),(1595,72543150109230114912059504),(1596,117111143178397),(1597,1135011022027137180),(1598,76171477040536297447325758),(1599,846776247090618516),(1600,5111662455682689889434800969949332),(1601,131957100355709),(1602,139652205330612),(1603,122060489162949),(1604,17047289966),(1605,9297978767248043507774),(1606,34088820318234),(1607,1080992567658086484),(1608,1144052859925250234),(1609,139652205445214),(1610,116560715268146),(1611,139654084772040),(1612,8634076146023091626146),(1613,824258248618221716),(1614,70428120333326306072019102),(1615,123159128162462),(1616,8633923006041897058458),(1617,986399931912011934),(1618,837753097467387927),(1619,123709756268698),(1620,8855491097757337100342),(1621,8191340768108928786603),(1622,628946084214071726511920472237),(1624,70728875873038936014569528),(1625,9150593983987880329397),(1626,77077249234685017944711326),(1627,1117024664687673412),(1628,20771398481728248978965607861364850694),(1629,5704851478),(1630,71939388288306286689861830),(1631,128655343722588),(1632,1117005968963780728),(1633,815246651719704686),(1634,128657893859396),(1635,1053942376751988790),(1636,8634125687269736620218),(1637,1013432526403125411),(1638,7600896323567142273179),(1639,999919526887252140),(1640,9445782428162425692357),(1641,1116992775226597433),(1642,918838790139060378),(1643,138551887888494),(1644,117111143178387),(1645,279797420978060023279158263824),(1646,92369178271801),(1647,1116994974384455800),(1648,120410080755861),(1649,589330793994154389098380648603),(1650,138554573144261),(1651,623996740801544092424741388446),(1652,8080597253820570157202),(1653,8781713157804248031390),(1654,4611951759945816686618),(1655,1008905280966983739),(1656,846777897163530409),(1657,140204713017567),(1658,779216205366190190),(1659,986394981894971547),(1660,1148547663123570861),(1661,779216205366214819),(1662,589330793994095836804391616658),(1663,594266231623147861246057267220),(1664,959377234703319195),(1666,74960116246193741512245396),(1667,1144030865799708766),(1668,900819987341131830),(1669,4899397673),(1670,41875712499080041305602216868460118162),(1671,9445881516151193452734),(1672,1080992566852632630),(1673,5172598827662191161713734290989203),(1674,986400480124199067),(1675,10805797016),(1676,129207717552335),(1677,1886486947736923100626160630202384),(1678,846777347407683748),(1679,139650057314361),(1680,12175278980096028401733),(1681,118761551274137),(1682,77380144862468214332571808),(1684,17047388243),(1685,418867754452779037),(1686,123709353795737),(1687,9298240005716466679900),(1689,75263454537274165730443410),(1690,11476992165),(1691,139650460467368),(1692,113811936993429),(1693,1053962722549907605),(1694,819754099503120436),(1695,1121524412467937428),(1696,15638159557),(1697,986407079945781434),(1698,62129655603241),(1699,123709353959620),(1700,8707921669113823994052),(1701,1013430326239125663),(1702,139104396075233),(1704,8670956115124821647541),(1705,6241755204),(1706,59929088598084),(1707,8781713157803979710639),(1708,139104060276917),(1710,7382638671),(1712,4161208337),(1713,8892389109851255054537),(1714,837768498012586042),(1715,1116994970558857324),(1716,140754468569269),(1717,8892389092256921264297),(1718,8707921669113622519971),(1719,633901773564603450791548403901),(1720,1135023667752697964),(1721,140201960308790),(1722,8892393622247377756318),(1723,120410282221767),(1725,117111613096084),(1726,959378334483194011),(1727,8633995072433504403602),(1728,130307027853517),(1729,842274297536159913),(1730,633898146639561647115093131483),(1732,9150593983987880329368),(1733,77380144857966263972503728),(1734,954852741670437013),(1736,633898146491942652480217907355),(1737,139103993036956),(1738,1153060609002791125),(1739,846779546028302490),(1740,55617340003330373889319048),(1741,117111478845593),(1742,188184417093060850714566426640),(1744,8670956106328527184019),(1745,8634062623128440471701),(1746,1153060608734486715),(1748,68010047270111171422224520),(1749,986405429940093114),(1750,1153060607526346933),(1751,1297054836503805975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464785,get4 s2464785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc2878d490ee9 0x7c01180ab0bce 0x7f23bac3ef0c2a 0x7f630b88c1044e) (w 0x7f402a80c109ad 0x346a48a5500d6 0x14f429f86671aea 0xddc0e5857f0eea)) (q (w 0x19d433d861507de 0x8c05f80ab0bce 0x2ac30981cb803e 0x18841508a5483fb) (w 0x30621f7c57f0946 0x3403583db1236 0x15d46738d7506ee 0x3942f3802307de))) (q (q (w 0x3429f85350a7a 0x2fc00f81cb03fa 0x72c6ca81ab0156 0x7e00f80ab0bce) (w 0x3274072c7090a1d 0x72e287812b0357 0x7f65bb886d0fb5 0x12d40db83c710fd)) (q (w 0xc341568b090966 0x1fac5ce85610abe 0x7f43b888111042 0x18bc4e043db8f2a) (w 0xf6c2ba8d6516ee 0x2fc0e5852b0a6a 0x50405585bd0b3a 0x35c20e5c01f139e)))) (q (q (q (w 0x20245bb89c10aea 0x2ac2de859d0c5e 0x36120e5c1cb003e 0x183c05581cb0a6a) (w 0x281403541cb803e 0x2dc45c743db8726 0x103421e83db07df 0x2fbc43985130a7e)) (q (w 0x17042de859d017e 0x72c09880ab0bce 0x1ffa00fc01f139e 0xa744fd40bf8c5e) (w 0xd2c1868a448397 0x184e40887eb053b 0x1856404863116ed 0x1c2600f8617908a))) (q (q (w 0x1dd605586750cf6 0xc141598a6112d1 0xacc05f48bf8ffe 0x204441784a90c52) (w 0x246e31881fc9183 0x22fa4abcd411965 0x1dc4338862f06fe 0x349433848bf8f46)) (q (w 0x135c635817d02ea 0x143c581850d150e 0x2ac38485350eea 0x30fc0e58b7692d3) (w 0x47431789870c52 0x20120e5c50f197e 0x1a3e40588030d1e 0x264c3fc82b30669))))) (q (q (q (q (w 0x248457888f293af 0xdfc0be8c6b13ae 0x3332347c11d0d1e 0x155c27d8153032a) (w 0x18342f785ed186e 0x72c317868f0ce2 0x1dd4384853512d2 0x14d428780ab003e)) (q (w 0x22fa0e5c0ab0e12 0x12a445588c90baa 0x72c408882f1042 0x1dd438489690a6a) (w 0x54c6c841cb8156 0x1a3e29a840f0a1e 0x1dd405587090396 0x17b41cc86708397))) (q (q (w 0x72a384c07100e6 0x1c5a45fc775133a 0x4400780131192 0x275e2ea85ef12d3) (w 0x279e4018c3f11ad 0x171e48b85c711bd 0x205640a8a0f0fb9 0x1fcc2b585e11735)) (q (w 0x136c3ef8b291356 0x18bc4c38629123a 0x171c40a8a731336 0x14ac3ca873313ce) (w 0x72c6ca801f117e 0x1f7a399c0ab0eea 0x27dc46d48159452 0x171c48b8987123a)))) (q (q (q (w 0x365439985750c5e 0x171e05587750396 0x171c399c5351339 0x72e05587750396) (w 0x18a425984b510d5 0xaac59685e10ad6 0x77417545c787ce 0x22fe46a89548eeb)) (q (w 0x18a443381dd12b1 0x2cb44e285e10ad6 0x1ffc46483e70556 0x22643b887a31042) (w 0x15ac174862891b7 0x1dae1ae876a91bf 0x1d5a4aac84d0fca 0x1fac3ff87d50556))) (q (q (w 0x26ae50688d512b3 0x91c2f1877f1b39 0x226422881510b12 0x23cc2d28921174a) (w 0x2564286841f186a 0x255419689ab141a 0x21b43f149558c5e 0x21124f8c5a513cf)) (q (w 0x358435749f78f0a 0x8841a086e506fe 0x162410c81a304e2 0xcb45d2850d083e) (w 0x91c0a883490b4a 0x281646a88f31242 0x235422887f7060a 0x18bc33d8a119362)))))) (q (q (q (q (q (w 0x19ec33a88450156 0x72c00f883f0156 0x15aa514c0ab0cf6 0x12d42f08a4590d6) (w 0x23241f38b2d14e6 0x20843f587ff173a 0x290c2dc89ae94c3 0x30d452c886d0376)) (q (w 0x21343f287990f9e 0x1e5437b49af941a 0x23cc4908247186a 0x30d4479845102a2) (w 0x26bc4d58a0d12b2 0x161458f85888def 0xd0435382190df2 0x11441a48151048e))) (q (q (w 0x26c447985a51242 0x198451446f991aa 0x18bc66949598156 0x23544d88451140a) (w 0xaac03349ab8156 0x26ae4d581ca935f 0x1fac186862f11b5 0x7c41f88db9356)) (q (w 0x26ae05589591b2a 0x16941f783930df1 0x1e5429f853d09fe 0xfbc3178a6087df) (w 0x26ac2958795107e 0x25646ca81cb003e 0x26bc3fc43ef8156 0x1f941ae830d0c5e)))) (q (q (q (w 0x143454388db109a 0x365400f83ef0a6a 0x25521f7c0ab12b2 0x25646ca81cb003e) (w 0x236e1f785750156 0x12ec00f862f0ded 0x15d41fa89591b2a 0x2ac46d852b07de)) (q (w 0xfbe05588db0a6a 0x23341e2802714a5 0xf9c0de8bd3159a 0x206c45183c90952) (w 0x9e3f287991052 0xf240a882470e61 0x24344d888f31242 0x16a45668a52878b))) (q (q (w 0x35c433783c90952 0xf143d1882f0b53 0x22643ee43c5917e 0x9c5ed83c51042) (w 0x17fc27f857f03de 0xfbc05581cb003e 0xf164f88844804f 0x20fa1f7cbdb0155)) (q (w 0x72c1f7801f078a 0x2ac4ac80270d1e 0xf1600f883e804f 0x3504431832b13ed) (w 0x9c4ab85750c5e 0xf1405589591b2a 0xcfc0e3818487df 0x115c3388b4f00aa))))) (q (q (q (q (w 0x6642ab86110c1a 0x143409b81310afe 0x14d42878b031a5a 0x25640e580ab07de) (w 0x18bc5084185804e 0x72c5ed80ab108a 0x1c8a1f7c3c50156 0xe4c65a832708fe)) (q (w 0x14fc29e84ff0df2 0xf141f78795108a 0x2ac0e580270856 0x2b342dd8746878b) (w 0x23342b582750bca 0x12a41f388c90792 0xfbc347881a87df 0x21342548b231156))) (q (q (w 0x7c2ff87991052 0x2564013842b030a 0x7e05581cb078a 0x54429284bd1839) (w 0x1e221f7c451048e 0xfbc4d8445787fa 0x184647985a51242 0x184441785a91041)) (q (w 0x7bc2ba88bf08ae 0x10ac0c282bf09fe 0x7e00f81cb004e 0x256400f868f0afd) (w 0x1fe200fc0ab078a 0x17b44eb40278c5e 0x202c48f87f8830b 0x167452d41cb9052)))) (q (q (q (w 0xacc1a88b770666 0x179c31787fd0702 0x215c40780ab1096 0x15d43e943c5803e) (w 0x15a43fe881f03b2 0x19c42ea862f1192 0xd4447983c48857 0xf1600f880f10ae)) (q (w 0x245a2d4c91d1059 0x23c440745bd8b7a 0x3654308c82d0952 0x2ac33a862f0ffa) (w 0x1a121e2c01f078a 0xef453846858876 0x30bc6398a85059a 0xb6237bc8570fd2))) (q (q (w 0x71462286f1040a 0xcfc21680550dee 0x143443881310676 0xe54660888d0a1e) (w 0x1bc219fc0ab0726 0x71416c8bd9040a 0x4c419d842d00aa 0x2234287850d10e2)) (q (w 0x1a1419f82ab0fd2 0xe4c1ca8cc10ffa 0x1a3c42142058156 0x16942af83c9103e) (w 0x81441688731096 0xe5466085ed0412 0xf1431788570726 0x212a102c01f0156))))))) (q (q (q (q (q (q (w 0x183c3058c0b0df2 0x13fc102888d0856 0x2ac1e288570f3e 0x10345714205803e) (w 0x8264c285ef0726 0x2c1c4e781311661 0x10ae43687e8867f 0x215c3cf84ff0df1)) (q (w 0xcfc42583930d1f 0x2ac1e28205130a 0x2ac1e28bdb003e 0x135c0be8c6a803f) (w 0x10b402a42058a1e 0xf160b88b7a867f 0x1bde0ba81531999 0x1a2398c50f0aae))) (q (q (w 0x31ac2684747911a 0x214a451c50f09ca 0x2ddc40648bf9852 0x19244c985830bae) (w 0x255600f868a91b7 0x5d42a984051a8d 0x2554272850f0356 0x2dba4aac01f0af2)) (q (w 0x23c43fd49578bae 0x2bf24d5cc4312b3 0x2e924f8c00f0022 0x18bc0e588410bae) (w 0x28164c3862893ef 0x191c3258351172d 0x2f044f88b76941b 0x19241f7855e9423)))) (q (q (q (w 0x20343c38b97116a 0x28a6506880d10de 0x28a651488c71355 0x4660bb81810231) (w 0x606442825106f5 0x7bc27f862f1451 0x255400f837b8af6 0x2c245294a298156)) (q (w 0x141e1892519b6 0xacc5de4a439626 0xc141c08a4314b7 0x22ac31787ff0566) (w 0x7bc27f866f0952 0x1dc400f88530af6 0x255441788110f46 0x2242337ca290156))) (q (q (w 0x1c40d5495587d2 0x19c45d581aa9453 0x152521c0ab0cde 0x10d42c88d0d19ea) (w 0x143c28681350256 0x175400f857b16e6 0x290c0d580ab0be6 0x2986055862f1452)) (q (w 0x29842fc806f0355 0x28a600f8a291486 0x298632483511011 0x5f452a8c4f0b3a) (w 0x19c45b988730a1e 0x28a4055866f13ee 0x6bc0344a55803e 0x4d42c881b103a2))))) (q (q (q (q (w 0x143c28688b50ad2 0x17cc64f884116e6 0x27dc52a85d50be2 0x164600f80ab1452) (w 0x27de1f583e914b5 0x1ffc3d187710ace 0x2ac52185d50c5e 0x164446085911022)) (q (w 0x5d445145918156 0x228e2878cd1081e 0xdea514c07118b9 0x15e433785911146) (w 0x228c46080ab003e 0x2ac2bc866f0b22 0x344c035437b803e 0x2ed4286459199d6))) (q (q (w 0x228e2f889da8cdf 0x203440189911015 0x1c403785f893b7 0x10d443a8ce28bf3) (w 0x6ac5b9850d0256 0x78c6264a438a1e 0x4ac09786d30022 0x10d46ac88750b1e)) (q (w 0x143c5b988730a1a 0x299e31780aa94ab 0x2ca2538c38115f1 0x1f7a53ecc95123a) (w 0x4746468aa3923a 0x261c64a8a7d0a1e 0x29541bd8a4314ce 0x354a521c0ab06f6)))) (q (q (q (w 0x58c371445188a2 0x1b8e1d183a504ca 0xcd252ac65f1771 0x197c4ce4a6794fa) (w 0x290e0558a4306f6 0x2672515ca2b14a1 0x55c02a4a518cee 0x290c2bd4a7d84b6)) (q (w 0x175c5aa4a43803e 0x28c65188a9695c7 0x202c3ed859f1476 0x1d544068787100a) (w 0x25461f5895095e3 0x28c257ec9a10cb5 0x201440587db0b3e 0x28c63aa880d0f0e))) (q (q (w 0xb32533c98714cd 0x1f6c6388af10986 0x334c4c38a67100a 0xb2406f809a94cf) (w 0x1fbc61f8a310ac2 0x2a8a518c9870fb6 0x196c2ce8a310696 0x261c6698a670692)) (q (w 0x143c08e8d010c5e 0x15e41bd80ab1992 0x296a518c01f1486 0x1e6c3b487fb0bc2) (w 0x160c22083ab13ca 0x299e20f859d08b6 0x8340e888831081 0x196c16b82d50ede)))))) (q (q (q (q (q (w 0x104441f880914ce 0x133c26b807100de 0x8362868cc90356 0x20240e58ae31355) (w 0xb5618287f88397 0x18bc20f820d0395 0xdec0558a310a1a 0x7c2bd8a430af2)) (q (w 0x83644587b68397 0x10463fc87410f9d 0x28c63fd87410fa1 0x2ac1bd8a510395) (w 0xdee2d78d668397 0x72c00f885110ae 0x338c2c88cc09487 0x47449e87e88b23))) (q (q (w 0x18bc3fe83810566 0x72c055850f101e 0x5540e182de927b 0x1944097871f127a) (w 0x72c4ce859110ea 0x21cc5b9801f0af6 0x143421a8a430a1e 0x18443fe45918156)) (q (w 0x24f620f89e48c23 0x255c4254a678a1a 0x72c428859112af 0x33dc2874591803e) (w 0x2b6c2b34aa396e6 0x31cc1c08aa70dae 0x2a8c0cf862f0ffa 0x33040b085d50f3e)))) (q (q (q (w 0xd2c15685f30be2 0x7c40788510fd2 0x29540e585910156 0x2ae52185910156) (w 0x7c055895710a1 0x81433840ab8396 0x1f543a087fe8397 0x18ac05545919022)) (q (w 0x18b41f387768daf 0x1d043d647779046 0x15cc3bb495783e6 0x290e055862b0ae2) (w 0x34da52ac1b111e9 0x18ac0558aa78c5a 0x18b40554ae38156 0x20c44b9882295e3))) (q (q (w 0x2c1457889aa960b 0x2b8c2bb8a431026 0x23244014ae38156 0x2ac3158ae295e3) (w 0x208c1e48c3895c7 0x18ac42d4b079062 0x2b8e0558ae3163f 0x2dbe41883c91045)) (q (w 0x133a5b8c01118ed 0x13ac2674b9b89ce 0x2e7652180ab0afa 0x174c12e863b0d69) (w 0x2ac5ce802307aa 0x213a2beca430afa 0x15f45714b9d8bae 0x2ac31c84ce8afb))))) (q (q (q (q (w 0x2b8c0558577190e 0x30c442d457d8afa 0xbec3a8463990aa 0x6ac5438a6285f7) (w 0x2c2c3f647519736 0x2ac3a888410b5e 0x15f4521881315c6 0x6aa36bc6d710b6)) (q (w 0x101431f850f02ea 0x18ac62941ab9a8e 0x2b8c36b85770356 0x2f920d5c0ab0afa) (w 0x19fc4ce44058cfa 0x194c6c088b68afb 0x2ac423867f0cae 0x103c152463f8356))) (q (q (w 0x56c28885570876 0x26541ba85cf02ae 0x195c3298d6f04be 0x6ac31f88470cfe) (w 0x2ae055862b0156 0x20320d5c59f0fc9 0x554067440f9462 0x283c3f140cf813e)) (q (w 0x318c53e41559012 0xb7606782db05ba 0x222a288c62b108d 0x1fcc31fc2b30606) (w 0x1efa36bc7b11652 0x20023a8c35111a2 0x1f623a8c75105f2 0x261c3158751123e)))) (q (q (q (w 0x1d46341864109ea 0x13d43a882dd0a1d 0x18fa16ec6830c82 0xb7436b463f8702) (w 0x2ac341864109ea 0x1fba16ec62d0a22 0x30fc4018aed0c5a 0x13c427a82dd0f5e)) (q (w 0x144434180ab0c82 0x1d46315883085bb 0x201419083231029 0x205631688050dae) (w 0xc7c3f889570f85 0x234648e89870566 0xb7440a84f109ea 0x12842a8491f8a22))) (q (q (w 0x234646889578d06 0x12a446883211409 0x144416e891f102a 0x23462788956902b) (w 0x247e3d78aed1006 0x1f6c4c389290f89 0x1fbc48f83210646 0xb7417b8815187e)) (q (w 0x215216ec62d0a22 0x18ac5bb88158b5e 0x24a63158d36923f 0x107216ec2dd123d) (w 0x13c401f84a70a9e 0x143428783790142 0x247e315881286f3 0x67216ecb1f05ba)))))))) (q (q (q (q (q (q (q (w 0x1902518c15f02ee 0xc843204a438646 0x13d4521432189ea 0x242625a89089487) (w 0x173a53ec47d0835 0x55c1ba4ae388b6 0x2002576cae30cb6 0x2c7e40987bf0c7e)) (q (w 0xb7616e857d0a21 0x15a22bec62f130d 0x2ef62f18bb583be 0x15a25dfc5dd10cd) (w 0xea25e4c5df0016 0x10fa5e9c07b00fa 0x111c58e43b7876e 0x2c760398bb6887f))) (q (q (w 0x29425dbc4471a41 0xab46764bf18a6a 0x1036206888c97fb 0x2f121edc5f307b5) (w 0x4c4f84bc58022 0x18e11a806293e3 0x344a2c7c58f173d 0x4c63a48a39146)) (q (w 0x1fe03f8a8e973f 0xbb407080df1835 0x2fce2558bf2951f 0x2bda451c1351145) (w 0x2cc2634af78b66 0x13cc25089d88167 0x302e2b9861c93b3 0x20a260dca3b152d)))) (q (q (q (w 0x4439b4c1d8bae 0x4c0088716984f 0x283c3a84c29801e 0x3c0098c268ea3) (w 0x188c1f9861c984f 0x302e1508c0a9863 0x2b7261ac6550c81 0x18b41924add89e2)) (q (w 0x4bc0af43258c82 0x2d542d384269873 0x313644888829897 0x1fda26dc4db0ad5) (w 0x9ec0f64c5391e2 0x210a13dc2170426 0x14d44184c5d8a22 0x23c44004c6385ba))) (q (q (w 0x14d4636c62d0952 0x2d72631cc6305ba 0x13c42508641144a 0x14d44094c778d06) (w 0x2d1a16ecc6305ba 0x10f42cd4c638cfa 0xf6e2f9823307b6 0x1d1c630c43d18c1)) (q (w 0x4dc074806f0a7e 0xf6c09c8b30992b 0x2cc61ca8c9487b7 0xfa42b34c9d971e) (w 0x8e65688238995f 0x3282475c8eb10a9 0x2b465a780550262 0xb623a3c53f0e8d))))) (q (q (q (q (w 0x96c5b546378c6e 0x32525b5cd350392 0x32561ed8011064e 0x305e2f58233182d) (w 0x2312650c2b70d29 0xe4437c48c5911a 0x109c5db88a68723 0x229e6d28652884f)) (q (w 0x8525dbc25f06f9 0x96c0e74cb584fe 0x1fe42cf87fa839f 0x238e17c88e29993) (w 0x2f820d5c1ab0fcd 0x1f02666c65b08c6 0x95217cc2f90602 0x236441f47c18066))) (q (q (w 0x1292668c8411032 0x129620d841908ba 0x1f92669c1cd04f5 0xf246194cdb8b4a) (w 0x2502619c82f1042 0x9fc04249418556 0xd1213fc6250c36 0x1e643544ce79b2e)) (q (w 0x13d40cc46a98eca 0x224c2ab85511a96 0x194c1b78be108be 0x3182676c67f0cae) (w 0x1a2630c06f00e2 0x318409b888d01d2 0x318609b8ca681d3 0x329e611886d188d)))) (q (q (q (w 0xa2267acb730e39 0x4403189b704b6 0x143468c8bef19ea 0xaac17e4063911a) (w 0x143c09b80628513 0x14446768b070a22 0xbf633f88a680c7 0xb74031852b1925)) (q (w 0x333c03540638a22 0x223411782251927 0x155c68b850e99eb 0x340e13e862299ef) (w 0x3ac0c3819315ad 0x19543f640eb911a 0x195663085108327 0x33da56bcbb70681))) (q (q (w 0x290c32a84cb0932 0x144403186830ae6 0x8440988c7a8cab 0xa145c683470682) (w 0x93263dc06f00e6 0x143c0988055176e 0x15cc63d8c0b1376 0x290c01e8bd50542)) (q (w 0x195428886830ae6 0x2fbc2e84c7b80c6 0x302c4dd821104ba 0x2f5463d8b3301de) (w 0x15cc521803d0c5a 0xa8403785110d06 0x324a077c0630caa 0x85c0f181c7111a)))))) (q (q (q (q (q (w 0xa84077831f042a 0x15cc521803d0caa 0x3be28880630d06 0x17466148939184d) (w 0x341a0e6c25d0399 0x15cc52180ef0a56 0x18c28886830c5a 0x14cc29b85d081df)) (q (w 0x13d42a845d18a56 0xbe44a044f599ee 0x20043f687d706ba 0x24e6630839c8cab) (w 0x13d24a0c25d1855 0x318426544f58d06 0x18c2e884f50932 0x195461944f58a22))) (q (q (w 0x18c2888bd50c5a 0x2bcc56b40ef81de 0x173611985cc8ba3 0x4c409c8d351a65) (w 0x208a32ac3430682 0x2c1a4ddc83118ca 0x2f5427a80ef182e 0xa32031c0630a22)) (q (w 0x18c16e40ef8432 0x14dc07440638a22 0x2f8424d8ac489eb 0x13c433f865706de) (w 0x14cc29b84ca95af 0x332c0f64af399da 0x290c191825506f2 0x18e42888577007e)))) (q (q (q (w 0x18b4031851115e6 0x14dc09b80ea86f3 0x328c65e40eb95ae 0x216a579c49507da) (w 0x2fec2a94b078c8e 0xd0c68b85529817 0x132c29984951816 0xde431684f101d6)) (q (w 0x1fb2075c51100c6 0x194c27b859d159e 0xde628880630cfe 0xc8c5ae854f0139) (w 0x13c42bb803f1486 0x14441bc8639013b 0x1bc039862d00c6 0xd7414440eb81d6))) (q (q (w 0x200442d87ed0f7e 0x14440318ad71062 0x272075c62d01d6 0xc8c08c839d00e6) (w 0x1efa04ec4f1007e 0x46640087ed0f2e 0x1fac3ea82f91111 0xdfc08c42898ffe)) (q (w 0xa2217cc62d01d6 0xcec44a42899806 0x19fc32b865317c2 0x18b417c809d0512) (w 0x18c28880eb06fe 0x190433f885a813b 0x3ae2788577063e 0x104c1ef8d2909b9))))) (q (q (q (q (w 0x346453c852b08c2 0x14c24d843517de 0x144427885771aa2 0xbe63c2884e8513) (w 0x18c18f80eb0512 0x2fba075c09d0a22 0x313c656839d0a6e 0x71c21a85d28513)) (q (w 0xa1c141820f0b36 0xa2449c828b04fa 0xa1c17c885a850f 0xc7c320867f01d6) (w 0x18c27885770c5a 0x1c72075c09d0a22 0x10d45b08d6d001a 0x216c633885b17c6))) (q (q (w 0x19541a4836b169e 0x166a143c0eb013a 0x352c599839d0506 0x36844a0428b886a) (w 0xa2c5a785d3009e 0x23ac28882fd0512 0x274075862d050e 0x132c2f58622813b)) (q (w 0x2b72075c5710416 0x3ac143c325021e 0x13d4468853316ba 0x15c434186410942) (w 0x144403184f1013a 0x2ccc681839c81d7 0x3ac46885370513 0x15c4341862d0942)))) (q (q (q (w 0x3ae2888063013a 0x188c31282850ba1 0xa1c2b8820b0996 0x2344299853716ba) (w 0x1a0c3208bd50942 0x18c278809d0ae2 0x1562075c0eb0a22 0x5de144853702ee)) (q (w 0x3ac63b853312ad 0x15c4250862d02ee 0x18c278809d0d06 0x18e28882dd0a22) (w 0x27634185731485 0x1432031c62b00c5 0x3ae03980711946 0xd120bbca371035))) (q (q (w 0x1444ef420b8452 0x5de4908176850f 0xa2611685c10b29 0xd1a145c10f0081) (w 0x310c26e42398472 0xbe64498b6085bb 0x1fea0cdc3090335 0x22ba184c80d1412)) (q (w 0x2ae426b433b8a7a 0xd1e6d686570012 0x360a004c009099d 0x2a1c2cd4379863e) (w 0x1f045c68cb48827 0x2be43a08bc089eb 0x29c45e044f7949e 0x1a9c0db89088a23))))))) (q (q (q (q (q (q (w 0x1e0409c833a8a9f 0xcee1ed87470e1a 0x15660078013005d 0x174629e85f10d09) (w 0x4a312c86b13a9 0x129231cc53d0a7e 0xd744fe44a595be 0x215a32acb8f0f02)) (q (w 0x187a386c84b0b4a 0x23543b5471d8946 0x1dae5b384ce8e8f 0x45642287470229) (w 0x20223a3cc8d1021 0xbec3f4479799de 0x215c3e9880f0ffa 0x1f0633a8d9485f7))) (q (q (w 0x1cc037897f01c9 0x18fc3ff48898a1a 0x22be4c8801a912b 0x28f432b48d18e36) (w 0x25061de8c491273 0x344442e8083188d 0x195c1a4808398be 0xaac17f8ad292af)) (q (w 0x317c6888c23188e 0x32cc26b80a512ae 0x14d4330862f1282 0xa7462349418c56) (w 0x255e6598c5f13b6 0x277e4a085350c56 0x36b44fec9a11549 0x312433086530cae)))) (q (q (q (w 0x25064a089df077a 0x308c62382ab0e59 0x22443ff472d90ba 0x17840e88a7305ea) (w 0x266c1c985670ad6 0x20844268b8f07ce 0xc9c1a049df8f46 0x1f3a117c011045e)) (q (w 0x1be4193c81b1a16 0x8bc6698a37949a 0x29c63ca8053050e 0xa8c10b825d0c3d) (w 0x1e544eb8a3714f3 0x29c402a8a710946 0x1fe444c87d88947 0x15142b544a38946))) (q (q (w 0xf9c4cd88c914e6 0x1516410884d0ffe 0x151437c8327198d 0x128c4ef432788ae) (w 0x43407f80c70216 0x32cc26b84cf09fa 0x14fc29e852b09fe 0x18ac00f87c10a6a)) (q (w 0x30f207fc62f1282 0x3fc1de83270542 0x18bc3e0852b09fe 0x19843348c310cda) (w 0x14f429a862b003e 0x1be438d40ff9282 0x21741668cda864f 0x19b648d88448947))))) (q (q (q (q (w 0x326c2a248999966 0x15163d185630362 0x11b464d8a5b198d 0x159c0d883f914e6) (w 0x206c40583e70ac6 0x15144d887650f32 0x34ec33684d309fa 0x14d42958899077a)) (q (w 0x3fc4a087c10c56 0x15163178af881ff 0x7a465983bd1509 0x1f0429a862b01fe) (w 0x26d404140ff9282 0x33d45ab83930c5e 0x135c07280a50726 0x14344bf806f0c56))) (q (q (w 0x329a041c07301fe 0x1cb468841e998b2 0x25fc65981e88cdb 0x20c07f850d00e6) (w 0xa7c38e40838c56 0xd045db837d050e 0x1cc1c9813119ea 0x143c65980e50bde)) (q (w 0x1434039897f00de 0x18ac00f87c101fe 0x225c32d40838106 0x4446841e9867a) (w 0xd045f0842d1852 0x4dc0f486631946 0x143c286888d0262 0x7a607f899d0106)))) (q (q (q (w 0x14340f48a8712ad 0x19b20f4c62b01fe 0x14343178a871966 0x7a60f4862b01fe) (w 0x445c783fd064d 0x73c62242879852 0x1541148a790682 0xa1c216847910e2)) (q (w 0x133c52e810d0216 0x223400f84ff09ae 0x143c09b8ca30262 0x18ac3e080ff0a1a) (w 0x43600886548217 0x226c2c481510959 0x114465888f30b4a 0x217463e811508ae))) (q (q (w 0xa8c3318622822b 0x1540cf823b022a 0x434216847910e2 0x614317810b06fe) (w 0x2234196801f083e 0x143c09b8ca30262 0x32cc07f850d0106 0x2a1c31581e90f82)) (q (w 0x128a041c0ff0a1a 0x261c65f81fd0c8a 0x135c05286130c5e 0x7a43e08cb30106) (w 0xe043a340838c56 0x42e3ff87eb1022 0x3fc2868a870105 0x456464881a8107)))))) (q (q (q (q (q (w 0x21343ff85c70fd5 0x85a0c2c7a31042 0x317a0e7c2a3038e 0x3fc315899d0cea) (w 0x1c3421541e98106 0x3fc2868a871966 0x20c31581e910ae 0x232431781848107)) (q (w 0x3fc0418a511042 0x8bc45788c4830b 0x333c1be8055085a 0x2f4c33c8cfe83d3) (w 0xd740dc82ab0b56 0x3444623886d11a6 0x13fc0f4823b10ba 0x294409881390976))) (q (q (w 0x143409b862f030a 0x7a607f80830a1e 0x7a440e81b90fb9 0x2a1c26841e9830a) (w 0x17741f08624850f 0x1edc46480db0616 0x294596828709d2 0x1f941ae82ab059a)) (q (w 0x7a43cc881b1092 0x18bc42e81851a22 0x61607f80830a1a 0x30dc2ab84e91a2d) (w 0x30ea0f4c67b0a1e 0x12642208ca30726 0x143433d81e9093e 0x2d32193c50f026e)))) (q (q (q (w 0xd7c1b0822f0a4a 0x52c148433d8692 0x1ee42d6852506fb 0xcf44de8649120a) (w 0x18bc6888beb08ae 0x135c222842d014a 0x13fc6678bb100aa 0x4dc09c850d0976)) (q (w 0x34b4611850f0262 0x20c5288327030a 0x774484433d81fe 0x1a9c1f388e70ad6) (w 0x191c46785ab0f72 0x1961b080650056 0x16ac292814f06f9 0x26f432489050f72))) (q (q (w 0x34445f5845700ca 0x13fc19e862f0476 0x6146968c230976 0x3fc0418a51064e) (w 0xcf63178d1080cb 0x222c1bec38910d5 0x189c25a85dd0ad6 0x36c47383e11192)) (q (w 0x1edc19e83e187ce 0x1943cc884917d2 0x20c19381851a5a 0x16842c1406581fe) (w 0x19440e881b0bae 0x107c52883271846 0x19607f80830a1a 0x14341438d3b099d))))) (q (q (q (q (w 0xc3468d418581fe 0x29042d585ad08ae 0x276c6118d2f11b6 0x34bc2da8d1a850f) (w 0x1f945f48a8b1616 0x276c61187991092 0x13fc0c284e9050e 0x194286841f0976)) (q (w 0x61607f808314a2 0x1bdc2aa84e914fd 0x12644bf81cb0bde 0x143c0c2867b03d2) (w 0x19407f80830a1a 0x1ee431f833c830b 0x308c4ed88db0b42 0xcf662c8648850f))) (q (q (w 0xa1e61182871326 0x175466b889b0229 0x7a424c897f0396 0x61469682870cf6) (w 0x143420f8a5100ca 0x2802032c0ff0106 0x18bc40787fd06a2 0x215c4c88851064e)) (q (w 0x18ac032881f1096 0x20c287811d14a2 0x11b4522406581fe 0xfe42b3809701c2) (w 0xf9c4cd8a7311ae 0x25e22b87f70107 0x55c0ae8d7b0a25 0x1984329865710ea)))) (q (q (q (w 0xf6c64f40ff80ca 0x14d429f853d022b 0x17cc5088cd6830b 0x33e468641cb8baa) (w 0x7f402a859d146a 0x135c30980bd018e 0x36ac21a81cb0c5e 0x14fc31580ff030a)) (q (w 0x19429e83f10776 0x51431787f08397 0x207441087891006 0x14d40e58d8883d3) (w 0x18bc04b41cb8c56 0x7a429583bd012f 0x3fc29a8065030a 0x45403241cb8396))) (q (q (w 0xa1e29a853f0a7a 0x25a193c0c91901 0x3fc14381e90a56 0x18ac0e58cb3077a) (w 0x18ac29a88430a6a 0x3fe3b584d6812f 0x1aa0e5c2790c3d 0x35d464f80ff81fe)) (q (w 0xeec42281fd0b3a 0x35d407f41e987e2 0x32cc08a81e881ff 0x25c31587c10a7e) (w 0x7a6032853d0a6a 0x11341a982490a49 0x254c53d88dd061a 0x7f422b88090fc6))))))))) (q (q (q (q (q (q (q (q (w 0x12ec0c2884509fe 0x19429a80970f82 0x15120c2c1e9077a 0x30a402182878106) (w 0xf6c64a847f0c72 0x10ae29f853d0a56 0xfcc13c86610c45 0x10f400686390b36)) (q (w 0x25c29e85e7003e 0x9e6032862b0a6a 0x1e8c4108083017d 0x187c2858d568107) (w 0xfe4069848b0146 0x30c29583e71336 0x157c2ce8d7500d6 0x61413c85e7003e))) (q (q (w 0x14fc04b81e9077a 0x1f1a1f9c62b00ca 0x134c27e83270c5e 0x16746ba87170186) (w 0x9e4215880316ee 0x7a41de81850106 0x18ac29a80970f82 0xfcc032852b0a7e)) (q (w 0x30a422b82868107 0xef429f852b0106 0x153a041c53d03d2 0x273c0a08561037a) (w 0x18a407f890d0b3a 0x207c3cf876d0776 0x2fd449a40ff855a 0x7c4a283f90916)))) (q (q (q (w 0x1fa407f83bd103e 0x207c1f3880f07e2 0x165c22e81ca81ff 0x25140068a8707ae) (w 0x14fc07f8cb3077a 0x261410487c110ae 0x25c2f3801f0106 0x18ac032853d0a6a)) (q (w 0x20e64380e4801b 0x194006806f07b6 0x3fe2e28ab6812f 0x156401982111499) (w 0xe54342822f0af2 0x19c45db825904ba 0x3fc345804f049e 0x18ac032800d17de))) (q (q (w 0x17c45988968830b 0x19404b81850baa 0x21d432f8ce2830b 0x20c21a81cb8256) (w 0x26742878b730a1a 0xe620f4c00d00ca 0x18bc104c6711756 0x18ac3458097001a)) (q (w 0x2c2a04bc18503d2 0x2f045c7878113e2 0x20644b28096830b 0x25c6438cb2812f) (w 0x327204bc62b001a 0x2fbc1ed85d101fe 0x2fba0f4c00d00ca 0x9e62f3824f8512))))) (q (q (q (q (w 0x20a143c065001a 0xa1e04b8287001a 0x10d409589cf19c5 0x4ae5b9850d0a1e) (w 0x25c2f3800d050e 0xdfc547428780ca 0x95c1df85dd0682 0x6c41088b9f1192)) (q (w 0xbfc54a8561149e 0x27c4021801b0982 0x8b40198c290ab2 0x103464a833b0a8a) (w 0x29445f783db03d2 0x1940068b7310e6 0x20c3158579050e 0xc141f041e9801a))) (q (q (w 0x30a455f801b0086 0x20c1ed8c950a8a 0x21cc0f48d2d19b2 0x1941438b73190e) (w 0x321c54041e9801a 0x7a40ba855309d2 0x143421a82a50a1e 0x34143806510e6)) (q (w 0x177c13b83088513 0x6fc23a86d10d66 0x15842b4856b0056 0x16540e881ef0b3a) (w 0x197c0d78c4517d6 0xa2415f81c50c5e 0x67c11584e908ae 0x1cc411d80690aa6)))) (q (q (q (w 0x2cc4337813502ea 0x143c0f4806f02c2 0x143421a82a516e6 0x1941438873001a) (w 0x4ac1278082826b 0x19409a80838bce 0x2cc46604135801a 0x18ac1ed85d103d3)) (q (w 0x21441bd813500ca 0x25c0068a5110ae 0x34041862b026a 0xf444a5400d80ca) (w 0x34042894065802e 0x1aa041c3d508b6 0x11045f08b61045e 0x14f400680650106))) (q (q (w 0x19846d640658a7e 0x172c4d08065012f 0x1be441f406599e6 0x175c54f4135908a) (w 0x1e5409a422f90a6 0x93e1c984ff026b 0x14fc29e8c9f00ca 0x1441ea894a80cb)) (q (w 0x15ec0208416850f 0x316446d86128513 0x5744d0841f0cb6 0x19426b894b19c2) (w 0x196c6244309801a 0x1bbc4f087431342 0x19429f8309077a 0xc9e4ca865a8613)))))) (q (q (q (q (q (w 0x22fc3b88c0f0fd5 0xec41e686f30f2e 0x261c62c8c490c52 0x116c193862f0976) (w 0x135c6708441088a 0x22400b853d07ea 0x23943d54327801a 0xc3c146821703a2)) (q (w 0x95c12d82510cce 0x332432d86530692 0x307c638855f0b3a 0x18ac3178beb0652) (w 0x102420580551892 0x34ec37784d3025e 0x163419383bd07aa 0xa36032800d0612))) (q (q (w 0x33242cf863f0f71 0xc3e1dc89ec8613 0x20fa193c0970519 0x338420f884113ca) (w 0xc9c62c806509ae 0x1bbc3a18bac8677 0xa3429f833b1a76 0xc9e032832718b2)) (q (w 0xcee6ac88b71799 0x1bbc09780551892 0x336406183bd07aa 0xa36006828d064e) (w 0x135c193c93d19c1 0x1c6c2cf855f077a 0x18e400780110036 0x14fc29e8065051a)))) (q (q (q (w 0x20c12f85ce80cb 0x20e6d686530cae 0x20a032c66900c9 0x23ca041c00d0cc2) (w 0x20c3158857185e 0x20e31580651096 0xef43158065196d 0x25c37c8856851b)) (q (w 0x26143cf84ff0726 0x135c193862b1096 0x18ac42588510b3e 0x173a032c08300ca) (w 0x192041cd590676 0x36c07c4065851a 0xa1c5f0879c812f 0x143c098894b077a))) (q (q (w 0xef4624800d111a 0x4c4446800d1296 0x35fa143c0650a1e 0x2e042868cd908b6) (w 0xaf41108586851b 0x25c3dc43278bae 0x1a9401d87f7064e 0x6fc36886d50d72)) (q (w 0x20fc1468561033e 0x2f641c981ef1946 0x29420f823b0682 0x1674571825304ba) (w 0x18bc286813717d6 0x143c1b58b8109ae 0x218c15f832d07ea 0x18ac0328287001a))))) (q (q (q (q (w 0x23144f2801a812f 0x33d40d7428d999e 0xa3400881e30386 0x17dc2168d770512) (w 0x336462c88630c56 0x2e5420f84d7001a 0xa3628781370a1a 0x33ea193ccf51671)) (q (w 0x98414481ff83fe 0x8a40e2847d16a2 0xc9c6518d7f0882 0x4dc146805306ce) (w 0x14342878cd9172a 0x194143800d10c6 0x25e04b85cb0c56 0x2e02126c3930499))) (q (q (w 0xa1c04b83bd128a 0x2d440ff82a8851b 0xc9c11481c504c2 0xf545a78c991762) (w 0x21ec1cd41ff801a 0xa342e581fe8553 0x25e1438065012e 0x25e04b862b1085)) (q (w 0x4ea0ffcd9b1501 0xa1e028843100d2 0x1940ffc1ff0019 0x103c4768410851b) (w 0xca40f68c7104aa 0x13c09d80150c5e 0x10244bf8aed00e2 0x14344448b650816)))) (q (q (q (w 0x194315850f09a6 0xa3404b8d3b077a 0x339414641ed801a 0x160c41f41ed83da) (w 0x1b443cd86b284ab 0x6fc01589e50bc2 0x162413881a3047e 0x2f6414388b6847f)) (q (w 0x86411f81ef188a 0x9542b085890362 0x18bc404883f0612 0x33644448161083e) (w 0x18ac28780e50a1a 0x218c15f809700ca 0x19c210cc00d03da 0x39410285f90d16))) (q (q (w 0x18ac10c809700ca 0x339469d808280cb 0x19404b81ed07aa 0x18fc3dd4065801a) (w 0x1946a3800c8107 0x66408184d2812f 0x11f42a9841b02a6 0x25fc0118071092a)) (q (w 0x294428685cb012e 0x19429a84e50a1e 0x19844534065801a 0x202414e87e2812f) (w 0x203c04187fc83db 0x7b6317808383da 0x7b463c88751ab1 0x13b404b8ce1086a))))))) (q (q (q (q (q (q (w 0x3431584cf09ae 0x454032420580ca 0x20a10cc53f0a7a 0x3426784ed0c56) (w 0x33f2041c62f0432 0x13c3a985d3087a 0x89c4b1423f80a2 0x28445c7425580d6)) (q (w 0x34315828904aa 0x15429f853d00ca 0x10f421a8b95061e 0x31e466c84d719c2) (w 0x1940068083135a 0x612041c219040a 0x1fa20c2c53f0a7a 0x7fa102cc7310ba))) (q (q (w 0xf6c09d42198106 0x4dc64f427180de 0x1ad44898c50850f 0x6bc20b81d10406) (w 0x8ac0558035188a 0xa1c0728069038a 0x31e466c805504e2 0x143c21a8b950432)) (q (w 0x344398b730a1a 0x83a041c08300ca 0x33ac017420f8652 0x194c0118665094a) (w 0x14f427682e510ea 0x3403283d10a7e 0xa2633086568433 0x3420484d31572)))) (q (q (q (w 0x33aa146c0830432 0xc26035829d928a 0x2afc288888b15f1 0xc3e4c3885d0612) (w 0xef4187829d0e3d 0x2ae43ce429d87a2 0x17cc27a84f6861f 0xc3c269840b053a)) (q (w 0x864146862f0652 0x14fc29e83bd012e 0x18ac00680650106 0x14f41ed8c74812f) (w 0x17cc18442198a7e 0x86429f853d030a 0xef400683d1012e 0x4ea04bc0650106))) (q (q (w 0x1e7207fc05501fe 0xef403280ff02ae 0x143c041800d07aa 0x18fc3d540ff812e) (w 0x6164bd81bb0f86 0x267428781cb01fd 0x25c1ea83d100ca 0x165207fc00d0106)) (q (w 0x4411885f3128a 0xf441de806517a2 0x72e07f800d0106 0x121a10cc9451469) (w 0x158c1668b9906aa 0x8c650589871a7a 0x175411880a516c9 0x15401f82fb0432))))) (q (q (q (q (w 0xef427682e5094a 0x143a118c0ab07aa 0xca4109428d9a2a 0x102c26941c18382) (w 0x15a40e88bcb0382 0x2ac1de82190baa 0x8c20e0c3d5051a 0x3fc59880970c56)) (q (w 0xf440e580690c5e 0x3fe032800d0106 0x13c07f80cd0381 0x2cc4034862f051a) (w 0xf541e880650396 0x18ac0068083012e 0x25e032809713ba 0x9ec537818502f5))) (q (q (w 0x167432d8349179e 0xca4421885d0abe 0x5ee3d082cc81ff 0xd2407f87e30816) (w 0x157c2ce865b0046 0x210c4c383bd10ba 0x34315858d0c5e 0x3c1ed80150106)) (q (w 0x19429e80970a7e 0x157c2d788448047 0x20c1de80231082 0x3fe451850e8047) (w 0x19404b83d5128a 0x20c1de800d0046 0x25e3308bb88047 0x97435a825517ad)))) (q (q (q (w 0x33ac31785d304be 0x14f431585f300d6 0xf5401180970a7e 0x194006808307a2) (w 0xef4032809718ea 0x8c006808307a2 0x21d204bc53f0a7a 0x22dc2c6819d1872)) (q (w 0x616061800d1ab2 0x70612f825d1299 0x142c09780550906 0x18bc2c689ef0146) (w 0x25c061800f0be6 0xf54032853d0a7e 0x25e011800d0106 0xb7c16d81c30655))) (q (q (w 0x21d436980cb0c5e 0x18ac6ac88b7135a 0x186428741cb801a 0x1ac67585d304ba) (w 0x277403783db0be6 0x341e883d50396 0x80c252421980ca 0xb7c0d78c45099a)) (q (w 0x8ac0e2888505b2 0x1a414680ab009e 0x27741de8b9f1662 0x341e883d50396) (w 0x8c04b821900ca 0xef45cf42318106 0xf441ea81cb13ba 0x25c10c800d00ca)))))) (q (q (q (q (q (w 0x330a0e5c0830046 0x72c034828d0456 0xf4403282310baa 0x20c04b802307aa) (w 0x2a8c0c241cb801a 0x7042e94185802a 0x19404b818501fe 0x20c1ea80230396)) (q (w 0x8fc1384023801a 0x20e5cf806f0be6 0x155432f894519c5 0x351c1de808302ea) (w 0x143c5b9887309ca 0x143421a800d14a2 0x19603280230a6a 0x1394032809f09a5))) (q (q (w 0x8c29a800d0a1e 0x19615088608047 0x26c466386451405 0x261c0858cbf0abe) (w 0x185c1c981348107 0x327c01187c109fe 0xf6204bc53f0a7a 0xfc10840ff83fa)) (q (w 0x4d604b81fe8217 0x81a0bac4ed1575 0x616276841b007e 0x97c12b89ff09a5) (w 0x8a4011800d0682 0x322a0e0cbb11932 0x29740e0837f198a 0x25fc23e8497030a)))) (q (q (q (w 0x1f0400f850d0a1e 0x4d41de862b0046 0x61604b862f001a 0x145444681370219) (w 0x61424085ef0bda 0xf4404b80230f82 0x20a086c00d026a 0x4341de80230f82)) (q (w 0x25c09a850f023a 0xfc43e40838c5e 0x2c6c6748b4e821b 0x4d667a83270542) (w 0x10424e8d77082d 0x327c1938135169e 0x33644d6850d0046 0x4d62878137001a))) (q (q (w 0x4dc09a8393193d 0x2e8437041358a1e 0x16242f182211242 0x1674422883f174a) (w 0x8ec151826103de 0x67c0e282290082 0x1b420b8055169e 0x125c075842d08fa)) (q (w 0x8c00f87c1026a 0x143420f82bf0c56 0x3463c8cd9135a 0x185c04b8083065a) (w 0x185a075c0230f82 0x3ac2f785ed050e 0x25c28780230f82 0x106c10186f081d7))))) (q (q (q (q (w 0xb7c16c8bd9099a 0x2ec43178b4f038a 0x125c1ea801f1932 0x3ac4bf847d0046) (w 0x20c00680970a1a 0x5408d41358c56 0x15409d81c70546 0x31a40e186188237)) (q (w 0x1cc038811b025e 0x1d3c3a1411b92fe 0x18bc08d832b05b6 0x341ea80230c56) (w 0x102c69d897f00e2 0x3ac09a8d3b09a6 0x7c286850f135a 0x25c315800d0046))) (q (q (w 0x14f408a80838106 0x366c00640978a7e 0x4560978a5681d7 0x25c31580eb03d9) (w 0x15414f861c81d7 0x101c10a411b939e 0x3fc4c582a103c6 0x4540358d750b3a)) (q (w 0xf4429f819d0652 0x1f0404b837701d6 0x7c330811b0c5e 0x179c0068d630c56) (w 0x46c17280230106 0x20c6b185e70cc2 0x8c006862b003e 0x14fc29e8c9e812f)))) (q (q (q (w 0xa7c4ff4097812e 0x2702075c9cf00aa 0x167419582db1352 0x134c201861b1316) (w 0x18bc08d80cb18f2 0x179c3e089ad0cc2 0x34011801f1ac6 0x20c1ed80970c56)) (q (w 0x25e29f853d193e 0x20c1ed806f01ca 0x1ac4a28d7481cb 0x358c26980eb025e) (w 0xf6c1de806f18d6 0x143c0418b730bce 0x340728023012e 0x3ae317851081cb))) (q (q (w 0x4ac0728873193d 0x20c04b80230bce 0x25e33d8b028107 0x3401180830a6a) (w 0x8e6688826801b 0x1f8c64789f91a21 0x194a041c00d0c5e 0x1c42072c65713fa)) (q (w 0x21e424840ff8786 0x1d9c4558c4b153e 0x12a447683c30b4e 0x456420883f104e) (w 0x3ba08dc155104d 0x18142c280ef851e 0x4d631787f68257 0xfd400684ff0229)))))))) (q (q (q (q (q (q (w 0x22ac62640838106 0xa220aac0bf0277 0xe4c37c815506d6 0x1fba041c08309fe) (w 0x109c4f2413b8276 0xaec15c80070dfa 0x18bc549813b0c52 0x167c47683c30106)) (q (w 0x12a43ca84ff0b4e 0x3429588271262 0x2a3a041c83f1082 0x12d4313830506fa) (w 0x22ac4aa88828277 0x20a4479882e82ab 0x20c5ed824e830b 0x674608811a833b))) (q (q (w 0x32e2041c00d0106 0x2ddc15c89270a42 0x25440488451166 0xfa401684a90c52) (w 0x29b44988795107e 0x6742958083104e 0x26ac4064083801a 0x5560aa87fe8237)) (q (w 0x13742ee84b314b5 0x37c0708adb0ace 0xacc50482ed03ba 0x1e343f98b29060a) (w 0x20ac402862f0eb6 0x3462e82630a56 0x24720cec08307b6 0x37c0708adb056a)))) (q (q (q (w 0x30fc3f784dd09be 0x72e2958a6c8383 0x78e01689f70fed 0xf6c62e87950382) (w 0x3429582630106 0x16f40ce862f0396 0x296c3fb419d8106 0xfac1f487951012)) (q (w 0x1b8a0e0ca6d005a 0xcd450481a71496 0xacc3bd82410666 0x1fcc1a88b29060a) (w 0x16040e0882f100a 0x20c1ed8c5d0c5e 0x20e27f800d0a56 0x20a0e0c6950e29))) (q (q (w 0xa40714083833a 0x14f40418c9e81c7 0xd341d140838a7e 0x6766b082450d26) (w 0xd341d1823d0661 0xfac09d8b908397 0x3441341ed87d2 0x7fe6578a5a83fb)) (q (w 0x452101c6751339 0x1f8a011c02307ea 0x8a08ac7f713f2 0x81e1ed800d09fe) (w 0x137400e88ab0789 0x2a4c3ca880903c6 0x13fc31781e38952 0x7f41038c5d04c6))))) (q (q (q (q (w 0x2812101c0830406 0xba42b542078c5e 0x93a10cc4e1042b 0x2022101c20307b6) (w 0x80c317822b98a6 0x1fda101c1fd0952 0x1aa118c8090702 0x28ac176423f96e6)) (q (w 0x19242d585ad066a 0xd4415983050ef6 0x20bc40288290fe6 0xd4451c42418f1a) (w 0x207a12ac2b3049f 0x8842c442578792 0x9c605d832a84c3 0x7213dc5d9153d))) (q (q (w 0x1fe200ec02d0052 0x1caa014c80b0702 0xb6359868d01be 0xa1e2cf85db1259) (w 0x18143018b150489 0x17fc0114289953a 0x1812011c00d09fe 0x452146c2970b46)) (q (w 0xbaa08ac8411822 0x7f214ec56f16fa 0x782011c023022a 0x162c10e832f143e) (w 0x1a4400386d90dfa 0xae453b82bb0572 0x8a003c6290576 0x1fc30140238c5e)))) (q (q (q (w 0xfbc25780fe822b 0x24842d3855f10da 0x249c2d288d511e6 0x3fe3ca88450fee) (w 0x20fa14fc131067d 0x7f427f801d01fe 0x2ca4120401d8046 0x18bc00e4023900a)) (q (w 0xb406f8abc803b 0xb635586a70d2a 0x3a407fc203193d 0x744398083003a) (w 0x3a41ca80fe81d3 0x10ec655859a81ff 0x20c074866b01fe 0x49c0e5401d803a))) (q (q (w 0x37c34b802d0d9a 0x2cea016c2b305da 0x8c40f182b3060a 0x3400e88271012) (w 0x7631787f709fe 0x3172041c5df1769 0x22543de401d803a 0x180c4a8807e81d3)) (q (w 0x20ac2d089910bae 0x4aa07fc82f1052 0x213442985d718b2 0x2134429888303a2) (w 0x7433d86770726 0x9341128ba28257 0x1cc62a806b199e 0xe4c00e853500de)))))) (q (q (q (q (w 0xa0464183408397 0xe4c2b081b10396 0x19dc29a888d18b2 0x4ae095801d0cf6) (w 0x1bfc3818ae71591 0xc142d381550922 0x159c46c8caf1156 0x1e8c4268853045e)) (q (w 0x197c09541558952 0x180c455807e8257 0x46c4c885a10bae 0x21240a2880a8397) (w 0x72e25481cb0f32 0x72c3f78ca916ed 0x4ac07fc0ff01a2 0x3400e86770cf6))) (q (q (w 0x7433b868e8257 0x359c09583931096 0x212c42b88510b42 0x7433b867b0256) (w 0x9543fd412b8c5e 0x72e00e8535101a 0x1e3440281450fe5 0x20345e181ca828b)) (q (w 0x78e399801c8397 0x3441785d502a9 0x215c3ff85ef0ee2 0xe4c338862f03c6) (w 0x556095801d0a6a 0x3420fecbf10039 0x5540fe862f001a 0xd242f78c6681a3)))) (q (q (q (w 0xe4c33882850682 0x4ac068801d0a6a 0x7429a8a6682ab 0x85465d42038b42) (w 0x18a4159880307ce 0x2ddc3f742158952 0x188c2ce84a1042a 0x17bc338827d0c3a)) (q (w 0x2ac011864301fe 0x4ac068864302aa 0x13fc006801d0a6a 0x18bc00681550c22) (w 0x1b8437d826c8047 0xfac254862915ce 0x2fc068c56907d2 0x159c3b884ff065a))) (w 0x175c006828d105e 0x95c853109a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,11053866274160691994399320560766069623384426283014),(4,9445872513348911431893),(5,32989107314727),(6,17114554581),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,17114595547),(15,136355616989403),(16,213307940339721),(17,1148554260126589103),(18,106663500726279),(19,140203436884022),(20,1053944579600760895),(21,7),(22,8221861143996275603030537875325618384857272025094),(23,106663500726409),(24,873798943896707223),(25,113261375971486),(26,13826056386),(29,145140367032329),(30,13423018121),(32,11275534473),(33,106663500726289),(37,1842014031989407760),(38,4899495972),(42,13691617436),(48,14942214005766452543494),(49,16711901396),(50,72846562137745039782396073),(51,7859195713916340969522),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,562999986905301060),(59,140754468872427),(63,563009332485668936),(64,14315182367884989136912),(65,7583752239),(66,97318457409704),(67,562980743438311444),(75,9408924968812025651401),(76,10404224894390134603803),(78,1121528813467279513),(80,12215083159),(83,270246767524782099),(85,128108004597946),(86,265743167897444377),(87,382836756598431752),(89,414377900465627165),(95,140204644991030),(102,810733705035423890),(103,116558635663509),(104,2231330002774058025622176180568070),(113,193134968324319696343904960528),(114,9445872508402115494068),(116,1135007171857055803),(117,9408767321381369266239),(118,100066162573463),(119,8781505959233354866731),(127,76171182126835892112244857),(133,70125113921492577663877273),(134,64382716246792943017574548),(138,4612194985665668694088),(140,1144014372991074366),(141,1080980471285203056),(149,77078319240438327629275260),(154,17114595382),(157,36573068554175826830352400),(162,64079931448094625991893076),(164,34088618950685),(186,70125556755956282309288089),(187,8633977015148269445156),(189,7969952739552263577650),(191,122608030015637),(192,9298230999066229555356),(193,139650460467263),(194,1135035763185582140),(200,1297054836638056472),(201,139654688350388),(204,88521290514584),(205,1008907483748769950),(206,65300617398360822901911437020588376070),(213,1080992565509857332),(214,102266125508775),(220,68727060914229),(224,1652857349410537478),(228,94569275629730),(229,77077876423978575662653552),(230,130304208838818),(231,72846340749793457857699976),(233,68725584134173),(234,7382310947),(240,10846928735012546469922),(241,140754603188443),(244,631424382107316163431516979320),(245,100067236446375),(246,4464535443239038410768),(249,46734143463449),(250,1024045),(253,30789077336081),(254,17114833115),(255,36574064678351958855254022),(256,71335294173754012357468323),(257,1148538309892251755),(258,136351657132089),(259,140200216264786),(260,633902377916765231970268922030),(261,846779545894019226),(262,70727768735069863544283186),(263,5030612040896609094645088691454104),(268,45084674809907),(277,123157786050642),(284,8633932013241286017178),(287,8670969634169034129554),(290,279798025736104219476255440902),(294,1148521271623278765),(295,8191340725769073025074),(299,1117002666804420677),(304,737844908359152768862789140514),(307,62129789829167),(308,252231819058356271),(311,737844302162181460226912567322),(312,74960226931168930625134739),(316,9408924974309583839419),(317,62129588273231),(319,77380144848956864553386152),(323,62129588002857),(324,279807698323414913202063114246),(325,101716101177481),(328,252231817850200084),(330,563012083210625065),(333,11216124826914795126824),(334,982957639788857087069746675718),(335,8080606261020630286491),(338,1080978823360118984),(339,131953275027628),(340,918837140468695148),(350,7584186415),(355,37386952531989),(362,1053942376483864633),(366,1080980466318426182),(380,9445872496855297253523),(382,1139547610694820027),(389,32988905807891),(400,9445854489604955480217),(402,77380439978838847424626840),(414,1135039063197196348),(415,986402131472122012),(419,77380587629354282248241298),(425,418867204697006109),(427,68727060521005),(428,279253966779727917),(433,8389042221),(444,1121499123700572329),(445,1116994970558857329),(453,14905252970223303507998),(456,77075920906943635726745616),(461,918837140468826260),(473,1144046262452682965),(475,119860593516741),(480,50583239761987),(487,14351949731602201067526),(491,112163609419970),(493,1148547112294113455),(494,977384485380456601),(503,20771378164660555578475262246861971472),(509,2271823016320594566124354790293510),(510,598033),(511,1148524568480202806),(512,1116992771199557683),(514,139104932995253),(520,1053942379637981243),(521,1071985917353828522),(543,1486237360290619461),(552,761933),(555,1638417),(573,8560293671679284551816),(584,1513254010252525640),(585,1513271052884099148),(595,9187383865151929393302),(599,5704704019),(603,1787979085415464966),(608,9408713264989821378611),(613,139651802579102),(621,5570347031),(636,846776247090651289),(658,28110846098317549125206032),(659,9371783757934948163604),(674,1148531166355374134),(702,140200216264755),(711,71637525768281353465749659),(712,1135009372893937788),(723,7181344845),(724,136353669906482),(734,140204713058539),(741,138554573168874),(742,1071985916682657967),(762,100066833408057),(763,112161730027669),(766,8389238844),(778,128657894359165),(792,128657893859437),(795,1157562006049824932),(798,267418020511369698041284132870),(799,3959873561),(807,8389361709),(814,1139543212715417788),(823,8670983146620136554655),(835,139650191212597),(838,1751936541212688390),(840,1769950939722170374),(841,1769956437951479824),(842,1787965338231652358),(843,1805979736741134342),(844,1823994135250616326),(845,1805985234970443792),(846,15089787958356128956422),(849,3252489),(851,1747438439814627344),(852,579387977797812130688010534940),(853,1783467236833591312),(854,14794640053176776130566),(855,1823999633479925776),(856,3186983),(857,14351918195407746891782),(859,14610172612439680614406),(860,3186987),(861,2367765),(862,8389533756),(863,3252501),(864,3252517),(866,3187055),(867,3186971),(868,3219739),(873,76473302905768810835624082),(875,954863186761908283),(877,3252519),(879,873800593164091450),(881,144294678647088453969743795054987790475282),(886,1143997873739341879),(887,128657558904986),(888,842268249215500451),(890,3252549),(900,77380661380303428932550838),(902,1135043461243666541),(904,188186834760201105790816354310),(909,1053948976305422442),(911,1116999371088609400),(912,369325957850538004),(913,123158322757778),(914,30789480030244),(915,1135013769598091388),(916,12961514585457818947677277351336607750),(917,5503574038),(919,210470662604424519479910858758),(922,140204713017569),(923,954869784503271508),(924,14462675240287337824262),(925,10773384958046126833704),(926,544968543952085028),(927,7248125993),(928,3959873577),(932,130857655943341),(933,508939747201572905),(934,828761848514101396),(936,136903425220661),(939,30790016974889),(940,1135039063197196380),(942,76171182144862936817508547),(943,1071986469458288813),(945,981884784526180375),(947,128657893761135),(951,131954080358574),(953,139653010940079),(954,279253966913945635),(955,139654688473256),(957,68723637944349),(960,927840490963058740),(962,101167217483883),(965,116561924382917),(967,878300893853974677),(969,981897980142665818),(978,544969643463589910),(980,7382491183),(1034,139654083879021),(1071,846776796510625849),(1074,1071986469458452675),(1075,14462598659850004201478),(1076,193138595101796557928137883654),(1077,23576488700422420563116048),(1078,8389492789),(1079,8389533749),(1081,140203504918735),(1082,139104127639708),(1083,2761003),(1085,1351788),(1087,188186834870868059434191552518),(1088,1008926177526521949),(1089,7584178214),(1091,1139541013624758459),(1094,122060489056403),(1095,986391685037809818),(1096,2877989343313283702800),(1097,140754468577483),(1102,62129789820970),(1103,1342104578082299938),(1104,6107602994),(1106,131957099831405),(1107,140754468823227),(1108,745551),(1109,671823),(1110,7010587006258583486614),(1112,8389361723),(1113,123157785583708),(1114,8389533732),(1115,139101912670389),(1116,118761551667401),(1117,139104396091548),(1118,113262516822174),(1120,1148556457673179260),(1121,8389533788),(1123,8389533755),(1124,901193),(1125,15905357860),(1126,7248453705),(1129,8389361717),(1130,8389484636),(1131,6308905033),(1132,62129588314185),(1134,66524413337636),(1135,45084674809879),(1136,32439284441120),(1137,34088551882774),(1139,45084674809881),(1140,13355335702),(1141,1144046262452404392),(1142,7584178244),(1143,252231817850200072),(1144,5503410231),(1145,8389484604),(1146,101167217803285),(1147,7248453709),(1148,4698071081),(1149,7248076835),(1150,14295400517),(1151,139104396083425),(1152,139104395993197),(1153,265743168031834134),(1155,68725181423645),(1156,213860581916678),(1157,4899495944),(1158,8389238857),(1159,959370086870974617),(1160,14295400556),(1162,32439351566358),(1163,140204713058540),(1164,6174711828),(1166,696370),(1167,16711630906),(1168,8389484580),(1169,7584178212),(1170,6174711876),(1171,8389304349),(1172,136901681397928),(1173,50583239802953),(1174,62129789829161),(1175,51682549882905),(1176,6308929558),(1177,508937546970218504),(1179,5503377443),(1180,140754468511931),(1181,5503377461),(1183,7382425635),(1185,7382425641),(1187,7248191529),(1188,118761551200325),(1191,32989040255012),(1196,1080963973643911227),(1197,51683153862681),(1198,9335110950575706284185),(1199,1613932),(1200,51682549948447),(1202,1957961),(1203,5503524886),(1205,24483441382610166218039332),(1206,6308978761),(1207,745522),(1208,6107357237),(1209,68727060734025),(1210,544969643463712790),(1211,62129655382057),(1212,7583670308),(1213,270248416993779748),(1214,1139543212782231701),(1215,128656686538949),(1216,5503410229),(1217,9445872513348911407290),(1219,102266796671027),(1220,130305551278274),(1221,77380661380308926557708457),(1222,265743168031834150),(1223,32439351566374),(1224,7584178249),(1226,112712626946228),(1227,51682550095951),(1228,51681945903129),(1229,6308831254),(1231,128657827389637),(1232,131957302050973),(1233,855785096552431639),(1234,119860995194963),(1235,1080980467190964308),(1238,117111478722713),(1239,7859195713916340985909),(1240,8389484612),(1241,70729171056983362311127202),(1243,1062978717293699247),(1244,1153060609002545301),(1245,1144042962441273469),(1246,68727060914236),(1247,6308978758),(1249,562980743304069149),(1250,499930348655099951),(1251,68725651185693),(1252,8744810636617775857818),(1253,1058448727910678691),(1254,76473265913203121821540508),(1255,132507057873052),(1256,122608164495519),(1257,8301940156211544694937),(1258,252231819259592726),(1260,72846340934452039373889689),(1261,1080992566852665402),(1262,129207516225743),(1265,8633891473697612832933),(1267,123157382930540),(1268,139653681225837),(1269,139653681225796),(1272,8855364992571938938989),(1273,1085498367852232860),(1274,8892402629444485013660),(1276,5704704053),(1277,1053942376752324662),(1282,102266796671058),(1283,562982392772878384),(1284,279255616248537126),(1286,131953878605916),(1287,5704736821),(1289,32439351566377),(1290,50583239802957),(1291,7181017129),(1292,113261375897751),(1293,1845887460767726324000140757696518),(1294,62129789599785),(1295,544997681480040489),(1296,23576488637372025779929104),(1297,1787979083200872454),(1298,136901614280841),(1299,1751946989861617670),(1300,113812272791734),(1302,59378191736873),(1303,2693476862731758125081),(1304,67706893401418442776707220),(1305,382838407678042141),(1309,50583239565331),(1310,1153060606049755323),(1311,17047691318),(1313,9445854489604955381913),(1315,7449755727),(1316,14315236411080517582864),(1319,927837192025522216),(1321,37480131907816965250711568),(1322,101167216762901),(1324,8388976681),(1325,36572884032688045915504646),(1326,98966449619093),(1327,130857723322443),(1328,123157785583724),(1329,14698496159),(1330,1260139118661004613611700301475312683729420294),(1332,1053954476615459010),(1333,851211119455780884),(1334,6308929606),(1337,6308831299),(1338,68725584339012),(1342,70125667467950870230540424),(1343,959374484850303128),(1345,32643985853457485873356828),(1347,13624737989),(1348,499930348118155272),(1349,8389533741),(1350,13221372011),(1352,77379554490087314904653984),(1355,32644133314793692962357254),(1356,30789882683409),(1357,1080992565509873716),(1360,1747441190875791432),(1363,139654688358568),(1364,508967238280781897),(1365,8389533713),(1366,139104395993276),(1367,423388948615307290),(1368,382836758209249316),(1369,13422329873),(1370,14497259589),(1372,851279295821291666),(1375,927837191354384408),(1376,5503361059),(1377,1148521271623344298),(1378,9445746394416664510616),(1379,117570913933355202111471622),(1380,963140926683791400864667795462),(1381,562980742968352793),(1382,46734747664413),(1384,70730241040197231972810914),(1386,7527118359970660556956),(1388,1067456478330593434),(1389,2619644842743326457872),(1390,9445854494552757969056),(1391,13826056389),(1392,72846340934460285912662152),(1394,14698537114),(1395,14647097636781285597190),(1396,140754468577477),(1397,75264524574546076341141640),(1399,76169189644240363620548646),(1400,109963645927482),(1401,589327468857800593664715899038),(1402,959370087072440473),(1403,7583735853),(1404,927841590474686518),(1405,51682751209497),(1406,1139542662825083037),(1407,210470662272369615354256818182),(1408,1724175668055703945019708854632454),(1409,9445818456959444754633),(1410,1144030867007447153),(1411,139654889046108),(1412,30789882757165),(1413,68726724976693),(1414,4169450580208131653679),(1415,5704753181),(1416,5704523805),(1417,46733405388829),(1418,5704917069),(1419,122060489056415),(1420,140202430914719),(1422,932356736383549611),(1423,139650460467352),(1424,68726725189709),(1425,8389304397),(1426,698225990808482368784529850389),(1427,68724644552745),(1429,140204712927420),(1431,579413671530262612657850040474),(1432,9408897943914652590239),(1433,1144045709810909342),(1434,1058450378587496602),(1435,34088618926117),(1438,30790016974895),(1439,68725584338964),(1440,1153060608734486709),(1441,68725584339004),(1442,50583239802947),(1443,140754468872379),(1444,5503410211),(1445,1139513522209980564),(1447,112162871140533),(1448,918837140670292132),(1449,1062978718233223331),(1450,62129789821002),(1452,837769594638147638),(1453,1071986469458526407),(1454,8560262142083779338376),(1455,118761551470745),(1457,68726725238869),(1460,68726725238861),(1461,8080516169785152913555),(1462,59927544922157),(1463,139652205445189),(1464,8855365003568129228912),(1466,62129655504975),(1467,8389492795),(1468,1071986469458370723),(1469,28715308981086772334297094),(1471,139100771754020),(1472,139104060137653),(1473,815244452293714068),(1474,959366237774971033),(1475,810737553594581141),(1476,68723168157732),(1477,7181082669),(1479,1135020367473262716),(1481,9408924974860211888323),(1483,1080966173539803194),(1485,136904298897604),(1486,139653681127535),(1490,999919522189000811),(1491,14647097645578116849670),(1492,563012079989489709),(1494,103366240927852),(1495,14698406047),(1497,88521290481813),(1500,140754468823221),(1501,860289794953273506),(1502,7181099055),(1503,118478899786319166898831366),(1505,1080963973643755579),(1506,76473302905775407905489054),(1507,1013427027838517396),(1508,62126433959983),(1511,103915929772194),(1513,4026990609),(1514,139104395993275),(1516,74961259975859206752632996),(1517,140204713058491),(1518,17780270336038497287032725471842402310),(1519,954863187835650087),(1520,139101912670395),(1522,140754468872373),(1523,1121499673456353443),(1524,1053925883809447993),(1525,100065759666233),(1526,8744675525879773077668),(1529,562999986905235482),(1531,123709353566356),(1532,4464440851152175808532),(1533,103914654646424),(1534,562982392571445274),(1535,188182603630526434778720469008),(1536,77380144857964063808143528),(1538,7181033510),(1539,139104395993269),(1540,9445818463005819003055),(1542,1157548814259364036),(1544,140204713058485),(1545,8781469927684805861430),(1546,7181033513),(1548,9408924974309382127772),(1549,32644391713339657538371590),(1550,1053958868621451348),(1552,1135039063197188164),(1554,139104060276923),(1555,954876382378442836),(1558,11073847364),(1559,1116991672023973949),(1562,1153058409375531061),(1568,62129588068393),(1569,131955623329875),(1575,129758144225455),(1579,139654084771908),(1580,138554573144173),(1581,860290344910356643),(1582,1835128),(1583,1117024664688328824),(1585,139104932995259),(1587,131957099831356),(1590,139654687531067),(1591,139650460450901),(1592,1080992565912174650),(1599,846776247090618516),(1602,139652205330612),(1604,17047289966),(1606,34088820318234),(1608,1144052859925250234),(1610,9408897943914652590243),(1611,139654084772040),(1613,824258248618221716),(1615,123159128162462),(1616,14647012062340783030278),(1618,837753097467387927),(1623,901187),(1625,9150593983987880329397),(1629,5704851478),(1631,128655343722588),(1632,1117005968963780728),(1636,1080992565644075062),(1638,9335115465171859439803),(1642,918838790139060378),(1645,1053941277240696884),(1646,92369178271801),(1647,1116994974384455800),(1651,103366643802266),(1656,846777897163530409),(1666,74960116246193741512245396),(1668,900819987341131830),(1669,4899397673),(1671,9445881516151193452734),(1672,1080992566852632630),(1675,10805797016),(1676,129207717552335),(1678,846777347407683748),(1679,139650057314361),(1681,118761551274137),(1684,17047388243),(1685,418867754452779037),(1686,123709353795737),(1690,11476992165),(1691,139650460467368),(1692,113811936993429),(1693,1053962722549907605),(1695,1121524412467937428),(1697,986407079945781434),(1698,62129655603241),(1702,139104396075233),(1706,59929088598084),(1708,139104060276917),(1710,7382638671),(1712,4161208337),(1716,140754468569269),(1717,8892389092256921264297),(1721,140201960308790),(1725,117111613096084),(1726,959378334483194011),(1729,842274297536159913),(1733,77380144857966263972503728),(1734,954852741670437013),(1737,139103993036956),(1738,1153060609002791125),(1740,55617340003330373889319048),(1745,8634062623128440471701),(1748,68010047270111171422224520),(1751,1297054836503805975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac40881ff000d 0x159c1f583e90ad2 0x3441784ff0952 0x21342eb87710f46) (w 0x19ec33b800790a6 0xa7c287412b803a 0x186c12c81558a1a 0x2e3c24c85ed0c46)) (q (w 0x14d4003801f1632 0x8c09581fd003a 0x1e0fe800d1182 0x175c2b38a8b01a1) (w 0x151400d80250e36 0x309c00780130022 0x14d427f8b17065a 0x19ec00680070046))) (q (q (w 0x1fc4bb40d1803a 0x175c4c881148257 0x1a08ac82b0b42 0x190c3ac42158406) (w 0xf0c31e83ee844b 0x3164633855f0ac2 0x14843b4879b0c86 0x12bc49384ff044a)) (q (w 0x119408a891d0556 0x7433d800d000e 0x13840b88530822b 0xe443fd422585ba) (w 0x1c06884ff022a 0x7433d82150f36 0x2b9c1f4821881a3 0x12a4355891d022b)))) (q (q (q (w 0x16d45904215924e 0x86410a80268433 0x21243cc87651516 0x34414801d0cf6) (w 0x180a013c00701a2 0x3fa068cb75132e 0x3433d86430c5e 0x9e0038027003a)) (q (w 0x4c00780110e35 0xfa417484e081ff 0x8be2548ae7053a 0x8c62d585ad0d55) (w 0x191c1af85210d55 0x8c649382310c92 0x10c012891d022a 0x4c00780110952))) (q (q (w 0x4560068c270a8a 0xb9c34e85e3045d 0x894270870f01c2 0xc141188ae707d2) (w 0x1da462187fb0c52 0x54c19f42258f36 0x9642ab850d0a1e 0x12642f6861b0c46)) (q (w 0x7e00e8535003e 0x119400f82251055 0x18bc58c84ff022a 0x1c00680270406) (w 0x14d40aa41158046 0x2c8c10a4155803a 0x3441487990eca 0x85610c8214844b))))) (q (q (q (q (w 0x7c4248a8b0449 0x3fc31787f9000e 0x45401380231632 0x7429a8208803f) (w 0x7429a8ba4822b 0x93a08ac1150baa 0x8261c0801d0a6a 0x9c011862f0229)) (q (w 0x822013c007003e 0x202c31787f90566 0x1e003801f004e 0x1ff4159800d0b51) (w 0x330458c880f0c5e 0x215a00fc0070046 0x214433b80278406 0x1c425801d0cf6))) (q (q (w 0x212c0fe8026822b 0x95c2af4027800e 0x20b415186230aea 0x5540f1870d001a) (w 0x7c2f6801d0932 0x1c08a802710a2 0x2d44138871e8407 0x82602986f10736)) (q (w 0x8240e28b6b0e3d 0x2bcc31482ab0fd2 0x80c0f58c010afe 0x1264038802302aa) (w 0x20b4254862f0ffa 0x9c42885ed001a 0x45400e801f000e 0x17b431786711452)))) (q (q (q (w 0x7c08a802710a2 0x1e00e8535000e 0x6c00fca8b0429 0x3c57c8043004a) (w 0x2cc45c78c270026 0x8e00683db192a 0x3552013c8c70fdd 0x2dd4657802d08a6)) (q (w 0x2b6c5368b7b148e 0x77c0ee80e101be 0xacc5898aef05da 0x20442548381060a) (w 0x1ffc41787a30ee2 0x1d543c3801e805b 0x1b8a0aac145022b 0xccc19a81a70126))) (q (q (w 0xd5c4c689030ef6 0xc140aa83510702 0x24c15981148127 0x16040168027028a) (w 0x19dc011802789fe 0xb6006801d0cf6 0x8c01681cb10a5 0x7433b867b000e)) (q (w 0x24e0098b70805b 0x1c439862f0059 0x7f43178022805b 0x7f431780270bfe) (w 0x8a013c007001a 0x7429a862f04f2 0x1d7c30e402383fa 0x21ec0d741158b82)))))) (q (q (q (q (q (w 0x313c097859d047e 0x22f41cc850f0506 0x19c408a866f1832 0x2ac006811b0bce) (w 0x18bc00e85350046 0x2774003802d004e 0x36003801d0a6a 0x3400383db03d1)) (q (w 0x9e18187ba8047 0x214442b802306f5 0x3400e867b0cee 0x215c1c0824e805b) (w 0x18bc3fe880f0566 0x14d401681e30046 0x1c4ee800d003a 0x1e315801d0a6a))) (q (q (w 0x152006c4670b05 0xb6c5a880cb04ba 0x8e18f8192803b 0x21fa016c67f0ca5) (w 0x1492055c08f029a 0xd9431486ab096e 0x235447984510586 0x45649081b71716)) (q (w 0x46e0e181e50425 0x1322097c4330b25 0x13220a2c8311a52 0x2204422415594aa) (w 0x90c0f88bfe835f 0x72e2b0860511f6 0x2020f1c0631079 0x12a44d240818b62)))) (q (q (q (w 0x20ec2d2883483d3 0x7f64f4885a83d7 0x80e5048ca505e1 0x60a104c9fb0ffd) (w 0x2cca10ac37f0682 0x8961a2834102fa 0x7a2117cb590ffd 0x2022118cd29000e)) (q (w 0x8fe3fb87b50c7e 0x10a2120c4e709a5 0x2fcc557824388de 0x18a2127c003011a) (w 0xb143144255811e 0x1a6c3618255016a 0x1314125814d08a6 0x5362558b430c8e))) (q (q (w 0x9563c880070f4d 0x160a12bc62f0fe9 0x1542136c4230bc2 0x15aa138cb5d08f6) (w 0x97c39a42799122 0x15c4570427d9656 0xf2403a428189e2 0x18ac26540758956)) (q (w 0x18a426087808507 0x12c42608628850b 0x2922146c0070f26 0x192c324851f0a3a) (w 0x132c00387930086 0xa7600780110026 0x147428384490c8d 0xd841a186a7023a))))) (q (q (q (q (w 0x1acc14e834906be 0x3c02180251152 0x1e4c25880110026 0x26ca08ec4cb000e) (w 0x8e409e804f06d2 0xa76008800f0f02 0x15141c383890239 0x132c07584cb06fe)) (q (w 0x44007828c823b 0x2e02146c4cb0026 0x44007829d0da6 0xa3407587810026) (w 0x44007811d0e4e 0xdfc26580070026 0x2c941d78ba681d7 0x114c35386ab0d8e))) (q (q (w 0x191c32585450496 0x2cfc26289271162 0x440078043004a 0x1c3c984ab0026) (w 0x76c175411d8996 0x1b2434a886715ce 0x2c94046816d0d96 0x13141e084470a0e)) (q (w 0x2cac64f41db8956 0xd2414ec4cb051b 0x4c007811d0e4e 0x14b43c9429f8022) (w 0x2b9a150c4cb000e 0x1acc5928269075e 0x76c35386ab0d8e 0x3c02180250542)))) (q (q (q (w 0xc1407580130022 0x12ac1418cc1098a 0x76e26580070f26 0x24c3c08c07193d) (w 0x76c59b8297129e 0xe941d1814702d2 0x1c9c075832d053e 0x44009800f023a)) (q (w 0x1c3c984ab098e 0xa0c66083050996 0x76e47886de823b 0x1c3c984ab023a) (w 0x44009800f0996 0x4c008800f07fe 0x22843c9411d8996 0x3ea134c4cb000e))) (q (q (w 0x2d401d818d02d6 0x1b2c361869f024a 0xf2457386970d1a 0x14142818143075e) (w 0xadc15a84c7098a 0x9419682690982 0x7bc0098011001e 0x132c00387930956)) (q (w 0xa0c6608305023a 0x1b7c1598268816b 0x4c0078011016a 0x4c008800f07fe) (w 0x151426540b58996 0xb244658658823b 0x130c6d783a50692 0x1c9c64f86770162))))))) (q (q (q (q (q (q (w 0x1a4c36789750a32 0x47418284c106b2 0x145c07582831982 0x4c008800f0086) (w 0x1c3c980b50a36 0x37c39740b18996 0x25d405882cf0992 0x3c02180250982)) (q (w 0x12ac07580130022 0x1c3c980b50a36 0x330408e83050996 0xdac0ed40b18506) (w 0x47405887810cae 0x1c9c64f86770956 0x1c3c980b50a32 0x132c0088013001e))) (q (q (w 0x327c0098bc68163 0x2f6c48b899512fa 0x1cdc33a8be50cae 0x4c008800f0162) (w 0x108c28140b58996 0x14a407f84b10a5a 0x91433b87071772 0x63c0c68c9f0d36)) (q (w 0xc541d183a5052e 0x1c3c98043004a 0x3c05880eb0996 0x330432180110026) (w 0x13a40cd411d8506 0xc7406481170226 0x22dc222811d157e 0x28643c0829d0692)))) (q (q (q (w 0x6c0588737005e 0x440078013016a 0x286408685788227 0x3c14180b10e6e) (w 0x2c60c480130022 0x6342588adb09c1 0x2c455f80a701e6 0x8440528293036e)) (q (w 0xb341d183a50596 0xcc1a48bcf0ede 0x1c3c98043005e 0xafc05a801b01d6) (w 0x13041418cc1061a 0x4c008800f0226 0x964153402f8996 0x132c017828c8067))) (q (q (w 0x29e0db8a22805f 0x1dec28e82cb0d56 0x13041ac88d306ba 0x2c60218025061a) (w 0xa6c005826b0ad1 0x11dc2f240b58746 0x15ac2b3850303be 0xadc34683ad075e)) (q (w 0x6fc25b85630c52 0x1dd2079c6c50d82 0x19142a280f3056a 0x1a9c34986e9016a) (w 0x2db42d285af0d56 0x7bc02180250b72 0x3c00880130162 0x132c00387930ef6))))) (q (q (q (q (w 0xa0c660802f171e 0x1cec31440b181d6 0x1b042a281ef016b 0x10c323851d0d56) (w 0x19241af80eb0ef6 0xbc5c780b10962 0x1e4c0088013001e 0xffa017c4cb000e)) (q (w 0x44007802f060a 0x132c1418cc10026 0x177c56386a6805f 0x22a44a185b7143e) (w 0x1c8c28f867b0036 0x9432586490a3a 0x4c008800f0086 0x33042a280070f26))) (q (q (w 0x6e0178a4f0506 0xa64049867b193d 0xa0c660830703ee 0x2c60178a4f03b2) (w 0xd740d88bd90f01 0xa0c00d83490162 0x6e2a282e3005e 0x2be43a08b810dbd)) (q (w 0x293c00780130022 0x24a058c62f005e 0x2f1407f8d451822 0xbc52780b10b3a) (w 0x4c008800f050a 0x1574055864c8127 0x2cfc59184c50786 0x362c39140b18a32)))) (q (q (q (w 0x1924042859d13e2 0x2f641a48367169e 0x250c36f85d50036 0x1cdc2a282e30566) (w 0x940d881b30162 0xbc5278a590086 0x2e3c31484c10f02 0xa0c00387930126)) (q (w 0x6e0098011001e 0x11d41d681c10bc9 0xadc15a87250ad6 0xffc18381d91286) (w 0x6c4908563116a 0x18a40178a4f004a 0xa0c6608093171e 0x12c40098011001e))) (q (q (w 0xfea007c0070f26 0x3c26540118072 0x6e06584d28027 0x9633f8673108d) (w 0x1b403580690505 0xdac0128656805f 0x134c23085f6804b 0x11842674043899e)) (q (w 0x24e1e884ce810b 0x2c602a80850cb5 0x2f9c32d85c511d5 0x2c40618093005e) (w 0xbe31584d30196 0x2272058cc1d1055 0x3ae44185d7034e 0x3ce3fd89430fa1)))))) (q (q (q (q (q (w 0x25da07fc10b041d 0x146441c410b889a 0x146441e410d905a 0x146446941139062) (w 0x20c45b78a74823b 0x14445b84f882d7 0x1b403580128337 0x12c4478406980d2)) (q (w 0x194c22f85ce80d7 0xd12036c5511772 0x30403441a7846a 0xe541c980128183) (w 0xd040be839c8383 0x2cbc1a1417d868a 0x2bdc2d981ca83b7 0x19fc2788c348397))) (q (q (w 0x77e2bb87ed108e 0x7de0128c6d1025 0x13ac01788b9116d 0x19f40fb88310c5a) (w 0x7de11888f0805f 0x18b4320880109d6 0xc7c0128813005e 0x2cd2017c1df0aee)) (q (w 0x15d407f41df871a 0x17746ae860281ff 0x17a42f58012841f 0x156c0bc85508423) (w 0x2e2134c60d0c16 0x2e607d80fd0116 0xa1627386831869 0xa3629c853b0025)))) (q (q (q (w 0x316062831b05b5 0x15aa14ec67f1485 0x1f3a14fc6290352 0x7a431442a18b4a) (w 0x204c15687ec8547 0x200c4668804854f 0x28e0518068858b 0x2f9431681830231)) (q (w 0xb2633e8b470c56 0x18ac164829d108d 0x2d1c31689288593 0x134a164c2c90cfa) (w 0x18a167c6571372 0x20f216ec67d1b2a 0x12c43fa42e58962 0x1f2c68587f485f7))) (q (q (w 0x15cc16e84b1102e 0xb2631682c90ae2 0x18a216ec10105e9 0x2f5450242c98592) (w 0x318c4c382c885eb 0x2f72164c62d080a 0xbe41a343078846 0x2432b84ef17c2)) (q (w 0x2ebc11c400980c6 0x223457287730a82 0x133a17cc0070272 0x2ae457e4309951a) (w 0x5417c40cd819a 0x13bc54684d7019a 0x19fc01282c90612 0x19fc42040258012))))) (q (q (q (q (w 0x9601282c90012 0x94004867f107d 0x34ec31a84d28013 0xdd2012c0091306) (w 0x3360ae825b05ae 0x133c00486351305 0x3562004c063004a 0x2e6a012c0511342)) (q (w 0x211212dc2411b46 0xd2419e42d78012 0xb5e16b82f98012 0x2e6c1de82f91841) (w 0xb5e004806305ae 0x25fc23c803f14f9 0x129c64b42f9950e 0x297417c850d0a92))) (q (q (w 0x284003824109ce 0x2860318b9b0dde 0x2f9c56883d300d1 0x1bbc04f80a119e2) (w 0x2e6c320862d1a76 0xb5c03184e70482 0x28400388468143 0x316443688448143)) (q (w 0x1c050831f0fda 0xc8c18f825b0012 0x325a004c0630142 0x260048577000e) (w 0x18c191831f04b5 0x18c27386830c82 0x2152004c0090ae6 0x26242c940a18c56)))) (q (q (q (w 0x1f9a120ca870eba 0x32464d425b9276 0x191c25e855e85af 0x56c0a981a685f3) (w 0x14bc070893082a7 0x5600a813c82b7 0x4f209fc017027d 0x2240344017802e)) (q (w 0x27e04f80688113 0x1a209cc13900d1 0x2f403440bb8176 0x4ce0998068817b) (w 0x1a2096c12d00d1 0x12cc09d40698186 0x12602481ca8187 0x2cfa09dc6271561))) (q (q (w 0x17c214413d829a 0x1414281824f024a 0x301c4ed405f8956 0x1c40384b1040e) (w 0x5362ba898a824b 0x201c2588c07040d 0x21dc44f41cb800e 0x9b444e86050922)) (q (w 0x31c430180eb0896 0x202c40685d70b3e 0x72c1fa8007100e 0x12840a640eb824a) (w 0x6dc09d8ac0824b 0x131451d8b008277 0xb0c32441cb9232 0x93e31488b5040f)))))))) (q (q (q (q (q (q (q (w 0xb0e15582ff1385 0x82217fc28d0ce1 0x1eda184c70d0c5a 0xc04184430f8b4a) (w 0xc8e15083098626 0xc2619183090fa9 0x6c4191c8fd0ac5 0xca616b80c9064f)) (q (w 0x20a2197c5a51035 0x16ec35443318b4a 0x146409e433b8b4a 0xcf628f89c6827b) (w 0x190c003896d03d5 0x239c187433f8a56 0x8241f388a5013a 0x18c425886430c5a))) (q (q (w 0xd1c47c82a0868f 0x190c316820907ce 0x7ac00381fc8413 0x8263218209068f) (w 0xd1a1a6c31b15e9 0x159a1a3c6430962 0xe921abc56b04ea 0xdfc1b0818f062a)) (q (w 0x14bc338833b01c6 0xcfc2ea88df012a 0x22ac1ab896711ae 0xf9c31483fd1192) (w 0x1c0f586310cf6 0x82438685b9114a 0x8264f483470c86 0xed405d8031022d)))) (q (q (q (w 0x128427989d9083a 0x7aa018c03f0236 0x7f4003836103a6 0x278c16f40bb8c86) (w 0x32fc1a483950682 0x336c26380a50c96 0xcc428c84ab11a6 0xa342f68b030026)) (q (w 0x128433d898b0c36 0x7f400381eb0b3a 0x82419785750c86 0x188208bc631114a) (w 0x6242f783a9051e 0xd742a8855b051a 0x128433d8b5f19b6 0xcbc452859d0c62))) (q (q (w 0x45c18481fd0412 0x16c19d411b8c86 0x15e2dc805700b2 0x4f419884ed0235) (w 0x7ac104832f061e 0x15c32181fd000e 0x36426f40598176 0xcec02dc4b10a5e)) (q (w 0x154414682631152 0x18c4250867b09ca 0x82419785b9114a 0x2ec0fe800703d6) (w 0x179202cc0590c86 0x7542d2872508e2 0x2c941d780ab034a 0x92c35386c70d8a))))) (q (q (q (q (w 0x22c426284c70c52 0xcc428c84ab1686 0xc24015805700b2 0x7ac05d81170542) (w 0x17fc32181fd000e 0x1fc202bc5b9114a 0x18042af40599192 0xf241f388c907f2)) (q (w 0x2ee47887f08157 0x45e3fa85190fe5 0x216a08dc5df177d 0x21bc42a41d3960a) (w 0x223a125c85b0413 0x14640f142a1826e 0x2843158b9c83c7 0x5560aa85628143))) (q (q (w 0x168425d81e30c8d 0x32220f1c84f10aa 0x18b447543098142 0x216c184c309005e) (w 0x35443441e383c6 0x6e442740d581b2 0xc243f6885b10aa 0x2f9c1e9806881b3)) (q (w 0xd2402a8b9b09a6 0x215464889bd06f2 0x6c184885b109e 0x20c442384e701b2) (w 0x250c3eb40d983c6 0x284316880101b2 0x13c402082708143 0x36625086830ae2)))) (q (q (q (w 0x2b7c03984851801 0xa040848bf68373 0x13c432084a10372 0x6e6341857101b2) (w 0x6e426a810915d5 0x15c434186410942 0x156a084c0d909e2 0x190406c8aeb021e)) (q (w 0x1a0c25084f10ae2 0x43c3c582808373 0x15c4341864115ba 0x6e408480d909e2) (w 0x14c230827e81b3 0x1a0c25081b901b2 0x13c45ae40d98ae2 0x15442ad828b08f6))) (q (q (w 0x4a084c4f10c82 0x43e1a0838f071a 0x6e648f8b770b21 0x1bc04f858f002d) (w 0x5f41a28c5b0e92 0xb7c0dc8341044a 0x13c12e825304be 0x35a42ce85cb0ba6)) (q (w 0x36431583250c5a 0x27e084849b09e2 0x1904190862b0325 0x106204fc09f09e2) (w 0x17ec5ad8593076e 0x64c5a78a25136e 0x36431580a11a6e 0x42424a849b0c82)))))) (q (q (q (q (q (w 0x6e6278862d013e 0x2d3c15089b70025 0x18b40508d370326 0x190406c862b0372) (w 0x27c08484950936 0xbf4050409f89e2 0xbf455340d98592 0x27c2b880a10496)) (q (w 0x20f428c8b068213 0x18c418885b0b5e 0x2b120dcc8550327 0x57424d81b91a5a) (w 0x18ec69f8b5105b2 0x18b469b88b50362 0x2845dc885b09e2 0x15c442a81090fda))) (q (q (w 0xd2431b409f813e 0x16bc45a81b10c92 0x92c3f6885b10aa 0x27e04f86830cfe) (w 0x208c11989650825 0x27e04f87768213 0x28441189650481 0x78e24f8ac48373)) (q (w 0x133c06388751399 0x27c423422589a6 0x9063168686813f 0x92e3dc863f0ff5) (w 0x1b3434a83af1649 0x18a2138c69b0d56 0x8c04f427f8462 0x1e542728ab28047)))) (q (q (q (w 0x1e3426984d7077a 0xc341664281941e 0xd541568281014a 0xa2e31587a68503) (w 0xa0614082a18f3e 0xa12164c58100ad 0x211c2d788550ae6 0x18ac3a8809f1616)) (q (w 0x1fdc053873c850b 0x147c35587610c5e 0x192c1b184551086 0xa041aa82ad1616) (w 0x29e0038833050a 0x140425b81a317f9 0xc3e1da84888613 0x20e2190c3090c51))) (q (q (w 0x12c429243258962 0xc3446e83530492 0x192c58584550502 0x1c142832506aa) (w 0x1d6c18443258976 0x92425f85250d56 0xc3446e82cd06a6 0xa041568325021a)) (q (w 0x2c2c22a8007050a 0x4364c083550c96 0x2c2a184c2ad0641 0xc2432542c98592) (w 0xd8c34d430986aa 0x2c2c22a82810d86 0x2162190c3550c96 0x24419080b70622))))) (q (q (q (q (w 0x4341428981097e 0xb44325814f12f6 0x1aaa048c2ad06aa 0x1154140851f0612) (w 0x2c2c12483550c96 0xb2413742d18122 0x149416885010002 0x1abc37282cd097e)) (q (w 0x2c2c22a86290492 0xa0404883550c96 0x347c1a94001855a 0x21641aa82bf0c96) (w 0x2048c10d050a 0x216415f80911a3e 0xa0a000c10d050a 0x34646a18a630212))) (q (q (w 0x139c04f8009150e 0x174a004c8471736 0x204c06c8379010a 0x139c04f86290566) (w 0x9043f68a3f108e 0x1902004c00905ca 0x27c34185730046 0x133a011c84709ce)) (q (w 0x24273802d0372 0x208a004c023108e 0x74c42a402d8dda 0x27c016809d053a) (w 0x8c43168801108e 0xa9c314402d8012 0x25cc42d82fd1772 0x15cc31988550142)))) (q (q (q (w 0x211c04f8231005a 0x2600488311046 0x1a0c42a802f0325 0x13c43f6831f0c82) (w 0x211c04f80090aee 0x1541ea8b9a805b 0x2e1431f87be8123 0x2446c181c71026)) (q (w 0x18b4400802d0036 0x211c27887ed063e 0x21b4016c09f0012 0xbc42d88550b5e) (w 0x8e004809f0046 0x20c40318b431079 0x216c016835d0046 0x2604f8009005e))) (q (q (w 0x22e2011c8b900a9 0x16e4357402d89ca 0xbe325864706c2 0xbc28f851d0d5d) (w 0x18e1a48bd2805f 0x191a048c0fd0ef1 0x15c324409d80ae 0xc6c0528090813f)) (q (w 0x6c403d82d905be 0x7e40ec878303f6 0x1dfc031807d00f2 0xa2c3cf83131532) (w 0x1f631787a680c7 0x24603e83050f05 0x2d2021c2530085 0x1f43c18063008a))))))) (q (q (q (q (q (q (w 0x1e403d88ee808b 0x1e603e87830122 0xfa434c86d50089 0xad417382b709c2) (w 0x1e0c3a2859d0c52 0x2762022c4b100fa 0x1e54173857511d2 0x1df455586290f36)) (q (w 0x12c403e878300c6 0x1e5439a87a308ae 0x95403c8779008a 0x4b402a40458f4e) (w 0x1140488d6080c7 0x5cc49740458542 0x36c17782f10c4e 0x1ee2908a1480f3))) (q (q (w 0x1bc038810f02f9 0x4a4219805480fb 0x24611a822d0266 0x156c02a80c71765) (w 0x286272802d09a6 0xdd205ac2b51941 0x34b42678d23147a 0x13a433b827d1656)) (q (w 0x4261b58b2a81b3 0x203a094cd2d0fe5 0x18ac004412d8802 0x5f6022886a8267) (w 0x28820c9c0451121 0x11435341b9808a 0x7e6022869283a7 0x12a0fdc0450d55)))) (q (q (q (w 0x114357404b808a 0x956022869a8483 0x186015804500c1 0x9be01580450d59) (w 0xa06022802b0d65 0xa0e01580450d6d 0xa16015804510cd 0x1a52145c02b0d19)) (q (w 0xac348429d8056 0xb2602285248543 0x2b6a168c02b144d 0xac56442e5808a) (w 0xac39c42e7808a 0x114015872885fb 0xac02287108613 0xc8601584b6863f))) (q (q (w 0xc96022802b14c9 0xcbe01580451435 0xcc6022802b07f5 0xcee022802b14b5) (w 0xcfe022802b152d 0xf3a1a3c04514a5 0x11412243538056 0xac48442458056)) (q (w 0x38e02280e286ab 0x7e022802b003d 0x7fa144c02b0511 0x2dea0ffc02b008a) (w 0x6721b2c02b008a 0x1140f6419d8056 0x30e02280c283db 0x421b4c04517fd))))) (q (q (q (q (w 0x452008c02b008a 0x2bfa08ac0450056 0x9e21bbc02b008a 0x11460d4279808a) (w 0x11404043798056 0x12602280488103 0xc1e022802b060d 0x46e01580450235)) (q (w 0x72e022802b0395 0x356015804501a9 0x9c209ec0450279 0xba138c02b008a) (w 0xac05a402f808a 0x11604280548057 0x205a042c28b03a5 0xa7414140b591ae))) (q (q (w 0xdf669a859486f7 0x159a1c8c8df09c1 0x8e21ccc93f05ca 0x544164439b871e) (w 0xec65a78ce6873b 0x21d21cdc39b0025 0x1a426943b59a46 0xeee2e4865c876f)) (q (w 0x7821e0c6270721 0xbfa1e2c2830db6 0x233403f43cf8b9a 0x1fe496897708da) (w 0x158a018c5750061 0xb4c05283d39292 0x97c02243d986ba 0xc143fd404582ba)))) (q (q (q (w 0xf6e5de82e484bf 0x1c121f0c5af1081 0x272a1f5c4910096 0x145c49241e583ca) (w 0x86c04243ef8796 0x161415c84250842 0xbb21f8c6290b06 0x2cdc2b0408b8116)) (q (w 0xa3458143f396da 0xc5e18b8a2e87f7 0x1924140835f03a5 0xc5a1fec60108da) (w 0xa640c883fd04ea 0x5940ec82f084eb 0x4ac0fc86cf04ea 0x24b44bb844d08da))) (q (q (w 0x2ea40a483a70c8a 0x9d618982990746 0x17741408a8b03a5 0x16d408543fd84ee) (w 0x44c31781168217 0x42c1fe83890227 0xffe1b08d2a87fb 0x3d414082731265)) (q (w 0x7a426e84df08d2 0x1b3c0c881d3143a 0x59c085829503f2 0xff449686450752) (w 0x1006189829907fe 0x11ac13983170921 0x644200870105fa 0x191436783a902ce)))))) (q (q (q (q (q (w 0xa5450e892d03f2 0xa641ff810b07fa 0x9d4089410b8626 0x7643d2410b8216) (w 0x1f2c00387d68227 0x1c17d8d0882cf 0xf9c1ab80108323 0x1fd402d81910a5a)) (q (w 0x6463f885ff000e 0x1eb4139c4e90fed 0x13943fb41918322 0x3520c8c19104eb) (w 0x22a44b382bd053e 0xbec01c890b07ce 0x13a427287ad0fe2 0x1fd43ff85af0fee))) (q (q (w 0x3560c887fb000e 0x1fdc3ec86771771 0x1cd43fb4191928e 0x35606a81910b3a) (w 0x6462b583570789 0x22a41f38295853e 0xbec3d687f500b6 0x139406a87f1000e)) (q (w 0xbf633b8b4081ab 0x35613980d50fed 0x9ce52385db0509 0xfc218bc0d51a21) (w 0xf121f8c6290576 0x15ac31481a90022 0x178c0d4ca4707ce 0xc5c2ff805900b6)))) (q (q (q (w 0x1fdc27487ad05f6 0x1fd406a87f90fe2 0x1841c54059800e 0x16613a80588717) (w 0x134c1ea80c100a9 0x5cc49840c1899e 0xbb607082ed04eb 0xbb2068ca4701a1)) (q (w 0x90419286d50e76 0x18bc41e43c5860a 0x1b9c1aa80b487fb 0xa3c3e5829b01fe) (w 0x7440d081f10016 0x263c1ac83a30362 0xacc18285ff11ba 0xd2c15f87f50702))) (q (q (w 0x201c1fe81331072 0x245426c898081ff 0x20e4186862f0fea 0x3fc41e88070266) (w 0x9ea07fc837065a 0x1b3412a826f091a 0x23413286e3024e 0xccc64681a302c6)) (q (w 0x3fc1d1835911ba 0xe9415682cd028e 0xd2c0998839061a 0x3fe12b883c811b) (w 0x42a046c08d0702 0xda40d881ef17b2 0x23ec15a82ea8217 0xb8c0858560824f))))) (q (q (q (q (w 0xd7c1a488c302a2 0x16bc43687e10c92 0x230c22881331072 0x58e1c482848217) (w 0xe7c0fc844b0c11 0xe2408d86bd06c2 0x158449f81b505d6 0x42c0ee82b50abe)) (q (w 0x4cc41c83050b5e 0x37e06f82e48217 0x68e06483271709 0x324324834918fd) (w 0xc5469687b2836b 0x7e20f8c1331072 0xa3441e42658b72 0x9ee4c8883484df))) (q (q (w 0x4c2178b1d00c5 0x164c119822d0122 0x246334883c80c7 0x18fc3d98d2d0545) (w 0x201c04687e10566 0xab606c81e88547 0xe5c1c982a30fe9 0x3ba137c83d04de)) (q (w 0x263c503833303a2 0x1f82077c2b306a2 0x11426941f183e2 0x116595873509ca) (w 0x220c40388a71069 0x22ac1f481ed0676 0x11441281e914da 0x20f441b852b0cee)))) (q (q (q (w 0x20ea0f4c1331072 0x20dc0f482a38216 0x177413c41e98fea 0x29cc1f3856709c6) (w 0x14ac3fa81e9102e 0x2dda0f4c3fd106e 0xe04077427980ae 0x247415a80de81df)) (q (w 0x14ac536893101c2 0x18bc3fa828d04c6 0x2845a7824c81bf 0xb633d84a1005a) (w 0x23242b585e10325 0x205c4cd83e714e6 0x201c2e68835005a 0xa3413780910a56))) (q (q (w 0x209431787f50a76 0x20ec07781e901be 0xa341378091180e 0x18bc3fa830503d2) (w 0x18a2016c1331072 0x1f2c0ec89d509b6 0x19ec14684a1029a 0x4cc41c830503d2)) (q (w 0x1fd401687e10556 0xab43d940918c5e 0x1fd429580b51332 0x24604888170c5e) (w 0x53c22a82490591 0x21c469886d0143 0x24441d80df1712 0x1f8431787f5060a))))))))) (q (q (q (q (q (q (q (q (w 0x20f40998839005a 0x21e04983b6805b 0x20f2048c0930181 0x11415140938e6a) (w 0x25a022c7f5107a 0x11441b883d005a 0xb22022c82507fa 0x192204bc77b0bfa)) (q (w 0xf5a04bc09716da 0x13a406384d1044a 0x2042af40b580a2 0x6ec4b589768183) (w 0xcc206fc299145a 0x7c2010c2810042 0x3860998839061a 0xe541c98465001d))) (q (q (w 0x15ac1c886710186 0x1fd446483e70baa 0x20f433d802d0c5e 0x4cc41c8045102e) (w 0x7ac1bf8d0e801f 0xd444588b77012e 0x19ec016800f100e 0x20ec41280e1107a)) (q (w 0x42c12b400f980e 0x20dc41e81091076 0xbf413d4097801e 0x201c463883b0e6a) (w 0x205c0078837012e 0x1fd2007c83d008a 0x201c49c862f135e 0x2cac33b8349011a)))) (q (q (q (w 0x1f8441280e1107a 0x42c3fa4045801e 0x192405082cc811b 0x1fd439e82ab11a6) (w 0x11441d835d0c5e 0x38441e800f0fc2 0x3e0998839104a 0x14c401d81d900f1)) (q (w 0xac150870b0d42 0x3ec1f4891d056a 0x2bec05484e10e56 0x6243d987630522) (w 0xb42a8855709e6 0x20e4182800f05c6 0x128425483f50266 0x11641e867b001e))) (q (q (w 0x1e64b383e711bd 0x11440b800f0952 0x1322022c0ff106e 0x1af40224097858e) (w 0x30e1b281ec8143 0x20f2070c6050089 0x16bc07085d50ce2 0xdfc01680a1073e)) (q (w 0xe2406140a1808a 0x1fd414985690ace 0x1674317860501a2 0x20f433887350baa) (w 0x1141bf84a9005a 0x20ec00781331072 0x19dc41e40a18142 0x5bc13a40a18142))))) (q (q (q (q (w 0x2361fe808c8187 0x28602280a11076 0x23da046c08d0089 0x38600780450b62) (w 0x2bdc1a38ac10395 0x114589808d0952 0x20e4186800f0142 0x20ea07dc0e10266)) (q (w 0xa72049c08d0126 0x42e14180ff8576 0x1fd41e28b3712f1 0x3ec3f081ef0632) (w 0x167406880a11626 0x3c02284a90126 0xfaa0b7c1331072 0x64e2b088cd166e))) (q (q (w 0x3440508b1312ee 0x11425480930b3a 0x23d448c4045801e 0x15840d88b37068e) (w 0x2c4c02287cb02de 0x23407d87e10142 0x116049859d001e 0x13cc328845f0aa1)) (q (w 0x6c440b8d1d17da 0x16740168561119a 0x1ecc18287f50126 0x11418987cb062a) (w 0x23441d80fb0fc2 0x3840998839001e 0x63406b80f6801f 0x1160d88b7e805b)))) (q (q (q (w 0xa72007c00f1065 0x32463f408d8562 0x2865a483528127 0x31645b80c515a9) (w 0x2b0a045c08f0115 0x176c133408f9a6a 0x3ee1868b0881c3 0x21621284210109)) (q (w 0xe6a004c00910b1 0x720b7c07100de 0xac0fd401d969e 0x7a6003800e8397) (w 0x24e099809317b1 0x213c45d8d4510a9 0x7ae2ce885b0fae 0x15420d4c05b0351))) (q (q (w 0xb8c05f41ed851a 0x8cc1c6806483e3 0x8ce18a87be80cb 0x165212bc67b079d) (w 0x20c1cc406380c6 0x12c446b881884cf 0x9fa137c007001e 0xfb42444275930e)) (q (w 0x2ecc0a980a30872 0x13cc07681991a2e 0x10e405140ed80e2 0x27d44e789f300c6) (w 0x1c240cb8101020e 0x179c33d85390c5e 0x2f1c543830e8147 0x13ec5d9805109ae)))))) (q (q (q (q (q (w 0x155c07680a30332 0x14e424c87090aa2 0x179c33d862f00e2 0x235c05d40718266) (w 0xba44b388028147 0x3b631482030566 0xaec0c8890b0371 0x3d42b58b490a5a)) (q (w 0x28c4b7896702d2 0x1eb43f883a507ce 0x12c4076822f0fde 0x2fac01387fc81db) (w 0x3b607680278266 0x3c07ac12d12dd 0xc14080c133000e 0x1ffc09e81288333))) (q (q (w 0x3b407882050332 0x4a60998007001e 0xaec296800b01c5 0x28c4b3856b02d2) (w 0x1fc41d283e712de 0x3c411782fb0fde 0x2ec40140a381da 0x28c25880bb80f2)) (q (w 0x28e003800f0252 0x38e3ff88b10fdd 0x15d401f84f316b9 0x38e47880e281db) (w 0x65c14689cf1811 0x19ec279855b0aa2 0x21ec17041298942 0x3024195859d140a)))) (q (q (q (w 0x2fec1468159029a 0x156c2a88ac502f2 0x3c25884a10cf6 0x3a20acc133000e) (w 0x56427286d70a32 0x3c25880e30252 0x70403b80a3000e 0x18bc33d837f00e2)) (q (w 0x2014272815881c7 0x1c00785190252 0x1dc408862f0146 0x1c40e080e30cf6) (w 0x237c08940e986fe 0xa2c2ba83e90f8a 0x16742dc81d30c36 0xadc07486470c9e))) (q (q (w 0xc143bd8629056a 0x38c40887ef0962 0x28c2508007001e 0xdfc03881c100ee) (w 0x3d42f3862f0cf6 0x1c00780710382 0x1da038c1330c5e 0xbc38c40778cf6)) (q (w 0x29642b584750bca 0x5343e281d91286 0x3bc25880bb0942 0x1c00785ff060a) (w 0x2ee33d82ff04c6 0x6c11381e300a9 0x45c60980d51a5a 0x4344588b770fb2))))) (q (q (q (q (w 0x1fbc33d82ff000e 0x18bc2f3807104ae 0x1c412b85810176 0x337a05dc5e70c5e) (w 0x203c1c080a3024a 0x1c412b82ff0ffa 0x179c317867b00ee 0x2ee05d80e38266)) (q (w 0x284c250814d0fa9 0x1ffc1c083050146 0xbfc07180bb1022 0x19ec03b807104ae) (w 0x1792038c5e70c5e 0x23c43ff407786ae 0x1fdc03588088147 0x6bc06582a88177))) (q (q (w 0x1c422864713ce 0x273c2df859d0b7a 0x12c405140e380e2 0x7c2051ca611022) (w 0x1c00780a314c2 0x38c2ce85bd00e2 0x202405387e28147 0x15ac23a85e4814f)) (q (w 0x2cf419081dd127e 0xdf404940e38c52 0x23c16f4093869a 0x22cc5bc80691a0a) (w 0x4cc32583490126 0x1742f24069908a 0x17614e830903aa 0x1de1f48077195d)))) (q (q (q (w 0xaec0448b791011 0x7ec38c807700ba 0xc4c52c8629005e 0x211428f851d0f9a) (w 0x160403484b11152 0x4cc4218007001e 0x5f41c382f080bb 0xad41f4806985ca)) (q (w 0x36c047c2b70722 0x22ac02d862f0fee 0x12c43da83150c52 0x1c007807118ba) (w 0x179c2ff805d0346 0x17603885bd0146 0x16f442288d30fc5 0x1da049c05d00e2))) (q (q (w 0x74c044829d0d8a 0xd8c5608b7903f6 0x160428f851d014e 0x2114003800f0962) (w 0x17fc04988a90fc6 0x1c42de80a30bce 0x17602e8007001e 0x354182802b01c5)) (q (w 0x18bc38c81fb099e 0xd7c323802f0b72 0x3c2c0864b06c2 0x5d2044c845000e) (w 0xf0414a40938aea 0x9bc40c852f07ce 0x1c00788a90962 0x70466a87e2814f))))))) (q (q (q (q (q (q (w 0x1fdc11f82ab00c6 0x7bc05380930c5e 0x18a421984390032 0x1c1dc800f0962) (w 0x28c02e8b930b26 0x4d2031c5e700e2 0x1f3452c81fb0056 0x147c28e862900c6)) (q (w 0x317404484b1108a 0x17fc02e83ab1726 0x16f40388007001e 0x5b404c405d8146) (w 0x297c031c5030a0e 0x16e40e986290d8e 0xd8445886470462 0x21140d7864b06be))) (q (q (w 0x28c02e8007001e 0x1e2f380710b7a 0x15e202ec1330af5 0x4cc3dd40718266) (w 0x24e09987e88113 0x13f204cc1331059 0x4cc40f40a38266 0x3560998856814f)) (q (w 0x1ff2071c13310a1 0x4cc42540e98266 0x3d6099868881df 0xcaa086c1330fa5) (w 0x4cc5ec41138266 0x4960998c5e822f 0x30ba094c1331965 0x4cc38641598266)))) (q (q (q (w 0x4b6099812c82db 0x8120bac1331a09 0x5e631781338266 0x3a0bec515001d) (w 0x2fa407741998a1a 0x6be68f80088347 0x38a0dcc2d501dd 0xc6c06241d584be)) (q (w 0xc618d8030818b 0x8a016c3030059 0x1a04167402389ca 0x17e28c805e83c7) (w 0x3a0f8c435001d 0x10b40074203887a 0x89e21d800e840b 0x3a117c533001d))) (q (q (w 0x4dc00742578a6e 0x4c6098800e826f 0x3a12fc437001d 0x143c00741398272) (w 0x3e289800e84c7 0x4fa137c4ff0885 0x13fc00b413f89fe 0x5627f8014802f)) (q (w 0x18a13dc4ff0a85 0x301c03640638c4e 0x11e023804880db 0x194a024c4e903c5) (w 0x181a0cbc1971176 0x4320f1c605089e 0x4362fa80e90602 0x301213fc96f03d1))))) (q (q (q (q (w 0x21428442958016 0x189c15d818b02d2 0xe8c1d2823d043e 0xe140908337066a) (w 0x87e25880788317 0x8f60f4862f0fb2 0xadc04580dd0135 0x88409083850972)) (q (w 0x1ae4140828b03c2 0x6fc21286d10d62 0x2d5444e826d125a 0x15840d082bd008e) (w 0x1f9c54d81ab0ad2 0xcb42be409b8fca 0x3745ed87da81bb 0x5e40f486290136))) (q (q (w 0x86c375829a81bb 0x77419983a30642 0xa541c08741131e 0x18bc3ed83490fb2) (w 0x3743138bdb0cae 0x26c33a85ff0fca 0x2ad204dc1e902f2 0x1f8c3ef89b109ca)) (q (w 0x1fac02b86470a32 0x1f9411e87dd0136 0x141b4409b83d2 0x7ec37a812b079a) (w 0x6ae0d2896e81bb 0x1fac2d7856103d2 0x88604d80070fce 0xa2c314809512cd)))) (q (q (q (w 0x3741df82210642 0x83c1af81d303f6 0x147428f855f0c92 0x7a446185610a32) (w 0x1c3f387eb0b5e 0x229c04d40dd8136 0x9fa04dc0dd0cee 0x1f8c317809b130e)) (q (w 0x3bc2cf80e28137 0x88619081fa81bb 0x98a11ec4ed1171 0x9b64cf897f1a72) (w 0x5fe0cc817f001d 0x16740b688ff01b9 0xee453440dd98ba 0x4dc12b826282db))) (q (q (w 0x106c2428b5c84ff 0x2fec08882dc852b 0x98a088c5570aa2 0x2e7442a429b8272) (w 0xaa6098800e8547 0x89c156c22f0331 0xb3e1018592844f 0x4c416789f50271)) (q (w 0xb3e0f885988273 0x196a16acd7d1b25 0x173c02a84d302ba 0x58e1c3816285bb) (w 0x66205bc08b016d 0x134c26b854708b2 0x98c22c8c0c85c3 0xba61708a5d001e)))))) (q (q (q (q (q (w 0x2582175c18f0489 0x21b442d417382e6 0xc143fb41fd83fa 0xbc60138d2d18ba) (w 0xbc417dc62f0011 0xf4038821685fb 0xbfe07a8656842f 0x3372180c0cb1175)) (q (w 0xb640658055038e 0xbdc45b834d05b6 0x1ee216dc2fd05e2 0x6c40d183151246) (w 0xbdc1a682d91b26 0xb6c02882fd05e2 0x33419141a3980e 0x3360d1836b0362))) (q (q (w 0x85c10981e70edd 0x68c603803d00e2 0xbc417e8cdd0046 0xb6c028805305ee) (w 0xbc201ecd2d019a 0xc4c3eb40718652 0x28e05184d2819b 0x1c401e83150f69)) (q (w 0x7241ee403d85fa 0x135c4c480190336 0x25ba038c0c916be 0x7a462e8109025a) (w 0xdcc011412d8012 0x70c68e419b86e2 0x72617d812c8347 0x32c05185c900e1)))) (q (q (q (w 0x196c32b80f51176 0x84e125880c80e3 0x180c30485d90489 0x3e4016818f07ee) (w 0x204c5a580a50522 0xf1c49189150362 0x215462b884f01b6 0x34b440087bf1046)) (q (w 0xf432d8c070b3a 0x97c156407180e2 0x92e6038c9681f3 0x92c051830101e9) (w 0x196c32b8071069a 0xefc070810a80e3 0x167c3148b4901a2 0x12c442a884f18ae))) (q (q (w 0x1efc411881300b6 0x16744af81288147 0x1c6038865b1656 0x32c070c59d1221) (w 0x1c407ac65b1b26 0xb7c0e3817480e3 0xeca085c2df038a 0x4a65ea807109ca)) (q (w 0x5d60bf826d099d 0xa8c40988a903fd 0x72409481751002 0x8c1dd807109ca) (w 0x2a820e2c0710196 0xa1c4bb82810896 0x167c02d84b101a2 0x315c3df88550fae))))) (q (q (q (q (w 0x71460381a3109e 0x1394043812902ea 0x196a094c07107ea 0x32c09482ff1176) (w 0x82c03e80148253 0x267c13140158452 0x16745d64175801e 0xf4a094c1290cb6)) (q (w 0x324276890f0362 0x4a603881290347 0xb43b382b704cd 0x7a43da884112de) (w 0x2cac3fb8c11014a 0xb6094862f0252 0x135c1ea810b0b9d 0x4a460880710cb6))) (q (q (w 0x68c094862f005a 0x11ec2a9402d80e2 0x1c60a9810f092a 0x2ba2016c0f50059) (w 0x7c40bf84d705c2 0x2c7a07ac8b706d6 0x160a085c02d06d6 0xc1c0e982810bb2)) (q (w 0x86c10e8121023e 0xacc1998335041a 0x2b1418b82130702 0x167422f819b01d6) (w 0xf433b87351772 0x11141b9836b0692 0x30440f4802d116e 0x2f0c406410b8216)))) (q (q (q (w 0xdac085823e8253 0x3d464b410b805a 0xf9429689be81eb 0x634175419b9046) (w 0x66c0d1c3a3074a 0xf407a88550f7e 0xb445b84450692 0x3d607a802c838b)) (q (w 0x2041f3873f0321 0x63e140818f03a6 0x47c02680ff0671 0xa6412281bf0446) (w 0x1b940c783a9052e 0x1841418b490da2 0xe141c184b10502 0x1efc0cd88131046))) (q (q (w 0x3d4051858110aa 0xd2401e82bf038a 0xb445b844506d6 0x8c603810b05c6) (w 0x211c016837306e2 0x1360d28368807b 0xf6085862f0079 0x7a2030c8471a5a)) (q (w 0x184696836b0176 0x184317802d007a 0x94c10a8118805b 0x98a01ec2e90b9e) (w 0xf432d406194ba 0x3a01ec02d0cae 0xba44498a3d14fe 0x3d658f80bb97c2)))))))) (q (q (q (q (q (q (w 0x303201ec02d007a 0x98a07fc26302ea 0x4c4543810b981a 0x364c58f811f8552) (w 0x35ea01ec03d0cae 0xf20c7c19914ba 0x200201ec02d01ea 0xb407ac7ed12e2)) (q (w 0x37c3eb403d807a 0x60c016811881bf 0x5d201ec03d17aa 0x3d426784d314ba) (w 0x3d601e84e5005a 0x364c0d3804f0121 0xdb45c380908233 0x24652e811902ba))) (q (q (w 0x13940168b1f09a6 0x196a01ec0f5007a 0x3d65f082dd15b2 0x46601e84e90765) (w 0x5ea0bacb530179 0x13a405a8d930692 0x36bc35d80b6816b 0xd2c47082cd028e)) (q (w 0x2d40c1881311c6 0x12ec3f688010556 0xf4078802d0266 0x2a1c2cc40b58232) (w 0x21d41ba8251016f 0x12401e41199b26 0xed46124049816a 0x29ac6c940b5847a)))) (q (q (q (w 0xecc5fb80a5018e 0x4cc3f688010556 0x51e01e84e9005a 0x1a0425081970ab5) (w 0xf42748049028e 0x2b144d78058807b 0x173c4d0846108be 0x26c39a827d0266)) (q (w 0x2cac1a48677005a 0x12601e80d9007a 0x12443a815d1221 0xf439a859d1656) (w 0x2cac4be80e08093 0xf601e80490e6a 0x29745e3801701f1 0x94c1a2810f00fa))) (q (q (w 0x2e1c0ed401780aa 0x14c23084d714ba 0x68c3df4017802e 0x1efc18a804990aa) (w 0x1cc232823906fe 0x5bc5d9855704f6 0x117c26b8a5d170e 0x19445f08939088a)) (q (w 0xb400b83490176 0x12200bc9a1007a 0x1cc232823906fe 0x1e3c5c38ccd04de) (w 0xd240168a5d099a 0x196c5f0844506de 0x315c1de84d7061a 0x196c2a580bb0fda))))) (q (q (q (q (w 0x5e01680170ca6 0x3942a3818f01fd 0xecc00b80a3005a 0x2ec08f8d92802f) (w 0x37c4114059914e 0x21541798311042e 0xd0c01981cd0f7e 0x16743f681df034e)) (q (w 0xcc52e89108067 0xf4016859d110e 0xe3c0c34033802e 0x2f241c5804880fb) (w 0x21543df819b00b6 0xd245f08445035e 0x5c02c80330cb6 0xb401e82e3065a))) (q (q (w 0x6642a384d28067 0xb54085404982fe 0x12632b8049150e 0x55c26b8a87001d) (w 0x3034030405982ba 0x94432980b709ae 0x12402c837510ea 0xd2c0334049805a)) (q (w 0x1fb40d782a71026 0x149a02cc033005a 0xb4030c7ed035e 0x123c12240678066) (w 0x208c0cd86030c0a 0x8dc20985d510aa 0x57c09f806f02c2 0x134c5e3854d0032)))) (q (q (q (w 0x167403380a509ae 0x196c0288141009e 0xcc02486571b26 0xf5c02c404f802e) (w 0x13c4ca815d0f1e 0x442028c02d0066 0x1cc03782a504f6 0x6b45dd82370ca2)) (q (w 0x2a1c20988650e92 0x2aa40fd40198032 0x2b414e828b0102 0xb2c07d830b036e) (w 0x208c3df82a71026 0x17543f681af10aa 0x135c5e383ab0032 0x13c1a4899500a2))) (q (q (w 0x5c016803d0092 0x10c08740178066 0x8940ba40198cb6 0x2a1c5fb8c97076a) (w 0xce00b84e9099e 0xef4019811918ad 0xb45fb84cf018e 0x5e004801709d2)) (q (w 0xf540488a5d01e9 0x366402e4033899e 0x5b408281030836 0x125411781990aa6) (w 0x6400a825d04b2 0x31c05e80f505ba 0x2f8432d8033016a 0x133c1e883d509a6)))))) (q (q (q (q (q (w 0x294030401589ca 0x5c00a84e509a6 0x23fa00ac02d007a 0x5426b8aad12fa) (w 0x54480855e802f 0xf43178017077a 0x4e409b8210802b 0x660f8800f002f)) (q (w 0x4d2019c015108d 0x26c0f4896f0556 0x5600a802d0066 0x2722016c2af0119) (w 0x24c2019cd8d019e 0x10e297803d82ca 0x15414d8131034d 0x6640f8820317c2))) (q (q (w 0x124412286088093 0x181a028c081009f 0x9142d9805987d6 0x77c009405d8512) (w 0x30c14080c080c3 0x9dc4188231159a 0x2154055882280cf 0x142037c0151062)) (q (w 0xc7401940518dfe 0x6c4019cb4b05b2 0x213c42a81eb1246 0xdac00a86431342) (w 0xdac01940739702 0x2360618b128067 0xac401683770506 0xaf431480918786)))) (q (q (q (w 0x158406881a1037a 0x1fb40d78c570ad2 0x20c442a8231173a 0x213c2cf88548147) (w 0x1ce00a80730146 0x18244bb8297037d 0x12442ec800c8147 0xd4c36886ff0146)) (q (w 0xae462b85a70786 0x204c2cf89230c52 0x213c41888550462 0x1bc1fa8015057e) (w 0x1cc00a8c8500e6 0x27441178012801b 0x1714098804919ce 0x1261b58b811b26))) (q (q (w 0xa040fc808111ed 0x78c02c4073850a 0x13a056c5b300b3 0xa0437f808111ee) (w 0x20447b819c809f 0x56c02440819626 0xad41e087ed05ca 0x2d648e89f9095e)) (q (w 0x10c1d340bb8bbe 0x11468e40438186 0xb1c0a2404586d6 0x8c448e8ac10122) (w 0x291c57b80919062 0x14205ec5df0462 0x10c140838b1626 0x1141f787d70532))))) (q (q (q (w 0x177c05e87ed0092 0xfd452380bb1002 0x10e19688310462 0x215441880830169) (w 0x1ca024c015001a 0x16205ac38b1626 0x244149800b06b6 0x20041fa80450fda)) (q (w 0x2e02382311156 0x75c02c808d0169 0x11c00587d70532 0x10c02485691156) (w 0x8c4006806f07ea 0xcb400a88551062 0xdac4ae87be8017 0x2c0d780cd062a))) (w 0x1ca005c009001a 0xacc17689c507e6 0x204c0c188011626 0x87))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389091381),(3,17114734827),(4,2080888),(5,1144053409680990395),(6,139654957236458),(7,13557252186),(8,277322145546947578873340215321),(9,13825851550),(10,2072789),(11,8892393622245230207066),(12,8892393622246438428762),(13,118761551470749),(14,8744716069821694279861),(15,68727060734007),(16,277322145546947578873273106456),(17,1013427027637010588),(18,1139542662825025693),(19,12215058489),(20,1053944579600760895),(21,218257487749171),(22,218257487732787),(23,222659493978156),(24,72846082571938719637774489),(25,5132036484032476596724663793778844),(26,13826056386),(29,145140367032329),(30,51682751029279),(32,11275534473),(33,628929761722709070522148831288),(37,224855228514332),(38,22971509263769393049149468),(39,34155290701926161249976348),(40,117269973818102245514002460),(42,13691617436),(43,15704498285),(45,6107160601),(46,279807697474833159517339107356),(47,3680006817038777239257711377067613293386104853),(48,8670897558983346995354),(49,85232664893609171287957532),(50,72846562340409222574235817),(51,76774611473983991466983487),(52,1582203756519751123761231344877586),(53,6107390007),(54,77380587521269540660355244),(55,139654957236424),(56,2620653380252769729658410801054319183784026248),(58,68725584339017),(59,1648379043382935619),(60,5503524919),(61,68725181661261),(62,67102282895142189979091094),(63,563012083076735017),(64,7971947649860882633625256040267806),(65,7583752239),(66,32342123319906909152313362),(67,972894630990749858),(68,10201530392),(69,279253966913708051),(71,24785857246407215896838166),(73,12080578612),(75,382851052867067955),(76,14228062292),(77,17114234932),(78,15704498268),(79,15704498236),(80,1751946989794771003),(81,88255754282461331823304738),(83,13422755912),(85,7583998025),(86,34156213178744735455903772),(87,382836756598431752),(88,1080992567657357396),(89,414377900465627165),(91,1062978718099087530),(92,683368291194011359987143745544),(95,140204644991030),(98,9334971336238478729369),(102,139649252007993),(104,62129655398479),(106,16912449656),(110,15704457325),(113,16107110512),(116,12214796342),(117,9408979016955557527610),(118,72846082603476562755264665),(119,15704457322),(121,1080963977402253422),(128,140200216281208),(132,1148557008301416629),(134,12215189561),(137,101717040758936),(138,68726658072629),(139,7859159752197920850084),(141,215511863255070),(142,68725584338997),(146,131957100445816),(147,486422848375021603),(148,1080966177365033023),(149,4612194984564143751209),(150,139100436209784),(151,1071986469458518211),(152,102814874558554),(157,46733002711075),(158,68725584338968),(164,34088618950685),(166,77380661380295731948413097),(169,1058448727709327517),(170,828761842943410244),(172,98964436090941),(173,50033483767839),(177,215509514051639),(179,11275026472),(181,1144030867007447131),(185,5503442975),(187,8633977015148269445156),(188,17114234937),(190,122059347935322),(192,9298230999066229555356),(193,139650460467263),(194,1135035763185582140),(197,3948013092329243475999),(201,267420741148032812745658662940),(204,14899822682),(211,1058449279075770522),(212,277332119849096244257383366681),(213,6107209763),(215,17047126073),(218,7859128219851824275564),(220,128655075131449),(224,140201558532283),(229,2804202367019250974748),(231,72846340749793457857699976),(233,213310356422684),(234,131953610063929),(239,1058448729051619482),(240,10846928735012546469922),(242,8670811988390464225443),(244,2089050),(246,9445881507353825247406),(248,129206375243866),(249,46734143463449),(250,1024045),(251,14227562551),(252,216059135492124),(253,217708402933788),(254,139654890078261),(256,71335294173754012357468323),(257,129206240960602),(258,113813212455002),(259,563009330606399525),(260,139654083878965),(263,7584186447),(264,132507192090782),(265,1080966177365360752),(268,68727060734029),(271,6107504695),(272,3357681261968605069340),(275,129207717453914),(277,123157786050642),(279,123710025097306),(280,1736787),(281,139648178266169),(288,222656205258780),(289,12175328522440708546626),(290,4169315483214023999516),(294,1148521271623278765),(295,563012083076710453),(298,220457182003228),(299,123710024704090),(301,1080962874132283447),(304,737844908359152768862789140514),(305,14899429466),(306,1769983380348567580),(308,8892407131947151327391),(312,125239032658703183214094897747641415933970),(313,14462756321576257994782),(314,116560716284084),(316,15704498235),(319,123707608784986),(320,213860246470686),(321,217708537167902),(322,215509513912350),(324,34156213174244984521736220),(325,213859441066002),(326,140202833862830),(330,8818588621107931717768),(333,999905782454829146),(335,5503500323),(336,216058464321554),(339,139650460450867),(350,7584186415),(353,563016477566214173),(354,954873084648456250),(356,3431499767861028945948),(359,1062978718434410586),(360,213860716535842),(363,959367338091905177),(370,319780864592691218),(371,14351918200906983030806),(374,382836758343467039),(378,9335137992514502819922),(380,68726725189715),(399,2804202359321729925138),(400,218259165700130),(402,18777536133840748870547120295097122844),(407,27505866598602031528951835),(414,68725584076829),(415,486435492557193234),(422,959370087005331609),(425,1751946988720971810),(427,573487),(433,8389042221),(436,22971509232241996432949276),(443,3136257265096450080786),(444,486439342995578908),(445,2877989338365145890834),(453,2877975834164675854366),(462,3431499767861029085228),(472,918837140468916378),(480,4698071091),(492,7969952775286391480356),(493,3947923017586239062034),(496,131956428742765),(501,2988723862498156314652),(503,6107603021),(504,33249445018057416978685980),(505,4161208365),(509,77380661380305078602768558),(511,563001084470493213),(520,1053942379637981243),(543,1486237360290619461),(552,761933),(584,1513254010252525640),(585,1513271052884099148),(599,5704704019),(723,7181344845),(762,100066833408057),(778,128657894359165),(849,3252489),(860,3186987),(863,3252501),(864,3252517),(890,3252549),(912,369325957850538004),(917,5503574038),(922,140204713017569),(925,10773384958046126833704),(933,508939747201572905),(934,828761848514101396),(939,30790016974889),(957,68723637944349),(962,101167217483883),(980,7382491183),(1034,139654083879021),(1071,846776796510625849),(1078,8389492789),(1079,8389533749),(1082,139104127639708),(1085,1351788),(1107,140754468823227),(1108,745551),(1109,671823),(1110,7010587006258583486614),(1112,8389361723),(1114,8389533732),(1121,8389533788),(1123,8389533755),(1129,8389361717),(1130,8389484636),(1131,6308905033),(1132,62129588314185),(1142,7584178244),(1145,8389484604),(1155,68725181423645),(1158,8389238857),(1159,959370086870974617),(1162,32439351566358),(1166,696370),(1168,8389484580),(1169,7584178212),(1171,8389304349),(1173,50583239802953),(1174,62129789829161),(1176,6308929558),(1179,5503377443),(1181,5503377461),(1183,7382425635),(1185,7382425641),(1196,1080963973643911227),(1197,51683153862681),(1199,1613932),(1203,5503524886),(1207,745522),(1211,62129655382057),(1232,131957302050973),(1233,855785096552431639),(1235,1080980467190964308),(1238,117111478722713),(1240,8389484612),(1245,1144042962441273469),(1255,132507057873052),(1257,8301940156211544694937),(1269,139653681225796),(1286,131953878605916),(1291,7181017129),(1304,67706893401418442776707220),(1305,382838407678042141),(1315,7449755727),(1324,8388976681),(1328,123157785583724),(1345,32643985853457485873356828),(1347,13624737989),(1348,499930348118155272),(1352,77379554490087314904653984),(1367,423388948615307290),(1376,5503361059),(1378,9445746394416664510616),(1381,562980742968352793),(1382,46734747664413),(1400,109963645927482),(1403,7583735853),(1414,4169450580208131653679),(1415,5704753181),(1416,5704523805),(1417,46733405388829),(1418,5704917069),(1423,139650460467352),(1425,8389304397),(1426,698225990808482368784529850389),(1427,68724644552745),(1439,68725584338964),(1441,68725584339004),(1442,50583239802947),(1444,5503410211),(1445,1139513522209980564),(1447,112162871140533),(1454,8560262142083779338376),(1455,118761551470745),(1457,68726725238869),(1460,68726725238861),(1466,62129655504975),(1467,8389492795),(1468,1071986469458370723),(1472,139104060137653),(1473,815244452293714068),(1477,7181082669),(1483,1080966173539803194),(1500,140754468823221),(1514,139104395993275),(1519,954863187835650087),(1532,4464440851152175808532),(1539,139104395993269),(1544,140204713058485),(1546,7181033513),(1558,11073847364),(1568,62129588068393),(1580,138554573144173),(1582,1835128),(1587,131957099831356),(1591,139650460450901),(1623,901187),(1629,5704851478),(1636,1080992565644075062),(1646,92369178271801),(1669,4899397673),(1675,10805797016),(1686,123709353795737),(1690,11476992165),(1702,139104396075233),(1716,140754468569269),(1717,8892389092256921264297),(1721,140201960308790),(1748,68010047270111171422224520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464785 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x105401ac42f0069 0xfc24d812f08c6 0x1fb43df84f3018a 0x50451980af10ea) (w 0x19c1de83cb00a2 0xa0435180810076 0x17541fa811b0506 0x177c4188231148e)) (q (w 0x2840e9404583de 0x5541e180478796 0x2c4c1f98c6f0632 0x20c41188045070a) (w 0x2c441d440459026 0x5a401e4049869e 0x1240278385074e 0x177c02287d70532))) (q (q (w 0x1bc1fa8a470086 0x5442a88310462 0x16c4144403d9026 0xacc176804380ba) (w 0x204c0c188011626 0x31401f8da8808b 0x159c3df83df09e6 0x1f5c351803b015e)) (q (w 0xef41c182990506 0x2b3458980490fda 0xee1fa80431466 0x10e49682990159) (w 0x31bc18c804702a9 0x10c3eb8caf07e6 0x11401d83851626 0x20c4118806f07ea)))) (q (q (q (w 0xf4409801510aa 0x8c4455800d0016 0x10cc01a400b802a 0x5541de8463082a) (w 0xfc062849b0b86 0xc143df880109e6 0xbdc0d780cd062a 0x2441882310016)) (q (w 0x2e006806f002a 0x2002006cb1507d5 0x2f540054035860a 0x12ac28d80b28077) (w 0xac41bb8096807b 0x28cc16881d28087 0x18a409d85a71716 0x204c0d782a70fda))) (q (q (w 0x2c427803b180e 0x8201dc0151062 0x353401d402182e2 0x9dc3d4400b8016) (w 0xf6a01dc1730716 0x18a41e084af126e 0x11e0218628808b 0x2d14015404985a2)) (q (w 0x16614186290c4e 0x424005c00b108d 0x1740fb80ea80bb 0x17600580150fe6) (w 0xa6414b83691245 0xe941d481290052 0x6c45c140679692 0x4340138923020e))))) (q (q (q (q (w 0x62403381d50372 0x117c1a4806d0aae 0x145c6b4865700a6 0x3ac39a82bf0a36) (w 0x12ac60386770212 0x14e00581e900ba 0x1b4437f84910145 0x19e5a489230142)) (q (w 0x22c586817106f5 0x1fe401482b3122a 0xf0c4ac8b7500ce 0x131c5a484c507de) (w 0x1b2037c4ab1256 0x6c4279885f06e2 0x9c18289230fe2 0x24ac03781d50372))) (q (q (w 0x167415f852b00a6 0x19dc08480eb0e6a 0x7a402e84ab180e 0xa8413940538016) (w 0x23b41f882bb0786 0x12ac5a486290316 0x34414b832480db 0xa43a583a302b6)) (q (w 0x12ac4ac806d0ff2 0x23b41e180668053 0x6e41f885d911b2 0x195c1a4802903aa) (w 0x167415f851b0a2e 0x19dc08480eb0e6a 0x7a402e84ab180e 0x11b430240298016)))) (q (q (q (w 0xa2c14b80510c12 0x50c0918121065e 0x13141f78aaf0786 0x24ac26389591692) (w 0x167402980290956 0x301c08480eb0e6a 0x18bc00581e900ba 0x2c33b8bb90016)) (q (w 0xcc62087c88053 0x2e0400a88291342 0x144035880480a3 0x20a43f989230362) (w 0xa400581e91082 0xcc3e64051802a 0x12bc0128b81063e 0x29426387f70a36))) (q (q (w 0x248c0d883ef1696 0x14425588ed0786 0x5400581e91082 0x144255822b0052) (w 0x20fc00581e90052 0x304400540258052 0x18bc0054025804a 0x209a012c0250067)) (q (w 0x64a028c0150052 0x13a029c305070e 0x91430480530156 0x13e255815b01a2) (w 0x13a029c4af06ed 0x2e0442087f70b3a 0x1c0f4851b0a2e 0x144012800b0052)))))) (q (q (q (q (q (w 0x20c4558058809f 0x13c42087f702b6 0x9400381e90956 0x9602880290016) (w 0x5441384ab0455 0x94014800b03d2 0x2c44a140258066 0x24b441540298f92)) (q (w 0x94096404f8f92 0x1fca012c00b0c5e 0x332419f40519276 0xf431482ab0562) (w 0x5411882f500a2 0x94005809b03d2 0x9d433b88a680a3 0x94005801500a2))) (q (q (w 0x1fda028c00b0c5e 0x14411886290556 0x2c00a80250136 0x2b04023400b8066) (w 0x56c0224015807a 0xce12d87fa804b 0xa6a014c0290fe5 0x612022c1990406)) (q (w 0x11e005882f06ba 0x158c2af82490099 0x2c8c02481d2809b 0x12609d8363120e) (w 0x124028c00b10b5 0x5a024c7ed061a 0x2fa00bc131139e 0x26c02cc6290556)))) (q (q (q (w 0x2c02481e90956 0x146401e837880bb 0x17402b809b03d2 0x11a01ec049000e) (w 0xf43ef8831000e 0xefc1f183f8807b 0x74c382828b0926 0x18a456082b10096)) (q (w 0xd8c4838042808f 0x12a406a813b0c52 0xf404c80930016 0x2c48380d48087) (w 0xddc2dd833e8093 0x26406a85630092 0x2c16082b1055e 0x2640498043123a))) (q (q (w 0x2c422403d807a 0x1fb410480508087 0x214c57b80148093 0x47400581e90956) (w 0xf402481e90136 0x20bc437882a802b 0x2c01e80150fbe 0x114412382c8802b)) (q (w 0xb4a01ec1510ac2 0x2da2024c14f02a2 0x2c02c405d8b6a 0x1ae413040678962) (w 0x11a036c1d3010a 0x189c16488231152 0xf64165804909ca 0x2c9c45a835d11a6))))) (q (q (q (q (w 0x12ec1b187d70376 0x11e3f68051002a 0xfa42b5835703c1 0x2b0431482ab005a) (w 0xbc0fd86dd0962 0x16e40fa81ef067a 0x194009402d90da 0xb0c108822f1002)) (q (w 0x5c164827f04c6 0x234c40985b9005a 0x1fb400081fd10da 0x11c00a84bb03ea) (w 0xe72000c00b00a2 0x11440db81510442 0x230c12788b50c92 0x2154016c3630b5e))) (q (q (w 0x12ec02880010fda 0x19c0f44001802a 0x25ba023c0010136 0x26c0f48561040e) (w 0x4003804700ae 0xcc2d7824e8093 0x26c0f484b10c5e 0x602380010092)) (q (w 0x211a00cc5bf0031 0x45441f40338002 0x7a404d800700ce 0x5425d80010066) (w 0x12ec0168840808f 0x11c019809b002a 0x12c402c40018002 0x4019809b03d2)))) (q (q (q (w 0x16ec13240018016 0xb60058810802b 0x214a019c00b1041 0x2c41740478016) (w 0x16600587bc8093 0x1ffa032c00b01a9 0x2c42640678016 0x1ce0058c5880df)) (q (w 0x182005c00b0301 0x18613f8017044e 0x1940ac80dd0c91 0x21600080088103) (w 0x404280070101 0x21625080ec8103 0x95c0ca80e700f9 0x15b203ec1df0026))) (q (q (w 0x4401c81d71512 0x22e25881a88023 0x243f6830d0101 0x2340bc8080811b) (w 0xbbc06b811a8103 0x4a046c1dd127e 0x209a009c27f044e 0x17a048c6470a32)) (q (w 0xc3400040938486 0x25e00487ed0003 0x604b80010135 0x204071886f00c9) (w 0x604b809b0002 0x13940434081857e 0x182c00540978002 0x8c1008ac516ba))))))) (q (q (q (q (q (q (w 0x34b404b84a109ca 0x744456400b8002 0xf9c01c856b0fae 0xdc069800b1046) (w 0xdfc07e80f7051e 0x52c1ff8b1f0f7e 0x89c0a0877b029e 0x7d422882c91a5a)) (q (w 0x2ddc2ce88c710aa 0x2e00084bb1026 0x1dc0e982bb0515 0x147c38c86291692) (w 0x2c01784b11152 0x231c4588451108e 0x204c1a888f304f2 0x1dc1a9400b83ea))) (q (q (w 0x22ac00a81d30e26 0x8c44188b490a46 0x2ddc47981f50016 0xd444588451118e) (w 0x32005c0511026 0x2440f4403781a2 0x26e69680008073 0x19ec250814d07f5)) (q (w 0x1fbc10f88028143 0x2843178b770147 0x1c02b861503d2 0xd2408b40a18016) (w 0x202c2b088f30362 0x1852056c00100ae 0x2be00580070136 0x1284272801b1589)))) (q (q (q (w 0x22a058c0010cf6 0x1ebc5788803182a 0x17fc0f4880b0f8a 0xb8c0588b77000e) (w 0x2c003861500ae 0x1042045c0af0142 0x2c00380ad0f0a 0x284057808b0226)) (q (w 0x2d8c402408b8002 0x2c0f480a196ee 0x2c00380570116 0x2b609e87b08117) (w 0xf9c454805b0021 0x18bc03580668023 0xb6005802d03d2 0x5340f6406b8116))) (q (q (w 0x22e33d84a109e6 0x2be40c821f0fed 0x1ac40488c71081 0x2d609e882a8167) (w 0x10a05dc9ad0001 0x4ac1b440b38166 0x2e5c10788b503ea 0x18bc00540bd8102)) (q (w 0x84c46380bc817f 0x25c0cf80bf0176 0x147c28e80b307ea 0x2c0f4806b141a) (w 0x2c05181e8812f 0x2fc04d8213118e 0x25e03580b3012e 0x146440288c71055))))) (q (q (q (q (w 0x1ac00581e9141a 0x2012005c02d012e 0xb12016c80300ea 0x1ae02b864906a2) (w 0x2c4238d2d0465 0xd5c01040758002 0xf9c65d88d71156 0xc441182311062)) (q (w 0x7bc42385ff01e2 0x2c119800100ea 0x19a010c00b019a 0x8401a4031860a) (w 0x2d241b440218016 0x215445a807b03ea 0x14404084a9124e 0x3430440359062))) (q (q (w 0x8bc102817c801b 0x4696884680eb 0x8401a8812812f 0x2c119809703de) (w 0x18bc010c00b019a 0xe64d68038806b 0x7a405a88c70059 0x1854018402d8042)) (q (w 0x84003808b0016 0xe4010408b806a 0xe6000800b0062 0x16bc01c809b0141) (w 0x840f4808b03aa 0xe600580350062 0x34b40058a610061 0x2c01880570117)))) (q (q (q (w 0x1c0358001006a 0xd401c80310042 0x16bc045406b8016 0x2c018806b03aa) (w 0x1ac0168001006a 0x2c01a80310072 0xd42fa402d81e2 0x9a016c02d0016)) (q (w 0x2c01680210c5e 0x12bc1f1831e8017 0xf240ec85630ad6 0x2d3c2df82ce8043) (w 0x792013c235034e 0x9a016c0010386 0x1f2013c001002e 0x18a2018c017044e))) (q (q (w 0x7d417c8369034a 0x54401e8b230ac2 0x20402b8649013a 0x2c42381ef0062) (w 0x5c03a8084806b 0xfc0e789d300aa 0xe60008575063a 0x13cc250895f0839)) (q (w 0xe402b8575007e 0xec201cc00b108e 0x5c007801303e2 0x72c314400f8002) (w 0xf241e182470fe2 0x5442af82f902ee 0x27401e85210c92 0x2c00780570c92)))))) (q (q (q (q (q (w 0x14442380350072 0xe609e8830806b 0x211c696803501e2 0x27a01ac0510002) (w 0xd343a68349004e 0x4064800b0636 0x15c05b84d6804f 0x34d41a486490b3a)) (q (w 0x406482d7069a 0x10fc0d98260807f 0x213c4f58561182a 0x2964005832d00ae) (w 0x22ac37e86e50062 0x1ec52c804b0482 0x1f5c4188231124e 0x2c05d8847006a))) (q (q (w 0x285c49b80528063 0x15c42789eb05f2 0x20c44008927001e 0x2c05d80310fae) (w 0x2d7a018c847006a 0xe4000884709e6 0x26ea018c0f10062 0x211c005802700c2)) (q (w 0x1592013c0350062 0x2a1c230859900ae 0x34d45a784d1077a 0x13a416b834d0362) (w 0x5ac000800b0192 0xc44238035004e 0x249c4868020804f 0x1f5c41188311002)))) (q (q (q (w 0xd40188027012e 0x6d4000402180a2 0x6c4490883e804f 0x15c3248349121e) (w 0x2440008021000e 0x8400381e900ae 0x1e1441440318086 0x3c418e8001027a)) (q (w 0x1c018809b03d2 0xc7a01ac0010042 0x26c415b856b075a 0x1fcc4148bdf1242) (w 0x147428f86290f92 0xe602b86470a32 0x1c31781e9006a 0x84018809b0462))) (q (q (w 0x1bc0128066806b 0x26c11880350092 0x1c31781e90062 0xc6400040218042) (w 0xc61b38000804b 0x201ac2df0001 0x324000404385b2 0x186065800080a7)) (q (w 0x2035cb4f0001 0x35ac0004075822e 0x216040836880fb 0x2e200ec01d0001) (w 0x6c000408b8102 0x21e04380008037 0x132000c90f0001 0xf84013404d8102))))) (q (q (q (q (w 0x2ec01f40278042 0x7a4423403f804e 0xf84107812a8103 0x2bc1fa87cd1082) (w 0x8401f80270102 0x841f08090804f 0x49a013c0270102 0x83c0fc808502c6)) (q (w 0x1fcc182856103ea 0x146428e851f1056 0x206323803f8042 0x2052048c0f10279) (w 0x2440f440978042 0x8404d89a7012e 0x5240fd4091804e 0x1794015826b04ee))) (q (q (w 0x1c642b5847507d2 0x16e4017875703b2 0x1f443fd80f30b76 0x2d2015c0730b02) (w 0x2152039c02101e2 0x69404240978042 0x22d41f9891d013b 0x2c19680d10076)) (q (w 0x2443248b0f0952 0xe84006409f8432 0x27c055820f06be 0x2444188649161e) (w 0x25c013809b03de 0x2d8c418400d83d2 0x9c04d8091013f 0xb8c006862f0143)))) (q (q (q (w 0x25c00f88308147 0x9c04d81e9001a 0x7bc04d80a30102 0x2006c091004e) (w 0xef43248349185a 0x13a4029809109a2 0x1fc0b34001804e 0x2440f48831012e)) (q (w 0x28400fc001001a 0x17746858a82804f 0xa6402787f30c12 0xfc28e851f0a32) (w 0x1cc013862f0c8e 0x340488021003e 0x7a402840018002 0x14200fc001001b))) (q (q (w 0xf02013c0010c5e 0x1240ad803f85ca 0xcc15a82b70176 0x11c04180790c52) (w 0x12c4010802700ce 0x28c2000c01f0002 0x1ac02a834300c2 0x3c03e8019002e)) (q (w 0x15c40a800b0002 0xf341f38356803f 0x7ec02682850dea 0xec03b877b002a) (w 0x22a402d86290e32 0x12c42dd85b9005e 0x7bc000832d0f7e 0x15c00585810976)))))))) (q (q (q (q (q (q (w 0x18a200ac01f05c6 0x12c4296852f011e 0x20043df895b01b6 0x8cc00f8001002a) (w 0x1a41e040158002 0x1fec06d82b5056e 0xbc38c80770c5e 0x18a4454805b062a)) (q (w 0x1c3dc85bb0962 0x1604000801503d2 0xf200ac5af00ae 0x2140d286290962) (w 0x54422881f50ac2 0x7bc25d86470c92 0x6ac0424015802a 0x147c28e856103ea))) (q (q (w 0x10a4031401f8c8e 0x3e00788468043 0x1b3402f84730041 0x1414f86290dfa) (w 0x114c138804b04aa 0xd7c26286470152 0x2cfc5a180ad124e 0x2c19684b10a32)) (q (w 0x2c418800f0002 0x3e00a80058b02 0x24c41c681e71345 0x114423852b0026) (w 0x4e005802d004a 0xb9a010c8150c8d 0x7ec0e986c10e76 0x1cac40a864906be)))) (q (q (q (w 0x1484009880101b6 0x12a449380210a32 0x3c3df82331062 0x3e00a81ef0002) (w 0x7d42b0809d0c51 0x20c40a882f900f6 0x540f786470c92 0x35ca007c00f00ae)) (q (w 0x7e404281a5011a 0x230c2b0851f03ea 0x20ac4d3831500ba 0x7a40f780010f62) (w 0x4e00a800f000e 0x1b3459283af0125 0x114c02582550dfa 0xd841af8b3f0c8e))) (q (q (w 0x2c196864b098a 0x4c00ac4ab0a32 0x4e00781e90b02 0x7a40f78057003d) (w 0x10a007c00f0026 0xd0c69a807505e6 0x6400b806b068a 0x84413482948027)) (q (w 0x1394250808716f2 0x1efc0088822802f 0x156a008c0010fae 0x1ac0a980710c1e) (w 0x5c11a85bf139e 0x4427284a1010e 0x466e88470082 0x2c00780130bfe))))) (q (q (q (q (w 0x5c2df801c8033 0x211c00c81130022 0x3c0208cdd0026 0x142ff800b0002) (w 0x192401e8646800b 0x1425d88150023 0x7cc01b89768027 0x1f5c40a885514b2)) (q (w 0x4c41884a9124e 0x400287bf001e 0x46c56581f88027 0xa6452c892d00ba) (w 0x16c3eb881510aa 0x143df800f19ba 0x42002c0130002 0x4600280570976))) (q (q (w 0x22ac0fc87210509 0x8c42908c150986 0x1f5c3df855f109e 0x19241af81511062) (w 0x40088cdd0c8e 0x460028057001e 0xc04a8bf90799 0x3054190806d0c52)) (q (w 0x1f5c3df884f0366 0xd42af86f5014a 0xd241af81b103f6 0x19242b0851d0a3e) (w 0x2c19684bb0c8e 0x1402b800f0002 0x15c008809f0022 0x21ec03a4003800a)))) (q (q (q (w 0x18bc3248349000b 0x1c02b800f0017 0x12c401c40118006 0x3c003862f0022) (w 0xaa008c00303d2 0x440f485af0c5e 0x3c001800119ba 0x2e001800f0016)) (q (w 0x22a009c015134d 0xfdc14286bf031a 0xaf40fc81fb0256 0xd7c107855f12ee) (w 0x146441587b10f92 0x191c324851d0a3e 0x16040058cdd0026 0xc0f4800f0002))) (q (q (w 0x14014400b8022 0x319c32383490a32 0x4400580570c5e 0xe00181e9001e) (w 0x16001800700a1 0x142005c0030019 0x16c1ed400d8006 0x18a415a83c1056e)) (q (w 0xc00080590962 0x2c006862f00ce 0x16001800500de 0x20c15a82b7007d) (w 0x12c402d80670c52 0x11c00080590c5e 0xc002805103d2 0x3ba001c0650003)))))) (q (q (q (w 0x3172002c00311aa 0x4004400b8002 0x3e5b18098801b 0x29a008c62f0019) (w 0x26c005401392ce 0x34058800a802b 0x4407480db0026 0x7a425880150112)) (q (w 0x1200ac001001a 0x40f480990a32 0x3400380150006 0x1400080e2800b) (w 0x44080800c800f 0x198c548400d8002 0xd041468d170382 0x8b4018824d068a))) (q (q (w 0x139404d801b0046 0x4005800d0012 0x26c04480db0026 0x12c400880e90016) (w 0x36000800903d2 0x18a439d802f0da9 0x12c400d80230476 0x2c272800903d2)) (q (w 0x3407785d7125a 0xc2d7801101d2 0x3409280070002 0x7a400780050002) (w 0xc00380090b5e 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h2 h32 h43 h44 h48 h50 h51 h52 h58 h59 h61 h63 h64 h110 h114 h123 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2464785 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4076 u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,Z984,Z1828,Z2862⟩,⟨(R u71 (R u70 Z342 70) 71),(R u71 Z1148 71),(R u71 Z2000 71),Z3304⟩,⟨Z560,(R u32 Z1380 32),Z2283,Z3690⟩,⟨(R u71 Z729 71),(R u32 Z1535 32),Z2700,Z3984⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4111,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),Z1860,Z2909⟩,⟨(R u65 Z405 65),Z1196,Z2054,Z3352⟩,⟨Z596,Z1417,Z2346,Z3897⟩,⟨(R u1 Z795 1),(R u32 Z1598 32),Z2755,Z4010⟩⟩,⟨⟨⟨Z188,(R Z4143 u48 48),Z188,Z188⟩,(R u6 Z1067 6),(R Z1901 u69 69),(R Z3104 u122 122)⟩,⟨Z454,Z1271,Z2126,Z3415⟩,⟨Z633,(R (R Z1476 u89 89) u125 125),(R Z2433 u107 107),Z3936⟩,⟨Z872,Z1698,Z2783,Z4032⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1105,(R u70 Z1950 70),(R u123 Z3243 123)⟩,⟨(R u43 Z493 43),(R Z1321 u122 122),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3521⟩,⟨Z686,(R u32 Z1497 32),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3963 u48 48)⟩,⟨Z919,(R u43 Z1748 43),(R u51 Z2818 51),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z1839,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z368,(R u71 Z1155 71),Z2005,(R Z3315 u96 96)⟩,⟨Z567,(R u32 Z1386 32),(R (R Z2302 u61 61) u173 173),Z3749⟩,⟨Z739,(R u32 Z1540 32),(R (R (R Z2725 u49 49) u61 61) u181 181),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R Z1875 u5 5),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z425,(R Z1214 u96 96),(R u57 (R u43 Z2067 43) 57),Z3373⟩,⟨Z609,(R Z1424 u96 96),(R Z2355 u48 48),Z3904⟩,⟨(R u1 Z806 1),(R (R (R u32 Z1613 32) u64 64) u160 160),(R u50 Z2760 50),(R Z4014 u63 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4158,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),(R u6 Z1915 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z463,Z1286,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3443⟩,⟨(R u6 Z647 6),Z1481,Z2471,Z3941⟩,⟨(R Z894 u114 114),(R u50 Z1707 50),Z2794,Z4037⟩⟩,⟨⟨(R u71 Z308 71),(R u7 Z1118 7),(R u7 Z1965 7),(R u123 Z3254 123)⟩,⟨(R Z522 u107 107),Z1336,Z2262,Z3546⟩,⟨(R u7 Z695 7),Z1513,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3971⟩,⟨Z935,(R u51 (R u43 Z1760 43) 51),Z2835,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1845,Z2897⟩,⟨(R u1 Z377 1),(R u32 Z1168 32),(R Z2033 u48 48),Z3319⟩,⟨Z572,Z1391,(R (R Z2326 u110 110) u125 125),Z3818⟩,⟨(R Z761 u48 48),Z1573,Z2742,Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4122 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,Z1883,(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨Z437,(R u57 Z1226 57),(R u57 (R u43 Z2076 43) 57),Z3380⟩,⟨Z616,(R Z1449 u157 157),(R (R Z2406 u48 48) u63 63),Z3912⟩,⟨Z845,(R u1 Z1649 1),(R u50 Z2765 50),Z4021⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4162,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u6 Z1923 6),Z3199⟩,⟨Z472,(R (R Z1294 u58 58) u154 154),(R (R Z2165 u105 105) u110 110),Z3488⟩,⟨(R u6 Z653 6),(R u32 Z1485 32),(R Z2482 u110 110),Z3948⟩,⟨Z898,Z1721,(R Z2804 u114 114),Z4044⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1126 7),(R u7 Z1974 7),(R Z3261 u125 125)⟩,⟨Z527,(R (R Z1347 u59 59) u155 155),Z2266,Z3613⟩,⟨(R u7 Z704 7),Z1525,Z2690,Z3975⟩,⟨Z952,(R (R Z1797 u107 107) u115 115),Z2846,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4105 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1849,Z2904⟩,⟨(R u1 Z385 1),(R u32 Z1181 32),Z2045,Z3325⟩,⟨Z578,Z1403,Z2335,Z3824⟩,⟨(R Z786 u96 96),(R Z1581 u96 96),(R (R Z2751 u113 113) u125 125),Z4005⟩⟩,⟨⟨⟨Z161,Z4137,Z161,Z161⟩,(R Z1053 u69 69),Z1890,(R u123 Z3086 123)⟩,⟨(R Z446 u2 2),(R u57 Z1234 57),(R u57 Z2083 57),Z3386⟩,⟨Z625,(R (R Z1453 u61 61) u157 157),Z2416,(R Z3924 u48 48)⟩,⟨(R u50 Z858 50),(R u65 Z1679 65),(R u50 Z2770 50),Z4028⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4166 u63 63),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R (R Z3208 u110 110) u125 125)⟩,⟨(R u43 Z481 43),(R (R Z1317 u89 89) u122 122),(R u43 Z2183 43),Z3500⟩,⟨(R u70 Z670 70),(R u32 Z1492 32),Z2486,Z3956⟩,⟨(R u51 Z907 51),(R Z1743 u114 114),Z2809,Z4048⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1139 71),(R u71 Z1988 71),Z3296⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1376 32),(R Z2272 u107 107),Z3661⟩,⟨(R u71 Z721 71),(R Z1530 u96 96),(R (R Z2694 u114 114) u115 115),Z3979⟩,⟨(R (R Z976 u52 52) u148 148),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2855 u115 115),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4078,(R u1 Z16 1),(R u1 Z16 1)⟩,Z985,Z1836,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u71 Z1150 71),(R u71 Z2002 71),Z3307⟩,⟨Z564,(R u32 Z1381 32),(R (R Z2297 u61 61) u173 173),Z3691⟩,⟨(R u71 Z730 71),(R u32 Z1536 32),(R (R (R Z2721 u49 49) u61 61) u181 181),Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4112 u63 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),Z1866,Z2910⟩,⟨(R (R Z417 u89 89) u105 105),Z1202,Z2059,Z3353⟩,⟨Z599,Z1421,Z2348,Z3898⟩,⟨(R u1 Z798 1),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2757,Z4011⟩⟩,⟨⟨⟨Z189,(R Z4144 u48 48),Z189,Z189⟩,(R u6 Z1069 6),(R Z1904 u69 69),Z3158⟩,⟨Z457,Z1274,Z2135,Z3417⟩,⟨(R u6 Z638 6),(R (R Z1477 u89 89) u125 125),(R Z2434 u107 107),(R Z3938 u63 63)⟩,⟨Z873,(R u50 Z1701 50),Z2787,Z4033⟩⟩,⟨⟨(R u71 Z301 71),Z1110,(R Z1952 u110 110),(R u123 Z3244 123)⟩,⟨Z495,Z1322,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3522⟩,⟨(R u7 Z688 7),Z1499,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R Z3964 u48 48)⟩,⟨Z925,(R u51 Z1749 51),(R u51 Z2819 51),(R Z4055 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,Z994,Z1840,Z2890⟩,⟨(R u1 Z370 1),(R u71 Z1156 71),Z2011,(R Z3316 u96 96)⟩,⟨Z568,(R u32 Z1387 32),Z2317,Z3753⟩,⟨(R u32 Z742 32),(R Z1560 u63 63),(R (R (R Z2726 u49 49) u61 61) u181 181),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R Z1876 u5 5),(R u123 (R u121 Z3026 121) 123)⟩,⟨Z431,(R u57 Z1220 57),(R u57 Z2070 57),Z3375⟩,⟨Z610,(R Z1426 u96 96),Z2382,Z3906⟩,⟨(R u65 Z824 65),Z1640,Z2761,Z4015⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z4159,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1077 6),(R u6 Z1918 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z466,(R (R Z1291 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3445⟩,⟨(R u6 Z648 6),(R u32 Z1482 32),Z2478,Z3942⟩,⟨(R Z895 u114 114),(R u50 Z1710 50),(R Z2800 u114 114),Z4039⟩⟩,⟨⟨(R u71 Z309 71),(R u7 Z1120 7),(R u7 Z1967 7),(R u123 Z3255 123)⟩,⟨(R Z524 u107 107),(R (R Z1344 u59 59) u155 155),Z2263,Z3547⟩,⟨(R u7 Z697 7),Z1514,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3972⟩,⟨(R Z949 u115 115),(R u51 (R u43 Z1763 43) 51),Z2836,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4089 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1846,Z2898⟩,⟨(R u1 Z379 1),(R u32 Z1172 32),(R Z2035 u48 48),Z3320⟩,⟨Z574,(R u32 Z1393 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3820⟩,⟨Z769,Z1575,(R (R Z2747 u113 113) u125 125),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4132 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1884,(R u123 Z3083 123)⟩,⟨Z440,(R u57 Z1229 57),(R u57 (R u43 Z2078 43) 57),Z3382⟩,⟨Z618,(R (R Z1450 u61 61) u157 157),Z2410,Z3916⟩,⟨(R u50 Z849 50),(R (R Z1661 u49 49) u161 161),(R u50 Z2766 50),Z4023⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4163,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u6 Z1924 6),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z474,(R (R Z1295 u58 58) u154 154),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3491⟩,⟨(R u70 Z661 70),Z1487,(R Z2483 u110 110),Z3950⟩,⟨Z900,Z1724,(R Z2805 u114 114),Z4045⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1127 7),(R u7 Z1976 7),Z3291⟩,⟨Z528,(R u123 Z1355 123),Z2267,Z3632⟩,⟨(R u7 Z706 7),Z1526,Z2691,Z3976⟩,⟨Z957,(R (R Z1798 u107 107) u115 115),Z2847,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1850,Z2906⟩,⟨(R Z391 u137 137),Z1186,Z2048,Z3327⟩,⟨Z579,Z1404,Z2336,Z3854⟩,⟨(R Z789 u96 96),(R Z1584 u96 96),(R (R Z2752 u113 113) u125 125),Z4007⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4138,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1057,Z1892,(R u123 Z3087 123)⟩,⟨Z450,(R u57 Z1235 57),Z2117,Z3388⟩,⟨(R Z627 u69 69),Z1457,Z2418,Z3930⟩,⟨(R u50 Z860 50),(R (R Z1687 u105 105) u113 113),(R u50 Z2771 50),Z4029⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4167 u63 63),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u43 Z484 43),(R (R Z1318 u89 89) u122 122),(R u43 Z2185 43),Z3501⟩,⟨(R u70 Z673 70),(R u32 Z1493 32),(R Z2487 u110 110),Z3957⟩,⟨Z909,(R Z1744 u114 114),Z2810,Z4049⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u71 Z1142 71),(R u71 Z1993 71),Z3298⟩,⟨(R (R Z552 u44 44) u140 140),Z1377,(R Z2273 u107 107),Z3665⟩,⟨(R u71 Z723 71),(R Z1531 u96 96),(R (R Z2695 u114 114) u115 115),Z3980⟩,⟨(R (R Z977 u52 52) u148 148),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2857 u115 115),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4079,(R u1 Z17 1),(R u1 Z17 1)⟩,Z986,Z1837,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u71 Z1152 71),(R u71 Z2003 71),(R Z3312 u96 96)⟩,⟨Z565,(R u32 Z1382 32),(R (R Z2299 u61 61) u173 173),Z3696⟩,⟨(R u71 Z732 71),(R u32 Z1537 32),(R (R (R Z2722 u49 49) u61 61) u181 181),Z3986⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1032,Z1869,Z2911⟩,⟨Z421,(R Z1210 u96 96),Z2060,Z3357⟩,⟨(R Z601 u5 5),(R Z1422 u96 96),(R Z2351 u48 48),Z3901⟩,⟨(R u1 Z800 1),(R (R (R u32 Z1610 32) u64 64) u160 160),(R u50 Z2758 50),Z4012⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4145 u48 48),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1905,Z3178⟩,⟨Z459,Z1275,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3427⟩,⟨(R u6 Z642 6),(R (R Z1479 u89 89) u125 125),Z2466,Z3939⟩,⟨Z876,Z1704,Z2788,Z4034⟩⟩,⟨⟨(R u71 Z302 71),(R u7 Z1113 7),Z1958,Z3245⟩,⟨Z503,Z1333,Z2260,Z3524⟩,⟨(R u7 Z691 7),Z1500,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3969⟩,⟨Z926,(R u43 Z1751 43),(R Z2830 u63 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1841,Z2891⟩,⟨(R u1 Z373 1),Z1158,Z2014,Z3317⟩,⟨Z569,(R u32 Z1388 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3756⟩,⟨(R u32 Z745 32),Z1571,Z2729,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4120,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1880,(R u123 (R u121 Z3029 121) 123)⟩,⟨Z433,(R u57 Z1223 57),(R u57 Z2072 57),Z3376⟩,⟨Z612,Z1428,(R u43 Z2393 43),Z3908⟩,⟨(R u65 Z830 65),(R u1 Z1644 1),Z2762,Z4017⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4160,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),(R u6 Z1920 6),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z468,(R (R Z1292 u58 58) u154 154),Z2158,Z3446⟩,⟨(R u6 Z650 6),(R u32 Z1483 32),Z2480,Z3944⟩,⟨(R Z896 u114 114),(R Z1715 u2 2),(R Z2801 u114 114),(R Z4040 u48 48)⟩⟩,⟨⟨(R u71 Z310 71),(R u7 Z1122 7),(R u7 Z1968 7),(R u123 Z3256 123)⟩,⟨(R Z525 u107 107),(R (R Z1345 u59 59) u155 155),Z2264,Z3553⟩,⟨(R u7 Z701 7),Z1516,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3973⟩,⟨(R Z950 u115 115),Z1773,Z2840,(R Z4062 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1847,Z2902⟩,⟨(R u1 Z382 1),Z1176,Z2042,Z3321⟩,⟨Z575,(R u32 Z1394 32),(R (R Z2328 u105 105) u125 125),Z3821⟩,⟨Z772,Z1576,(R (R Z2748 u113 113) u125 125),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,Z1886,(R u123 Z3084 123)⟩,⟨(R Z442 u2 2),(R u57 Z1231 57),(R u57 (R u43 Z2080 43) 57),Z3384⟩,⟨Z619,(R (R Z1451 u61 61) u157 157),Z2411,Z3918⟩,⟨(R u50 Z852 50),(R u65 Z1670 65),Z2767,(R Z4024 u48 48)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4164 u63 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),(R u6 Z1925 6),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u43 Z478 43),Z1307,(R (R Z2167 u105 105) u122 122),Z3495⟩,⟨(R u70 Z664 70),Z1488,(R Z2484 u110 110),Z3951⟩,⟨(R u51 Z902 51),Z1730,Z2806,Z4046⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u7 Z1129 7),(R u7 Z1977 7),Z3292⟩,⟨Z532,(R Z1369 u89 89),Z2268,Z3635⟩,⟨(R u71 Z714 71),(R Z1528 u96 96),Z2692,(R Z3977 u63 63)⟩,⟨Z963,Z1799,(R Z2853 u115 115),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4109,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,Z1851,Z2907⟩,⟨(R u65 Z396 65),Z1190,Z2049,Z3328⟩,⟨Z580,Z1415,Z2337,Z3866⟩,⟨(R Z790 u96 96),(R Z1585 u96 96),Z2753,Z4008⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4139 u63 63),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u6 Z1060 6),Z1895,(R u123 Z3088 123)⟩,⟨Z451,Z1237,Z2122,Z3390⟩,⟨(R Z628 u69 69),Z1462,Z2422,Z3932⟩,⟨(R u50 Z863 50),Z1693,Z2781,Z4030⟩⟩,⟨⟨(R u7 Z295 7),(R u70 Z1102 70),(R u70 Z1944 70),(R (R Z3210 u110 110) u122 122)⟩,⟨Z486,(R (R Z1319 u89 89) u122 122),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3505⟩,⟨(R u70 Z676 70),(R u32 Z1494 32),(R u50 Z2560 50),Z3958⟩,⟨(R u51 Z913 51),(R Z1745 u114 114),(R u51 Z2812 51),Z4051⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u71 Z1144 71),(R u71 Z1997 71),Z3301⟩,⟨(R (R Z553 u44 44) u140 140),Z1378,(R Z2274 u107 107),Z3670⟩,⟨(R u71 Z726 71),(R Z1533 u96 96),(R (R Z2696 u114 114) u115 115),Z3981⟩,⟨Z981,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2858 u115 115),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4081,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z990,Z1838,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u71 Z1153 71),(R u71 Z2004 71),(R Z3313 u96 96)⟩,⟨Z566,Z1384,(R (R Z2301 u61 61) u173 173),Z3746⟩,⟨Z735,(R u32 Z1539 32),(R (R Z2724 u61 61) u181 181),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4115 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R Z1874 u5 5),(R u57 Z2928 57)⟩,⟨Z424,(R Z1213 u96 96),Z2061,Z3372⟩,⟨(R Z602 u5 5),(R Z1423 u96 96),(R Z2353 u48 48),Z3902⟩,⟨(R u1 Z804 1),(R (R (R u32 Z1612 32) u64 64) u160 160),(R u50 Z2759 50),(R Z4013 u63 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z4146 u48 48) u63 63),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R u6 Z1912 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z460,Z1277,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3441⟩,⟨(R u6 Z644 6),(R (R Z1480 u89 89) u125 125),Z2467,Z3940⟩,⟨Z882,(R u50 Z1705 50),Z2793,Z4036⟩⟩,⟨⟨(R u71 Z303 71),(R u7 Z1116 7),(R u7 Z1962 7),Z3247⟩,⟨Z506,Z1334,Z2261,Z3545⟩,⟨(R u7 Z694 7),Z1512,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3970⟩,⟨Z929,(R u51 (R u43 Z1754 43) 51),Z2834,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z1842,Z2896⟩,⟨(R u1 Z376 1),Z1163,Z2023,Z3318⟩,⟨Z570,Z1390,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3757⟩,⟨(R u32 Z751 32),Z1572,Z2736,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4121,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,Z1881,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z434,(R u57 Z1225 57),(R u57 Z2074 57),Z3378⟩,⟨Z613,Z1433,(R u43 Z2395 43),Z3910⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1647 1),(R u50 Z2764 50),Z4018⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4161 u63 63),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R u6 Z1921 6),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z469,(R (R Z1293 u58 58) u154 154),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3470⟩,⟨(R u6 Z651 6),(R u32 Z1484 32),Z2481,Z3946⟩,⟨(R Z897 u114 114),Z1720,(R Z2802 u114 114),Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1124 7),(R u7 Z1973 7),Z3257⟩,⟨(R Z526 u107 107),(R (R Z1346 u59 59) u155 155),Z2265,Z3611⟩,⟨(R u7 Z703 7),Z1517,(R (R (R u51 (R Z2620 u49 49) 51) u59 59) u179 179),Z3974⟩,⟨Z951,(R (R Z1796 u107 107) u115 115),Z2841,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1848,Z2903⟩,⟨(R u1 Z383 1),(R u32 Z1178 32),Z2043,Z3323⟩,⟨Z577,Z1395,Z2334,Z3823⟩,⟨Z778,Z1578,(R Z2750 u125 125),(R Z4000 u48 48)⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R Z1051 u69 69),Z1889,(R u123 Z3085 123)⟩,⟨(R Z443 u2 2),(R u57 Z1232 57),(R u57 Z2081 57),Z3385⟩,⟨Z622,(R (R Z1452 u61 61) u157 157),Z2412,Z3922⟩,⟨(R u50 Z854 50),(R u65 Z1673 65),Z2768,Z4027⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4165,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z480,Z1312,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3498⟩,⟨(R u70 Z667 70),Z1490,(R Z2485 u110 110),Z3952⟩,⟨(R u51 Z905 51),(R Z1742 u114 114),(R u51 Z2807 51),(R Z4047 u63 63)⟩⟩,⟨⟨Z315,(R u7 Z1130 7),(R u7 Z1978 7),Z3293⟩,⟨(R (R Z550 u44 44) u140 140),Z1375,Z2269,Z3641⟩,⟨(R u71 Z720 71),(R Z1529 u96 96),Z2693,(R Z3978 u63 63)⟩,⟨(R (R Z973 u52 52) u148 148),Z1812,(R Z2854 u115 115),(R Z4069 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4110,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,Z1852,Z2908⟩,⟨(R u65 Z399 65),Z1193,Z2051,Z3351⟩,⟨Z590,Z1416,Z2339,Z3868⟩,⟨Z792,(R u32 Z1589 32),(R u50 Z2754 50),Z4009⟩⟩,⟨⟨⟨Z187,(R Z4142 u48 48),Z187,Z187⟩,(R u6 Z1063 6),(R Z1900 u69 69),Z3095⟩,⟨Z453,Z1269,Z2124,Z3413⟩,⟨(R Z632 u69 69),Z1468,Z2424,Z3934⟩,⟨(R Z866 u2 2),(R u50 Z1696 50),Z2782,(R Z4031 u63 63)⟩⟩,⟨⟨(R u7 Z296 7),(R u70 Z1103 70),(R u70 Z1947 70),(R u123 Z3242 123)⟩,⟨(R u43 Z490 43),(R (R Z1320 u89 89) u122 122),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3517⟩,⟨(R Z682 u110 110),(R u32 Z1496 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3962⟩,⟨(R u51 Z916 51),Z1746,(R u51 Z2813 51),Z4052⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u71 Z1146 71),(R u71 Z1999 71),Z3302⟩,⟨Z557,Z1379,Z2276,Z3689⟩,⟨(R u71 Z727 71),Z1534,(R (R Z2697 u114 114) u115 115),Z3983⟩,⟨Z982,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2859,Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
