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
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 4899528771) (lf 909419)) (node (lf 139273) (lf 4228243499) (lf 5436465223) (lf 901214)) (node (lf 31337759301641) (lf 12819308727) (lf 123709622493385) (lf 3195187)) (node (lf 10671579287) (lf 103916399665325) (lf 7248314404) (lf 14227767303))) (node (node (node (lf 1351813) (lf 138550679928886) (lf 1351813) (lf 1351813)) (lf 6789194545579406164104) (lf 128106595147973) (lf 62129789829168)) (node (lf 10134659219) (lf 3288719401) (lf 16040714439) (lf 3219847)) (node (lf 7969822186296669536392) (lf 3825541145) (lf 414381199000682522) (lf 3211601)) (node (lf 1008894837821472912) (lf 516151) (lf 60480388161578) (lf 11275477032))) (node (node (node (lf 6198790635083801870468) (lf 119860995244116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167055019) (lf 12175328519692063694914) (lf 9445818464107210014896)) (node (lf 99516071190675) (lf 3557187619) (lf 8855378520966094717072) (lf 3211535)) (node (lf 837756402579759250) (lf 1116994424494424216) (lf 12839492372788973043740) (lf 3187075)) (node (lf 3020202019) (lf 34088618950688) (lf 7315742797) (lf 15704662122))) (node (node (node (lf 1679517) (lf 136355146301546) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 7315497035) (lf 141303956185305)) (node (lf 2080579607) (lf 252230719546621972) (lf 50583239802900) (lf 3277089)) (node (lf 12684894365) (lf 4094124085) (lf 123710025179345) (lf 16644087928)) (node (lf 30239321546787) (lf 5704818755) (lf 139104127639725) (lf 131951596797976)))) (node (node (node (node (lf 1204357) (lf 128654940913716) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 581699) (lf 909359)) (node (lf 1187977) (lf 7449600047) (lf 7449731147) (lf 7382745150)) (node (lf 252215324504653832) (lf 3825655861) (lf 119311307448473) (lf 3350935)) (node (lf 14966579351) (lf 139100906021021) (lf 573478) (lf 1835143))) (node (node (node (lf 188423) (lf 15033909306) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 128106595131529) (lf 141303419363561)) (node (lf 1220629) (lf 7583703085) (lf 62127843418185) (lf 3318163)) (node (lf 10404224882845128286226) (lf 101717107974313) (lf 14899962010) (lf 3195229)) (node (lf 2885984291) (lf 4228341807) (lf 130307900137643) (lf 12215001142))) (node (node (node (lf 368657) (lf 136353669906516) (lf 368657) (lf 368657)) (lf 1417261) (lf 129206375243971) (lf 9445818463007429755056)) (node (lf 117110136283283) (lf 3691405331) (lf 5704933395) (lf 3326223)) (node (lf 1946378261) (lf 279256166205636650) (lf 778331) (lf 1187973)) (node (lf 3557105701) (lf 5033730115) (lf 8389533805) (lf 16644186232))) (node (node (node (lf 9961593105864873607174) (lf 138555109113976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 6241755205) (lf 8389492828)) (node (lf 84022336846697872777953286) (lf 103915996881045) (lf 14497259716) (lf 3309861)) (node (lf 2214846487) (lf 33539064504349) (lf 141302345375905) (lf 1187975)) (node (lf 3154436131) (lf 5704884293) (lf 1135039063399415980) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 252227970163572744) (lf 113263121064070) (lf 131957436268718)) (node (lf 1204243) (lf 16040468655) (lf 14027448523) (lf 141303956250849)) (node (lf 101715631349909) (lf 3825655849) (lf 136904298930329) (lf 3293509)) (node (lf 2214846489) (lf 1135011022429913260) (lf 136904835670185) (lf 16107233392))) (node (node (node (lf 1237127) (lf 138550948364346) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 132507057856721)) (node (lf 46732801122323) (lf 132503030849705) (lf 123709085573321) (lf 3227913)) (node (lf 120407194837147) (lf 136901614297241) (lf 51133398294605) (lf 3318163)) (node (lf 3422904355) (lf 105015911309471) (lf 1071986469458493610) (lf 13422960712))) (node (node (node (lf 630829) (lf 131956025983066) (lf 630829) (lf 630829)) (lf 7315234859) (lf 129207314800843) (lf 2031798)) (node (lf 117110136348821) (lf 1482805) (lf 6107586627) (lf 3211543)) (node (lf 6241394717) (lf 105016045559963) (lf 778319) (lf 12214902838)) (node (lf 99517145063587) (lf 13356277955) (lf 68727060930605) (lf 98966247473176))) (node (node (lf 1302663) (lf 15906349229) (lf 14027432139) (lf 68726725247036)) (node (lf 711652314142883974) (lf 101167217803412) (lf 14295793812) (lf 3309863)) (node (lf 6375596059) (lf 4094074925) (lf 1153045214564843680) (lf 11275395112)) (node (lf 96218610196643) (lf 117111747289283) (lf 1957999) (lf 119858042454056)))) (node (node (node (node (lf 1597603) (lf 15033876534) (lf 1597603) (lf 1597603)) (lf 128105521160359) (lf 43985364631620) (lf 62129856946257)) (node (lf 1812127763) (lf 16040452263) (lf 13893198023) (lf 141303889133792)) (node (lf 101715631349897) (lf 3825639449) (lf 1794139) (lf 3244363)) (node (lf 123705863954585) (lf 1564735) (lf 136355079848104) (lf 16912539772))) (node (node (node (lf 9740061028098951421958) (lf 128656283091016) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 129204227498147) (lf 1663051) (lf 141303419314353)) (node (lf 46732801187861) (lf 1080961229026295952) (lf 132505178579145) (lf 3260685)) (node (lf 102815008776339) (lf 136901614182553) (lf 68725718605853) (lf 3309933)) (node (lf 93469629776035) (lf 279256166004293664) (lf 7584194667) (lf 14630920282))) (node (node (node (lf 1679505) (lf 16107962480) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 1053962173398212802) (lf 17249018041)) (node (lf 1237015) (lf 29140480991253) (lf 51132995624981) (lf 3244315)) (node (lf 10805813403) (lf 104466222637210) (lf 123160269373646) (lf 14630821978)) (node (lf 774711505958748292) (lf 1613893) (lf 139104396091627) (lf 116558433779736))) (node (node (lf 1695903) (lf 3288719399) (lf 15906513101) (lf 140754468831420)) (node (lf 1253401) (lf 279253966913945638) (lf 6308905030) (lf 3178801)) (node (lf 3468267126628559306774) (lf 8389107741) (lf 884804) (lf 12482723847)) (node (lf 819747502366670982) (lf 954875284410613892) (lf 7584211023) (lf 136350717116456))))) (node (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 31338833174565) (lf 5302198343) (lf 7449960527)) (node (lf 270353) (lf 7449468971) (lf 6376005711) (lf 901182)) (node (lf 18143619751945) (lf 12282290327) (lf 136904298930389) (lf 3227955)) (node (lf 12819095707) (lf 103916399665309) (lf 7449665575) (lf 14228185172))) (node (node (node (lf 1613957) (lf 109963645616186) (lf 1613957) (lf 1613957)) (lf 8560118009301034123428) (lf 119311039013061) (lf 62129789599792)) (node (lf 10403094675) (lf 7583703087) (lf 16040845519) (lf 3227907)) (node (lf 7969822190145161576584) (lf 8120639529) (lf 423388398255423514) (lf 3244369)) (node (lf 1008894837687255184) (lf 516143) (lf 59380809154602) (lf 12080021521))) (node (node (node (lf 7379382255801213173892) (lf 15034122324) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 120410416455883) (lf 8892402629997261095088)) (node (lf 117108257235091) (lf 3557187603) (lf 696403) (lf 3244303)) (node (lf 981871590655615122) (lf 1531963) (lf 12839492372788972978204) (lf 3219847)) (node (lf 3557072931) (lf 32989107322912) (lf 7315742765) (lf 16107044881))) (node (node (node (lf 1679533) (lf 138554169589866) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 5436448837) (lf 1153058409375531192)) (node (lf 3691192343) (lf 270245118056103956) (lf 46734747664404) (lf 3178789)) (node (lf 12684861589) (lf 4094124077) (lf 141302345490649) (lf 16912523388)) (node (lf 2751782947) (lf 46734412161093) (lf 139104396091597) (lf 136349643374616)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 252227970163589156) (lf 647239) (lf 132507192090831)) (node (lf 1319057) (lf 11879702699) (lf 6375989319) (lf 141304224751857)) (node (lf 252219172996694024) (lf 31339772813353) (lf 136903762026649) (lf 3178821)) (node (lf 14966841503) (lf 139100905971885) (lf 136905372803273) (lf 15704342535))) (node (node (node (lf 319495) (lf 128655343566906) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 128107668971721) (lf 132507192074449)) (node (lf 29138736029715) (lf 7583703081) (lf 12396576851988690042896) (lf 3350935)) (node (lf 10404368998033204142098) (lf 101717107974297) (lf 122060489179290) (lf 3244381)) (node (lf 3422855203) (lf 4228341791) (lf 131407411765419) (lf 12482723857))) (node (node (node (lf 630801) (lf 138552693194836) (lf 630801) (lf 630801)) (lf 3288703019) (lf 129207314784459) (lf 679987)) (node (lf 99516339658901) (lf 3959840803) (lf 745555) (lf 3195157)) (node (lf 6241361947) (lf 279256166205636634) (lf 6376087583) (lf 10201636888)) (node (lf 3557138469) (lf 5570601027) (lf 7584194637) (lf 16912449553))) (node (node (lf 1302673) (lf 15906250925) (lf 7315497029) (lf 8389492796)) (node (lf 87421443301523) (lf 846777897163456660) (lf 118761551593620) (lf 3162407)) (node (lf 4228128799) (lf 68723570860085) (lf 1153045214564909264) (lf 10200743943)) (node (lf 3691307043) (lf 11953868503918762827842) (lf 1080994218401956012) (lf 102265856147496)))) (node (node (node (node (lf 1597575) (lf 109963377180726) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 113263053914246) (lf 131957436039342)) (node (lf 1543675923) (lf 12819226795) (lf 14027448519) (lf 141304157634800)) (node (lf 101715094446217) (lf 3825655833) (lf 136903761928345) (lf 3342661)) (node (lf 2214830105) (lf 1135011022429913244) (lf 136355549880520) (lf 16643981319))) (node (node (node (lf 1368199) (lf 116561655005256) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 8560262138234951729288) (lf 132507057856689)) (node (lf 29139004497941) (lf 132503030833321) (lf 132505178595529) (lf 3178765)) (node (lf 102814874558611) (lf 101716973658265) (lf 68725718605909) (lf 3178861)) (node (lf 11208532131) (lf 105015844126878) (lf 129758144315562) (lf 14227767313))) (node (node (node (lf 1207006484530167824) (lf 136354072559706) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 3288703013) (lf 129207314768067) (lf 2039929)) (node (lf 6641530511650192507012) (lf 31339638579237) (lf 6107586579) (lf 3227927)) (node (lf 4093878293) (lf 103916399583387) (lf 778271) (lf 12483338298)) (node (lf 99517413499043) (lf 13624713411) (lf 8389501005) (lf 100065759117336))) (node (node (lf 1433735) (lf 8707709976289488486564) (lf 13758980293) (lf 141304224653501)) (node (lf 819738705199775878) (lf 103366241058964) (lf 6376022087) (lf 3162411)) (node (lf 4228112407) (lf 4094074909) (lf 9445746397715736690848) (lf 12080701492)) (node (lf 100616656707747) (lf 117111747322053) (lf 7584211051) (lf 15033761832)))) (node (node (node (node (lf 873787397950718084) (lf 128655075131446) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 40136872591368) (lf 62129856946225)) (node (lf 3422740499) (lf 16040583343) (lf 14966972619) (lf 3162371)) (node (lf 6789122479188201341064) (lf 8120639541) (lf 52233044189259) (lf 3293515)) (node (lf 123705863938201) (lf 4228341815) (lf 1925227) (lf 10200743953))) (node (node (node (lf 9740205143287027277830) (lf 131954818023496) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129205167038635) (lf 12175256455500821782594) (lf 132506789224625)) (node (lf 10182836931263069331474) (lf 1080961228892078224) (lf 132506252353741) (lf 3293453)) (node (lf 120407194820755) (lf 833265998702641304) (lf 68725718556749) (lf 3342701)) (node (lf 1351717) (lf 34088887451696) (lf 68727060930667) (lf 1835025))) (node (node (node (lf 1286277) (lf 16644833400) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 1679437) (lf 16712016089)) (node (lf 30238247673875) (lf 33538661720085) (lf 46734814781461) (lf 3277083)) (node (lf 10537361557) (lf 103366643761306) (lf 123160269373598) (lf 1835141)) (node (lf 810742502000967812) (lf 4899512387) (lf 132507057873101) (lf 119856968712216))) (node (node (lf 1695919) (lf 4228259887) (lf 15906480325) (lf 16980476092)) (node (lf 18143619768341) (lf 279253966913945622) (lf 6308904982) (lf 3211569)) (node (lf 10805829787) (lf 68723570810925) (lf 884772) (lf 12483354682)) (node (lf 819750800968704134) (lf 954875284611965060) (lf 7584210991) (lf 138549740404776))))) (node (node (node (node (node (lf 548899) (lf 119858847760436) (lf 548899) (lf 548899)) (lf 22542605918217) (lf 5302198343) (lf 7449960495)) (node (lf 401425) (lf 4228243495) (lf 7449747535) (lf 770110)) (node (lf 31338296188949) (lf 855785096552431766) (lf 123709622493337) (lf 3309875)) (node (lf 14966579355) (lf 139100906021045) (lf 901190) (lf 14630838362))) (node (node (node (lf 1105927) (lf 116560715481146) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 128107132035269) (lf 62129655382064)) (node (lf 10403111059) (lf 3288703017) (lf 8781650092566125297862) (lf 3252619)) (node (lf 7969822190145161560200) (lf 8120639513) (lf 122610245001371) (lf 3342673)) (node (lf 1335331) (lf 516127) (lf 60480320782378) (lf 12080783412))) (node (node (node (lf 7379454313395251101828) (lf 128657088397396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 129206509478091) (lf 9445818464107209818288)) (node (lf 99516339626131) (lf 3959873587) (lf 6107603027) (lf 3260687)) (node (lf 1286173) (lf 34638710399027) (lf 12839492372788570325020) (lf 1089543)) (node (lf 29140078370853) (lf 1597507) (lf 68726792478797) (lf 16107315312))) (node (node (node (lf 918828892453732484) (lf 136355548954736) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 6241787981) (lf 2072701)) (node (lf 3691175955) (lf 270246767524872212) (lf 50583239688212) (lf 3195173)) (node (lf 846764701413228692) (lf 4094124061) (lf 141302345441489) (lf 1187847)) (node (lf 3154452519) (lf 5167980613) (lf 139104396091565) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 252224121671548936) (lf 113812943986883) (lf 132507192090799)) (node (lf 1450129) (lf 11879702695) (lf 7449731143) (lf 141304224751841)) (node (lf 252219172996677640) (lf 31339772813337) (lf 136904298930377) (lf 3195205)) (node (lf 8191210140627843104918) (lf 139100905971869) (lf 136905372803241) (lf 15704580202))) (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 1400875) (lf 8560262142083443769540) (lf 141303419363537)) (node (lf 46730922074131) (lf 91882494582086001678942224) (lf 12396716465226540220432) (lf 3178761)) (node (lf 10404369013426366930962) (lf 101717107875993) (lf 14698496154) (lf 3277149)) (node (lf 2886000675) (lf 4228309023) (lf 130857723322570) (lf 12483436602))) (node (node (node (lf 368669) (lf 15034171482) (lf 368669) (lf 368669)) (lf 3020251173) (lf 120410416439491) (lf 671794)) (node (lf 117108525703317) (lf 3959840787) (lf 680003) (lf 3227925)) (node (lf 2214830101) (lf 279256166205571098) (lf 6376087631) (lf 11275378728)) (node (lf 10773132750418941878306) (lf 5033746499) (lf 7584194605) (lf 16912621692))) (node (node (lf 1433745) (lf 12684992677) (lf 7315628109) (lf 8389361724)) (node (lf 100615582834835) (lf 103366442524836) (lf 14497259668) (lf 3211559)) (node (lf 6375612447) (lf 68723570860077) (lf 1013431976446263456) (lf 10201653272)) (node (lf 3691372583) (lf 112713432342723) (lf 1135037413930401964) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 128104447402149) (lf 1646665) (lf 131407344681134)) (node (lf 1812111379) (lf 16040452267) (lf 14966989007) (lf 141304157634784)) (node (lf 119307280490633) (lf 8120639543) (lf 1117012018828214424) (lf 3162443)) (node (lf 10625473221738958618640) (lf 1135011022429847708) (lf 136355549880488) (lf 16644104312))) (node (node (node (lf 1630343) (lf 119860189937736) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 8560262142083443769480) (lf 141303419347153)) (node (lf 46731190542357) (lf 797232803100295312) (lf 132506252353743) (lf 3195149)) (node (lf 120407060603027) (lf 136901614280873) (lf 51133398294557) (lf 3195245)) (node (lf 11476967587) (lf 105015575691422) (lf 130857655943338) (lf 14228267092))) (node (node (node (lf 1286289) (lf 138553095848026) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 981897982156300482) (lf 17249018089)) (node (lf 7822122132367603810436) (lf 33538661834789) (lf 1744981) (lf 3277079)) (node (lf 6241361941) (lf 105015911211163) (lf 123710025195727) (lf 13422862408)) (node (lf 99517413531813) (lf 13624729795) (lf 8389500973) (lf 102264782405656))) (node (node (lf 1695879) (lf 1433647) (lf 15906480331) (lf 17181941996)) (node (lf 819742003801809030) (lf 846777897163456660) (lf 6376022039) (lf 3195179)) (node (lf 6375596055) (lf 8389107765) (lf 1153045214162190496) (lf 12214255623)) (node (lf 100617059377319) (lf 918844288368394372) (lf 7584211051) (lf 128654135607336)))) (node (node (node (node (lf 1122437) (lf 131953610063926) (lf 1122437) (lf 1122437)) (lf 101716705222793) (lf 43985364631560) (lf 62129856716849)) (node (lf 5570224147) (lf 8781505959783715651750) (lf 16040714443) (lf 3187075)) (node (lf 7969714099905612644488) (lf 66524279119913) (lf 423388948615282762) (lf 3342667)) (node (lf 725166411895472272) (lf 516155) (lf 61030211084363) (lf 10201735192))) (node (node (node (lf 9740205152083120300038) (lf 136352864600136) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082649251) (lf 12175328513094859710530) (lf 141303419117745)) (node (lf 10182981046451145187346) (lf 3691421747) (lf 132506252353737) (lf 3326221)) (node (lf 120409073901723) (lf 1116994424628740264) (lf 68725718556701) (lf 3285391)) (node (lf 29139809902627) (lf 34088887451680) (lf 62129722712109) (lf 1835153))) (node (node (node (lf 1417349) (lf 16913268860) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 5167996997) (lf 16712016057)) (node (lf 1677910035) (lf 270246767524986916) (lf 51132995510293) (lf 3178785)) (node (lf 12684861595) (lf 104466155389082) (lf 123160269275294) (lf 15704563818)) (node (lf 810742502202318980) (lf 46734412128323) (lf 132507057873069) (lf 15033630744))) (node (node (lf 927837191354318982) (lf 7449485359) (lf 1062963875027697860) (lf 140754468831420)) (node (lf 13745439023113) (lf 252231819058266134) (lf 5503500310) (lf 3309873)) (node (lf 12819112095) (lf 68723570810909) (lf 557092) (lf 13422362631)) (node (lf 819750800901554310) (lf 1630279) (lf 7584211023) (lf 100067638165556))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15033860148) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 26940786663433) (lf 598087) (lf 909391)) (node (lf 663569) (lf 7449468967) (lf 6375989323) (lf 7382745150)) (node (lf 252219172996694036) (lf 1515577) (lf 136903762026697) (lf 3309885)) (node (lf 12819095703) (lf 139100906021037) (lf 901158) (lf 1835015))) (node (node (node (lf 73735) (lf 119859250413626) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 128107668906181) (lf 132507192107217)) (node (lf 84672462880915) (lf 62125695672361) (lf 1712209) (lf 3260675)) (node (lf 1269787) (lf 66524279021593) (lf 14899962058) (lf 3178845)) (node (lf 2617548835) (lf 4228341815) (lf 131407546245323) (lf 12214255633))) (node (node (node (lf 237585) (lf 131955623329876) (lf 237585) (lf 237585)) (lf 1053937981860438178) (lf 120410282221763) (lf 9445818464106941382832)) (node (lf 117108525670547) (lf 3691405347) (lf 5704933443) (lf 3293455)) (node (lf 2214830107) (lf 34638710399019) (lf 1826911) (lf 1089553)) (node (lf 3020234789) (lf 4765294659) (lf 68726792478765) (lf 16643981329))) (node (node (node (lf 647199) (lf 138554572243056) (lf 647199) (lf 647199)) (lf 11879686309) (lf 7315529805) (lf 68726792364093)) (node (lf 3691241495) (lf 103916265447573) (lf 119311307415701) (lf 3227941)) (node (lf 2214846491) (lf 8389107771) (lf 141302345441441) (lf 1105937)) (node (lf 3691323431) (lf 5704851525) (lf 1135039063399416012) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 252227970163589128) (lf 109964519030918) (lf 131957436268750)) (node (lf 1712273) (lf 12819243183) (lf 7449862223) (lf 141304224686305)) (node (lf 88520954912905) (lf 66524279136309) (lf 123709622395033) (lf 3227973)) (node (lf 1318945) (lf 851282596235411612) (lf 132506789159081) (lf 16107044871))) (node (node (node (lf 1122439) (lf 136351925076026) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 7969930299079227113608) (lf 141303419347177)) (node (lf 46731190509587) (lf 132503030849709) (lf 114912858317001) (lf 3211529)) (node (lf 102815008792731) (lf 136901614297257) (lf 122060489179290) (lf 3342685)) (node (lf 3422871587) (lf 105015911309487) (lf 130857723322538) (lf 13422362641))) (node (node (node (lf 630813) (lf 128657491050586) (lf 630813) (lf 630813)) (lf 4094009387) (lf 129206509461699) (lf 2039991)) (node (lf 117110136316053) (lf 92484965266054652776169490) (lf 679955) (lf 3277077)) (node (lf 4093911069) (lf 270248416591036442) (lf 6376087583) (lf 12080685108)) (node (lf 95119098552483) (lf 369335856072785987) (lf 68727060930637) (lf 92369177608216))) (node (node (lf 1695889) (lf 15906218149) (lf 3984911095072614334532) (lf 68726725247036)) (node (lf 100615985504407) (lf 103366442524820) (lf 118761551593620) (lf 3227943)) (node (lf 4228112411) (lf 68723570860061) (lf 1153045214564909216) (lf 11274616839)) (node (lf 88858040197222780681601030) (lf 117111478853827) (lf 1135039063399170220) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 119858981978166) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 44535120453701) (lf 1974385)) (node (lf 3422724115) (lf 12819226791) (lf 16040730831) (lf 141304157569248)) (node (lf 119309428007061) (lf 3825639465) (lf 1117015867454455960) (lf 3195211)) (node (lf 123705863954589) (lf 1135011022027194524) (lf 131957033337000) (lf 16912449543))) (node (node (node (lf 40134926082057) (lf 15034024008) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 8560262142083443753096) (lf 141303419314385)) (node (lf 46732801155093) (lf 1080961229026328720) (lf 123709085556937) (lf 3244301)) (node (lf 120409073885339) (lf 136901614280857) (lf 68725718605901) (lf 3244397)) (node (lf 11476983971) (lf 4228358193) (lf 1941613) (lf 14630469649))) (node (node (node (lf 1417361) (lf 15705309290) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 1053955576194228418) (lf 17249018073)) (node (lf 7822230220957683957892) (lf 33538661834773) (lf 51132995625029) (lf 3195163)) (node (lf 6241624093) (lf 104466222637226) (lf 123710025195679) (lf 14228168788)) (node (lf 6641602578041397330052) (lf 111063963566275) (lf 110016824881924623630434348) (lf 109961363914776))) (node (node (lf 1433759) (lf 3288719403) (lf 14027432133) (lf 17181941948)) (node (lf 819742003734659206) (lf 1499191) (lf 6375923735) (lf 3309867)) (node (lf 6375858207) (lf 8389107757) (lf 7315431461) (lf 12214919222)) (node (lf 100617059360931) (lf 954873085387358340) (lf 925807) (lf 131952670539816)))) (node (node (node (node (lf 1220741) (lf 136351656640566) (lf 1220741) (lf 1220741)) (lf 128105521225897) (lf 43985364615176) (lf 62129789829200)) (node (lf 3422773267) (lf 1450033) (lf 14966972615) (lf 3195139)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 423388948615282714) (lf 3178833)) (node (lf 1008894837821505680) (lf 4228309023) (lf 60480388161610) (lf 11274616849))) (node (node (node (lf 110512261243017) (lf 138551887888456) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 12175328519692063703115) (lf 9445818464107210014928)) (node (lf 10182981059645553156114) (lf 3959857203) (lf 8265082710607389065360) (lf 3162383)) (node (lf 120409073868947) (lf 1116994424628641944) (lf 12839352759550854397980) (lf 3252619)) (node (lf 2751766563) (lf 34088887386144) (lf 8389501035) (lf 15704342545))) (node (node (node (lf 1417373) (lf 131957099724906) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 6241755211) (lf 16711884985)) (node (lf 30238650343447) (lf 270246767524986900) (lf 50583239802948) (lf 3211553)) (node (lf 10805813397) (lf 1548349) (lf 122610177917086) (lf 16107217008)) (node (lf 1368103) (lf 5167947843) (lf 139104127639757) (lf 128653061865496))) (node (node (lf 1187857) (lf 3154468903) (lf 1695823) (lf 7449862207)) (node (lf 18143619768329) (lf 279253966913847318) (lf 6308806678) (lf 3162419)) (node (lf 14966595743) (lf 95509714816837451367415836) (lf 7248314404) (lf 13422878792)) (node (lf 1384489) (lf 4899528771) (lf 7584210991) (lf 102266661453876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c0a0806b00c9 0x1ff2435c01f0146 0x1fa2436c3150636 0xf4c2d6486f8646) (w 0x21ce360806890e3 0x1a434f87430d81 0x7ac0f68875800e 0x21de1ba866a83db)) (q (w 0xe9c34148798b92 0x17842ef806490f7 0x21fe0dd857a90fb 0x14c34d87410d65) (w 0x16ca441c0071103 0x1a6c003488588a6 0x14c35086b4910f 0x6e2445c6c11113))) (q (q (w 0x11d4032488d852e 0x223e2d785b504e2 0x2202448c38910f9 0xbe2449c0070396) (w 0x38c17d489583ce 0x226609f8528912f 0x226e1ac818b0a51 0x227607380e503d9)) (q (w 0x14b244fc4750ce9 0x99403248a188ea 0x16fc2cf48a388ea 0x229e0dd82f2914b) (w 0x22a6271857d0152 0x16d2455c5b90b41 0x9dc11748ad8486 0x22be262864c84ef)))) (q (q (q (w 0xb82458c3e70af9 0xb72459c2bd0616 0x161245ac2bf06d6 0x22de20584f9091e) (w 0x161245cc73f0ddd 0x17dc34148bb880a 0x22fe1948304917b 0x19b2460c5470d09)) (q (w 0x130c27148c386ce 0x231e1c28358918b 0x1b5a464c5fd0d01 0x4ac36086d78e86) (w 0x123c34148cb80d2 0x62c1da48cd8d0a 0x23461f984e8919f 0x1a02469c5e500c9))) (q (q (w 0x121434048d58a8e 0x23661fe858491af 0x161a46dc29700f9 0x101c2c448dd8bee) (w 0x23862fb858491bf 0x1a02469c5e311a5 0x172433448e38c0e 0x239e32584e291cb)) (q (w 0x1aae03486ab0d91 0x19aa364c48311ad 0x23a61b388d78b92 0x1a12475c4070b09) (w 0xe8434148ed8742 0x23c62f8868091df 0x432479c54711d9 0x17c1c848f5806e))))) (q (q (q (q (w 0x11cc1fc43918726 0x1d0438a439387a6 0x23de1f385788e2b 0x19b247cc0b705bd) (w 0x16fc33448fb86ea 0x23fe20384f891fb 0xd5a443c69d110d 0x2dc27049018732)) (q (w 0x23dc3d849038986 0x241e3598052920b 0x15ea484c5b911ed 0xd8416e490b8b6e) (w 0x161a486c31b057e 0x37c0f6490f83be 0x36e3b2807f01b6 0x23aa06fc3850ced))) (q (q (w 0x18043e049118c02 0x231605b88c49227 0x77c2c788df0f61 0x23404482210456) (w 0x245630088ee91bf 0x1f0446f83290f52 0x1684230843a91bf 0x8bc26989178b4a)) (q (w 0x7bc16183a70c9a 0x1bd438b86ef000e 0x1b0c35086a50d3e 0xa140bb80690d82) (w 0x100420286810d06 0x77c112858f0f62 0x22403f85870b0a 0x18040ff8765011a)))) (q (q (q (w 0x237c3d281c30396 0xbea202c1bb0f82 0xe7c07386a5857a 0x1b04376806903de) (w 0x1b0613c876500fe 0x132416f815709c1 0xfac057c2c3015e 0x1ad4386800700a6)) (q (w 0xc1c36086a10d3e 0x118c20b84810442 0x187c31081df078e 0x22403f85870b0a) (w 0x1ad60ff8765011a 0xf41f580ad0211 0x1a6c3578711000e 0x1a7435086a901b6))) (q (q (w 0x1b94374879d0f52 0x73419983290dc6 0x88435a83070f4a 0x118c20b848104a6) (w 0x18840ef81a7078e 0x15e42c385850c3e 0x1d94046808900fe 0x16e42f981ff0376)) (q (w 0x36e3e084050f8a 0x13f2202c0e305f9 0x19ac3e646a181c6 0x1ad644580688d53) (w 0x41a34fc7430d3d 0x15e2360c1930166 0xe8417c46e58b72 0x1bbe162864c8ddb)))))) (q (q (q (q (q (w 0x1ef2388c3850f5a 0x222e1f387b50a06 0x220a46fc68b0ce9 0x1d9403f80ad016a) (w 0x1ec428687bc9233 0x16fc335488b9116 0xbc248ec7cd1237 0x130c271891f8152)) (q (w 0x1f3446f87c49243 0x15e42db85bf0b72 0x131c48c49238f82 0x222e4458922924b) (w 0x139426f85c11249 0x82408649238af2 0xfa42bc49258786 0x1622494c5c1124f))) (q (q (w 0x16dc33d492b83ce 0x24be1ec84f0925b 0x1ea233ec68f0cf9 0x45c19582f30e22) (w 0x24c6166864c8e23 0x354179835f1235 0x1a7434d80070122 0x138429e80530d66)) (q (w 0x1ec4287879d1232 0x16fc2bc88f707c2 0x1d9403f80550e92 0x1ef43da89290986) (w 0x14c0c989249267 0x1c34d869d0d66 0x1d9403f83e109ba 0x19d2492c1bf038e)))) (q (q (q (w 0x24de2db89358d1e 0x249437285790f8a 0xd7c388879d0f7a 0xe143d6864d059a) (w 0x24a418389330f9a 0x7243d287b50986 0x36c3d081c7037e 0x246249cc7c10376)) (q (w 0x24a449184e107c2 0x14d429687b89233 0x1a6c34e86b300a6 0x244051800708ae) (w 0x22a406a83e1002e 0x1e7448c893905e6 0x1d2449987cd0e22 0x1fc037805900aa))) (q (q (w 0x24a426181bb0eca 0x6fc0e487a50f6a 0x1f0406d87a1038e 0xc9c04889249153) (w 0x1384287879d01aa 0xf9c054835f0f62 0x22a449082f105da 0x1ed426189290f7a)) (q (w 0x6ec3e080550e92 0x36c3d081c90f4a 0x2202454c88b0f92 0xf6c08680070326) (w 0x1ef428087b1006e 0x6fc0e3876500fe 0x24743e04881864e 0x248626789309233))))) (q (q (q (q (w 0x2a406788810f39 0x1e940dd846905e2 0x33c17849238392 0x16dc49a87bc924b) (w 0x248c37285790f8a 0x24641c287ad1242 0x22a444587c90f82 0x36c3d081c90f4a)) (q (w 0x118c440491986be 0x101c01b841b083a 0x14043d882f10152 0xe143d689210f7a) (w 0x7243d289250f3a 0x16fc33748818376 0xd7c48c88810f9a 0x1f2406d87a10f82))) (q (q (w 0x6ec17688a91116 0x36c3d081c90f4a 0x1ec428087bc8cdf 0xc1c0848881806e) (w 0x24662a385269117 0x36c3d088811151 0x248e1ff841a9103 0xf942bc492587b6)) (q (w 0x1acc02985c11263 0x2494003869b0d3a 0x1ef428087b10d37 0x374440810d0326) (w 0x1d9403f80a91116 0x22a40df81c70f82 0x36c3d0866f060e 0x7243d281bb05e6)))) (q (q (q (w 0xbca34ec0db0f42 0x1a743ce86b3819e 0x22a40e487a50376 0xeea34ec0db0f42) (w 0x1eb41cd82f90402 0x6ec38883850c96 0xcac3d4835f060e 0xd7c0e487a5123a)) (q (w 0x22061ce83bc8e23 0x14043d880370d35 0x1d9403f81930f7a 0xe143d689211102) (w 0x6fc0e3891b0f9a 0x7243d2835f060e 0x19bc34e87110f3a 0x1f0406d87a11152))) (q (q (w 0x19be497857881b7 0x161234dc6010b0d 0x130c270469d8c02 0x22062fa86808e23) (w 0xb14445c4c30c99 0x24762df857a9153 0x1a12490c6010d01 0x17c42c249258732)) (q (w 0x24e62dc857a9267 0x137a49dc4c309bd 0xaac310493d87ce 0x250607184fa927f) (w 0xb824a1c4c309f5 0xaac10749458392 0x25260e4857c928f 0x23fa4a5c1c905c9))))))) (q (q (q (q (q (q (w 0xd841a5494d8986 0x25460f58586929f 0x1f024a9c3590f59 0xb724aac5f50b5a) (w 0x79c2c349578392 0x256e2fb868092b3 0x19124aec5b70af1 0x7242bd495f91e2)) (q (w 0x258e1ec84ee92c3 0xcf619e80cf067d 0x24ca4b2c33f05e1 0xaf416e496787fa) (w 0x25ae1b5866c92d3 0x16b24b6c0cf0249 0x1724338496f8c26 0x25c62e485788ce3))) (q (q (w 0x15e24b9c0db1271 0x10bc3d8497587b2 0x25e60dd857c92ef 0x23aa4bdc3a70d09) (w 0x101c27e497d8be2 0x1b0e361806892ff 0x260617d889d05f1 0x1a0a4b9c9730f81)) (q (w 0xe744a94983873a 0x17c434149538732 0x25562f88954930b 0x19324c3c8ed0f51) (w 0xe6434149898996 0x26361f384189317 0x187a4c7c5f10b5d 0xc3c17d49918b92)))) (q (q (q (w 0xbcc3d24993857a 0x265e20388e0932b 0x2241fe840712ed 0xaac3124977811e) (w 0x266e0ef85889333 0x15ea4cec95b0f89 0x101c4c6499f8b9a 0x268615f82dc931b)) (q (w 0x3a4362873d0da9 0x8c27849a380d2 0x58c46949a5803e 0xf4c22b49a7803e) (w 0x1afe3a086be9353 0x20424d5c15d0a59 0xe3a4d6c2bf057a 0x8c27749af84d2))) (q (q (w 0xcc46d49b1803e 0x26ce1b3882a91b7 0xbc4176816301a9 0x26de0c583b2936b) (w 0x26e60308063071d 0xeea4ddc48109f1 0x216441482ab073a 0x154c34249bd8fe6)) (q (w 0x13fa4e0c3ad137f 0x227c03249c3880e 0x14a4293827102ba 0x17aa4e3c677138b) (w 0xd2a4e4c06100be 0x17a24e5c2c5074e 0x223a2f3c5e700c6 0x17a61ae835702ba))))) (q (q (q (q (w 0x21024e6c0d90609 0xd7c33549cf8996 0x274e475883293a3 0x48a4eac24306ad) (w 0xd5a4ebc03f0a26 0x16e442241b7836e 0x1644289866293b3 0x1c363a1870c8a27)) (q (w 0x1c3a4edc24106ad 0x1a7c003470f8e7e 0x190423c86468d3f 0x277e2dd866a93bb) (w 0x27862a484cb09f1 0x1aee02987310d75 0xdf4336815505bd 0xa2414382f893c7))) (q (q (w 0x279e132824693cb 0x1a24f4c4450b59 0x55433646bf8d7e 0x27b62f8890e93d7) (w 0x1924f7c23b06ad 0xd624f8c5db0bba 0x16a429649f3830a 0x27de01f812493eb)) (q (w 0x262a4fcc30d112d 0x114425249fb8bee 0x27fe01f843493fb 0x149a500c4510b59) (w 0x17d43414a0388a2 0x281e0318396940b 0x282616381cd0af5 0x26a21c9c0230725)))) (q (q (q (w 0x840eb49a988e6 0x76601081d883af 0xfea0edc02103b5 0x8c1fa43fb8046) (w 0xfe601183f887eb 0x7e20fec03303f9 0x22c0cf41f98066 0x77601081dc833f)) (q (w 0x3da15bc08d056d 0xcc0fd40f78062 0x3ce01880f283f7 0x3c207ac03101e9) (w 0x92c13b40f18062 0x10e01780428497 0x1020d1c08b0345 0x22c0d04041805e))) (q (q (w 0x676045819c8343 0xae213bc08d0575 0x23415a42b9811a 0x35e00f80d6856b) (w 0x34a06ac01f01a9 0x23c26040d3803e 0x12fe04784be8577 0xfda022c02f0089)) (q (w 0xd420843f78046 0x103e01a840e8823 0x12b2209c0350825 0x21c25544ad810e) (w 0x7be01581ee8957 0x652074c02901d1 0x21415641958106 0x130619c89d6855b)))))) (q (q (q (q (q (w 0x23aa289c3390a25 0xc6436049d78be6 0x7b601581ec8d83 0x1a44ec0291139) (w 0x1a9c00346a38d46 0x1a9e35c8052800f 0x14a35bc6b700a5 0x1b1403440538d7a)) (q (w 0x1a636380688d73 0xb3a35ec705059d 0x1bfc16746c58e06 0xb3e38082ce8d8f) (w 0x1bca375c7410dd5 0x1d0436346f38e82 0x1b2e3a186ca8d8f 0x1c5a37ac7430de9))) (q (q (w 0x1d0c39446ff8e86 0x1c0e3a187348e03 0x1ac2167c743059d 0x1cfc36646b18e7e) (w 0x1b4e39f86d28d9b 0x1a8a373c73f0dcd 0x1cfc36246a38e7e 0x1e39e80068d8b)) (q (w 0x1ae2353c73d0d4d 0x1cc438d46b98e7a 0x1a639880688e0b 0x6a029c70900a5) (w 0x1d400d40318062 0x96012801a80eb 0x6a017c02f0035 0xd400d40338066)))) (q (q (q (w 0x1c6038801a806b 0x6a039c0730035 0x1da400d47098ece 0x1c6e3c2801a8e2f) (w 0x6a394c77b0035 0x1db400d47318ee2 0x1cf63b9801a8e6b 0x6a39fc77f0035)) (q (w 0x1e5400d47418f1a 0x1d9e3c4801a8e87 0x6a3b4c7990035 0x1e0c00d476d8eee) (w 0x6e3c8801a8ee3 0x1f2007c00f00f9 0x4c03e40118022 0xf6013803c8027))) (q (q (w 0xea01cc0270071 0x20401e4027804e 0xe604080388077 0x10a013c081004d) (w 0x74020403d803a 0x10e00e80448083 0xba012c7450049 0x1d1c384402f803a)) (q (w 0x1f63a48716808b 0x1ca2384c7590e35 0x1d3439847178ea6 0x1ca63a587348e37) (w 0x1cfa398c74f0e79 0x1d743a047358eaa 0x1cfe3b087428e7b 0x1da23a0c75b0ecd))))) (q (q (q (q (w 0x1d443b647438ec6 0x1d663ab87708e93 0x282200dc75f0035 0x71c2bd475d857a) (w 0xe6c18888948ec3 0x9840eb4763858a 0x16b413285b483af 0x1da622983d68ecf)) (q (w 0x1db615f831712ad 0x114c22583f509d1 0x1dce0e488b48ee3 0x1dde3e883310ff9) (w 0x17ba0ebc1b503ad 0x5023bdc5ad0ece 0xfc43bd477f80c2 0x97c2d7478387a6))) (q (q (w 0x1f6c07188168f0b 0x10e04480428f13 0x1e3603a80710ab9 0x15662ad80790ab1) (w 0x156e010801f05e1 0x184c3c8c0770ab9 0x16fc42f47958946 0x23b440847998b92)) (q (w 0x255e2df8578916b 0x167a504c1850281 0xe743424a0b8be6 0x104a45ac8b5141b) (w 0x62407a4a0f893e 0x127c24d83d681eb 0x16d43b382449423 0x16b2509c07b0936)))) (q (q (q (w 0x27c42d74a1593e2 0xa640dc4a178486 0x16fc40d4a19852a 0x108c21386429437) (w 0x287612185e88847 0x287e24a849f0869 0x2132510c2c505f1 0xd843b64a238a92)) (q (w 0xc8c18d87e68edb 0x262615f8988944b 0x222a513c6d710e5 0xfa426f4a29857e) (w 0x28b632788189457 0x4a2517c5c30ec1 0x443844a27944e 0x1ee63dc8013001e))) (q (q (w 0x1ad2518c46d120d 0x1fc2519c3ab0752 0x262640389890eda 0x1a6a51ac2ab0c45) (w 0x71416e4a3783ce 0x28ee15583ba9473 0x28f60f281e310e9 0x1a1251fc4d10c99)) (q (w 0x14c39d4a418756 0x134c3514a438bae 0x131c264888689a7 0x291e2fb887a948b) (w 0x216226dc4db0af9 0x18143414a498bee 0x29362f888d49497 0x26aa527c3e71001)))))))) (q (q (q (q (q (q (q (w 0x11ec1fa806507a6 0x269427684f10a0e 0x28c50449ab84e2 0x58c032889f0a5a) (w 0x9c44d289c71356 0x26a24d5c6770cea 0x271433a49c78936 0xa0c46549c58cee)) (q (w 0x29463b687ee9197 0x2714529c5471419 0x295e0e489a094ab 0x168252cc1c90b01) (w 0xdc1074a5b8b82 0x4c007803294bb 0x298605c82de94bf 0x16ba1b4c2bf06d2))) (q (q (w 0xf9c2c04a638472 0x299e093852894cb 0xf7626383dd09bd 0x29a626480b109c1) (w 0x139452283e9120d 0xa1c1054a6b89c2 0x2141084a6d84fa 0xf9c2714a6f8102)) (q (w 0x78c013820c94e3 0x241c35b88870d62 0x1a7a539c0b90162 0x19d253ac4c70992) (w 0x215a485c1c91216 0x242c3f94a778c02 0xf7434f490b90ba 0x2d40568a79920e)))) (q (q (q (w 0x29f653a84de94f7 0x202a53fc3e70835 0x202a540c8090bea 0xfa435a4a838bee) (w 0x1e9452a880e950b 0x242e4c4890b0e9e 0x262635f8a7910e5 0x13e252ac55111c5)) (q (w 0xc7452b4a79891a 0x2a261858a2c950f 0x1e9a545c5d51111 0x133c27d4a8d8c9e) (w 0x2740744a8f8126 0x1cfa548c4ff09f2 0x4438d4a938022 0x14fc353872c952b))) (q (q (w 0x2a66327885a952f 0x206254dc6d70255 0x2a66185831d1532 0x242a54ec27b041d) (w 0x17dc423490b8ee6 0x2a6448587f2953f 0x44398490b8fe6 0x2a663d2800f0026)) (q (w 0x19aa238c471097d 0x2a8e1b68aa18baa 0x1d82485c90b100d 0xea44394aa58baa) (w 0x9441a443ab8756 0x8c21b6c36d0cd6 0x2222553c8730dea 0x28a44214aa988da))))) (q (q (q (q (w 0x2c40b888ca9557 0xafc16f834b0692 0x115c43e867a9197 0xb7c03c806b06be) (w 0x28c0a083d308e6 0x14a429380a902b6 0x2ab64d284e909da 0x2abe0ad80a301a5)) (q (w 0x14b2558c6b90dc1 0x117c2914ab3830a 0xd7c4964ab58a3e 0xf6418e8a5714b2) (w 0x216c2948aaf09e2 0x24b62a38a2301f2 0x101c4a7867f0b09 0x142441b8529024e))) (q (q (w 0x151c42e831d155a 0x295e3ee8343057e 0xe9c17d84f50c99 0x288c52b87f289eb) (w 0x1fcc42d8a0d125a 0x1a52496caab10ba 0x24b6485892d0cca 0x115a52bcab30a4d)) (q (w 0xd7c16f4aab8932 0x2ace4ad8866955b 0x207255bc4c309f1 0xdac46b4ab98c9e) (w 0xa9c2e886209577 0x2af626684f8854f 0x1a2c1b083171379 0x1dca4dec7f30686)))) (q (q (q (w 0x26f442e87f31512 0x652485c90b125a 0x2a4278492d9562 0x2a261ff8abc937b) (w 0x2a1a558c4070831 0x2abc2784a8786d6 0xfd255fc529157b 0x2b0e1e98ac188e6)) (q (w 0x78c2c34ac589d2 0x242e4858806958f 0x19aa564c3db0d3d 0x17fc34145d18ba2) (w 0xe741b08a3a9597 0x1b6c51f812a9477 0xa0c35c88730d3e 0x6f40b880950292))) (q (q (w 0xd2c1a488cd0d06 0xe741b0890d05be 0xafc432878f0f86 0xc5c5068a3b062e) (w 0x6f61ec86e48257 0x28ee25580530e49 0x28fe016802909f9 0x2b36045808f0ae9)) (q (w 0x22c2567c3e30831 0x7245374ad18392 0x2b56445875695a7 0x188a56bc3a91595) (w 0x12aa56cc087010a 0x5c45534adb8e3e 0xd241a581c30396 0x17d41b082bf121a)))))) (q (q (q (q (q (w 0x1a1456b8683119a 0x1dbc3fc87f7073a 0x1a0a095c12b0f3e 0xdc53f4aa78c02) (w 0x2b76138838e94ff 0x132c3f789ab0fe1 0x1a343d0864d0986 0x23e256fc2bf0686)) (q (w 0x2b7c3fd4ae18632 0x4ae485812b0eda 0x4ac55d8a8710c9 0x1dcc1858ab895bf) (w 0x2b8e254846e8ee7 0x2b623b9cabb0ee5 0x17243124ae58bee 0x2b7a573c087010a))) (q (q (w 0x1fda3b9c12b0ee6 0x9341184abb9576 0x1dcc55d4adf8352 0x1a3c33b412b8256) (w 0x2aee05080d28ee7 0x1932574c4c50a3d 0x1a02575c2e109b6 0x107c3d74aed8a9a)) (q (w 0x13a2577c0870102 0x15344714af187b2 0x4400980308a9b 0x2ac16182de95e7) (w 0x13341ff84fc8157 0xbec14282fc95eb 0x2bde0bb887285fb 0xa1446e4af98916)))) (q (q (q (w 0x187c20b857895f7 0x2be220bc5f70b92 0x118c2554afd9112 0x1afc38f85790916) (w 0x5dc2e48ad90c3e 0x105c016868315f6 0x105e2fb86810916 0x161257dc02d15f9)) (q (w 0x193220bc5f7082e 0xdec5504afd8582 0x224e0e1889286f7 0x1ef4008800f0e81) (w 0x5fe0bf819c9543 0x13b455787710a59 0xbf41cf86be8ee3 0x64c1e142fd85f6))) (q (q (w 0xa4c4f34aff86f2 0x8ba580c35906b6 0x15b213fc27f035a 0x98c1ae4b0382f6) (w 0x98c1cb4b0586b2 0xd6a583c35906ba 0xdd416e4b0984ca 0x12f42ba4b0b8392)) (q (w 0x2c3e1e88412961b 0x14b2588c4bd0869 0xe641ac4b13826e 0xe2423d8064962b) (w 0x19dc58bc675070e 0x11ec33a4b199356 0xe2c1c680649637 0x10242058874963b))))) (q (q (q (q (w 0x2c862c58436963f 0xbca591c4070d41 0x17c2f64b2586be 0x33c1774b2780c2) (w 0x2cae0e5857a9653 0x2502596c49b0a59 0xf844414b2f8986 0x2cce05c8b3187d2)) (q (w 0x2cd62c480e11479 0x23b259bc1e70e35 0x19842b64b398a92 0xa3415b4b3b8ae2) (w 0x7401082270456 0x1b8c0e64b3d80ba 0x26943ac46e3948a 0x2d0612085ae967f))) (q (q (w 0x2d0e0e5837105b9 0x23225a2c36b0cd5 0x27943104b478aa2 0x54c3884b498546) (w 0x5343884b4b82ae 0x2d365a583bd02a2 0x2d3e23184651275 0x53e1e0814f0775)) (q (w 0x2d462fe85510d0d 0x8825a9c31f11f1 0x4f42944b55860e 0x2d661e4843a96af) (w 0x2d6e2e9853b0cd1 0x10625aec4170035 0x4a25afc3e508ca 0x11a43344b61812a)))) (q (q (q (w 0x29662e98a5916c7 0xeb417d81750d09 0x9c05b83ea875b 0x1afa385c70b0d5a) (w 0x25c400d46038c06 0x2d961ba88f892e3 0x225a5b3c69f15f1 0x2bd434f4b698742)) (q (w 0x154420184f895eb 0x29861b98a608807 0xeea5b5c24706b5 0xa6c1da4b6d86ea) (w 0x2dc6120835c96df 0x2b525b9c4f70b11 0x2dd64d28751057a 0x28e25bbc2530775))) (q (q (w 0x160c27c4a3986e2 0x131429984e096f3 0x2df6071872896f7 0x29f25bfc5330cd9) (w 0x15f42bc81bf08da 0x1234439888907d2 0x1d1c3a285890b0e 0x1d3c183855a891b)) (q (w 0x13bc56a4a7d96ea 0xbca56ac023003e 0x1d3c00f802113a2 0x16c24e8c5c916ea) (w 0x38c17f4b818a4a 0xe141794b838e52 0x2e1e00f8021170b 0x1ad24e8c9d10e85))))))) (q (q (q (q (q (q (w 0xeec13e816d04ae 0x1a0c4668685077a 0x29f43a387450cd6 0x1d5c29d853d0742) (w 0x1c5c5c387431362 0x1d3c3a88ad5058a 0x24005800d16ea 0x7c01082f306be)) (q (w 0x1d0c3368b750e9e 0x2b541628717170e 0x1d44004800b001a 0x7c01082f306be) (w 0xbc24d8cb750e9e 0x1d3c00f80210cbe 0x1d4256ac9b116ea 0xccc5be4b898742))) (q (q (w 0xbec1dd82ab0e9a 0xbcc3a9835f058a 0x7c0108b8705e2 0x1d4453e8b750e9e) (w 0x3400580091712 0x34005800913a2 0x7c0108b2493a3 0x2df65ba8b258e9e)) (q (w 0x1adc17c81a70d45 0x192c26484c709b6 0xf9c27284df029a 0x2df41de87470e8a) (w 0x136e53e8b890ea2 0x64c3ad85050e95 0x14143ad4b8b9362 0x9e415681ff067e)))) (q (q (q (w 0xbc44e88ad51362 0x7c0108b750e9e 0x1d1c5c588890df6 0x2e2e5c38742867f) (w 0x1d3c51087170cda 0x2453e8b8916ea 0x2e363a8800d0016 0xeec26d833f0eb1)) (q (w 0x2e3453e8b89077a 0x34005800916fa 0x1ca407f82fa89b7 0xbc43a98333058a) (w 0x1d0c1038b870e9a 0xf9423385d3083e 0x7c0108b8d09b6 0x95c1de8b750e9e))) (q (q (w 0x2c0048b7d0776 0x29f45c48751001a 0x106c24084ac971b 0x81c1f38b8f883e) (w 0x9e419f82ad0eae 0x222439086fb13a2 0xeec12b83bd02a2 0x11b453e8b8916fa)) (q (w 0x1afa5c8c747171a 0xa8420f841b0902 0xf6c2be81cd0412 0x5a416482c70d46) (w 0x1b9c5c882ff05f2 0x54423686b7120e 0x1d1c3a28257171a 0x2df41de83bb16ea))))) (q (q (q (q (w 0x2e3653e8b890ea2 0x288438b866b1715 0x29f45c48b750e9e 0x1d44006800b0012) (w 0x1d5c1008a649717 0x222437d833f055a 0x27443a384db02a2 0x2e345c58279077a)) (q (w 0x29f45c48b7d0776 0xeec129857a867f 0x2df45c68a7d1712 0x136c498833e89b7) (w 0x163c112433f971a 0x259226dc01d0042 0x1d3c00f80210a12 0x259656a89b116ea))) (q (q (w 0x2e2c0ef84db166d 0xeec14f89d10ebe 0x29f45c4875116fa 0x24005833f0e6a) (w 0x13243264ad5801a 0x2e245a64b378592 0x39417d4b8b94fa 0x2e243a88a7d0592)) (q (w 0x1afc5188988971b 0xbfc27e848b03c2 0x1d1407181911282 0x2e243a88a7d0e8e) (w 0x143c3ad49898986 0x1d5c5c589890e96 0x95c38d89650542 0x1cd45c683bb15aa)))) (q (q (q (w 0x26c45be83bd067e 0x2e24006800b0012 0xccc5c1474b94fa 0x163c26d822b03be) (w 0xa7c19f87350e96 0x740108b7d0776 0x1d4453e8b750e9e 0x244e8875f1712)) (q (w 0xb7219fc00d0016 0x193226dc1af034e 0xa3c15b474b8586 0x5ac0b686848ea3) (w 0x262625185ac92cb 0xbc43a749b18a4e 0x28c626184fc93a3 0xc1453ec1df11b9))) (q (q (w 0x182c2d64ad5867e 0x193c19f4b7588a2 0x266e4cd822696fb 0x1cfc2ad831b0e61) (w 0x2c004830716fa 0x15243424b83801a 0x2e2e1d286b49713 0x843a88a7d0441)) (q (w 0x1d4630b805d003a 0x10ba181c303067d 0x188c3ad84a70a1e 0x1dc2fb841301e2) (w 0x88414f82b700f6 0x164c3a88ad50606 0x174011801d0042 0x185c006800916fa)))))) (q (q (q (q (q (w 0xc0e5be86170b2a 0xb8451c80b714e5 0x188e0e487470e8a 0x1c2c53982570421) (w 0x7243a38745016e 0x1ada385c3e107d2 0x1c2c172837106e6 0xb0c16088870d46)) (q (w 0x15f41f483e10c46 0x1d140e48ad112c2 0x298448346238e8e 0x13943258a4508da) (w 0x1c2e3a3874509c6 0x1abc44380391245 0x1d1c3a28889120e 0x248e35680388ea3))) (q (q (w 0x11b41ee841f110e 0x2dc05c875108ce 0x96c0e1870b0162 0x1d541f385791162) (w 0x1d7c311874d0b1e 0x26943ab87450606 0x6ac36343039706 0xf7626c864d012e)) (q (w 0x7c010830313a1 0x13662a484fa8607 0x1cd421884bd0eb5 0x742c283fd080e) (w 0x2c00483030046 0x1a3c3ad4751801a 0x180439e85d90cea 0x16c2ad83970ea2)))) (q (q (q (w 0x34005800900ba 0x12f44c6875480b7 0x266c3a6405d894e 0x740108ad1080e) (w 0x156e4d287570606 0x12642a485270e11 0xff42098a0f09f2 0x1742ad87350862)) (q (w 0x8c00e84c30eb6 0x1cc418189a50eae 0x34010801f05d6 0x7e02d800b0012) (w 0x10c2010c29f0775 0x28d41fe8735094e 0x242fb88e1080e 0x8c00e800d0016))) (q (q (w 0x7c00d8b3d0e36 0x3400580090606 0xb0c1608886803b 0xf6c2be401f8e8a) (w 0x16e14f86428047 0x14a2175c4cb09b1 0x2cc17243038282 0x37458f44d986fa)) (q (w 0x1a123a6c0e10ab7 0x14e433647518a9e 0x2c924cdc3790eab 0x101c53f49d186c2) (w 0x71c150848c941f 0x64c51e820d041e 0x42408680e101ba 0x138c1f087470e8a))))) (q (q (q (q (w 0x167421f4a738986 0xf3c37f857908c2 0x79451e887307c2 0x16242c280e101ba) (w 0x22dc3a3874509fa 0x3400580090e36 0x1d143a6459d8986 0x2a2c2bd474d8e8e)) (q (w 0xfa410281930a86 0x1c442718a73020e 0x21cc58f8701015a 0x1d3426187470e8a) (w 0xf0253ec1e503c6 0x6440bb810b040e 0x78c3a6894314fa 0x1c6c45b8b8303ca))) (q (q (w 0x130c006800b0012 0x2a142be4a7d8b3a 0x1d1415282a10412 0x6fc58f4a7f8e8e) (w 0x29fc1e0820b0512 0x41c08580b5015a 0x1c6c5c187470e8a 0x2a16006800b0012)) (q (w 0x2a2e15281c70415 0x2a140c986090919 0x130c45b89430aa6 0x29f454585870b3a) (w 0x2438d85190e52 0x12365c1800d0016 0x174322868f0e85 0x29fc388875f0a7a)))) (q (q (q (w 0x16dc07e829f0556 0x6fc2bd820d0416 0x123407086090e9a 0x167453e85870be2) (w 0x1c6c5c18729116e 0x1464006800b0012 0x188c398405d8986 0x1d5c02e848d8656)) (q (w 0x745c1833f134a 0x3400580090e36 0x2e0c246833e80bb 0x2c004871b003a) (w 0x152c4a1448d801a 0x82c07e8a7f0b3b 0x1672311c0b5041a 0x374175459d81c2))) (q (q (w 0x22dc3a38745147a 0x3400580090e36 0x22223a6c59d0996 0x29b438888730a6a) (w 0x1d342c38a8b0c46 0x1d1c3a288b70b3a 0x123439484cb1706 0x1c6c2be83e107d2)) (q (w 0x188e006800b0012 0x2d453d85311111 0x81443986bf14e6 0x71c3a3874503ca) (w 0x40c1e04205837e 0x2c7c1508289041e 0xa863a38745015a 0xa0c4e882cd0691))))))))) (q (q (q (q (q (q (q (q (w 0x21cc44387530512 0x1d0c4448907170e 0x1c445bd85350a62 0x16242c384090542) (w 0x1d3c45b859d040a 0x188c0e481c7037e 0x1d1c3a2848d0e52 0x2c004871b1706)) (q (w 0x1c2459f84cb001a 0x34005800900ba 0x72c172405d8eb6 0x64c086420586e2) (w 0x7c35689070076 0x138c1f483e707c2 0x7e05b87470c96 0x1a9c39688af0a85))) (q (q (w 0x15e2141c74707d2 0x70c53582830e16 0x29845b287470e8a 0x7fc05b8205003e) (w 0x1ca44d287571706 0x1741948731065a 0x34005833f003a 0x81400f82e10012)) (q (w 0x1cc44d28757016e 0x7fc19683290e52 0x34005800900ba 0x2600e8b83067e) (w 0x3c2005c5491101 0xddc335400d8302 0x12aa00fc5d5003b 0x1524506405d890a)))) (q (q (q (w 0x70c16082e08507 0xcfe0df88828543 0x120427e448d838e 0x1c9435184ab01ba) (w 0x1722cec0530d6e 0x82435186210e46 0x544083810d01ba 0x374441405d8b3a)) (q (w 0x824086810902a2 0x71c0df805d0c4a 0x5a42ad405d8af6 0x161c086810904fa) (w 0x42610082090b12 0x13ec2adc16d020d 0x29b42c3459d81c2 0x95c444462383ca))) (q (q (w 0x82e51e88730416 0xcfe2bd8761067d 0x1c2e27e848b09f5 0x123419f86230415) (w 0xcfe21f83ce8417 0x15c2246c8b70812 0xa145b34723833a 0xfa41f088928e8b)) (q (w 0x154c1d286868e8f 0x279c48086828e9b 0x7623a7c00900e6 0x56c18282f30652) (w 0xe641d088c70e92 0x241c280330062 0xd6c2d4852a8ea7 0x2e242a38709026e))))) (q (q (q (q (w 0x178443e87530d0e 0x260c38b83850e9e 0x6c2fb800900fa 0x120c57b474f8bb2) (w 0x1d5e2a486808ea7 0xada3adc2610489 0xfd4278475f84d2 0x224e23d83f49107)) (q (w 0x2242480c2bd1115 0x2443e48918012 0x223e004888e90fb 0x228a032c00900c9) (w 0x2446948a38012 0x269600489b491a7 0x17a24dac00913e1 0x2401a45e98012))) (q (q (w 0xce0048032806b 0xc203ac00900e9 0x2403840318012 0x27460048a1480e3) (w 0x1ca3c6c0090f19 0x2450e40738012 0x28560048a1693e3 0x271250bc00914bd)) (q (w 0x2457949c58012 0x297e0048b1c943b 0x2c62530c009162d 0xd7c1e140098012) (w 0xaa435a4a6b8cf6 0x29ce0b180d294db 0x29ee15e830905f1 0x44009800f0e51)))) (q (q (q (w 0x2cb42944a7d8f3a 0x2cdc16386a294ff 0x2a2e3cd86ba950b 0x23344b2827d10e5) (w 0x4c3a44ad18d06 0x2b563d48011001e 0x15aa498c5d31261 0x19da579c4bd0a02)) (q (w 0x234a57bc87d071a 0x2c5e33b86750712 0x14740b7814b144d 0xb2c32645238a46) (w 0x1b6c3518129144f 0x52414486b90d86 0x1a14244816f012a 0x134a0b7c51d15d2))) (q (q (w 0xcdc020448989a2 0x133c59a44d1866a 0x13e427f8607099a 0x4140ca44d38b0a) (w 0x4161dd83bf029a 0x17a21dfc27b1595 0x13fe2d3826f111a 0x192446c27100c9)) (q (w 0xbb4565c3810706 0xbb40b1888c9633 0x90c2d9488d85e2 0x2c9600b80d4963b) (w 0x167a560c8711581 0xe141ab4b2d8b72 0x1a437881ee966b 0x1d3420583a3166f)))))) (q (q (q (q (q (w 0x237447081ff0d0e 0x1f142ca85470bee 0x22c03f868f0ada 0x1f12205c765011e) (w 0x14942d64b3d882e 0x1a0434285f112a6 0x1f042b685470abe 0x21dc48d83970b6e)) (q (w 0x154037866506ea 0x23c045806b00ae 0x70c205495385a2 0x1ec41ec84350afa) (w 0xff420389770742 0x151c2fb88e10d0e 0x1f34347856d0f8a 0x23c045808912a6))) (q (q (w 0x15f40d3840a92a7 0xe843d883d9086a 0x1a1c1fe840712ee 0x151c2fb88dd11c2) (w 0x224347856d0f8a 0x25da205c08f0116 0x78c2be858907b2 0xf542d641bf837e)) (q (w 0x42457f49778826 0x241c05480cf0f3a 0x15e41fc85d309da 0x10bc1ec88710afa) (w 0xc8c55281bf12ee 0x1642c7862f0f42 0x23c044807f00de 0x2c3c21b41098eca)))) (q (q (q (w 0x1bc08481bf886a 0x1e82084c08f0112 0x134c06c81df117e 0x101c4e185891522) (w 0x1f0436a81090f62 0x17c430086b90d7e 0x1a041cc83a50746 0x1fc2b685470d0a)) (q (w 0x1e943b2808f0116 0x1f3452a869312a6 0x23cc3d486530816 0x426047808b0ada) (w 0x2aba205c0cf09d9 0x19ec294886b070a 0x2b323e0c05700b2 0x3da084c7bd0212))) (q (q (w 0x22fe09281230142 0x23ce045808900d6 0x14b24a9c5490f71 0xd7c1724977827e) (w 0xdf44f582e4967f 0x2d9609f835a93d7 0x186c33d835f0775 0x95c1dd4b678b6e)) (q (w 0x23e405b88e696fb 0x2d3449648e7863e 0x1fc33f85ff077a 0x2e0e2a885530eca) (w 0xef45a682a31259 0x2e1e3b2807f0776 0x220a5c6c4390a4d 0x15b402c85010f82))))) (q (q (q (q (w 0x1ed23e0c08b011e 0x64c44487c1124e 0xeec1de82a915a2 0x1fc3ce832516ce) (w 0x25cc4aa84530eca 0x220e045808f0ada 0xe4082861d083d 0xc8c27186ad0dba)) (q (w 0x2e0c1f384c30d7e 0x14143d887b50aa6 0xd7c44180f90a1e 0x151c2b6876500fe) (w 0x19fc247808b011e 0x1eb2082c67b0bfe 0x2a62441c385141a 0x1ac0378883118a))) (q (q (w 0x151c33b83e700da 0x1ec4047808b0ae2 0x1ed4288879d0a1a 0x4324aacacd0a06) (w 0x1a7c0a886af0076 0xa841f087470392 0x2dc48184e305ca 0x1ec4287879d01ba)) (q (w 0xee261876500fe 0xd7c33a85b711ee 0x151c56684fb0cee 0x130c047808b0ae2) (w 0x15041ec8ae296cf 0x2a405984f10d6e 0x2ce39587b500fe 0x1a042ce85ff10e5)))) (q (q (q (w 0x110405982df0c96 0x1a8c3e287191192 0x72c2cd85d90d3e 0x1d9403f80db0386) (w 0x2ac54485b70cca 0x14043ce87b10af6 0x2b345b387b50a0a 0x146433a85b70a8e)) (q (w 0x1ac2af867706be 0x23c045857100de 0x2cc44187a48167 0x22c2b886770a8e) (w 0x16dc47b40b3811e 0x143c28287b10f6a 0x1f2405983250f3a 0x2ce566867512aa))) (q (q (w 0x265206dc4530a4d 0x1caa2cec0a9016e 0x2d3444b8543150a 0x1b0238cc7650742) (w 0x1d1c16a803b8076 0x1b0654c888b0586 0x1e8438c87a90652 0x13841f483e100ba)) (q (w 0x1fc0dd859d09c6 0x105426186650eca 0x2414287879d064a 0x1bc2a485b70ce6) (w 0x15b43e2806b00da 0x23c347899d0a8e 0x2cc34687c90116 0x1d1a02ec5b70af6))))))) (q (q (q (q (q (q (w 0xbb4360403b8076 0x1fc2bc857b0376 0x1e7419284150eca 0x16dc33989050a1e) (w 0x15b4035806d00de 0x23c347899d0a8e 0x2cc34687c90116 0xec172405d80ba)) (q (w 0x2ac05b88e7082a 0x1d9403f879d0a2a 0x2a6418d835f09aa 0x4144c187ad070a) (w 0x23c2a3856d0f8a 0x1ee402e867b0116 0x1ac347899d0a92 0x1a343e4806f00da))) (q (q (w 0x3a457a403b8166 0x1b0c27186d30162 0xe841f38afd10e6 0x143c5c387b10746) (w 0x2a6418d803b01f2 0xd7c4c187ad070a 0x130c02e867b020a 0x15442a9876500fe)) (q (w 0x1bc2a487b90f8a 0x151c2b6806b00da 0x1a343e4868f133a 0xee059808b011e) (w 0xc0402ec87f05d9 0x2abc4358b35076a 0x13c42db86730b52 0x149c22983f50f82)))) (q (q (q (w 0x1ed428285290a02 0x15243dc89730076 0x1ac02b806f00b2 0x151c2b687c500da) (w 0x23c059868f133a 0x123c30f403b8116 0xddc1dd40578906 0x4161b3866a8167)) (q (w 0x16762db803b0d51 0x137c34083e102dd 0x130c3b2807f09c2 0xe940bc416f8a92) (w 0x5e6070855312ca 0x1aa61d186090d05 0x1d9403f8a5510e6 0x1b6c09681790d83))) (q (q (w 0x11ac12e86a71112 0x137c33686691186 0x1fc27080ad016a 0x130c3ce803b0f9a) (w 0x123c53c412d82de 0x3842a984fa82df 0x1c6605b82e482f3 0x14f403f801f1111)) (q (w 0xec3e6812d0a76 0x1e7426181790d82 0x17461bb85d0825b 0x2da2395cad10779) (w 0x256a3b2c313057a 0x23c04585710a8e 0x1b0644486c08f43 0x24f23e0c3991309))))) (q (q (q (q (w 0xa8c536486b8986 0x48c05080d69107 0x22c0448055024a 0x154198898680ab) (w 0x2861d289be80ab 0x15419b864f11e5 0x22c288856d0a8e 0x15609684d5011e)) (q (w 0x15602a81090f91 0xcc629d83e309bd 0x28403f801f0d81 0x19b21f1c03b0f9a) (w 0x23261bc86c18a7a 0x130c464833107c5 0x4b402a850f0f62 0x13ea02ac03b0f9a))) (q (q (w 0x15c2096c68502e6 0x1bc047808b0abe 0x11a4558433180d6 0xde41bb8a9708ca) (w 0x19142db86690cd6 0x23403f86810be2 0x2b3428087b10a8e 0xcc402a87b50a32)) (q (w 0x1f34047808b0ae2 0x2363d087c50076 0x1f12198c0150281 0x26f416f43e38bee) (w 0xddc5af8a968f43 0x167428c866906f2 0x22b42d784550b6e 0x1fc03780590486)))) (q (q (q (w 0x101c01d87cd00aa 0x16762a488fe80b3 0x16403e47c58996 0x1ee4293889908a6) (w 0x1b4035806f0f8a 0x1a443e481090ac6 0x244c1f185f1011a 0x1e94282896c80b3)) (q (w 0xc1c192831b0f3a 0x1543da808b0112 0x16602c88ea80d7 0xeec2368257152d) (w 0x1e740c988c31712 0x42428283bd0cd6 0xd9c02a87b500fe 0x1f3402c87ad073a))) (q (q (w 0x25ea035c06b0076 0x193c2b687a90a8e 0x22c03587c90a06 0x1eb402a87b5011e) (w 0x5441de405980b2 0x1ec4280810880d7 0x15602a87b500b2 0x1543e486911679)) (q (w 0x1ef401d87cd011a 0x1562ec86748077 0x241a02cc5f5127d 0x6ec176406d8b9a) (w 0x16fc48d857b06be 0x1f60dd88b080df 0xab203fc3a50d09 0x9741e1408984aa)))))) (q (q (q (q (q (w 0xf441fc408b84ae 0x23e00b80d2811b 0x161a084c2bd13f1 0x15ea12ac683050a) (w 0x9ec15643e3834e 0x25823cec3bd0786 0x1d1c2bd47a58b92 0x90c2d747a98af2)) (q (w 0x1ec646c842e8f5b 0x7623dac3850cf5 0xccc17847bd836a 0x2dc18682de8f93) (w 0x1f3600b8140861b 0x21ca46cc01501a5 0xc244b447038e06 0x24160088a1691e7))) (q (q (w 0x3246dc03b11b5 0x124c21b400d814a 0x6d43ad44338866 0x1d6e0168af88927) (w 0x284a3a9c0870ea5 0xc5c51c49138946 0x25a60158a3c92ab 0x2c7a095c2d10255)) (q (w 0x1ec308496d805a 0x56c032460f8c1e 0x170c59546118076 0x261e1898b6892e7) (w 0xa64482c03b1209 0x267601f8228932b 0x44009800f0e85 0x164421649bd8076)))) (q (q (q (w 0x58c1cb49bf8a1a 0x284e1c9852693f3 0x285e01d800f1439 0x20b250ec0a50281) (w 0xc5c3f44a398b92 0x7243f54a3d8612 0x20b43d287ea94db 0x1ffc16287fc8f4b)) (q (w 0x19427f807294f3 0x114c2258137027e 0x6c41184acd8076 0x2b8e13683568363) (w 0x4a257ac4391149 0x105c405409f813e 0x2c7e075807095f3 0x102238c49108e1))) (q (q (w 0x18fa59ec03b043a 0x29a5afc5b7094e 0x5c45b04b67818e 0x2d225b0c5210a3a) (w 0x1adc35f86e70eba 0xf9420c4b49920e 0xaa41dd44198952 0x60c29444a986ee)) (q (w 0x26762c7899c96d3 0xd6a5c1c6011011 0xe644604b87826e 0x2da60c58b689723) (w 0x15b25c9c15f0339 0x287231ac56f0c6a 0x4c42944a1d8302 0x642278246972b))))) (q (q (q (q (w 0xec57b8674889f 0x3c009871695ef 0x9125cbc03b0022 0x2e662d985ad052a) (w 0xec00780130e9d 0x13c428083f49737 0x62c4f94b9d89da 0xec0098a9493e7)) (q (w 0x2e7e2238526952b 0x2e8601d887d0b5d 0x2b2a365c6cb0dbd 0x4c5494acb8076) (w 0xec4484a938076 0x21f601d887c9123 0x192447c03b111d 0xec01e40658076))) (q (q (w 0x10601d8040807b 0x234a451c03b1145 0xec4d348d38076 0x26d601d89b4934f) (w 0x4a2f4c03b0bd1 0xec00740138076 0x4601d8010801f 0x27c24e8c03b13a1)) (q (w 0xec50a49f18076 0x26ae01d89aa942b 0x297a4e2c03b1389 0xec5304a5f8076) (w 0x2601d800894c3 0x2c6258bc03b162d 0xec4464b198076 0x134601d84d0911b)))) (q (q (q (w 0x2a5201dc03b09fd 0x16b42d982950c16 0x182c306800e89ff 0x2e9611b83569747) (w 0xc4416381e10dd9 0x2dde12c8b7683c3 0x2c5a5bec25d16f9 0xcf41794ba78d1e)) (q (w 0xe1c032433d85da 0x50a5d5c3891753 0x15ba5d6c35b0306 0x8fc00846378c6e) (w 0x2ebe2db866a847f 0x297a5d8c5fd15d9 0x19dc33a8bb38bc6 0x2ede0e882ec976b))) (q (q (w 0x5fe2ba817f0ad5 0x1f4a5dcc3250fbd 0x22325ddc325062a 0xe1c4f74bbd8652) (w 0x2b440a88aa8977f 0xef443b88fb04ae 0x19212bc37516da 0x149c09b8aa98896)) (q (w 0x18bc1394b6d8a52 0x179c1394bc18c72 0x50c2288bc10572 0xae603d807900ca) (w 0x2b3a5e0c5330a41 0x18143014acf969e 0x183415886428c07 0x2f1628284ec9787)))))))) (q (q (q (q (q (q (q (w 0x8a41138267056d 0x2f1e0b0819c856f 0x1ada5e4c4531731 0x9ac15a4bcb8dce) (w 0x1dca5e6c6470c7e 0x19125d9c6751766 0x10c08e4bcf851e 0xdd41de4bd1865a)) (q (w 0x2f5622985ac97a7 0xc125ebc56309d1 0x1bf43ce4bd983ea 0x27444da8ac097b7) (w 0x29fc4d4852c9583 0x60405280f697bb 0x2f7e14b83b481ef 0x26d45c3cacb170d))) (q (q (w 0x27425f0c5af0bb6 0xbe25f1c0650896 0x2e4c2b64be583da 0x2f9e28084bd09da) (w 0x2fa609b816306b5 0x218a5f5c38900c9 0x6e25f6c8670dca 0x2fbe0e78273042e)) (q (w 0x19ea5f8c2bd1129 0x1b944234bf39756 0xccc06a4bf5908a 0x19d25fbc2ed05e6) (w 0x2e442934bf98d32 0x1945f7859497f7 0xd445fd8443026e 0x218a5f7ca7f06aa)))) (q (q (q (w 0x7ec0dc4bfd8d36 0x20ea600c64f17ff 0x275c4314c03880e 0x1fec4a4880e980b) (w 0x1e432783b4980f 0x1a725f7cbef00f6 0xbb2601c85f1806 0x30144334c09866a)) (q (w 0xcd45db4c05907e 0xad434a86449817 0x303e3008860981b 0x2182608caa710ad) (w 0xe646084c13954e 0x15ac4bc82b8982b 0xfd4213858f182a 0x149c22184510922))) (q (q (w 0xd5400c801507b2 0x29fc1a8867b026e 0x1fd215ccb9117de 0x15f44ab88090392) (w 0x30560a0852c97df 0x5400c83f900c2 0x305e15c80790726 0x211260cc4c31049)) (q (w 0x130c4234c1b8d36 0x48c0af80d6983b 0x1e642bc40d78242 0x109c2764c1f97da) (w 0x1840a08a7e9843 0xae400c801507ea 0x242c4184c2380f2 0x309e0ad8140984b))))) (q (q (q (q (w 0x242c614c4171059 0x309c2764c2b984a 0x109c03c801514fe 0xae615c8c171846) (w 0x14aa60ac0151829 0x305460bc18b0306 0x641fc839300c2 0xa6c14985ae982b)) (q (w 0x20945a987d49847 0x29243414b53905e 0x8f44bc81b8985b 0x218c2dc8866985f) (w 0x236c6174c318f32 0xe4c293818b0022 0x236e60a82b907b2 0xa5c60ac23d0371))) (q (q (w 0x1840a08bdc985f 0x1dc00c801507ea 0x13b46138bdc9867 0x236c00a8c33084e) (w 0x2da40088c2300ee 0xf644bc48db8572 0xae45b48011185e 0x11dc1fa42b991b6)) (q (w 0xfda46dc58b0c8a 0xe52210c42107a2 0x1912619c06100c6 0x11dc1fd4c3588ee) (w 0x105c43243fb884a 0x30e63cc866a986f 0x2fea61dc0a3184d 0x1dfc1fc4c3d8726)))) (q (q (q (w 0x1dfe2968013001e 0x30fe18d8309103d 0xfd2620c00f0035 0x149c23983d31842) (w 0x310e5ee81831876 0x12fe2128477097d 0x218a622c33305dd 0x158c3224c478c02)) (q (w 0x2b0c2934c498ac2 0xe644608c429897 0x4243f24c3d987a 0x29b43ff4c43901e) (w 0x26a41e9807494db 0x1a543228592989b 0x4fc6268bfa989f 0x2fee61e82b917ba))) (q (q (w 0x1f524a7c2bf129d 0x211a61ecc191282 0x3146422883313ae 0x1932629c5f71059) (w 0x28dc3fd4c559832 0x25da62bc8631042 0x149a62cc00f0936 0x16b2626c899189a)) (q (w 0xe4c3bf4c5b8536 0x1dfc48985268eff 0x1dfe1c98c1718b6 0x308260bcc3710d1) (w 0x149c2948ac31876 0x2a860098aa0986f 0x1dfc5b48b91186d 0x3a15cc2b917f6)))))) (q (q (q (q (q (w 0x162c309477f9406 0x8ec3e085ae9407 0x2e4415c8bfb16da 0x1f0656582f28573) (w 0x2f3a5fdc93b1095 0x230c4174bcf8536 0x26f4007897098b7 0x242c41449718022)) (q (w 0x317e19582f098bb 0x207c40681090fc5 0x318e0dc807298c3 0x352632c32905e1) (w 0x319e17982ed0656 0x212a634caa71089 0xd542974c6b8986 0x16cc228861298db))) (q (q (w 0x31be611823b0b5e 0x2fd2638c58f07e9 0xebc5b54bf59276 0xa4c147827296d7) (w 0x31d62c583f498e7 0x217a63bc5550949 0x26ca63cc5f70c02 0x215a63dc66d11fa)) (q (w 0x1e44d44c7d92ae 0x284c2938c3718ff 0x320e00781409903 0x20aa642c1c9101d) (w 0x18044c14c87873a 0x322e1ce88309913 0x102c2938c7f17cd 0x31fe50d857897cf)))) (q (q (q (w 0x13d616284f512f5 0x323621384250ad5 0x1a143408601190d 0x3204648c547191f) (w 0x319410a83049927 0x30ea10ac5990652 0x26b453c4c65830a 0x29e647f883e935b)) (q (w 0x28c64aca6300e1 0x325e2948c370c22 0x2a6264cca6d0af9 0x2a545cb8a93150e) (w 0x545cc4a87801e 0x28262968a091937 0xe4c03080630a4e 0x31942964c9d87f2))) (q (q (w 0x283438b4c9f8a4e 0x344064806514c6 0x91406380729943 0x2a1c4de4ca380ca) (w 0x328411f8ca3046a 0x28345cb4a878b5e 0x30dc2a38a870c1a 0x13b464f845107e6)) (q (w 0x324c2cc8427193a 0x32844858c98950f 0xf6464b85470aae 0x326648781b8972f) (w 0x28c0388c5d03a6 0xfcc2948c8d0c22 0x17c42d5862911aa 0x13b464f8a87172e))))) (q (q (q (q (w 0x16642138c9d07e6 0xe4c2d64a879926 0x32764ac8ad4972f 0x4c409d8c9500c9) (w 0x29c64a8c0c8263 0x4c429481890aae 0x325652b844b00ee 0x18c2398a091895)) (q (w 0x3286638858f00c2 0x29a543cc93150e 0x8fc2d74ca58312 0x32a61d08810994f) (w 0x58c1c782631741 0x2e5c1f984ed14be 0x2a1c02a867b0c52 0x32846498599084e))) (q (q (w 0x2e5e2ca8a879926 0x324e2ab85550021 0x25d2650c49d1351 0x105c4234cab9862) (w 0x32be63c8680995b 0x672658c4171039 0x32ce349857102f6 0x32aa65ac1d505d9)) (q (w 0x73c64c4cb7950e 0x28c2f885ab00e2 0x13b461b8c970c22 0x164c2138a1307e6) (w 0x14a42938b97150e 0x4ec0384b97996e 0x32e611a85ae9933 0x325c65dc0770c25)))) (q (q (q (w 0x149c22884ed186e 0x32f60e781b8992f 0x212c40788c50fc9 0x1840318a08918b) (w 0xb7a504c3f90726 0x445ae430f861e 0x20b25aec00f137a 0x25ee2fb881d12f6)) (q (w 0x2e5c3ca8a010ab9 0x21da500ca87196e 0x28e650687ff1472 0x19442e84ed01a2) (w 0x32fe1f9854714c6 0x151c27680c91471 0x184c65f878d10ba 0x2824500807900ee))) (q (q (w 0x2a1c2c98427172e 0x30dc1c94a01996e 0xa542d94a098a4e 0x8d46514a398b5a) (w 0x28e42258ca70b5e 0xe4c5ae84ed11e2 0x212a5cbcb5d1472 0x109c5cb4ca3995a)) (q (w 0x28242a385550b26 0x28265438cb71402 0x14a421384251605 0x280450485571896) (w 0x151c5438cae9403 0x2a1c5fc4a099902 0x30f44084b979402 0x326c0a04c3d941a))))))) (q (q (q (q (q (q (w 0xe4c03080630a5a 0x2e8264dca0907f2 0x112c032826311e2 0x151c2768c9f02c6) (w 0x19ec33a8c370ac6 0x28045048b971936 0x155c58185289413 0x109c21286750d32)) (q (w 0x2a1c5048a571586 0xb1440f4a019402 0x138c0aa84de9413 0x2c0e1cd8814950f) (w 0x9125cbcbcb0399 0x2e8602f813500e6 0x8c25e5c4071255 0x8c61a7834b0502))) (q (q (w 0x16bc4ca8c630c25 0x11442aa8526869f 0x326e19482ec98c7 0x2622656c39d1051) (w 0x8fc1a7498988a2 0x26c622889b0847f 0x15c265bc0cd09d9 0x4c40bd86290c56)) (q (w 0x1a0265fc5570a52 0x604295497b92f6 0x2940184cc18312 0x330e5c9856e814b) (w 0x33164828a170609 0xf0a663ca770d01 0x14142054cc982a2 0x33361ce88229997)))) (q (q (q (w 0x1ffa667cc891051 0x1ffa668c36706ea 0x334e336836711f6 0x205266ac5f71305) (w 0x35266bc7ef0ec6 0x336617982ed066e 0xbca3d2c7a50ffd 0x26c44b74cdb993e)) (q (w 0x1e461d496f9472 0x327c5ee89a919bb 0x1f9c3b187fc99bf 0x291c4104ce18256) (w 0x336a523c83110ce 0xf641c98c3312f2 0x33843d24cdb87f2 0x162c3d2c64f148e))) (q (q (w 0x336c50083f70b22 0x336e32a817e948f 0x13b4068840b084a 0x1e945008a470a06) (w 0x327a3d2ca010b22 0x13b43d28ce19586 0x1e965008a470a06 0x13b43d2858b19c1)) (q (w 0x1e965008a470a06 0x325c3c6879514c5 0x34403280c90f4a 0x291c1f9842709da) (w 0x109c52384ed19be 0x33862fb8958992f 0x338e43387fb1042 0x16443d28c971855))))) (q (q (q (q (w 0x1c45ae47a59402 0x13b264bc07300ea 0x339e32d8ce5993e 0x3014601c4171805) (w 0x339e5618ce6980b 0x1e965008a470f4a 0x339a3c8c07b0f21 0x280452387a50b16)) (q (w 0x3c666080f08f4b 0x1e94523c6550ce9 0x28e430947a59402 0x30540084a018b5a) (w 0x30540f88b5c982b 0x4f42ab852a9983 0x183c63b8cc099cf 0x165464b8b1d03a2))) (q (q (w 0x1ed421083fb12ee 0x33063d2839319ce 0x1c741ee848d1509 0x1adc02989070c9a) (w 0x15f429e84e3038e 0x1143a1893b0986 0x2c7427f8759004a 0x71e1a185190b36)) (q (w 0x1fbc4228a371029 0x123635486b487bb 0x28fc3df85d51382 0x315c4ab857918fe) (w 0x130c1ee8a87116e 0x30540ef81f71836 0x255c3a144ff8022 0x155427f8a858e7a)))) (q (q (q (w 0x71c67389770a4e 0x339c66083f70b1e 0x1ed44bb83f908b6 0xf643d282d10726) (w 0x25c20e3c3d912f2 0x13fe039807500e2 0x13fc4b8cb1d183d 0x1ed41c9897707b2)) (q (w 0x185460644ff8f4a 0x305260dc07900ee 0x19120fbc01103ee 0x4460a8a19051a) (w 0x30342518a12982b 0x306c34a8c1500f6 0x18c4bc87b5163a 0xf644bb83f90e82))) (q (q (w 0xe4c0e384ff0b1e 0x71e3d283fb07ee 0x9dc63c890f0539 0x183c63b8b5d047a) (w 0x1ed46738c97163a 0x25c43a0427792ee 0x71c2c5859104ee 0xfdc1fd842100c6)) (q (w 0x25dc3da83d907f2 0x71e3d282b90726 0x9de4318911107d 0xfe6179811705d9) (w 0x1941ab8237192d 0x164c1f984219596 0x243e06480d109ff 0x3134488c5471241)))))) (q (q (q (q (q (w 0xd5c11d82370e7a 0x3441f98acb00ca 0x8824b8c4ed0192 0x7c4158835705ce) (w 0x284e0e88011047a 0x38c3a483291989 0x1cd403987291386 0x295c2a385551426)) (q (w 0x2b0c2cc803d1896 0x324205890f12e2 0x1e943da82b909da 0x8ec5424729838e) (w 0x2b2c0328357046e 0x19ac4768a1a921f 0xb9c6278217060a 0x85e13b859906be))) (q (q (w 0x85c176821f189d 0x284c58e84a301e2 0x295c23b84ff03a2 0x151c1f9803d0b32) (w 0x1ca448784730a4e 0x102c27680d10192 0x71c1ec82b90f6a 0x11cc293878d0f4a)) (q (w 0x1ed415c83d9121e 0x13b406480d10f4a 0x194210bc729038e 0x2b0c4bb80f1042a) (w 0x85c21384e71996 0x3c615c81c70f4a 0x25e42cc87c90a2d 0x85c21384e701e2)))) (q (q (q (w 0x1082078c1c707b2 0x336a10ac3f30b16 0x1ed410a83f508ee 0x34415c8ccb0f4a) (w 0x3c428184ed0192 0x34410a4217838e 0xad446d42158192 0x1ec251858d0caa)) (q (w 0xfd40318a570aba 0x151c5618b1d195e 0xae427682151896 0x1e940e387b5042e) (w 0x854625878d01e2 0x1e9407887b50572 0x71c27680c9042e 0xd72078c0f10cb6))) (q (q (w 0xdd44ef41c78486 0x85e1d0881c842b 0x87e3fd8961101d 0x1fea210c21b0539) (w 0x252438d44ff990a 0x8dc0dc47298e62 0xc2e18584048f1b 0x19ea202c8f10b59)) (q (w 0xe8440d48db870e 0x11cc09b8064921f 0x331a4b8c5270a52 0x1cf24bcc5470aaa) (w 0x151c4e389771242 0x307a4efc7a5189a 0x25c411b8357070e 0x1b943ef4a1387b2))))) (q (q (q (q (w 0x7c421081f6950b 0x2fe42aa80110ca2 0x32ac307859506a6 0x284c4e38a570a5a) (w 0x19ec15c87a513be 0x2fbc60341f79956 0x8dc1ab83870843 0xf6462589710b1e)) (q (w 0x1e944ef80f10572 0xf64210460f83ee 0x16fc42b4a1381e2 0xa7260dc66b182b) (w 0x4dc1cb4c1f91e2 0x1e9430789c70a5a 0x284c638806301e2 0x31f413b4c4f83ee))) (q (q (w 0xd5c11e80110aaa 0xf64509858f189e 0x295c0fb89df0572 0x284e3d2860f138e) (w 0x15f40e486010fe9 0x2182627c6811706 0xf646274c579242 0x313e30780f10a8e)) (q (w 0x1c0a63ec1f10539 0x18043c585d7074a 0x96c34087038512 0x1a14577857d0af2) (w 0x31f4008847f88fe 0x29841a986290c72 0x163c638845b0cf6 0x295c5098665189e)))) (q (q (q (w 0x183c2a389c70a5a 0x277c3d282b907b2 0x420fbc1f70c2e 0x9b439489f11432) (w 0xae41ec83571132 0x14a409e852708a2 0x7dc3d28b6d0476 0x9b41a7460f81e2)) (q (w 0xd5c11d813d1132 0x114411d860f18e2 0x149c2948b6d08e6 0xd3e0fb87a50572) (w 0x14b4307c3530b65 0x284e4ad801a93bf 0x58c5098ca518b1 0xd7411d824100ca))) (w 0x277c29281c70a8e 0x1427 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741134342),(4,9445872513348911407301),(5,7584178267),(6,10403119255),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,8389492781),(15,1024045),(16,97310940299320),(17,4899495972),(18,106663500726279),(19,145140366901257),(23,106663500726409),(24,106663500767378),(25,106663836401810),(26,109414427410578),(28,145138219417609),(29,586854610503392973041473765539),(30,13423018121),(32,11275534473),(33,13423149193),(34,106663500726289),(41,1842014031989407760),(42,140754468872427),(43,62129655504975),(44,62129655603241),(45,8892402629997261094961),(46,103366442524780),(50,13691617436),(52,14942214005766452543494),(53,418868854232907805),(54,14315182367884989136912),(55,101167217483883),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,11073658953),(63,770079),(68,11216124833512066236456),(69,59927142178848),(70,116561924382917),(71,878300893853974677),(79,10404224894390134603803),(80,31),(82,106663500800151),(85,270246767524782099),(87,382836758209077267),(89,562984042040262701),(105,810733705035423890),(106,954848893111279762),(107,534854176828936405283429826696),(109,129207516225731),(111,140754468430005),(116,10256632915856673923090),(120,8707912661913830965429),(121,100065759912082),(122,122607761555607),(123,12215083159),(130,8389492795),(132,34088551882777),(149,131952670105653),(150,6308904991),(152,589330793994154389098380648603),(167,34088618950685),(183,7449755727),(188,5503180825),(191,9445746394416664510616),(202,1297054836638056472),(206,88521290514584),(207,123156108132508),(208,123156108132504),(209,123156108116120),(216,10994736877532027912235),(219,855787295844130979),(222,13221372011),(223,8560262142083779338376),(227,1058450378587398298),(235,98967523492005),(236,94569275629730),(237,98967590576290),(238,98967590600869),(240,3691323427),(246,23576488700422420563116048),(247,10846928735012546469922),(251,74962108733280220347932866),(252,100066833784994),(253,100067236446375),(254,100067236438178),(258,30789882716180),(261,12961514585457818947677277351336607750),(266,68727060914229),(267,131953610063935),(271,1135006073419169900),(280,737844302162181460226912567322),(287,4868362683606936435943423647924370),(293,1342104578082299938),(298,901167),(299,4611965272394167353350),(315,138554170212476),(319,1342104577746755623),(321,745531),(336,30789882634260),(339,563012083210625065),(342,11216124826914795126824),(346,97318457409704),(347,72544109294885952004866184),(348,1062977619862528191),(349,1080978823360118984),(359,118779101842672837326028818),(373,745494),(382,963140926683791400864667795462),(385,8191340759310620917906),(389,2029380566378843783193),(390,3136216738748392947737),(391,4464382312055480664084),(408,837759151493054619),(414,74961259975859206752632996),(415,6693457639697236299200673411006531),(423,74962108728770573406609602),(436,382838407678042141),(438,562984042241605677),(445,8389042221),(456,138551150198964),(457,14228742341),(469,14462598669197799194630),(470,30790016974879),(479,7583703087),(494,1053958873252429908),(497,7248076835),(506,112163609419970),(507,116561655931074),(508,977384485380456601),(509,128107333427397),(513,5503574089),(514,129758144315486),(517,118761551470745),(519,13423403202),(520,13826064583),(521,13826056386),(523,1024113),(524,62127574949958),(528,1135035761038786628),(529,72846562344929316084162736),(537,8560262141533687939208),(551,7637866384454172639403),(568,123159329726664),(575,579418507675979163129155780676),(580,1787979085415464966),(582,23576857585759350916513798),(585,102266259726501),(596,563012079989489709),(597,1513254010252525640),(598,1513271052884099148),(607,1049461872507076805),(608,9187383865151929393302),(616,136901614280841),(617,3468303160372977860614),(620,4611938249145994944537),(621,270246767524896803),(634,3959881783),(639,1135006073419169829),(649,1153058407294771353),(657,127961291594075644193300841144209903845382),(678,745551),(684,15034212570),(685,3505133592628055687188),(718,6107578441),(744,8389533741),(755,138554573168874),(756,1071985916682657962),(769,14352066847730554765318),(775,8707921659766699942043),(776,112161730027669),(785,30789480030244),(794,8892398120349648748704),(795,72846377827951732873371808),(823,14295400556),(824,68727060791356),(830,1139543212715417788),(845,876582),(846,876614),(847,1769950939722170374),(848,45084674809881),(849,1787965338231652358),(850,279253966913970198),(851,1805985234970443792),(852,47),(853,15089787958356128956422),(856,3252489),(857,959370086870974617),(858,193141617416390630498019442694),(859,1783467236833591312),(860,14794640053176776130566),(861,1823999633479925776),(862,122103647846613067556470802),(863,14351918195407746891782),(864,68725181480989),(865,14610172612439680614406),(866,119988027662287466500734994),(867,117570176023058208151322642),(868,663631),(869,2367765),(870,3252501),(873,3252503),(875,3219739),(881,210474893807931214330339803142),(882,7584178244),(883,3252517),(885,3186983),(886,30790016974886),(887,5503410231),(889,3186987),(890,3219755),(895,3219787),(896,3219805),(897,38882434172831762602729944134648692752),(898,3318091),(900,981891382267494490),(901,5503574038),(902,3219781),(903,3252549),(904,6174711828),(906,3187019),(907,873800593164091450),(908,3136216739298148646937),(909,873790697559441448),(913,77379554490082913569439896),(916,7158147440902082281540),(917,118477017988745566361878534),(920,873797294629208116),(922,900826588974825544),(926,1053948976305422442),(927,1116999371088609400),(928,123158322757778),(929,1135013769598091388),(930,1927004719782087703327771707179014),(931,210470662604424519479910858758),(932,873798394140835894),(933,5503361043),(934,901151),(935,76473302905768810835624082),(936,6107414559),(937,14462675240287337824262),(938,68725584134173),(939,901211),(940,954869784503271508),(941,14462675234789779685392),(942,10773384958046126833704),(943,131954080358574),(944,7248125993),(945,3959873577),(946,3691421721),(947,130857655943341),(948,1058466322244468931),(950,3959857193),(952,71032472549158379721228440),(953,139104395993276),(955,9187311813598091051032),(957,9298240007917838893258),(959,8670969634168966987923),(961,76171182144862936817508547),(962,1071986469458288813),(964,981884784526180375),(966,842268249215500451),(968,15034212527),(970,131957436186847),(972,131957099831405),(974,91882494631631095138156576),(976,7859195713916340969522),(978,8707912661913830965434),(980,32644133314793692962357254),(982,1071986469458370723),(984,7969930299079092404334),(986,139104060137653),(988,981897980142665818),(990,94569476980901),(992,918837140468826260),(994,745545),(996,815244452293714068),(998,878304192523108507),(1077,6174711881),(1078,100067638714425),(1079,819747499278802998),(1080,1071986469458452675),(1081,14462598659850004201478),(1082,193138595101796557928137883654),(1083,8389492789),(1084,8389533749),(1085,7382458423),(1086,139104127639708),(1087,1351788),(1088,7584178270),(1089,279798025736104219476255440902),(1090,1062978719374139562),(1091,1751936541212688390),(1092,1769956437951479824),(1093,696370),(1094,1067465274222354596),(1095,1071985916615409820),(1096,1139541013624758459),(1097,130305551278274),(1098,279253966913945641),(1099,279253966913945625),(1100,122060489056403),(1101,986391685037809818),(1102,2877989343313283702800),(1103,140754468577483),(1104,130306826412186),(1105,130305752391836),(1106,68726859587658),(1107,103366240927781),(1108,5704736823),(1109,62129789820970),(1110,1071985917487964323),(1111,6107602994),(1112,5704851492),(1113,247727119315271700),(1114,12483739742),(1115,671823),(1116,3252519),(1117,7382622281),(1118,925758),(1119,65288783480752204265234568),(1120,1826878),(1121,8389361723),(1122,9298113875236864622660),(1123,1139515171880214682),(1124,8389304349),(1125,10140227016895845920811819837317568344313110331398),(1126,647230),(1127,122608365781166),(1128,118761551667401),(1129,139104396091548),(1130,1826926),(1131,8389533756),(1132,810737553594581141),(1133,139104060137645),(1134,925734),(1135,139104932995308),(1136,925766),(1137,770127),(1138,8389533788),(1139,4464494909193460293657),(1140,8389533755),(1141,901193),(1142,770103),(1143,901175),(1144,1957982),(1145,32989040255012),(1146,2693476858882863341588),(1147,7248453705),(1148,3136216739298148761625),(1149,8389361717),(1150,8389484636),(1151,6308905033),(1152,5704704053),(1153,50583239565337),(1154,113261375971486),(1155,1747438439814627344),(1156,62129588314185),(1157,123157383282747),(1158,66524413337636),(1159,128655075131455),(1160,1826923),(1161,1058468521871622306),(1162,876599),(1163,99740438883837766401540138),(1164,14698496095),(1165,8389484604),(1166,8389484580),(1167,101167217803285),(1168,876638),(1169,213307940339721),(1170,1564766),(1171,7248453709),(1172,7181344845),(1173,4698071081),(1174,193132549993065123368197554182),(1175,14295400517),(1176,8389238857),(1177,1957958),(1178,139104396083425),(1179,139104395993197),(1180,7584178212),(1181,6174711876),(1182,50583239802953),(1183,62129789829161),(1184,51682549882905),(1185,6308929558),(1186,252230719546662932),(1187,508937546970218504),(1188,4563836969),(1189,270246767524913172),(1190,6308929609),(1191,34088820318234),(1192,7382425635),(1193,981897980142665823),(1194,29140413947945),(1195,8389484612),(1196,7382425641),(1197,925790),(1198,1941572),(1199,9445818463005818880094),(1200,7248191529),(1201,118761551200325),(1202,270367),(1203,1958087),(1204,23576488637372025779929104),(1205,68725651234869),(1206,2619644842743326457872),(1207,1080993668713373898),(1208,999919527021469868),(1209,7181082669),(1210,1613932),(1211,120410080764051),(1212,128657827520719),(1213,131953879072862),(1214,1957961),(1215,5503524886),(1216,193138595692191461224688517126),(1217,901179),(1218,1957950),(1219,3691397145),(1220,1062978719642771663),(1221,1564782),(1222,5704908873),(1223,129758144053359),(1224,68727060938832),(1225,544969643463712790),(1226,131405465313438),(1227,925769),(1228,62129655382057),(1229,8389353501),(1230,72845197051658138817970329),(1231,7583670308),(1232,270248416993779748),(1233,1582161660512826952449269436645382),(1234,7822248249101095469202),(1235,1139543212782231701),(1236,128656686538949),(1237,9445872513348911407290),(1238,102266796671027),(1239,851282596235452572),(1240,129758144454863),(1241,1053944575775555645),(1242,132507057873052),(1243,122608365813934),(1244,112712626946228),(1245,51682550095951),(1246,1135020367473262716),(1247,75263934242703072124502185),(1248,450591),(1249,6308831254),(1250,140754468716763),(1251,128657827389637),(1252,131957302050973),(1253,32989308706842),(1254,855785096552431639),(1255,119860995194963),(1256,1085498367852232860),(1257,116561655218260),(1258,1058450378654703779),(1259,7584178249),(1260,1053958868621434964),(1261,1058450378654703791),(1262,9445818464106941358256),(1263,8707921669113421209787),(1264,745542),(1265,562980743304069149),(1266,499930348655099951),(1267,1067481766225600674),(1268,1071986469458534605),(1269,562980743303954461),(1270,1958055),(1271,1058450378654703789),(1272,1071985916682657955),(1273,122608164495519),(1274,1067482319001313434),(1275,65289410679062857581273236),(1276,1135011022027194517),(1277,1564785),(1278,71939757236704607144108230),(1279,70125667467947571359850649),(1280,1080993668713267402),(1281,9187555037125228961966),(1282,7584178238),(1283,1135019818724262044),(1284,1116992771199557683),(1285,62129655603274),(1286,770107),(1287,46734143463449),(1288,122609439637699),(1289,39881627104113162140499253412939407547),(1290,8892402629444485013660),(1291,113261375897751),(1292,131403384914083),(1293,1053942376752324662),(1294,102265051635863),(1295,8560293671679284551816),(1296,279255616248537126),(1297,15034171487),(1298,98967321780281),(1299,5503410211),(1300,5704736821),(1301,50583239802957),(1302,16711942198),(1303,7181017129),(1304,5704826902),(1305,193141618043647490695136149510),(1306,62129789599785),(1307,7181099049),(1308,129758144315567),(1309,24483625881584896529629200),(1310,100066832883765),(1311,671751),(1312,6308716575),(1313,307042983687591149205452980240),(1314,1751946989861617670),(1315,139104932954345),(1316,16107962479),(1317,7181156399),(1318,1958111),(1319,900818887225417780),(1320,954855485616906293),(1321,1826875),(1322,79),(1323,14698496159),(1324,68724644552745),(1325,60480320806954),(1326,2693476862731758125081),(1327,139101912670389),(1328,1153060606049755323),(1329,1071986469458256035),(1330,59379332751396),(1331,14899961883),(1332,50583239565331),(1333,1139540451855302688),(1334,837768498012176421),(1335,30789077336081),(1336,46734747705364),(1337,851279295821291666),(1338,1769961388371099654),(1339,15705309295),(1340,1135017065582411858),(1341,34088551882790),(1342,927837191354384408),(1343,14698537114),(1344,1080992565509873716),(1345,131953475838004),(1346,1053925883272265752),(1347,46734747664413),(1348,6308831299),(1349,14942547288632491999256),(1350,16710549521),(1351,6308405267),(1352,10256813081834014621720),(1353,9150512897751291936888),(1354,7600842277073078861864),(1355,28110846098317549125206032),(1356,927840490963058740),(1357,14499546182396724600850),(1358,2324541980707811278856),(1359,131955623321684),(1360,123159128162462),(1361,8389091373),(1362,8388976681),(1363,876606),(1364,1058466322579816604),(1365,1053954476615459010),(1366,851211119455780884),(1367,98966449619093),(1368,5369307204),(1369,138554572243038),(1370,423388398255448090),(1371,6308929606),(1372,136905304703030),(1373,810733705035440277),(1374,959374484850303128),(1375,8191340774156578226328),(1376,8892402629445357707420),(1377,13624737989),(1378,118761551651016),(1379,7382310947),(1380,14499469642643938623494),(1381,112162871140533),(1382,586854611093760847591421329563),(1383,46734412161094),(1384,14462526603905435041798),(1385,30789882683409),(1386,927841590474686518),(1387,7583785007),(1388,7584202769),(1389,1747441190875791432),(1390,1067457028019355804),(1391,1342130966160039973),(1392,382838957232504857),(1393,855786745148817573),(1394,925713),(1395,8389533713),(1396,423388948615307290),(1397,382836758209249316),(1398,7382720591),(1399,13422329873),(1400,14497259589),(1401,9445818456959444754633),(1402,111608819728491),(1403,140754468823221),(1404,131953475952692),(1405,235231579674516340720154148880),(1406,5503361059),(1407,562980742968352793),(1408,8744810636617775857818),(1409,954863182198333499),(1410,104466155413658),(1411,9298014799895232479386),(1412,1067456478330593434),(1413,562980743304069161),(1414,9445818456959042003104),(1415,13826056389),(1416,72846340934460285912662152),(1417,120410080764061),(1418,103366643630143),(1419,140754468872379),(1420,918837140670292132),(1421,140754468577477),(1422,1062978718233223331),(1423,873787398823288983),(1424,75264524574546076341141640),(1425,45084876136473),(1426,954870333856481429),(1427,138554371817629),(1428,959370087072440473),(1429,7248191533),(1430,62129789821002),(1431,51682751209497),(1432,210470662272369615354256818182),(1433,1724175668055703945019708854632454),(1434,1139515171880214698),(1435,1582161660513195954890786157494278),(1436,745527),(1437,9187528011130492027040),(1438,101716705083529),(1439,851211119455666196),(1440,1071986469458370735),(1441,30789882757165),(1442,68726724976693),(1443,925775),(1444,1260139118661004613611700301475312683729420294),(1445,5704753181),(1446,46733405388829),(1447,5704917069),(1448,7583948862),(1449,614082339416861567248780140594),(1450,6494015113553259855929),(1451,122060489056415),(1452,12175256455500821782597),(1453,8389304397),(1454,9298239990322901139614),(1455,9445818464106940571729),(1456,698225990808482368784529850389),(1457,68726725124165),(1458,986391685037899923),(1459,959353042628690067),(1460,14698406047),(1461,579413671530262612657850040474),(1462,1058467972921122988),(1463,131404458803358),(1464,1058450378587496602),(1465,6375653399),(1466,1085497268340744399),(1467,34088618926117),(1468,61029204246567),(1469,68725584338964),(1470,59927544922157),(1471,68725584339004),(1472,71939794188741749480177819),(1473,128654940954676),(1474,1139513522209980564),(1475,8080592741425252483229),(1476,745534),(1477,193141618043588943899980333062),(1478,14899961931),(1479,12396716462477425541128),(1480,1827007),(1481,88521290481813),(1482,122060488827037),(1483,188182603630526434778720469008),(1484,8707921659766498492578),(1485,626469297404112141561766363294),(1486,1013427027838517396),(1487,122060489203907),(1488,66195846798365096429199515),(1489,1085498917607686291),(1490,855787295844180131),(1491,139104395993275),(1492,1139522868595875996),(1493,139101912670395),(1494,65893504672012992762839186),(1495,15905824828),(1496,7584047183),(1497,1153060609002840245),(1498,140754468872373),(1499,846777897163497635),(1500,1053925883809447993),(1501,100065759666233),(1502,8744675525879773077668),(1503,1139539911093215405),(1504,4612095892728226332698),(1505,72846488553457668425375913),(1506,123709353566356),(1507,103914654646424),(1508,71335294313373298058428578),(1509,4899397673),(1510,77380144857964063808143528),(1511,9445818463005819003055),(1512,534850550088384564190698979476),(1513,562984042040303648),(1514,1071986469458632899),(1515,1157548814259364036),(1516,7010591510958125162646),(1517,122105640121996824505810976),(1518,128657558904986),(1519,105015575634078),(1520,72846562340426815028764842),(1521,8892402629446632571036),(1522,1582191375910432450352649271918608),(1523,40047740014007966304162925887322890421),(1524,986391134141128853),(1525,1139522868595876012),(1526,1135039063197188164),(1527,1053941280126509124),(1528,279253966913970217),(1529,139104060276923),(1530,1080992567657201732),(1531,64080005230591513344573586),(1532,1139547061274640608),(1533,1135023662652162116),(1534,138554169589798),(1535,6715398562635203248291),(1536,9187262268512283164835),(1537,131957100445821),(1538,138554573144264),(1539,1135006073419169860),(1540,1121499673456353444),(1541,1121499673456353443),(1542,41875712501565594340427547722749673640),(1543,136355146301551),(1544,15705309246),(1545,136355146301502),(1546,128657893859437),(1547,138555110064248),(1548,116560715472954),(1549,128657893859388),(1550,131955623329875),(1551,7010555477762724118622),(1552,1049455824656179348),(1553,129758144225455),(1554,9298167921732807360636),(1555,837756402512601234),(1556,131953878605882),(1557,9298240000217968967848),(1558,16107962430),(1559,860290344910356643),(1560,138554573144173),(1561,138552223965370),(1562,77380144857966262630260912),(1563,70428120333326306072019102),(1564,131957099831356),(1565,102265185853589),(1566,954865387798986846),(1567,136351656124469),(1568,72543150109230114912059504),(1569,9297969744653746421815),(1570,846776247090618516),(1571,138554169589871),(1572,72846562344933715607232688),(1573,122060489162949),(1574,8634076146023091626146),(1576,1080992567658086484),(1577,131953878491194),(1578,116560715268146),(1579,136355146301534),(1580,8228234248008869593235),(1581,1116994970558857308),(1582,123157786034344),(1583,824258248618221716),(1584,9150404814658367062078),(1585,129207717552335),(1586,122608030015637),(1587,64080005239605309669081234),(1588,128657088217150),(1589,138552693194835),(1590,8191340768108928786603),(1591,72544257098546863165366445),(1592,8892380094404589273257),(1593,8707723493685574607012),(1594,9187564044324349452482),(1595,71939388288306286689861830),(1596,16108044399),(1597,128655343722588),(1598,71938096822548198619160739),(1600,8634125687269736620218),(1601,7600896323567142273179),(1603,128655343566911),(1604,876603),(1605,138550948364351),(1606,9445782428162425692357),(1607,15704997982),(1608,15705301178),(1609,1013432526403125411),(1610,2810231495170665257674246953964961888151527572),(1611,1135039060513144978),(1612,986394981894971547),(1613,846777347407683748),(1614,7600878309168632414249),(1615,120410080755861),(1616,131407344656581),(1617,138554572963924),(1619,8781713157804248031390),(1620,102266795712570),(1622,15033909311),(1623,16108044382),(1624,131953610170422),(1625,5111781310923557707075454026080408),(1626,846777897163530409),(1627,118761551274137),(1628,1071986469458272429),(1629,131957436039327),(1630,779216205366214819),(1631,4888645093211584370189178985005215),(1633,77379554490087311615918229),(1635,15705309278),(1636,418867754452779037),(1637,123709353795737),(1638,109963645616191),(1639,15033909355),(1640,102266662002749),(1641,102266662002780),(1642,925755),(1643,954863187835650107),(1644,75263454537274165730443410),(1646,113811936993429),(1647,1053962722549907605),(1648,7583752233),(1649,1135039059707887740),(1650,986407079945781434),(1651,1013430326239125663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464787 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1014627c52506b1 0x7dc3d282b90a8e 0x325462c4c7f869e 0x16ac03281630e52) (w 0x14941ae823b0482 0x277c2398bab13be 0x14940e3472987b2 0x10943944c85963a)) (q (w 0xd3c64280f10b32 0x31fc15c87a503ee 0xd4c47885b08e53 0x1ca463884730a5a) (w 0x7dc1a7854718fe 0x11cc50947298f4a 0xd3c3948c7f13be 0x7de0fb87a50572))) (q (q (w 0xf6407889490e61 0x2b0c4bb858d0e36 0x27540fb87a50b16 0x325a1a7c2b90f4a) (w 0x1e944ea8c4f12ee 0x2b0a1a7c34f0572 0x27bc5b6471b9406 0x1e9415c867b069e)) (q (w 0x13b40b18b06869f 0x14941c98ac3084e 0x277c15c87a501e2 0x7dc523834f0f4a) (w 0x1cc38d85ae884f 0x31d4228823f08a2 0x4f41a9826d08e6 0x2264293852916da)))) (q (q (q (w 0x7dc3d2834f084e 0x724459881a847f 0x1fd21a7c6810c02 0x23aa1a7c34f1242) (w 0x2a41a788011706 0xfdc327865b09da 0xd3e2a3858b0b1a 0x30142c88bef17d9)) (q (w 0x25c21a7c3d9069e 0x19ec1a78c4d174a 0x7dc3d280f10572 0x281c63a434f847e) (w 0xd3c4e3852d026e 0x8fc3d280f103ee 0x291c11f8547195e 0x164460040f183ee))) (q (q (w 0xd4c136807b1896 0x14a462689711352 0x8fc1a780f10a4e 0x4a078c1f70f4a) (w 0x7de52b89b11472 0x8cc14a8c3500c9 0xd3e476881a847f 0x307a1fbc6810c02)) (q (w 0x8fc1fb82b103ea 0x4dc15c85990562 0x3c41e981f70a5a 0x14962c78420884f) (w 0xf642aa8013084e 0xf4c52b81f70a8e 0x128c322442781e2 0x8cc1ab4495892a))))) (q (q (q (q (w 0x12fc158895e8e37 0x151c2cc89790026 0x3c41e98a5703ee 0x7dc1ec8525084e) (w 0x257a213c0f107a6 0x8fc1ab8acb08ee 0x16644bc80130562 0x4a11fc5470572)) (q (w 0xd5c119825f092a 0x8fc1f680651596 0x7dc09b82b9084e 0x3c41e9852d14ae) (w 0x109e0e1857c847f 0x211225fc31510dd 0x2484292c839129a 0x1a523d2c5470e53))) (q (q (w 0x19411980130aaa 0xfb41f8872890df 0xae41ab854710de 0x21be0fa829c8e53) (w 0x10841fb85550026 0x18a415c85470d2a 0x2ff2210c3d90c72 0x149414e81df12ae)) (q (w 0xfb41f889790026 0x1ca41a984211596 0x4dc2a382b907b2 0x207a15cc6390c52) (w 0xae411f44218742 0xf4c0fb8a570a5a 0x151c657423f81e2 0x3c41e981f70573)))) (q (q (q (w 0x220410b423f847e 0x1921a7c685069e 0x14b409b823f11b6 0x11fa292c0f107a6) (w 0x2e9c2ae447f8a8e 0x149422d83ed08fe 0x19940fb8a5707b2 0x185c07883d3047e)) (q (w 0x19ec1f88ba8847f 0x200c0e487ee88ff 0xfb411f85928e53 0x324211fc0f10a4a) (w 0x3c411f83d303ee 0x19b4236866a847f 0x18de31b856c8a4b 0x3c41e9823f0a4d))) (q (q (w 0x22ce2a383f6847f 0xf4c11f864f03ee 0x105c10b423f81e2 0x257e49f87fa9293) (w 0x212a4b8c5030c6d 0x25e641888211152 0x3c41e9823f0a4d 0x1fb43b1881281e3)) (q (w 0x12d463b423f9046 0x26c649d884487a7 0x20524f7c8fb1011 0x3362501c7ef03ce) (w 0x19b45fd4a079596 0x20ac48a88109427 0x2e961ba880c948f 0x2ea6009813d0a5d)))))) (q (q (q (q (q (w 0x218a5fec26d072d 0x30063df878b04ae 0x30163418b83154e 0xd641ad8293048d) (w 0x30165128c04983f 0x13a427880cf0a2d 0x276e61189da986b 0x298a5a0c60d1681)) (q (w 0x3c5494c4d8be2 0x15c4215856e989f 0x4dc22380648857 0x184a638c5290a4e) (w 0x6e422885af0532 0x313a63acb1d0486 0x4263bcc230316 0x20fa63fc3b1075e))) (q (q (w 0x316444c4c85880e 0x15ac2878cb298b3 0x31e43414c958d26 0x325664a852a994b) (w 0x1a1434085f7042d 0x14b42d4835a9957 0x107423184ac9967 0x79454e441b8836)) (q (w 0x1a0c116898e895b 0x1c9420d498f8692 0x4d4294441b8d56 0x330606884f0953b) (w 0xdac5a285b7131d 0xc60768030968b 0x291a076c5570a51 0x21ec40e4a479306)))) (q (q (q (w 0x260c3ff4cc5905a 0x33a64c1882499b7 0x1f3a675c0c909e1 0x149a676c323064a) (w 0x1a042a38af595ea 0x43c2754cef8c02 0x564078819d085e 0x2bcc31b862f02f6)) (q (w 0x33c629484bd0a02 0x5544448a5510e5 0x29641ba81c905ca 0x27bc35483a506f6) (w 0x1efc3c588090fea 0x33be6028a2519de 0xf1c13f843b0b49 0x15f42e086f50dfe))) (q (q (w 0x25842458cf38eb6 0x13fc1a183a312e6 0x311c407869b0d3a 0x218c64587fb1242) (w 0x14646028cef0f96 0xf1c38683ea980b 0x1a042c286830eb6 0x25840e48cf299df)) (q (w 0xa142458ad3073a 0xa840f74cf392e6 0x24a448386f10172 0x1fbc35f80690742) (w 0xac4b98cf30f3e 0x33ce14281770916 0x167c2d285c304fd 0xb3e16780030876))))) (q (q (q (q (w 0x1bd437f8a750c9a 0x28dc563839d1252 0x1e8c3f388030eb6 0xac512851919e6) (w 0x1804340869d0916 0x10ee34d8aa7050a 0x13a42788509155d 0x2714294862f01e2)) (q (w 0x166434085470876 0x67221dc601180a 0x2cfa679c17b02b2 0x2cfe278867b0152) (w 0x1d6c4b48a750e95 0x1a04341848b02ee 0x188c56385850b0e 0x72418e857d07c2))) (q (q (w 0x25941b983bc8e97 0x1ccc39c86bf0d76 0x82a67acb7d0bae 0x175c0268b430586) (w 0x82e18e86bf0e66 0x181c10583a519e9 0x258423586230e96 0x72418e857d07c2)) (q (w 0x3c459f884519eb 0x25840e4831d0b6e 0x1efc3c588090fea 0x185c60286650876) (w 0x2cfe5f384e88877 0xb3a5f3c47b01e1 0x322a167c6ff0dea 0xd161a183451236)))) (q (q (q (w 0xb3c028822f14b5 0x13cc3268345059f 0xd16245875b0dea 0x14641a28af50f95) (w 0x79434082d10a8e 0x18042c381e303ce 0x19321a2caa70d3a 0x1bd44c184f3059e)) (q (w 0x79c0f286010eb6 0xb3e553848b03c6 0x2a4195810d1515 0x1eac5c282ed0e0e) (w 0x260c0dd835f06fe 0x2143d38a6f0786 0x11c041804b0102 0xd1433282cf0092))) (q (q (w 0x161c34081e70d3a 0xc8c30082d10a32 0x11a40ab8afa8093 0x1a743548aa704b2) (w 0x24744ab88fd1236 0x13cc0d7864c8097 0x5dc03486f103de 0x2a9c48a848b0746)) (q (w 0xb3e30085870d3a 0x124340879f0ede 0x2d62024c43b0c02 0x1a3c5d94345890e) (w 0xfa429d89b086ff 0x1efc33f858515f6 0x211455288c9108a 0x21cc46488888e0f))))))) (q (q (q (q (q (q (w 0x26c646689578aa6 0x2a943c587bf0e0e 0x1c1e4228b5b0d52 0x2cfa52dc48b12ad) (w 0x1fd438388570a02 0x1d82383c8630a8e 0xdfc42b4a8b96fa 0x12421d85990e0e)) (q (w 0x2cfe4648b8a8e0f 0x18245528b5996b6 0x1e2c47186850d02 0x2e2e42288630f7e) (w 0x319c3dec2610f79 0x2cd44638137027e 0x1a141c28399121e 0x1fd45c58a0d1056))) (q (q (w 0xf644ae80f09717 0x301628084e89767 0x1c1c5c58bb310ae 0x1262cc843b0092) (w 0x2ca21dc37d0d81 0x112c23e40b3854a 0x1c1e34780548d83 0x15f4677867f04ad)) (q (w 0x1ca43d9831d14b2 0x1aa420a88030f02 0x1e8c18e8ad28f03 0x16140158a5a94b3) (w 0x2d6c354867f0b0e 0x2d6c354895694b7 0x2e2e5528a5b119a 0x319e016802b0b11)))) (q (q (q (w 0x1e066338b8b0f01 0x11ac1f085530415 0x2584311857d0c0e 0x212c27f831d0e96) (w 0x185c52c8781101e 0x3322105cc670b36 0xde42be8a130402 0x1ecc5528afb07d6)) (q (w 0x174c5b185788c47 0x15f410186228e97 0x1d6c386840907d6 0x1ecc33f85870b0a) (w 0xde4035866c8407 0x154c43988890c47 0xc8c46687b318ce 0x1aa455284150406))) (q (q (w 0x36c02242038e96 0xd7c4ea8359027e 0xe641ce83c30f56 0x1b02386c0850106) (w 0x8ec03247818bb6 0x26c652d89b09427 0x1d2c3548aa518ce 0x20c38683c096c7)) (q (w 0x2e2e191870d810a 0x15e2101cb630405 0xfa45fd8cf788da 0x2d3435a4bfb9096) (w 0x212c5fd8cf98aa6 0x2fee6338a8b0aa2 0x8ec0ec861105e5 0x2b2c1ab89d506b2))))) (q (q (q (q (w 0x161a67dc3991916 0x33fe0f28cfd8c12 0x33fc67d832317f5 0x82c3c08b8b0406) (w 0x12f42a380491766 0xde433642038b32 0x1eec5b188428417 0xf02101c20310ba)) (q (w 0x1bf443982ad02da 0x296c35d8889119a 0x1aa43a588c9003e 0x1dbc00f89b096c7) (w 0x1fbc354874b0f3e 0x1e02101c2030ff6 0x33e24d8c5db01e2 0x20a25c5ccff18ce))) (q (q (w 0x2e2a5fdc39d0f6a 0x24ea5c5cbfb119a 0x2e2c1f4857908da 0x19942cd8cf5100e) (w 0x1c1c2ec861718ce 0x2df45fd88069717 0x319c332859b19ea 0x176430b8b8b0ec2)) (q (w 0x2145354b8b8e0e 0x210c2ec8b8b0106 0x53a535c3230e0e 0x1afc44486f9055a) (w 0x53e341860910e6 0x80c3838a6b0fe5 0x33d440742038092 0x1a145ac8a6b99f6)))) (q (q (q (w 0x33fc633859b11c6 0x12f44d886171717 0x2a945358a8a97f7 0x26c42cd861717f6) (w 0x1d62545cc67097a 0x2c1411d813f110a 0x5144da806514c6 0xe641d288731112)) (q (w 0x1a0447186850be2 0x212c412874b154a 0x319c25e89b11516 0x284a545ca0d19fe) (w 0x2fee1ac8357026e 0x1c345454cf99596 0x1c3602485990406 0x1a145c58aa514d5))) (q (q (w 0x2c12535cc670b36 0x26d4032823b1702 0xe944398889028a 0x1a0434285f10732) (w 0x20943a58aa514aa 0x319c30b8a6b1096 0x1a02545ca0d19fe 0x1ecc10784c316f2)) (q (w 0x1c345458081010a 0x166425e89b10406 0x16c2386c3230092 0xa2e60686450516) (w 0x18c2ed844b0972 0x185c3408a6b0be2 0x16643dd88430d2a 0x1c3638682030092)))))) (q (q (q (q (q (w 0x182400f8b590d09 0x1e7c3b786810c0e 0x80c38687fb0fde 0x1dbe52f867a8e1b) (w 0x29ae5fd8bbf17d5 0x11f2545c76f0ffe 0x2a2c5bcc44b0972 0x166c30b8a0d19ea)) (q (w 0x1a141cc85d90cca 0x2de62ec8b789517 0x2a2e63387bb1515 0x2094342839914d5) (w 0x2a2e5bc8a8b141a 0x2a2a5bcc4810b09 0x2a2e38385d901e2 0x1fca54ac00f1529))) (q (q (w 0x166438687071516 0xd2101c2030092 0x67465384eb0186 0x5640bd80f119e2) (w 0x318c06d862f0c52 0x14042948af30c6e 0x2db453187408e1b 0x2a2e2a380db1132)) (q (w 0x2a2a5c0c23b0b5d 0x151c38686830be2 0x2a2e2cc80490406 0x33bc2be81c9100d) (w 0x2fec565885d0e96 0x105454583990cfe 0x80c2a3870d09aa 0x2a2e67f85990092)))) (q (q (q (w 0xf04565839917f5 0x2a2c041808514b2 0x309a545c3230092 0x36c67584f10262) (w 0x2141e04b8b8a52 0x151c5c54beb8106 0x309412b87fe984f 0x17c45f58c271216)) (q (w 0x32b41918c670d06 0x80c2a3870d1516 0x1fcc07885990092 0x12410185470e1a) (w 0x2ecc278470d8b32 0x1c342ee85290c22 0x1c3602482030a8e 0x112c25c83f308f9))) (q (q (w 0x80c3868a8b8bb6 0x1662386c5990092 0x20a2612c0f1180a 0xe6467c8c27941a) (w 0x5541724cef8d0a 0xde4403866d0392 0x21743a58aa51112 0x319c34283a510e6)) (q (w 0x1a04303860914b2 0x29663f98cef144a 0x2962677c0270421 0x80c545870d184a) (w 0x13b2612c5990092 0x14042ba8cf182be 0x33040688c2099eb 0x26d467a8a589843))))) (q (q (q (q (w 0x1c34612862f0c62 0x166402482031516 0x1941c38c5c8e1b 0x1dbc278868f02c6) (w 0x176402a80f10cf6 0x1241018a8b0e1a 0x4f454940498b32 0x11441218b4106b6)) (q (w 0x226406d85270e7e 0x6c41a542039596 0x1bdc4398171069a 0x182455286bb1112) (w 0x1f1c3c988cd0d06 0x14ec1b3839d0b36 0x80c4178c5b0a7a 0x6c643488490a8e))) (q (q (w 0x6c60d884b91361 0x33e4101855518ed 0xa2a101c4bd1362 0x112c25c88f10d2a) (w 0x80c4928cf900c6 0xa2e506882e8407 0x16643fc81b10406 0x301442d41b18092)) (q (w 0x12407885990362 0x80e479881e8363 0x95c1a6c3a3167d 0x15445ad8aa50973) (w 0x21a43e38793062e 0x1c363fc8849101a 0x1e4c5ad88e30971 0x2a9442488690f8e)))) (q (q (q (w 0x23c64068869062e 0x12438680490ff2 0x3c4602470d8362 0x182c63685b091e7) (w 0xec41d78c4f08a2 0x27c45ea873e94b3 0x18345ab8c4e9517 0x296444c8a8b0c16)) (q (w 0x16c412f8c0c94b3 0x114430584b3092a 0x58c27844958d2a 0x4f44f98b05072e) (w 0x1e4424a855d0316 0x80c41788f314b2 0x21a40788ba50eda 0x1fe440681c90e1a))) (q (q (w 0x6c62cc80490362 0x8ba101c5bf0b41 0x21cc37a8203158e 0x15442a98c130746) (w 0x21a455287c70f26 0x18044c188610c02 0x2584406420390c2 0x315c10187f8892b)) (q (w 0x6c602481b10407 0x1240d8870710b5 0x6c45d3885a8b63 0x322443041b18092) (w 0x16c40d8870d905e 0x151c5b641b18092 0x1db65658cb28b63 0x1fe42d8813711e2)))))))) (q (q (q (q (q (q (q (w 0x16c461084948b63 0x16642ee89b50bb6 0x1240d885b70ff2 0x20ba101c0490406) (w 0x21a40d885b7020a 0x1c32101c0490406 0x17643178049162e 0x19da024c2030362)) (q (w 0x75413941b194be 0xc6c5b142038476 0x9402287430eb2 0xacc10144958e62) (w 0x12ec3c042038702 0x1e061018b6c8b63 0x6ec0e788b10e69 0x107a478c27316ca))) (q (q (w 0x4220fc03908ce 0x27b40dc48f39682 0x12544f6c1cf14c6 0x185c11d88851132) (w 0x1e045b6854703fe 0x1923c0c5470092 0x112c2d94885970e 0x1845f14a8b910a)) (q (w 0x2dd45a08ba89527 0x19fc4754b4188a6 0x174c54b8623170f 0x2f5643b831b11f6) (w 0x1cc439a80450e86 0x4f4124820311e6 0x14a4631889916da 0x151c5a0858f0a32)))) (q (q (q (w 0x22643a048f389aa 0x8ec4f685471682 0x1e04479854716da 0x112c58e47818092) (w 0x30360b0857091e7 0x304e41f88f71095 0x1e04610c5dd16d9 0x21ac42547818a8e)) (q (w 0x130c401486b907e 0x175c05b841e984b 0x15e439b86ad09ca 0x132426386a3148a) (w 0xf9c45884df0386 0x1e5c41f884b101e 0xcc5aa8b62883f 0xbc3ac8025008a))) (q (q (w 0x2e8c65c403383fe 0x318c09d800f098f 0x8e44f644c98a52 0xacc30b84c90066) (w 0xce0ea854701b6 0x1cde0e7823904e5 0x12560ff8391092a 0x1252181c0710605)) (q (w 0x151c06d82b30c2e 0x4ec2638c82892b 0x151c24a852918c6 0x1e04024803300be) (w 0x260c62687428067 0xcc41880db0992 0x32f2019c7810a8e 0x20a443d881903e6))))) (q (q (q (q (w 0x125611c8a630be2 0x4ec5d18cb90efd 0x17c24a83030a52 0x151c019804901b6) (w 0x30ec5ce40338f02 0x18c29480db197e 0xf5c4b389d08277 0xe4439b43d788a6)) (q (w 0x36c159805f0606 0xc0c05184f08607 0x1242c78529186a 0x1e04019813b01e2) (w 0x183465340338a8e 0x15e412d89568277 0x1d2c35485510afa 0x9439a804507ce))) (q (q (w 0x645e443038eb2 0x125654386ba8723 0x17540e686e30dd2 0xf9c0d288f71162) (w 0x1eec3c387410e96 0x42263c8371086 0x2e5409dcb750276 0x149c09a8aa88dc7)) (q (w 0x1b8c18141358a52 0x16c40328a9d0a8e 0xc0e1c880f10a8e 0xafc1bd8a5b1689) (w 0x4d442187bb098e 0x163c0ff83031052 0xcc1c885470092 0x184427841358f02)))) (q (q (q (w 0xc0e29485270896 0x19423681451485 0x166c30b85b110d6 0x20fc458825b0f96) (w 0x4d4609885d1096 0x151c024858f0606 0x14a2019c03301e2 0x210a09ac57102b2)) (q (w 0x151c09a883711ee 0x131e56184f08607 0x14a4293877f82b6 0x151c024858f0606) (w 0x26d4318862f0b6e 0xc1c5b140338066 0xf9c27280a905ea 0x1efc3c58839108a))) (q (q (w 0x22645fb42f591fa 0x17c2a3838103aa 0xf9c16d84e48607 0x20e442288091162) (w 0x2a9a16dc8fd0cda 0x202440187a314b6 0x1c8401c8b8e89cb 0x239c44486af8d5e)) (q (w 0x20e442283e70a7a 0x16fc2e986670f7e 0x135c3d98a968f03 0x55c16a84690c9a) (w 0x1e04335857b0af2 0x146418182db09ca 0xc0e13b824903fe 0x1d6c435ca75150d)))))) (q (q (q (q (q (w 0x259e14281a715f6 0x2b7c0e682cb0691 0x1aa445886f30dce 0x20ac48386b714b6) (w 0x16fc33387bf1072 0x20e2165c53d16b6 0xb2c47b87af0096 0x21143d9804a8597)) (q (w 0x7fc63d82cb0de7 0x296e12489ed85a2 0x139416d878110ed 0x9240ff861714b6) (w 0x2bec43583aa89cb 0x21ae14281a70916 0x24a434d869d154e 0x212c41888b107ce))) (q (q (w 0x1e5c3e58863107e 0x185c124830309ca 0x22c40dd82f48607 0x23f4336883906be) (w 0x694638873c85eb 0x96c35b86e7039a 0x1efc41c88b111ee 0x6965ad85471132)) (q (w 0x16fc47b87af0095 0xbd429e81a5039b 0x1eec02541a585a2 0x69437942f590ae) (w 0x23dc1bd8780834b 0xb6c0e688391012 0x69637981a5039b 0xf9c49485c312cd)))) (q (q (q (w 0x1a6c34e8aa71162 0x218c41f884b1826 0x185c0d287970f96 0xcc024858f03fe) (w 0x23dc12d89ec834b 0xb6e37988391162 0x246c47e82590595 0x1bcc0ff82db123a)) (q (w 0x185c37981cd05a2 0x170c43541cd83fe 0x2a9c45883e71252 0x20c4609869b0d3a) (w 0x1f2c431883f1096 0xc0c0d281cd0f2e 0x69601980490b1e 0x23340a781750ab5))) (q (q (w 0x1e2c48787df0e96 0x2e342d1414f8f7e 0xc1c116814f0b7e 0x2c6413980a9019e) (w 0xe040ea8c9b0f82 0x18c124854703fe 0x135428c8bd482eb 0x20e440487bf0492)) (q (w 0x151c3008af4839b 0xacc0ba81cc8597 0x53a0bac2cb0c2e 0x8841838329003e) (w 0x13c405480cf007a 0x2f5216dc1ff03a2 0xdec181c7bf09aa 0xac40f882db1012))))) (q (q (q (q (w 0x1cf403284430022 0x149c6388137027a 0x20e40ba85291132 0x151c30b85190596) (w 0xc1c194814e82eb 0x101c2c481df0442 0x332c01e84f10152 0x53e17a883903fe)) (q (w 0xb6e12481d50596 0xbd641c83031011 0x8b42d0867f154d 0x246c0dd835f04e6) (w 0xb6c17a85bf123a 0x185c28c82490566 0x1cf2139c58f1766 0x185c0a781d1173e))) (q (q (w 0x53e67585470b1e 0x321c5dc89b30775 0x20ac551814f053e 0x19416584f1019e) (w 0x2a8c17a414f9982 0x1eaa17ac58f1056 0x12c55385a1068e 0xbd42df891b0c02)) (q (w 0x14640ba8273029e 0x732025cbb30b1e 0x53e30b82db0596 0x53c2f684750a4d) (w 0x163c5d9804b0c66 0xe0465a404b8a8e 0xcc0258048829f 0x9342bd404b834a)))) (q (q (q (w 0x7bc1d3827f0b86 0x1bfc45c8917035a 0x10040bb86c30dea 0x2a9c142848b0eb6) (w 0x311c0bac69b0d3a 0x1e5c3e58863107e 0x163c0ff85190096 0x1cfa019c0330092)) (q (w 0x16c403286e3153a 0x6962ee82028097 0x4f42b8817d1609 0x298c09d86290c56) (w 0x2d0444c885b0e7e 0x4d44da413b96da 0x4ec09ac62f0c62 0x4ee019854710b6))) (q (q (w 0x298c0e6c5f11305 0x20bc06d84c90e7e 0xcc09d885b0a8e 0xe44078804a8407) (w 0x4ec42d85470406 0x151c42d81350066 0x6945b6404b8066 0x12c1658860826b)) (q (w 0x33e2019c03310d2 0x1a142f883991526 0xcc02481a50d02 0x4ee25d89b08097) (w 0x80e2c78a0d1045 0x9ce02580330092 0x20943bc87ab16b1 0x1a143048a0d0597))))))) (q (q (q (q (q (q (w 0xb6e12488e30d02 0x319c2ea8a330595 0xf9c3a588f715de 0xb2c50688248597) (w 0x238c34086850c12 0x4ec16d8065028a 0x12c01980490b1e 0x17545ac42cb84e6)) (q (w 0x1eec421868511ee 0x238c16586a918ce 0x1a12139c03304e6 0xcc02582731916) (w 0x1df41bd8b588097 0x9ce41988010f5e 0x2d62165c2d909c5 0x22c447b8aef04b6))) (q (q (w 0x5445ed42db87ce 0xe9454b82f580d2 0xdd418d830391f6 0x1ecc401839186f6) (w 0x1a141398c6705b6 0x14643a586a911c6 0x9ce2c781ff0c2e 0x1ccc39c8a450929)) (q (w 0x70c20f846d0bae 0x203c1f388b10396 0x1f2c41f884b1826 0x7fc30b82730f2e) (w 0x8c2139c59b0b1e 0x5540a582e30386 0x1a141d58a330dea 0xdac3a5896b1546)))) (q (q (q (w 0x12c139414b857e 0x2cfa025c0330092 0x1e4c34086850c12 0x2d6c2bc825b0f8e) (w 0x20f447183e71162 0x12c42488690b1e 0x3c2025c0330092 0x1941aa8cc10eda)) (q (w 0x30d2118ccf9110a 0x8c42ed813b01e2 0xc0a139c58f034a 0x1f5c18f82db86ea) (w 0x1a1430484e90a0a 0x185c28c88e30d02 0x1ebc3be84d503fe 0x2ecc1bd8801107e))) (q (q (w 0x163c400883f0e96 0x12c0198273106e 0x12410180490b1e 0x69411842038066) (w 0x2b0c58989b48463 0xd7c3ce427381e2 0x40407f8bfb003e 0x5cc034841b0dfa)) (q (w 0x1e8c3e884071386 0x406633839903fe 0x2a5c0a28b8100c9 0xd7c335866d0b6e) (w 0x4ec26a851917f6 0x101c20e42e38732 0xb8a181c0870102 0x1d2c181810106f6))))) (q (q (q (q (w 0x17c409d861711c6 0x141434086850512 0x4062c7827309d2 0x2a2407e82a10d45) (w 0x13e420d809d0d86 0x101c4e1831f074a 0x182427485050fca 0x185c340868511c6)) (q (w 0x40440787cb0f2e 0x4ec118858f04e6 0x80c02580330092 0x163c1398c34813b) (w 0xf5a07ec04b0092 0x1cc4080c4531626 0x3645b3806485c7 0x25dc4e18b050896))) (q (q (w 0xb8e1cc82e3027e 0xb8a1aac1731385 0x319c471874b0722 0xa2426a86170a32) (w 0x1a141cc87bb13e2 0x7fc13986810be2 0x12c01980490b1e 0xb8e04e80fd0406)) (q (w 0x31640c48b67072d 0x226458283590f22 0xe644f88743027e 0x40434086850be2) (w 0x12c01982e31766 0x312204ec09d01fa 0x1945c580fd8566 0x13a427880d1136a)))) (q (q (q (w 0xb8e50687fe8203 0x1a0434282890722 0x2ecc080874b11c6 0x185c28c8c670606) (w 0x1a042f884d503fe 0x12c0248c8b0276 0x27401986850406 0x20a40a588068203)) (q (w 0x30d464588e318ce 0x4043dd86851766 0x166c01980490b1e 0x19204ec09d0096) (w 0x16dc0a28a5901fa 0x24c447d88770a7e 0x1cb443484d50a32 0x13a421083a50d72))) (q (q (w 0x1a0434285f10c12 0x203447187c70f26 0x4ec01982730462 0x163c04e883d0096) (w 0x274019828b0092 0x3f62db88768097 0x12e04e804b10b5 0x1e7204ec9211071)) (q (w 0x27bc1ba810182a2 0xca437e88891706 0xc140348873060e 0x77c1cc81731036) (w 0x16243428a89113a 0x7c18186a90d3a 0x364014874b0b0a 0x27447184071386)))))) (q (q (q (q (q (w 0x133c326413b83fe 0x12c09d82768297 0x185c024858f0066 0x12e34789c48067) (w 0x1cdc4788b650eb1 0x2db41c382b30476 0x253a09dc5d91682 0x80e2948173824e)) (q (w 0x80c33f84f30b09 0x1dbc40082bf0c9a 0x176441185270896 0x201a101c5470276) (w 0x4ec33f8829129e 0x17643b78529024e 0x4ee2a385270896 0x163c09d88eb0405))) (q (q (w 0xe1c61d413b8e0e 0x112c31486110262 0x19ec06d867509e2 0x176407885290a4e) (w 0xeea098c5470276 0x12209dc3610636 0x2a4a098c0330262 0x17c41cc8a6b177e)) (q (w 0x309a101c6810d0a 0x4c401982030e0e 0x1bfc13f89168263 0xf9c57742038dea) (w 0x9ce0ba87b30463 0x2e9c41b8b871821 0xcc024858f0262 0x1cf463e801084ef)))) (q (q (q (w 0xd4463884431242 0x19ec1c38bab06a6 0x4f431786290c72 0x9dc2948527138a) (w 0xcc02481311132 0xcc025883684ef 0x215a025c0490b1e 0x4c401989c50d1e)) (q (w 0x319c13989208517 0xf0a139c5190c02 0xc140418085060e 0x248452381df02ea) (w 0x2da41af8c670d36 0x56c61d867b143a 0x32044e284f10c5e 0xa2c30082730a52))) (q (q (w 0xcc0ff85190096 0x4c413b80490b1e 0x21cc56485788097 0x238c1d283a30e06) (w 0x81416186850d02 0x202418d87a10542 0x2743dd892118ce 0xd7c5d580a908b6)) (q (w 0x3c43da867b09e2 0x1e9458b8ba70c5e 0x151c332858f0c2e 0x1240258547191e) (w 0xca024c1310066 0x1c34024885b174e 0x352019c1310092 0x130c40a4049802a))))) (q (q (q (q (w 0x5745ee84f08097 0x15433a88d3134e 0xa4c1ac409d8cee 0x18c460688d28263) (w 0x9ce11d835a82eb 0x9de0ec81b51515 0x102a145c5db11e5 0x2ecc602436b8a12)) (q (w 0xeae4d386748723 0xbca1ebc4b70ad5 0x7441218bf717d2 0x100644c80db192e) (w 0x6ec1ac813717ed 0x30c4652857b0732 0x218a200c8990802 0x30c463c8c390b3e))) (q (q (w 0x12dc64a84390896 0x10041af8acb0706 0x100601985950b26 0x10764338cd51061) (w 0x2a8c4c1860712ad 0x1aa43e1882d141a 0x319c20e84170e96 0x100620080331946)) (q (w 0x2f4a20fc31b0fa1 0x1f0c4058b3f0636 0x105c3a586a9003e 0xe8c3ad449598ce) (w 0x1a0c34084090d3e 0x17dc4708afd0586 0x125443387cb101e 0x295463384c30c9a)))) (q (q (q (w 0x164c651842b031e 0x10040198693182e 0x219c00f8b588803 0x1a142fb86090f86) (w 0x328c6338a550d02 0x100601984010a8e 0x5fa24acc8d1809 0x13b427480d1084a)) (q (w 0xb6a264c5011996 0x18243a58257003e 0x202c18d86810c0e 0x2acc20b87c30f1e) (w 0x132426a81ff0a32 0x165420084950a8e 0xcc3498c170b26 0x100620b885885b7))) (q (q (w 0xcc16d849590ba 0x132612181b885b7 0x193414281af166d 0x1cbc2a144e58d06) (w 0x1922d1c0530ab7 0xb642be45b1996a 0x18ce0ea80648c5f 0x1a0231cc2cf1241)) (q (w 0x1f0c3c7885f059e 0x32c43e42cf98f2 0x1b02371c67b188a 0x297c33986f3896e) (w 0x66c4fb470395ee 0x1c3628783330196 0x21f407887030cf5 0x19ec2db805c8e07))))))))) (q (q (q (q (q (q (q (q (w 0x110c223841280bb 0x21fc64f87c88827 0x10bc209847d0b6e 0x12dc1c2803f0a1e) (w 0x17452f8be714be 0x155c5cd405d8666 0x2db414982430aaa 0x1dbc02f8a6b110a)) (q (w 0x16a40dc441380c2 0x3140ad874f0a56 0xe3417682f30432 0x151c06d80610ede) (w 0x21fc1c68c9b187a 0x1843b785b70826 0x164c16d805d0e06 0x2c0202ec0330b2a))) (q (q (w 0x291c5fb8015027e 0x27242bd81bb1936 0x86663c867b0b6e 0x321c2a38b8d1659) (w 0x8641c28683191e 0x7fc02e8c79059e 0xe4416d80330b2a 0x215a02ec0330b26)) (q (w 0x19dc1c28219999e 0xcc02e869915ee 0x27d4442405d85b6 0x260c4174391826e) (w 0x111e43d881e8827 0xe741b082bf131d 0x29d4395813a8e07 0xafc575864d0386)))) (q (q (q (w 0x211c416831b073a 0x4ee3e1878f1016 0x1c42395c87d0cf5 0x33442383e90b46) (w 0x146409b81650152 0x1cc60cd81450f86 0x28341a5854714cd 0x20b41ce8361057e)) (q (w 0x15ec2bc81cb0e62 0x202c395867b0b6e 0x23bc40847318cca 0x2ecc3d847339306) (w 0x187c25387378bee 0x165401f87398bee 0x1d3e01985930a1e 0x1cc433d876d8b6e))) (q (q (w 0x1cc602e82db0066 0x202c09d83611059 0x1df61d089928277 0x1cc43c0c6990ced) (w 0x20b2398c2db0066 0x1e4e3798bab0e06 0x66c4168a530add 0x1e4c339887d1122)) (q (w 0x13c409d47978a1e 0x19d443e889102c6 0x202c5d987970d32 0x17416d80330b26) (w 0x22744c9413b8e62 0x204452a84090742 0x88419689830ffe 0x2b6446e88e103be))))) (q (q (q (q (w 0x1e5e2fb826904da 0x260c3ff877d1021 0x49408e832d01b2 0x1e5c1c7819b02c6) (w 0x3c43798bab0bee 0x165401f805d05b6 0x164c287813b0e62 0x1db609d876d0066)) (q (w 0x1e5e2fb89831051 0x1e9634c867505b5 0x1e5a3d8c0330eda 0x4ec3b687b11122) (w 0xb6a09dc2db0e62 0x2eac209476d8cf6 0x1e5e2fb80f10de6 0x20bc092832d088d))) (q (q (w 0x21f4448819b02c6 0x17dc01f850f0f2e 0x104e2fb8412824b 0x1a6420988910ce9) (w 0x4ec4328731024a 0xb6c01985950b26 0x4ee0f98220824b 0x7fc092874f059d)) (q (w 0x1db42db80330b2a 0x111e01982db0f02 0x260c25b8bab1055 0xb6c3a785b90e6e) (w 0x4941678c79007e 0x143c223859503fe 0x13a2223c0330b26 0x111c3d247318a12)))) (q (q (q (w 0x18e442b47378066 0x161c30f802b010e 0xb3c63c87370b6e 0x111c2ca81ff024a) (w 0x12bc500402b8066 0x220421c8918824b 0xe646524447965a 0x21842fb84468e6f)) (q (w 0x1db611d8b648e9f 0x13923c0c7931015 0x2d4c3a68a55057a 0x2b6466d89831832) (w 0x2eac3c085f711ba 0x3014633867b06be 0x49436044e597f2 0xac07884e50896))) (q (q (w 0x16540ff82db00ba 0x1f7a092c0330b26 0x18e442244e58c72 0x202c22388088c73) (w 0x256c3a28ca48d83 0x2ac31c88e707c2 0x2374272831f09b6 0x31e456c8c6711c2)) (q (w 0x1b0433d835f059e 0x215a272cc79180a 0x139442c8c79088e 0x7fc2c980f1024a) (w 0x17416d80330b2a 0x120451d41258056 0x23841f48253088f 0x15ec2bc86210c3e)))))) (q (q (q (q (q (w 0x3014214873889cb 0x105427288030a02 0x202c54188070f46 0x14c2ad8a688853) (w 0x72c42383e90e8e 0x2ecc2bd8579180a 0x199428c87c30f1e 0x72c231844689cb)) (q (w 0x15e456c861f11c2 0x1394223c5f70af6 0x21f40a28429082a 0xb6c02e81250b6e) (w 0x2162272c0330b26 0x10a422384e50066 0x4942db887d028a 0x164c20a82db00ba))) (q (q (w 0x2abc5ee44298066 0xc541cf898089cb 0x221c35f81ef0586 0x12ac1e3871f0dd6) (w 0x23740e182790902 0x188430f8c6711c2 0x11c027857b0af2 0x16dc0ff82cf088e)) (q (w 0x4942148c790d82 0x164c02e8595082a 0x2eac20941258066 0x164c07886f30cf6) (w 0xb6c092803310ca 0x240c10285a2859f 0x15e41f48319016e 0x1f1c33285191092)))) (q (q (q (w 0x21f40a285b70fc6 0x20bc1cc81c68827 0x1cfc2a389830d0e 0x2abc06383ef0a52) (w 0x104c28084ed180a 0xb6c2c982cf10fa 0x17dc02e880d0056 0xae092803310ca)) (q (w 0x19da02eca29105d 0xac42d42cf9122 0xcc432874f024a 0x327c278402b824a) (w 0x297c23d84750067 0x49633b8675070a 0xbca16dc0b10e8d 0x32c622441390fe))) (q (q (w 0x7de22981f68853 0x30dc2948c3b09e1 0x156e0378856888f 0x18e64198a291001) (w 0x200a360ca511005 0x26d45ba46eb90ee 0x1ce60bd8c3a8de7 0x1bbe60e86ef1039)) (q (w 0x48a39fc9ad0c99 0xe523a2c17d030e 0x15b21cac88f04c6 0x1b7c0ca47478336) (w 0x208c4eb882a8e9f 0x75464d4781905a 0x1e5e2348cf68f27 0x9b43d2c15d00c9))))) (q (q (q (q (w 0x1f064e4867a8f63 0x1fda3e4c8970fbd 0xb6a435c81d0ec6 0x1d8c41042db8172) (w 0x211244ec8310ff6 0x180441c48e78c02 0x1fd4495881a91e3 0x23c64788601080e)) (q (w 0x1fb441c8a371025 0x23c448cc8eb0fdb 0x1ce427648f18c9e 0x1ce6294850312e2) (w 0xac2c6858b11e1 0x24c61f38bee91e3 0x255e41288e71305 0x259e3f98bcb1031))) (q (q (w 0x193c2c588370b1a 0x130c66b496b8056 0x1f603e82ec92e3 0x1f43f7892b1029) (w 0xc2c3ec4981880e 0x1fbc40a8a031006 0x15ba185c58d1116 0x14444c083950336)) (q (w 0x1d8c3e94981866e 0x1a843e74763941e 0x17c44c087630fd2 0x101c66b897111d6) (w 0x162c327823f0d22 0xac2c688f112d6 0x23c65e588228f9f 0x193c3e788110fd6)))) (q (q (q (w 0x1f3e015858b0b1a 0x2ac428884a70ad5 0xf9c32789ad0616 0x18e42c686c10d22) (w 0x14ec25c430b8b16 0x2a9418b84df14aa 0x1de441187ff07ce 0x1eac3f588251832)) (q (w 0x25ac2c687cf0616 0x259a185c02b0b16 0xc2c39c858d0c9e 0xc2c39c88370056) (w 0x25e2185c02b0b16 0x18e6185802b0c9e 0xc2c31c873910b9 0x105c377430b8056))) (q (q (w 0xc2c614864f0c73 0x193c01547398056 0x1f3e47588228ef3 0xc2c015864f19c5) (w 0x17dc475883f0b22 0x1ce418588670056 0x259e0088c408e73 0x13a24b5c50309d1)) (q (w 0xc2c01585970a0e 0x9bc32e888c92e3 0x25c407883f30bde 0x1ce418585970056) (w 0xac32d84e88cbb 0x196e01585911896 0x31e44b8c8eb106d 0x196c39c497992d6))))))) (q (q (q (q (q (q (w 0x265c41f465b8cba 0x1e465d465d90ce 0x263e2fb88669303 0x15e442383e71075) (w 0x111c5618a569363 0x1ce4015840112d6 0x1006185865d0616 0x2cec294817b088d)) (q (w 0x16446158c05084a 0xc2c32d87390802 0x1a2c5da430b8056 0x20b432786ee8803) (w 0x1fcc6708818884b 0x1a34212864f088f 0xac185840115ee 0x1662dc8058884b))) (q (q (w 0x331232dc5b9127d 0xf5c52f473998f2 0x111c346850d0cee 0x165c21287790e72) (w 0xf5e015830b0802 0x1bba212c68d1389 0x33543e744478802 0x111c41645978bee)) (q (w 0x1de4015830b0802 0xf5c2c88596888f 0x31741ebc02b088e 0x165c4458846888f) (w 0x111c2c8858d135a 0x111e3bc83d70056 0x15c4228842b0575 0x17ac0ae81610a56)))) (q (q (q (w 0x5d413889b9071e 0x111c34686770cea 0x5d6015830b07ae 0x20b21ebc5b91011) (w 0x21f466f442b90d6 0x14a4274815b01e2 0x5d44d5866109da 0x3520bac02b0616)) (q (w 0x2d7a06ac0a302b6 0x23ac55885790be2 0x30cc3d8430b87ce 0xbc606a82ef05e2) (w 0x14a440c81271395 0x20a442e83670c9e 0x165e18c8256888f 0x19861628313112d))) (q (q (w 0x1bbe3ec8b03102a 0x1dac3cd839d04ad 0x165a39cc36711f2 0x1f4c3d38775073a) (w 0x1ff22cbc7390612 0x14444d685971152 0x14a22cbc6910cc6 0x198c288859705e2)) (q (w 0xe6c33042f18d22 0x144417886ee8737 0x111c0ba86910cc6 0x193c40842f18c9e) (w 0x30644118b230b2f 0x143428882f10faa 0x111c34881750cc6 0xcdc19c86c085e3))))) (q (q (q (q (w 0x193c41286ef104a 0x204c3b187e88cc3 0x222c4d682c5066a 0x198428685110d83) (w 0x15aa39cc44705e2 0x1b043b1c691097a 0x1b0419b873e8d83 0xbc439c86610986)) (q (w 0x14343b14661888e 0x1f5459188230d83 0x26b458587ea8e73 0x1ce419b83390ffe) (w 0xc1c3308c191022 0xbc6327844705e2 0x10da31cc64f0c72 0x143401f84c10ad2))) (q (q (w 0x149c294839301ee 0xbc431c8c2881ef 0x1b04185883e85e3 0x111c0ba841d0d22) (w 0x6820bac2f11096 0x16ca0d0c16502fa 0x1f42178ca390926 0x198a1c9c3090626)) (q (w 0xc2412b441d8672 0x1f4c3b5879b088f 0x144419b86628927 0x18e6288841c8983) (w 0x19860ba868b1389 0x10d239cc8e713a5 0x260c41644998932 0x20a41ce8c2c8e7f)))) (q (q (q (w 0x5d421286610ed7 0xe8c304868682eb 0x19862fc8872884b 0x1de604180850785) (w 0xd12227c07b089d 0x4dc5d0434588ba 0x47e5e8811e88bb 0x2b3201dc2430075)) (q (w 0x4c5ae47b18b52 0x1fa60428ad08f9f 0x232a1c8c39100c9 0x3945f2486b891e) (w 0x2f02072c2fb01ce 0x17345954897898a 0x239e05c84e09197 0x1760ba805d1091))) (q (q (w 0x23e628784bd13fd 0x26b24d9c58d0c81 0x26e61688c550c9e 0x1f4a4e2c0110eb1) (w 0x4439a49d78632 0x1724f6c00f0026 0x4c4e2405d94a6 0x30a441849c5801e)) (q (w 0x26ce15889b293df 0xcea4fac50d1619 0x208a19dc6630c9e 0x1744dc49f7929a) (w 0x10762c6841c80bb 0x20624dcc32d17b1 0x5d42a389ff91da 0xa340fe4a038c9e)))))) (q (q (q (q (q (w 0x216a146c22b044e 0x294c0ba4a039406 0x28a620b8820941f 0x12f433184d1037d) (w 0x162c268c6910a1a 0x27de4188c2913ee 0x1fac41183fd137d 0x23ac23d847911c2)) (q (w 0x16dc2fb8a5f127e 0x1a3433a882d0cee 0x15542a389f70802 0x283c3ff8175104a) (w 0x26fe658882082eb 0x27de42589011041 0x27c2223c3a1088d 0x1a04507c3990be2))) (q (q (w 0x111c5164a398d0a 0x27da3c3c7870f76 0x1e1e40387870c9e 0x1e1c4fbc68b162d) (w 0xfaa3c3c6531406 0x114c5d44a3b8812 0x30b43278216948f 0x30b41d08a2c94a3)) (q (w 0x4dc1ae47878f0e 0x294e2048584945b 0x307a52ccb05048d 0x296e5658065026e) (w 0x7543da85df0721 0x9bc6378bbe8723 0xbb21c8c39103b2 0xe1457b83910cb2)))) (q (q (q (w 0x299e229896e8723 0x36c52b8a110ab9 0x114c53385ef08f6 0x228645085ee9423) (w 0x28044f9844b1595 0x22845b689890aba 0x7545088c97027e 0xd5a533c6531406)) (q (w 0x1ef4137826d18de 0x194c5018a6703b2 0x14bc4c48a0094cf 0x284464b813f1142) (w 0x262656583810896 0xd641208b690769 0xbcc19b80d506b6 0xe44533898905da))) (q (q (w 0x194c50187870c9e 0x336463782768723 0x302c1ad813710fa 0x90c00a8385166a) (w 0xd7c3358ce29313 0x14ac09e8b6f13aa 0x16dc23a88ad0f2a 0x74c3278277110a)) (q (w 0xe444c4824303a2 0x9de3298a030f0e 0xe0c447879516d9 0x194c5018c090702) (w 0xa5c14c85e88f2b 0x6e43ca864f03f6 0x1e1c1c8824304ee 0x2d9213bc6531406))))) (q (q (q (q (w 0xe463de81d904da 0x112c05380f50a5d 0xb9e09f8acb05ce 0xed4379806119f1) (w 0x194c5018a570026 0x1bce229878704ee 0x1e56306824117c1 0x1e5432786f30e81)) (q (w 0x194c501878704ee 0x30407580a68de7 0x29c07a889881d7 0x27cc5b640f5827e) (w 0x4fc07580f505d2 0x176c22589de81eb 0x316407a8c091632 0x193c19a81a50de6))) (q (q (w 0x280c3c382770f2a 0x112c4bb40f58ca6 0xb9c44d47419632 0x31641c880eb0e82) (w 0x1e5407a86f3027e 0x9dc3298a030c9e 0xa2c56540eb8f0e 0x182c008813d06b6)) (q (w 0x3d6121879517c2 0x280c3c3827701d6 0x257c43340eb8ca6 0xa2e16486a284ef) (w 0xb2642b89151031 0x19d2075c0eb0c9e 0x9c41cb42cf859e 0xe4618486a485cf)))) (q (q (q (w 0x2eaa1ebc3d71015 0x1f9a352c67b08fa 0xa32379c3090622 0x16fc40441db83b6) (w 0x20fc1f38c06851b 0xa4415a47419096 0xd6a148c6490c7e 0x7d411441318262)) (q (w 0x1efc35a47878562 0x2be440746b58f16 0x339c288819c915b 0x11e444f85710ad6) (w 0x19dc33a83891756 0x1e4523419d8d1a 0x71c038495f80ee 0x71e4af813d1132))) (q (q (w 0x325a076c13d01d9 0x9b463a495f81b6 0x257c008803b13b6 0x22642938c6316da) (w 0x257e20b87e08077 0xea186c2bd0619 0x3ac0ce8529027a 0x3ac0ce865d1806)) (q (w 0x197634682ce8077 0xec4c4c5471955 0x1740ba403b8c9e 0x3ac329803b00bb) (w 0x5d63b28a988077 0x1c8a4efcad514fa 0xe0e56583830976 0x8cc391cc7100e5)))))))) (q (q (q (q (q (q (w 0x14a2119c899047a 0x191a11ec57119e6 0x65c5834a03851e 0x2264079c0f3031a) (w 0x1dd412b87fc832f 0x3aa3bac8210f4e 0xb9c1ab4a1181da 0x299e25a823c948f)) (q (w 0x18e43278a1113be 0x3ac01d86910b1a 0x1cd41c1807c9423 0x7540e88c710eb2) (w 0xcd45ab8899134a 0x1a442c686391422 0x2ff203ec0eb0076 0xd741ab8225026e))) (q (q (w 0x1dc03d8295132a 0x194173871a8707 0x2774294871b826e 0xac42c683831366) (w 0x163431c803d174e 0xec03e80eb0d22 0x9bc5b685ec8e6b 0x2f7c4d989dd044a)) (q (w 0x193c5d3873516de 0x1a442c68639007a 0x1f4158807701d6 0x226439145ed8076) (w 0x8a411581f103aa 0x1f415885ed066a 0x1a442c68639007a 0x271203ec0eb0076)))) (q (q (q (w 0x2c9a0f8c9ed129a 0x1c6c583835d0482 0x16341c189b313ba 0xe0e5d386910562) (w 0x310c59784930fa1 0x1bac42544938eea 0x8a42db83070926 0xe645b78bdf1366)) (q (w 0x7c4158803d0706 0x1f42a385550aae 0x1a44327858d0c72 0xe0e01d80eb174e) (w 0x8a42b082990c8d 0xac41c183350cc6 0x151c2aa855703e2 0x163431c803d00fa))) (q (q (w 0x1f601d80eb0d22 0x26d414cca370e79 0x2a54009801115aa 0x12d4294813d026e) (w 0x18521c1cbcd0c82 0x2a52249c079038e 0x12d42b54561993a 0xe0c2f884930ac2)) (q (w 0x9a41ab45ed9132 0x17b4134c2b504be 0x17b65ab83b4856b 0x1a44288864f056a) (w 0xad603e803b01d6 0x17c42498a670ac1 0x17b444c82690706 0x3ac34882b50c9e))))) (q (q (q (q (w 0x7c215ac07d0076 0x7c62a385550aae 0x3ac28881990c6d 0x226415a813d01e6) (w 0x3ac5d381f10c9e 0x103c1e940f38076 0x279c45180190022 0x4c14c8ad4856b)) (q (w 0x14442b54299952a 0xad41ab423d847a 0x19146108b2705ce 0xad607581f10d22) (w 0x12d44f6898d1389 0xad607582b5094e 0xad21c1c5bf121d 0x2e9c03e80f304d2))) (q (q (w 0x1ce2079c0eb0076 0x158430587ed1262 0x17c4249864f0e82 0x2e9c03e81f101e6) (w 0xed2079c0eb0076 0x193c07982b581da 0x9bc50340f381d6 0x124e348823c87a7)) (q (w 0x33e41d08aa70e79 0x3c009801115aa 0x12ec25a80ed076a 0x3cc32781f10926) (w 0x1ca079c0eb0076 0x7e20f8c9f10ed2 0x190414e82e7036e 0x14a409b8065055e)))) (q (q (q (w 0x193c5d386910466 0x6de07584930976 0xabe43b8b830d05 0xb9e3fe8a3d0ee9) (w 0x129e2db8c21055d 0x6dc1cc828f0c82 0x3ac5d386910e82 0x6de079807d0076)) (q (w 0x7e400c84570a4d 0x193c03d8233053a 0x18ec25d83fb03e2 0xec07588990926) (w 0x3cc03d841100fa 0x129c5e741f1836e 0x12e440441f98732 0x1bcc5f588cd0f16))) (q (q (w 0xabc2ea85bf0ba6 0x18c417385af0e72 0xebc149874103f2 0x1a440db81f10732) (w 0x1f401d80eb174e 0x28b44da41b781e6 0x7e65938a4683e3 0x7c612081f10b5d)) (q (w 0xec0f8864f07ed 0x2e440db854701e6 0x193c48c41b7836e 0xec0db85f10c1a) (w 0x33620dbc0f300fa 0xd5c09b813f0f7a 0x7c41fb423386b2 0x2b2c25d84930a8e)))))) (q (q (q (q (w 0xf4a0f8c0eb0466 0x2b2c4428b6500be 0x14aa14ec9dd0c82 0xabe565835108ea) (w 0x15ac2b8851119e5 0x2f3c45982af0262 0x1a4432781f10f2a 0x3ac07981b700fa)) (q (w 0x22c439c42af8076 0x221463981bb0fda 0xabc25d86311596 0xa3c149829d0f2a) (w 0x6dc32780f303e2 0x3ac01d869100fa 0x12ec459823c80fb 0xa5414d83571596))) (q (q (w 0x6dc327807d0c1a 0xec075869101e6 0xee075865300ba 0x1f60eb8a2d17f9) (w 0x5fa079c557038d 0x19dc1c48bab096e 0xa620dbc50d0d1a 0x15542ab8011001e)) (q (w 0x1a340ce82cf0a26 0x3dc64981fc838f 0xfc31c8339056e 0x27f207bc0eb0b22) (w 0x155464b840d130a 0x1f40dc41d78962 0x22640eb89d50486 0x329407987cf0aaa)))) (q (q (q (w 0x3dc0fd8ce31292 0x193c01d80eb038e 0x155c09e819681ef 0xe846214197836e) (w 0x75e5e3856c838f 0x75c1ac8cf30ad9 0x65c3e785550962 0x3dc0db864f0a1a)) (q (w 0xd3a07bc0eb0076 0x67416781978a8e 0x67632780eb0d1a 0xce40df8569117d) (w 0x14342c8803f0c72 0x1f450c89f083af 0xd5c44c80db00e6 0x32ac2a38ca50482))) (w 0x6740eb8ce31292 0x1ec327803b01d6 0x3ec0f700ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979736741134342),(4,9445872513348911407301),(5,7584178267),(6,10403119255),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,8389492781),(15,1024045),(16,97310940299320),(17,4899495972),(18,106663500726279),(19,145140366901257),(21,16644907227),(23,106663500726409),(24,873798943896707223),(25,986405429940093114),(26,109414427410578),(28,145138219417609),(29,136903896236232),(30,13423018121),(32,11275534473),(33,13423149193),(34,106663500726289),(36,954852741670437013),(37,116560447037494),(41,1842014031989407760),(42,140754468872427),(43,62129655504975),(44,7584178217),(45,8892402629997261094961),(46,9187491979034266910840),(50,13691617436),(52,14942214005766452543494),(53,418868854232907805),(54,14315182367884989136912),(55,101167217483883),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,616566683193925026522187858073),(63,770079),(68,11216124833512066236456),(69,59927142178848),(70,116561924382917),(71,878300893853974677),(78,1153060609002791125),(79,10404224894390134603803),(80,31),(82,106663500800151),(85,270246767524782099),(87,382836758209077267),(89,562984042040238121),(105,810733705035423890),(106,116558635663509),(107,534854176828936405283429826696),(111,140754468430005),(114,23576488731956965481529360),(116,10256632915856673923090),(117,136904231837908),(118,123709756498079),(120,129758010237125),(121,8670983144968923078815),(122,8892389109849510027427),(126,15905824821),(128,752701397239825061232456826909),(130,8389492795),(132,34088551882777),(143,65289373781066162262687892),(146,1153060607526346933),(149,131952670105653),(150,6308904991),(152,103366643802266),(154,72846451601415577615638697),(157,55617340003330373889319048),(165,409619),(167,842274297536159913),(183,7449755727),(185,85216312385589),(186,7600869301969377222681),(188,5503180825),(191,9445746394416664510616),(202,1297054836638056472),(203,131957100634294),(207,123156108132508),(208,67706893401418442776707220),(209,123156108116120),(210,8892389092256921264297),(216,140754468569269),(219,9335174021312796909720),(222,13221372011),(223,8560262142083779338376),(227,1135006072345428023),(230,1957947),(235,616562149242436581751178641561),(236,94569275629730),(237,574459795531544305827776315528),(238,98967590600869),(240,3691323427),(246,23576488700422420563116048),(247,10846928735012546469922),(251,129758144454851),(252,76171071446359355294122154),(253,100067236446375),(254,100067236438178),(257,7971259353385835700213404416704551),(258,30789882716180),(261,8389361693),(266,68727060914229),(267,131953610063935),(268,15705309370),(271,1135006073419169900),(280,109956867629073),(281,616560336075018552395773157544),(287,900822192270671944),(293,1342104578082299938),(298,901167),(299,4611965272394167353350),(308,855786745417285800),(313,1058449279075852442),(315,9298239969427482067052),(319,1342104577746755623),(321,745531),(325,14647012062340783030278),(326,1053941277240696884),(328,77380144848956864553386152),(336,30789882634260),(339,563012083210625065),(342,11216124826914795126824),(346,8302021226503603667118),(348,16108044511),(349,1080978823360118984),(356,15705309366),(357,3136315825087020687397),(359,140754468823227),(365,25692219556204164505796614),(369,102266661748788),(373,745494),(376,1062978718233215141),(378,1248968329119399527176746130041626525287186438),(382,963140926683791400864667795462),(385,598033),(389,1153054011327946825),(390,382838957366747161),(391,4464382312055480664084),(408,837759151493054619),(413,77380439978838847424626840),(414,74961259975859206752632996),(415,6693457639697236299200673411006531),(418,1486240109874995269),(422,309510702373046263302682968070),(423,131957100298334),(426,51681945968671),(436,382838407678042141),(437,117111478722713),(438,562984042241605677),(445,8389042221),(447,139104395993269),(449,1053942376752324671),(456,34088551882774),(457,98966247514167),(458,9298230999066229555356),(461,3959873561),(469,1153060609002545301),(470,30790016974879),(479,7583703087),(489,5050906838968482759243235243294866),(491,1080992565509857332),(494,1053958873252429908),(497,7248076835),(506,112163609419970),(508,977384485380456601),(512,139104932995253),(513,5503574089),(514,129758144315486),(517,118761551470745),(519,13423403202),(521,103366240927852),(523,1024113),(524,62127574949958),(525,2271823016320594566124354790293510),(526,9445854494552153727129),(527,810731503931039768),(528,136351656640575),(529,72846562344929316084162736),(530,770095),(531,4563836963),(532,846776247090651289),(533,1080966177365491824),(537,8560262141533687939208),(541,68725181423645),(547,562980193547976710),(551,932356736383549611),(558,8080547696631610581147),(568,123159329726664),(575,76473265913203121821540508),(580,1787979085415464966),(582,23576857585759350916513798),(586,16913400032),(588,70125667467950870230540424),(596,563012079989489709),(597,1513254010252525640),(598,283757566004371464),(604,2535511673839994957455331164291078),(607,100066833408057),(608,9445854489604955480217),(611,117111613096084),(612,1058448727910678691),(616,75264524646613016563490997),(617,3468303160372977860614),(620,4611938249145994944537),(621,270246767524896803),(626,8634062623128440471701),(634,3959881783),(639,1135006073419169829),(649,1153058407294771353),(657,127961291594075644193300841144209903845382),(658,8389238844),(678,745551),(684,15034212570),(685,1053965470456520829),(715,136901680382006),(718,6107578441),(721,37480131907816965250711568),(728,7527118359970660556956),(744,8389533741),(755,138554573168874),(756,1071985916682657962),(758,8191340762061346357422),(769,14352066847730554765318),(775,8707921659766699942043),(776,112161730027669),(785,68723637944349),(791,37386952531989),(793,918833841128644764),(794,8892398120349648748704),(795,8892380105951139266720),(796,9445854489604955381913),(813,62129789820969),(814,1139547610694820027),(816,118478899786319166898831366),(823,14295400556),(824,68727060791356),(830,1139543212715417788),(845,876582),(846,876614),(847,1769950939722170374),(848,45084674809881),(849,1787965338231652358),(850,9335115465171859439803),(851,1805985234970443792),(852,47),(853,15089787958356128956422),(855,118478862735219878479069208),(856,3252489),(857,959370086870974617),(858,579387977797812130688010534940),(859,1783467236833591312),(860,14794640053176776130566),(861,1823999633479925776),(862,122103647846613067556470802),(863,14351918195407746891782),(864,1121528813467713737),(865,14610172612439680614406),(866,119988027662287466500734994),(867,117570176023058208151322642),(868,663631),(869,2367765),(870,3252501),(873,3252503),(875,3219739),(881,9335110950575706284185),(882,7584178244),(883,3252517),(886,30790016974886),(887,954863186761908283),(889,98967321255991),(890,3219755),(895,3219787),(896,3219805),(897,129758143143989),(898,3318091),(899,139104396075233),(900,981891382267494490),(901,5503574038),(902,8301940156211544694937),(903,3252549),(904,6174711828),(906,3187019),(907,873800593164091450),(908,3136216739298148646937),(916,954862088324022309),(917,139103993036956),(920,117111478845593),(921,12483739758),(923,16108044479),(926,1053948976305422442),(927,131953878499438),(929,1135013769598091388),(930,7969853728537095381128),(931,8302034751047790207129),(932,873798394140835894),(933,1024077),(934,901151),(935,1765429197884588056),(936,6107414559),(937,14462675240287337824262),(938,68725584134173),(939,901211),(940,954869784503271508),(941,14462675234789779685392),(942,10773384958046126833704),(943,131954080358574),(944,7248125993),(945,9187564039927511056585),(946,3691421721),(947,130857655943341),(949,16107962554),(950,8670956106328527184019),(951,139104060276917),(952,71032472549158379721228440),(953,139104395993276),(955,9187311813598091051032),(956,4026990609),(957,9298240007917838893258),(958,66524144902166),(959,959378334483194011),(960,1080992566852665402),(961,76171182144862936817508547),(962,1071986469458288813),(963,72846340749794557503545480),(964,981884784526180375),(966,842268249215500451),(968,15034212527),(969,846777347407716521),(971,761933),(972,131957099831405),(974,91882494631631095138156576),(976,7859195713916340969522),(978,112162871017627),(980,32644133314793692962357254),(982,1071986469458370723),(984,71637525768281353465749659),(986,139104060137653),(988,981897980142665818),(990,11476992165),(992,1139542662825083037),(994,745545),(996,70727768735069863544283186),(998,878304192523108507),(999,1135039061318549662),(1012,1765445142078300166),(1077,1237820680773418651890663344286078020924604422),(1078,100067638714425),(1079,71938096854073946102120617),(1080,1071986469458452675),(1081,14462598659850004201478),(1082,193138595101796557928137883654),(1083,8389492789),(1084,8389533749),(1085,7382458423),(1086,139104127639708),(1087,1351788),(1088,7584178270),(1089,279798025736104219476255440902),(1091,1751936541212688390),(1092,1769956437951479824),(1093,696370),(1094,1067465274222354596),(1095,1071985916615409820),(1096,1139541013624758459),(1097,130305551278274),(1098,279253966913945641),(1099,562999986905235482),(1100,122060489056403),(1101,986391685037809818),(1102,1135009372893937788),(1103,140754468577483),(1104,9298240007367009075354),(1105,130305752391836),(1106,68726859587658),(1107,103366240927781),(1108,5704736823),(1109,62129789820970),(1110,138554572701748),(1111,6107602994),(1112,5704851492),(1113,15705301174),(1114,12483739742),(1115,671823),(1116,3252519),(1117,7382622281),(1118,925758),(1119,65288783480752204265234568),(1120,1826878),(1121,8389361723),(1122,9298113875236864622660),(1123,1139515171880214682),(1124,8389304349),(1125,7583735853),(1126,647230),(1127,122608365781166),(1128,118761551667401),(1129,139104396091548),(1130,1826926),(1131,8389533756),(1132,810737553594581141),(1133,139104060137645),(1134,925734),(1135,139104932995308),(1136,925766),(1137,770127),(1138,8389533788),(1139,414377900465627165),(1140,8389533755),(1141,901193),(1142,770103),(1143,901175),(1144,900822183948247081),(1145,8707921669113622519971),(1146,2693476858882863341588),(1147,7248453705),(1148,72846340934452039373889689),(1149,8389361717),(1150,8389484636),(1151,6308905033),(1152,5704704053),(1153,50583239565337),(1154,113261375971486),(1155,1747438439814627344),(1156,62129588314185),(1157,123157383282747),(1158,66524413337636),(1159,128655075131455),(1160,1826923),(1161,1058468521871622306),(1162,876599),(1163,99740438883837766401540138),(1165,8389484604),(1166,8389484580),(1167,101167217803285),(1168,876638),(1169,213307940339721),(1170,1564766),(1171,7248453709),(1172,7181344845),(1173,4698071081),(1174,193132549993065123368197554182),(1175,14295400517),(1177,1957958),(1178,139104396083425),(1179,139104395993197),(1180,7584178212),(1181,6174711876),(1182,50583239802953),(1183,62129789829161),(1184,51682549882905),(1185,6308929558),(1186,252230719546662932),(1187,508937546970218504),(1188,131953610170431),(1189,270246767524913172),(1190,6308929609),(1191,34088820318234),(1192,7382425635),(1193,981897980142665823),(1194,29140413947945),(1195,128657089052756),(1196,7382425641),(1197,925790),(1198,1941572),(1199,131951596904472),(1200,7248191529),(1201,118761551200325),(1202,270367),(1203,8855365003568129228912),(1204,23576488637372025779929104),(1205,136904298897604),(1206,2619644842743326457872),(1207,1080993668713373898),(1208,15034024046),(1209,7181082669),(1210,1613932),(1211,120410080764051),(1212,9187559541275081900228),(1213,131953879072862),(1214,1957961),(1215,5503524886),(1216,16108085407),(1217,901179),(1218,1957950),(1219,3691397145),(1220,16107954358),(1221,1564782),(1223,138554572243055),(1224,68727060938832),(1225,544969643463712790),(1226,131405465313438),(1227,925769),(1228,62129655382057),(1229,8389353501),(1230,72845197051658138817970329),(1231,7583670308),(1232,270248416993779748),(1233,1582161660512826952449269436645382),(1235,1139543212782231701),(1236,128656686538949),(1237,9445872513348911407290),(1238,102266796671027),(1239,851282596235452572),(1240,1080980472224153708),(1242,132507057873052),(1243,122608365813934),(1244,7010587002960048496790),(1245,51682550095951),(1246,1135020367473262716),(1247,138554572718134),(1248,450591),(1249,6308831254),(1251,128657827389637),(1252,131957302050973),(1253,32989308706842),(1254,855785096552431639),(1255,119860995194963),(1256,1085498367852232860),(1257,116561655218260),(1258,1058450378654703779),(1259,819738698890788917),(1260,1053958868621434964),(1261,1062978717293699247),(1263,7600878312468241432728),(1264,745542),(1265,562980743304069149),(1266,499930348655099951),(1268,1071986469458534605),(1269,562980743303954461),(1270,927851486079336520),(1271,138554572750906),(1272,1071985916682657955),(1273,122608164495519),(1274,9445854494552757969056),(1275,139104932995259),(1276,1135011022027194517),(1277,1564785),(1279,15033876574),(1280,1080993668713267402),(1281,77380144857964063808282799),(1282,7584178238),(1284,1116992771199557683),(1285,62129655603274),(1286,770107),(1287,1058448727708917823),(1289,1058458075168858268),(1290,8892402629444485013660),(1291,113261375897751),(1292,131403384914083),(1293,1053942376752324662),(1294,102265051635863),(1295,8560293671679284551816),(1296,279255616248537126),(1297,15034171487),(1298,98967321780281),(1299,5503410211),(1300,138550679838774),(1301,50583239802957),(1303,7181017129),(1304,5704826902),(1305,193141618043647490695136149510),(1306,62129789599785),(1308,129205166956638),(1309,11953868503918762844229),(1310,100066832883765),(1311,671751),(1312,6308716575),(1313,307042983687591149205452980240),(1314,1751946989861617670),(1316,16107962479),(1317,7181156399),(1318,1958111),(1319,900818887225417780),(1320,136905305620592),(1321,901187),(1322,79),(1323,14698496159),(1324,70729171052472615656767642),(1325,70730241040197231972810914),(1326,2693476862731758125081),(1327,139101912670389),(1328,1153060606049755323),(1329,1071986469458256035),(1330,59379332751396),(1332,50583239565331),(1333,9335110967619680190651),(1334,837768498012176421),(1335,30789077336081),(1336,46734747705364),(1337,851279295821291666),(1338,1769961388371099654),(1339,15705309295),(1340,1135017065582411858),(1341,34088551882790),(1342,927837191354384408),(1343,14698537114),(1344,1080992565509873716),(1345,131953475838004),(1346,1053925883272265752),(1347,46734747664413),(1348,6308831299),(1350,16710549521),(1351,6308405267),(1352,10256813081834014621720),(1354,927837192025522216),(1355,28110846098317549125206032),(1356,927840490963058740),(1357,14499546182396724600850),(1359,131955623321684),(1360,123159128162462),(1361,8389091373),(1362,8388976681),(1363,876606),(1365,1053954476615459010),(1366,851211119455780884),(1367,98966449619093),(1369,138554572243038),(1370,423388398255448090),(1371,6308929606),(1372,136905304703030),(1373,810733705035440277),(1374,959374484850303128),(1375,8191340774156578226328),(1376,8892402629445357707420),(1377,13624737989),(1378,118761551651016),(1379,7382310947),(1381,112162871140533),(1383,46734412161094),(1385,30789882683409),(1386,927841590474686518),(1387,7583785007),(1388,7584202769),(1389,1747441190875791432),(1390,1067457028019355804),(1392,382838957232504857),(1393,855786745148817573),(1394,925713),(1395,8389533713),(1396,423388948615307290),(1397,382836758209249316),(1398,7382720591),(1400,14497259589),(1401,9445818456959444754633),(1403,140754468823221),(1404,131953475952692),(1405,235231579674516340720154148880),(1406,5503361059),(1407,562980742968352793),(1408,8744810636617775857818),(1410,104466155413658),(1412,1067456478330593434),(1415,13826056389),(1416,72846340934460285912662152),(1418,103366643630143),(1419,140754468872379),(1420,918837140670292132),(1421,140754468577477),(1422,1062978718233223331),(1423,873787398823288983),(1424,75264524574546076341141640),(1425,45084876136473),(1426,954870333856481429),(1428,959370087072440473),(1430,62129789821002),(1432,210470662272369615354256818182),(1433,1724175668055703945019708854632454),(1434,1139515171880214698),(1436,745527),(1438,101716705083529),(1441,30789882757165),(1443,925775),(1444,1260139118661004613611700301475312683729420294),(1445,5704753181),(1446,46733405388829),(1447,5704917069),(1448,7583948862),(1453,8389304397),(1456,698225990808482368784529850389),(1460,14698406047),(1461,579413671530262612657850040474),(1462,1058467972921122988),(1463,131404458803358),(1464,1058450378587496602),(1465,6375653399),(1467,34088618926117),(1468,7382638671),(1469,68725584338964),(1470,59927544922157),(1471,68725584339004),(1473,128654940954676),(1474,1139513522209980564),(1476,745534),(1480,1827007),(1481,88521290481813),(1483,188182603630526434778720469008),(1484,8707921659766498492578),(1486,1013427027838517396),(1490,1116991672023973949),(1491,139104395993275),(1493,139101912670395),(1494,65893504672012992762839186),(1495,15905824828),(1496,7584047183),(1497,15638159557),(1498,140754468872373),(1499,846777897163497635),(1500,1053925883809447993),(1501,100065759666233),(1502,8744675525879773077668),(1503,1139539911093215405),(1505,72846488553457668425375913),(1506,123709353566356),(1509,4899397673),(1510,77380144857964063808143528),(1515,1157548814259364036),(1518,128657558904986),(1521,8892402629446632571036),(1524,986391134141128853),(1525,4161208337),(1526,1135039063197188164),(1528,279253966913970217),(1529,139104060276923),(1530,1080992567657201732),(1533,8670956115124821655739),(1535,6715398562635203248291),(1536,9298212913740696191029),(1541,1121499673456353443),(1543,136355146301551),(1546,128657893859437),(1547,138555110064248),(1548,116560715472954),(1549,128657893859388),(1550,131955623329875),(1553,129758144225455),(1554,116560312819764),(1555,15033909342),(1559,860290344910356643),(1560,138554573144173),(1561,138552223965370),(1562,9150593983987880329397),(1564,131957099831356),(1565,102265185853589),(1567,136351656124469),(1571,138554169589871),(1572,72846562344933715607232688),(1573,122060489162949),(1575,1117005968963780728),(1576,1080992567658086484),(1577,131953878491194),(1581,1116994970558857308),(1583,824258248618221716),(1584,9150404814658367062078),(1585,129207717552335),(1586,122608030015637),(1587,7),(1588,128657088217150),(1589,138552693194835),(1591,72544257098546863165366445),(1596,16108044399),(1599,927846539149631651),(1602,138551887888455),(1603,128655343566911),(1605,138550948364351),(1607,15704997982),(1608,15705301178),(1611,1135039060513144978),(1612,986394981894971547),(1613,846777347407683748),(1616,131407344656581),(1617,138554572963924),(1618,16108044350),(1620,102266795712570),(1621,16107618398),(1622,15033909311),(1623,16108044382),(1626,846777897163530409),(1627,118761551274137),(1632,117111143178397),(1633,77379554490087311615918229),(1635,15705309278),(1636,418867754452779037),(1637,123709353795737),(1638,109963645616191),(1640,102266662002749),(1641,102266662002780),(1642,925755),(1645,102266661879860),(1646,113811936993429),(1647,1053962722549907605),(1649,1135039059707887740),(1650,986407079945781434),(1651,1013430326239125663),(1652,116560715694164),(1654,92369178271801),(1655,79791760677940109869613080),(1656,118761551306909),(1657,10805797016),(1660,8670956115124821647541),(1662,385062),(1663,385065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464787 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c4a4810915f1 0x193c06dc9bf038e 0x3ac01d807d036e 0xed403d81d680fb) (w 0x143401f83390e8a 0x1fec3798bf081ef 0x36a084c821101e 0x193c01d80eb036e)) (q (w 0x6762a385ec81b7 0x308a0dbc4471015 0x21dc54141c78b6e 0x32ac0ce81c70d06) (w 0x3dc1cc865d0212 0xec03e864f01b6 0x1f41cc8ca501d6 0x18c4c48b6c80fb))) (q (q (w 0x26fc1d08ca519f2 0x164419a86630d1a 0x252434240db8a1a 0x193c06d40f78a8e) (w 0x36e03e80eb0076 0x31bc1da855716d9 0x112c2f741099846 0xa4c11185b503aa)) (q (w 0xad414d828f052e 0x36c1cc8ca50212 0x193c19a86630d1a 0x3ac01d850d0b22) (w 0x16443140db80fa 0x325a02cc8670ff6 0x112c4bb88f303ee 0x338c61c8ce3175e)))) (q (q (q (w 0x8cc1af83851596 0x36e32780db00fa 0x2dbc1da82930b69 0xf4a0cec44b19ce) (w 0x2b2c2f7805f0eda 0x3ac32e8109033a 0x193c06d8399194a 0x1834323407d80fa)) (q (w 0x162c289821d13be 0xcec08c89f481b7 0x15540df80db0213 0x198c25e80f30d82) (w 0x1f42c586910c9e 0x36e075803b0a1a 0x3ce5b78a030769 0x12f406d86c10aae))) (q (q (w 0x1f42c586910c9e 0x7e206dc0eb0076 0x277c3238649052a 0x4242c58513043a) (w 0x1b042aa8557037e 0x193c3318ba7097a 0x143403e858b0d22 0x36e06d80eb0076)) (q (w 0x3cc2ab817d0ae5 0x13442aa876281e7 0x12f432780f301b6 0x143403e86910b16) (w 0x1f9201dc0eb0076 0xec02e407d92be 0x2db201dc0eb0ca6 0x163431c405d80c6))))) (q (q (q (q (w 0xe4c4eb40db8d22 0x3ce2fa884481d7 0x2cb2084ca651071 0x8dc1ad417d8bea) (w 0x20ec2fa8838833b 0x20244848800838f 0x4220ebc80b1006 0x17742d74109923a)) (q (w 0x3cc42341f18476 0x7e652c835c81e7 0x25da10ec3a11041 0x29cc2784233913e) (w 0x49609286770012 0x16d2004c00909d1 0x33c40cf423d9586 0x16fc434428f917e))) (q (q (w 0x298433b429390c2 0xa5e4e48adc852b 0xa661a988a30cf5 0x8aa112c03d0449) (w 0x7b214ec2b303aa 0x30c433541ed873e 0xad64958a94855f 0x178446d42b7880e)) (q (w 0xcee28484ea85cf 0x20321a8c731157d 0x5021c9cc3f10da 0x6fa0a0c06505ce) (w 0xac443743d3807e 0x210c4a688368563 0x19dc14b867487ef 0xfee47b883a852f)))) (q (q (q (w 0x392208c4dd0af9 0x133c325831503da 0x2064454882881cb 0x124e01489a283db) (w 0x220c44483630775 0x240440344a797d6 0xa451844d19032 0x3a43854029805a)) (q (w 0x187c5a78882805b 0x188226ecad90c42 0x210a154c2a90b7a 0x6cc0fe41ed83da) (w 0x15c4dd861e8367 0x3c008873c83fb 0xc343ff45618026 0x51c496430d8faa))) (q (q (w 0x14ec444416782ce 0x16d600989668ad3 0x16f62ee87850c81 0xbea189c3130fc5) (w 0x2bca0b4c16b02d2 0x9bc03245ed8d1e 0x18561778b1901a2 0x15ca318c68d0ce9)) (q (w 0x2a5a31dc4970946 0xdf432686b70912 0x23f448d879705aa 0xb5648e81c312e6) (w 0xdf60e881f3044d 0x16b2244c41710a1 0x256c42c465d8892 0x94c1008b968d83)))))) (q (q (q (q (q (w 0x94e2bd862107c6 0x2072036c5cb00d9 0x1bae10b880b0722 0x5ee0b0817b033d) (w 0x67e58289f906b1 0x205a379c4c3139d 0xf9c41f471b8742 0x1cc65bd84e30e47)) (q (w 0x1cd642a85bf109d 0x32a239cca1b1041 0xe641ab873d873a 0xd5c0c18b6e8e83) (w 0x130c421474586b6 0x1da638d86848ec7 0x10f23b6c50309d9 0x225c5748775890e))) (q (q (w 0x19323c2c003012a 0xb5c3264795812e 0x1a9c36787950176 0x137c12e815308d6) (w 0x9762628b7f0cd2 0xb5e0df8a1f0ad5 0x18f44ce81b30455 0xa3c03c8077037e)) (q (w 0x142c01f85130672 0x4dc46a85288367 0x112c46a8526851f 0x17a411d828f00ca) (w 0x80c439428f8732 0x1544154858714a6 0x941d283a30d02 0x3c0088013008a)))) (q (q (q (w 0x18f65d387168407 0x4723cac4bd085d 0x2c423f6c0cd0336 0x1ee2436c50d0b16) (w 0xad2437c03b0f8a 0x193c56a8407083a 0x2a8215ac86f0a16 0x5d215ac2b50d22)) (q (w 0x1a442818663066a 0x21bc3278ad51542 0xad453e82b70b1a 0x6ca0bac64f15aa) (w 0x21b455042b58b16 0xd4017817513da 0x5d60088013001e 0x256a15bc64f0e91))) (q (q (w 0xec3dc841d8a92 0x140c437c1750036 0x44009800f1542 0x3c009886e910b) (w 0x49464b486f8022 0x6c437841d0e12 0x44007801302ea 0x1f3c0048708912f)) (q (w 0x29f419c80d7083a 0x193c56a88850eca 0x5d400d802f142e 0xb44008800f0026) (w 0xe8444a8a9481af 0x35c54a8317057a 0x440078013056e 0x193c2238ad481af))))) (q (q (q (q (w 0x9406b868d137a 0x4c008800f008a 0x5d464b40d79542 0x1994008800f0026) (w 0x21bc205889682eb 0x1a3406b8a99110a 0x3c55081750e86 0x10d206bc0130022)) (q (w 0x820bac4bd0b1e 0xac33c864106be 0x2e243dc40218d1e 0x2a6418d8021056f) (w 0x2a9c2b085d906fe 0x8655080d7189e 0x8231ec39d0c79 0x44007863d130a))) (q (q (w 0x6a010caa10026 0x3c0098021117a 0xa3c2b046418022 0x1a042a487090406) (w 0xe7438b86130bee 0x3c010801b0c82 0x1e72010c0130022 0x241c37c82038326)) (q (w 0x29542e285c70d7e 0x2a641ba8877042a 0xc1c196832914fa 0xe8c1d08749060a) (w 0x285c4828399074a 0x440078045004a 0x844de81ff0026 0x95c54c4215954e)))) (q (q (q (w 0x241418283070652 0x3c0228025142e 0x844de80130022 0x171406b86508b8b) (w 0x158409a8a988b8b 0xc6c12b4135842a 0xecc09a82b68b8f 0x171c34285470b8a)) (q (w 0x35c6278021137a 0x440078025008a 0x17dc00d41358026 0x4c0078683026a) (w 0xa3c4a941358022 0x6c309895b0bee 0xa3e0098011001e 0x148c27c83cd0879))) (q (q (w 0x1c6215bc4cb0a92 0x11b4483853f04b6 0x13410143b38e4e 0xa3c30b82b70766) (w 0x1afc43986f90dfe 0x21dc52a80ab08da 0x29f454c88fb06ea 0xc14183832d0652)) (q (w 0xe8c1d087170e92 0x4d41cc839d074a 0x844de82150ac2 0x1140128a17120a) (w 0x7fc0098011001e 0x2ae2808b108043 0x1a8c4b48cfd0d85 0x193409ac2c10586))))))) (q (q (q (q (q (q (w 0xbfc5b988ec8407 0x2a5419181e70742 0x85606b8c4f0042 0x26f449d80b30ad1) (w 0x2a64218837f07b2 0x4d4439802b097a 0x10242a9870913da 0x945a68b89080e)) (q (w 0x1a1401a8045005e 0x182445e85b5119a 0x3c0088aa10d06 0x2a5419185890026) (w 0x2ce06b8c4f0042 0x1c244f6802b0155 0x2cc3ac8b89080e 0x16d401a802f0b12))) (q (q (w 0x3c0088aa1117a 0x106a059c0d70026 0x2ac4f6828f806e 0x26c01586d501d2) (w 0x154c27e87090d72 0x11401780251712 0x22f42da88cd006a 0x85455086090d0a)) (q (w 0x192c009800f0022 0x2a5434180b30b06 0x10fa17fc0d70042 0x24ec1e789bd0a76) (w 0x10c45e683d90d1e 0x3a414789ed097a 0xac37f86d512d2 0x1c2443986b90136)))) (q (q (q (w 0x945c485531462 0x2a9c01a8045005e 0x22f42da88cd0d0a 0x85455086090be2) (w 0x1a0c05985830c96 0x1d6406b8021152a 0x44009800f05fe 0x241c15283c08167)) (q (w 0xc8c5a68acf032a 0x95c0a0874285ff 0x149c54c87ed0896 0x1d642948ccb0a0a) (w 0x285c1478a7d05fe 0x1afc5508547005e 0x2a9c2b08b890e12 0x22f42a986b90dc2))) (q (q (w 0x3c01280450d0a 0x182446680130022 0x8454a83230d06 0x1d620a0c0d7189e) (w 0x2ae4f680ab1116 0x16d401a802f0282 0x2e24384802b1542 0x4400988bd0166)) (q (w 0x2aa0a0c0d7001e 0x1c240158141080e 0x16d455080b31712 0x35c01a802f117a) (w 0xd6009800f0022 0x15742d48c490239 0x14a4296834102c2 0x33e45358bfb033e))))) (q (q (q (q (w 0xbc5f1806108ba 0x84134830501ae 0x17dc2da81f10bd2 0x1c5c30085610be2) (w 0xd41cc8a17073a 0x3c00882150e92 0x26f2017c9050026 0x26c31e82b70e96)) (q (w 0xbac265864d1542 0x16d437f802f0f72 0x181c30085f710e6 0xe8c1d28045004a) (w 0x3c0088035073a 0x2ae340802f8026 0x17467c82031531 0x133c2a387570e12))) (q (q (w 0x2ac2a888730d3e 0x294c1d183a5008a 0x8454a802f158e 0xe641ce8717004a) (w 0x4c0078011006a 0x8bc128801c80bb 0x2b1c02e8561122e 0x2a54017875714a6)) (q (w 0x21cc37f86f50042 0x941ce80ab0aa2 0x4c008800f008a 0x17601a83a3074a) (w 0x119c059c8eb0955 0x18f400d8a35127e 0x1aac392805d0e86 0xbc05585511542)))) (q (q (q (w 0x9401a83a50746 0x4c008800f008a 0x20e2007c021152a 0x2eb459a40118b72) (w 0x6e06884ec8027 0x35a009c3850025 0x8603a807300e2 0x50c09883b506b1)) (q (w 0x21f42248404804b 0x288c0128077048e 0x984032868d0c9e 0x32c00981b50042) (w 0x3041768b290076 0x19dc1c2833705de 0x11ec3084013870a 0x13a2010c4e909da))) (q (q (w 0x196430a847b0cae 0x9606f87b5070a 0x13a2017c01b10f9 0x2e243ed403588f6) (w 0xec51186c0808b 0x37c345868d004a 0x17603d83b4804b 0x1fda055c3ef09d1)) (q (w 0x35e41d87e10a26 0x5d206fc4c50b39 0x1920a0c50f007e 0x11944cc417581a2) (w 0x21cc3a58888836b 0x8562a488548407 0x91e2ed84bb0c7d 0x9460308a5f0851)))))) (q (q (q (q (q (w 0x1c403a8073001d 0x213c49c885080e3 0x1d662d886880e7 0x98630483a90d05) (w 0x1c217fc24306b5 0x60c1da40c7818e 0xd621a0c35b06ae 0x105c41f43a996d6)) (q (w 0x173412944059076 0x2b0c4b742539196 0xebc5b8442990fa 0x1a7c1ef88888863) (w 0x17603c805c87bf 0x11762fc8b790c3d 0xb9416183731661 0xb8610282e10542))) (q (q (w 0x1196305860d001d 0x42c0868093017d 0x42e37c879c817f 0x31403844678d7e) (w 0x32c19582ee818b 0x158634686388197 0x20ec41c8ccd1409 0x19340d785888ad3)) (q (w 0x16762df87f48b07 0x1c14034854f0689 0x121e243822f0dee 0x20143fe85491281) (w 0x36c11245b58fa2 0x288c53b8688844b 0x204418688248b8b 0x15fc4d08a4e861b)))) (q (q (q (w 0x20c59885788aff 0x264112829f0772 0x16dc51082fb03be 0x2b843e940998696) (w 0x6a412680990ffa 0x1bbc014857f0376 0x26b42db830d0692 0x29c03840298e7a)) (q (w 0x224c00c81da8133 0x13c432f850b007a 0x16d2053c4ed0a0e 0x1714379802901d6) (w 0x234c39e835f028a 0x19dc4d380a70076 0x2c5c5da864f0bca 0xa646f85d90d16))) (q (q (w 0xa42b08a2307ed 0x19dc4d380a70076 0x1a2c5da864f0bca 0x27d42e2402991be) (w 0x1cf4053803b0052 0x2c5c2f285d90c9e 0x19dc0b089a7176a 0xa646f88d30d16)) (q (w 0x8fc2bd830b0e51 0x1cf401d85c513ea 0x140c2e240a78c9e 0x1cf4053809d09da) (w 0x2c5c2ec85b70c9e 0x19dc0b089a7176a 0xa446f88d30d16 0x29e1ce88268053))))) (q (q (q (q (w 0x3ae33b83ab09d9 0x276345809d0075 0x20d43f88bcb102d 0x162c2c6809d0996) (w 0x26b4326864f0052 0xa6327840113ee 0x27642b85b910b1 0x142c5d582330249)) (q (w 0x49601d80090cee 0x1e442ae8b6903f1 0x6a609f889914fe 0x1f020edc1bd09d1) (w 0x6a2069c0d314e6 0x6f427880d3002a 0x9401481db0a16 0x2162012c1250d1a))) (q (q (w 0xa409280d38d1a 0x1a3442b4025804a 0x13b2012c025024a 0x944d58cdf0cae) (w 0x9b4174838e824b 0x195c4d541a982c6 0xec09284e9004a 0x1844e4876e804b)) (q (w 0x1db4272896a824b 0x76e012885c837b 0x896012835f055d 0x8945f6423383b6) (w 0xec119896b07b2 0xfc24c4225804a 0x8ce56189a90922 0x2fb411980f70a4d)))) (q (q (q (w 0xf643b68503155e 0xec4b58bdd004a 0x296c1f8807081ef 0x28c07b8cb51816) (w 0x25ac3278cdf17ba 0x3de112803b0eda 0x8aa112c0250929 0x3dc11241cf839e)) (q (w 0x30c443b885c81ef 0x9407b8335115a 0x3dc19c8335037a 0x3c44bc40f78076) (w 0x942f380f70b22 0x142c20540f78076 0xce419a81bc8467 0x140c34886630076))) (q (q (w 0x3de07b858d0076 0x13b45ee83f30c21 0x36417541bd89d2 0x144c327842a847f) (w 0x1bb2009c0d30026 0x20740f3880b057a 0x144c06b864f147a 0x3e4009880b01a6)) (q (w 0xea009c867082a 0xc4412b40d386d6 0x9365c4885081af 0x1e3c06b880b01a6) (w 0x4c3fb881d0f86 0x6da069c64f042e 0x1e3c01d86971996 0x144c00986650f86)))))))) (q (q (q (q (q (q (q (w 0x85c5c4401381a6 0x4c42882f701a7 0x224c2d640139572 0x317a0dbcac30f06) (w 0x142c2744257819e 0x34e32780d2855f 0x111c433868d0011 0x92174c7c30f1e)) (q (w 0x32dc15780130852 0xc2e28580d310a2 0x198c0f383390fed 0x85c185869714f6) (w 0x202c069885105d2 0x142c327881d0466 0xabc06988511766 0x4c06f883a81a7))) (q (q (w 0x34c01d8851108e 0x19a426b85788027 0x1b741d9819481a7 0xdd425c86bf0116) (w 0x130c45b40df8a76 0xabe4c786828467 0xbfa185c3a10ff9 0x314a186c16102b2)) (q (w 0x50a1a4c681141a 0x5c0a14015802a 0x2460488070802f 0x1c2051c0a300e1) (w 0x304038413f827e 0x30e06180708183 0x1c209cc13900e1 0x32403841338266)))) (q (q (q (w 0x32606d82b480e3 0x94a072c4cd01c9 0xda4435414380a2 0x15e40e183de84a7) (w 0x192c57542b58af6 0x97612e8b7a86d3 0x12321d5c5ff04a9 0x54408543b38e96)) (q (w 0xbd617a83b28217 0x10f21dcc54715e5 0x14743c2812900ce 0x242033c4c50a3e) (w 0x9f435f40918892 0x1e5c51543df891e 0x10060b1887c87ef 0xda60e1836915f9))) (q (q (w 0x17dc214c64f0e65 0x2ce4413442b905a 0x22d2246c5970076 0x1a44246864f0772) (w 0x20421dcc42b1052 0x1fac1dc864f11e2 0xcd43b287fe8773 0x163406d86630faa)) (q (w 0x20a428186910772 0x193c408842b091a 0x6460c883c08773 0x1c4426f8a691665) (w 0x1fe2a7807e8857 0xc3a246c6071175 0xee44178811135a 0x1aa417a430f8ffe))))) (q (q (q (q (w 0x21dc20587fe85eb 0x60400b448f9062 0x60400a40a5814a 0x193c39c40a5814a) (w 0x1f7a24cc2930303 0xc4424c44b98b7e 0x135e2ce84998646 0x126626b84990ff5)) (q (w 0x6ec26bc92f0af9 0x20e2272c257019e 0x16fc422450b8b7e 0x4b62a9812c8a27) (w 0x16fc2ea87bf0765 0x16fc2ea86b48a9f 0x976299825c8ac3 0x153a2bfc2ad0781))) (q (q (w 0x30c090454f98ce 0xd561aa86848b2f 0x1e6406d86a10971 0x19943278739080e) (w 0x16722dacc150996 0x1ce420385b51256 0x25aa2dac6650c9e 0x1a1460a85471896)) (q (w 0x16d439a83830076 0x16d620a86650c9e 0x2ca2078c0f112d5 0xc9417a45c58656) (w 0xde4358866d0072 0x25a41d986c30836 0xa1c24680a10baa 0xc0c63388eb0b12)))) (q (q (q (w 0x185c20384cd099e 0x19942da82930f32 0x1624143858485eb 0x10fc1ed83ce8b6b) (w 0x21cc04d86ff0d3e 0x1a74050897f13c2 0x295418185830b6a 0x174c2038a3f0c9a)) (q (w 0xc409042f585ea 0x23e421b83d10182 0xfc1be84bd0a1e 0xc6c39c828d0183) (w 0x1e643328307062a 0x30021bec2f50a16 0x1ce41c1828d122a 0xf46332832d0666))) (q (q (w 0x158435f804d0215 0x23ec3bc85c7074a 0x174c3cc861706ea 0x42e52a8c670d52) (w 0x1e641c180c11829 0x42c14682f50a16 0x15fa085c3d103fe 0x22242b086fb12ca)) (q (w 0x185c5f5862316fa 0xe0e35485d30f32 0x11c1bc819308cd 0x42c2b084b9009a) (w 0x319c52a8383074a 0x1aa42e987990c2e 0xdf425c404783fe 0x11e60a8047064a)))))) (q (q (q (q (q (w 0xff42938ca10859 0x17c434085850a8e 0x1cd41e1829f0c86 0x144c29c81510a02) (w 0x16dc1bc88c90cda 0x142c3cc8c15097a 0x11c332849905ea 0xf042f8805a8217)) (q (w 0x153c1d289650d06 0x11c24c810b14aa 0x305425e85b70cca 0x11e17a850b0f32) (w 0x1cd403f899b0a9d 0x11c015805b94aa 0x13ea015c6530cca 0x11e265854b01c2))) (q (q (w 0x198c085cb3d05ad 0x162c25e850d0c92 0x3e42db8c1506fb 0xa4c3cc82f50a16) (w 0x30521c1c6650056 0xa4c3cc83830d22 0x16a1c1c6650056 0x199401582930076)) (q (w 0xbd41b5850a80b7 0xf4602d83830972 0xa3406b80c90b39 0x1e6417b83a107a2) (w 0x1efc3c582f50a16 0x16c1c184b90b7e 0x604332802b0526 0x16e332802b0526)))) (q (q (q (w 0x1dda064c8770ff9 0x35e07c833710ee 0x35c43b806f0ff9 0x35e02d864f1036) (w 0x21dc3fe806f1035 0x1a44281866280df 0x1be02d806e8303 0x1bc02d83350191)) (q (w 0xff4436881280df 0x104300869d11d6 0x206c06b806f1032 0x3262fd866080df) (w 0x294428182e91571 0x180c57640d78076 0x226a146c07f0d7e 0x126c00742e9827a))) (q (q (w 0xba409885290a5a 0x316062809885d3 0x13aa17ac3e10af9 0x37443a4383819a) (w 0x11ec52f40e181c2 0x1a344b586770c62 0x25ac14a829687a3 0x10416b44678d1a)) (q (w 0x12f4348858b0a1a 0x1ec2508bcc85af 0x1dc2af4499961e 0x44c5e244b980f6) (w 0x198c25e849910da 0x1a442c582d70a1a 0x13bc0898b208933 0x1a4433184bd0932))))) (q (q (q (q (w 0x44e16b850d0b16 0x15d224cc73d0d0d 0x198c16b8b210232 0x1a4425e850d0b16) (w 0x464046886c89df 0x162c348866313ea 0x13bc08982d70a1a 0x18c23d8290811b)) (q (w 0x1a4425e84ef011a 0xebc007408d8b16 0x2272089c3570762 0x5a08cc3b9020a) (w 0x1d9c03b80a30f62 0x1d141a0835b185e 0x9c4179811906ae 0x17bc02f826f04ca))) (q (q (w 0xea08cc5b70bce 0x286430940098012 0x16cc24e84548523 0x12ec0bf42d78b5e) (w 0x33443e847e88ab 0x2072277c4ed09d2 0x230a1cdc7e10736 0x122442a450b8a66)) (q (w 0x8d45f144898a92 0x19211ac60d0b5e 0x2d82289c26d02c6 0x1adc36d86a30792) (w 0x1574293454b8d4e 0xf2c326454f94ae 0x16c2db87028797 0x319c519455d90ee)))) (q (q (q (w 0x15fe4b185788ac3 0x26aa2cecaaf05d1 0x73c03245bf859e 0xce465b803f0186) (w 0x4dc17441cf8b22 0x179e46880648673 0x1602139c2731141 0x311c2c245e9914e)) (q (w 0x18361af87788bf7 0x1e6a118c2310f5d 0x16c3344615821a 0x18e61d087a68c63) (w 0x2a3231ecbeb0c9e 0x1de2188c63d0622 0x2b943e1463d86ea 0xcac05486148c83))) (q (q (w 0x6ec04182ed05e6 0x83c0f387a714de 0x1e8c30680850102 0xc443e3832315a6) (w 0x10bc1fe8a3083cf 0x36401884b707da 0xfc386812100ca 0x4860ea81d10a1e)) (q (w 0x317a107c2310f65 0x79c3cf820f0242 0x1dbc3e541218f66 0x12dc3128ae70b6e) (w 0x21c06084370f86 0x1e7c287803f010a 0x163c320408583ce 0x130c27183d9010a))))))) (q (q (q (q (q (q (w 0x332c09080a90f66 0x332c10781e70f3e 0x21418d87a2810b 0xc943cd4087860e) (w 0xc543d34087810e 0x1834043c7bb010e 0x20c08680a905de 0x1e7c19480870102)) (q (w 0x1eea040c79b03ce 0x1e7c1948081010a 0x994010408183ce 0x1f2c5d387ba8107) (w 0x1de41b087ab0c7a 0x190404087a3010e 0x4cc03240818c72 0x2040438bea810b))) (q (q (w 0x21e20b87c28103 0x2043e380290c81 0xdd418487788243 0x1e9c3d181210f96) (w 0x198c34880868267 0x1e7c59c87a7065e 0x1f1c09087cb03ce 0x1634320420f8102)) (q (w 0x2043e381e70f3e 0x193c19a81328463 0x8c410741338302 0x79c099879e841f) (w 0x21e04380810f8e 0x14343d9894d0f5d 0x1f1c2a4820f0a06 0x21a099c7bb0102)))) (q (q (q (w 0x1eec18187af0b22 0x1f2c09987b70076 0x1e7c04087c70242 0x14ec515408183ce) (w 0x48643d8818810f 0x1dc03c81130681 0x4bc22480648267 0x4be121823b0272)) (q (w 0x5fa0f3c2c70515 0x140c25e89f502be 0x83e348803b0eda 0xec281868d0011) (w 0x198c08586468013 0x8c6388884a8217 0x2e72145ca09105d 0x6242b9417582ea))) (q (q (w 0xcdc26081230c56 0x48e0cc86910a22 0x61408e819f0931 0x6642a3818b0312) (w 0x47632885110086 0x48c08e86910add 0x10c01485f10332 0x157c2b7411d8a22)) (q (w 0x10f428e41238c76 0x1524299840916b6 0x1fc355871d156e 0x29542a48921084a) (w 0x205c379808118ce 0x626327803b102a 0xd5a181c0db0119 0xc263278341185e))))) (q (q (q (q (w 0xc46332864f1451 0x19420389330b79 0x332c1be84551026 0x6c03789b50d22) (w 0xc4440e81890a06 0x1f1440b432f8c9e 0x3c62c580f11026 0x6c03789b5065e)) (q (w 0xc4440e81890a06 0x474232432f8c9e 0x3c40c4411d8c9e 0x3c63278311103a) (w 0xd64091818b0add 0x640fb88711732 0x2b0c0b1815b02be 0x17c27484ed07ea))) (q (q (w 0x192091c50300c2 0x48c4be82470b7a 0x2074348818900de 0x193c40980f10622) (w 0x3c4181837c81e3 0x193c188881d0d22 0x12e44f9824481e3 0x1dc42af823d0032)) (q (w 0x27d425a86271126 0x58c0af86350aea 0x177427484ed019a 0x624281806f136a) (w 0x193c188881d0d22 0x224a037c0f1065e 0x141c56140f18032 0x2062091c4f109da)))) (q (q (q (w 0x205a037c64f00de 0xb9c032415b883a 0x56c012844b0313 0x1bc4108029103a) (w 0x21f44b7418b8c9e 0x62c0ad8029004a 0x1bc4108029103a 0xe2419c415b8c9e)) (q (w 0x205c20e881c8317 0x2084014815b0316 0x17dc214864f00de 0x1bc4108029103a) (w 0x1784010406f8c9e 0x13a4561896f0a5a 0xa401285bf0cae 0x23aa0adc4950076))) (q (q (w 0x48a122c83714ee 0x4dc29682e902c6 0x91e01d81f117c6 0x97c32286550c85) (w 0x17743b385af08e2 0x3344608abe84bf 0xe9c56181231982 0xec03782470772)) (q (w 0x9140ad825f17c6 0xcc07889128247 0x48c2a785270b5a 0x9140ad803b048e) (w 0xcc2f884288067 0x4f44c5835c81e3 0x11942f885ab01e2 0x153c0ad82450066)))))) (q (q (q (q (q (w 0x56c12280330c16 0x3c64d4854e8067 0xd7c668859d09d9 0x76c02d85070cd6) (w 0x1e32091c03b0066 0x128409f864304de 0x1e320adc4b3081a 0xfbc09f823715c6)) (q (w 0x9a4582815b085a 0x1ec259805d03f6 0x162c01d85070c9e 0x17407884e880bb) (w 0x48c0d9890b091e 0x141c0de80250c9e 0x76c02d82250b16 0xc22012c03b0066))) (q (q (w 0x28c565823703a6 0x13b45ee83ef19be 0x141c0de806309d2 0xcc012805d8076) (w 0x3c620b87f6804b 0x119409e8b69033d 0xa448583b9048e 0xcc28384ed004a)) (q (w 0x62c0c441238076 0x48c24a815b8ed6 0xcc28388d1004a 0x21e406b41238076) (w 0x1bc3b287dc81af 0x48c40385910366 0x1254327803b0066 0x48c014815a8247)))) (q (q (q (w 0xcc28388d1004a 0xbc3b741238076 0xee42f88120805f 0x1944da80f514c6) (w 0x13b41f780d100e2 0xbc34b864f09d2 0xcd4331802511a2 0xcc28385910246)) (q (w 0x8d45ff40f58076 0x1944da823903a6 0x13b41f780d100e2 0xbc07a849509d2) (w 0x141c01288d10246 0x9601d864f0066 0x6c52b846513a1 0x10443687711586))) (q (q (w 0x25ac6318b0f0a06 0x474560402f8076 0x25ac0178cb70606 0x1dc2017c03b0a06) (w 0x16340c0820f066a 0xec281802f01b6 0x144c14880a2805f 0x276c2d7844b033e)) (q (w 0x240fb896f1846 0x3c120802f0eda 0xce631803b01da 0x2fec3d8829b0ef5) (w 0x11ec032827104e6 0x3c1208be90066 0x22b409583b901da 0xec4b5876d0012))))) (q (q (q (q (w 0x28e012802f18c6 0x3b6327847b0231 0x1940e9829114c5 0x7dc4b780710896) (w 0x24051801b01da 0xec281896b0eda 0x28e012802f18c6 0x302c58c82910729)) (q (w 0x25bc038844b03a2 0x318c3b6800903ee 0xec281801b005e 0x18cc44640ed866a) (w 0x6c19a80ed08f6 0x3b601d850312d6 0x14a4174854712f5 0x6dc3c181cf155e))) (q (q (w 0x3b43b685030c9e 0x17bc13582710146 0x2401d896b08f6 0x339207ac025005e) (w 0x184c2d3829b17f6 0x11ec2f7827101ea 0xec281896b0012 0x3d6012802f18c6)) (q (w 0x3d401987030771 0xbc05180ed115a 0x20ea017c0250012 0x22b420b88eb00ba) (w 0x2407b805901ae 0x260178c79004a 0x23456188b30a4d 0xbc32780f70012)))) (q (q (q (w 0x2601d802512d6 0x241a012c08112d1 0x204444402f8102 0xee04086b68067) (w 0x1aea029c08100a5 0x20435340598102 0x319c040806880bb 0x319c04086b880d3)) (q (w 0x319c04086aa8147 0x20463386be81af 0x319c04086c281db 0x319c040887281eb) (w 0x466633888681ef 0x1a7a08ecc670d45 0x319c003412198ce 0x48e0408a96800f))) (q (q (w 0x94a095c0810ac1 0x29120adc08118ce 0x319c53a418998ce 0x6ce0408afa8317) (w 0x1d6a0dbc08112d9 0x319c17e41bd8102 0x319c3a941cf8102 0x76e63387e883a7)) (q (w 0x7de0408c6709a5 0x7ee63380810a45 0x83e0408c671691 0x89663380810c05) (w 0x8d60408c670835 0x91e63380810699 0x94e0408c670f51 0xb6a12fc0810b45))))))))) (q (q (q (q (q (q (q (q (w 0x220a134c08118ce 0x111a139cc670102 0x290a148c08118ce 0x204249429b8102) (w 0xb9e63384dc85b7 0x392174cc67094d 0x2045cb40e58102 0x319c040816685fb)) (q (w 0x319c040828e82cf 0x20463382d4851f 0x319c0408b3085ab 0x20463382b68613) (w 0x20463385c6856f 0x20463381348623 0x319c0408202826b 0x20463382e08407))) (q (q (w 0x1b6040806c85c3 0x121a0a1c0810285 0xeca197cc670102 0xf7a19bc08118ce) (w 0xad219cc08118ce 0x37a15ac08118ce 0x32206fc08118ce 0x10aa064cc670102)) (q (w 0xa321a6c08118ce 0x382146cc670102 0x972070cc670102 0x2042a5425d8102) (w 0x319c0f3408198ce 0x19dc200846683cf 0x13b434683d10cea 0xd4032437d8a06)))) (q (q (q (w 0xdf42448caa806b 0x20121bec0090c9e 0x23b410a85490522 0x1bc004837d0052) (w 0x2f2c59c88348053 0x1bc1be808d0012 0x23459c87f0811b 0x602046c00900de)) (q (w 0xa4046858d066a 0x2e243f8402986fa 0x606076802e811b 0x2345c48bcb1069) (w 0x1bc1d0806f0012 0x36c4cb8012811b 0x1d5c41a4215811a 0x4c2fb8009042a))) (q (q (w 0x20d2009c08d01b6 0x243798b391646 0x24022802900de 0x4e009806f0742) (w 0x162c25e83030215 0x17c42fb824d0d22 0x4c28680090d06 0x20d2009c06f0742)) (q (w 0x47407a402991fe 0x288c476806e808b 0xba004c0090026 0x1932009c01f1192) (w 0xec40fc406f8516 0x36e0ab8122811b 0x2b2c098410b88d2 0x236046800e842b))))) (q (q (q (q (w 0x9362fb83bf0c41 0x17dc31082790d35 0x93c22f803284f3 0x1684335866902ae) (w 0x5dc07b85f71416 0x11744408279117a 0x9e60768ada849f 0x21f2145c6ff01ed)) (q (w 0xba407b4303996e 0xcd603884ec85d3 0x288a145c28b0879 0x7ba1bec5470a56) (w 0x3021cac0f51172 0xe8c06f40c18b1e 0x22dc47d831110ee 0x37e05088c90986))) (q (q (w 0x10da19cc3390781 0x8a21d3c3f3095e 0x165a114c22704ce 0xfbc11481f30062) (w 0xcb41d380650866 0x258c2be4031807e 0xdd417280a90453 0xcb636980f484cf)) (q (w 0x25121d3c0590df9 0xc5440e43b3863a 0x2960ae80a4877f 0x1c921e8c6f501ed) (w 0x13221efc4ab00a6 0x109407b43ed83e6 0x14c449d440180fe 0x57c0d1440d87d2)))) (q (q (q (w 0x2540a4812882bf 0x2ec00386ce8293 0x147c36b8128800f 0x2ee2a488b70802) (w 0xa2a049c09305f5 0x29540bc851d0812 0x4a62a481f719fe 0x68e03f854d01d9)) (q (w 0x7de5be8b770af5 0xba145c32714b9 0x121433580ed06ee 0xcc3a744098c32) (w 0x1024143828a8837 0xba143c2ab032a 0xa242fc80ed0ba2 0x6d62e781b48813))) (q (q (w 0x10260da83a50811 0x251a20ec3791991 0x120407f80ed050a 0x28d437984f909f6) (w 0xcc36f8195005e 0xf0c0b581b5054e 0x1074204893f0cce 0x12aa07fc3230556)) (q (w 0x74c24182850516 0x5ac0ca80ff0e42 0xcc33386df0786 0x10241538a35127e) (w 0xc8c155841d036a 0x12ac4b2828681ff 0x266436f8721090a 0xf043338033127e)))))) (q (q (q (q (q (w 0x107407f83bb0952 0x3fe19182ab036a 0x5a61cf81690779 0x5ae2c485b50729) (w 0x13b41f980c700c9 0x12744ca40c789d2 0x6d62d985af1302 0x74e2a383511445)) (q (w 0x60645b8b5b0301 0x39c17d81771285 0x7f60b781fc81cf 0xa1e29e8b4b0ce1) (w 0x83c374875d01cd 0x3b2073c31500b2 0xbc1d580a10466 0xa1c2618087003a))) (q (q (w 0x79c326401d8b92 0x2834413420f87c2 0x76c04a8a9a850f 0xeec1de894f029a) (w 0xd8416f80a70aa6 0x214c18d8827057e 0x1be415640958012 0xa1e04a82868517)) (q (w 0x69c1ca42a78686 0xbdc2fb858714aa 0xd463cb80da85f7 0x6ec0ff833d01fd) (w 0xb1c17c40ff85fa 0x3fc2bd440987c6 0xd7c472815705ee 0x21dc402866b06ee)))) (q (q (q (w 0x1e5c00488530b92 0x118c31240ff91ca 0x235c1bc83b70066 0x70417c839f0192) (w 0xb1c2bc857b12a2 0xc542e480ff03d6 0x201207fc00910a6 0x70600488530636)) (q (w 0x1f6a0f5ca55066d 0xc5440b42c7864a 0x214c19187f085f3 0xcc357439f8012) (w 0x24ec543853b003e 0x2144060883507ce 0x135418386f3003a 0x704426839f03fe))) (q (q (w 0x2442982f901f2 0xb1e0048853058e 0xc9417ccccb0fb5 0x21041cfc00910a6) (w 0x7060e0884d058e 0xd427484730b65 0x174c01942c780c6 0x18242568682876f)) (q (w 0xa3e01b8407051e 0x3c222844f0109 0x216120823b025e 0xf6413487a11081) (w 0x16e437282df0af6 0x2142d6412f909e 0xb5e50982d68853 0x1ca143c2871009))))) (q (q (q (q (w 0xe1417681bb0dc6 0x21543f888050fb6 0x704191831b064a 0x1ce0048853060e) (w 0x2012215cba7104d 0x2941ae442d86fe 0x13bc06140a58226 0x151c4ad885086bb)) (q (w 0x151c506842a885f 0x1fc2215c855085e 0x77c01283050652 0x238c26780d90b12) (w 0x2a2401489c3080e 0x205c0508b91106a 0xe5206cc54711da 0x133c2c4802509b6))) (q (q (w 0xdd4014840711c6 0x109454480d9100a 0x151c41a88ed0142 0x1072014c42b0382) (w 0x1d2c00f853f055a 0xdd406f80d98cda 0x70400488530c2e 0xcda06fc42f0856)) (q (w 0x1f6c00f82ad15fe 0x70430b83290182 0xa421787f10856 0x1a437e80df100a) (w 0xcd206fc0d70e5e 0x72413341df8156 0x210428081df100a 0xa40e0874b0026)))) (q (q (q (w 0x248442789f101da 0x28344138a4d1722 0x2843b4842501be 0x4e2a3842b11c6) (w 0x18c448d810b0af1 0x24429884f0056 0xfcc16b4029803e 0xe940c8402b87de)) (q (w 0x16d452a82010406 0xac3ca83fd0b12 0xbcc3f8804101a2 0x70428081bb1936) (w 0x1f6c00985ed10aa 0x1b1c1e5402b8b8a 0x15f41f58003000a 0xbc02987130056))) (q (q (w 0xd4433485b70ba6 0xddc1ba8827100a 0x10541af836706f2 0x17b442a802905ee) (w 0xf2a015c0131082 0xfac00180050d7a 0x77a020c2670afa 0x8044028587141e)) (q (w 0x1bf43ce80410392 0xe7407a80690e1e 0x9ec52a83a5014e 0x48c3118151083a) (w 0x19ac33685d50ba6 0x140420a80290056 0x21540e0861705ee 0xae00988410bda))))))) (q (q (q (q (q (q (w 0x22f2020c9fb06ad 0x99402080df814e 0x14044e4803504e2 0xbfc143403590a2) (w 0x15fc308816301a2 0x2ae05580c68083 0x14042ef887d0082 0x105c42a40418b6e)) (q (w 0xd44288041018f 0x1042f080c68083 0xa1a01ac851006a 0x2154395876f070e) (w 0x106031805f082e 0x23640ee80a51371 0x13ac0dc8c7f0c26 0xfcc44781b5093a))) (q (q (w 0x2eac1c48243163a 0x19ec66a88270f6a 0x214401a80410156 0x10642880c70a02) (w 0xe52052c02910a9 0x161c12682c10aa6 0xd7c18d812f0d02 0x1ed433d88050cb6)) (q (w 0x16e422e85f3104e 0x33540048853109e 0x214401a8041014a 0xae42082f70056) (w 0x285201ac71b1179 0xef41b38827061a 0x14040ef856d031e 0x4c2f68855097a)))) (q (q (q (w 0x1a0c402884f0be2 0x215438d8311122a 0xc5401a88510bda 0x24429802b102e) (w 0x209a015c8410026 0x8ec3a240359186 0x1061af802903e2 0x29617b80350cda)) (q (w 0x48a020c2f70081 0xc54063c6230a4a 0x92400488530742 0x10441340a5814a) (w 0x31a020c0a506ce 0xd4162836706da 0x214c1d08315104e 0x2df433540358012))) (q (q (w 0xc5433680a5818e 0x31e00488530742 0x11a403280d10bd1 0x210433380db08b6) (w 0x11f206dc37706be 0x12ec038844910e2 0x42e0688065142a 0x8c07681e713c9)) (q (w 0x42c17981bb1382 0xa42e9802f0076 0x16dc1bb835f119a 0x17c406380db0cd2) (w 0x188c18888050d06 0x214402080350742 0x21040158835062a 0x10b2011c00910a6))))) (q (q (q (q (w 0x21545d38827054e 0x106a011c8510046 0x5a422d80fb029a 0xd7c5d583bd05be) (w 0xfd201ac391057a 0x141406684eb09de 0x1cac3c4804180c2 0x232c1c88827006a)) (q (w 0x215417b802b054e 0x2814427884101fe 0x214c1d08023062a 0x21fc5c240358012) (w 0x344030876f0b6e 0x21544208035100a 0x209a063c02301fe 0x214c18a80c709ea))) (q (q (w 0x51c13940c78012 0x272c16288cd075a 0x209c22d83bd0776 0x1cac3da876f06be) (w 0xd440280c710fa 0x3fc42a8a05109e 0x214c18a83a10046 0x64c17c40238012)) (q (w 0xe7c1ce8365077a 0xd615388051082 0x31e46682ab051d 0x150423783ff0881) (w 0x23a430e861b0832 0x1441f282ad0dca 0x7dc017405184fa 0x1be40ca80c700a2)))) (q (q (q (w 0x3b437f87010dba 0xeec0b681db04fa 0x23345068983077a 0x1c1c4284051873a) (w 0x3b41128ad7109e 0x31e1ce88cd1306 0x15e206dc95d0cf9 0xf9406d885100da)) (q (w 0x215405080c7005e 0x1441af836706c6 0xa9c402839f006a 0xd601588351082) (w 0x20d45d3899710a1 0x215401a88270056 0xab401b80be80a3 0x1bf42e283c10fb6))) (q (q (w 0x20141d289650d9a 0xdd419b803b00b2 0x1d2c00f884106f2 0x105c0e086a9091a) (w 0x190c09c8464806f 0x7fc23e859907e2 0x1be403280d90976 0xa7c11d80850e02)) (q (w 0xd641ab80f701da 0xe940a2841d13aa 0x29409185b70732 0x210401b866d0cd6) (w 0x209c0148023102e 0x12343a5801f006a 0x70401588350d52 0x14420b88510012)))))) (q (q (q (q (q (w 0x332c14787da8047 0x48c0a28665072e 0x1c0406c801f0e96 0xe9407686f901ee) (w 0x8c1af866d014a 0xac41a86a9091a 0x210402884170382 0x3644a588050702)) (q (w 0x3dc07687010df2 0x29409183a502aa 0x105c011835f0cda 0x209c3a5848d0d52) (w 0xac41a801f006a 0x8d2011c0510382 0x101c014c0ed1246 0x20145d380948057))) (q (q (w 0x21441bf88510d0a 0xbc057811c806b 0x814271846907c2 0x2e9c05340378e22) (w 0xd642a8851006a 0xcda028c62f09c5 0x7c02cc2330142 0x25601180859192)) (q (w 0x72417d4035806a 0xb82052c0350af6 0x2be54380b90aee 0xd430b8073014d) (w 0x2d3c38f80b2817f 0x17dc0fe861f01da 0x16dc01180350986 0xe941d183850cf6)))) (q (q (q (w 0x29438d40a7814e 0x29c40283a50746 0x240c534802c814b 0xcc12f86d101ee) (w 0x29446585cb015e 0x8c01a80bf0986 0xe941d183a10cca 0x2152016c0a7100a)) (q (w 0xd4011802d003a 0xd42e58926803b 0x2bf41a6402d8046 0x25426188cb04be) (w 0x8c00e8035169a 0xb400488530636 0x185c03980de814b 0x2841744073806a))) (q (q (w 0x1ed44138b5115ae 0x25442a80a5100a 0x8c01a801d169a 0x2ddc4cf407380e6) (w 0x7fc194881701ce 0x745a680a5100a 0x130c03985b703fa 0x244298023006a)) (q (w 0x23dc5bb83de814f 0x745a689990af6 0x130c03985b703fa 0x1c4201ac023006a) (w 0x6ec5bb825f123e 0xd43f880a70af6 0x294402801d169a 0x1cc2db8023012a))))) (q (q (q (q (w 0x19cc23c856a803b 0x20d464d8bbd0a1e 0x4c2bd88f70376 0xc5440b80730b6e) (w 0xc8c3f883250fb6 0x21540528805003a 0x244298023012a 0x3943264013805a)) (q (w 0x4e009884c803b 0x1e82011c2c30239 0x16c2016c67b06be 0x24a01aca5f0196) (w 0x2dc0744073812e 0x6b400289168127 0x11ac14d409583de 0x6dc161814a814b))) (q (q (w 0xb740a9806c814f 0x2ce0e489610766 0x13b205bc31b1685 0x181c20040bf86ba) (w 0xee441740c78d02 0x36e4f4806481b3 0x1de03c80770119 0x15b2046c4a5001d)) (q (w 0xea06fc4a3092e 0xf4411740e583ce 0x46008883a81cf 0x3a612083af0561) (w 0x202207dc4290b5d 0x3fe2d087f512c2 0x1ba085c00910b5 0xc4c40f406f8012)))) (q (q (q (w 0x6fa097c0091776 0x4e62c7803f0a1e 0x27a0a3c58f07a5 0x27e28e852102e2) (w 0x16520a5c0090b31 0x242c9414d8012 0x5b600487e282d3 0x21220b8c0091019)) (q (w 0x2428a418f8012 0x6b600485168323 0x21a20dfc0091079 0x2434a41c18012) (w 0x776004886483b7 0x21820fbc009103d 0x2434c42018012 0x92600487f88407))) (q (q (w 0xcf2126c0090d25 0x2463042678012 0x9ee0048c1684e7 0x2e9213ec0091869) (w 0x2421042878012 0xa4e0048292851f 0xe4a03ac00900e9 0x24607429f8012)) (q (w 0x203c18d81c08013 0xab60f98304854f 0x2a4430386090659 0x4a158c4070b0a) (w 0x149c00942c58a5e 0xb7e18d880685af 0x772170cbb90401 0xcac01a42e9877e)))))))) (q (q (q (q (q (q (q (w 0x30619580c0806b 0x179a17cc32711e9 0x1a3c07542fb8a02 0xc6284803081d7) (w 0x4a033c53300cd 0x114c009430d8896 0xc4e22180128623 0x4a193c4510025)) (q (w 0x155c009432d8aaa 0x4f609e8012866b 0x4a09bc1370025 0x4fc009433d889a) (w 0xd4664c8012827f 0x4a1aec5290025 0x14642ac40138a5a 0xd9628c845886c7))) (q (q (w 0x5200bc519002d 0x14642af40158a32 0x93e2dd824e86cf 0x1cc207dc7ad01f5) (w 0x192c04f436d898a 0x50e0268142813f 0x16d41ca800105b5 0x16d401440018b12)) (q (w 0xd562a983548053 0x19d2075c50501d5 0x3a1bac19b11a6 0x27644234391963e) (w 0x8042dc81dc8727 0x7e43c8835c872f 0xeb628488d0873f 0x1dbc211815d135d)))) (q (q (q (w 0x11cc5618ca106ba 0x33741ae43b3938e 0x4a1dcc9c71352 0x8021ddc2d718ca) (w 0x1a721dfc39d154e 0x1bfc2d28917079a 0xca43de43cb81ee 0x231c06a82ef05e6)) (q (w 0xb5a179c385166a 0x91c55343d18872 0x39e14080e6848f 0x254452a81e90129) (w 0x24d41cb41e98d36 0xa0608585b70526 0x15b2149c3d51555 0xcd41ae4397865a))) (q (q (w 0x109414643d3827a 0xf7e09f835c87ab 0xb5a1f2c1370025 0xcb416b43f5861a) (w 0x19220dc3270833 0x10862d681f1061a 0x4fa211c3110b59 0x4fe09b8423142a)) (q (w 0x1c2211c30d0b65 0x163c01e4429976e 0x1e92110c2210446 0x9c416b835d113e) (w 0x1caa111c6750cee 0x58c33d42718efe 0x10ae2f5806509da 0xb5a216ca850fc1))))) (q (q (q (q (w 0x13b4278856308e6 0xd742398bd6885f 0x10ce2178aaf0026 0x6c2220c00911d5) (w 0x80c13e867508f6 0x20620d8cccb06d6 0x332c221c10b062a 0x158c0854447825e)) (q (w 0x2b0c23d82d70cea 0xbbc27684f114be 0x843da4449860e 0x2b0c1dd8013029e) (w 0x112e06781ad04fa 0x11d41f88bd705ad 0x1ed433b842900ca 0x53e0688385029e))) (q (q (w 0x804395830d14bd 0x53c1dd843902fa 0x924225837f03ba 0x344067816d0642) (w 0x1e4a214c3070892 0xfcc52f44498716 0x10a2225c2ef09e2 0x42a214c39d1712)) (q (w 0x924224842905f6 0x184223816d0642 0x8aa226c38501b2 0x362227c03d02d2) (w 0x1f140a744298852 0x234c21486770406 0x92418381bf0cf6 0x19da0a7c16d0642)))) (q (q (q (w 0x18446984518406 0x11340a782fb0cf6 0x5b419082490892 0x10a20a7c061088e) (w 0x53c177844b070a 0x344177414f860e 0x11240a78a5f00ca 0xc1c0b683210492)) (q (w 0x332c085414f888e 0x86c0a5414f829e 0x234a0a5c63f0c8a 0x754676421b81a2) (w 0xbbc17680d100ca 0x111c1838a5f0b8a 0x24e43f04321829e 0x1cac0dd82e1064a))) (q (q (w 0x111c18385c505da 0xdfc1908061029e 0x6ec0d484d685c3 0x1d7a214c2e1070a) (w 0x5a4227822703ea 0xbec170837f007a 0xc1c223814f19da 0x10a4190806100c6)) (q (w 0x139422340619996 0x89e1f9833a82d3 0x13b2170c3230fe5 0xa0c3ea4321835a) (w 0xcee19287dc8507 0x1860a7816900c2 0xfe20a7c3250fad 0x224c00c825103b2)))))) (q (q (q (q (q (w 0x5a6067840b09e2 0xbc20ecc30d0775 0x89a128c4f11586 0x17940b44227819e) (w 0x80c46980d10642 0xd3a0b4c67b0cee 0x79c4c342f18a92 0x1f221fcc7e1103a)) (q (w 0x28140f3c81b03ce 0x115c07a83c507f2 0xd043a0807b04ea 0xfe61a785510aa6) (w 0x3d21cdc39b1059 0xe6c50283ab03ce 0x30ec03c8457078a 0x11d427883f90e7a))) (q (q (w 0xb5c1ae8ac31146 0x15442a9854705e2 0xdfc0928ccb069e 0x1860b480610cf6) (w 0x820b4c33d0831 0xa6413282d70ac6 0x6458081690226 0x19ec1bf81250cee)) (q (w 0x228c39b8b348043 0x844498bd705ae 0x19ec1bf81250cee 0x32942cf8c868043) (w 0x1f320f3c43918f2 0x79c16b8013030a 0xcc403c845683cf 0xeec038835d08ea)))) (q (q (q (w 0x79c44984f117ae 0x4942db86770042 0x1d5a010c67b06fe 0xa661bf81e798f2) (w 0x2834643800b1059 0x82198c5491712 0x80a010c0610532 0x171401083210436)) (q (w 0x8633d867700c2 0x1cac06885b70cdd 0x8601080618cf6 0x115c10dc19705ad) (w 0x4cc1a0801500f6 0x640318237033a 0x14040ef80d105f6 0xe5a00ccba70042))) (q (q (w 0x44c67980150962 0xbec11b819d0266 0x14040ef80d10032 0xee427440198042) (w 0xdfc19842998776 0x8428080190532 0xc86469867a8033 0x114219eccad1711)) (q (w 0x34400c83218642 0x67409980148033 0x271c1ae4015846e 0x16dc209419d8026) (w 0x8a200cc0190cf6 0x33c28486b30376 0x6603080210032 0x86278842f1635))))) (q (q (q (q (w 0x82030c29909d9 0x297c1c2830d0776 0x8a639e8b888043 0x645c480211949) (w 0x841ce8780846f 0x20b2010c019070a 0x37415b4299873a 0xe7407b86ff05d6)) (q (w 0xa0c5d883a50746 0x84198859b0532 0x297c22d8385046e 0xe2c17d837f0032) (w 0x13b2010c019071a 0xcf40ecc06103b2 0x6452f8385035a 0xc3410c42378042))) (q (q (w 0xfcc1c284f10776 0x8400c8a5f046e 0x641c2833c8433 0x332c010c2190042) (w 0xb5c2a388b48433 0x76427885e30766 0x8406783850362 0x1cf45c4801914be)) (q (w 0x16b211bc019070a 0xb5c009818508ca 0x80c5c485df061a 0xe1439e823715ee) (w 0x8de00c8a5f0432 0x46c18282130085 0x5ec50e8791136e 0x178c1d9819d05ae)))) (q (q (q (w 0xe140d881d909e2 0x297c11380cf071a 0xcac12b82190032 0xe1419e8021046e) (w 0x942021c0190432 0x8dc12b80430bbe 0x8411380cf070a 0x38200cc01914be)) (q (w 0x2a0437587e10386 0x28141ed857b0c0a 0x862bc8683119a 0x206c071890f1325) (w 0x84021c8090fbe 0x17ac13285b70e82 0x38c3be40218866 0x8440088130fae))) (q (q (w 0x46e07388aa8043 0x19ea0bdcaaf06b9 0x8600c86770042 0x227c5308abd0025) (w 0x10a0d8cbab0866 0x6c439e839b140a 0x2f5a010c0190042 0xd72021c35d033a)) (q (w 0x4dc56181d997ae 0x9c416b421387ca 0x84c45a854706ba 0x8601086770e56) (w 0x86616b8aaf098d 0x6c445a854706ba 0xbc4010c0190042 0x94658a8b88846f))))))) (q (w 0x1c042a24283955e 0x4b428f80c9156a 0x49c26587570a92 0x85c276856702ca) (w 0x51426a82831712 0x1cac33b8b890e7a 0x6411b80210cca 0x24f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,23576636269871960368021527),(3,19949194638162829280190482),(4,15704457327),(5,7584178267),(6,10403119255),(7,13825851550),(8,1080992566852034632),(9,13557252186),(10,6936818039963805515867),(11,878288799226093659),(12,16980287669),(13,118761551470749),(14,544978439556710439),(15,1024045),(16,5132043908952666166908888734965850),(17,1787965339506991138),(18,2877989335616702365714),(19,145140366901257),(20,33852800970086373971443736),(21,33852800970073179831910424),(22,76473265913202562736496690),(23,213310356422684),(24,574468561166168297214259200153),(25,216059135492124),(26,9334971336238478729369),(27,983041660133410375789801914388),(28,145138219417609),(29,217708402933788),(30,13423018121),(32,626468692572298988416612409497),(33,9482680419908867801178),(34,2877989338365145890834),(35,6107160601),(36,954852741670437013),(37,116560447037494),(40,382851052867067955),(41,224855228514332),(42,140754468872427),(43,62129655504975),(44,68725181349916),(45,15704498285),(46,220457182003228),(48,1053961074356207706),(50,13691617436),(51,3680006817038777239257711377067613293386104853),(52,222656339492894),(53,418868854232907805),(54,213312839983132),(55,102266796179538),(56,959373385405841557),(57,279253966913708051),(58,138550948331612),(59,8633918500242575319194),(62,138554572472344),(63,745503),(64,125239032658703183214094897747641415933970),(65,1067471873238196379),(66,1024085),(67,68725181661261),(68,11216124833512066236456),(69,59927142178848),(70,71939277558298949392384158),(71,878300893853974677),(72,1058458625998340115),(73,688320353508825310948975878162),(74,54836618126930404077610277265228496935),(76,873787398487720084),(78,131957100642413),(79,85232664893609171287957532),(80,31),(81,220457316237342),(82,37480832969676653485981724),(83,319784713688727582),(85,972894630990676130),(87,4021773059120744013853),(89,117270269123622415433613353),(91,66524010659885),(93,27808651527884943451717650),(95,76473229033234568840495257),(96,72846082571938719637774489),(97,959373384130699413),(98,7158151941202839290006),(99,26307444827),(100,215511863255070),(101,846777347407585433),(105,68726725189715),(106,116558635663509),(107,224855362748446),(108,12483231802),(109,8781713157804315213980),(111,1076484020496883872),(112,2877989338365145849879),(114,2804202367019250974748),(115,23576378033471526839533598),(116,72846562340409222574235817),(117,1139543211977121945),(118,213860246470686),(120,131952670646312),(121,1080992567657357396),(122,217708537167902),(123,215509513912350),(125,1071986469458370715),(126,15905824821),(127,8633886966795356438570),(128,752701397239825061232456826909),(130,8389492795),(132,8633977015148269445156),(133,1835128),(137,927844889882189994),(140,213859441066002),(141,2292184664362925192092011630706718),(142,218257487577106),(143,65289373781066162262687892),(144,216058464321554),(145,3431499767861028945948),(146,1139542662825025693),(147,5132043908952666166912189283369081),(148,32039928830569886855274521),(149,2878034383708946268188),(150,671775),(151,12215058489),(152,103366643802266),(153,103366643761311),(154,2877989342214577528862),(155,102814874558554),(156,72846082603476562755264665),(157,55617340003330373889319048),(158,102815008776282),(159,72846562344939210748944474),(160,8892344063958369771673),(161,62129789313063),(163,72845750562083235983335577),(164,1270046982769172501),(165,77380144857966262831612069),(166,16108036264),(167,900803496478572601),(173,2251582701816766806388228986699829),(175,123156108083349),(179,351306061917151256),(180,123708951257178),(181,2878007357162104569886),(182,10201530392),(183,7449755727),(184,12080578612),(185,85216312385589),(186,8301994212053134778540),(188,5503180825),(189,999898083524517978),(190,7584178250),(191,9445746394416664510616),(192,37782068178770153498198044),(196,213860716535842),(197,216059739791394),(199,14228062292),(200,119311240331416),(202,1297054836638056472),(203,131957100634294),(206,128656082157658),(207,9298014799895232462997),(208,67706893401418442776707220),(209,26106093614),(210,8892389092256921264297),(212,103916332425365),(214,123159866572952),(216,626465669814920000536294129754),(217,28714792440736857998065692),(218,1080993668712972455),(219,319780864592691218),(222,1765463285496799278),(223,13422755912),(224,16912449656),(227,1080992566852051016),(230,1957947),(231,14351918200906983030806),(233,8265100722256582443103),(235,8855491114255045263412),(236,9482639880914010849370),(237,17249042656),(238,16107110512),(239,972894630990749858),(240,3691323427),(243,16108044379),(244,99747227299177037052575779),(245,68722429771804),(246,123159530913974),(247,10846928735012546469922),(248,1085498367852109997),(251,12214796342),(252,8633932013241286017178),(253,1906771832616264286537480967405586),(254,62129655398479),(256,15704457322),(257,17248944352),(258,30789882716180),(261,8389361693),(263,1787975786813759543),(265,77681785904449778116436058),(266,918837140468916378),(267,131953610063935),(268,67103242202406211388899418),(269,1080992566986850394),(270,138550679928895),(271,1135006073419169900),(272,72844569826326987182211224),(273,140754468716634),(274,213862461562910),(275,959379434062127257),(276,12483739739),(280,1135023662652162068),(281,696399),(282,33852800970086374374096904),(283,5132043911673192041456266181279865),(286,1071985917353828522),(287,1237083),(290,15705309384),(291,4612167950321995841580),(292,11275272232),(293,1342104578082299938),(294,17249042672),(295,8389533803),(296,103366643630171),(297,486435492557193234),(298,901167),(299,959367338091905177),(302,68725584338968),(303,4575211414528438140956),(304,483375),(307,7859159752197920850084),(308,382843905034723349),(312,76473229019718273272873115),(313,819754098429460542),(315,9298239969427482067052),(316,2988723862498156331038),(317,16913399928),(318,1008923427942727861),(319,1342104577746755623),(320,15704457325),(323,98964436090941),(325,14315177831297999798312),(326,213862192996398),(327,12214796351),(328,8389058613),(329,128656552321223),(330,140754468511931),(331,9445872508402115494068),(332,131953878499391),(333,37480832969676653955743772),(334,72846340749793457857699976),(335,12215287865),(336,30789882634260),(339,138550545711161),(340,62129789820973),(342,7010591510957722460310),(343,138554572243006),(344,423378500771364888),(346,14499627259835474739218),(347,6693457639999320171137394142461970),(348,16108044511),(349,1080978823360118984),(354,122059347935322),(355,8670942609274748354716),(356,15705309366),(357,3136315825087020687397),(359,140754468823227),(362,68726658072629),(363,14899822682),(365,23576045938027306682605586),(367,123157382897721),(368,123156577591353),(369,102266661748788),(371,34156213174244984521736220),(372,131953610063929),(373,745494),(376,131957100298331),(377,76472380365899293970047128),(378,5704802340),(380,4464440851152645595156),(381,1013427027637010588),(382,22971509232241996432949276),(383,1058449279075770522),(385,9335119983615833448601),(388,3136257265096450080786),(389,100067638239284),(390,129206375243866),(391,6863008549512208138260),(392,129206240960602),(393,113813212455002),(400,139103254839452),(403,129206509461594),(406,123710025097306),(407,235231277369251942769885536290),(408,131957100331099),(410,123710024704090),(411,562992837327831068),(412,117572131562583103979651102),(413,123155503849529),(414,15033909339),(415,6693457639697236299200673411006531),(416,846779546498089130),(418,1486240109874995269),(420,16107651166),(422,3394583760614417858594),(424,873787398823305306),(426,598047),(430,14899429466),(433,15034212443),(434,1053955576127045723),(435,122609372217435),(436,46733002711075),(437,117111478722713),(438,1135017063367745556),(442,9445872508951267123353),(445,8389042221),(446,123158859563103),(447,139104395993269),(449,972894630655008921),(456,7600932352364429648023),(457,1080992567657341012),(458,23576045938032805247467550),(463,70730425444587573009924186),(467,167680623869980),(468,70729097265501268687995034),(469,925743),(470,117111747322009),(475,1769983380348567580),(477,111063157874778),(479,15704457275),(485,33249408048000926652645406),(488,14898905163),(489,123707608784986),(490,213862193021019),(491,1080992565509857332),(494,1053958873252429908),(495,999905782454829146),(497,7248076835),(498,111063225049178),(502,8670811988390464225443),(506,129207516110938),(507,5704925261),(509,1080973869248774229),(512,215510588022862),(513,5503574089),(514,138554572865608),(516,486422848375021603),(517,118761551470745),(518,6107603021),(519,13423403202),(520,51132995239957),(523,1024113),(525,129207717453914),(526,563001084470493213),(527,810731503931039768),(528,72846562344939210748952666),(529,1062978718434410586),(530,770095),(531,4563836963),(533,76473413581741750241296556),(534,1080992563630473240),(535,9482639880914614779994),(536,1058448729051619482),(541,68725181423645),(544,15704457289),(545,15033876537),(558,7584186447),(562,132507192090782),(575,76473265913203121821540508),(586,16913400032),(597,1513254010252525640),(607,100066833408057),(616,123157517598805),(620,4611938249145994944537),(621,270246767524896803),(631,76473229033234569377570969),(639,1135006073419169829),(645,68725584339003),(685,1053965470456520829),(686,8389091381),(692,1080992566852665416),(705,5503500323),(738,959370087005331609),(765,138554169589830),(775,8707921659766699942043),(785,68723637944349),(792,15704498268),(795,8892380105951139266720),(814,1071986469458518211),(823,14295400556),(845,876582),(846,876614),(850,9335115465171859439803),(852,47),(856,3252489),(858,579387977797812130688010534940),(866,119988027662287466500734994),(868,663631),(869,2367765),(881,9335110950575706284185),(882,7584178244),(883,3252517),(890,3219755),(895,3219787),(896,3219805),(899,139104396075233),(901,5503574038),(902,8301940156211544694937),(903,3252549),(906,3187019),(913,1135017065582338117),(917,139103993036956),(926,12483739711),(927,131953878499438),(931,8302034751047790207129),(933,1024077),(934,901151),(936,6107414559),(938,68725584134173),(939,901211),(942,10773384958046126833704),(944,7248125993),(945,15034122323),(951,139104060276917),(953,139104395993276),(954,12175328522440708546626),(963,72846340749794557503545480),(971,761933),(986,139104060137653),(990,11476992165),(994,745545),(1083,8389492789),(1084,8389533749),(1086,139104127639708),(1088,7584178270),(1093,696370),(1095,1071985916615409820),(1096,1139541013624758459),(1106,68726859587658),(1108,5704736823),(1109,62129789820970),(1110,138554572701748),(1111,6107602994),(1112,5704851492),(1114,12483739742),(1115,671823),(1116,3252519),(1118,925758),(1122,9298113875236864622660),(1124,8389304349),(1125,7583735853),(1126,647230),(1127,122608365781166),(1129,139104396091548),(1132,810737553594581141),(1134,925734),(1136,925766),(1139,414377900465627165),(1141,901193),(1142,770103),(1143,901175),(1147,7248453705),(1149,8389361717),(1151,6308905033),(1152,5704704053),(1156,62129588314185),(1157,123157383282747),(1158,66524413337636),(1160,1826923),(1162,876599),(1166,8389484580),(1168,876638),(1170,1564766),(1171,7248453709),(1172,7181344845),(1178,139104396083425),(1179,139104395993197),(1180,7584178212),(1181,6174711876),(1182,50583239802953),(1185,6308929558),(1190,6308929609),(1194,29140413947945),(1195,128657089052756),(1196,7382425641),(1200,7248191529),(1202,270367),(1208,15034024046),(1209,7181082669),(1210,1613932),(1217,901179),(1223,138554572243055),(1224,68727060938832),(1227,925769),(1229,8389353501),(1235,1139543212782231701),(1236,128656686538949),(1238,102266796671027),(1239,851282596235452572),(1240,1080980472224153708),(1242,132507057873052),(1247,138554572718134),(1252,131957302050973),(1254,855785096552431639),(1256,1085498367852232860),(1257,116561655218260),(1260,1053958868621434964),(1264,745542),(1265,562980743304069149),(1269,562980743303954461),(1271,138554572750906),(1272,1071985916682657955),(1273,122608164495519),(1279,15033876574),(1280,1080993668713267402),(1282,7584178238),(1286,770107),(1295,8560293671679284551816),(1298,98967321780281),(1299,5503410211),(1303,7181017129),(1304,5704826902),(1306,62129789599785),(1308,129205166956638),(1309,11953868503918762844229),(1312,6308716575),(1316,16107962479),(1317,7181156399),(1321,901187),(1322,79),(1329,1071986469458256035),(1332,50583239565331),(1334,837768498012176421),(1336,46734747705364),(1339,15705309295),(1340,1135017065582411858),(1344,1080992565509873716),(1347,46734747664413),(1351,6308405267),(1359,131955623321684),(1361,8389091373),(1362,8388976681),(1363,876606),(1366,851211119455780884),(1367,98966449619093),(1369,138554572243038),(1373,810733705035440277),(1377,13624737989),(1378,118761551651016),(1379,7382310947),(1381,112162871140533),(1396,423388948615307290),(1400,14497259589),(1401,9445818456959444754633),(1403,140754468823221),(1406,5503361059),(1408,8744810636617775857818),(1410,104466155413658),(1412,1067456478330593434),(1422,1062978718233223331),(1426,954870333856481429),(1434,1139515171880214698),(1443,925775),(1446,46733405388829),(1447,5704917069),(1448,7583948862),(1453,8389304397),(1456,698225990808482368784529850389),(1467,34088618926117),(1469,68725584338964),(1471,68725584339004),(1473,128654940954676),(1474,1139513522209980564),(1476,745534),(1481,88521290481813),(1486,1013427027838517396),(1491,139104395993275),(1493,139101912670395),(1496,7584047183),(1503,1139539911093215405),(1505,72846488553457668425375913),(1506,123709353566356),(1515,1157548814259364036),(1529,139104060276923),(1530,1080992567657201732),(1548,116560715472954),(1549,128657893859388),(1550,131955623329875),(1554,116560312819764),(1555,15033909342),(1561,138552223965370),(1564,131957099831356),(1571,138554169589871),(1576,1080992567658086484),(1588,128657088217150),(1589,138552693194835),(1596,16108044399),(1602,138551887888455),(1603,128655343566911),(1605,138550948364351),(1607,15704997982),(1608,15705301178),(1613,846777347407683748),(1617,138554572963924),(1618,16108044350),(1622,15033909311),(1623,16108044382),(1633,77379554490087311615918229),(1635,15705309278),(1637,123709353795737),(1638,109963645616191),(1640,102266662002749),(1641,102266662002780),(1645,102266661879860),(1652,116560715694164),(1654,92369178271801),(1655,79791760677940109869613080),(1657,10805797016),(1663,385065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464787 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc15b80910b59 0x17c414480c91472 0x132c3ab8549025a 0x2ec422d83430b36) (w 0x2eac4488b89042e 0x8dc01081270452 0xa3c00c82728043 0x2e2411140218042)) (q (w 0x2e9c39e86850a8e 0x672010c0210d1e 0x24627484ed155e 0x84280801905e2) (w 0x22d40d88130824f 0xc9c2a38335001e 0x13b4557801306ba 0x49c01085010032))) (q (q (w 0xbfc02f80aa82cb 0x2364055405f8e56 0x2abc02f8163070e 0x140411484ed00bf) (w 0x640b281270042 0x10ac584867a8157 0x5843b941279756 0x1a3c25e817f0aea)) (q (w 0x8601085010156 0xbc42748ac30435 0x30a055c0210a0a 0xc342178165963a) (w 0x2fc12182c6833b 0x1043958bab0a0a 0x2fe56282d68083 0x1cf445a85471712)))) (q (q (q (w 0x2ac01085050082 0x2ae56185b28083 0x1cac43e838f04c6 0x1040758020842f) (w 0x1ec4d4821a8083 0x9940618341002a 0x2eac21583ef0cf6 0x2f141d684e9019a)) (q (w 0x3ae02080210a0a 0x3ac10dc33100c1 0xd2a075c0210a0a 0xc3c4d683ab02ce) (w 0x1cac1af8bab077a 0x2f141d680a9019a 0xa7c405830b16a2 0x10407580f90032))) (q (q (w 0xc0c5f941678042 0x2ab43954229875a 0x26b45e280a9019a 0xa7c07581670452) (w 0x10401085050032 0x12f41ba857481d7 0x141402080eb0d1e 0x5c0b440218042)) (q (w 0x44c0998aaf173a 0x5e032826506b6 0x13c455788d90751 0x5e00b806308f6) (w 0x1ec0fc83991711 0x2e4c2b883670083 0x13c455788d900ee 0x19cc5d5829508f2))))) (q (q (q (q (w 0x8400c80170362 0x2c40540179392 0x1041b240639012 0x139c04788d90d4a) (w 0x19ec1c48019155e 0x2bf4070842c8083 0x10940e3816f07fe 0x1d5c17589e10996)) (q (w 0x10427840778a92 0x6c4031807707b2 0x5c33a867b0aca 0x86402140178032) (w 0xcc400c82970ac6 0x2bc403b4017802e 0x6400b809100c6 0x6c4109872a802f))) (q (q (w 0x2abc3374041859e 0x1042db889104a2 0x632021c0170032 0x111400780638762) (w 0x139c55d84310d4a 0x19ec1c48bab155e 0x1ee561860e80ef 0x2c7403d823f0131)) (q (w 0xe24278847f1586 0x5c02080430cf6 0x158c03b40418032 0x1de16785670aca) (w 0x16b203cc0791401 0x1e45c9800f01be 0x10c403b84e91586 0x840218041155e)))) (q (q (q (w 0x13b2020c019002e 0x10e1dd82d70ac6 0x10c561827103b1 0x2b0c00940438cee) (w 0x1de0b1815d09e2 0x2ac2788bd702f5 0xe3c43e82630cea 0x10e00c804300ee)) (q (w 0x2e244f084071999 0x5e02080170086 0x44a020c5490691 0x32ba021c67b0106) (w 0x2eac33983f1033a 0x4c2a3832d0086 0xa540108ac3017e 0x1e600b850509d2))) (q (q (w 0x79c18184ef02c9 0x13a45618bc500f2 0xcc203cc0170a0a 0x2b0c03c83bb042e) (w 0x645e284e9019a 0x6fa00bc0170a0a 0x49a03cc1dd132e 0x13a41f9805f155e)) (q (w 0x10d409d814c80bf 0x15b41498111021e 0x9ac258832d05ae 0x10ac021801504de) (w 0x8a406680c3024e 0x13b45d5867b00be 0x140427483ef07e6 0xd742a38348802b)))))) (q (q (q (q (q (w 0x1042768019155e 0x6400a821a8083 0x10e00b85010042 0x8e40d481b50371) (w 0xbec021872b10fa 0x13b402080cd0186 0x5428084e907de 0x5600c8021002e)) (q (w 0x24d200bc325083d 0x542788773134e 0x1062a482e28043 0xf6400a89370af1) (w 0xae411140158042 0x79c00a8203059e 0x8600a8203059e 0xd22021c019052d))) (q (q (w 0x5742788ac306fa 0x19dc33a887d02c6 0x8400a82030086 0x10e00a82448043) (w 0x17e09f813d08c9 0x23203dc30d0026 0x11dc11e8241081e 0x2aec274818d1586)) (q (w 0x6b40af8aaf011e 0xe42041c9f10186 0xd4c2078099094a 0x2b0c23b823d0482) (w 0x20c27684f1035a 0xe642f889f10cba 0xd8c03d8b890eae 0x19ec5d5838900f6)))) (q (q (q (w 0x5400c80430bb2 0xafc01640438042 0x33446988071052 0x5416f806109ce) (w 0x324416b402d8032 0x8401684f11586 0x540218061035a 0xb92016c0150216)) (q (w 0x29b406c87ff05be 0x223c314822b1216 0x2a40d68115022e 0x9b405584f109d2) (w 0x1dc1c789af04c6 0x1542ec867b06be 0x10c01080150032 0x5419e4021805a))) (q (q (w 0x74a010c0210086 0x4dc1908bab07e6 0xb600c854706ba 0x176433d807b1755) (w 0xd62021c2cf0406 0x1861908055826e 0x13c455788d9073d 0x2eac1c483f3075a)) (q (w 0x2494021801900c2 0x8600a8021005a 0x2784016cafd014d 0xa24403807f0996) (w 0xf340fd40438eae 0x10c5c440038006 0x860108019002a 0x20a41ae839d02e5))))) (q (q (q (q (w 0x846138547100e 0x8419e8019002a 0xff40b54015802a 0x861b9806c8033) (w 0x642011c2c10045 0x1241ef4043822e 0x124416b4061964a 0x4442b684790576)) (q (w 0xe1433d801500c2 0x2e140218197024a 0x15ec0dd82f105da 0x541c2867b0b6e) (w 0x12406a8b008087 0x211400588468093 0x774484818e8017 0x46a030c201037e))) (q (q (w 0x28142fa805702ee 0x23dc42240579102 0x70c4d880571072 0x97a041c57b0396) (w 0x2fd4261846d015e 0xe4c45883e704b6 0x75c18d80830022 0x22c416c8a70811b)) (q (w 0x1314041864d0022 0x1840eb808d0016 0x15ec45880108017 0x12619580488023) (w 0x2e143da81250086 0x314400881bb05da 0x54332800b070a 0x70c02b400b8686)))) (q (q (q (w 0x2764401857b0396 0x2fd4543825e8023 0x170c4238331183a 0x211c1f389b11252) (w 0x2c00a86651076 0x17d44848ce88087 0x2c00a80430ad2 0x3b403688f68087)) (q (w 0xeac26180a1150e 0x211464383e7119a 0x2c021883910be 0x2ddc14d400b802a) (w 0x20ec45883fb0f2e 0x211c1f38b4d1276 0x166c33280439076 0x202c1c286e280c3))) (q (q (w 0xc9418d87f70fc2 0x5400580610646 0x19fc4a6883a8107 0x154032408d908e) (w 0x1cb42a1845b1756 0x24ec3ab8a870146 0x211c3328c1d0806 0x23441d884707ce)) (q (w 0xe641d283a3177e 0x15600a800b0106 0x182021c2e90085 0x5400580550532) (w 0x177c18685ac80c3 0x1f8440580351712 0xc8c192831b0fee 0x260c2f8804300c2))))))) (q (q (q (q (q (q (w 0x54005859b0cca 0xd602a8299105a 0x1941ef813705fd 0xb5c18683111756) (w 0x1a0c2fb80348087 0x18600a89d280ab 0x3b4041c06d05cd 0x3a046cb47150e)) (q (w 0x130c046408f8862 0x32c395408d87ce 0x222a048c38505e6 0x3d404888010046) (w 0x204c26188b714a6 0x208a04cc015011a 0x17dc0308099011a 0xe8c1ce83a50732))) (q (q (w 0x15401a800b0742 0xb2c458400b80f2 0x12417640358c9a 0x20742bd81bb170a) (w 0x27242db838511de 0xa8c13c404998f2 0x18843a68b51169e 0x15663c8c690c3e)) (q (w 0x9e2030c8ab1089 0x130c30f807983fa 0x994032845b00c2 0xe941d18b35045a) (w 0x27242db80550732 0x5420a804918f2 0xad2024c7b50016 0x3b401b80b90162)))) (q (q (q (w 0xda405080c901ea 0x232c26185ff0bfa 0x1560798a810636 0x15a008c0111089) (w 0x15e49c864d0356 0x1d341518b4f00f1 0x4426186210c3e 0x39c553401180aa)) (q (w 0xb040e585530b42 0x2954445857b0d02 0x31e442f88471016 0xf8401140118022) (w 0xeac07a864d0af2 0x77463c845d0e9a 0x440c781710986 0xf52008c343082a))) (q (q (w 0x156017825f0a92 0x170457e834d015e 0x186261885f0b86 0x8cc1d580a10d69) (w 0x16e42e685cb015e 0xc6c1c980610986 0x2c008828107ae 0x460248665002a)) (q (w 0xd12024c2c10729 0x1c7c0be83310e2a 0x187c24184630956 0x1862fa86810dca) (w 0x182022c3e10089 0x31e439f84150b72 0x1844c1882a80c3 0x46008800b18f2))))) (q (q (q (q (w 0x6ec1078c9b1039 0xca030c57b0af2 0x5141f487f70ec2 0x16dc43e857900c2) (w 0x182407b80f50f6a 0x1860b783850142 0x4c44f9832d001d 0x1cac2f081370086)) (q (w 0x42021c3850f6a 0x5460e884700c2 0x1e63ab804280c3 0x24a030c01100c2) (w 0x28c436a80370586 0x28c07a89010c9a 0x28430480a701da 0xb201bc16f15fa))) (q (q (w 0xdc3a685850d52 0x3074030880b0636 0x205201bc015108e 0x2e2447683990122) (w 0x4402180150a92 0x1862fb80368087 0x1a041d584f30059 0xf8c01084da805b)) (q (w 0x8607680b3072a 0x200c3a6802d0b09 0x18401b80150086 0x10e0d781ee805b) (w 0x12ac51a864d11ba 0x1bc438f8083009e 0xeac1d0806901da 0x1d3426182330d06)))) (q (q (q (w 0xdc00584150107 0x1932016c02d00c2 0x8cc1d580f50046 0xde529874d0986) (w 0x18601685f703b9 0x1e603080790021 0xf3c2bc8461087d 0x29c011808d87c2)) (q (w 0x3d42618afd0c9a 0xeac5a380f70dfe 0x249a048c74d0eae 0x3dc076803300da) (w 0x442cd80908127 0x5c400a818f03ba 0xb6016806100f2 0xb340db808d0241))) (q (q (w 0x182407b864d0dfe 0x17dc261882d144e 0x2841a485490aa2 0x4400a8a9f0b36) (w 0x20c6744011805a 0x4439f8415002a 0xef2005c02d0016 0x2a008c3c10112)) (q (w 0x2e9c005402d86fe 0x1e61b0815a80c3 0x1a3c64785470445 0x20ca041c0610016) (w 0x14d447340898f8a 0x25cc017408d898a 0xa34048c08d081a 0x26411282548133)))))) (q (q (q (q (q (w 0x180466d807f0122 0x202415f882a8123 0x255c262864d0122 0x1840418015005a) (w 0xb0c1848050805b 0x18604d82b680a3 0x2e00587070059 0x210a016c2f50269)) (q (w 0x15a041c00b002a 0x215c3b1809d0552 0x2c42c8c791306 0xa3c3414057802a) (w 0x80c57b80568123 0xdc40340578016 0x15c42188591492 0x42a02bc0150016))) (q (q (w 0xe8c04940998016 0x28bc1174093874a 0x6f41e583950dea 0x2a9c4c186a9035e) (w 0x161432688ef0b0e 0x1d8c2a8855314ee 0x2760058857002a 0x1bc413f8a2f0129)) (q (w 0x1a41e586f50dfe 0x152404e40a3837a 0x2ba204ec00b198e 0x1932054c4e10292) (w 0x2a2055c18900a2 0x17643da40a9898a 0x15c04e81ed015f 0x210a058c00b002a)))) (q (q (q (w 0x5400580b109a2 0x19419383e48163 0xd6c1d8823b001e 0x1ec2188bab06b2) (w 0x1dba059c5d900be 0x2e6342854707ea 0x2e416f8079100d 0x20a42ec86851306)) (q (w 0x2c02b809d0166 0x2c65680830162 0x15c04e80b10166 0x2bc04e40798132) (w 0x1e4005833d00ae 0x72c208820480af 0x2342a480c70066 0x210c16f840d100e))) (q (q (w 0x1b642a480a88107 0x9a41f0890d023a 0x20c53484e109be 0x201c03f84c515fa) (w 0x15c00580791086 0x2e005810b002a 0x5616b831107bd 0x2324096801f066d)) (q (w 0x2c4078c2514aa 0x8c35480f480af 0x231452a817907c2 0x2c3f28c6b0c9a) (w 0x2d6c055802e8047 0x1e61b4837b0876 0x16621d837b00b1 0xb2011c0570046))))) (q (q (q (q (w 0xb600587fb09fe 0xb40ff80190281 0x193452a812d057a 0x31ac011805706d2) (w 0x1e400582a70016 0xd200cc0570636 0x2c635883f0e46 0x6602b801900b2)) (q (w 0x8e09b89b500bd 0xb6c0e4831d09b1 0x6dc19b84fd02d6 0x2bf409682bd0586) (w 0x1aa452a837b0c9a 0x4641f58426805b 0xd6029802f0e26 0x212a02bc31b1005))) (q (q (w 0xd202cc00b005a 0x278c01ac4cd099e 0x1d2c1bd80590c96 0x15c005884b082a) (w 0xe202bc0191006 0x944f186ad063e 0xd5419b80ed046a 0x133426785890c96)) (q (w 0x29541bd8407005a 0x212c41980398d52 0x15c00586171006 0x10ec02840198032) (w 0x1461b4864d06f6 0x1a6c5538285036d 0x1440e040578d3a 0x63c0b8800b0986)))) (q (q (q (w 0x10ec0e040518032 0x175412940598016 0x7042be80590612 0xb4c16182c1031e) (w 0x5c4028888b0016 0x217200cc019031e 0x201c03c80518016 0x6442140598032)) (q (w 0x16600c82df00b2 0x6602c80190215 0x22b44c7803710cd 0x22b418d80790016) (w 0x211a01bc0190016 0xdc401884b10f2 0x264201bc00b0032 0x16607b80c90d92))) (q (q (w 0x2c00c803704f5 0x1e5c12c81228033 0x2f201bc1570af6 0xf0c16181950d96) (w 0x714152895505ca 0xe8c525404d809a 0x2b1c0bb80a680f3 0x311c2fd86810d06)) (q (w 0x842041c00b0d52 0x22c102804d0206 0x1cec2eb8371054a 0x135430b80a101ae) (w 0x11ac52a86a9101e 0x166c3fd84ff0afa 0x4d4010404d8016 0x256434083c702ee)))))))) (q (q (q (q (q (q (q (w 0x263c2c288bd11ba 0x2954041804d10ce 0x6410f857d0d52 0x2c27f87fb101e) (w 0x1a0c1a3832e809b 0x15e43b0866b114a 0x1a0407f81e503c6 0x20243f38b830b0e)) (q (w 0xb543fa408380b6 0x1354041805b12c2 0x482041c04d0032 0x3dc4f0871d067e) (w 0xb3409681b701ae 0x1ac091408b8c96 0x334c6688041073a 0x2a943a5801909aa))) (q (q (w 0x1061a1804d0fce 0x17c03d8b0500c9 0x26d433683990a72 0xcdc0a283790c46) (w 0x29543f38aa50142 0x266c017405f8ffe 0x10402f406b8346 0x2c041804d115a)) (q (w 0x3b4145841c8083 0xdec05088fb066e 0xe401a802c80bf 0x72401cc9eb006b) (w 0x185c1bd84d500be 0x643a58a550d52 0xdec26a803880bf 0x1fdc0e4874b082e)))) (q (q (q (w 0x134020805f082e 0x7a405340398032 0x295407a88b90eae 0x1a0c0bb81bd0dfe) (w 0x311c43185fb0d02 0xaf400e40418016 0x76053858902d6 0x15ec2be81530149)) (q (w 0x70c15080b705ba 0x28400e404d8582 0x185c0268a550d52 0x76005859b101e) (w 0x5dc1d080490041 0x263c45e88dd0d02 0x2954020801d10ce 0x203c01c81ff0d52))) (q (q (w 0x4ac3a8401d8016 0x2a8c52a874b066e 0x1061b787548043 0x19b2024c01f00d5) (w 0x1a41bc86fd0202 0x13652a86a903d6 0xe9431183a70021 0x1d2c00f804d12ca)) (q (w 0x17e0ff80118d52 0x119407440838c2e 0x740418038811b 0x1d2c1bd80348073) (w 0x192c0164035882e 0x22b426a803513c6 0x2c00c801d0072 0xb619382c4803b))))) (q (q (q (q (w 0xeda01ac5db00f5 0x2c41840398baa 0x20e00587fa80f7 0x219a04cc00b107d) (w 0x2c425409d8016 0x29e00587e4814b 0x2082054c00b0381 0x2c0ed40ab8016)) (q (w 0x2c60058862815f 0x30ca059c00b0499 0x2c64540b78016 0x2f60058a788173) (w 0x311a05fc00b04f5 0x2c24a40c38016 0x32e0058ca28193 0x22b2066c00b131d))) (q (q (w 0x2c4df40df8016 0x39e005827681c3 0x1c8a074c00b18d5 0x2c0cf40eb8016) (w 0x3fe005836c81e7 0x1d2080c00b0809 0x2c10e40758016 0x43e00582ae8207)) (q (w 0x8c203ec00b00f9 0x2c2fd41118016 0x4560058c848227 0x2aca08bc00b13dd) (w 0x21e40ee400b8016 0x46e00e810a8233 0x7da08ec8ff037d 0x106c04741218522)))) (q (q (q (w 0x19aa047c3d30046 0x7405482870502 0x2bcc24f8146824b 0x2742093c4bd0282) (w 0x15d42b5819b0936 0x4ae232800f096a 0x47c2b7818501e5 0x4ce1d880ef0332)) (q (w 0x49c099808d0255 0x5844928358824f 0x12f40bf857502b2 0x132c2a48127023a) (w 0x140408e4127811e 0x23c2658549024e 0xc450f8746823b 0x12f42c7803f028e))) (q (q (w 0x36e0f880da8063 0x16b406d8ac30705 0x236232808d001e 0x61407d862d0ad9) (w 0x3bc0cc811f01e6 0x3f400c808d0762 0x14e401c80c6811b 0x23c2a488770cda)) (q (w 0x157409280d90236 0x740548171050e 0x740b880a90242 0x740b880a90232) (w 0x31e25e8138803b 0xcd40cc80ef00c5 0x167a031c431001e 0x1f1404c40db87a2)))))) (q (q (q (q (q (w 0x3ce05c8b8881df 0xac207dc1031711 0xb7c00e40fd86aa 0xc6c00e41198216) (w 0xc628280308237 0xd5407e85510051 0x640188801080e 0x46414f82f70c2e)) (q (w 0xc8c51280f90236 0x5e00e8017003a 0x157406c808d0239 0x6401885050152) (w 0x4640b883170492 0x110400b801d053e 0xa7c00c8031037e 0x7418b82490232))) (q (q (w 0x5b200cc01702e2 0x5c400e80190632 0x154c5204017802e 0xf4c20d800e8033) (w 0xa63ba8066803b 0x2fc00b811b01bd 0xc61688017802e 0x23608b86170021)) (q (w 0x1ae3548aa500d5 0x37e00b850103bd 0x98402b80450115 0x2954166812d07ee) (w 0x3a4022c64d144e 0x28ec2c44057814a 0xbe410482070afa 0x20a466587d5021a)))) (q (q (q (w 0x19b40aa841d02a2 0x3d40f5870f06f2 0x7c3a5808d0142 0x5c26a8a550d52) (w 0x7ac1ce86228117 0x7c045808d8032 0x232405081808117 0x22c0468c19104a)) (q (w 0x1c2045c01f0d52 0x5d45ce85dd14c6 0x5c16b8311061a 0x17c4061805700e3) (w 0x260c079854700a2 0x2e445e809d141a 0x5a02bc08b00f6 0x9743ec407b9996))) (q (q (w 0x23645780a48117 0x8205cc36b002d 0x222010c8290082 0x1dc032404184ba) (w 0x171412b80b703aa 0xcec03bc01706d6 0x1d8c022408980ae 0x8404488291086)) (q (w 0xb8402b408980a2 0xc8c04140898112 0xbec1598220816f 0x77c00d81f303a2) (w 0x6e00b8ccb0a02 0x1f5400c8a550055 0x185c02b83250d52 0x332c0ff801b029e))))) (q (q (q (q (w 0x22400b8057060e 0x3ce05081ea8033 0x7c419810d9192 0x464050802a8233) (w 0x3e406086a914aa 0x640ff80890c2e 0x2a8c086402b802e 0x15c19287d50fb2)) (q (w 0x28c200cc0190056 0x45452a83550002 0x332c06080a50132 0x7fc00c8325014e) (w 0x5c04482f700ae 0x41446480388033 0x1aa43f587ef01ee 0x15c52a83230142))) (q (q (w 0x64676807b016e 0x15a00cc0570112 0x332c097402b8886 0x11440a4089802e) (w 0x15c18a88110096 0x64015c02b0112 0x31400b401980ae 0x5c23b827c8097)) (q (w 0x32c26180448113 0xcb418982c4808b 0x1440108076818b 0x45a010c0171996) (w 0xac0108019008a 0xc9403e402180ae 0x15c01080190057 0x2dc19180f08043)))) (q (q (q (w 0x6602b80190042 0xd7c56580351835 0xb2010c0170032 0xec4342800f0a8e) (w 0x6401183590732 0x11652a8246805b 0xbfc56585db0845 0x12c21040578486)) (q (w 0xb2025c3110b52 0x6401184310042 0x5c0e883ec80ef 0x1dc2ad801681e3) (w 0x12a082c0170666 0x1a0c16281870be2 0xd641cc88cf076a 0x8c010835b0262))) (q (q (w 0x8c02b40218032 0x64010804b802e 0x24743cb82fc80af 0x215c18a83a10812) (w 0x18c41bc83771032 0x15c018805b0cd6 0x18a082c1ff020a 0x1932031c0230836)) (q (w 0x7c06982fd0356 0x55c01b8b5b0af6 0xc402d866b0c62 0x6408281ff00c6) (w 0x8c06280c680c7 0xfc14e870d00ca 0x31600b858f0666 0x143c25e8975086d))))))) (q (q (q (q (q (q (w 0x31402d858f007e 0x85201fc019020a 0x8c009801d061a 0x3943264013802e) (w 0xf9c1f082591026 0x55c2bc80d30212 0x18c401b853b0cd6 0x64009805b0cd6)) (q (w 0x414031803f018b 0x5041fe869c807f 0x24f4543805480c7 0x24a42bc85c301d2) (w 0x2c4031809901d6 0x1446658013014a 0xfe00b8019007e 0x3e4031c25d1085))) (q (q (w 0x5c01f836b018f 0x52c2f8897081cb 0x2b2c33580890b6e 0x6412b85c506be) (w 0xfc07c8063002e 0x27fa031c0e5015e 0xfc03180898a92 0x7c18a804c80c7)) (q (w 0x3e412e881500fe 0x332c06081ff0c2e 0x2be031803f002e 0x5c66580f90081) (w 0x10601f8063015e 0x30407d406380a2 0x5c0318041007e 0x13142a480bc815f)))) (q (q (q (w 0x2bc00b8ccb014a 0xfe01f804100c6 0x5c19580770ab5 0x10402b82c88083) (w 0x17141138aca8083 0x22406380170032 0x18e1bc81ea80af 0x20da02bc0570081)) (q (w 0x10602b80410f8a 0x19ac0ab801f01e5 0x15e00c808f00b6 0xd7c01184310059) (w 0x6402b866d0c62 0x206a02bc041005b 0x14f401d820f008a 0x34c3cb8579003e))) (q (q (w 0x64009805b07ba 0x22400986308113 0x15c05c80898032 0x1fba057c041007e) (w 0x1ae299853700d6 0x18a05cc07f03d5 0x19b45c48377074a 0x102a05ec06b00c7)) (q (w 0x2f400b80410a1e 0x1602057c03f015e 0x2b0c23d85b300b6 0x1ef456584eb07b2) (w 0x141412b85c50376 0x2f400b8019019e 0x2bc020803f00ae 0x5c665804080af))))) (q (q (q (q (w 0x1a0c0ca8338817b 0xbc1d088ed0dc2 0x205400f807f00ba 0x3e429985390a6e) (w 0x12fc02080c500c6 0x2f401f80af00ae 0x1ec02bc0510083 0x2b1c12583ca815f)) (q (w 0x54405880c30786 0xd0c2a1808f02ae 0x3dc38086f50032 0x6ac106408f8d52) (w 0x25c1f080250d8a 0xc405281111276 0xbac04d82da804b 0x1ab40138025011e))) (q (q (w 0x3b407a83f70c9a 0x3a435488b7025a 0x3e400c834305ee 0x152012c415014a) (w 0x4c0588929145e 0xf8400340278032 0x9c088893b00e6 0x78405280f9169a)) (q (w 0x2dc04180250156 0x9408180fb0062 0xfc05b808300ae 0x9a003c041015e) (w 0x96074893d150e 0x2a3c16d4027814a 0x2e242a482eb0746 0x9c03f80ff0466)))) (q (q (q (w 0x26407580f905ee 0x940414027814a 0x40c5c480a50132 0x1c0758051004e) (w 0x10404180af014a 0xca400b4007807e 0x9e1c08016804b 0x5a01fc2ef002d)) (q (w 0x34400b404185da 0x15e565801680ab 0x5a039c267002d 0xc417e408f834a) (w 0x5e06080168063 0xcda04bc0070191 0x26e05080998baa 0x1ec06582331192))) (q (q (w 0x3ca04bc097000e 0x25c335837706f2 0x2ae0d58030812f 0x142057c24f1089) (w 0x161a03dc09700f6 0x22e432680cd0086 0x8cc05083ab01ea 0xbdc04e81ff01d2)) (q (w 0x25c003807b014a 0xf9c2bb8cee817b 0x3b4358806d150e 0x3a411980a101ea) (w 0x2dc04182ab0756 0x29404e80f9017a 0x1b604b800700f6 0x161c2bd81a703dd)))))) (q (q (q (q (q (w 0xbdc04b8007019a 0x39a041c1ff00da 0x3d445c8083019a 0x3a445b83ab0142) (w 0x1b4003809d00f6 0x40c45e406d812e 0x1c04b806d013a 0xd6402a81a0800f)) (q (w 0xd4011805700ca 0x640038013011e 0x196015801080ab 0x16c0ff800700aa) (w 0x53c00d87dc80db 0xbdc192854901fa 0x1c02f8307025e 0xc94008405f80da))) (q (q (w 0x1c02f80648023 0xda02fc5c903fe 0xc40d5864d0996 0x55c3cb801f0af6) (w 0x7fc26a86690cd6 0x10f404f403180be 0x1c00887d880bf 0x6400980768023)) (q (w 0x19c245805e80cb 0x160c326871d0db6 0x204029805d000a 0x137c33480ad08d6) (w 0x2dfc04588c906ee 0xd0c265853316f6 0x82002c0070032 0x86009804b00ca)))) (q (q (q (w 0x6430b8011000a 0x16018859b03fe 0x250c1d781f51399 0x540648547003a) (w 0x5600c80f1004a 0x19a405088b70131 0x12e06588c90986 0xbc373875d039d)) (q (w 0x26c33583770076 0x5407080e30e16 0x232402585330a76 0x1f401580cb0986) (w 0xc40ff8007000a 0x15ec055864c800b 0x55c0698087003e 0x19a43358011002b))) (q (q (w 0x1402d803103fe 0x30e400a86688023 0x16c0088617015e 0x1601881ff000a) (w 0x1b6c5b083c90051 0x11ac029805d0e3a 0xde41bb8b7b0cd2 0x641a1866d09be)) (q (w 0x102008c4c50a66 0xd643de80730602 0xd4011805706b6 0x14dc3548048802b) (w 0x18c00c8005002a 0x8e00c8005002a 0x4a2010c0210031 0x1f643f7874b00d6))))) (q (q (q (q (w 0x8c01084cb0022 0x462cd8005000e 0xd5c080802705f5 0x188c0aa839905f2) (w 0x48c02681450326 0x643a5801f082e 0x8626a800700fa 0x7c010820b005d)) (q (w 0x9d452a80ed0e96 0x33b4064801d0482 0x1400380190142 0xdc334401d8022) (w 0x21406540218cd6 0x2ea00ec011003a 0x1bfc21e804f0a6e 0x374200800303f6))) (q (q (w 0x15244f088b70746 0x641a18b8905d6 0x1f42cd80470996 0xe00e80070022) (w 0xc02d84d50041 0x215c02288428023 0x7602d866b06ee 0x215c00e89291085)) (q (w 0xb4044401d8006 0x160028011003a 0x19ac29c83770171 0x14001805b0cd2) (w 0x229402c885e800b 0x2e41a283a50746 0x1c5463c8caf194a 0x15e43cb8033005e)))) (q (q (q (w 0x30e43348157003e 0xe001805b000a 0x1600c80550029 0x3bc2a48a3901bd) (w 0xc002801900a2 0x2a9c0bb80a2800b 0x161c354811314aa 0xd0c06188ef0d02)) (q (w 0xc00280b10032 0xc06187568023 0x13b2002c0050022 0x1c00c83d31986) (w 0x14408a85010a92 0x2cc47086810a8e 0xc002809d019a 0x460018050800b))) (q (q (w 0xd0c5c4806105d5 0x35c326871d0032 0x1fc2cd86a914aa 0x64009840d098a) (w 0xc00280a50022 0x2d427b81068023 0x43c0a180930326 0x33447088dd14aa)) (q (w 0xc94008809d0016 0x1c0538005014a 0x23404a400b8006 0x245434d80c30086) (w 0x1bc408981bd0dfe 0x2484553817700d2 0x2c52a80b100f2 0x1382008c003000a))))))))) (q (q (q (q (w 0x2d41e585a50a36 0x2b1c0d9827f0316 0x5dc37a8011145e 0x29544908aa7037a) (w 0xd0c08980c30d36 0x2c403c89290032 0x29400380a70016 0x2a4001c003000a)) (q (w 0x1e00183be800b 0x1c2005c0030215 0x465068547039a 0xc06c80070016) (w 0xc06c839d1712 0x154c00084fc8033 0x6fc2038a55141a 0x3e40ff82f7002e))) (q (q (w 0x130c03780030986 0x640c7800b01b2 0x142c06c40018006 0x5e0028003031e) (w 0x940c182ad06a1 0x26d40ae803e803b 0x3400e800f1786 0xb5c1ae831101aa)) (q (w 0x163c25e80250836 0x743c3800e8043 0xc44679800d0c6e 0x9420d82d706ba) (w 0x151c010803d0322 0x2c06c8007141a 0xc00c8001002e 0x445481f68003)))) (q (q (q (w 0xc06c8019031e 0x154c2a880f68003 0x2a9429e8033141a 0x1d40028b5b19fe) (w 0x63a006c00301b2 0x364003800d0022 0xc00082490016 0xc06c839d1712)) (q (w 0x6c47581be8003 0x240488003004a 0xc000800b0026 0xa0406d8200800f) (w 0x80448880030012 0xc0008007002a 0xc009810a800f 0x2e00f80048013))) (q (q (w 0x1429d853d0065 0x140c7800b0c62 0x1e407b400b8006 0x8040508a550016) (w 0xc00380010012 0x1e05080f68003 0x1a004c0050072 0x1429c85370066)) (q (w 0x19b41bc8008800f 0x181c30480070cd2 0x43ab8005003e 0x400180be8003) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u127 := (R u63 Z3211 63)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,(R u51 Z1749 51),(R u63 (R u51 Z2817 51) 63)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u7 Z1124 7),(R u7 Z1965 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z535,(R u123 Z1355 123),Z2260,Z3555⟩,⟨(R u71 Z723 71),Z1512,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4075,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z998,Z1828,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z396 65),(R u32 Z1168 32),(R u71 Z2003 71),Z3320⟩,⟨Z577,(R u32 Z1392 32),(R (R Z2301 u61 61) u173 173),Z3690⟩,⟨(R Z790 u96 96),(R u63 (R u32 Z1541 32) 63),(R (R (R Z2722 u49 49) u61 61) u181 181),Z3982⟩⟩,⟨⟨⟨Z188,Z4114,Z188,Z188⟩,Z1045,(R Z1878 u5 5),Z2907⟩,⟨Z450,(R u57 Z1225 57),Z2060,Z3384⟩,⟨(R Z627 u69 69),(R Z1427 u96 96),(R Z2352 u48 48),Z3866⟩,⟨(R u50 Z852 50),(R (R (R u32 Z1612 32) u64 64) u160 160),(R u50 Z2759 50),Z4006⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4159,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z3095⟩,⟨(R u43 Z481 43),(R (R Z1293 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3472⟩,⟨(R u70 Z673 70),(R u32 Z1482 32),Z2466,Z3934⟩,⟨Z900,(R u50 Z1701 50),Z2788,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,Z963,(R u51 (R u43 Z1760 43) 51),(R u63 (R u51 Z2824 51) 63)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u7 Z1130 7),(R u7 Z1974 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1376 32),Z2264,Z3613⟩,⟨(R u71 Z730 71),Z1517,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R Z3964 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1841,Z2890⟩,⟨Z421,(R u32 Z1178 32),Z2023,Z3326⟩,⟨(R Z601 u5 5),Z1403,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3743⟩,⟨(R u1 Z798 1),(R u63 Z1549 63),Z2736,Z3986⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4120,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,Z1884,Z2911⟩,⟨Z457,(R u57 Z1232 57),(R u57 Z2074 57),Z3390⟩,⟨(R u6 Z638 6),(R (R Z1450 u61 61) u157 157),(R u63 (R u43 Z2394 43) 63),Z3902⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),(R u50 Z2764 50),Z4010⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4165,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z495,Z1312,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3495⟩,⟨(R u7 Z691 7),Z1487,Z2481,Z3942⟩,⟨(R u51 Z911 51),(R u50 Z1710 50),(R Z2801 u114 114),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z977 u52 52) u148 148),(R (R Z1797 u107 107) u115 115),(R (R Z2854 u115 115) u127 127)⟩,⟨Z368,(R u71 Z1146 71),(R u71 Z1988 71),Z3307⟩,⟨Z565,(R u32 Z1380 32),Z2268,Z3639⟩,⟨(R u32 Z745 32),(R Z1529 u96 96),Z2693,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4088,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),Z1848,Z2897⟩,⟨Z431,Z1196,Z2042,Z3353⟩,⟨Z610,Z1411,Z2334,Z3756⟩,⟨(R u1 Z809 1),Z1572,(R Z2750 u125 125),Z3992⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4136,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),Z1892,(R (R u123 (R (R Z3050 u107 107) u115 115) 123) u127 127)⟩,⟨Z466,Z1269,(R u57 Z2081 57),Z3424⟩,⟨(R u6 Z648 6),Z1457,(R u63 (R u43 Z2399 43) 63),Z3910⟩,⟨Z873,(R u65 Z1670 65),Z2768,Z4016⟩⟩,⟨⟨(R u71 Z308 71),(R u70 Z1103 70),(R u70 Z1935 70),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z522 u107 107),(R (R Z1319 u89 89) u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3505⟩,⟨(R u7 Z701 7),(R u32 Z1492 32),(R Z2485 u110 110),Z3946⟩,⟨Z925,Z1724,Z2806,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4069 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,Z986,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2862⟩,⟨(R u1 Z379 1),(R u71 Z1155 71),(R u71 Z1997 71),(R (R Z3315 u96 96) u127 127)⟩,⟨Z570,(R u32 Z1387 32),Z2276,Z3665⟩,⟨Z772,Z1534,(R (R Z2697 u114 114) u115 115),Z3976⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4108,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1037,Z1852,Z2903⟩,⟨Z440,(R Z1214 u96 96),Z2049,Z3376⟩,⟨Z618,Z1421,Z2339,Z3816⟩,⟨(R (R Z840 u89 89) u113 113),(R (R u32 Z1608 32) u160 160),(R u50 Z2754 50),Z3998⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4143 u48 48),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),(R Z1904 u69 69),(R u123 Z3085 123)⟩,⟨Z474,Z1277,Z2124,Z3445⟩,⟨(R u70 Z661 70),(R (R Z1477 u89 89) u125 125),(R (R Z2429 u107 107) u127 127),Z3922⟩,⟨(R Z894 u114 114),Z1693,Z2781,Z4021⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1116 7),(R u70 Z1947 70),(R (R Z3208 u110 110) u125 125)⟩,⟨Z527,(R (R Z1344 u59 59) u155 155),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3545⟩,⟨(R Z709 u143 143),(R u32 Z1497 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3951⟩,⟨(R Z948 u115 115),(R Z1744 u114 114),(R u51 Z2812 51),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4052,(R u1 Z16 1),(R u1 Z16 1)⟩,Z953,(R u43 Z1751 43),(R u63 Z2820 63)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u7 Z1126 7),(R u7 Z1967 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z538,(R u123 Z1368 123),Z2261,Z3557⟩,⟨(R u71 Z726 71),Z1513,(R u51 Z2613 51),Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4078,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z999,Z1836,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z399 65),(R u32 Z1172 32),(R u71 Z2004 71),Z3321⟩,⟨Z578,(R u32 Z1393 32),(R (R Z2302 u61 61) u173 173),Z3691⟩,⟨(R Z791 u96 96),(R u63 (R u32 Z1543 32) 63),(R (R (R Z2725 u49 49) u61 61) u181 181),Z3983⟩⟩,⟨⟨⟨Z189,(R Z4115 u48 48),Z189,Z189⟩,Z1048,Z1880,Z2908⟩,⟨Z451,(R u57 Z1226 57),(R u57 (R u43 Z2067 43) 57),Z3385⟩,⟨(R Z628 u69 69),Z1428,(R Z2353 u48 48),Z3868⟩,⟨(R u50 Z854 50),(R (R (R u32 Z1613 32) u64 64) u160 160),(R u50 Z2760 50),Z4007⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4160,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u6 Z1918 6),(R Z3104 u122 122)⟩,⟨(R u43 Z484 43),(R (R Z1294 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488⟩,⟨(R u70 Z676 70),(R u32 Z1483 32),Z2467,Z3936⟩,⟨(R u51 Z902 51),Z1704,Z2793,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z973 u52 52) u148 148),(R u51 (R u43 Z1763 43) 51),Z2835⟩,⟨(R u71 (R u70 Z343 70) 71),(R u71 Z1139 71),(R u7 Z1976 7),Z3301⟩,⟨(R (R Z552 u44 44) u140 140),Z1377,Z2265,Z3632⟩,⟨(R u71 Z732 71),Z1525,Z2690,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,Z1842,Z2891⟩,⟨Z424,(R u32 Z1181 32),(R Z2033 u48 48),Z3328⟩,⟨(R Z602 u5 5),Z1404,(R (R Z2326 u110 110) u125 125),Z3745⟩,⟨(R u1 Z800 1),(R u63 Z1550 63),Z2742,Z3987⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4121,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1060 6),Z1886,(R u57 Z2928 57)⟩,⟨Z459,(R u57 Z1234 57),(R u57 (R u43 Z2076 43) 57),Z3413⟩,⟨(R u6 Z642 6),(R (R Z1451 u61 61) u157 157),(R u43 Z2395 43),Z3904⟩,⟨(R u50 Z863 50),(R u1 Z1649 1),(R u50 Z2765 50),Z4011⟩⟩,⟨⟨(R u71 Z301 71),(R u70 Z1099 70),(R u6 Z1924 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z501,(R Z1316 u89 89),(R (R Z2165 u105 105) u110 110),Z3498⟩,⟨(R u7 Z694 7),Z1488,(R Z2482 u110 110),Z3943⟩,⟨(R u51 Z913 51),(R Z1715 u2 2),(R Z2802 u114 114),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R (R Z1798 u107 107) u115 115),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u1 Z370 1),(R u71 Z1150 71),(R u71 Z1991 71),(R (R Z3312 u96 96) u127 127)⟩,⟨Z567,(R u32 Z1381 32),Z2269,Z3641⟩,⟨(R u32 Z751 32),(R Z1530 u96 96),(R (R Z2694 u114 114) u115 115),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z1849,Z2898⟩,⟨Z433,Z1202,Z2043,Z3372⟩,⟨Z612,Z1415,Z2335,Z3810⟩,⟨(R u65 Z821 65),(R (R Z1584 u96 96) u127 127),(R (R Z2751 u113 113) u125 125),Z3993⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z4137,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1069 6),Z1895,Z3052⟩,⟨Z468,Z1271,(R u57 Z2083 57),Z3425⟩,⟨(R u6 Z650 6),Z1462,(R u63 (R u43 Z2401 43) 63),Z3912⟩,⟨Z876,(R u65 Z1673 65),(R u50 Z2770 50),Z4017⟩⟩,⟨⟨(R u71 Z309 71),Z1105,(R u70 Z1938 70),Z3199⟩,⟨(R Z524 u107 107),(R (R Z1320 u89 89) u122 122),(R u43 Z2181 43),Z3517⟩,⟨(R u7 Z703 7),(R u32 Z1493 32),Z2486,Z3948⟩,⟨Z926,Z1730,(R u51 Z2807 51),(R Z4040 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2863⟩,⟨(R u1 Z382 1),(R u71 Z1156 71),(R u71 Z1999 71),Z3317⟩,⟨Z574,(R u32 Z1388 32),Z2278,Z3668⟩,⟨Z778,(R u32 Z1535 32),Z2700,Z3979⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4109,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1039,(R Z1874 u5 5),Z2904⟩,⟨(R Z442 u2 2),(R Z1215 u96 96),Z2051,Z3378⟩,⟨Z619,(R Z1422 u96 96),Z2346,Z3817⟩,⟨Z845,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2755,(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4144 u48 48),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),Z1905,(R u123 Z3086 123)⟩,⟨Z477,Z1286,Z2126,Z3446⟩,⟨(R u70 Z664 70),(R (R Z1479 u89 89) u125 125),(R (R Z2431 u107 107) u127 127),(R Z3924 u48 48)⟩,⟨(R Z896 u114 114),(R u50 Z1696 50),Z2782,Z4023⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1118 7),(R u70 Z1950 70),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z528,(R (R Z1345 u59 59) u155 155),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3546⟩,⟨(R u71 Z714 71),Z1499,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3952⟩,⟨(R Z949 u115 115),(R Z1745 u114 114),(R u51 Z2813 51),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4054,(R u1 Z17 1),(R u1 Z17 1)⟩,Z954,(R u51 Z1752 51),(R u63 Z2821 63)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u7 Z1127 7),(R u7 Z1968 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z539,(R Z1369 u89 89),Z2262,Z3560⟩,⟨(R u71 Z727 71),Z1514,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3962⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,Z1000,Z1837,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z405 65),(R u32 Z1174 32),Z2005,Z3322⟩,⟨Z579,(R u32 Z1394 32),Z2317,Z3696⟩,⟨Z792,(R u63 (R u32 Z1544 32) 63),(R (R (R Z2726 u49 49) u61 61) u181 181),Z3984⟩⟩,⟨⟨⟨Z190,Z4118,Z190,Z190⟩,(R Z1051 u69 69),Z1881,Z2909⟩,⟨Z453,(R u57 Z1229 57),(R u57 Z2070 57),Z3386⟩,⟨Z633,Z1429,(R Z2355 u48 48),Z3897⟩,⟨Z856,Z1640,Z2761,Z4008⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4162,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R u6 Z1920 6),Z3158⟩,⟨(R u43 Z490 43),(R (R Z1295 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3489⟩,⟨(R Z682 u110 110),(R u32 Z1484 32),Z2478,Z3940⟩,⟨(R u51 Z905 51),(R u50 Z1705 50),Z2794,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z975 u52 52) u148 148),Z1773,Z2836⟩,⟨(R u71 (R u70 Z344 70) 71),(R u71 Z1142 71),(R u7 Z1977 7),Z3302⟩,⟨(R (R Z553 u44 44) u140 140),Z1378,Z2266,Z3633⟩,⟨Z735,Z1526,Z2691,Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,Z1846,Z2893⟩,⟨Z425,Z1186,(R Z2035 u48 48),Z3351⟩,⟨(R Z605 u5 5),Z1409,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3746⟩,⟨(R u1 Z804 1),(R u63 Z1553 63),(R (R Z2747 u113 113) u125 125),Z3988⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4132 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1889,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z460,(R u57 Z1235 57),(R u57 (R u43 Z2078 43) 57),Z3415⟩,⟨(R u6 Z644 6),(R (R Z1452 u61 61) u157 157),(R u63 Z2396 63),Z3906⟩,⟨(R Z866 u2 2),(R u1 Z1653 1),(R u50 Z2766 50),Z4012⟩⟩,⟨⟨(R u71 Z302 71),(R u70 Z1100 70),(R u6 Z1925 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z503,(R (R Z1317 u89 89) u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3500⟩,⟨(R u7 Z695 7),Z1490,(R Z2483 u110 110),Z3944⟩,⟨(R u51 Z916 51),Z1720,(R Z2804 u114 114),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,Z1799,(R (R Z2858 u115 115) u127 127)⟩,⟨(R u1 Z373 1),(R u71 Z1152 71),(R u71 Z1993 71),(R (R Z3313 u96 96) u127 127)⟩,⟨Z568,(R u32 Z1382 32),(R Z2273 u107 107),Z3661⟩,⟨(R Z761 u48 48),(R Z1531 u96 96),(R (R Z2695 u114 114) u115 115),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,Z1850,Z2899⟩,⟨Z434,(R Z1210 u96 96),Z2045,Z3373⟩,⟨Z613,Z1416,Z2336,Z3811⟩,⟨(R u65 Z824 65),(R (R Z1585 u96 96) u127 127),(R (R Z2752 u113 113) u125 125),Z3994⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4138,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R u123 Z3083 123)⟩,⟨Z469,Z1274,Z2117,Z3427⟩,⟨(R u6 Z651 6),Z1468,Z2410,Z3916⟩,⟨Z882,(R u65 Z1679 65),(R u50 Z2771 50),Z4018⟩⟩,⟨⟨(R u71 Z310 71),Z1110,(R u70 Z1941 70),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R Z525 u107 107),(R Z1321 u122 122),(R u43 Z2183 43),Z3519⟩,⟨(R u7 Z704 7),(R u32 Z1494 32),(R Z2487 u110 110),Z3949⟩,⟨Z929,(R Z1742 u114 114),(R u63 Z2808 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4073,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z994,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2869⟩,⟨(R u1 Z383 1),Z1158,(R u71 Z2000 71),Z3318⟩,⟨Z575,Z1390,(R (R Z2297 u61 61) u173 173),Z3670⟩,⟨(R Z786 u96 96),(R u63 (R u32 Z1538 32) 63),Z2703,Z3980⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4110,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1041,(R Z1875 u5 5),Z2905⟩,⟨(R Z443 u2 2),(R u57 Z1220 57),Z2054,Z3380⟩,⟨Z622,(R Z1423 u96 96),Z2348,Z3823⟩,⟨Z847,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2757,(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4145 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R u123 Z3087 123)⟩,⟨(R u43 Z478 43),(R (R Z1291 u58 58) u154 154),Z2135,Z3469⟩,⟨(R u70 Z667 70),(R (R Z1480 u89 89) u125 125),(R (R Z2433 u107 107) u127 127),Z3930⟩,⟨(R Z897 u114 114),Z1698,Z2783,(R Z4024 u48 48)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u7 Z1120 7),(R Z1952 u110 110),(R (R Z3210 u110 110) u122 122)⟩,⟨Z529,(R (R Z1346 u59 59) u155 155),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3550⟩,⟨(R u71 Z720 71),Z1500,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3955⟩,⟨(R Z950 u115 115),Z1746,(R u63 Z2814 63),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4055 u48 48),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z957,(R u51 (R u43 Z1754 43) 51),(R u63 (R u51 Z2823 51) 63)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u7 Z1129 7),(R u7 Z1973 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z550 u44 44) u140 140),Z1375,Z2263,Z3603⟩,⟨(R u71 Z729 71),Z1516,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4081,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1839,Z2888⟩,⟨(R (R Z417 u89 89) u105 105),Z1176,Z2011,Z3323⟩,⟨Z580,Z1395,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3742⟩,⟨(R u1 Z795 1),(R u63 Z1547 63),Z2729,Z3985⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4119,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1053 u69 69),Z1883,Z2910⟩,⟨Z454,(R u57 Z1231 57),(R u57 Z2072 57),Z3388⟩,⟨(R u6 Z635 6),Z1430,Z2382,Z3901⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),Z2762,Z4009⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4163,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),(R u6 Z1921 6),Z3178⟩,⟨(R u43 Z493 43),Z1307,Z2158,Z3491⟩,⟨(R u7 Z688 7),(R u32 Z1485 32),Z2480,Z3941⟩,⟨(R u51 Z907 51),(R u50 Z1707 50),(R Z2800 u114 114),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z976 u52 52) u148 148),(R (R Z1796 u107 107) u115 115),(R (R Z2853 u115 115) u127 127)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u71 Z1144 71),(R u7 Z1978 7),Z3304⟩,⟨Z564,Z1379,Z2267,Z3635⟩,⟨Z739,(R Z1528 u96 96),Z2692,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4087,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),Z1847,Z2896⟩,⟨Z428,Z1193,Z2038,Z3352⟩,⟨Z609,Z1410,(R (R Z2328 u105 105) u125 125),Z3749⟩,⟨(R u1 Z806 1),Z1571,(R (R Z2748 u113 113) u125 125),Z3991⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4135,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),Z1890,(R u123 (R u121 Z3029 121) 123)⟩,⟨Z463,Z1237,(R u57 (R u43 Z2080 43) 57),Z3417⟩,⟨(R u6 Z647 6),(R (R Z1453 u61 61) u157 157),(R u63 Z2398 63),Z3908⟩,⟨Z872,(R (R Z1661 u49 49) u161 161),Z2767,Z4015⟩⟩,⟨⟨(R u71 Z303 71),(R u70 Z1102 70),(R Z1926 u166 166),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z506,(R (R Z1318 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3501⟩,⟨(R u7 Z700 7),Z1491,(R Z2484 u110 110),Z3945⟩,⟨Z919,Z1721,(R Z2805 u114 114),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,Z984,Z1800,Z2859⟩,⟨(R u1 Z376 1),(R u71 Z1153 71),(R u71 Z1994 71),(R (R Z3314 u96 96) u127 127)⟩,⟨Z569,(R u32 Z1386 32),(R Z2274 u107 107),Z3663⟩,⟨Z769,(R Z1533 u96 96),(R (R Z2696 u114 114) u115 115),Z3975⟩⟩,⟨⟨⟨Z161,(R Z4105 u48 48),Z161,Z161⟩,Z1035,Z1851,Z2902⟩,⟨Z437,(R Z1213 u96 96),Z2048,Z3375⟩,⟨Z616,Z1417,Z2337,Z3813⟩,⟨(R u65 Z830 65),(R u32 Z1589 32),Z2753,Z3997⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4142 u48 48),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R u123 Z3084 123)⟩,⟨Z472,Z1275,Z2122,Z3443⟩,⟨(R u6 Z653 6),(R (R Z1476 u89 89) u125 125),Z2412,Z3918⟩,⟨Z892,(R (R Z1687 u105 105) u113 113),Z2777,Z4020⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1113 7),(R u70 Z1944 70),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R Z526 u107 107),Z1322,(R u43 Z2188 43),Z3524⟩,⟨(R u7 Z706 7),(R u32 Z1496 32),(R u50 Z2560 50),Z3950⟩,⟨Z935,(R Z1743 u114 114),(R u63 (R u51 Z2811 51) 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4074,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z995,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z385 1),Z1163,(R u71 Z2002 71),Z3319⟩,⟨Z576,Z1391,(R (R Z2299 u61 61) u173 173),Z3689⟩,⟨(R Z789 u96 96),(R u32 Z1540 32),(R (R (R Z2721 u49 49) u61 61) u181 181),Z3981⟩⟩,⟨⟨⟨Z187,Z4111,Z187,Z187⟩,Z1043,(R Z1876 u5 5),Z2906⟩,⟨(R Z446 u2 2),(R u57 Z1223 57),Z2059,Z3382⟩,⟨Z625,(R Z1426 u96 96),(R Z2351 u48 48),Z3854⟩,⟨(R u50 Z849 50),(R (R (R u32 Z1611 32) u64 64) u160 160),(R u50 Z2758 50),Z4005⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4158,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R u6 Z1914 6),(R u123 Z3088 123)⟩,⟨Z480,(R (R Z1292 u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3470⟩,⟨(R u70 Z670 70),Z1481,(R (R Z2434 u107 107) u127 127),Z3932⟩,⟨Z898,(R u50 Z1699 50),Z2787,Z4027⟩⟩,⟨⟨Z315,(R u7 Z1122 7),Z1958,(R u63 Z3231 63)⟩,⟨Z532,(R (R Z1347 u59 59) u155 155),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3553⟩,⟨(R u71 Z721 71),Z1506,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3956⟩,⟨Z951,(R u43 Z1748 43),(R u63 Z2815 63),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
