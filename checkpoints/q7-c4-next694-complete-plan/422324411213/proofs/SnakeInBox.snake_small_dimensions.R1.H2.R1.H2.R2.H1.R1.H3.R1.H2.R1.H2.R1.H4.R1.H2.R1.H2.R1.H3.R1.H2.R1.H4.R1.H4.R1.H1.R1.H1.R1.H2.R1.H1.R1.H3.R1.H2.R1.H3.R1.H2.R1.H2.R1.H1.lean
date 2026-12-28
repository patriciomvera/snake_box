import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 5033730115) (lf 61029808365607)) (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 50033081278531) (lf 8389501005)) (node (node (lf 118209782145171) (lf 14630838362) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 6107619411) (lf 132507057856721)) (node (node (lf 8117414157133615939732) (lf 117659958689846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 14832853149) (lf 3350935))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 5167980613) (lf 1071983720075411622)) (node (node (lf 1319057) (lf 1105925) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 7315497035) (lf 62129856897071)) (node (node (lf 88520954929289) (lf 11275477032) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579666835947542) (lf 120960373522580) (lf 679987)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 14967038159) (lf 3244303))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (lf 128105521160357) (lf 118211393167559) (lf 1925227)) (node (node (lf 14161207443) (lf 13422862408) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 8707854109071898132676) (lf 132507192058063)) (node (node (lf 10404368998033204142098) (lf 16107315312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655849) (lf 118211594469526) (lf 208915598770236)) (node (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 17248805025) (lf 3211553))) (node (node (node (lf 1417361) (lf 3408241) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 47830836387863) (lf 17046741118) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 16040714443) (lf 1974385)) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 12765570287405265141786) (lf 140754603065534)) (node (node (lf 2751766563) (lf 16107143280) (lf 2751766563) (lf 2751766563)) (lf 140200551833775) (lf 6913024035) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (lf 88858040197222780681601030) (lf 97322144410151951708749891) (lf 128108608643271)) (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 7896026202252887867526) (lf 15704580202) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094107685) (lf 6107586579) (lf 141303419314385)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 1810589) (lf 3547567))) (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (lf 8486322024707362447494) (lf 13758931139) (lf 136904835915977)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 6241755205) (lf 61030076833871)) (node (node (lf 101715631349897) (lf 12483436602) (lf 101715631349897) (lf 101715631349897)) (lf 101717107957911) (lf 14765555860) (lf 1728691)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 1024061) (lf 17114587295) (lf 3490067))) (node (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 127007486173379) (lf 13355929156955920744490)) (node (node (lf 1220629) (lf 14630821978) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 7449747535) (lf 140203773485287)) (node (node (lf 120407060603027) (lf 1187964) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 5839069209) (lf 2089087)) (node (node (lf 2886000675) (lf 14630748250) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 122060556337312) (lf 3309863))) (node (node (node (lf 1417373) (lf 3359091) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 110514274869385) (lf 7584194667)) (node (node (lf 47832447049751) (lf 10200743943) (lf 47832447049751) (lf 47832447049751)) (lf 450611) (lf 1712209) (lf 1657386792661942320)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 101717040758936) (lf 999920078253867210) (lf 141304358969585)) (node (node (lf 335909) (lf 17046683772) (lf 335909) (lf 335909)) (lf 1144019321196298398) (lf 15504007363) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 13624729795) (lf 131407143526599)) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 120410416439491) (lf 131957301805228)) (node (node (lf 18143619768341) (lf 16644104312) (lf 18143619768341) (lf 18143619768341)) (lf 1387141673934684180) (lf 1728659) (lf 9445818464107210014928)) (node (node (lf 4228112407) (lf 109963645616186) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 69825364451359) (lf 3178765))) (node (node (node (lf 1613957) (lf 3195229) (lf 1613957) (lf 1613957)) (lf 89462576903014139050622984) (lf 56629748359235) (lf 136905372803241)) (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 13758980293) (lf 69826438291535)) (node (node (lf 828750302635278472) (lf 14362484822) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642742935) (lf 6376054807) (lf 141303956185273)) (node (node (lf 2214846489) (lf 139651399532616) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 140202699612367) (lf 3162391))) (node (node (node (lf 237585) (lf 3359083) (lf 237585) (lf 237585)) (lf 58827831877675) (lf 8486430125394151096454) (lf 131407546245291)) (node (node (lf 10182728842672787832836) (lf 15704563818) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288703017) (lf 6375989319) (lf 140203773485231)) (node (node (lf 120409073901723) (lf 100065759117336) (lf 120409073901723) (lf 120409073901723)) (lf 466969) (lf 1794139) (lf 210015244501054)) (node (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (lf 69823216705567) (lf 140752254009504) (lf 3457321))) (node (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (lf 1417261) (lf 128106595131529) (lf 7315742765)) (node (node (lf 87421443301523) (lf 12214255623) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 14027448521) (lf 132507192107217)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 999919527894007962) (lf 141304291852528)) (node (lf 92370051022980) (lf 4094042145) (lf 1053968771877191842) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 8338874188302428700867) (lf 1071984270166999238)) (node (node (lf 270353) (lf 3441023) (lf 270353) (lf 270353)) (lf 15906218149) (lf 981897982156300482) (lf 62129856929871)) (node (node (lf 18143619751945) (lf 17046757502) (lf 18143619751945) (lf 18143619751945)) (lf 30239992635415) (lf 14698569923) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 499771) (lf 14967070935) (lf 3293453))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 56630687948871) (lf 1117024664621465768)) (node (node (lf 10403094675) (lf 12214902838) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 14832771277) (lf 140203907735787)) (node (node (lf 50029859659795) (lf 15436226662) (lf 50029859659795) (lf 50029859659795)) (lf 855785096552431766) (lf 122609976631447) (lf 16712007864)) (node (node (lf 10805829789) (lf 131955757547606) (lf 10805829789) (lf 10805829789)) (lf 1564735) (lf 9371950412022486253726) (lf 3244315))) (node (node (node (lf 630813) (lf 3342701) (lf 630813) (lf 630813)) (lf 10994736881380318601250) (lf 4899528773) (lf 131407411765419)) (node (node (lf 702645114753925252) (lf 16644087928) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318524526761) (lf 14966989007) (lf 9372026984762366017710)) (node (node (lf 1286173) (lf 119856968712216) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 52232909905995) (lf 141304358887615)) (node (node (lf 12013887651) (lf 136355146301546) (lf 12013887651) (lf 12013887651)) (lf 105015911309471) (lf 811075) (lf 3309867))) (node (node (node (lf 385031) (lf 3408249) (lf 385031) (lf 385031)) (lf 7315234859) (lf 1044949476249747592) (lf 7584194637)) (node (node (lf 118208171548823) (lf 13422362631) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 16174948557) (lf 132507192074417)) (node (node (lf 14832378013) (lf 11275305000) (lf 14832378013) (lf 14832378013)) (lf 11584834534455803985946) (lf 1567303803656044572) (lf 3219847)) (node (lf 30239321546787) (lf 1441185969645944864) (lf 195720318304292) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (lf 56628003266595) (lf 5570601027) (lf 1612349146651181126)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 58829979639883) (lf 8389500973)) (node (node (lf 118209782210711) (lf 15435874311) (lf 118209782210711) (lf 118209782210711)) (lf 837769598262853778) (lf 5839151171) (lf 141303419347153)) (node (node (lf 1302559) (lf 119858981978166) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 14832853197) (lf 3416479))) (node (node (node (lf 73733) (lf 3408215) (lf 73733) (lf 73733)) (lf 6715398561535624495238) (lf 11953832472922519257092) (lf 136905372803303)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 5436448837) (lf 69826572574799)) (node (node (lf 88520954912905) (lf 12214255633) (lf 88520954912905) (lf 88520954912905)) (lf 11437233557518980268054) (lf 14765670548) (lf 203416228479026)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 17114587351) (lf 3260687))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 127007486189767) (lf 61030076801099)) (node (node (lf 12013756563) (lf 14362001413) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 1695823) (lf 132507192058031)) (node (node (lf 102815008792731) (lf 16643981329) (lf 102815008792731) (lf 102815008792731)) (lf 3825655833) (lf 122060220711062) (lf 208915598639164)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (lf 4228309039) (lf 17248788689) (lf 3277089))) (node (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 4899512329) (lf 1062978719843958954)) (node (node (lf 47832447000599) (lf 1187847) (lf 47832447000599) (lf 47832447000599)) (lf 1080961229026328720) (lf 14966972615) (lf 62129856946225)) (node (node (lf 4093911069) (lf 10201563160) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 122610379350219) (lf 140754602934462)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (lf 140200551833759) (lf 7181459523) (lf 3375413)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 13356277955) (lf 131407277777095)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 129206509478091) (lf 131957302051020)) (node (node (lf 7896026205551489900678) (lf 16107044871) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387141674337452068) (lf 1761491) (lf 141303419314353)) (node (node (lf 2080595991) (lf 136351656640566) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 1826911) (lf 3383707))) (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 13758963909) (lf 136904835915945)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 7315497029) (lf 61030076833839)) (node (node (lf 720660063086346376) (lf 13422362641) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015777091751) (lf 1761367) (lf 15168323762)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (lf 8389107757) (lf 122610245099727) (lf 3195157))) (node (node (node (lf 6198790635083801870468) (lf 3424615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 127008023044291) (lf 13355938164155175485482)) (node (node (lf 1677893651) (lf 15435874309) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 5302214727) (lf 131407411994831)) (node (node (lf 120409073885339) (lf 17046683665) (lf 120409073885339) (lf 120409073885339)) (lf 8120639543) (lf 8120885273) (lf 69826438225983)) (node (node (lf 3422871587) (lf 139652607492186) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 140752388325536) (lf 3375401))) (node (node (node (lf 1679517) (lf 3391859) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 114912455614601) (lf 68727060930667)) (node (node (lf 84023517438318590189256710) (lf 10201653272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 62127843418185) (lf 1657386792527724592)) (node (node (lf 6241624093) (lf 109962437656616) (lf 6241624093) (lf 6241624093)) (lf 136351858475176) (lf 999920078253867162) (lf 17249067257)) (node (lf 368677) (lf 1144019321196232862) (lf 15504007331) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 14161600707) (lf 131407143526567)) (node (node (lf 927837191354318982) (lf 3359103) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 129206509461699) (lf 1957999)) (node (node (lf 1677910037) (lf 1015815) (lf 1677910037) (lf 1677910037)) (lf 1387141674337337364) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 6375596055) (lf 117660227125306) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 69825364418639) (lf 3195149))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 10920724719606218145828) (lf 56630151028807) (lf 132506789159081)) (node (node (lf 5570256915) (lf 11274616837) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 14832738507) (lf 69826438291503)) (node (node (lf 828750302635262088) (lf 14630469649) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552530086) (lf 5839052823) (lf 17181909224)) (node (node (lf 2214830105) (lf 119861129461846) (lf 2214830105) (lf 2214830105)) (lf 12685099180) (lf 140202699612319) (lf 3227927))) (node (node (node (lf 368657) (lf 3391851) (lf 368657) (lf 368657)) (lf 58827831861283) (lf 8486466157489704943750) (lf 130307900137643)) (node (node (lf 10268876947) (lf 16107044869) (lf 10268876947) (lf 10268876947)) (lf 7583703085) (lf 7449862223) (lf 140203773452495)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 991289) (lf 52233044189259) (lf 1720444884026638398)) (node (node (lf 11476983971) (lf 15436054630) (lf 11476983971) (lf 11476983971)) (lf 69823216672815) (lf 1859683) (lf 3522857))) (node (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (lf 3288703019) (lf 1044949476249747652) (lf 68726792478797)) (node (node (lf 100615582834835) (lf 12214919222) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 14832345243) (lf 128654135607336) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 1810525) (lf 3162371)) (node (lf 94569074278532) (lf 11806195463340117327904) (lf 7315677221) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 1613893) (lf 1071984270166999206)) (node (node (lf 401425) (lf 3473791) (lf 401425) (lf 401425)) (lf 15906349229) (lf 1053955576194228418) (lf 62129856929839)) (node (node (lf 2214797333) (lf 10200743953) (lf 2214797333) (lf 2214797333)) (lf 34638307581975) (lf 14698569875) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 14967070927) (lf 3326221))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (lf 97318121824393) (lf 98530627489893313900199942) (lf 1080992019110232232)) (node (node (lf 12013707411) (lf 12482723845) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 14832738501) (lf 132507192090831)) (node (node (lf 50031738740763) (lf 15704342545) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 10805829785) (lf 136353804124246) (lf 10805829785) (lf 10805829785)) (lf 4228341815) (lf 17248805085) (lf 3277083))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (lf 102816082665643) (lf 40136939708425) (lf 129207851638955)) (node (node (lf 1237015) (lf 1015813) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 12765570287955625001034) (lf 141304358756543)) (node (node (lf 15235113123) (lf 15704490090) (lf 15235113123) (lf 15235113123)) (lf 140200551866551) (lf 811043) (lf 3522861))) (node (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (lf 3288703013) (lf 1044949476249731208) (lf 7584194605)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 16174948553) (lf 141303419363537)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 1567320846287601692) (lf 3227907)) (node (lf 56627600613411) (lf 1441185969377509408) (lf 195719646969892) (lf 3391803))))) (node (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (lf 56628540137507) (lf 5033746499) (lf 1612349146651181094)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 58829979607107) (lf 110016824881924623630434348)) (node (node (lf 6715326495144419672198) (lf 15436144742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094058533) (lf 5839151123) (lf 141303419347121)) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 14832853149) (lf 3449251))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (lf 8486285992611741450374) (lf 112713432342723) (lf 132506789404873)) (node (node (lf 1712273) (lf 1106053) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 6241787981) (lf 69826572574767)) (node (node (lf 101715631349909) (lf 12215001142) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835849238) (lf 14094467220) (lf 1859795)) (node (node (lf 14966579355) (lf 119860189937736) (lf 14966579355) (lf 14966579355)) (lf 499757) (lf 14967038111) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 127008023060679) (lf 13355938164705535475786)) (node (node (lf 14161240211) (lf 14362386518) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 5436465223) (lf 140203907735759)) (node (node (lf 120407194837147) (lf 16644186232) (lf 120407194837147) (lf 120407194837147)) (lf 8120639543) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 2885984291) (lf 131956025983066) (lf 2885984291) (lf 2885984291)) (lf 4228309023) (lf 17248788641) (lf 3211559))) (node (node (node (lf 1286277) (lf 3457393) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 114912455614661) (lf 1071985919098699946)) (node (node (lf 30238650327059) (lf 1105937) (lf 30238650327059) (lf 30238650327059)) (lf 1080961229026295952) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 122610379350171) (lf 1153061708313116862)) (node (node (lf 3020234789) (lf 16644014200) (lf 3020234789) (lf 3020234789)) (lf 860289795624386718) (lf 7181459491) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3457347) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 13624713411) (lf 131407277777063)) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 129206375243971) (lf 131957302050988)) (node (node (lf 7896026205551422750854) (lf 16107233392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674337452052) (lf 1794259) (lf 132506789224625)) (node (node (lf 4228112411) (lf 12214829110) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 69825364451415) (lf 3211529))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (lf 1384489) (lf 918844288368394372) (lf 128108608430249)) (node (node (lf 3422724115) (lf 1187973) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 7315628109) (lf 69826438324303)) (node (node (lf 828750302635278484) (lf 13422960712) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015777091735) (lf 6376054867) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 136352864600136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107741) (lf 140202699612375) (lf 3227925))) (node (node (node (lf 7379382255801213173892) (lf 3457383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034107016) (lf 127008023109831) (lf 131407546245347)) (node (node (lf 1946329107) (lf 15436128358) (lf 1946329107) (lf 1946329107)) (lf 3288719401) (lf 6375989323) (lf 131407411994799)) (node (node (lf 102815008776339) (lf 17046839422) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 8120770585) (lf 210015244632158)) (node (node (lf 6644129827) (lf 128658296356966) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 1153043565163184288) (lf 3408169))) (node (node (node (lf 1679533) (lf 3424627) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 128107132035269) (lf 8389501035)) (node (node (lf 84023517546404981246148614) (lf 11274616839) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 417827) (lf 12396576851988690042896) (lf 132507192107241)) (node (node (lf 10805813403) (lf 117659019165736) (lf 10805813403) (lf 10805813403)) (lf 136351858475160) (lf 999920078253801626) (lf 17249067249)) (node (lf 95119098552483) (lf 1144019320927797406) (lf 15772442819) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 15235342531) (lf 127008828350631)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 129207314800843) (lf 62129856929895)) (node (node (lf 2214797335) (lf 1106044) (lf 2214797335) (lf 2214797335)) (lf 1499191) (lf 14430134467) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 119859250413626) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 69825364418591) (lf 3244301))) (node (node (node (lf 73735) (lf 3342685) (lf 73735) (lf 73735)) (lf 10920724715757726105608) (lf 56630687899719) (lf 136904835670185)) (node (node (lf 82814444134824463330082835) (lf 11275378728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 1269787) (lf 14630920282) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 52232641470487) (lf 140754200363192)) (node (node (lf 10625473221738958618640) (lf 126458199326806) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685099164) (lf 140202699579599) (lf 3162395))) (node (node (node (lf 630801) (lf 3441003) (lf 630801) (lf 630801)) (lf 10994520702001000833058) (lf 1646665) (lf 131407411962059)) (node (node (lf 10537312403) (lf 16107217008) (lf 10537312403) (lf 10537312403)) (lf 7583703081) (lf 14027448523) (lf 140203773452463)) (node (node (lf 837756402579759250) (lf 109961363914776) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 52233044189211) (lf 1720444884026638398)) (node (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (lf 69823216672799) (lf 843875) (lf 3162411))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 3020251173) (lf 936859236700815496) (lf 68726792478765)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 16174948559) (lf 141303419363561)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 68725718605901) (lf 3187075)) (node (lf 94569275629700) (lf 1441185969646010416) (lf 7315431461) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 4899512387) (lf 1044962122311188646)) (node (node (lf 663569) (lf 3539327) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 1679437) (lf 69826572574823)) (node (node (lf 88520954929301) (lf 10201735192) (lf 88520954929301) (lf 88520954929301)) (lf 93694038668630720082395158) (lf 14832672917) (lf 811091)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 17114587355) (lf 3162383))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (lf 128104984289447) (lf 118210990497987) (lf 1117020816129196200)) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15906480325) (lf 132507192090799)) (node (node (lf 50031738707987) (lf 15704662122) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 122060220809414) (lf 68726792364093)) (node (node (lf 10805813401) (lf 14362312790) (lf 10805813401) (lf 10805813401)) (lf 4228341807) (lf 17248805073) (lf 3522847))) (node (node (node (lf 9887797121271134814212) (lf 3309935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361732267) (lf 5436416071) (lf 1071986469458690250)) (node (node (lf 47830433718291) (lf 1089660) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 13893198023) (lf 9372026984762365821102)) (node (node (lf 1946378261) (lf 128653061865496) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 12765570287955625000986) (lf 140203773386943)) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 7181492323) (lf 3178801))) (node (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (lf 4094042157) (lf 1663051) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 14362001415) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 8855378520966094717072) (lf 141303419363505)) (node (node (lf 14832345237) (lf 102266795671606) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 1810651) (lf 3252619)) (node (lf 30239724216359) (lf 1441184869865881632) (lf 195720318058532) (lf 3440955))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 6644392003) (lf 1612345298024710182)) (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 90673421238059478307651620) (lf 12175256455500821782594) (lf 132507057873101)) (node (node (lf 7895918115861830975622) (lf 15704342535) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3422855189) (lf 6107586627) (lf 132507057660081)) (node (node (lf 4228128799) (lf 128655075131446) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 1810637) (lf 3482023))) (node (node (node (lf 303109) (lf 3178841) (lf 303109) (lf 303109)) (lf 8486322021408760414342) (lf 13490495683) (lf 132506789404841)) (node (node (lf 1204243) (lf 139269) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315529805) (lf 69826438324327)) (node (node (lf 101715094446217) (lf 12482723857) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957927) (lf 120960373522580) (lf 1859763)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 499741) (lf 17114587343) (lf 3326223))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 118211393151171) (lf 13355938164705535475754)) (node (node (lf 7748434236364146507923) (lf 14630469637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 6376005711) (lf 140203907735727)) (node (node (lf 102814874558611) (lf 1015825) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 8120885321) (lf 1711436585126035516)) (node (node (lf 6644080675) (lf 136354072559706) (lf 6644080675) (lf 6644080675)) (lf 8523341879) (lf 140752388325584) (lf 3227943))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 128106595147973) (lf 1941613)) (node (node (lf 47832446984211) (lf 1187975) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 4093878293) (lf 100066832859176) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 122610245001371) (lf 140203706269886)) (node (node (lf 3020234789) (lf 139654620758136) (lf 3020234789) (lf 3020234789)) (lf 1144019321196298414) (lf 15772475619) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 15235326147) (lf 128108608413863)) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 129207314784459) (lf 130307833036972)) (node (node (lf 1253401) (lf 16643981319) (lf 1253401) (lf 1253401)) (lf 1387139474911428628) (lf 1728707) (lf 141303419117745)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 69825364451407) (lf 3227913))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (lf 26940786663461) (lf 1630279) (lf 136905372803273)) (node (node (lf 5570207763) (lf 10200743941) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 14027432139) (lf 69826438324271)) (node (node (lf 828746454143238280) (lf 14362001425) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107859607) (lf 6376054855) (lf 25233924152)) (node (node (lf 1318945) (lf 13422788680) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 122610245099679) (lf 3277077))) (node (node (node (lf 7379454313395251101828) (lf 3539303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 7896134315035445444742) (lf 131407546245323)) (node (node (lf 1946361877) (lf 15704342533) (lf 1946361877) (lf 1946361877)) (lf 7583703087) (lf 7449731147) (lf 140203773485263)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 466985) (lf 189124053745688) (lf 210015244632126)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 140752388227232) (lf 3424553))) (node (node (node (lf 918828892453732484) (lf 3473779) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053937981860438178) (lf 114912455598217) (lf 7315742797)) (node (node (lf 84023517546408279781031942) (lf 11275395112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 417811) (lf 114912858317001) (lf 141303419363565)) (node (node (lf 10537361557) (lf 119858042454056) (lf 10537361557) (lf 10537361557)) (lf 136351858360472) (lf 990912328639266970) (lf 17249018097)) (node (lf 774711505958748292) (lf 4228358193) (lf 15772442787) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 15235375299) (lf 131407143297191)) (node (node (lf 139273) (lf 3408255) (lf 139273) (lf 139273)) (lf 12684992677) (lf 129207314768067) (lf 69826572574827)) (node (node (lf 3825410071) (lf 17046683655) (lf 3825410071) (lf 3825410071)) (lf 31339772698647) (lf 14430134419) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550798358) (lf 126456320278586) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 12913148743045081579550) (lf 3260685))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 10920724719606218129416) (lf 56630687883331) (lf 1117024664621465800)) (node (node (lf 10134659219) (lf 12214255621) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 14027432133) (lf 132507192090855)) (node (node (lf 50031738724379) (lf 15435874321) (lf 50031738724379) (lf 50031738724379)) (lf 828762948696850582) (lf 12617996332616565440534) (lf 17181909176)) (node (node (lf 88521357631641) (lf 128657222615126) (lf 88521357631641) (lf 88521357631641)) (lf 12684984476) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 368669) (lf 3457387) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 44535120453701) (lf 131407411962027)) (node (node (lf 10537345173) (lf 16643981317) (lf 10537345173) (lf 10537345173)) (lf 91882494582086001678942224) (lf 14027448519) (lf 9372026984762366017742)) (node (node (lf 981871590655615122) (lf 117657945423896) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639529) (lf 51133398278171) (lf 141304358887647)) (node (node (lf 15235080355) (lf 131957099724906) (lf 15235080355) (lf 15235080355)) (lf 105015911309487) (lf 876643) (lf 3195179))) (node (node (node (lf 253959) (lf 3375481) (lf 253959) (lf 253959)) (lf 4094009387) (lf 1044945627757707400) (lf 8389533805)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 132505178579145) (lf 132507192074449)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 68725718605853) (lf 3195139)) (node (lf 1368103) (lf 1441185969646010400) (lf 195720318304324) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 5167947843) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 57349) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 5167996997) (lf 62129856897103)) (node (node (lf 101715094462613) (lf 11274616849) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579666835947558) (lf 14765670596) (lf 811059)) (node (node (lf 14966595743) (lf 12483264570) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 14967070879) (lf 3211535))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (lf 101716168335497) (lf 127007083520195) (lf 1117024664621220008)) (node (node (lf 12013723795) (lf 13422362629) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 15906611405) (lf 140203907735783)) (node (node (lf 10404224882845128286226) (lf 16107044881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466999) (lf 122060220809366) (lf 208915598770268)) (node (node (lf 725166411895472272) (lf 139652339056726) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 14966988961) (lf 3178785))) (node (node (node (lf 1286289) (lf 3375473) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 5436416069) (lf 1071986469458690218)) (node (node (lf 30238650343447) (lf 17046683653) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 14966972619) (lf 9372026984762097385646)) (node (node (lf 6241361947) (lf 131951596797976) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 12765561280206010400794) (lf 140754603065566)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 6913024067) (lf 3244337))) (node (node (node (lf 9961593105864873607174) (lf 3473785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 58829979623499) (lf 68727060930605)) (node (node (lf 118208171532435) (lf 14362402902) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 1728595) (lf 141303419347177)) (node (node (lf 14832607389) (lf 109963377180726) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 14832853197) (lf 3293443)) (node (lf 56628003282983) (lf 4765294659) (lf 1892455) (lf 3522875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ae4bf85471301 0x18724f6c3491249 0x3ec2a049ef8432 0x27ce109861c93e3) (w 0x27d628a8517003d 0x27de207840d0cb9 0x1cbc434889510ed 0x1e1444649f98e46)) (q (w 0x1fa4fec73f13f7 0x22143cf49ff8f3e 0x2806005807f0eee 0x14f2501c205040e) (w 0xea43a04a05888a 0x1d3a504c677140f 0x1c9c4f74a0b879a 0x12542d8856893df))) (q (q (w 0x283e44a87ee941b 0x284e18f8a1190ee 0x1e4250ac8830ee5 0x2c02e87731106) (w 0x17b42f7801e942f 0x17b424b86629433 0x1dce3b9800a9437 0x1e4a50ec6950c09)) (q (w 0x1e7c3c9c05d0ef2 0xa6c25a806e8f3f 0x7a50fc65f0cca 0x1caa510c2ff0602) (w 0x195c3b04a238bce 0x289e100831e944b 0x210a514c0e30641 0x54c2b548438f0e)))) (q (q (q (w 0xf7c2db87669457 0x28be433884c945b 0x222c43c4a318fea 0x15aa51ac83f1467) (w 0x1f2a51bc7290702 0x8cc4238a39912a 0x28f62eb864a9477 0x1d7a51fc5eb003d)) (q (w 0xb1c0494a418ed2 0x221c44a88509487 0x19b45038645148b 0x19b43224a478bae) (w 0x19a43234a498bae 0x9ac3324a4b8bae 0x290e2728a42949b 0x293e40b8883101d))) (q (q (w 0xc82528c2a104a9 0x1fcc18683f70222 0x1e2c3c287e31006 0x294e17488931132) (w 0x2a52ac50b0a7d 0x1de63bc87770bb2 0x17e252bc76b0e6d 0x22544234a598baa)) (q (w 0xc3c30387e314b7 0x297617483410402 0x297e17583a10615 0x1f92530c76f0e65) (w 0x142c2a04a339466 0x2996222861c94c7 0x17ea533c87d1131 0x11145314a69907e))))) (q (q (q (q (w 0x9c012830e94d7 0xf641eb809294db 0xbe419d88a91142 0x1fe63c587f894df) (w 0x21d43e34a7186ea 0xbf417d801e8f8f 0x29d62ea85fa94e7 0x29de43c8783107e)) (q (w 0x218a53cc4330c05 0x21da53dc87b10fa 0x22544494a7d94b6 0x1d3c540c87714ff) (w 0x2a1642187e89507 0x29a2543c42f0a81 0x1f941874a698f06 0x1fb2544c8791116))) (q (q (w 0x15f42b547ed8f12 0x1e2c449874e9517 0x2a2e2868a8a951b 0x142c547c5a30a7d) (w 0x2a4e27d85ce9523 0x212254ac58b0a7d 0x283c3f14a978f06 0xba4187831f1533)) (q (w 0x1f3254dc027004a 0x169429f4a6994d2 0x234a4fac9f5153b 0x2a7e3b7874f0d3a) (w 0x28e611a8a391125 0x21e4550c88b1111 0x2a9635f87609547 0x1f8c3c588930e99)))) (q (q (q (w 0x1f8c44a8868954f 0x1e1c3e84aa98e46 0x1f461cd87428f0f 0x2aae43f8a2f0c09) (w 0x1d02556c4f50e2d 0x22343a783f50dc6 0x1e0c3c28893100a 0x1f8c3f287e70f16)) (q (w 0x9c01283a90626 0x2ac617c8334955f 0x1e2c559c8930ea1 0x2ade351874c956b) (w 0x1f8a540ca810ea1 0x19dc52c4ab9956a 0xb5431188d29577 0x8c10082371196))) (q (q (w 0x22143db4abd804e 0x1d44269874e8f6f 0x1e1443d872e957f 0x22ca561c8071583) (w 0x1f8c1874ac58402 0x232a563c027004a 0x2b163118631158a 0x1e2c564c8770e5d)) (q (w 0x1ed2566c8931597 0x2b343a847b59106 0x142c29f858b159f 0x2b4e3c2887a95a3) (w 0x29542c58ab5158d 0x1fbc44a8802958f 0x162c222854295ab 0x2b5e54f87511196)))))) (q (q (q (q (q (w 0x1fcc56cc2e9063d 0x162c3a888990f0a 0x18bc3994adb94aa 0x299e533874e95bb) (w 0x2a0e397869d1505 0x237a56fc88b107d 0x2b343a64ae19522 0x1f92572c58b15c7)) (q (w 0x2a243974ae79116 0x1326264874c9513 0x1cca574cae71009 0x20141fb4aeb8c46) (w 0x2bbe161809295db 0x1d7a578c4450c31 0x2bd62da8af38da6 0x200c57bc3a907ed))) (q (q (w 0x237c3a888930f16 0x1f3257cc76b11b6 0x29a411b4afb95be 0x234c46582d50baa) (w 0xd8c31786291166 0x9c01187370e66 0x20141fe4a698052 0x1f94459878305aa)) (q (w 0xea419a831306c6 0xee41e088bb05f2 0x2be446d88d311be 0x22fc534876f0ed6) (w 0x1524298811711ae 0x36c01380250a96 0xe3a57cc0e3116e 0x186a57ec2f907b6)))) (q (q (q (w 0x1a743024aff8432 0x17543034b018baa 0x2c162ea86029607 0x27ec3f34b078d3a) (w 0xa40138a749613 0x2c3628988c69617 0x201c3c287cf046d 0x2c3e46982d507f6)) (q (w 0x1dbc46d8aaf11a5 0x2c4e3b588de9623 0x2c243a14b159622 0x2c541e38b12962f) (w 0xc645634b15822e 0x2b8408b80db15b6 0x168c3b14ac781b6 0xee41e388df15b7))) (q (q (w 0x2b1e4618b15158e 0xc4a570cb1115c1 0x1f2c3f1823107de 0x2c4601380250046) (w 0x162c2c78b0d0a7d 0x1a8c3b788d2961b 0x27d64fa8092962b 0x224c5868b150e99)) (q (w 0xd8c4598b110f16 0xbe4537833503ee 0xf0403f88bb0986 0xee4453889f0792) (w 0x1ecc3be87a11626 0x227c570819101de 0x230c08b80db0002 0x362537cac7116e))))) (q (q (q (q (w 0x102c292851f0b12 0x15042d084510036 0x84534850b14aa 0x20f2534c10f1142) (w 0x21f43e74ae194fe 0x8c3118b0e9627 0x22cc5348733004e 0x27d2534c73706c6)) (q (w 0x22840108221043e 0x1ac43a649f59152 0x224c4fa88cb161f 0x2c442618b0d0f16) (w 0xcec3d081f700fe 0x22ec3d982f90efa 0x6441e483c101de 0x2a4446f8a690772))) (q (q (w 0x29bc39b83631166 0x444f8ac7116e 0x45c08a80db114e 0x1e243e949f59186) (w 0x1d3451c88b28fa7 0x232c04986b1042a 0x162c2d281f700fe 0xcec3d084e3088a)) (q (w 0xbe43be8a630a7e 0x3bc45b88bb0f66 0x6441e383c90782 0x8c000889f0772) (w 0x22a445088a7004e 0x3be461850b01b6 0x2a4446f811715a1 0x22fc08b80ef01b6)))) (q (q (q (w 0x230c54888df0a9a 0x3be4fa88d701b6 0x2b243c588471605 0x64657d8b0a822f) (w 0x3be08a8af901dd 0x11423bec6770e7d 0x2c2c46548a78816 0x28e6393865e93eb)) (q (w 0xdda534cae10e99 0x1e043d34a6f8742 0x1e9e41c878180fe 0x236a264c4c70991) (w 0x19dc3a048398752 0x180a564c39b158f 0x2be62ee8ad1886a 0x232c5858ae1153d))) (q (q (w 0x6444654a9f8c56 0x8c5628623046a 0x6bc0984191804e 0x201c56b83fb009e) (w 0x1f3c3c587851126 0x234c16a82370f96 0x8454f88b30322 0x22a445080270046)) (q (w 0xf1c07788af01b6 0x1f2e31189f48323 0x8da3e7ca5b1079 0x2af411a4a9f85aa) (w 0x2b1644a8820957b 0x1d42412c87d1049 0xf1c1fa4ad7878e 0x234c46f83a905aa))))))) (q (q (q (q (q (q (w 0x20143b7876b11b6 0xba418787e50f06 0xd941b388b71166 0x3bc4578027004a) (w 0x6443d880ec961b 0x295c41388df0eea 0x1ce4000889f0a9e 0x235c07788c3161a)) (q (w 0xc6c41c83f48003 0x1da446982d50462 0x232a076c0270046 0x80434985d30c36) (w 0x2a6c3a7872303ee 0x237c56b83c70a6a 0x224c3e6880501da 0x1f943c5878310d2))) (q (q (w 0x22cc174830f0fc6 0xd941b38731116e 0x3bc4578027004a 0x22dc55888ba81db) (w 0x2abc1dc83c70782 0x1dac46d88d311be 0x36c00080ed0ede 0x8c55e400191ae)) (q (w 0x1ae452040ed804e 0x1f3407687328323 0xba418787e50f06 0xd941b388b71166) (w 0x22bc39b8027004a 0x646b800101de 0x1ce2076ca7f110d 0x3b439f40ef867a)))) (q (q (q (w 0x223450488da8463 0x234c58588410f0a 0x22cc31586311196 0x446b80ef069e) (w 0x3be0fb83368003 0x1e0c18dc8790e5d 0x174c0fb861a8a9f 0x209e1e3874e8f63)) (q (w 0x4c241cc66d119d 0x87c19b489f8b82 0x153e2a787e4915f 0x18623f2c69315c5) (w 0x84419b4a418d82 0x2abe349874c9537 0x1862558c87f0e5d 0x15643914abd8886))) (q (q (w 0x1e2c42888690c8a 0x1c6a2acc745110e 0x18403180a50d1e 0x28405285ce90a3) (w 0x2c463618718961b 0x290258ac4bf0d1d 0x87430d4a41889a 0x8641254b198d86)) (q (w 0x2c76286856a9637 0xece1da80690765 0x17e21dac883102d 0x20dc42e4817950a) (w 0x2c7e03f86b50f4a 0x2c862fb89fd1081 0x1cfa591c3a90e85 0x1e0c4448b258cda))))) (q (q (q (q (w 0x1dd43b94b2790f2 0x1dd64fe887a8ee7 0x27f64a686971281 0x18623c8c79100b9) (w 0xe641854b298c5a 0xfda595c35305d6 0x33c1864b2d8732 0x2cc63368a06965f)) (q (w 0x192c32384a1090d 0x2cce17483208c97 0x1dda3cfc79f00fd 0x2c3e28777910a) (w 0x2cde33485f6966b 0x19b43a04b398bae 0x2cf610086069677 0x38c59fc3bb0641))) (q (q (w 0x2d0e28187729683 0x18125a2c4210bed 0x27ec4204b478d4e 0x2d26178832093f7) (w 0x180a5a5c9fb1675 0x20f42fc4b4d8d4e 0x1e263c48808969f 0x1caa404c89d07ee)) (q (w 0x175c2fc4b518be2 0x1e0c41f85f896a7 0x87c30e483f90f2 0x2d5e10f862096ab) (w 0x188c3498ad11271 0x29405188510e2e 0x184347893d0bae 0xd8c19b468f80c6)))) (q (q (q (w 0x2d6e34b874c96b3 0x28c04f83631635 0x18bc347892c96bb 0x2d7e16a86e68d1f) (w 0x17c5b0c0c502ad 0x10bc23a4b638102 0x7a41894b658836 0x22b42f48a3e96cf)) (q (w 0x21a43914a3f91ce 0x2dae1748b698f16 0x18125b6c39906ed 0x4c25b7c5d5040a) (w 0x19725b8c91d01f6 0x24e449e8b738bce 0x2dde34e869716eb 0x1a4c5bcc65d1279))) (q (q (w 0x1d3423e85d30c86 0x21a4449855b0e46 0x21f442546439052 0x1fca5bec89916f7) (w 0x2dfe44c87f390fa 0xf1c56b8b81863e 0x2a5e54b886a9707 0x25125c2c2010c09)) (q (w 0x18a423c4b878e5e 0x29404f8b89888a 0x2e3633385f69717 0x1e145c7c8990e99) (w 0xe3c4944b919096 0x249417c838e9727 0xee45594b959252 0x195c1ca4ab38f16)))))) (q (q (q (q (q (w 0x2e5e0f48a588caf 0x24925ccc41b0a49 0xcf41a5835f16e2 0x2e625b8c0a1013e) (w 0xba41854b998192 0x2a1e06d8a869737 0x180a526c5ef1499 0xc2a5cec6950bba)) (q (w 0xd940984b9f83d2 0x2e86050809f01f6 0x1a7449e8a231271 0x199c5cb4ba396b6) (w 0x188c38b8939174b 0x1dbc05280a30e66 0x24a417c8ba31282 0x1d343a886930782))) (q (q (w 0x1e2c3c288931082 0xea43a18887111a 0x162c2b983631242 0x168c4a689490a16) (w 0x2e9e2dd87369747 0x2dc43974ba39746 0x1df4444878310f2 0x2eae560888c9753)) (q (w 0x15cc5d44bad8e86 0x2ea64a48ba3128a 0x1c5a5d7c7750e5d 0x1cfc34986670b76) (w 0x1e0c44988890e9a 0x28c43b88790f16 0x25342c58573014a 0x2ea44a085a31292)))) (q (q (q (w 0x2ec6076874c9753 0x2e8c5c34bb38e7e 0x3b43a14b879752 0x25145b88b869753) (w 0x19dc4a04b879746 0x2ed644a885e9747 0x1fb41854bb79126 0x1d0c0f48bb99122)) (q (w 0x2ef61d48ba89777 0x2cf25dfc92515ae 0x19dc3ba4bc18baa 0x15cc5df4bc38e5e) (w 0x168c4a4894d0b16 0x15f42dc4b87970e 0x2efe5c380850102 0x24e250aca150f7d))) (q (q (w 0x24825e2c6250baa 0x1cfa5e3c92d0c66 0x2f26423878b110e 0x1cbc2a3835d178d) (w 0x1c5c3338775178f 0x1dd605280a30e32 0x24f44288b27178d 0x252405187750d72)) (q (w 0x21461d489488eeb 0x1a3c35c8ba50e2d 0x1e2c3c288471082 0x21443a18887111a) (w 0x188c31889391242 0x28c3ba89450e66 0x2e1c4988573014a 0x2c8a347c949177e))))) (q (q (q (q (w 0x1a3a3bac7831112 0x15cc3be468f8b76 0x1df64a4868f1282 0x21e4428c3530e5d) (w 0x2e964448783164f 0x2d942fb477d8efa 0x1e1441088410a6e 0x1cfc443888d0f16)) (q (w 0x24d433b85d50a02 0x24b4314857d1272 0x29404f80e30a92 0x25044a4858b0ae6) (w 0x24c43be89450d1e 0x28540da4821970e 0x71c0ad80ab0016 0x156c391818d080e))) (q (q (w 0x238c45480950aba 0xff4185830d0a02 0x21a440287e707ea 0x1e2c3c187851052) (w 0x1d0c4438889111a 0xba416a857d126a 0x24741b389210752 0x1ccc39b833d1042)) (q (w 0x1df44a2868f1282 0x162c5c389311292 0x2c5c18540958ae6 0x2562dd809482b7) (w 0x248416a811b07f9 0xd941b1830d123a 0x1f9c2dd8737067a 0x22343c18785100a)))) (q (q (q (w 0x15cc3e882eb1112 0x1df44a2868f1282 0x25241d48095124a 0xe34512826e8237) (w 0x16ec04180610e56 0x15940ab8b630032 0x24a457e82f907b6 0x18402f83b70236)) (q (w 0x2544928bbf0102 0x46e2b98bac812b 0x2c8a0e3c6770bed 0x291432345659756) (w 0x1df62858a048d1f 0x180a3c1cb7f0641 0x1fa3c2c867109a 0x19a45a9478b8f42))) (q (q (w 0x208621a8b048f43 0x14f2426c3c10e9d 0x118411b48698a16 0x2196433886488c3) (w 0x4d41dc83731725 0x190c2ae875105ce 0x190e225853c86e7 0x2254415889906e5)) (q (w 0x21ec43b888b10fa 0xdce2c6850110f2 0xee41e383c11729 0x22a6349874e90f7) (w 0x2524471c5730ac9 0x2dc51f872a942b 0x112c2168a210a4a 0x22b447380631716)))))))) (q (q (q (q (q (q (q (w 0x84c30d4a218a16 0xb54490862b144b 0xfd451f801f0d26 0xf041cd80b70e9e) (w 0x288421689290a4a 0x2c1c49c8b8b0896 0x222c4258893100a 0x221c444887d112a)) (q (w 0x19dc217873f111a 0x29544a0894d0a7a 0x28544a2876f0ed6 0x252445688e70ae6) (w 0x29405080630b9e 0x2dd250ac50b012a 0x2d6c23e86930d3a 0x20a4449855b0e9a))) (q (q (w 0x163439f8887112a 0x2504348894d0cee 0x184031876f0ed6 0xdca449c5011292) (w 0x1cfc3a18667072e 0x222c3b68889129a 0x1cbc5e188791282 0x28544988893128a)) (q (w 0x173c49a89490ae6 0xdce04a80a50142 0x28563b783531289 0x2482510c35306e5) (w 0x2c1c49c862b069e 0x142c29e8739085e 0x1dac449894d1262 0x21f44258a21128a)))) (q (q (q (w 0x250433b873f111a 0x173c1b9833d142a 0x29405085731292 0x2dda1b9c935012a) (w 0x10bc43448938d26 0x21f44258603126b 0x28fe1dc874e9443 0x5521b9c57d06e5)) (q (w 0x20402f82f905fa 0x22b44738a72948b 0x30e061815494e7 0x28660ed8a1904dd) (w 0x1b925b1c65b0729 0x202c3fb4b658cee 0x22343f983208fef 0x1fbe56587ee96eb))) (q (q (w 0x18445688e71431 0x2f2458340838106 0x29cc3954a198cee 0x2c8c19f8b7494e7) (w 0x2dde1e38acb85d2 0x21023c2c7851135 0xbe4395484190fa 0x2e4e364875e970f)) (q (w 0x71a5cac2f90675 0xb543754bbf8baa 0x2f1e1ed833a8dd7 0x148a5e4c2eb0615) (w 0x1f3c2fb4bcb82f6 0x103424d47cf8c06 0x2f36542830a8937 0x180a3cec8830f39))))) (q (q (q (q (w 0x2a5e21a8723152e 0x273257dcafb0469 0x15125e7c5d50bae 0x2f345cb4bd1834e) (w 0x142c2914bcd83d2 0xbac174897c97a7 0x2f5e2d1875e97ab 0x2f6601680310a49)) (q (w 0x2f6e16e86c70e31 0x2f7636383dd0ec1 0x2baa577c04115dd 0x21ac3914bdf8ed2) (w 0xbc41dd831e90d7 0x26625f1c34717c3 0x1da43994be58736 0x2fa6519830a97cf))) (q (q (w 0xe341c983d916c1 0x212a5b0c2f90e56 0x17ac5aa484b94ce 0x2d562ca875094cf) (w 0x2341f34beb87aa 0x87c19d43e787d2 0x2fb610c833287d3 0x1a2e345806d0d19)) (q (w 0xe541c68171143d 0x1d0455088608d1b 0x18125f8c6e717df 0x2ed44234bf38baa) (w 0x2ed633b8bf0908f 0xe325fac5ad0ecd 0x1a9c3a64bf784d6 0x2fee349876697f3)))) (q (q (q (w 0xe325fec0ed0e81 0x7ca5ffc1d503a6 0x22144084c01839e 0x300e064830c9023) (w 0xe32602c3970719 0x1ddc0054a399472 0x1b923c6c78d0eef 0x19ac3a04bef97de)) (q (w 0x222c4448ac6980f 0x17441b87989113 0x2b1e0b4830c8f33 0x302606783b10619) (w 0x302e15982b1063d 0x1fa606c48b0cb9 0x1a24037479d8f3a 0x96c1644c0f8d0e))) (q (q (w 0x214e44588529823 0xc2c3f3c87d0fcd 0x215e43388569827 0x14f260ac3431451) (w 0x12423c4c178a26 0x179c365865c9833 0x115c3724c1b892a 0x30765db874e88af)) (q (w 0x188251fcacd147d 0x1b41db4c1f889a 0x308e17c8bec9843 0x126a612c28905c5) (w 0xbc0f7449b8962 0x7c601781f083df 0x10b20f9c02f03e5 0x104112442d8062)))))) (q (q (q (q (q (w 0x8ae020822a844b 0x7d2113c041044d 0x28c17141f5805e 0x43601f810c85c7) (w 0x8a2111c0410445 0xfc08442298082 0x42e01f810a8213 0x412083c03f020d)) (q (w 0x10c5214105807e 0x29461398a509487 0x12a026c03d0099 0x2840df404b807a) (w 0xb9605182e4837f 0x362170c0a305c1 0x29427e40d9805a 0x13e01e804e89fb))) (q (q (w 0x113a228c04308a1 0x10c229444f8086 0x2d763158b5c88a7 0x3092453c043114d) (w 0xa2c60040a38146 0x8e01180469803 0x108a023c09d09d9 0xec21d44238052)) (q (w 0x83601c820c8877 0x82a104c0390411 0x94068420b8072 0x6d604c81b481a3) (w 0x3aa16bc09b05ad 0x17ac58c40eb806e 0xfa617d83e889db 0x280a57cc69515f1)))) (q (q (q (w 0x17543e74a038072 0xd0e1a18a528f9f 0x2a3bdc77b0015 0x1e5c02e400b8efe) (w 0x1e563ca805c8eff 0x1fa02ec79b00b9 0x1e9403f47978f46 0x2d63d480b480ff)) (q (w 0xa1a0cbc7bd032d 0x203420442878fb6 0x1e6e43787228813 0x1c8a3d1c86d0e45) (w 0x21cc39147a590e2 0x102643384088e47 0x2d23d4c83b105d 0x202c3ff40b59076))) (q (q (w 0x65e40581968f7b 0x20a2143c80b050d 0x222c3fd47db912a 0x1ffe445882a8ff7) (w 0x1e8a405c88b10d5 0x220c3ea47a390fa 0x1eae44287aa8fab 0x20623ebc8850fad)) (q (w 0x2214418480d910a 0x1e3e43a878e9033 0x1eca3d6c8750f59 0x21d43bd47b390ea) (w 0x1dfe42d877e8ef7 0x206a3cbc85b0f2d 0x20dc005481b906e 0x1fe41b807e8017))))) (q (q (q (q (w 0x7a02ec80100b9 0x22c00f403f807e 0x2006450801e8117 0x7a019c033003d) (w 0x10400f403d807a 0x10e021801e8083 0x7a043c087003d 0x239400f40898112)) (q (w 0x20ae473801e9053 0x7a417c901003d 0x23bc00f483191ee 0x20ee482801e906f) (w 0x7a42dc8eb003d 0x242400f486791f6 0x21b648c801e90d7 0x7a437c911003d))) (q (q (w 0x23cc00f4871922a 0x21d647f801e90e7 0x24a00fc90d003d 0x5404940138026) (w 0x5e00b8092802b 0x8a049c8a50125 0x132011c097006a 0xac025404d8056)) (q (w 0x13e015804e8097 0x3002051c2b50145 0x84400402f805e 0xce45180329003) (w 0x20a201ec02b0079 0x22b441548299156 0x24e45680929057 0x20c2417c8c9105d)))) (q (q (q (w 0x22d441b4831917a 0x20ee466883a906f 0x219a42dc8b110b5 0x234443548679182) (w 0x21b6470886c90d7 0x21c2437c8d910dd 0x22e4439487191ba 0x21d6462887490e7)) (q (w 0x296200fc8d5003d 0x2b541fa487d83ce 0xd1c100831f1107 0x7ba442c2f10776) (w 0xa3c33241ef8516 0xd3c5cf428b8cba 0x18a439c428f85d6 0x158c216851e9117))) (q (q (w 0x22562868497091e 0x158c2c2828b00dd 0x22960f48a5e9143 0x1a420f7c1cf03dd) (w 0x1882456c65d0516 0x1d02464c0430082 0x19dc45288d19612 0x10a445648dd8742)) (q (w 0xa2432f48e5881a 0x23ae080833491cf 0x228604a85831141 0x23be292817d0a3d) (w 0x23ce2f685ef003d 0x740ec84990cc9 0x2564071898283b3 0xd6c1a3895091ef))))))) (q (q (q (q (q (q (w 0x259c1a4894e91f7 0x27c02748fb91f6 0x23fe2f48618809f 0x41a480c42708e9) (w 0x17b439549058352 0x2f044c749098a1e 0x1d42486c97b13aa 0x19b44eb4911879a)) (q (w 0x175c2fb49158cee 0x25f2529c86b1233 0x19b42fb4b1995ae 0x27725e0cbcf173f) (w 0x19b44ee4c019232 0x1d42600cc01184b 0x2c6658c8c278782 0x15025a3c5dd168d))) (q (q (w 0x1062614c043007e 0x1862615c4e309be 0x303c32e4c2d8c4a 0x9ac607865e985f) (w 0x30ce10e86209863 0x30d616082c503b9 0x261a61bc1a502ad 0x1a543234c398cda)) (q (w 0x30ee4db89b9136a 0xfd261ec26b0d19 0x150261fc3bb0736 0x11e2620cc29082a) (w 0x5a621c4d909c6 0x1982622c5b50b6e 0xbc418f4c4784ba 0xa3e1cc828e9893)))) (q (q (q (w 0x312e1ab834512cd 0xa3a626c7b713fd 0x26d255cc3c11572 0x26d2627c9b70d92) (w 0x202a628c80b0baa 0x202c44b4c538baa 0x315e17d822498ab 0x27fa3d9c7b30f15)) (q (w 0x19c443e4c59899e 0x3136626813e98b7 0x221262ec2eb1015 0x18a4399488585aa) (w 0x31863d6879498bf 0x1cda631c13d142d 0x1c9c19a4c6586ca 0x31a6272844e98cf))) (q (q (w 0xfd2635c33f0619 0x1e42636c2d5069e 0x4ec50043b5876a 0xc2a637c5090a0e) (w 0xe761ce8c7183ca 0xfd2639c0fb0669 0x1a9c5714c7585aa 0x31e61cc830c98ef)) (q (w 0x31ee0ff81fb1401 0x142c63ec0fb0a7d 0x17ec5cc830e98ff 0x7a45cccadf15ce) (w 0x24dc481879e9903 0x1a1402e88589907 0xf041ae8ace990b 0x3226284877a990f))))) (q (q (q (q (w 0x322e2c580db14a9 0xa3a646c32112cd 0xbac1ce4a999532 0x1862647c357073b) (w 0x137c24d4c918d6e 0x32560f485fc9927 0x2f2264bc87915be 0x10264cc1e90a9e)) (q (w 0x197a64dc0170026 0x24c264ec5ef04c2 0x2e86492891d1742 0xc8460587b301d5) (w 0xa9c158823281d7 0x327e2eb89d88f67 0x25e04b809b046d 0x328610f844d1935))) (q (q (w 0x21b2651c4450a81 0x2d3a652c2fb05fa 0xeec4c74b4f96d2 0x2a5606d8a94994f) (w 0x1fc444b83210ea2 0x1de62ed87789953 0x2292655c62515e1 0x32be4468cad8fce)) (q (w 0x3262658ca2f0f35 0x29c43f14cb386ae 0x4ba538c39d04f2 0x3245e94cb581f6) (w 0x32e635389d0996f 0x34265dc9fb0e81 0xbac5384c6198c2 0x32f600a886e94e3)))) (q (q (q (w 0x20ca65fc015106d 0x1ff2660c5790efe 0x33161868cc38fce 0x33040af816906ee) (w 0x1f443a084ad14e2 0x1492538c2eb0742 0x284c3974cc78a16 0x1a0c3a04a138402)) (q (w 0xde417b81409993 0x1a0c43e42f786ea 0xf441e789fe86f3 0x1d0413c837487a3) (w 0x93c32f487d8746 0xbac1cf8b2e9997 0x33363eb8256965f 0x2b1a667c4ad0f25))) (q (q (w 0x3122668c2eb073e 0x334e100872f1422 0x33560b780b901b1 0x8d266bc21b0665) (w 0xd401c8cd983d2 0x3376110862099b7 0x15ba66fc7970f85 0x17bc3954ce1834a)) (q (w 0x1812672c2fb19c7 0x33842b44ce78ba6 0x2f4c66a8b1c99c3 0x102c233842c99d3) (w 0x33b62ea87a299d7 0x148a636c39918d9 0x209429b4cef8ae6 0x33ce5508ca899e3)))))) (q (q (q (q (q (w 0x1ac42198785161d 0x33d627f85248f0b 0x2c241864cf78192 0x2c2658487d099f3) (w 0x3332444c889112d 0x63c15689ff0d2e 0x78655f874f03c2 0x22261d088890ea1)) (q (w 0x3312666c7e70619 0x15545e983770192 0x6d2662c2eb0ae6 0x17544ea4cdf99be) (w 0x33f6285851e99f7 0x10b264cc3991931 0x34062068cff8962 0x7ec3024d038a3e))) (q (q (w 0x80462441fb8bc2 0xe8c33f87408bc3 0x335e17d8cd68747 0x26f2682c6230e71) (w 0xd5c64c4d078efa 0x34261cc8c749933 0x2f241bb81e106e9 0x1f9c3fd8a7f073a)) (q (w 0x78640388051006 0xe76023805d103d 0x1742685c6970e9d 0x2c3405080a5012a) (w 0x25e0f48096812b 0xf3e1e786a50e9d 0x2c3604e809b0dd1 0x3422686c8430f35)))) (q (q (q (w 0x2b845ad41e183c2 0x326a688cb391a1f 0x11a689c5a50b42 0x7a43d04d15903a) (w 0x104426e844e8f43 0x165e3d385969a2f 0x1e9e3f488430f41 0x3466286857d0a45)) (q (w 0x33aa68dc40b0859 0x34765e985250b0e 0xf041cc834f03c1 0x2ae4489894713c2) (w 0xb3c1fa41e185d6 0x7860f089789573 0x156a68fc7bd1121 0x1f42690c8870fb6))) (q (q (w 0x22741e74d238ae6 0xddc3c987bd13fe 0xe8c2aa85750aee 0x163c1d082eb0fa2) (w 0xd3c65645558b22 0x32b61e087511132 0x29c42c68cc51371 0x24fc46983a10fa2)) (q (w 0x32b41e0834f195e 0x19f40af8cc094e3 0x1d041d1855506ee 0xbac55087fb0fa2) (w 0xd3c46e45558742 0x2a365468886995b 0x29c60f08cad14e1 0x95a656c67712e9))))) (q (q (q (q (w 0x342657c1c504ea 0x2ac0ae8cc586a2 0x1f646578a5f0622 0x63c3cb807f0f5e) (w 0x1f9c3fc837506ee 0x1a5c564888d110e 0x225c1e7874f157e 0xe8417588890aaa)) (q (w 0x155647688b3123e 0xdd2444ca330619 0xf042aa4a33995e 0x15560f08a7112ea) (w 0x362538c57d1391 0x163c3a64d25816e 0x34a620d851e9a4f 0x34ae2a685491375))) (q (q (w 0x1504696c4e3114d 0xb401885289a5f 0x34ce35b861a9a63 0xfa69ac58f161d) (w 0x287269bc015002e 0x107450b4a1d8bba 0x17ec34086831a73 0x32c38f82ed0bf2)) (q (w 0x2104189830b019e 0x34ee1d483510fce 0x34f606582ef0619 0x34fe19082af0645) (w 0x3506268819513fd 0x350e2f485eb10d5 0x1d9a6a2c1a10209 0x211c3734d478da6)))) (q (q (q (w 0x19dc15782a51602 0x15cc67e4d498d3a 0x2a842fb873f0836 0x24bc43188611082) (w 0x352e2ea8677161a 0x5ac6a487931a81 0x1d043a782810842 0x29642fb8b0b0e7e)) (q (w 0x217c4208aa114fe 0x175433b886310c2 0x1b9242fc03b0d3a 0x1a7433b885f08ba) (w 0x117621a869d1a96 0x210443284570bed 0x11743a688991136 0x115e34e85d50cee))) (q (q (w 0x225c22ecaa1140d 0x11a585c67710bf 0x11a251c4d10946 0x210c447873f094a) (w 0x1e7440e84a30bee 0x175433b8b0d0dca 0xec3a78d49032a 0x2c2c3a684d108ae)) (q (w 0x204421144a38d3a 0x14bc21d48118952 0x1cfc1ff8811102a 0x21844208aa10bee) (w 0x115c26884a310c6 0x2c2c3a685d50cee 0x117c023443b8d3a 0xa0402e84c9103e))))))))) (q (q (q (q (q (q (q (q (w 0x1d0458686e502d6 0x2b7c550886314b2 0x21245bd80290952 0x10ec30187cf1432) (w 0x19dc2ea869d1616 0x176c176880a8877 0x117e1d78cc888af 0x1e8a251c5e71921)) (q (w 0x17da408c5db05da 0x127c21148159a1a 0x2c361ed838c9433 0x171c2e8819f037d) (w 0x15ac44a856e9923 0x143468c857d19aa 0x352638f830a9993 0x21043f38d4b8bf2))) (q (q (w 0xeac252839c9a9b 0xe763a0873f075a 0xc8469f83c50f39 0xeb40d983fc894b) (w 0x175c68687a09a9f 0x2d7c56f88609a1b 0xba45ba8a069aa3 0x34a42fb4b75878e)) (q (w 0x35326a9c5d30e4a 0x35561d4834f03d2 0xaa615481c904a9 0x1cba6abc1990b91) (w 0x22126acc6e514f6 0xea45e648858736 0xa341ca4d5b85d2 0x202c3f84d5d871e)))) (q (q (q (w 0x35862b987469abf 0x17da6b1c5010f45 0x114a6b2c88d1082 0x13ec23c44538816) (w 0x35a60de85d09acf 0xc826b5c14b0add 0x28026b6c3bb1abe 0x2d4a6b7c4370872)) (q (w 0xeac3a34b5383d6 0x1ca45ec47478d06 0x35ce26f856e9ae3 0x7a6bacb69110d) (w 0x7a441b4d778cee 0x353440383f49af3 0x1d026bdc1e905aa 0x23441864d7d911a))) (q (q (w 0xb40158cb491a3 0x35fe6aa8836996b 0x281c466888d0c56 0x238400f843b0cee) (w 0x3c006876b0ede 0xb5411948cd8022 0x360e1b387369b03 0x36162ec85db0ee5)) (q (w 0x20fe0f4883f0e5d 0xc7a6c3c4fb08f5 0x9a432f4d89878e 0xf4c605874e9b17) (w 0x7ac1d2830a9b1b 0x36462ce87629b1f 0x302e1678c0b0dcd 0xfd26c9c5a70125))))) (q (q (q (q (w 0x1d4a0b1c3fb02c6 0x1cba6cac6a30b26 0x2aae100834d1556 0x23126cbc5d31015) (w 0x10042434d998a96 0x36762b98d309b37 0x149a6cfc50b17b1 0xac6c34da18a1a)) (q (w 0x36826d1c6330062 0x4fa6d2c82f0afa 0x12a439f4da78156 0x36ae3408c951b53) (w 0xf5419081930ea1 0x36b6356879c87ab 0x18826d7c5730e85 0x18c41b44db18446))) (q (q (w 0x1dac61b87629b67 0xf1c41888e1071e 0x346456583b90776 0x35c40168d310ae6) (w 0x22e46cf88c501c6 0x21c40338065076e 0x30de006800f0022 0x36c0718a9110e9)) (q (w 0x3c00688711596 0x2c8a6dac8b90022 0x21d4285887119e6 0xcfc6da88e10b1a) (w 0x44007800d05d2 0xea44384db79172 0x3445c8ad70686 0x23826dcc011001e)))) (q (q (q (w 0x36d66db8db91b6a 0x2a446a283b7071d 0x19c032854b10ea 0x20c41dc810f1ae2) (w 0x34008800f0776 0x36d445c83c711c2 0x3c0068c3710de 0xc40168da50022)) (q (w 0x3516008800f001a 0x36963a88abf0b2d 0xc4016850b0a41 0x21bc6a285731b32) (w 0x44007800d186e 0x30de31587388063 0x4bc099819b0219 0x3516016802b001a))) (q (q (w 0x2c5c18583671af1 0x3c006856511b2 0x22e4174833f0022 0x351469885730752) (w 0x21c401888b10a56 0x1596008800f001a 0xb0404986cf04dd 0xcfc1dd8b2c8127)) (q (w 0xf140748320962f 0xfd2596c2e9067e 0x16345c14d458752 0x8be1178d449af3) (w 0x1fcc3c4830b063e 0xcfc44c889d0fce 0x36661d483c705d2 0x36d613483dd0729)))))) (q (q (q (q (q (w 0x1e7a6dbc2c707d9 0x12b40b282a70312 0x1d443a78abf0506 0x2c8c1858d4507ee) (w 0x2b9c4038899140e 0x843f887f31542 0x861d488ab1146 0x2afc1ea80a901d5)) (q (w 0x1f9c53f830d0e9e 0x6bc1fb88071006 0x8419080db0256 0x228c016802b078e) (w 0x22e4174833f1156 0xea401888b10aca 0x34007801110e2 0x36c6ce8aca8043))) (q (q (w 0x21d401088e11522 0x3c00888710aca 0x4aa1eac8b9001a 0xb401581bb01f2) (w 0xe3404987669147 0x341dc83bb1062 0x35c40338011001e 0x22c445183d51172)) (q (w 0x159443a85a30062 0x23840068011001e 0x19c03283b70042 0xc626886028043) (w 0x186a032c2690729 0x9d450b40678c4e 0xc2c13d83f48127 0xe94638427b874a)))) (q (q (q (w 0x15963b78aea87ab 0x10d4399862f10cd 0x2bac41d8d9f118a 0x228e008800d001e) (w 0x1d843af83df1b25 0x22ae3b68bdd0d72 0x285a45cc5a70ebd 0xa8c1fa4c718152)) (q (w 0x72c0e1830a9ae3 0x35c61578d708397 0x1cfa6c9c7c50411 0x89419d4d9d8ae6) (w 0x36ee55088049b73 0x2fc616a83a917e1 0x173a6dec2c30449 0x1bd43b14dbf837e))) (q (q (w 0xae41714dc18ece 0x61c0c487509b87 0x1b3c2d887668313 0x15a4273865c9b8b) (w 0x32d665a80209b8f 0x319409985c51a61 0xae010802d0056 0x1d82016c58d0ea1)) (q (w 0x233439c45c587b6 0x3c006801110e2 0x3be06d80ee919b 0x372620e85d90bf5) (w 0x1d3a6e5c2cb0e29 0x10ec00f4dcd8d4e 0x37462c98b0e9b9f 0x1d0a6e9c1030675))))) (q (q (q (q (w 0x2f326eac3ad0aee 0x8ca6ebc39905d6 0x2c8a0f3c2d103ce 0x11442a24dd98ae6) (w 0xe940f583129bb7 0x377e3138afe9bbb 0x2d6a378c6f10b99 0x6840834de18b1a)) (q (w 0x379636487609bc7 0x379e2f386cd1b15 0x3c006866d10e1 0x44c29b4de98022) (w 0x3194451831310b6 0x22343b787e7104a 0x21c433b8b2311aa 0x13fc286882f0b1a))) (q (q (w 0x846cf88c517b2 0x440078d310ae6 0x2c2452f4113801a 0x235445588bd105f) (w 0x21c2451c5730cee 0x440078d3111c6 0x44c43788ab801a 0x34c445188e10752)) (q (w 0x444388de910d6 0x2982089c00d001e 0xd8465a48a38c62 0x151c2a688751162) (w 0x368c46088a310de 0x235408981e9116a 0x3c43880210cee 0x1cda089c00d0022)))) (q (q (q (w 0xd8c6bf48b5919a 0x223445588d9116a 0x15cc43881130e7e 0x44007800d1a62) (w 0xac458400d8042 0xcf41a988d906a2 0xbb4187400d801a 0x1ecc302400f83c6)) (q (w 0x179c310401183fe 0xae3948c288043 0x1a4c34e88c91075 0xba45f4872e8227) (w 0x5cc0ab47b3868a 0x44e00681129157 0xc32458c6930c41 0x126245ac0c906a6))) (q (q (w 0x3401548bd8962 0x23062c6874c8057 0x10b2462c54710cd 0xd046ad48cd897a) (w 0x5fc0b9839091ab 0x23860068a1e91b3 0x303a037c00d00dd 0x3434648e3801a)) (q (w 0x287e0068c408d1b 0x10a464c00d1191 0x346144043801a 0x10600680409613) (w 0xfa045c00d0115 0x34043403f801a 0x228600688a0810f 0x2225ecc00d185d))))))) (q (q (q (q (q (q (w 0x3461e4089801a 0x303e0068c3097d3 0x3282614c00d1935 0x3469b4c2f801a) (w 0x360068d129863 0x264a61ec2d30f3d 0x3622f0c9b50bc2 0xcfc18f4c4182f6)) (q (w 0x4c42d4c9b85d2 0x328648e8015002e 0x2c72482c0c11209 0x2ce265ac50d1ae6) (w 0x3522689c72f146a 0x9c2fe4d318be6 0xa9c4ff4d378052 0x356e3a78abf0312))) (q (q (w 0x54009801710e5 0x1a045a24d73924a 0x367e10b861a9aff 0x13ec2e34da38c4e) (w 0x1f9c6a485fa9bd3 0x57c6264deb9082 0x31362b0855b031a 0x32226f6c16d02ad)) (q (w 0x5fc0374c898a0e 0x10ec4c24def897e 0x29ec3734df18bce 0x202a53dc2d50e5e) (w 0x1b443b34df38be6 0xc044394df587ba 0x9ac3314df785fe 0xcdc6de83349bf3)))) (q (q (q (w 0x22743c483f49b7b 0x33fe4fb8cfe9bf7 0x1cd26fec6690c89 0xa3a6ffc63106c6) (w 0x25f240bc1e9102e 0x20c32e4e018736 0x29142b3838d02a6 0xee41e0887b1252)) (q (w 0x1d343a889250d26 0x17242c585b915ae 0xedc3338573127a 0xea45038b231676) (w 0x204030805f010a 0x2a843a480a50142 0x252443b8a7f10f2 0x1972522c52b0107))) (q (q (w 0x114c23d4e038822 0x2914428445388f2 0x17ec38f830e948b 0x20e04188509c0b) (w 0x4cc09880b70219 0x4ce53f8ab6821b 0x28404f80810219 0x30405f872a821b)) (q (w 0x140462a802c817f 0x202c3f88a288183 0x381e20788cc98ab 0x147c704c40f0859) (w 0x38360a9856e9c17 0x1dac4a4843b1299 0x38466dd83f69c1f 0x2822709c76f0129))))) (q (q (q (q (w 0x17dc70ac843111e 0x106c2e989490cee 0xdcc28f8e131282 0x75c1994e138e4a) (w 0x34c04a882b0eb6 0xcf4291891d021a 0x210c43f872f0a96 0x1c942e986770bee)) (q (w 0x24c4207841b0e4e 0x252086ce13128a 0x43608689410eda 0x43248ec6771641) (w 0x1c9428f410d8b46 0x21ec55a410d821a 0x2e439783b710ee 0x18402f8523142a))) (q (q (w 0x384c4a2858b0e4a 0x250404a810d129a 0x17b449c882b0876 0x4344a685e70bde) (w 0x1cbc51a8d5280bf 0x19b46888941142a 0x1c9404a851f0836 0x2514086894d0b16)) (q (w 0x17e02f893d1c26 0x1722086c66d0bf1 0x17e05280a100be 0x17a43dc1530725) (w 0x28d42fd405f86e6 0x2c861ab872e956b 0xfd202fc05f1291 0x10542284e1384fe)))) (q (q (q (w 0x17242cc80829c2f 0x1d42041c0a50142 0x125c2b44dfb9bf6 0x386e1e38a289c33) (w 0x131e26384d30dc9 0x20aa70ec39b0e81 0xd6c54f4e1f85fe 0x383c49c4a9f808a)) (q (w 0x65e1e581969c1f 0x38861e486b30e9d 0x24e2515c51b1455 0xd6c4908b5d0876) (w 0x281c6aa888c9c47 0x389e28c872a9c4b 0x1722454c3b91151 0x28449883730b46))) (q (q (w 0x315c19c4e29814a 0xb3c61e4c57866a 0x38ae1a58324987b 0x2b5a716c3650e71) (w 0x1b7c32f4e2f9b32 0x147c472882a9c63 0x21403181d90602 0x1664395837300be)) (q (w 0x2942e4805f0a16 0x387a0ecc0a106e6 0x147c39580bb11ca 0x7642dc850d1a32) (w 0x20404287490b92 0xdcc02f80a50142 0x293441541d98d26 0x1434288850f0932)))))) (q (q (q (q (q (w 0x38a2415c08500c6 0x25343b589450a8e 0x76604a81d91c3f 0x197467f83730a3d) (w 0x1a4c415845500be 0x20ac3338a069057 0x252439788791542 0x76404a876f128a)) (q (w 0x76604a81d9142a 0x29fc56b8b871249 0x1cbc285805f10ee 0x24c47148b71129a) (w 0x2842e4858b0a8e 0x27f2415c373014a 0x20ac4a2876b0ede 0x76604a81d9127a))) (q (q (w 0xc32415cbab140d 0x27f61d4893d85d2 0x24c45b88ae50b91 0xdcc05280a1148a) (w 0xba46014a1583b2 0xdcc4988ba117a6 0x29165508a089263 0x2543b78b0b1281)) (q (w 0x17242c5874d1292 0x2b960508373014a 0x2b925aecb5d1c1d 0x76650a894503b2) (w 0x387a4f6ce2313d9 0x31aa0ecc09503b2 0x3241cd892505e2 0x20429585b91a32)))) (q (q (q (w 0x1d4444c87e7010a 0x2942e4858b1292 0x25341e080a106e6 0x76449480950ed6) (w 0x1dbc5ae8940942b 0x31b44904ae5812a 0x22743c48a1515ca 0x162c3b789410ea2)) (q (w 0x2841b980a50b92 0x2543b5894d0782 0x37ea50ac1d91252 0x2e8449089ed05aa) (w 0x25241cd831515ca 0x17242c5876f1282 0xf040508373014a 0x24a404a876b129a))) (q (q (w 0x2492490ca1503b2 0x4541fb49ed867e 0x1e244f689310642 0x226444e87e70fe6) (w 0x2484492891105e2 0x25342c583c1142a 0x294050876b0b92 0x24a41cd809506e6)) (q (w 0x2b0208ac94903b2 0x4544a2892186a6 0x25343b68ba2822b 0x223444c8741184e) (w 0x2842e4858b022a 0xe6c04a8373014a 0x4564a481d91252 0x21e20ecc16507ed))))) (q (q (q (q (w 0x27b63978931948a 0x1db44a08a1586a6 0x224a522c949012a 0x29fc480874d0932) (w 0x1a4449c8877088a 0x18c370843b0e5e 0x25242c5809f00c2 0x2044a680830b72)) (q (w 0x2942e48a45010a 0x45449683730142 0x17dc3368b7880c3 0x1bd4397887915be) (w 0x106c24c8bc50dfe 0x18c23a890108f2 0x20c4a4805f013e 0x2945228085129a))) (q (q (w 0x250408a892d06e6 0x2e52030c09500c2 0x1d4449289290772 0x21dc53f8ad7184e) (w 0x24e408b872f03ee 0x184217853b088a 0x253404185b90b16 0x172452280850102)) (q (w 0x24b41b980a1014a 0x20c2dc8b71022a 0x2040428a45129a 0x2841b980a50b92) (w 0x109c02f8a7280c3 0x143404f862908f6 0x10ec49c8b8b0b72 0x25244a6876f1282)))) (q (q (q (w 0x25143b580850102 0x24b42e4809500c2 0x2841b980a5022a 0x24945858ad680bf) (w 0x1dbc4a6894100be 0x162c03089450ed6 0x25241b980950b92 0x1caa02fc0a50142)) (q (w 0x145c39540618176 0x206208845080c7 0x2d7a041c38b0e55 0x1812042c697183a) (w 0x2562ea82011096 0x19ec3c8409f878e 0x2961e587508143 0xff208ac27d05ad))) (q (q (w 0x3621b9c27f050a 0xba460a48938036 0x1d3c1578bf2924b 0x24b63ce89298d66) (w 0x17e249ccb350411 0xc8a4a0c5db0386 0x109c28f494585d2 0xff415282d69293)) (q (w 0x19dc46a494d87ee 0x29ce1dd8b48948b 0x285a560c2110665 0x210c5584ae58bb2) (w 0x2c2e135865e9563 0x2cd60f48d4d1119 0x326a5a4c1d50445 0xe844684b5d878e)))))))) (q (q (q (q (q (q (q (w 0x2de600c80d896e3 0x2e2e17c83db0665 0xea45cac33f1735 0x2e8600a8c289737) (w 0x2742577c05f15dd 0x23225d1c9770432 0x17c0098017002a 0x305605e8de2978b)) (q (w 0x20ea55ecabd1789 0x17c00a8013002e 0x11dc26b847a983b 0x30a62f38d4288ef) (w 0x2c32040c4dd0101 0x100450c4b0d85f2 0x31ae36480209433 0x30ca636c5ef1bf1))) (q (q (w 0xec6a04c338bd6 0x350e3618da29a83 0x2d3250fc725143d 0xd3c1ea4b4d8bba) (w 0x368e1a78dd687ab 0x320a6ebc5d71bf9 0x103c4724c839196 0x20fe1ab883e91cb)) (q (w 0x31ea5bac33f16e9 0xec6b74c7b8072 0x35ee1a78d7a9adf 0x1b5e36b80910db1) (w 0x1b6602f816f00dd 0x2d4a475c2fd11d5 0x19045e04b538ce2 0x378e1a48e1a9783)))) (q (q (q (w 0xcea6aacd5512e1 0x4c6b98041007e 0x17c2db8c45002a 0x26dc35c89b89bf3) (w 0x2e826fdc66d0cee 0x40c29f4ba180be 0x383e1628ba09bfb 0x21c270dc1a71485)) (q (w 0x17c00a80170026 0x388e36887609c3f 0x388a714c6cf0ebd 0x2ba46844e2387c2) (w 0x5ec1db4d09851e 0x38d610a83329c67 0x17da658ccb11739 0x7a45ca4e378baa))) (q (q (w 0x17c0098c309c73 0x1d8c70d875e9c77 0x2f40aa4e3d80be 0x390633b899a9c7f) (w 0x390e19f834f12cd 0x25a2722c8a512cd 0x29144be4e4783d2 0x39264cd8969132e)) (q (w 0x1f3a59fc33f167d 0x10d45a64e4b886a 0x2e7e2eb8b9e9c9b 0x1992727c0ed184d) (w 0x1a9c3e74e5188fa 0x11f45244e53886a 0x2ec65d88b249cab 0x3b642680ed1c39))))) (q (q (q (q (w 0x1d8a72bc28905c1 0x13f42e34e598ed6 0x3c607880869cb7 0x15aa72ec76f0e75) (w 0x21a72fc1450b02 0x18cc38d40ff81fe 0x398e362875e9cc3 0x63c6d34e658b4e)) (q (w 0x1d7a6d3c55f0ab6 0x1f543c84e678eda 0x39ae1a5872e9cd3 0xb4e1d582d307e9) (w 0x21a21d5caa11591 0x1c52220c5a10882 0x16442bc4e6d8572 0x1dfc3c9883313fe))) (q (q (w 0x17e46bf816b0502 0x2cec3368b250d5e 0x5d40df48338bae 0x39c60ef829c9cdf) (w 0x39ce2e587030b91 0x1d9a71fc1a11c7d 0x40419d4e758daa 0x29963168a649cef)) (q (w 0x1ba73cc62b0c35 0x397e02f848f1cbe 0x124e00e849304dd 0x39ee26e84110931) (w 0x19842f782bf04d9 0x5c4184e7d8cba 0x39fe02f80150026 0x15ba3a9c3c70ea5)))) (q (q (q (w 0x2df45f94e818b06 0x161c2c4806e9d07 0xfbc1854e8580be 0x1f4c3f6831f0466) (w 0x17ec41e8845141e 0xd0410085d503d2 0xfbe57d8a748467 0xf741c682c10ecd)) (q (w 0x3a1e05b810495f7 0xcdc30e8e1b0c35 0x5c65f4e1b80be 0x1bbc3784cbf80be) (w 0x1eae3d587c08de3 0x13f2744c76f15b9 0x12e62e585cf0972 0xcea745c3c713c5))) (q (q (w 0x21ba746c7611c1e 0x16dc2da8015188a 0xbb41ea4e8f80be 0x4a748c7770f26) (w 0x17c74785b70b6a 0x17c00b8cbc9d1f 0x3a4e1a88d3c997b 0x55a74ac36118e5)) (q (w 0x2bec160839502e2 0x1d9c29e84e51c76 0x2a442d181010206 0x7ca57dc50b05f2) (w 0x175c0864e97852e 0xbac1a989f8821b 0x16142c1806e9d33 0x10c30f4e9b80be)))))) (q (q (q (q (q (w 0x2e840098017002a 0xb44f44e9d80be 0x110c30f4e9f9392 0x22aa750c6250d82) (w 0x22ae1c9838d0346 0x1ba470c05f11c1 0x17c521406f80be 0x13602f804c9487)) (q (w 0x238a025c05f0095 0x17c34648e380be 0x311602f8c448d1b 0x4a00bc05f002d) (w 0x17c00a401380be 0x2f6602f8bd8802b 0x303a5f4c05f17d1 0x17c6174c0f80be))) (q (q (w 0x30c602f8c30985f 0x37ba006c05f0019 0x34c291405f80be 0xb0435d8cbe9bdf) (w 0x20da751c65d0cc6 0x3a8e75185ed0bde 0x3a9635d86bd0025 0x384a12fc25f0719)) (q (w 0x2afc58f4285850a 0x169c6a34b1f8e9e 0x1d9c27186209a8f 0x1a3a709c7250da6) (w 0x3a9e2eb8b3b0cda 0x93c323866d1379 0x21d413589b70bae 0x3aa628585110a1e)))) (q (q (q (w 0x25b4755c1e90219 0x1a5c4dc861b0c4e 0x9ac4db86a7136a 0x1444287887503a6) (w 0x26f439286930a16 0x21e44298adf1d52 0x1292754c50b10a2 0xf6c4c082f501ca)) (q (w 0x1dcc0c180151a8e 0x17e414087910f3a 0x230c4dc8c3b0d36 0x2b7c0e0892f11fa) (w 0x21dc507887910a6 0x3964db866d0bae 0x1d7c1ef85a70029 0x1214072876d0ec2))) (q (q (w 0x15dc2ba86930906 0x19b459286470c92 0x3aa44df89bd1676 0x99413589b70bae) (w 0x21d428689b3049e 0xd4c28585110a1e 0x214443c88531542 0x1db445c801481cb)) (q (w 0xe4c1c681a307ba 0x399a252cb3b072e 0x1a1c526849909be 0x1c9425289b70cbe) (w 0xf7c60244a58e52 0x1b1c6fd80150e82 0x129639484a50d8a 0x26e2602c41b0a51))))) (q (q (q (q (w 0x21d428684a51412 0x2a8428585110a1e 0x26f4072885110f2 0x163c49644a58a16) (w 0x1d3c3a689b5032a 0x197c3c886930d6e 0x199c34186810aee 0x2cec3a08743136e)) (q (w 0x24b649788fd1186 0x30ee3928e730cbd 0x1e7432482770f21 0x2c9435785750aa6) (w 0x30ec4db85d70cda 0x564349858b0b22 0x37b43a78abf0ea2 0xe340d183b902ae))) (q (q (w 0x24b41cb88ab0726 0x14443948725137a 0x2a8449788fd1186 0x21fc517887910a6) (w 0x394428887714fe 0x12944df850d1366 0x87c1f642778a16 0x293473d86211866)) (q (w 0x1a5c34e89b7136a 0x55c3a7806b0d26 0xe4c1c681a30772 0x143c43a87290e4a) (w 0x26e428689bf0a22 0x12d434846498a16 0x1c94526865f0536 0x27fc3eb8a509157)))) (q (q (q (w 0x16442c786e70542 0x19a45ad86970c8e 0xf1c4c042a18bae 0x68436f83e9125b) (w 0x5c40ab808f011a 0x1a4c3a783b9072a 0x192415089b71156 0x12944df82771372)) (q (w 0x24bc47e872901ca 0x21d40e0850d1366 0xdc428585110a1e 0x21fc432887910a6) (w 0x396428887714fe 0x1d8213bc7090b95 0x248444c42a18daa 0x21e41098c50894b))) (q (q (w 0xbac659872f12da 0x1c263fe83748c93 0x77c1a9854f1655 0x153e28580e51326) (w 0x31ac30d862d089d 0x26d44db8c4f1c26 0x202c1dc85d50bae 0x25b43fe887906ea)) (q (w 0x93c65989210e5e 0xd4c1cc864903ba 0x1ca427f872505d6 0x264c288850f10ea) (w 0x153e2a7850b01ca 0x1d02324c2670029 0x15dc3cf48ab9756 0x1d0c2c885751243))))))) (q (q (q (q (q (q (w 0x22441e787510746 0x29463fd87bd112e 0x15dc14287931ab5 0x38741fb83f50aea) (w 0x230c1cd83c10fa2 0x14344d9892f11fa 0x26fc4de80e51326 0x21e4550850b0a9e)) (q (w 0x22043c4887714fe 0x1872072c35310a2 0x2aa22a7c61b18d2 0x2b92554c28f0baa) (w 0xddc3d1887d027a 0x226449788fd1186 0x15d444b87fb1542 0x1d0c17589b30aee))) (q (q (w 0x21d40e088971542 0x26f41cd85110a1e 0x2b9627f850d0a16 0x29444db8ccb06e9) (w 0x24bc47e88c30d2e 0x93c3844c3b8d26 0x26dc2ea865f0f46 0x1dbc57589b51b9a)) (q (w 0x1a4c55f8c3b1372 0x3944dd82eb0e9e 0x1c9427f89bd0736 0x142c28689b315ca) (w 0x1e8c09e87788e13 0x1d04528888d06ee 0x23f446183cf13fe 0x1d442c88abf125e)))) (q (q (q (w 0x238a1e7c6671366 0x37342e389b70b12 0x2bac39989b50e02 0x142c07289bb0ede) (w 0x26e417583ce94a3 0x1d442c5870914a2 0x13fc4de839b15ca 0x2d1a1e7c50b0a1a)) (q (w 0xf3a384c6a71722 0x2a1445243cf8782 0x12b46384a518f42 0x9ec18681cb02d2) (w 0xc7c1908b23140e 0x1f9c3f98aa10f12 0x1d3c44c8897113a 0x2b961d4833f05d2))) (q (q (w 0x25425f3c62f17cd 0x1ce21afc35f0696 0x12a61dc63506c6 0xc2a627c36506c6) (w 0x333a628c3f515d2 0x2c8c13f8d5b02ca 0x22646a283f7140e 0x9fe1d48807111a)) (q (w 0xf1c30085df15c9 0x52c247806e8c03 0x1434572cb1d0ad2 0x5ec25e806e98d3) (w 0xa72638cbd319fa 0xa72667c70b0dfe 0x125466782e50d16 0x244047806f02ae))))) (q (q (q (q (w 0x351e10c833685cb 0x2f743b086c51c75 0x36b63578dac9bdb 0x37ee35e82dd0e29) (w 0x1d9a72fc59f1cbd 0x14542a24e6787b6 0x1b5471d4e73988a 0x2a8c3e84ea98da6)) (q (w 0x3abe74285229d5b 0xfa758c4d7089d 0x1722759c5eb0bd2 0xa441714eb589fa) (w 0x11e2171c24b0492 0x30bc2a24eb78096 0x1c942a24eb98442 0x3aee74e8bc50c12))) (q (q (w 0x5c009801510e9 0x543698c1e9d7b 0x10a60fc21f0bd6 0x3afe225844d0026) (w 0x39cc2a28517010d 0xf8c04683e90c2e 0xb82760c5b70206 0x3b0e38c8711052a)) (q (w 0x3b1636086c31c75 0x3b1e36686cb1c75 0x3b2628b851510d9 0x3b2e08085170a89) (w 0x139c0d582c70029 0x4c00b886c9d9b 0x6ac27382c71d9f 0x3b4e15c87169da3)))) (q (q (q (w 0x3b4276ac44b0c41 0x13c0954ed19d9a 0xf8c6e94ed786c2 0x3acc76a803e9ba7) (w 0x374c19d8e771d52 0x3b660818ea89ba7 0x197276dc44b0085 0x1afc0334edd892e)) (q (w 0x3b7e07b833880cf 0x3b8600b84471ce5 0x27ba771c5bb0a3d 0xce2772c62d087e) (w 0x23bc06c4ee7842a 0xf8c00b4ee98a4a 0x85419d4eeb87c2 0x3bbe3f0894c9ddb))) (q (q (w 0x290a778c3a1180d 0x150c56d875f07c6 0x347c1bb4ef381f6 0x3bde1d08e1d1deb) (w 0xf8c76c8a430a85 0x3aea77cc7630ebe 0xcc43104ebb9862 0x3aec04585e91dc2)) (q (w 0xf8c3ac8c1f1d7e 0x10419d433187c2 0x3b6c2a28e730e52 0x1d9c73a8ed907d2) (w 0x185c73b43318662 0x39ce76582fd0ece 0x39cc1f083e31d7d 0x3be2739c0191d96)))))) (q (q (q (q (q (w 0xaa198ce730662 0x1d746228df9183e 0xcc42da85b70daa 0x30c450f8bc48057) (w 0xac3b083e1183e 0xae19885b50b6e 0xbf400983e11d19 0x16d42db802b0202)) (q (w 0x88473b402b8662 0x30ca50fc2fd0026 0x88419d8dd30a76 0xbec76d8620983f) (w 0x287c1108c1f0e4e 0x2f1250fc5b70b6a 0x1d5c50f8df90e4e 0x16dc2da802b0eb6))) (q (q (w 0x3b0475c402b8662 0xcc63b28ed90676 0x1d6e3d086691aa1 0x318a50fc0f306dd) (w 0x3e471d4c1f826e 0x311636487669863 0x143465a849b0add 0x32c62ee8cb098c7)) (q (w 0x374e25b84bb0ba1 0x18126fcc0151d9d 0x146470c46ab8d56 0x2fcc53e872e9c33) (w 0x7a41a7823494fb 0x39ce16183ec846b 0x39de0d381a10729 0x3ae6037848f17b1)))) (q (q (q (w 0x330275dca03063d 0x1cfc275816b04fa 0x9f637386e50e82 0xcf41a283371ae5) (w 0x1a5c614883a89d7 0xb92089c1130d3a 0x1dc431a872b03a2 0x15ac1c4837d0296)) (q (w 0x122417f80190a1a 0xea434a8bb49853 0x27444ec89df13ca 0x3b2e4478a069d83) (w 0x245476588431aa5 0x276c1a98d129d97 0xb2c7608ecb13c2 0x1b642f581d1053a))) (q (q (w 0x143468c83890e56 0x106c2448495196a 0x14342b44d1385fe 0x344e2d88d131d83) (w 0x32d2765c46d0b8d 0xb92689cd1306fa 0x744704875f0c6a 0x15a4395848909c2)) (q (w 0x14341c4837d0296 0x344c17f8019196a 0x34444ed41d18b62 0x15a2689c9e113d2) (w 0x2b842fb4ecf8b36 0x1caa770c7511db3 0x14347674ef98bd6 0x10b461485c69df7))))) (q (q (q (q (w 0x3bec244856709aa 0x7460e8801d196a 0x772614c2ff0e55 0x10d44d542298452) (w 0x29144c74efd939e 0x8ca77fc97b13aa 0x274c4bc898d05d2 0x3c0610087088467)) (q (w 0x279c4bd8c25107d 0x3c162d88ec09e07 0x171a781cf0313d1 0x16c478284d50eda) (w 0x32e665c89d89e0b 0x300255acab50e5d 0x2b845e04f07946a 0x27644e889e51b9a))) (q (q (w 0xd4c5e78ab49e13 0x3c2e5e78f031e12 0x18cc2e382e503be 0x125426a842d0c4a) (w 0xee420d85690912 0xe24286801d0032 0x32d41be8f050296 0x17ac61442e583a2)) (q (w 0x27645cf89e48913 0xb962cd82e489ab 0x17ec5e081e912e5 0x3c164208bcf1853) (w 0x3c3678288990ea1 0x18bc21684b11df5 0x7460e8801d05ca 0x1caa172c5dd0c09)))) (q (q (q (w 0x276a0eac62103aa 0xbac5374b399672 0x3bee48a85f694df 0x3bec59ccb3913c1) (w 0x1ac0aa8cb49df7 0x74400e8019085a 0x5bc0aa4f0f811e 0x3c4e21d899a9e23)) (q (w 0x5540b6859b0b91 0x11b40478019196a 0x279a0e8c1d11e1e 0x29fc43f87510e5e) (w 0x279a787c83d1086 0xe6c5da4f159e12 0x197a78bc2d50d2a 0x25ea78cc2c7057e))) (q (q (w 0x1dc42e34f1b9642 0x20f452d8a1c9e3b 0x278c4c78c010402 0x25ec4f489d513ba) (w 0x27a47838f1a943b 0xd7e1af872e9e0f 0x24544ed866913c1 0x22644208efa9e3f)) (q (w 0x28765e78a1d0ea2 0x3bee1ee83df0029 0x15a2790c26503b9 0x3c9624d8f238b3a) (w 0x26fa793c5ef1e31 0x3cae4d88f298a8e 0x646318f110a45 0x3cb6793808d0a1a)))))))))) (q (q (q (q (q (w 0x3cbe0d581a31639 0x26b44dd854912c1 0x261c78b89669e63 0x15244b14f1792fa) (w 0x52799c9af137a 0x3cb60e88f2f1e5a 0x3cd64d785471379 0x3cde796850d0911)) (q (w 0x27ac79ccad31cd5 0x166479587511132 0x3cee20d8f150b16 0x18cc0378e711e15) (w 0x2b32738c41b0856 0x39c479d4acd8696 0x1bc0f6829c9ce3 0x39c450e86370856))) (q (q (w 0xafc1dc841b1e6e 0x541eb83dd0572 0x15a42c5814b1e5e 0xdf428681d10936) (w 0x235250ecf2d18c6 0x263c4bd89d5184a 0x300246ac2331e1a 0x3b8470ac9e31c2a)) (q (w 0x19a476c4e71922a 0x27a44ed89e10ea2 0x2f3c46a86311ce2 0x106c50e8ef911ab) (w 0x162c17f83d70772 0xf74286849b0ad2 0x3cb40e88f2f002a 0x74479780151e4e)))) (q (q (q (w 0x287625b871683a3 0x39c64cf828f12f1 0x277a76ccc0113d1 0x24543a04f0b8876) (w 0x276c59b89e09e1b 0x3c4605c8f10966f 0x2264569872f09a9 0x13567878ed90ea2)) (q (w 0x2b4c3978b331315 0xcfc4c54f0f8fe6 0x166c00b4f2786a6 0x3cde009801e9e5b) (w 0x148a6d8c62b1b61 0x318c0d18f110a1a 0x35ee1d48d7a9e77 0x276c79ec6a713a5))) (q (q (w 0x3d0605e81069e7f 0x148a7a1c40b089d 0x119c7a14f459e22 0x40422380429e8f) (w 0x3d2629f88691c76 0x16ac00b80131611 0x3d3672589d49e97 0x27a44df89b1184a)) (q (w 0x175c3368ee09e9f 0x263a770ce1f10d6 0x19b47294f51868a 0x27944d689bb13a2) (w 0x3bc44ef4e5393b2 0x3bc64ce89d913ca 0x279a7a9cd011d81 0x3d564df89b10a8e))))) (q (q (w 0x22a7abc42900dd 0x3b827acc49b081a 0xf6c2cd8df9002e 0x162c1dc841b07ae) (w 0x3d6e2868f229dc3 0x3d762c58f2709a9 0x103c7ae862111a9 0x36dc73980890816)) (w 0x106c7708f5b07da 0x15a42c58f2f0772 0x74463181531eb2 0x46ac50d1e76))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8053252101),(5,14942159955973048942596),(6,1004420926081917090),(7,169328549060628),(8,886454532439454422123831173156),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,1071985919434211494),(17,145140366901257),(21,1148544913002389558),(22,1720444882751512638),(23,1400997),(24,13208364209366475989071),(25,106663500726279),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(35,1513254010252525640),(37,11275534473),(38,13423018121),(39,13423149193),(46,15089778950057228369924),(47,130306960498860),(48,124258908020883),(49,124259243802771),(50,8670825501388973662362),(51,9408924972110828609702),(55,13691617436),(63,14942214005766452543494),(64,126457461932231),(65,1017928977057407131),(66,4685981960860928032809),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,12629004705464568999712994250933190660),(74,4685968447310246895657),(75,162731479343121),(79,572017632728244265),(80,117269973957713831009583108),(81,16107577515),(82,210015244501023),(90,129660319644891343849947155),(95,15167840403),(96,4685914397519326462002),(97,837767947586076827),(104,1243008891927830546),(108,85772108734610),(114,14160961622),(117,28317832031714857941190544562782150670487830790150),(118,572025879535648827),(119,828762948695810071),(120,873787398823288983),(127,968380583385489559),(130,819742003801809042),(131,963857191877664914),(132,963870386017198226),(133,963870386419859607),(134,195721459228708),(137,7158066364011812626543),(138,11216124833512066236456),(139,544992184458739750),(141,995364245246279736),(153,1860056472676450383),(173,4612100382582213328932),(177,1441185969377509405),(196,210015244001311),(200,1148554810352296158),(203,130870905869634289627512854),(218,1297054836638056472),(223,88521290514584),(227,1603350194404737092),(229,1387141674337361955),(232,71335220530913797725479075),(234,8781690634858577576099),(236,11806335076028345942045),(240,1080956278069493819),(243,1333096279047479334),(247,11476992165),(248,11275640994),(249,11544076450),(250,11544101029),(253,1612349146650714147),(260,10846928735012546469922),(261,10847144907794660253730),(262,10847144912193109418018),(273,819750800968704162),(274,1035923583082487970),(275,1035927981128999074),(276,4665513812750333806467795175899299),(277,1035927981531652258),(279,96718677534442727338729509),(280,210564866211932),(281,1035927981128646724),(282,162730472685576),(303,7010609527555859259555),(315,8892380104301737549984),(317,11807303349947962114093),(318,63145794036036813812166164409535823876),(319,1039908021006457467783245512708),(322,1441211808303480877),(323,130870204740245898366631972),(325,1071985919098699949),(327,20670013481),(336,1153061707843092655),(340,1342104577746755623),(361,11806479219254102523949),(363,11216124826914795126824),(368,97318457409704),(369,72544109294885952004866184),(370,1612349146919657510),(379,6369374840931900075437192479227932),(397,27918278712),(408,5192928277778520577973638120530098),(417,1724912746170343449),(431,206720401080441),(441,1441211807900737568),(444,1603350193733214249),(462,940872212773613520461909590020),(465,1711436585461309485),(469,229256563925051),(473,1548474),(474,12212086874558538317828),(487,116007000260667),(488,118479416146543790858043398),(490,169328146489385),(499,139650796044470),(500,1040435979809480854),(503,31132348864494847419252744),(516,128451984265228652957433923),(529,1459208065542299714),(534,112163609419970),(541,69827377897575),(544,14430101705),(551,963883583378350274),(552,1035941177416278210),(553,70126184003807081819349128),(555,27985068067),(558,27985420396),(559,25502392365),(560,732884986698327732906499579940),(571,1044948926493917320),(580,127007687401635),(585,7637866384454172639403),(589,128656686538949),(593,1085496718383702214),(594,3137657),(604,9445813951709476094112),(611,1657386792527847503),(612,210015244394575),(618,76775940184483506946555960),(629,510085099804764146317266985017),(630,1085495069048692899),(638,1080978823360118984),(679,70126220951341722899071142),(682,131952670662715),(684,20771418766623103065175181218470658098),(690,16712081639),(715,235235811468354868127023104006),(738,1153061708312830135),(752,6288116494234483031871838868660265),(768,2576175535807076047032742490193924),(801,1040453574143393987),(804,1058459173606678686),(805,7343049350197241128486661276581930),(811,72241988714110318246510746),(837,16108069098),(838,71939757254703061325463722),(839,14056914439506498437162),(853,13208350698567593484326),(875,1144046262788374758),(876,112161730027669),(885,1657386792527724585),(888,8892407134145973289120),(900,572015983461122086),(913,237501088940082),(931,208915598639149),(937,1720444884026638391),(941,62129789820969),(953,14351864145614343290884),(954,27985420380),(955,14499438098204019703812),(956,1769969080590188548),(957,14647012050793696116740),(958,127008492937417),(959,14794631044877875544068),(960,15089787958356128956422),(961,14130485214428430483478),(962,4685936919366223913033),(963,3481897),(964,3547457),(965,14610172612439680614406),(966,9777071615334374490116),(967,3252489),(968,14315015698961427202052),(969,14499483139698522718212),(970,14610163604140780027908),(971,14794640053176776130566),(972,14942204997467551956996),(973,233103042428978),(974,14351918195407746891782),(975,1582216129875072045039775274549252),(976,195720653922345),(977,231453774987314),(978,235302065684530),(979,169882130669609),(980,3514715),(981,2367765),(982,3252501),(984,1071984270165958695),(985,66524480462884),(986,3186971),(987,3219739),(990,3547451),(995,3252519),(997,1603418372716699653),(999,495455339551440964),(1000,208915598639163),(1001,3547433),(1002,3186987),(1003,3219755),(1005,3383643),(1010,1076430138050854968),(1011,3449141),(1014,3547445),(1015,20871847992),(1017,3449143),(1019,3547447),(1020,3383611),(1021,3416379),(1023,3416411),(1024,106663500726277),(1028,1724912746170351648),(1029,229254751731762),(1030,3219787),(1032,28253503523),(1034,486442641329258546),(1035,59380205051945),(1036,3219805),(1037,3318091),(1040,1612349146651091017),(1042,3449175),(1043,210015244632119),(1044,106663500726289),(1045,68727597793336),(1047,563000534916071460),(1048,873800593164091450),(1049,4237626170915343822404785250656909279457492996),(1051,873790697559441448),(1052,128651249950725),(1053,1035934577795940454),(1055,66527702040617),(1056,3449189),(1057,3481957),(1059,3023207),(1061,197370860912702),(1062,210015244632123),(1064,3080313),(1065,3416427),(1067,3481963),(1069,873787398353469464),(1071,25703719020),(1074,3481969),(1075,900826588974825544),(1076,14899929286),(1077,1053948976305422442),(1078,1144020968852832382),(1079,1116999371088609400),(1080,106663500726396),(1081,873798394140835894),(1082,963876983758012502),(1085,8080520683831013228691),(1086,114859537981652103437107245),(1089,1400653572999675952),(1090,4612194981814089474089),(1092,1697890048626016276),(1093,136904701452472),(1097,107212853936277),(1098,1058468522677067976),(1103,9482630857768951791752),(1104,8781708649257959661787),(1105,16712081577),(1106,1387177408666730537),(1107,1035941177416278213),(1108,210022761488511),(1109,563016481123041336),(1110,8855509141299683492042),(1111,8523224525002509672598),(1112,1040455772025438319),(1114,1387190606967046194),(1116,140754603065551),(1118,981897982089142466),(1120,1720444884026613847),(1122,7379571416881771257943),(1124,8781690634857503539346),(1126,130305551278274),(1128,4612172440176251256852),(1130,71335257482949291532656831),(1132,995399983804268701),(1134,563012079788163113),(1136,8781708649255677542556),(1137,132507057873052),(1138,1080994768224821443),(1139,8781713157805590323373),(1141,968378385838825619),(1143,14094467229),(1145,1080993118420090992),(1147,8043600154838470156311),(1149,100066833662009),(1151,1071984270166769859),(1152,936859236700807304),(1154,1004420378809008279),(1156,15772180658),(1158,108208232837426736717086790),(1160,1720444882952609847),(1162,131957099831405),(1164,195720318378052),(1166,563012082405703748),(1168,170156637581812646928428209682656945815556),(1170,1396163717401862169),(1172,1720571878760570927),(1174,963870384338944063),(1176,25301065841),(1178,14899929159),(1180,1338772745269375909803418336673796),(1182,1387141674337493012),(1184,195720317820963),(1186,1396146674501730326),(1188,120960373563587),(1190,792373507637275007030577659936),(1269,963880283634868278),(1270,68727597834296),(1271,8560329690579088072873),(1272,968389381894627481),(1273,8560329705973257412771),(1274,23892639749),(1275,1071986469458452675),(1276,544989436484976690),(1277,3121509),(1278,1387177408465395732),(1279,14462598659850004201478),(1280,1582191371073917402547305542893572),(1281,2089281327771555914135819929124868),(1282,1040453574143393993),(1283,25502392428),(1284,25502392433),(1285,1720444884026351671),(1286,9408897944465281007823),(1287,3383607),(1288,3088695),(1289,36573806351875683616440361),(1290,8389599345),(1291,1541626551262151142884897198227460),(1292,178125917454405),(1293,1062978719374139562),(1294,77380144857966262630260912),(1295,9150418327107590611091),(1296,15533158427385601515618),(1297,129208120131762),(1298,8781695141208057520291),(1299,93695551328666912121307177),(1300,93694961032856553415655449),(1301,999920078253678739),(1302,1148548761293119647),(1303,3481959),(1304,2941239),(1305,6369414459848860486064506487029797),(1306,3088741),(1307,8191345281054270775475),(1308,71939794188723605458084010),(1309,13245014472893621649444),(1310,1630363545428901930),(1311,860257355937202232),(1312,8892375605650315206863),(1313,131404995747998),(1314,563012082740944937),(1315,68726859587658),(1316,1630371791967707210),(1317,1630365194897940522),(1318,1071985917487964323),(1319,2711877),(1320,4612194984013112737833),(1321,107603031895715890569510980),(1322,14899929238),(1323,17114800312),(1324,195720318345252),(1325,3383655),(1326,31133455732197361558257684),(1327,1387177408666730532),(1328,16712081640),(1329,14430027926),(1330,8523413693780588830886),(1331,1044962120432017571),(1332,196271349284958),(1333,127008023060630),(1334,169328549183493),(1335,1414199006632304666),(1336,14832074842),(1337,1396148323836420118),(1338,195719982514212),(1339,207264854605860),(1340,13208364209366475857993),(1341,4464621033075992100905),(1342,544996034964029478),(1343,3383679),(1344,207266465431614),(1345,4686017992406457630776),(1346,2924853),(1347,118211593429015),(1348,544966344593145876),(1349,14899962010),(1350,209465488818238),(1351,140202162667670),(1352,17114521750),(1353,1153054010657808544),(1354,118211593625623),(1355,33249260510082084213694514),(1356,20871340073),(1357,6789226075724801400982),(1358,118211594150038),(1359,10920981438528873594905),(1360,3416445),(1361,3121529),(1362,1153061708514517182),(1363,169883070218334),(1364,463915845555732521),(1365,4464607518428148195369),(1366,9445818464107209810096),(1367,210022760964190),(1368,23958855736),(1369,227061969969246),(1370,544989435545452580),(1371,1720444884227965007),(1372,11806425148020893351983),(1373,1603350194404778020),(1374,71939646596776409353797790),(1375,210015244378174),(1376,7010591510958326489251),(1377,21542936632),(1378,3383639),(1379,11363613217159536590877),(1380,208915598811195),(1381,563000535117389846),(1382,25703686199),(1383,572023679438274616),(1384,13208364209366475923529),(1385,3449209),(1386,2629943),(1387,210015244501047),(1388,1396149973103861798),(1389,140754602877118),(1390,140754200436937),(1391,3416421),(1392,3137893),(1393,572023680512278584),(1394,71032583247640519694049452),(1395,3416373),(1396,2629941),(1397,140754200436967),(1398,1873531533873578016),(1399,113262516822174),(1400,8781695141208057897161),(1401,1153061707843354831),(1402,1153061707843297487),(1403,1441220604396503072),(1404,13208377722364716834889),(1405,9408821380520890294455),(1406,1148521271623344282),(1407,8781695141208057634985),(1408,1612358493171146790),(1409,196819494158374),(1410,196819964190790),(1411,1612358493171146822),(1412,968389381626019986),(1413,8781713157805590405283),(1414,1148521271623344298),(1415,1720444883556876367),(1416,77380144830941916288123055),(1417,3449129),(1418,130307833176236),(1419,175925820317728),(1420,1720477324451766366),(1421,70126220762173494508462216),(1422,122060556427418),(1423,63473212942080005790860637184259653638),(1424,25233924137),(1425,25502392412),(1426,208915598762076),(1427,3407993),(1428,8781690634857973596329),(1429,169332911333412),(1430,170430141227039),(1431,1387141124581466137),(1432,25502392427),(1433,1396149973103861782),(1434,1715930835683049513),(1435,13135162773042952421444),(1436,1603413424443719748),(1437,208915598762044),(1438,13208332681418425950249),(1439,1396148323769270294),(1440,93694961019345754533543961),(1441,117571246064808974679588868),(1442,1603340847549096009),(1443,1612358492768493606),(1444,819753550150434983),(1445,196271215042620),(1446,1612358492768493638),(1447,486442641329111076),(1448,8634112169872106864802),(1449,23891632173),(1450,1720444882482872351),(1451,8781690634857772146851),(1452,9187302805307043135638),(1453,1720444884228071518),(1454,170432825581606),(1455,1657386792662171689),(1456,68312352435422232300568732),(1457,71032767638504118662086810),(1458,1657393389933281360),(1459,1387141674337378324),(1460,227055728476210),(1461,227055728476215),(1462,1414164371814629402),(1463,1612349146650828835),(1464,4612172439626495442964),(1465,1071986469458731210),(1466,572025879400996886),(1467,572025878327255062),(1468,89620667891861),(1469,3449191),(1470,3137895),(1471,3137847),(1472,14130485214428430483494),(1473,4685896363877215911974),(1474,13208364209366475661353),(1475,124258908332215),(1476,9187518998432739565704),(1477,1148520721666203814),(1478,195728975347780),(1479,230905965559902),(1480,197370860912734),(1481,1153061708111864030),(1482,169328817659940),(1483,195720318345257),(1484,15385530367275342118948),(1485,169333179736100),(1486,1612350796187099206),(1487,195721459228740),(1488,113261375971486),(1489,9150409311109021220904),(1490,3121273),(1491,136904164745400),(1492,210564866080828),(1493,25569468472),(1494,563016480049299512),(1495,563016481123303480),(1496,4686036005155968368732),(1497,4686036005156035477596),(1498,563012083210747952),(1499,3137905),(1500,1715904447135498276),(1501,4612100382582213328937),(1502,25703719004),(1503,1603350194404778052),(1504,1603407919570575428),(1505,563016481458847800),(1506,8781690634858308944030),(1507,9408681751339450286230),(1508,1387141674538827812),(1509,120960373465245),(1510,3984960623671989649449),(1511,15705358435),(1512,8191322758108935610527),(1513,14765711508),(1514,12483739699),(1515,140754603065559),(1516,8892402629447102578844),(1517,77380661380308926557708457),(1518,1153061708514156719),(1519,140204444623079),(1520,1396148323836420134),(1521,1396148323769196582),(1522,1053944575775555645),(1523,140204444623049),(1524,71939757254703061325463715),(1525,1720444882482815007),(1526,8523251547150365376681),(1527,4612194985665668710460),(1528,563012083211141161),(1529,196819964190758),(1530,1148548761561784510),(1531,8670825501939333480611),(1532,1720444883825385566),(1533,140202632265839),(1534,210564866211900),(1535,855787295844130979),(1536,13135225823437870047300),(1537,1387190602873372722),(1538,14765162565),(1539,1711436585461702716),(1540,11363757330148186365977),(1541,911217564834510596294926811183),(1542,8781713157805590569165),(1543,72846562340430663319314588),(1544,71938096872088344611627174),(1545,1896048432230318116),(1546,117658147291287),(1547,122060489285830),(1548,8560226109437932544153),(1549,1062978720179642575),(1550,1035941175671111782),(1551,15121510078609214046209153087049875460),(1552,13758865564),(1553,8523251548799699968169),(1554,1144042956669296749),(1555,210015244501051),(1556,107603032057848774280364100),(1557,8338932739496235008195),(1558,8892402627248079315142),(1559,69823399079013472785457310),(1560,968387181260513431),(1561,1071983718196175011),(1562,8818561578617231671459),(1563,136904701313193),(1564,1053942376752324662),(1565,136902688039081),(1566,2292105426830165765949484571869188),(1567,11806479189566885912624),(1568,103914050592914),(1569,1044957722989633672),(1570,1148547113099706558),(1571,8781713157803979694253),(1572,11437260581316170539046),(1573,100066833408057),(1574,3858156880637391879129872562009310750438457350),(1575,136901614297225),(1576,2287666511907308044324),(1577,229255087276082),(1578,242662544862056434120058617881),(1579,69520245219352135603650710),(1580,118478825837213285475287046),(1581,1603340298128564265),(1582,229254751731771),(1583,140754200355017),(1584,188180185188519328770460614660),(1585,1053963273782206618),(1586,140754199961753),(1587,1022421581367271574),(1588,8670969634721742938284),(1589,1148547113099509926),(1590,1062978718233223331),(1591,15121652085187000624538223610226065412),(1592,1067474072395817132),(1593,7932955736791659724953),(1594,11806425148020893351977),(1595,4686017989107923009592),(1596,1387141124581638164),(1597,2089281327771039405301756061679620),(1598,999917328870596761),(1599,122060220588185),(1600,15385530367275342118953),(1601,569483248557709473859642834972),(1602,2515296122368746694291070814126084),(1603,572023679438250025),(1604,14647124667723489001476),(1605,14429184023),(1606,767577836680113498797893812246),(1607,1387175209643384873),(1608,1153042464845824152),(1609,128657827389637),(1610,195720318058537),(1611,207265190150185),(1612,8120655913),(1613,170428463505446),(1614,1071986469458256035),(1615,136355146301539),(1616,927837191354384408),(1617,1040449725517078678),(1618,1144020970262388862),(1619,1144014369366466619),(1620,1030031100196445177233518551090),(1621,8892402627248079429833),(1622,1080956277935153192),(1623,1342130966160039973),(1624,4169446102448839639090),(1625,66524480495657),(1626,120960977592474),(1627,14765711381),(1628,9150639029325103300719),(1629,196271215050812),(1630,9150512897751291936888),(1631,7600842277073078861864),(1632,28110846062271158846357508),(1633,2580789),(1634,1243024835114868754),(1635,14430011540),(1636,129207314743448),(1637,1071986469458690091),(1638,1896048432230318100),(1639,77682376290325531360313508),(1640,1387159816480686109),(1641,36573806351877332951031849),(1642,10403119253),(1643,855785096552505507),(1644,1333096278779019272),(1645,162731479343111),(1646,8781690634857772146863),(1647,193132549993065123368197554182),(1648,990912328639266975),(1649,129206710583459),(1650,129206710624419),(1651,1612413468551208998),(1652,999920078253908120),(1653,128106796474565),(1654,231454110531634),(1655,14094073949),(1656,15532581896262674595862),(1657,943375297446468557990579855410),(1658,13154549843),(1659,13154017301),(1660,1715904447135498260),(1661,139653412798563),(1662,14765711556),(1663,8781713157804047007941),(1664,13624737989),(1665,120960373579976),(1666,136905372786872),(1667,1040453573203165270),(1668,508940846713208873),(1669,1720444884228071486),(1670,508965587268288553),(1671,1607854893543809118),(1672,572019282264440900),(1673,9372026982006203859012),(1674,1747441190875791432),(1675,117661368910023),(1676,1794196),(1677,112163609436357),(1678,1049456924771803284),(1679,3121467),(1680,14056842373115293614154),(1681,208922041360443),(1682,85772108750997),(1683,1720444884026613839),(1684,14765670469),(1685,136353803739161),(1686,1035950523265114309),(1687,69521462844087434034585750),(1688,1387168615258095672),(1689,8892389116999288766630),(1690,1720444883556851791),(1691,23891640325),(1692,12629146746706792224430061777502388228),(1693,1042383294703539926719921176580),(1694,1387141674337247251),(1695,11437233557518980341782),(1696,14462675234789779685392),(1697,1085494518957334697),(1698,1441220604396503088),(1699,8523224525002509721750),(1700,1387163115082678308),(1701,13135468948544085753892),(1702,1896074820777869348),(1703,11806479187917081387033),(1704,1607847196761096233),(1705,195728305258604),(1706,15533194430345103900774),(1707,999920077515251867),(1708,4464621033075992297528),(1709,970660447901263577446470516742),(1710,855786745484386458),(1711,170980635459634),(1712,1711489362825150524),(1713,1896069325300359218),(1714,209464213651524),(1715,1085495067035615368),(1716,1153042464845832345),(1717,8117553796212875288733),(1718,29621708112329671178600470),(1719,2089303612203088261587729672962052),(1720,1441184869865873447),(1721,927841590474686518),(1722,209463542431794),(1723,8855310942778535420013),(1724,38386752472029849033523238),(1725,563012083076546601),(1726,230905831325756),(1727,1603350193397932105),(1728,10920981429183024775204),(1729,140754199847065),(1730,1751954682080706564),(1731,1085495067035598984),(1732,11437553313642615029798),(1733,8781713157805590405295),(1734,115463853326510728799469615),(1735,169328549183533),(1736,140754602909886),(1737,14462490573459618586658),(1738,14093884491595019575358),(1739,229263408775218),(1740,1724948484660322345),(1741,12175256455500821782597),(1742,208922041360492),(1743,8781695141208057569449),(1744,120960977502356),(1745,59380540596265),(1746,7748194932568920649095976520384518),(1747,7018411948854286449054533474811925),(1748,1711436585125912645),(1749,1711563579859771433),(1750,117572721930475793989894150),(1751,208922041360444),(1752,5050909321196418182810300444950690),(1753,9187564044323074261144),(1754,9408897926320587399322),(1755,1144045709810909342),(1756,569509848800016688719550759062),(1757,3121473),(1758,69520023853916902279889046),(1759,9445732879216380444824),(1760,1148550411768807614),(1761,131954214576300),(1762,1148547112294277310),(1763,584378731273521082861757259978),(1764,195717969240100),(1765,8892402629997261094961),(1766,1720444883825385534),(1767,72542707243241762295095399),(1768,1720444883556819023),(1769,140751247286432),(1770,208915598630941),(1771,1630365194897940554),(1772,25503178877),(1773,569519521387309359252769357974),(1774,169328549142548),(1775,8892402627248079167657),(1776,14093884491596361850967),(1777,11437553330685045260313),(1778,1153061708111863998),(1779,1062978720179380399),(1780,1153054010657964233),(1781,1896052830545313828),(1782,77380661380285835404099735),(1783,120960373170323),(1784,71032767543893887709749302),(1785,1878060973500547109),(1786,1148547112495440047),(1787,873801144262352950),(1788,1144027566728003710),(1789,72846488553457668425375913),(1790,999917328870596767),(1791,1153058409979240617),(1792,837769594638147638),(1793,8781713157805590503619),(1794,13135468926553584599060),(1795,130307363242181),(1796,124808261599429),(1797,1022438075786690760),(1798,8117553796212875288723),(1799,131405465313438),(1800,1715905546915610656),(1801,9408879925118163730598),(1802,9372026982006338330692),(1803,1035952722691031239),(1804,1058467972988494019),(1805,574474002033287802400930152614),(1806,208915598770235),(1807,113261375897724),(1808,210015244574767),(1809,1153061708111470767),(1810,8389492777),(1811,124259512377522),(1812,1153061708111790287),(1813,11437526295343385591830),(1814,136904768413849),(1815,572025878461472809),(1816,5152326321881675633144491138203818),(1817,12684984469),(1818,7010591510958326538409),(1819,195720318345284),(1820,169328817659945),(1821,113261375897751),(1822,1153061707239186583),(1823,102265051635863),(1824,1080966173539803194),(1825,12215189561),(1826,93094003481842737564024886),(1827,102265856147493),(1828,72544035516921254400467002),(1829,4058770141606545268804),(1830,13208440772759500021833),(1831,209465488687163),(1832,1071985919098437707),(1833,614088990132462226343023542340),(1834,1630414673927848043),(1835,97318457401512),(1836,140204444467390),(1837,77380107892411725147373768),(1838,136905372795064),(1839,8670956118424228823199),(1840,77380144848943669944123561),(1841,1153061708514443471),(1842,140754603090127),(1843,1148548761762881719),(1844,11031495253841127014404),(1845,25233924151),(1846,72846562344937562891083951),(1847,88521290481813),(1848,169337274302588),(1850,1148544913472209071),(1851,842270998262964375),(1852,9187550532427431878822),(1853,119860459299015),(1854,71939794188730202729169068),(1855,927843789497942074),(1856,986403780874027162),(1857,210563859537958),(1858,1810604),(1859,819742003801809045),(1860,16712081609),(1861,1144046254264148023),(1862,633902376736029476273035395222),(1863,9408956492909435535480),(1864,65304572463278751731050665486145601540),(1865,169328817414163),(1866,7932955736241568293017),(1867,12684927138),(1868,66527030820923),(1869,14832853164),(1870,8781695141206715383966),(1871,14094456506474539180094),(1872,1085494517682479270),(1873,596758434229790089760484769832),(1874,1085498917607686291),(1875,563010433741979690),(1876,1148549312122437783),(1877,195721459228713),(1878,207266331197499),(1879,14094270612),(1880,963885232645791938),(1881,127008827957394),(1882,72543740522151658934304928),(1883,8560226109437932535960),(1884,72846562340430665466871964),(1885,3456755715068729765043245875887660757487321092),(1886,963883581633183830),(1887,8523364145386782736542),(1888,122060556427466),(1889,77380144857964063808143528),(1890,1085498917339250839),(1891,1076489519061254295),(1892,1144032517013389438),(1893,9445782426513024032965),(1894,131406606360739),(1895,990912328639307978),(1896,1144045711958466686),(1897,77380144857966262831538351),(1898,8781690634858913095846),(1899,60453117100285434277314708),(1900,1603421121025130564),(1901,1040449724778561682),(1902,8781713157805590667459),(1903,7010591510957521100953),(1905,141302211166404),(1906,8523301092793580413097),(1907,7010591510958125162646),(1908,115461875499154),(1909,1148531167764930743),(1910,7010587004609718722710),(1911,1000352269940497351730329354272),(1912,14020642520683947442296),(1913,9445881505704490492057),(1914,14056698240332883968026),(1915,4612172441275964211226),(1916,127007687327907),(1917,1148531167496462499),(1918,8855473093253559672903),(1919,76775275867550358602489969),(1920,4685954936513512267817),(1921,9372063010806175875170),(1922,15533212478831359664196),(1923,9371999924124690358340),(1924,74962034928231246239137854),(1925,9150665994297884475495),(1926,1711499815500619836),(1927,15533275502830749679638),(1928,102265185853589),(1929,8855274894738653503546),(1930,76775940184558277226954814),(1931,579412160151541565204149887030),(1932,1062978719843868847),(1933,1693493109143355513),(1934,9372063014108335407312),(1935,16108044397),(1936,68311208692247067823997091),(1937,1148538865957093578),(1938,77077655067571434596974789),(1939,16644489273),(1940,1144031961552986185),(1941,1144031966519083129),(1942,1004423126514516126),(1943,120960977461407),(1944,1117010368755073144),(1945,117661167190140),(1946,117661166960761),(1947,72543150109230114912059504),(1948,28253823031),(1950,1035897741605986411),(1951,1053968765165731951),(1952,963857192078999703),(1953,963883583378350277),(1954,990907379225968795),(1955,1049456374747553989),(1956,67103316034420153043402910),(1957,67405695085809241557319838),(1958,628943057840675982739585441860),(1959,628944270603886789641745842244),(1960,1144014369366941753),(1961,999920078253785285),(1962,1144050659156885630),(1963,108314982973596),(1964,1053953926456688786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db2739c09107c9 0x2df45a64b6d85d6 0xecc14e806e9dc3 0x17844b64f3b81aa) (w 0x7844f445e19302 0x1a744cd4f5b933e 0x7844cf4f5d932e 0x279c7a8872e83c3)) (q (w 0x383628d8e0c9ea3 0x15a27afc01309be 0x37327acca2b1eb2 0x311c73e4f6196fa) (w 0x9041b74e7d858e 0xafc16183371e76 0x27427b1c0b70572 0x3c2e4f389e51e16))) (q (q (w 0x14342918f6307cd 0x18d40f88f3a9ec7 0x3c4458e859d1ec6 0x123c0448def0a46) (w 0x39f44fb8cff0e4e 0xb1c15f82b91e32 0x74446a8f2f0a1a 0x14347a2856a99ff)) (q (w 0xfac797859d1cfb 0x15aa67fccff1e5e 0x3cee0d180870a36 0x2227a5c5131e95) (w 0x15ba7b1c2c713ee 0x197433087250712 0x18bc31486de9ecb 0x197c3ac85c69ecf)))) (q (q (q (w 0x77c667801e8eb3 0x3da66a985fb0cee 0x21fc735876b10dd 0x19543af8f691086) (w 0x35cc60e85d50eb2 0x15a420d83db18d6 0x31a413180410a1a 0xdf470f804308da)) (q (w 0x2240458f2f163a 0x235467f8a2b1c32 0x1bd43b8475983a2 0x2240458f670b8e) (w 0x37a40f88cce9ed3 0x307421d801f0c66 0x21b47b4865f0bce 0x34042368e1f0eb2))) (q (q (w 0x224045826306fa 0x28ac6348b1d0ad2 0x33fc46a81d11c32 0x25921becf2f0a1a) (w 0x29fc3a889bf0a96 0x262a3acc35f10ee 0x1d644f389771c5e 0x1d663b886330466)) (q (w 0x25d27b4ceff13c5 0x19dc7b5c9891b32 0x1d4444b8aa10e82 0x18bc31a82331ed2) (w 0x3545318c910eb2 0x37bc1cb85231d0e 0x34041c9846708da 0x3d8c7b2872702a6))))) (q (q (q (q (w 0xafc1eb8f191bce 0xee420d82c707ba 0x143467f88d503a2 0x1d661be858b1e5e) (w 0x3af27b1c59d06f9 0x22645bd8ad11612 0x174c2f38c1d0eaa 0xe2400b866310ce)) (q (w 0x15bc34984e71da2 0x14341dc8d011eca 0x3b467978f5f0b16 0x162c65e84a50ea1) (w 0x30727b2c86d0116 0x18bc314801f0876 0x22c43688711eca 0x7441dc8ed1084e))) (q (q (w 0xdf43ac8f5f11aa 0x7467b18f2f19fe 0x15c40b981a302a9 0x1d6610c862086fb) (w 0x25e246ac2c71da5 0x26344e989e519a6 0x7740444cd3933e 0x3b46163875e99ff)) (q (w 0x3b4e4c980e312a5 0xdf600d849706f9 0xdf27b1c34d1425 0x1a545f8437d8a32) (w 0xe242b84bf18cd6 0x263449289629ecb 0xbfc0f84f69937a 0xc0417f8b089edb)))) (q (q (q (w 0x18cc2164f6f8e56 0x278c0e389e89ee3 0x3dce1318662838f 0x35927bac62f0859) (w 0x15f40e84f77979e 0x273c35389d683a3 0x1a7434b89cc9ef3 0x2c945f24f799ef2)) (q (w 0x12ec7914be58e86 0x126a791cd01085a 0x3dee2b48e7d011e 0x26341a683bb19a5) (w 0xd364cf89e512f2 0x16743b6857d0b8d 0x3df6009815499a7 0x334e791846d19a5))) (q (q (w 0x37060e8859d1b81 0x26744c583cd1e29 0x3c8e1e089989e2b 0x15a27bfc3c1133d) (w 0x3e06680842d0976 0x24627c1c57d1ef5 0x26627c2c9871872 0x27ec5924b9f973e)) (q (w 0x3b664ee89e91db2 0x2e7a7c3c5351015 0x26325cfcf85079a 0xcea7c2c99f079a) (w 0x38fc0618f7d0442 0x3bb47be4f898ade 0x18f42b78e3f0186 0x166c24d859f1f12)))))) (q (q (q (q (q (w 0x21e456f8b9e8187 0x2e7e26a872f1f0a 0x2b8448c4eed9896 0x27944c5866d1222) (w 0x3d54776899d13b2 0x2552570c5990b16 0x27aa776c9570a8e 0x3d5478a8b9f0696)) (q (w 0x1ac0618ae10c4e 0x162c0e8841b085a 0x37047c185990afa 0x2b8678389e68187) (w 0x29fc5e08f3d0e99 0x3c8c43c887715be 0x106c1a984d50e5e 0x2e7e20d8ae10b16))) (q (q (w 0x27445e086a714d1 0x162c5cf89d913ca 0x1894319841b15c2 0x30e6e08f830186) (w 0x38ea534c1a51e21 0xcd4199803f0436 0x30e28680c295c3 0x2b825cfc3bb1319)) (q (w 0x148c06b80d506de 0xe6c659886e95c3 0xbf443888371062 0xeec5094dc185f6) (w 0x20dc418886f10e6 0x35447d8bd51076 0x21a47dc52301ae 0x1b6405c8a13993a)))) (q (q (q (w 0x32ca783c56b1cfa 0x32fc73f8cbd0736 0x1adc5b94f158026 0x15ba791cd010c7a) (w 0xfa79ec56914d2 0x150439581010bde 0x9b406a80889f07 0x3c5470f426d80de)) (q (w 0x197c324826d04ba 0x39fc6438cbc9f13 0x1af47528df9197e 0x4740928c56990f) (w 0xa742e88c9105b6 0x2b840f8806f199e 0x3e241d985ef0cb6 0x11b473e858b190e))) (q (q (w 0x148c79e84950856 0x334c3128dc103a2 0x3c1a08ec0c31e46 0x2df442641258b3e) (w 0x315e1a98ae295c3 0x49437a859f1d95 0x3c8c2158523023a 0xb6c164411d8186)) (q (w 0x23ec78a822700de 0x12547c485ef0cb6 0x74421585231e7a 0x3c8c312811d069a) (w 0x80453e41258186 0x307465e8d7306ba 0x1af475286bb197e 0x3c8c31281250d26))))) (q (q (q (q (w 0x362092c11d0186 0x2e471f81990262 0xdac2cf856b02de 0x11c408e81250a46) (w 0xfa061c0c31e46 0x47619d8333143e 0x5140a78a1300dd 0x53e2cf8b1c824b)) (q (w 0x5be670848f024a 0x12c41a6cf3d0a45 0x30e2be80c31ee2 0x23ee2f786490cbd) (w 0x284e2a080b71611 0x30a50fc3a106f5 0xf1c4be40c38a1a 0x334e270849a990f))) (q (q (w 0x3dec6318a690a45 0x2622752c57d1b83 0x334c2b44f078876 0x188278ac59d0ece) (w 0x3d027bdc6d5042e 0x854199833b06c2 0x3e264fd8e1c9e83 0x2f12752c50d1d49)) (q (w 0x1d5c635865f057a 0x179c60d8de50b66 0x6947be4f8b988a 0x1974740806b0d9a) (w 0x179c680842d1f02 0x273a7bec62d1836 0x4927c6c9971592 0x7a7c7c08d0dbe)))) (q (q (q (w 0x387c60e8015177e 0x3e4647d8088977f 0xc325dfc013177d 0x37e27c9c989068a) (w 0x387c60e80151b9e 0x71e67d81c69b9f 0x71a67dc0131b9d 0x21dc56f8a7f0e9a)) (q (w 0x24444c24dcf90f2 0x24444cd4f95932e 0x71c7ca869d1312 0x21dc6e78adf14fe) (w 0x66473e491190f2 0x15ac23685c91f2b 0x3e5e2be859d1f02 0x188273ec57d1cf9))) (q (q (w 0x179c366865f057a 0x39fc2aa8df89f33 0x3d1c0618f7d1f32 0x3e5c73e85990b36) (w 0xb043314f479d4a 0x9741364f7d8cba 0x3df424788fb0cbe 0x5d43b885d084bb)) (q (w 0x7b4030808884db 0xcf4121826d00de 0xb1415d8dcf0e5e 0x3c2c291825d0d26) (w 0x106c67d8f7d091e 0x24441af40618afa 0x1bc16c82c9042a 0x3cf406a86550cb6))))))) (q (q (q (q (q (q (w 0x22421585231bde 0x11c423680610bde 0x18dc31c8f0b19f6 0x39f42c5859b1e8e) (w 0x3e5c2be81d10836 0x355a030c0c31d4a 0x167c7c0856b08da 0x186286857d00c2)) (q (w 0x1cba061c0b7007d 0xbc4405425d9112 0xd7e178898a84db 0x1782238c3bb1311) (w 0x17864c989810776 0xdec1bb82ab04ad 0x196e2a4895e86f7 0x197c7078cff0dbd))) (q (q (w 0x244624a8ece9113 0xbec17e85551061 0x3e3c2b54ca5994a 0x222267fc9110b3e) (w 0x12546e346498c92 0x371e06b8eae9aaf 0x66437a86f70b99 0x373e2cf8b1d024a)) (q (w 0x37be0d481a10ad9 0x268273ec3c1132d 0x2f401f4ca7994e 0x3a962aa899a817b) (w 0xce2767c4e308a1 0xff27a3cba11c76 0x152c4d14f8f82ca 0xcea695ceed1a56)))) (q (q (q (w 0x15a2776c333023e 0x38ea7cbc5130b32 0x8045f14f9981ee 0x3e6e34e884c97c7) (w 0x3642727ce4f0fa1 0x19dc6d14d918ed6 0x3e7e1dd89849f3b 0x1827d0c28f12e1)) (q (w 0x32427d1c1d11b22 0x1caa7d2c73106ca 0x23c7884ca5994a 0x3cf4631849b1f4f) (w 0x196c4dc4fa98a1a 0xd045c0465b9356 0x3e14100869d1416 0x274c4f08979131a))) (q (q (w 0x3922505cbd5133e 0x25ea505ca0b0aaa 0x27a44ea89e31f3a 0x30c6de4b819342) (w 0x3e946528cd70e4e 0x33fc4888cfb1416 0x34642be850d03a2 0x18d45c0842b08da)) (q (w 0x15f47d48fa300c2 0x335c5054ca59a32 0x166c2cf8cfb0112 0x5d42e885c90e62) (w 0x7445c08ca501aa 0x11b468c857d1f46 0x3cf2505c0610c6a 0x14345058b819a02))))) (q (q (q (q (w 0x2e02505cd190afa 0x15f42868a0b0c5e 0xcca505c0611a32 0x18a45c04ca58442) (w 0x14342be8d191416 0x1a7404f406180c2 0x27844bc898d013f 0x21c67d4a0b93a6)) (q (w 0xd3267fc0890116 0x37bc0834e498a1a 0x27ae4f5898a820f 0x37be32e8f7d0dbd) (w 0x2b8a7c2c6b91d71 0x151c4da4f9d86ba 0x3c8400a4fa3934e 0x3e961e3898a9e43))) (q (q (w 0x24a43cf4f099e12 0x274c3538f9c9f53 0x2f027d5c9e512f2 0x16747ac4b4b9696) (w 0x3ebe571886c9f5b 0x301a7d8c26b0729 0xf1c4c24fb38752 0x3ede74589889f6b)) (q (w 0x325a7dcc2e91a19 0x7a44bc4c978cee 0x3ef611c82c89f77 0x1a3e335868f180d) (w 0xba44c487a112cd 0x21ac688886c980f 0x87400a4fbf803e 0xbfc10ec5eb1e42)))) (q (q (q (w 0x162c7df4fc18b36 0x18827dfc41b1eb2 0x3efa7e1c4e309ce 0x318c0a98f150912) (w 0x3efe286806103a2 0x175c0f483571569 0x106c437886b106e 0x1b40fa8fc0956b)) (q (w 0x189c7068ab5085a 0x18947c08d0119c2 0x2ad628680611f7e 0x32fa7dfc11315c5) (w 0x37e46b98e1f1c5e 0x113a717c58b1ebe 0x3e2c364846717ea 0x1cba233cc1b03a2))) (q (q (w 0x20dc4388357192e 0x2fd6515886f003e 0x21b441b81131f39 0x1caa089c86f003e) (w 0x2fd42c581130602 0x1842f3850d0836 0x2b8a089cab508ce 0x21b4349838b09d6)) (q (w 0x162c4378041007e 0x3834670865d0cc6 0x34042168f811d02 0x306c28681130c5a) (w 0x119c0308de70bce 0x189c7914113956a 0x5441ca44eb8c4a 0x44c17f826b002a)))))) (q (q (q (q (q (w 0x2ad460d8de709d6 0x21ca089c06103a2 0x10419e83450672 0xf1c4c344eb807e) (w 0x12c40a5806e956b 0x3eb25fac5690ad6 0x21b264bc0610a1a 0x21ac2758c9718ee)) (q (w 0x324c706886f1076 0x1840e88f590b16 0x279263bc1130a1a 0x3c5264bc9d91696) (w 0x3c72740c50d03a2 0x1d3278ac63708da 0x29fc6008f1d9ef2 0x300644688871082))) (q (q (w 0xe34132859b0029 0x300478683971e47 0x162c17f841b1a26 0x3e2e215806e9803) (w 0x30027d6c59b1e41 0x74478a8c9319c2 0x3a040308c770a1a 0x1a9c5234c018226)) (q (w 0x3c564ec89e513a2 0x2f3c6148fbb0bf5 0x3f06428887915be 0x18cc23e8f031e2a) (w 0x143420d8f810ad2 0x30040898e81179e 0xe5c7e08c969d03 0x3eb278ac41b1e07)))) (q (q (q (w 0xe345ff81ef03b6 0x31dc17f81d11e2a 0x3a046498ce10226 0x27a20f7c0610a1a) (w 0xeda5a5c9dd1696 0x3a04649856f0296 0x3dc403680610a1a 0x7447918c0103de)) (q (w 0x324c6708c7705fe 0x7be28680611d02 0x29da107c20f0591 0x20dc53bc85103d2) (w 0x52600c86f1076 0x30042f78be9186a 0x30d65158a37052e 0x28e47b686f90539))) (q (q (w 0x106c31c8c35071a 0x15a424a811303a2 0x2b94131856b02a2 0x1be60f780610a1a) (w 0xd4c558cab1177d 0x30d60a88df5197a 0x30d444485ef19fd 0x5445158a37052e)) (q (w 0x13ac558488984c6 0xbfc43780891563 0x1be47b88889071a 0x12c424a815104c6) (w 0x28ac2b4856b15ca 0x143403081d10836 0x3d7a37cc1ef0226 0x16cc18081531b6a))))) (q (q (q (q (w 0x30d60d480c69113 0x198a63bc2ff1f61 0x197a6fac56f0706 0x21bc4368c4b0fca) (w 0x1f9618082f906fe 0x21bc43686931f39 0x3834670865d1d46 0x21b42758fbe9d03)) (q (w 0xe3c180886f003e 0x37be2c58def0ace 0xc041bf80891c61 0x13ac34e8ae29c63) (w 0x21bc41d801f10da 0x3a8c61a8f5e9d47 0x98c134806f02f6 0x355c2c58e31072a))) (q (q (w 0x30d66fa856718ee 0x159c1c783011801 0x3a062c5841b1d02 0x3a0478ac8891801) (w 0x143403081d10836 0x3a0608986f903de 0xe3c131814b1f15 0x7447408727071a)) (q (w 0x44c31e81ef00c2 0x2fde17f8bf69d03 0x3e1475c8aaf1bf1 0x2b5c2ce886c955f) (w 0x2abc393833b10e6 0x13ac397887714fe 0x10401f80890116 0x12c47068ce110de)))) (q (q (q (w 0x3a047b8806b00da 0x143403081d117ee 0x3a0637c858b03de 0x1964600816f1ebd) (w 0x162c3f2839504d2 0x106c78a8df50ace 0x1c9c2b38b6282df 0x7a43d988728cb3)) (q (w 0x10401f88370676 0x1c9c32c8e0d10de 0x31da0b7c39702de 0x5ba3d9cc6d0ace) (w 0x1be43d981130a1a 0x3a040e8806103de 0x1a4c35c8fae82df 0x21bc1c184eb0cc2))) (q (q (w 0x3dc42588e0d0ade 0x162c2868e8102de 0x1840f786f90f66 0x16746f7416f83a2) (w 0x74403086f90f66 0x14346ab811302de 0x167475144eb83de 0x162c27586591c1a)) (q (w 0x1840f786f90f66 0x13ae089816f03a2 0x37d4258859d1869 0x2240458ab08fcb) (w 0x19647068ce110de 0x1ecc0b784eb0fca 0x1840e8841b0df2 0x44e0f781130a1a)))))))) (q (q (q (q (q (q (q (w 0x2abc393833b1c5d 0x3dd4036806b03a2 0x14347c0858b19c2 0x22c044803f0082) (w 0x7a453a883d14fe 0x20dc311883b0836 0x18bc6808e0d0c62 0x1d820b7c11300c2)) (q (w 0x44c0b787690d72 0x7be0e8806117ee 0xe3c314830119fd 0x198a275c5671a02) (w 0x15bc67f85e70106 0x44c28684eb1c1a 0x7bc0e8806117ee 0x7be1c586628107))) (q (q (w 0x7440898d910105 0x13ae7b38d008107 0x22c1318a391b22 0x28ac2b48ae50112) (w 0x1840e88bf70106 0x5ba041c1130a1a 0x15bc1c186610d72 0x1434030862f1a02)) (q (w 0x1caa0b7c0830226 0x196468086291c62 0x1ecc089850d09be 0x33fa2b3c1d100c2) (w 0x38346fa86f98bce 0x1843d9850d0ace 0x32ec2fb456783a2 0x7c43885d50cee)))) (q (q (q (w 0x159c23388891076 0x5bc04183970836 0x5be0e880610f66 0x22427586f90cbd) (w 0x119e2588f75092a 0x119c2f7821d0c91 0x12c47ba849500c2 0x1d9c32a872a843b)) (q (w 0x5441c18297043a 0x15a42b58ae5146e 0x744041816f1456 0x20e089850d00c2) (w 0x20dc5c38f0110e5 0x17c4435886d1076 0x5be31186311c1a 0x5bc10ec2ff1e45))) (q (q (w 0x119e6498ce10b16 0x219c447886104f9 0x294c314884315be 0x21b434b866b19fe) (w 0x20044148871003e 0x383420d855110d6 0x119c10e827d9926 0x1f3a10ecc9319c2)) (q (w 0x1d8433684350d26 0x188c3b488671076 0x364410e44678c5e 0x2fd417f825e843b) (w 0x1840e8821d1eb2 0x87604181130a1a 0x324c2c5816f04f9 0x19ac4fd8a5282df))))) (q (q (q (q (w 0x21d4233801f1e1a 0x21ac438816f0b5a 0x5be6498e0d0836 0x3dd2114cb870451) (w 0x324c2b7814b1842 0x1842868113043a 0x3c3459b425f8106 0x226444b88411542)) (q (w 0x2f3c5a58f790e9a 0x162c20d825f04fb 0x7441cb816f1df2 0x20c649856f0702) (w 0x1842868113043a 0x119e3b48bdc84bf 0x3c32275cc210859 0x310477682331aca))) (q (q (w 0x106c27586350a46 0x119c5e78f1f072e 0x16c400a872b03ae 0x7440b78ef904be) (w 0x338470683970226 0x324c2b783810296 0x18410e850d0106 0x8cc7bb8f0c82df)) (q (w 0x8a462081d71dda 0x3e0478f86350a46 0x3be414b8f750122 0x28dc258849b0706) (w 0x15a42b58f5917ea 0x8741cb816f1456 0x1840e8841b0106 0x5a030c1130a1a)))) (q (q (q (w 0x14646708d571efa 0x44e7938ae28107 0x8e416486931e12 0x1a4c0898e5282df) (w 0xa7403784b70e2e 0xbe41c58f5502de 0x18f416e841b0702 0xb0450e806e82df)) (q (w 0x2b5c4c3421d84b6 0x3ed43538a7f0453 0x1cbc26a8ae310ee 0x8e65a58c971e4e) (w 0x90c08381210ba1 0x1bdc571833d0672 0xb7410a82c90d26 0x3a5c64b8b4b0472))) (q (q (w 0x5bc10e838d072e 0x74420d863d05ba 0x15bc0a5801d0036 0x103420780830a32) (w 0x3c0c14e410780c2 0x1bc0f8825b05b6 0x5c08384250c66 0x7420d859b0b32)) (q (w 0x103c041814b0b16 0x103428c856f19c2 0x139c38b410780c2 0x2d247e1412189b2) (w 0x484144838d05f2 0x87414e4121802e 0x486207812105b6 0x18820b7c2231f85)))))) (q (q (q (q (q (w 0x4847ab421d856e 0x1caa090c01d03e2 0x189c0e881210702 0x33842b7814b081e) (w 0x41c0308519081a 0x48612d8f2c820f 0x7c4212806f199e 0xa72111c01d0c7a)) (q (w 0x3d5c12fc25b1f7a 0x744111859b002e 0xb22111c70b0dea 0x166c00b8297842a) (w 0x325c2c58fc10472 0xe5c38586f503a2 0x52c11183830836 0x1bc090829c8447))) (q (q (w 0x52c214801d03e2 0x48611186270e16 0x15bc1c0840f0e55 0x41c090840d0a32) (w 0x20c28c8ce10ade 0x41e030840d081e 0x41c03084270c6d 0x8a45ad8fb68243)) (q (w 0xbe408941f18ea2 0xb64164838d0d26 0x166c00b821704b6 0x343c48c41138b16) (w 0x162c08989d913be 0x344c78f81d11c2a 0x109c31f841b0b16 0x44e0a5842900de)))) (q (q (q (w 0x1d340f886930eb1 0x1d0470a888714fe 0x103c2058113072e 0x106c2c58d131e3e) (w 0x41c09084270c7e 0x20c28c856f19c2 0x41e030840d081e 0x41a089c0e31289)) (q (w 0xb0431041078b3a 0x20c6e04121857a 0x88e28c840d081e 0x1d02083c061020e) (w 0x266211cc743095a 0x9dc2e442b78cda 0x1464083856884ef 0x276a083c061081a))) (q (q (w 0x1bdc60842c98bae 0x174403782270e1a 0x103c00e8429170e 0x89e3b786230c62) (w 0x8a63a686a70451 0x167c2cd8227002d 0x103428c856f0296 0x3d3c7828b8e844f)) (q (w 0xb6c38b86930466 0x106c2148b8700de 0x89c2df876f081e 0x1664318862f0b16) (w 0x36442078f7d0c46 0x14642b7814b03a2 0x166c00b8107081a 0x3702113c0610b3e))))) (q (q (q (q (w 0x5c7be82270a32 0x1034207859f0b36 0x32544b9422780c2 0xaec10e43839232) (w 0x1cac1c08f6d053a 0x9f210ec25b0c76 0xb6436b825f072e 0x10a4037821d0c56)) (q (w 0x103c205841b084e 0x96e21d8fb6843b 0x3c7c44c88410705 0x89c2c5821c84bf) (w 0x41c6c8856f0296 0x5c207808303a2 0x14642068ce10b36 0x88c030410780c2))) (q (q (w 0x14642068569020e 0xe8464b406180c2 0x432083c9e5133a 0x15f403041d193f6) (w 0x7a41aa882e80c3 0x25d44f0899b12be 0x88e5188be2843b 0x267a113c28d0cc5)) (q (w 0x804172427d973e 0x25b44da89b71302 0xb661e08ca6851b 0x15c2172c3a9192d) (w 0xd5628c801702a2 0x10964e88b4d13b1 0x241c467827f13b5 0x9fc4e944679276)))) (q (q (q (w 0x373449b89031196 0x21dc5698a7f08ce 0x3a6a26ac35310a2 0x15f428f44d99aba) (w 0x1aec32e44eb8a1a 0x38ec6ed4567892a 0x1af46c545bf802e 0x195617c8df68c93)) (q (w 0x5c00988c51d79 0x4c65e46d7802a 0x54c26c8a2a8deb 0x276c5ce89e089b3) (w 0x8c6118874e8df3 0x52385c30110f5 0x26f2386c3d907ae 0x2c723acc9af086a))) (q (q (w 0x3e944f347b39d36 0x20be7bc874e8fcb 0x1d347db869d1f69 0x194c1c948618ea2) (w 0x15b6572856d0e52 0xdd21e8c80d07a1 0x38fa435c3a105d6 0x2042b485710b02)) (q (w 0x16642898c170a7e 0x177e2ef860290f7 0x280a444c0f3007d 0x2db459f818b0162) (w 0x1a9c4cc40b185e2 0x10f4021418b932e 0x39542b448c58202 0x214c5508b250ae6))))))) (q (q (q (q (q (q (w 0x21e45508b30943b 0x3242904a3790a2 0x7a42b9841b0626 0x25cc5918c290752) (w 0xd4c5e7850d146e 0x21e45738aa115be 0x121c51e4a3790a2 0x1f5c40683ff0552)) (q (w 0x13446a085fb0cde 0xdc41e48b53107e 0x3cfc5a38b4d1f76 0x276c7bf89791f56) (w 0x28bc51b894713a6 0x21e443f8adf10a6 0x2f3c2a884d510a2 0x28de74d85c689ab))) (q (q (w 0x6fa51cc57d1bd1 0x330251ec19902da 0x366a529c4a902d6 0xa040b584cb076a) (w 0x2f0459d8a490952 0x22644208bb1021a 0x1d3444b88531542 0x132e2668d9a876b)) (q (w 0x292620d8b8d00c1 0x21e456f8aaf89d6 0xec01c86069563 0x1a046d48e369663) (w 0x1d0a59bcaa115be 0x21e455083ad03b2 0x13020ecc8810f12 0x12b42fb4b498afe)))) (q (q (q (w 0x7fc3598bf29697 0x1316262860283ff 0xfea5b1c013197d 0x2d225c6c0990136) (w 0x1a1c24784f70856 0x2d2603084ea89ef 0x3a6c2e881751a31 0x1a2437f870111c6)) (q (w 0x31a226ac4d51692 0x27ec22f4b8f9d36 0x1bd21bcc379173f 0x180a5e0c3d907ae) (w 0x13625fac6b10872 0xbfc5f444d98602 0x3d943304be98bde 0xf5c37a84950d76))) (q (q (w 0x17b476e4c0187b2 0x1eca608cbe910de 0x1af437a81511aba 0x300426c8c110d76) (w 0x281a600c2f90a1a 0x2df421249fb93f6 0x250c46b83b50e9a 0x30464e889d90d4e)) (q (w 0x25dc4e889fb172d 0x13544f28b490cce 0x30a62c58a3889ab 0x30d62f786490029) (w 0x125c2b3864906a9 0x13442cb46498bda 0x6541e4860315a2 0x21fc0ec8a2f0e96))))) (q (q (q (q (w 0x2c8c340872f1982 0x2eac2ea8a0706a6 0x219c414887106a6 0x30d441d80331002) (w 0x28ac572815104e2 0x15442be8a8b1222 0x14342c586490c66 0x5dc2e6474b89aa)) (q (w 0x238c0a58e9b0ada 0x1d2c37f87010d12 0x98414e456d8b16 0x373c7a2426183da) (w 0x1b42be8a8b1c32 0x143428f45cd8a1a 0x15b42c585cc8e97 0x5435e88fa8adb))) (q (q (w 0x1e422b3c5ef0ace 0x1b64290483b88be 0x3a6c3d98569091e 0x15b4030858b0a1a) (w 0x1bfc2c58a368a43 0x148629086890e02 0x24dc4818833134d 0x287469b86a70d5a)) (q (w 0x2b7c286858b0cda 0x15cc760456d9542 0x199c421888f0e7e 0x13ac0308a491a02) (w 0x2f3c2c584d50c66 0x9d42fc48338a42 0x8241e682a90ce2 0x20343e3864b0392)))) (q (q (q (w 0x10c40ca878b0fae 0x373415784d11a82 0x28bc53f8b47169a 0x21fc43b8adf10a6) (w 0x31fc793427590f2 0x151c2a689bd12c6 0x26bc79f82750e5e 0x244c4a389d313b6)) (q (w 0x18cc11685511066 0x14845e7858b09aa 0xf3634485cc84eb 0x36c29a853f1375) (w 0x3c9c13f8f0f0f46 0x30044c582e90fca 0x235c2c58b8f0d12 0x14344f28943121e))) (q (q (w 0xf362c583cc8a43 0x159c1dc86671ded 0x1af416e8267041e 0x5140a486f510de) (w 0x4d4247849500de 0x3a6c3d98e190ad2 0x14844ce82eb079a 0x17542c584d50a1a)) (q (w 0x52613a89e513a2 0x21543c888411afd 0xaa475386470762 0x2e7c5a9420f8cda) (w 0x1e743ec820e84cf 0x1344157819500fe 0x225c2128b470e9e 0x235c1b8856d1092)))))) (q (q (q (q (q (w 0x17544d68943121e 0x276413389d10d4e 0x13441e88486841f 0x29fc21286450e9e) (w 0x223c4438b7b10ae 0x3874210841d111a 0x1a9c107899d020e 0x17540a489d90cda)) (q (w 0x250c4e889ad13ca 0x18cc2a88275121e 0x594777410789aa 0x2c8c1e58cc100fe) (w 0x2ac439741498752 0x18cc4d385d506a6 0x2104557420f89aa 0x238a154c89904eb))) (q (q (w 0x1d2c0308d011ad6 0x1354319850d0afa 0xf360a88566855f 0x151c43d8c271325) (w 0x340427543d18c66 0x1352212c57d1f2e 0xabc083820f07a2 0x3e8c2ea8aae841f)) (q (w 0x83c44c8841084a 0x309a107c4d50c66 0x1754157899d0552 0x83e107810713a2) (w 0x1092154c2fb1581 0x3b82157c4d50c66 0xed6353874d076a 0xf4645f892b1352)))) (q (q (q (w 0x26dc461892f0769 0x10960b2894c876b 0x3e8c1e885470769 0x41c10782af1e6a) (w 0xabe2a884d50c66 0x83c1578c1113c9 0xfd2083c551020e 0x1d2a107c39906a6)) (q (w 0x340c2b442af80c2 0x238c35e8c46876b 0x121e56f8a4887a3 0x2da2268cc631b41) (w 0x2a145ca44d585d6 0x1c2c43645218bf6 0x14d61318649193a 0x5442b3c2ff0725))) (q (q (w 0x1af43858df910da 0x14d413186490d76 0x14d62c08e9b11c6 0x15b676c841b09d5) (w 0x41c4ea85d504e9 0x1f4429a89a084eb 0x14d64f485730ada 0xabc37f87010b8d)) (q (w 0x41c13a888d0a6a 0x14d66d789e8855f 0x28ac58e83cd10d9 0x2e3c34486490a6a) (w 0x27a41cb8b3b13ba 0x9d444682af0766 0x2ac478d4275820e 0x41c4ea85d513ce))))) (q (q (q (q (w 0x279c2cc8f28855f 0xabc31989b104ea 0x10ec4de4107820e 0x3e6c4cf42759372) (w 0x28544e942af93c2 0x3b2c27543cd939e 0x117c0a445358afa 0x2a8459b878904fe)) (q (w 0x220456986b10d66 0xd4c3978ae310f2 0x10ec49f88d31216 0x278434e8c568293) (w 0xf3411685510292 0x18dc31c85350b16 0x52608387711e16 0x7721e6c5ef03b9))) (q (q (w 0xd14599453584d6 0x256c2a589b48adb 0x1cfc1408a528b9b 0x252c2a88aa10e82) (w 0x2aec0e3867711be 0x41c4f1887915be 0x21440a489e913aa 0x2e3a083c1071e16)) (q (w 0x35c0c041498516 0x2134413897c8303 0x18de06b8d18838f 0x22a31cc4970111) (w 0x3354631464982a6 0x1bfe68c84eb0d4f 0x6d2385c8091b99 0x152c4df474b830a)))) (q (q (q (w 0x2fcc15186e68f67 0xa8e51788650d42 0xfa3e8cead1cd5 0x16b43af480981ea) (w 0x17b424b80828b5b 0xf745f480888107 0x20ce71e853e904f 0x1d92437c3e10ec1)) (q (w 0x23c04886c507ca 0x181c18c8b6890f7 0xf6c6f68e8c8633 0x12540a448fb85f2) (w 0x287625e851e8293 0x21a51bc1991e21 0x2cf226cc3df09b2 0x292621a8be31462))) (q (q (w 0x2142529c1a30ecd 0x2abe4218a8590fe 0x2ac600980151aed 0x1722560cc310a7d) (w 0x397c2b44ad1837a 0x23436d4ae59d36 0x12a45a546db811e 0x12440aa8570963b)) (q (w 0x2e72248c08f0036 0xf843b34b4b8872 0x2e7e0478e72973b 0x2eae4c48be312e9) (w 0x1a845da4bf3939e 0xeec77a46a1859e 0x2ed6178839b1c3a 0x2632600c19d0b9d))))))))) (q (q (q (q (q (q (q (q (w 0x267c4d789791492 0x9dc51b85229493 0x9de286857d1516 0xc9251bc01b0209) (w 0x3c4c4d04b7f96fe 0x2d7c4238b849823 0x88e1118b84908f 0x2772618c0151e6d)) (q (w 0x27a261acf790d2a 0x1d12620c9e10d3a 0x1dac71e4c47910e 0x144c62bc53f0a7a) (w 0x2494518882098d3 0x2c61dd80b09463 0x11b42e48f951515 0x326a236c57d09d6))) (q (q (w 0x67425c48839106 0x32ee16a8c50992f 0x15f4275846d1ea5 0x216334808488db) (w 0x32f64b6875b136d 0x266c4e78a991755 0x11b43994a9992ea 0x32fe1b387389757)) (q (w 0x32a262ecc5d112d 0x333413f4ccf867e 0x9fc3f98b3e999b 0x344e3d1827e9a1f) (w 0x355e1788d5f17c5 0x280a6b2cd751411 0x14145fa8b0317d6 0x202c51788990a06)))) (q (q (q (w 0x17543f887f50fe6 0xbc41a48b4097d7 0xdd405580929683 0x1fe41cd83bb176a) (w 0x343a049ce1d110e 0x2c1a687c2f1067e 0x27a44f08c4115c2 0x35ae5cf876695c3)) (q (w 0x2d0a6bbc5dd1ae9 0x13543f14b438a0a 0x231429e4d8b861a 0x2f3c40548c58a7e) (w 0x36a6055837a9b43 0x36be04c809b07f9 0x22f202fc29b00bd 0x14e448248bd881a))) (q (q (w 0x241624f8d9a8a73 0x34aa249c0910925 0x127c2654d2b8e5a 0x132e2cc8c68893f) (w 0x303a16cc37105b1 0x8846174c0f8bde 0x31a62d18ef2985f 0x31c25abc5eb16ad)) (q (w 0xdf470c4c718536 0x287e1758a1e86fb 0x209a61ac5ff1869 0x1a41e848278da2) (w 0x2cfe1748b3e87a3 0x2bea5b8c2eb16e1 0x3b5c0964afb87b6 0x366e17f8f20825b))))) (q (q (q (q (w 0x2ac26e0c1ab1e75 0x17ac0ea4ab1802e 0x33ee00b8cfa83ab 0x3d026e7c50b1e91) (w 0x164c0994ddb811a 0x220e19f88828267 0x18026adc09b1ab5 0x1d240f846018072)) (q (w 0x2efe00b8bbe83e3 0xe72687c3c71a1d 0xbc4049439d813a 0x3a40738eba8127) (w 0x12d473d4ded8642 0x2f1415f86651e32 0x6ac6f7caef0c42 0x16742f385a70ec2))) (q (q (w 0x37d6364876b0ebe 0x2bd43af85b71bdd 0x1b242d685e71bca 0x31c602f8c708b5b) (w 0x3d2a61ac6e11869 0x14543214de58b5e 0x29ee1ae8a7a8c87 0x2db2049c0270125)) (q (w 0x13ec60c43bf877e 0x37be14987169833 0x219a6fbc35112a1 0x219e0098017002a) (w 0x25d262ecc5d184d 0x225c6134e15972e 0x18063008d889c5f 0x26f2718c3611dcd)))) (q (q (q (w 0x3c1c4c64a499492 0x389e2f68e269c7f 0xba41e3833f1a25 0xee43498be89a27) (w 0x1992729c7510e9a 0x9a441385ed092e 0x125c1aa48278da2 0x39ce31a8cbe9cab)) (q (w 0x2342d98e5509b1 0x36d226cc15118ee 0x209e413830102a6 0x2e5a740c3df09b1) (w 0xe9c6284d519aa2 0x1dcc02e83cb05de 0x108c40788130f3a 0x2c1c5fa81fb07fe))) (q (q (w 0x2c4c5bd85fb0022 0xb541a785d51082 0x1a746a8867b0cf2 0x108e17c8b588023) (w 0x1d8a407c2e90f45 0x3a5e2d9881387be 0xba419f86011a25 0x339e0fb8ce68c03)) (q (w 0x177a751c0e71289 0xbe419945df886e 0x3ae66ae826e9d5b 0x2f1a75dce671311) (w 0x5c71d8d730caa 0x136460e46559742 0x21b226cc8271b8a 0x18c439c4bc79c1a)))))) (q (q (q (q (q (w 0x33e667c87429d83 0x3b2e01f8041066d 0x2a6a76bcaef066d 0xa6c1db4a9b81f6) (w 0xf645d083369dbb 0xaec1254ee187ae 0x2cce19f8b329dcf 0x38d2777cf611699)) (q (w 0x379271ac2f907ae 0x37962d585af002a 0x276c4f0875b12f1 0x3bce5d082e28eb7) (w 0x266a77ac3c70641 0x3ed43a84bf397e6 0xd8c76042298452 0x338e17f8ce29def))) (q (q (w 0x1502780c1031c75 0xaec1704f0381ea 0x32fa38dc71b0e22 0x2f8c4c64f058c62) (w 0x92a783c99f12f2 0x3d1a784c2dd042a 0x3b5c6394f0f87d6 0x1e7a76bc0fb06ca)) (q (w 0x1e7e46789071276 0x3c4603580690d21 0x33e6174833f19f1 0x3c4e4c78e3f1309) (w 0x3ed278ac18907ed 0x10ec4af425b84b6 0x9d44da4f1b92b6 0x3c863f18b9484eb)))) (q (q (q (w 0xd8c2118aef0669 0x18ec399442385f2 0xa640f94f239b06 0xa24149838c9e53) (w 0x19b455a4f2d85c2 0x3cde60a8394956b 0x17225fecbfd0ea1 0x35444bc4f3b89e2)) (q (w 0x2526a8c9d313c2 0x27a44c689791882 0x2144ed409593a6 0x2164f489e112f2) (w 0x258a7a0c5dd0c8d 0x238c3304f459e36 0x3d261b18e349e8f 0x108e7a48e3b0845))) (q (q (w 0xea416a82011105 0x307470f8b63003e 0x3bec32a80170026 0x220e1ef83dd0772) (w 0x211a6fbc33f1bed 0x2d8c00f85d50cee 0x5c0098c1d1c3e 0xf7c1ee8efb0caa)) (q (w 0x186c272861c908f 0x138426e86189df7 0x187470786189e93 0x186416286dc9e97) (w 0x113429e4f4f8c3a 0x26347dc89789ea7 0x10c30e4f5593c2 0xb1c36e4f578082))))) (q (q (q (q (w 0x2bbc521861a9ebf 0x146c7ab4f619e96 0x31d44bd4f658a32 0x138426e8b5698eb) (w 0x30860358c209ecf 0x27a44c683c70109 0x98c344865e9edb 0x11e411f87389ee3)) (q (w 0x32f665e89b8847f 0x26fc4c7892512c9 0x3dde2dd87329eeb 0x3e1615e82c10c35) (w 0x186275cceb90729 0x26327c5c4e309ce 0x2ea43a64f95878e 0x13b627680149753))) (q (q (w 0x23404383011d71 0x3e763f98b329f37 0x3e9636984490c31 0xa827d5c3dd1ce9) (w 0x1b546194fad87ba 0x30ce00e8015089e 0x124274ec6bf1d39 0x12462b8856902e6)) (q (w 0x3d5c30f85e70db9 0x3d5e02180410112 0x8fa7d7c6cd0cc9 0x8fe77d844309e2) (w 0x3a726cfc6cd1b3d 0x18d43994e9d8c46 0x15f479284ea9f63 0x3e844cb4f258a1a)))) (q (q (q (w 0x292652489d29f43 0x3ee61908ad515ed 0x1d7c270857d0ad1 0x3c962868f250b62) (w 0x3ef66808e070cc9 0x3efe792859d0321 0x3f066808fbd0cc1 0x211a5d5c59d1755)) (q (w 0x220a7e1c6930d9e 0x3f0c3af48838b62 0x3c945d58fbf1106 0x5c522801e9107) (w 0x195470f801316c6 0x338c4418dc509b2 0x14345d58e97104e 0x237226ccfbf1e4a))) (q (q (w 0x19dc5f7435b86b6 0x16fc51888749107 0x4c6508867002e 0x1a4c3678655183a) (w 0x3ec41dc859d0ebe 0x209c74b84d91b06 0x3644792850d19c6 0x16fe1b18a5689b3)) (q (w 0x149226cc4d91755 0x383c773487581a6 0x17b432448dd9de6 0x1b3c24a81490ae2) (w 0x15cc59241498b62 0x15c656f8aa11aa6 0x3e020a4c50d0291 0xea467c46498816))))))) (q (q (q (q (q (q (w 0x13663b584d89463 0x2eae2d885b3002d 0x20c25f7c34f129d 0x7c41b885b06b6) (w 0x20c63338e3686b7 0x267a41bcc150675 0x3be242dc9791a12 0x22432a4cf985f6)) (q (w 0x160c2d885b31c1a 0x2e1c2f48e091f02 0x143426c8cf9062a 0x1cc430e4cf99a02) (w 0x3bac3958763064e 0x19247c085e90922 0x1b5466e43279a02 0x12462168e091756))) (q (q (w 0x3d0c24885831c91 0x340467c83270b62 0x295c26c850d09d6 0x12463698d6a864f) (w 0x3d2a324c2170c3d 0x160c704868b00c2 0x17a4020861e8b07 0x1063998f4b0eae)) (q (w 0x1023abc68b00c1 0x16cc7a185831c1a 0x13642448d010b62 0x10627587570a1a) (w 0x3e042f48fa506a9 0x14343ab80411f56 0x2f7c2758d0109b2 0x160c724404189b2)))) (q (q (q (w 0x13642d885b31e86 0xd5627580411a02 0x742f483030e55 0x14341aa8f810036) (w 0x104275832709b2 0x3952020c4d917be 0xc040a488c91756 0x1b242f38ce3104e)) (q (w 0x52626c850d1446 0x149c79e80bb0c71 0x16cc4508c33178a 0x288c36485e70b62) (w 0x1040a484d90a1a 0x7541618db08607 0xdf42278c6b0c32 0x1b242f38c450922))) (q (q (w 0x4847de865e83ab 0x16cc1818bc51e86 0x1b240a481d50b62 0x143419380410bce) (w 0xa3a020c4cb09b2 0x1dac39941498f4e 0x10426c862903ab 0x276433689e48083)) (q (w 0xc9e5b6899e8607 0x2b9c5508be51ce1 0x167428683b486ab 0xd4c12e437d8afa) (w 0x124641f8978876b 0x38c2265cb331319 0xa6438a44d987c2 0x280a126c2df049a))))) (q (q (q (q (w 0x1b6c5294527878a 0xe8c6dd82d28b07 0x16c65a1880a8747 0x123c0a288e30249) (w 0x49670c85690ad6 0x274a0a2c62d0489 0x293c48245b39f1a 0xe844cd46399432)) (q (w 0x48c68c46db93c2 0x172423c816d037e 0x18404784f109ba 0x15a434584eb0936) (w 0x14342be859d1516 0x125c7c8412386fa 0x1ac03488ad0d22 0x23441381548eaf))) (q (q (w 0x26341ac811282ab 0x274a089c9bd12c6 0x3e2471b47a7960a 0x209e4ce89e513a2) (w 0x209a418c8311939 0x209e4ef89e50cee 0x114a450ccad12f1 0x17bc3ab44538092)) (q (w 0x23436881550112 0x31ac5578bbe82ab 0x2e8437a80150086 0x1ba436d8f928eaf) (w 0x1a4c32782610596 0x2b9c43285b31062 0x21e443f8adf1542 0xd4c098872f06d6)))) (q (q (q (w 0x33940648cd517aa 0x68457285690a46 0x17242748041104e 0x3a0454581990766) (w 0x1434091857d141a 0x31142e4846f0b3a 0x1d5c0438f2f0332 0x55402084eb0836)) (q (w 0x14342be8a0d1c32 0x48c2ce8a8b06fa 0x10405c8d188083 0xa5a020c59d1516) (w 0xd445b8412385ba 0x25e04b891e8263 0xcea0aac2e513c9 0x6661f0821b05f6))) (q (q (w 0x98610b8049048d 0xf4214bc26f1619 0x1982172ce9b0ac6 0x1db451c436b8512) (w 0x1061be80410b3a 0x21da1bec62d0c91 0xcec4c243b389aa 0x37b2237c2e705d2)) (q (w 0x1414390834b0a4e 0x179c3158d9e8a4f 0xae18a802a8ac7 0xe722cec411089d) (w 0x35645508a2f1696 0x22321cec87910fe 0x1b543af45b39e72 0x1b6e7688ada8c93)))))) (q (q (q (q (q (w 0x1d5e40587b1063d 0xb540fe8cdf07f5 0x1ec61ed876283fb 0x19ce33986750f29) (w 0x30c233ac6d11739 0x239c3894827802e 0x61419048318d12 0x1a5c6eb4185830e)) (q (w 0x23265b8899c830f 0x378c473c7f304fd 0x3622482c351078e 0x1fcc3c4830b045e) (w 0x2c8c13f88910fce 0x14f2117c3a9078e 0x315a501ca8f1c7a 0x2c62506c7290b46))) (q (q (w 0x28ec5c24a19977a 0xe3251cc3470402 0x28ee17082b50572 0x21b2527c549137d) (w 0x173a436c50f0a22 0x3302529c4db09ce 0xec440587951912 0x2c9459d8b1d060a)) (q (w 0x78c5a98aa10bae 0xc3a557cadf021a 0x2b961ac82ef0196 0x41a586c275137d) (w 0x1ca420c41078082 0x2acc44344198e4e 0x2c961d48ccc9567 0x2d0e3b983a70f21)))) (q (q (q (w 0x2d2e21884331401 0x2e760f486771a99 0x2825d5c21914c9 0xea44f440a18cf2) (w 0x25ec4c781e9172a 0x2ef63f3836706ca 0x21d25dfcd631395 0x3b044bd48758a22)) (q (w 0xcfc1d4830b03d2 0xba44f487e7177a 0x2ef618a8ad31ea2 0x6c52a8ecf0a81) (w 0x142c2928ee9016e 0x142c6978a54816f 0x2f7e0d48e86978b 0x1b406c801903e5))) (q (q (w 0x322c77a40d980d6 0x29fc40387f31632 0x27f44f44c319006 0x3e7444c4c33931e) (w 0xe3a62bcad7078e 0x3a1a64ecd5d1c66 0x32b65e288a7011e 0x3122666c5a30b8d)) (q (w 0xf1c4c14cdf85b2 0x1c6e27c871a99f3 0x34264e4866d1385 0x2632612cc2513d1) (w 0xb646434c399872 0x68c6db42d9994e 0x2632643c393071a 0x2b5c4c04ca79c02))))) (q (q (q (q (w 0x1adc73d865c9a5f 0x19dc6bd4d538946 0x358e6a68d7c9ab3 0x252a6b5c4bb0a45) (w 0x2f1a6bdc9330082 0x89c0374bc78106 0x5fc2f684bb081a 0x1aa4322417f80be)) (q (w 0x5e40df42278906 0x36462e385cf1afb 0x3e2c7a581a90a81 0x14ec0d48f4a9b63) (w 0x3d4276803e9b77 0x28c1214dc581f2 0x162c62b4e01805e 0x12ec5e94e0d81b6))) (q (q (w 0x189423c4e338a4a 0xf436b8e3d89f6 0x5400b80130086 0x10c01e8d669cab) (w 0x39c600a80170026 0x38ec7388a630dad 0x5400b80130086 0x38ec5314e718dea)) (q (w 0x5400b80130086 0x18cc53b8b629d03 0x307420d8e810dae 0x3a0627d847494ef) (w 0x1b5c584c50b1611 0x10c01e8a771d02 0x1bd400a80170026 0x298c72a46d79ce2)))) (q (q (q (w 0x4c0218e3b0dae 0x1b5e37a8015002e 0x21e45508a091c3d 0xd4c36b801f0e5e) (w 0x1bd400a80170026 0x35c0de812a8daf 0x298e3178d668deb 0x37e253bca570dad)) (q (w 0x18d45b18a77013e 0x1b5c4458c1d0e72 0xf431a8ef2813f 0x29de00b80150026) (w 0xce41dc8d591c3d 0x29dc5b1809f10e6 0x1b5c3708e3b1742 0x27e00b80150026))) (q (q (w 0x2d8c6328a451ae5 0x387c62f8c1d1f62 0xc5432a48738dae 0x54009836906b6) (w 0x317c67f8fb1002e 0x1b5c00b80150026 0x21cc70f86e1013e 0x1dac7ab8cfa86b7)) (q (w 0x4c04f835b0e62 0x1b8436b8015002e 0x2ac40f48d62813f 0x2d8c19e86e10752) (w 0x3af42a48ca106ce 0x4c00a80171612 0x21c436b809f10ce 0xd6e00b80150026)))))))) (q (q (q (q (q (q (q (w 0xf1c19f82e91649 0x3b2c17c8f0e8cab 0x21ce00b80150026 0x38ec09780c90ca9) (w 0x20a401e88010066 0x291600b80150026 0x37e470f88731ae6 0xd6c2a48ca114ae)) (q (w 0x2c2475e809f10ce 0x4c00a80170dae 0x15245318866813f 0x2c2475e8043007a) (w 0x4c00a80170dae 0x21c201ec09f104e 0x5c00a8013148a 0x10e6b9803d1942))) (q (q (w 0xc7c3f9827f10e1 0x1dbc5758c1d0402 0x209c41488010066 0x4c00a8017013e) (w 0xd9c5b1833d078e 0x10c01e8ca105d2 0x8d2019cd730dae 0x2b7c3e985fb08c6)) (q (w 0x7a42ea8849109e 0x2d8c10084351606 0x1da46c18c1d10ce 0xcc6fc8e9d17ce) (w 0x1b5c5848ebd1ae6 0x209c0098015002e 0xce01e8ca1013e 0xce43b482f907d5)))) (q (q (q (w 0xcc63283651d96 0x27c413803d1942 0x545d080130dae 0x2412009ce3b002e) (w 0xbac554401585d2 0x34f405a87ea802f 0x140409e80dd0196 0x18cc23c403385d6)) (q (w 0xd4c13f403d89f6 0x78c644880a8087 0x1e2c3598604813f 0xbb4177877b18f6) (w 0x168c36d40b58e3e 0x153c209861c863f 0x224043801286b7 0x12f436c40878116))) (q (q (w 0xfb2044c51f0a46 0x139c3b1408b8122 0x12621f5cb9f0ec2 0x238438b841709ea) (w 0xa3c4b744138cc2 0x12f637183fc882f 0x1b5e4b98363130d 0x1b6e00985a71c51)) (q (w 0xace3a682b30ea1 0xdc01c894511e1 0x16dc2da80128fd7 0x209e3ed88869003) (w 0x3c185816718c1 0x2262414c1e3000e 0x35f42e3486799da 0xf6024803c90e3))))) (q (q (q (q (w 0x21ce3b685a30ec9 0x168c2c481031b7d 0x2602470cccd1522 0x279a482c99305e2) (w 0x2f62522c9e51752 0x9e460f4a778bce 0x1d140e684070942 0x22341bb83750ab6)) (q (w 0x34ca0e6c7fd105a 0x110c61642798bce 0x20b62a58962880f 0x16344e44aa9937a) (w 0x2bae00685449563 0x1b0e36186c10025 0x864584c62704f1 0x3d9472f8e7a964b))) (q (q (w 0x21e25b1c5e71cf6 0x2c944c78e6b08ba 0x189c389866713d2 0x2d8c251445d8d6e) (w 0x117622e89e696c7 0x2b5661f8ad519bd 0x6e45d0ce850ba1 0x2d8a383c8e30e0e)) (q (w 0x1c1c32e8711095e 0x189c10986b70bce 0x1c42383c45d05be 0x186a60ec68709f2) (w 0x1adc31385e70e0e 0x2e840de89648e0f 0x290427a89bf0a96 0x307403787070026)))) (q (q (q (w 0x279c22e82df05ba 0x117631386b70bce 0x189c383c5e71aa5 0xb740098c1b00d6) (w 0x2b540fb8b089743 0xb2c592898f1342 0x19741358b6295ab 0x1ac5d08ad50cbe)) (q (w 0x27a431386b70bce 0xb7c592898f0696 0x11ec006844e95ab 0x12c424686190b92) (w 0x84c11d865d0966 0x2b5403782dd0c4e 0x23c16f86b70bce 0x1adc2f386270c36))) (q (q (w 0x4c2458a769613 0x1adc56a806f1612 0x14fa56ac2dd05be 0x4c227819b1d92) (w 0x12c42468f4908f6 0x1864109823b0cba 0x189c35b85e704f2 0x29043d9423b85ba)) (q (w 0x6e40de801312ca 0x2b542e0823b00de 0x1c3c38282df05ba 0x259211dc6270bce) (w 0x492258c54b1b8e 0x13d400987071eca 0x179c38a85c30b7a 0x12c44df41258d6e)))))) (q (q (q (q (q (w 0x6e410985c9001a 0x2af475f8f2a801b 0x1c0c35b8619001a 0x84c092868911c6) (w 0x9e411d85e71a86 0x16cc6ce400d8c4e 0x494333886d001a 0x179c6a182790426)) (q (w 0x2c944c789e90c4e 0x364f3845d0476 0x3434384f90e29 0x1adc4f3845d0476) (w 0x1ca428f400d8c4e 0x6e634b89de824b 0x21a11dc1ab17a1 0x1b7222ec51b0a32))) (q (q (w 0x2bba258c61b1df6 0x146676d86210476 0x4a28dcf8b1e95 0x1a5c4ae416f82de) (w 0x162429145b392ca 0x170e0cd85c88b83 0x14f2343cd2b1e61 0x14f236ec5411b76)) (q (w 0x17a4381c44b1b62 0x257c2a589b88e0b 0x10fc21384728e0f 0xb8c04688dc8e1f) (w 0x1ece3b68e6485c7 0x159a436ce7b0cc1 0x3cc19a456784d6 0x1d4472983b91d96)))) (q (q (q (w 0x1dbc78e82f91212 0x10ec77e8b0291bb 0x386451580869483 0x35606a80869457) (w 0x1d8c15085b70025 0xf7400945b795ea 0x2bd42db8ad587be 0x2bd634e88c08b6f)) (q (w 0xfb2584c367186d 0x2d8e1c9838d0346 0x26ac4d7843b134d 0x18e18080629743) (w 0x1924f7c9ef1a8d 0x12ec292406587ae 0x145c28a808697a3 0x199425a84988a2f))) (q (q (w 0x138433144b58cbe 0x1bc260dc7250cbe 0x30760ce81ab00be 0x7dc4bc833d0489) (w 0x1814590872f03be 0x21045bd8ad314b2 0x27a44f2874f1132 0x37fc4bc4c3f8baa)) (q (w 0x274c4cf8c3f1b46 0x8c42b986f098c3 0x6ac34986670772 0x2e9470e46f1833a) (w 0x368c4bd8dff13ce 0x1bbc3798c610de2 0xee433386930dda 0x1bc44d04ba587b2))))) (q (q (q (q (w 0x2e944ea4c7b87b2 0xf646308c7b0de2 0x1a4c37686ef0de6 0x31225d2c3b90cce) (w 0x4a624c2f11abe 0x1bc635e86bb0de2 0x279c122883f12f5 0x159c11587351e52)) (q (w 0x27542ea866707ce 0x281c5de888c8457 0x199c399898f06da 0x68c60e8ba50456) (w 0x1bcc35c86bb0026 0x1af435b86ed0dde 0x1ccc61f422b8de2 0x1bcc35c822b13a6))) (q (q (w 0x1a4c35b86ed0dde 0x1e4a115c6670772 0x260a122c777083e 0x22a1f3c8f716ea) (w 0x176c105408b811e 0x1314372441f8baa 0x348439f44c58d3e 0x6740cd833a8dcb)) (q (w 0x1aec35e80128337 0x1bbe3ee894c8d77 0x153e00e85eb0a9d 0x1c52378c3611dbd) (w 0x3c240a2846b1e52 0x187c750801305ba 0x9220a2c2190c4e 0x3ac4026824d03e6)))) (q (q (q (w 0x187c08080f3028a 0x386c7628eb30bd6 0x189c5f68d47034e 0x6a400941458432) (w 0xc04043424d89c6 0x169c2d480128603 0x26e42c68c268de7 0x1cd64f1899b138a)) (q (w 0x3c6ee8b430625 0x2d0e336897291ef 0x12e403581791cb5 0x2e966e98cea82f3) (w 0x206c03f8591093d 0x127e26682550fb2 0x111450284e70db9 0x33b47d044cd8c52))) (q (q (w 0x270240dcbd50fce 0xfa5dec9b50b1a 0xbac4d0403f81fa 0x30766d1896c81fb) (w 0x25b2063c0c7010d 0x30fe4b9896b1c9a 0x25a2630c3c11329 0x5c4d34c7b85d6)) (q (w 0x26d2650c99112d6 0x33364c9896d002e 0x7a411a845b14e9 0x2b7c2ea8201167a) (w 0x1fd451787870fe2 0x26fc28089ca99bf 0x26942a4895899db 0x14044c14cfb8a02))))))) (q (q (q (q (q (w 0x337c5f14cff9302 0x34862a4899297c7 0x2542695c3bb1891 0x25fc699c9810a92) (w 0x357e1098a649aa7 0x4a6b3c1030a85 0x398a367c6cf0da2 0x36cc39b45b58b6a)) (q (w 0x5e40df4d738e66 0xd445f741798972 0x35f67a2896497df 0x5e26cec85b13c1) (w 0x136c4384179992e 0xabc4e9487194a6 0x36c63b7863a855f 0x2232413c8270ab9))) (q (q (w 0xd3c50483a9173a 0xba41e38c50973b 0xba41a7822e98a3 0x4c07c8542845f) (w 0x1ecc2d1831f08a2 0x39cc791431f8a2a 0x19241ef80128a87 0x23fa324c76315e6)) (q (w 0x17ac04347b38896 0xd8c61b4af38bd2 0x278c62b89889b67 0xea46fb8bb89b7f) (w 0x13345784bb9940e 0x13ac2be86a6899b 0x37e658486a79a32 0x2cea70cc6c30c3d)))) (q (q (q (w 0x7464ee89e903a2 0x33a249ac58b1269 0x33a62be8599197e 0x96e12d83a917f9) (w 0x1a9e39c83670d4d 0x24d65fc89351699 0x1a9e3458b490d4d 0x1a9a70fcf05016d)) (q (w 0x10ac36c4e299146 0x3a6c28f852318c6 0x203c4c446d98a1a 0x39360d58f609c77) (w 0x395676d853b07d1 0x290c17d82fd0a31 0x113463e81ab1dae 0x23ac72a451993e2))) (q (q (w 0x14643938ed691d7 0x27c422688eb0356 0x145a28cc36518fa 0x3ec28c8729115e) (w 0x15cc65b451986ca 0x23ae5918655115f 0x304e13f83a91825 0x15042c580db1b7d)) (q (w 0x304c4f04cb78a7a 0x234c1b3897503d2 0xba44f1893f1216 0x14644c4833f1d16) (w 0x2bcc3048f029b7f 0x18c76d8cb69cab 0x1ce475284891caa 0x278c28585191612))))) (q (q (q (q (w 0x22bc18640639b7e 0x3d475948af8e86 0x18a465184cd01eb 0x1ccc3b580629947) (w 0x297c2db899a996f 0x7a475588450fda 0x26242d689d70682 0x18ac4ba80630a32)) (q (w 0x18c3b589e1196e 0xea41748bba80c7 0x16de314873a8b5b 0x281c4468c651c75) (w 0x37d44eb8f1f0bae 0x1dac03189b90a02 0x2d3a39dc041138a 0x3c825ddc2e903d2))) (q (q (w 0x32de17481e916d2 0x304a39dc73b13c1 0x2e1c4c44dbf83d2 0x324069865515e6) (w 0x242c469850d1a32 0x2bce39d89e3127e 0x9ac1998c1b0e19 0x2e1c2888087043e)) (q (w 0x199c48a85e71212 0x38ee1b282f91ac6 0x38ec4c48f6b15ad 0xea457989c50b1a) (w 0x278c75280631372 0x25d41a781e90e76 0x1f435a40639612 0x18c4f0407d80f6)))) (q (w 0x1b7c3868cd68e77 0x1cac1358c1b0cbe 0x1b7e17c88f3010e 0x3ce00c80f31b79) (w 0x236c46d1389 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8053252101),(5,14942159955973048942596),(6,76775940216086230847529086),(7,169328549060628),(8,573056609681460785169329825527023964045316),(9,13825851550),(10,314474552120330727536023617540),(11,56630352240681),(15,1080970574069645424),(16,1071985919434211494),(17,145140366901257),(21,140203236450487),(22,1720444882751512638),(23,1400997),(24,13208364209366475989071),(25,27506272399950056180097043),(30,1085478024403820697),(31,873798943896756375),(32,2089179),(33,1039908021006723183459795255300),(35,1513254010252525640),(37,11275534473),(38,13423018121),(39,13423149193),(46,15089778950057228369924),(47,15906611389),(48,129758010237125),(49,9187559539621787312240),(50,8670811988391068295322),(51,9408924972110828609702),(55,13691617436),(62,13503521126143666995231),(63,14942214005766452543494),(64,126457461932231),(65,1062978719441445059),(66,9372026982009156894782),(67,13020446866),(68,1067474072060133531),(69,139651869827254),(73,1393943589519678536846289103611853534897766406),(74,76775645018612314307264574),(75,162738995658769),(79,1032561982267575594714895794180),(80,14315182367881767813124),(81,16107577515),(82,210015244501023),(88,52178486636574304610812633008891363332),(90,487305453014498292990443134969803402428420),(91,1035946125218578584),(94,106663500800151),(95,15167840403),(96,4685914397519326462002),(97,106663500767381),(99,63475763668198435427893396),(104,1243008891927830546),(106,106663500816533),(108,112711016054933),(114,14160961622),(117,28317832031714857941190544562782150670487830790150),(118,572025879535648827),(119,828762948695810071),(120,873787398823288983),(121,69520023853916902279815315),(122,1040456322921996439),(126,139650460008499),(127,968380583385489559),(130,819742003801809042),(131,136355080093915),(132,963870386017198226),(133,963870386419859607),(134,195721459228708),(137,93699647046336012115451942),(138,11216124833512066236456),(139,544992184458739750),(141,995364245246279736),(142,614076899398386930474187800738),(144,1040455772025512107),(145,72846562137745039782396073),(146,14765555891),(150,7379521876186828554388),(152,563009331008839700),(153,1860056472676393039),(162,72846303901342956650905769),(164,62129588101161),(167,120960977199258),(170,1117021365884354628),(173,4612100382582213328932),(177,1441185969377509405),(183,571996610686721521227194974366),(188,77380107892404028163219608),(191,1058467421688979645),(192,8117414157133615939737),(194,11437233557518980227103),(195,1630372891680661578),(196,210015244001311),(197,8634112156673470488634),(200,1148554810352296158),(203,130870905869634289627512854),(204,1148518522038804630),(205,824256599485063327),(218,1297054836638056472),(220,9150665994297548857451),(223,88521290514584),(227,1720477324451766382),(229,1387141674337361955),(230,314292731177193859994764824924717227140171976188936196),(232,1144042956668764196),(234,17114800360),(236,1697925783156621341),(240,1080966176425631868),(243,1333096279047479334),(247,71335294344902343807885467),(248,14094393464879741657182),(249,11544076450),(250,11544101029),(253,1612349146650714147),(254,29231292844900176476532450722739514831339549491206),(255,1612358492499599401),(260,10846928735012546469922),(261,10847144907794660253730),(262,10847144912193109418018),(263,1441218405373272112),(270,8855274917280453886044),(273,4058747620857750151209),(274,1035923583082487970),(275,109411771653785653128945743),(276,14094366441082954178654),(277,1085498917742534847),(279,314474552304798177069212155908),(280,4686036005156035461182),(281,1035927981128646724),(282,162730472685576),(284,208915598516284),(285,968389381894693023),(287,75264192600716639987114153),(290,7971157823259966379557825250639876),(294,122608902586519),(301,628946083992472056265190506590),(302,544968544019169300),(303,1725010614383083588),(304,574474001110883039772300050585),(307,8389484589),(310,1878054926186668087),(314,1080990368768450646),(315,1085495618200887482),(316,1085496718383702182),(317,11807303349947962114093),(318,102266796212287),(319,1039908021006457467783245512708),(322,1441211808303480877),(323,130870204740245898366631972),(325,1071985919098699949),(326,886435798775245876927977603158),(327,20670013481),(331,631420149132809441467375648930),(336,1153061707843092655),(337,1914091971288031279),(340,855785096552456355),(343,14094393462680986837116),(345,210015244501039),(347,1053944575775580218),(356,15704490083),(361,11806479219254102523949),(363,11216124826914795126824),(364,139650460467263),(368,97318457409704),(369,594283460734921598935651106952),(370,8892389112050815295663),(379,6369374840931900075437192479227932),(384,106665178718370),(385,136355146301549),(396,1022646675111050293410137563159),(397,27918278712),(399,633902378027481723012199809177),(403,1414232545897725978),(408,5192928277778520577973638120530098),(417,1724912746170343449),(422,990912328639267002),(426,1878129699957571676),(429,70126220951341723637317798),(431,1116992771199557683),(437,8781713157803979710637),(441,1441211807900737568),(444,68726389317673),(445,6369414459848786694579663816376346),(446,8781690621113876734121),(449,1603410121479520324),(462,4203860631213348552322733386106325688694276100),(465,4612194959274101112877),(469,229256563925051),(473,207264519176251),(474,66524480421908),(479,172627285237786),(486,8670771448846790983843),(487,116007000260667),(488,1085496716369977517),(490,169328146489385),(499,539796868861600489770572267607),(500,1040435979809480854),(501,1153061706232447158),(503,31132348864494847419252744),(515,8892402627248079364297),(516,128451984265228652957433923),(521,348489191548211871577242687200860810068124),(523,1387228543272566843),(524,909835989534924979),(527,1324112719359836199),(529,9187406393047214530718),(530,6491123774565774360724352868352029),(534,112163609419970),(541,69827377897575),(544,14430101705),(551,963883583378350274),(552,1035941177416278210),(553,574473699359187614264108327065),(555,27985068067),(558,14698569890),(559,25502392365),(560,732884986698327732906499579940),(563,15496318934054930464824),(566,8855486616152035950682),(567,8486358049105126408243),(568,1080963973643755579),(571,1044948926493917320),(579,1878129152416587874),(580,127007687401635),(584,756672915240222818),(585,932356736383549611),(589,128656686538949),(591,172879228499638258845803380607088704225286),(593,1085496718383702214),(594,3137657),(600,628946084140271246017618624678),(602,71939757254718455763452074),(604,9445813951709476094112),(606,96718235033290478383988768),(610,111234383782268798545707087),(611,1657386792527847503),(612,210015244394575),(613,1396215948364988438),(614,75264192600716640524058825),(616,1053963273781854356),(618,227055728476219),(620,9408663732542290206870),(629,1794244),(630,8892375605648972603550),(635,1085496717511073993),(638,1080978823360118984),(651,14430134434),(652,1121523315238166681),(653,8560329705974935371934),(656,441390150904635428),(659,421970241644703557378208639478447311290372),(666,71032730672951778725888163),(668,122609707712663),(673,9445854494003337437337),(679,8560329699376321839267),(682,131952670662715),(684,20771418766623103065175181218470658098),(689,1121525515335098537),(690,16712081639),(691,1058449279075770522),(694,1396182409099534358),(696,1878125847572742251),(705,77077876491556762013655195),(715,235235811468354868127023104006),(718,963883583579685063),(726,563000534714736681),(728,1032559564415918351057835573252),(729,9371999915327724838936),(730,1153061708514386127),(731,1153058409308299448),(735,140204444147881),(736,14094147732),(737,999920077515251863),(738,1153061708312830135),(742,1035945572240924774),(751,1612349146651091011),(752,767592345487607844760214749240),(768,6287861451684728579575225241354244),(795,14698127513),(796,405366852450582597),(801,127008492937411),(804,1153061707843354811),(805,7343049350197241128486661276581930),(810,38388006706491879380271108),(811,72241988714110318246510746),(812,71032767728592055201939643),(813,1080981571736109168),(825,119688268318817900818464772),(826,1148547112495407279),(835,136353804779672),(837,16108069098),(838,71939757254703061325463722),(839,37783101322572609528234026),(848,563012082740985903),(851,1121528264315855017),(853,13208350698567593484326),(861,132507192090782),(865,132507192058014),(871,140203773485214),(875,9187532492732100952104),(876,128657558937772),(877,1153061708111397022),(878,70126220951342273326072006),(879,345766766418777594155626870959313326850160),(882,37782916783066031587999818),(885,1657386792527724585),(887,960738188683365182933557379104),(888,7010586999661312336025),(889,17114587310),(890,86321931665544),(892,13208949749337790668870),(895,128657626194072),(897,8560329705974398599363),(898,1044962121573089475),(899,1080981568514629744),(900,572015983461122086),(901,38387342839901100647579680),(902,927846539149631651),(903,1044962121103253699),(909,77380144848956864352059560),(913,237501088940082),(922,115461787800170302335828080),(925,1121528264113987696),(931,208915598639149),(933,1297054836503805975),(937,1720444884026638391),(939,69292297416595456813086117321003950130),(940,963880279742406727),(941,1080992564704673902),(953,14351864145614343290884),(954,27985420380),(955,14499438098204019703812),(956,1769969080590188548),(957,14647012050793696116740),(958,127008492937417),(959,14794631044877875544068),(960,15089787958356128956422),(961,14130485214428430483478),(962,4685936919366223913033),(963,3481897),(964,3547457),(965,14610172612439680614406),(966,9777071615334374490116),(967,3252489),(968,14315015698961427202052),(969,14499483139698522718212),(970,14610163604140780027908),(971,14794640053176776130566),(972,14942204997467551956996),(973,233103042428978),(974,14351918195407746891782),(975,579387977797812130688010534940),(976,195720653922345),(977,231453774987314),(978,235302065684530),(979,1612415118758232134),(980,3514715),(981,2367765),(982,3252501),(984,1153061707239088311),(985,1071984270166909123),(986,3186971),(987,3219739),(990,3547451),(995,3252519),(997,1603418372716699653),(999,495455339551440964),(1000,563016480049291319),(1001,3547433),(1002,3186987),(1003,3219755),(1005,3383643),(1010,1144050657008746559),(1011,3449141),(1013,170436516577287),(1014,3547445),(1015,20871847992),(1017,3449143),(1019,3547447),(1020,3383611),(1021,3416379),(1023,3416411),(1024,140202699579566),(1028,968380583385440407),(1029,229254751731762),(1030,3219787),(1031,231453774987319),(1032,28253503523),(1033,1153061707239088287),(1034,486442641329258546),(1035,59380205051945),(1036,3219805),(1037,15533194440244534247506),(1040,1612349146651091017),(1042,3449175),(1043,14056842373115293614106),(1044,6247170341737492215567344132554756),(1045,68727597793336),(1046,83571206201431),(1047,14094393464882962882622),(1048,77380144857965714686623917),(1049,9445881505704490713287),(1051,64684541936387269961408664),(1052,128651249950725),(1053,117279824591106785948073988),(1055,66527702040617),(1056,3449189),(1057,3481957),(1059,631421964071150938394578976878),(1061,197370860912702),(1062,210015244632123),(1064,3080313),(1065,3416427),(1067,3481963),(1069,6862945468334656176184),(1071,25703719020),(1072,115461787800176897257627742),(1074,3481969),(1075,210563389603890),(1076,14899929286),(1077,1414199006632304682),(1078,71939794188738999694713002),(1079,1153061708312797359),(1080,9445809448109915488408),(1081,1148550412104294590),(1082,13154590867),(1085,77380661380303428932550838),(1086,114859537981652103437107245),(1089,563012083210911804),(1090,4612194981814089474089),(1092,873798943896707223),(1093,136904701452472),(1097,107212853936277),(1098,1058468522677067976),(1103,9482630857768951791752),(1104,131952670515240),(1105,16712081577),(1106,1387177408666730537),(1107,1035941177416278213),(1108,210022761488511),(1109,563016481123041336),(1110,8855509141299683492042),(1111,114859317026081820069265458),(1112,1040455772025438319),(1114,1387190606967046194),(1116,140754603065551),(1118,119860593516741),(1120,1720444884026613847),(1122,8191322758109136871586),(1124,74960263567918360152178708),(1126,130305551278274),(1128,4612172440176251256852),(1130,9445818463005819003055),(1132,995399983804268701),(1134,63475849994561531109114006163667542110),(1136,9445881501855730032792),(1137,132507057873052),(1138,1080994768224821443),(1139,770037092442244567855236431876),(1141,940899414305729270154765844484),(1143,14094467229),(1145,1080993118420090992),(1147,51176819464274150109149248103334854660),(1149,77380661380294631497326750),(1151,1071984270166769859),(1152,936859236700807304),(1154,963872587053187123),(1156,15772180658),(1158,108208232837426736717086790),(1160,1058466873409683663),(1162,131957099831405),(1164,195720318378052),(1166,563012082405703748),(1168,170156637581812646928428209682656945815556),(1170,1396163717401862169),(1172,1720571878760570927),(1174,963870384338944063),(1176,25301065841),(1178,14094924879186719760487),(1180,1338772745269375909803418336673796),(1182,1387141674337493012),(1184,195720317820963),(1186,1396146674501730326),(1188,120960373563587),(1190,792373507637275007030577659936),(1269,1117010368755318838),(1270,68727597834296),(1271,70126220825224439517225110),(1272,968389381894627481),(1273,8560329705973257412771),(1274,23892639749),(1275,1071986469458452675),(1276,544989436484976690),(1277,23958888556),(1278,1387177408465395732),(1279,14462598659850004201478),(1280,1582191371073917402547305542893572),(1281,1153061707239317714),(1282,1040453574143393993),(1283,25502392428),(1284,25502392433),(1285,8855473083361713447036),(1286,140204444410035),(1287,3383607),(1288,3088695),(1289,7933045816481526595733),(1290,8389599345),(1291,1541626551262151142884897198227460),(1292,6863008520379512373340),(1293,1062978719374139562),(1294,130306893562061),(1295,1414199006430838810),(1296,15533158427385601515618),(1297,129208120131762),(1298,8781695141208057520291),(1299,93695551328666912121307177),(1300,93694961032856553415655449),(1301,8670969634721742938274),(1302,1148548761293119647),(1303,3481959),(1304,68725651202068),(1305,6369414459848860486064506487029797),(1306,3088741),(1307,878301993499820183),(1308,33249260510064489745686564),(1309,6936818042713524240552),(1310,10805797016),(1311,860257355937202232),(1312,7261696918846768891801607971987494),(1313,131404995747998),(1314,76775939671081947264417852),(1315,68726859587658),(1316,569517102982159708195788914786),(1317,1630365194897940522),(1318,1071985917487964323),(1319,1144031961552592921),(1320,4612194984013112737833),(1321,140753529069728),(1322,14899929238),(1323,17114800312),(1324,195720318345252),(1325,3383655),(1326,31133455732197361558257684),(1327,1387177408666730532),(1328,16712081640),(1329,1121528811856904328),(1330,8523413693780588830886),(1331,1044962120432017571),(1332,122608030015637),(1333,127008023060630),(1334,169328549183493),(1335,1414199006632304666),(1336,14832074842),(1337,1396148323836420118),(1338,195719982514212),(1339,8892402629447438123164),(1340,13208364209366475857993),(1341,544997684701659177),(1342,544996034964029478),(1343,3383679),(1344,207266465431614),(1345,4686017992406457630776),(1346,3473529),(1347,118211593429015),(1348,544966344593145876),(1349,14899962010),(1350,209465488818238),(1351,140202162667670),(1352,17114521750),(1353,1153054010657808544),(1354,118211593625623),(1355,33249260510082084213694514),(1356,8855473085561676562544),(1357,64986552030362042941857945),(1358,118211594150038),(1359,10920981438528873594905),(1360,3416445),(1361,3121529),(1362,1153061708514517182),(1363,169883070218334),(1364,117657945735289),(1365,4464607518428148195369),(1366,9445818464107209810096),(1367,15385147566252133236740),(1368,981854546077409367),(1369,209469783924830),(1370,8633895951455629451327),(1371,1720444884227965007),(1372,11806425148020893351983),(1373,1603350194404778020),(1374,71939646596776409353797790),(1375,210015244378174),(1376,8191322758109472342169),(1377,21542936632),(1378,3383639),(1379,11363613217159536590877),(1380,208915598811195),(1381,563000535117389846),(1382,25703686199),(1383,572023679438274616),(1384,999920077515235481),(1385,3449209),(1386,140201558532283),(1387,210015244501047),(1388,1396149973103861798),(1389,140754602877118),(1390,140754200436937),(1391,3416421),(1392,9372026921531654848571),(1393,572023680512278584),(1394,1387175208099717139),(1395,3416373),(1396,2629941),(1397,64987511328605671091617942),(1398,1873531533873578016),(1399,113262516822174),(1400,8781695141208057897161),(1402,14093884491596093415511),(1403,1441220604396503072),(1404,13208377722364716834889),(1405,1148537766176841911),(1406,1148521271623344282),(1407,8781695141208057634985),(1408,1612358493171146790),(1409,196819494158374),(1410,196819964190790),(1411,1612358493171146822),(1412,136904701190297),(1413,8781713157805590405283),(1414,1144046262184230998),(1415,1720444883556876367),(1416,77380144830941916288123055),(1417,3449129),(1418,130307833176236),(1419,175925820317728),(1420,1720477324451766366),(1421,70126220762173494508462216),(1422,195719647174733),(1423,63473212942080005790860637184259653638),(1424,25233924137),(1425,25502392412),(1426,1085496718316200105),(1427,3407993),(1428,8781690634857973596329),(1429,169332911333412),(1430,170430141227039),(1431,1387141124581466137),(1432,196819494387719),(1433,170428463505430),(1434,1715930835683049513),(1435,229256563843149),(1436,1603413424443719748),(1437,208915598762044),(1438,13208332681418425950249),(1439,170428262178838),(1440,1396163717200535577),(1441,1053934680170930216),(1442,1603340847549096009),(1443,1612358492768493606),(1444,15839600859),(1445,17115291237433247915540746219387142148),(1446,1612358492768493638),(1447,486442641329111076),(1448,8634112169872106864802),(1449,23891632173),(1450,1720444882482872351),(1451,1071983718196240547),(1452,9187302805307043135638),(1453,1720444884228071518),(1454,170432825581606),(1455,1657386792662171689),(1456,68312352435422232300568732),(1457,76773726363573865208463530),(1458,1657393389933281360),(1459,1387141674337378324),(1460,227055728476210),(1461,227055728476215),(1462,172627486793754),(1463,1612349146650828835),(1464,563009331009093652),(1465,1071986469458731210),(1466,572025879400996886),(1467,572025878327255062),(1468,89620667891861),(1469,3449191),(1470,3137895),(1471,14130485214428430385174),(1472,66499000698574775524999317),(1473,4685896363877215911974),(1474,13208364209366475661353),(1475,124258908332215),(1476,9187518998432739565704),(1477,1148520721666203814),(1478,175926021652497),(1479,1058467972921122988),(1480,197370860912734),(1481,1153061708111864030),(1482,169328817659940),(1483,195720318345257),(1484,15385530367275342118948),(1485,169333179736100),(1486,8389533737),(1487,113812272791734),(1488,1080990367828926536),(1489,9150409311109021220904),(1490,1153049611067760800),(1491,136904164745400),(1492,4686036005155095937084),(1493,8523413693780588945577),(1494,563016480049299512),(1495,563016481123303480),(1496,4686036005155968368732),(1497,4686036005156035477596),(1498,563009331009085466),(1499,3137905),(1500,6715299458700362006564),(1501,486442641329152041),(1502,8486484176281428344927),(1503,127248814442283159666745394),(1504,9150512907099087233144),(1505,563016481458847800),(1506,1035946125218586774),(1507,5152316418058576443323632049209470),(1508,1387141674538827812),(1509,120960373465245),(1510,3984960623671989649449),(1511,15705358435),(1512,121510129410196),(1513,14765711508),(1514,12483739699),(1515,140754603065559),(1516,8892402629447102578844),(1517,77380661380308926557708457),(1518,1153061708514156719),(1519,1004402782663532693),(1520,1396148323836420134),(1521,463910897753448489),(1522,1711496513744511068),(1523,140204444623049),(1524,1071985916682657955),(1525,6308143854638697892265160079441924),(1526,8523251547150365376681),(1527,11275534393),(1528,563012083009773609),(1529,93700606493219322716291184),(1530,13208440770560141221967),(1531,1058450378654703779),(1532,1720444883825385566),(1533,140202632265839),(1534,4686036004055584063548),(1535,855787295844130979),(1536,1153043564357738655),(1537,1387190602873372722),(1538,14765162565),(1539,13135162744458602962995),(1540,11363757330148186365977),(1541,911217564834510596294926811183),(1542,8781713157805590569165),(1543,8892402629444485013660),(1544,9372026955617991974970),(1545,2576175523413999953472807023722500),(1546,117658147291287),(1547,122060489285830),(1548,8892375589155761365145),(1549,1062978718837366954),(1550,7895963127665627152443),(1551,15121510078609214046209153087049875460),(1552,1679549),(1553,8523251548799699968169),(1554,139653681234029),(1555,210015244501051),(1556,1153054010456481887),(1557,8338932739496235008195),(1558,8892402627248079315142),(1559,8523364145387386757278),(1560,794822491847026943178259750962),(1561,11364338363774450204692),(1562,1144042955796766823),(1563,136904701313193),(1564,128655075156022),(1565,136902688039081),(1566,2292105426830165765949484571869188),(1567,886435798184887008475155849256),(1568,1144046255069847655),(1569,1044957722989633672),(1570,1148547113099706558),(1571,1855551773201891388),(1572,29621708125842119395303462),(1573,100066833408057),(1574,3858156880637391879129872562009310750438457350),(1575,136901614297225),(1576,4685743241489885298724),(1577,229255087276082),(1578,242662544862056434120058617881),(1579,69825297047574),(1580,118478825837213285475287046),(1581,1603340298128564265),(1582,572011035054719035),(1583,140754200355017),(1584,981886981871714367),(1585,1053963273782206618),(1586,140754199961753),(1587,1022421581367271574),(1588,1153061706769293465),(1589,1148547113099509926),(1590,1062978718233223331),(1591,15121652085187000624538223610226065412),(1592,15906562237),(1593,7932955736791659724953),(1594,792358398130862429334059581496),(1595,1058450378587398298),(1596,1387141124581638164),(1597,102265856090152),(1598,999917328870596761),(1599,122060220588185),(1600,15385530367275342118953),(1601,569483248557709473859642834972),(1602,2515296122368746694291070814126084),(1603,76775607935975732257636522),(1604,14647124667723489001476),(1605,14429184023),(1606,767577836680113498797893812246),(1607,1387175209643384873),(1608,1153042464845824152),(1609,128657827389637),(1610,195720318058537),(1611,77380107892404028163219615),(1612,8120655913),(1613,170428463505446),(1614,855786745484230805),(1615,136355146301539),(1616,8486403096097724186696),(1617,9187518998432873783449),(1618,8523251547150365376687),(1619,102266795696182),(1620,1030031100196445177233518551090),(1621,8892402627248079429833),(1622,569517405213673166895515369621),(1623,1342130966160039973),(1624,4169446102448839639090),(1625,66524480495657),(1626,120960977592474),(1627,441397847486029865),(1628,9150639029325103300719),(1629,34154442070625181493436452),(1630,8855491115352408834134),(1631,136904768299161),(1632,28110846062271158846357508),(1633,2580789),(1634,1243024835114868754),(1635,14430011540),(1636,129207314743448),(1637,1071986469458690091),(1638,8486466146492507406418),(1639,125736218285698874174005298),(1640,1387159816480686109),(1641,131407344656581),(1642,10403119253),(1644,1333096278779019272),(1645,162731479343111),(1646,8781690634857772146863),(1647,1400676113860452393),(1648,990912328639266975),(1649,129206710657187),(1650,129206710624419),(1651,1612413472376471655),(1652,1121523865262678185),(1653,128106796474565),(1654,1144034166481862739),(1655,14094073949),(1656,15532581896262674595862),(1657,943375297446468557990579855410),(1658,13154549843),(1659,13154017301),(1660,981884782848458815),(1661,981894680130805843),(1662,14765711556),(1663,981902378725433398),(1664,13624737989),(1665,120960373579976),(1666,136905372786872),(1667,1040453573203165270),(1668,128657491075162),(1669,1720444884228071486),(1670,508965587268288553),(1671,314474551087313057759021285380),(1672,572019282264440900),(1673,314474552526280710840247173124),(1674,1747441190875791432),(1675,117661368910023),(1676,1794196),(1677,112163609436357),(1678,1049456924771803284),(1679,3121467),(1680,963872579738091545),(1681,208922041360443),(1682,85772108750997),(1683,1720444884026613839),(1684,14765670469),(1685,3615931166055868063782),(1686,1035950523265114309),(1687,14094276342698436444246),(1688,1387168615258095672),(1689,963870386016559158),(1690,1720444883556851791),(1691,23891640325),(1692,12629146746706792224430061777502388228),(1693,1042383294703539926719921176580),(1694,1387141674337247251),(1695,11437233557518980341782),(1696,14462675234789779685392),(1697,1085494518957334697),(1698,1441220604396503088),(1699,8523224525002509721750),(1700,1387163115082678308),(1701,13135468948544085753892),(1702,1896074820777869348),(1703,11806479187917081387033),(1704,8855473075662179123308),(1705,963880283635122230),(1706,15533194430345103900774),(1707,3800470677031586553897),(1708,68727060545577),(1709,118488824206697214043758598),(1710,855786745484386458),(1711,8523413693780588830883),(1712,1711489362825150524),(1713,563009331076202532),(1714,563012082405621810),(1715,999917328065290399),(1716,1153042464845832345),(1717,115462479847572),(1718,29621708112329671178600470),(1719,2089303612203088261587729672962052),(1720,1441184869865873447),(1721,1153058409979232408),(1722,209463542431794),(1723,1715930288813129778),(1724,38386752472029849033523238),(1725,8456454161),(1726,1144046262183723032),(1727,1603350193397932105),(1728,10920981429183024775204),(1729,140754199847065),(1730,1751954682080706564),(1731,1085495067035598984),(1732,11437553313642615029798),(1733,29621708116834920140521492),(1734,115463853326510728799469615),(1735,169328549183533),(1736,1153043564357468312),(1737,14462490573459618586658),(1738,14093884491595019575358),(1739,229263408775218),(1740,1724948484660322345),(1741,68311909709049317496742046),(1742,8855274917278574428216),(1743,8671014676765800259753),(1744,1878129702909657138),(1745,59380540596265),(1746,7748194932568920649095976520384518),(1747,7018411948854286449054533474811925),(1748,52178243255081260601996605983754985491),(1749,1711563579859771433),(1750,117572721930475793989894150),(1751,175925887434769),(1752,9482747978302466097320),(1753,136904701305001),(1754,9408897926320587399322),(1755,1144045709810909342),(1756,569509848800016688719550759062),(1757,70126220951346671708127383),(1759,2576175523413999953475555802791940),(1760,8117553787416043864223),(1761,131954214576300),(1762,596757225156455090229926371479),(1763,115460264927385),(1764,195717969240100),(1765,8892402629997261094961),(1766,1720444883825385534),(1767,8191322743263917785246),(1768,1720444883556819023),(1769,140751247286432),(1770,208915598630941),(1771,1630365194897940554),(1772,25503178877),(1773,64684541936387270565503131),(1774,169328549142548),(1775,8892402627248079167657),(1776,14093884491596361850967),(1777,11437553330685045260313),(1778,122610245099694),(1779,1062978720179380399),(1780,1153054010657964233),(1781,1896052830545313828),(1782,421967250557172199599835668075929242042372),(1783,77380144857966262831521965),(1784,71032767543893887709749302),(1785,1878060973500547109),(1786,140204444573927),(1787,12215058489),(1788,1121524965579645097),(1789,72846488553457668425375913),(1790,999917328870596767),(1791,1153058409979240617),(1792,8855265911731607879816),(1793,8781713157805590503619),(1794,13135468926553584599060),(1795,130307363242181),(1796,124808261599429),(1797,1022438075786690760),(1798,122605680975927),(1799,131405465313438),(1800,1715905546915610656),(1801,9408879925118163730598),(1802,13135162736758263480423),(1803,1035952722691031239),(1804,8892375605648435757214),(1805,574474002033287802400930152614),(1806,208915598770235),(1807,75264524637600319347916969),(1808,210015244574767),(1809,1153061708111470767),(1810,8389492777),(1811,129207314702514),(1812,136904902926505),(1813,11437526295343385591830),(1814,136904768413849),(1815,228706942173243),(1816,7010587002960048496790),(1817,118211594526868),(1818,842274297670394025),(1819,195720318345284),(1820,169328817659945),(1822,1085494517279801480),(1823,1080963974650716214),(1824,1080966173539803194),(1825,12215189561),(1826,93094003481842737564024886),(1827,102265856147493),(1828,120960977551546),(1829,4058770141606545268804),(1830,8560329705974935437503),(1831,572025878461775931),(1832,1071985919098437707),(1833,14094370921041806483550),(1834,8597223194671573516441),(1835,97318457401512),(1836,140204444467390),(1838,136905372795064),(1840,77380144848943669944123561),(1843,1148548761762881719),(1844,11031495253841127014404),(1845,25233924151),(1846,72846562344937562891083951),(1847,88521290481813),(1849,136902687924377),(1850,1148544913472209071),(1851,842270998262964375),(1852,9187550532427431878822),(1854,1035930177400258623),(1855,927843789497942074),(1857,210563859537958),(1858,1810604),(1859,819742003801809045),(1860,16712081609),(1862,633902376736029476273035395222),(1863,9408956492909435535480),(1864,65304572463278751731050665486145601540),(1865,169328817414163),(1866,7932955736241568293017),(1868,66527030820923),(1869,14832853164),(1871,14094456506474539180094),(1872,1085494517682479270),(1873,11437373169657520111635),(1874,1080966176425631856),(1875,563010433741979690),(1876,1148549312122437783),(1877,195721459228713),(1878,855786745887121574),(1879,14094270612),(1882,72543740522151658934304928),(1883,8560226109437932535960),(1884,70729171052474814881349786),(1885,77077876509566760127430710),(1887,8523364145386782736542),(1889,77380144857964063808143528),(1891,1076489519061254295),(1894,131406606360739),(1897,7896044216645155479575),(1898,8781690634858913095846),(1899,75263565298804501731590297),(1900,1144042956669026372),(1902,15906349212),(1904,62266727208663857216503958),(1905,141302211166404),(1906,8523301092793580413097),(1910,7010587004609114611861),(1911,572015983460925502),(1912,14020642520683947442296),(1915,136905372393641),(1919,76775275867550358602489969),(1920,968387181864665239),(1922,136905372278937),(1923,11437819095297446346855),(1924,72846340749794557503545480),(1925,1144050660901961848),(1926,1711499815500619836),(1928,16108069021),(1929,1144046262183968822),(1930,115464222261395501860978719),(1931,579412160151541565204149887030),(1932,1062978719843868847),(1933,8855473066866287550488),(1934,14094393464882962882654),(1935,16108044397),(1937,9445854494003337691289),(1939,16644489273),(1942,7010605019008362463400),(1945,117661167190140),(1946,117661166960761),(1947,64684541954401668739301527),(1948,28253823031),(1949,999920077448487072),(1951,1053968765165731951),(1952,13355938164705535516714),(1955,8892402629445491703964),(1956,1044962122311262411),(1957,8560329705973794521246),(1958,628943057840675982739585441860),(1959,628946084140271246017618886854),(1961,1040453574143393999),(1962,8855256902880065314898),(1964,579423041886100376784526074018),(1965,1144046259231064188),(1966,8855473085557985108026),(1967,9372026984762365821119),(1968,8560329705973794463902),(1969,4464575970687882510377),(1971,1040445327000658083),(1972,11437945196085938978878),(1974,9372026982010096779388),(1975,1017931727380168891),(1976,8892402629447102455981),(1977,8707921672961711890605),(1978,93701122929993591508942910),(1979,136904768741597),(1980,1080992568865448047),(1981,9408879933363896836265),(1982,1062978719843958959),(1983,102263105224767),(1985,71032324948175945540755634),(1986,1044962122311000235),(1987,15385025962469889556503),(1991,11806335074928565813277),(1994,100064081969215),(1995,120960977658058),(1996,927842140230459543),(1997,70729318639943150436868250),(1998,231451358846998),(1999,1035927976698961979),(2000,1387235141550932070),(2001,1035945575462150246),(2003,113811936993429),(2004,4259929638372363518329334689455885696635027460),(2005,1148544913472184495),(2006,1153061707843068079),(2007,8671010170415783207082),(2008,140754200109225),(2009,208915598811243),(2010,1035927978377003071),(2011,1144046258962169919),(2012,37781219511454120752185366),(2013,11275304997),(2014,8781717661403473027242),(2016,1071985917353828522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295a54cc73b1531 0x278c54c8af386ca 0x100450b4a999d4a 0x285e2ae855b02ba) (w 0xd9439d89090dbd 0x358c333891505f2 0x1b7e0f4834f0752 0x1d842d485a71c1d)) (q (w 0x2e2c1ed876b0ec6 0x3cc1b286df19af 0x278439d836505f2 0x36fa079ca9912ea) (w 0x234c36fc34705d2 0x25d44c4893f1216 0x3cc7db89e113c6 0x239e4738c9a9533))) (q (q (w 0x326c3f88ae71c71 0x3cc4c482010752 0x27844ba873b139e 0x16b61a385ac9937) (w 0x26e41d48501196d 0xee42ea876b15b6 0x2a6402089c51936 0x273c4ba80f31312)) (q (w 0x3ce73989e10e76 0x2a66100834119b1 0xba42ea83411901 0x2394466865c9903) (w 0x3b8c63e4c9b9a02 0x2e1c6084cd98a16 0x36f628f85731c9e 0xb406d8cf11131)))) (q (q (q (w 0xaa410883b916b2 0x36f4394850f003e 0x26e421a858d0a02 0x21d44e288f319b2) (w 0x27844d589cf09d6 0xd94791876b13c6 0x3cc39d8e2d0c76 0x275c0ab856690eb)) (q (w 0x317477780f71822 0xaa410883b916b2 0x10d42c6806b1842 0x26e44e2842d003e) (w 0x142c288850d0a1e 0x3cc4d584ff0e52 0xd9439d89cf0baa 0x290200fc9e313c2))) (q (q (w 0x20945bd853701de 0xb4060889905ce 0x2712077c5010baa 0x393c0778573069a) (w 0x273c21a899b0782 0x34c6b540ef9356 0x11b21a6c8f31c12 0x3be077858b0b1a)) (q (w 0x3ba236c0fb1789 0x11b44dc834d170e 0x7c4f189e11a02 0x1cec1b287390c76) (w 0x3de4725401f81e6 0x273c4f1801f1e3e 0x11b44dc841b1356 0xd9452b873b01e6))))) (q (q (q (q (w 0x1cec46e8734803f 0x275a077c9e306ca 0x22645bd8b4d10ea 0x13ac4e2858d01de) (w 0x10d4295801f18ca 0x3cc4d5873b139e 0x26e2077caf313c6 0x7c63280ef19b2)) (q (w 0x2a8447589e0803f 0x242c469850b1952 0xf1c19f82e9127e 0x219c01640ef9312) (w 0x3bc4dc834d8a02 0x26241e382e9139e 0x13f2236c01f0e76 0x1cd62e585d10b4e))) (q (q (w 0x3ce079873b0c75 0x278c079836714ad 0x18044f040f388da 0x163443088990fe6) (w 0x278c07789b90a02 0x242c46980f303aa 0x262439d89cf127e 0x19544f040ef803e)) (q (w 0x242c4698d190192 0x3ce02089e3127e 0x7c4c480ef138a 0x3be2858a02803f) (w 0x11b600986cb1579 0x11b2180c2ff0601 0x1634496446d9b3e 0x1d8436886f28e77)))) (q (q (q (w 0x1b6a433c76b0ec6 0x1dac43383df07ba 0x264c442896c90eb 0x26e44c089bd136a) (w 0x388c1f186da910b 0x2fe05f81088db7 0x2004084c8130025 0x204e7ca89e89003)) (q (w 0x159a46ec01f12bd 0x3d72479c17702da 0x26f2496c74d184e 0x168c5fd495f8a92) (w 0x204c3a74a419882 0x26ba55ec9e91882 0x2a7e4f08979153e 0x55a082c0190209))) (q (q (w 0x6c0ab40198032 0x29e05380868037 0x21a0abc2fd010d 0x144404340b98172) (w 0x316062808685fb 0x21a05dc0bb010d 0x34c043415382a6 0x406080808681a7)) (q (w 0x21a0a6c14d010d 0xbec0ab4087828e 0x55e28782fc828f 0x2dca17ecee5028d) (w 0xbe403245118d92 0x2bce0208afa80cb 0x1c12462c5171189 0x1adc53b47058a2a)))))) (q (q (q (q (q (w 0x2bee22e8f5894ef 0x3e6a509c5171425 0xbec54d4b4d829a 0x89e2ee822685f7) (w 0x2baa2c1c1a50b05 0x51c7c14a9b8a2e 0x2dce0208bc695d7 0x3142262c5d50989)) (q (w 0x51c08e4bc7867e 0x31461748fb8823b 0x239a293c5030a4d 0xc5461848e7867e) (w 0x285e0128a169863 0x1caa0fec34703f9 0x16844344c5d82ae 0x3b1a26bc4fd09ae))) (q (q (w 0x347c43544fd8352 0x17ac0614cd99c3a 0x78c1224cf18bd2 0x9163bc85f90bee) (w 0x1d8a68fc7c90415 0x1b6c7118d6b8de6 0x14ec458874c9b7b 0xf243a748b18b16)) (q (w 0x2d52707c6a51b7f 0x7ac6a54b558796 0x3ea233dc67b074a 0x5943774d4b966e) (w 0x2c8c2b985288ddf 0x30a661489949c73 0x2e2422285bd10d1 0xa9c3ce4b8998be)))) (q (q (q (w 0xbf419d44d389a6 0x18cc5ed4e3b8432 0x254c05b8d209c97 0x30444c8876b1e46) (w 0x22344208e370836 0x267c720899b1412 0x1dac7d84d21932e 0x2e744b48d211c83)) (q (w 0x265c4cd899f1822 0x393e3b58f229a43 0x267a480c90115d5 0x1ba608c9971822) (w 0x119406a871505b6 0xb943178cfd17a6 0x1aec71284f70cce 0x16ac2d78de508a2))) (q (q (w 0x267c575810114aa 0x142c67289691822 0x37940818a5485b7 0x3a6c5ec83d10d76) (w 0x17b424b8e490b0a 0x288216dcc1105b6 0x1cfc5d8888d0b16 0xb9633685d50ae6)) (q (w 0x10bc60b858b17f1 0x17dc3e7883d14fe 0x19b41728cfd0836 0x175416d89990316) (w 0x3bdc4cf89971342 0x18c4674418b9822 0xc946458b1885b7 0x213c51787f71136))))) (q (q (q (q (w 0x36c5bf8b1885cb 0x10bc43485410b16 0xcf416c82e51606 0x3a6a172c50b0e72) (w 0x266444a8e4907a2 0x16ac2d78e7f0e12 0xb9431782770b16 0x25f416d89690402)) (q (w 0x30444d089970316 0x2c641a38b7e8317 0x25f410089a105b2 0x226c58c4277932e) (w 0x15042178b03145e 0x142c4d0827701b6 0xb6e4cb897d0402 0xcf43fb82d90649))) (q (q (w 0x1dbc5818737109e 0x21a452a842f01b6 0x265c10082db0b16 0x228c4b4897d1822) (w 0xf2449042db9822 0x1a045918d350796 0xde4446889904fe 0x2fbc4b48d3b1c4a)) (q (w 0x37fc4c88e4712a6 0xb6c3b78e8918ca 0x249c47a818b132a 0x267c4cb89a11176) (w 0x33244ca418b9822 0xf244ff87930aee 0x9fc5918dd116aa 0x34ec4cc888d1132)))) (q (q (q (w 0xde44c886810cda 0x2fbc4b4862f1c4a 0x37fc3998e4712a6 0x22ec49388f518ca) (w 0x26844cb876f133e 0xb6e0c589931822 0x2c0c297853304ed 0x265c4be820116f6)) (q (w 0x2c640168c2884ef 0x62c4c989a105b2 0xb96608876f05b6 0x391c54c84630bf5) (w 0x21244278adf0fa6 0xb944c88435167a 0x264c2ea82771132 0x25a416d897d0316))) (q (q (w 0x544a94277932e 0x249c47a82771e0a 0x30444cf89a11176 0xb6c4be818b1326) (w 0x15cc27f8d288317 0xea42d68cb70a42 0x3194723897d133e 0x1dac4cb89690baa)) (q (w 0x168c07742778316 0x264216dc76b01df 0x264c6908be70a92 0x9dc4a9818b05b6) (w 0x1da46c18d7284ef 0x16fc13b818b1a42 0x219a0c5c18b04ee 0x36c29b42778db6))))))) (q (q (q (q (q (q (w 0xc962c98ab685cb 0x25a41a3cb9d133d 0x1146206851e87a3 0x25a42b28b9d1335) (w 0x267c0c587330c56 0x3664584896888c7 0x264c599802d1da6 0x34645e987f3132a)) (q (w 0x195419f80c904fe 0x1dac4cf89a105b2 0x249c47a897d08c6 0x118e2b9818b1176) (w 0x25a42b283471335 0x118e0c584631b66 0x118c4be85ad133d 0x11960c58b0912d2))) (q (q (w 0xd9468283d11335 0xf460c58b0908ca 0x26643368b350e89 0xea44cd862304f2) (w 0x118c0c5899f068e 0xd1e1e8895306a2 0x11962318b23133d 0x1dbc4cd44f79122)) (q (w 0x317c69d89908a5f 0x267c232888d0a5e 0x7dc27b87d31b02 0x22ec49388f5068e) (w 0x25a44a983510316 0x264a1a3ce4707a2 0x5450c8b771916 0x7546d989a112fa)))) (q (q (q (w 0x23d41a3862b133e 0x118c0c588bb124e 0x62a1a3c3d112a6 0xcb4547418b8aca) (w 0x1dac2d18a570662 0xf461b2888a8663 0x202c55d83050e81 0xc162ea8adf1542)) (q (w 0x14a2052c5910149 0x119620d84638192 0x2b7c5738c95061e 0x13de397871f10f2) (w 0x2eb2297c3c70085 0xba41a283b1158e 0x16163588a788a67 0xc2199ce1b0665))) (q (q (w 0x3982018cb0f0d62 0x68400d459185be 0x68400c40bd817a 0x13cc38840bd817a) (w 0x1bcc3b245ad8c4a 0x1f3e336895c8b7f 0x2d0a44ac76f18c9 0xd3c4bc4921869e)) (q (w 0x19b44d449219242 0x254e33689b6924f 0x1a0c49d8d4b1399 0x3a1429449a98cda) (w 0x288628b85409433 0x1e7a52bc54712a5 0x371255bc66d0d06 0x145a563c44b089a))))) (q (q (q (q (w 0x146a4f9c72513e6 0x150429e80f901ea 0x13b408040f593e6 0x146e225844d0206) (w 0x2cd636187b30201 0x27325bbc58717a5 0x11ac38a4b7f8cda 0x1b0c15c8f0906fa)) (q (w 0x2fb46a381a70026 0x86475082fd0c4a 0xb7427d871488d7 0x3a8431280130d86) (w 0x152c3e74bb18432 0x11ac1b1830306c2 0x8ea235c9150cce 0x2eac222833b0e4a))) (q (q (w 0x2ec423589530206 0x2454333821905fa 0x11145338a2088d7 0x2cd25d5c9150c4a) (w 0x11145338bab0206 0x11e259ac9150c4a 0x2224009804b09e6 0x1b0c30f88ff0442)) (q (w 0x24543128a6708d6 0x12c71e89149757 0x2eae2358bab01ee 0x13b607b84ed1111) (w 0x2ec62a585650605 0x110c21f84ed0f9e 0x254c48a86251756 0x152c18144ed966a)))) (q (q (q (w 0x2cd45d889529757 0x2ec649389150f9e 0x16de3b783650b6d 0x6ec0d5811b0b91) (w 0x4a08dc3a91242 0x46c5f3c6c31cda 0x13ec23586250cce 0x46e48a85b70606)) (q (w 0xea43368cb31331 0x30440a683909823 0x1c5417082890526 0xcec11086170026) (w 0x16dc181811b07d2 0x18943338bb109f6 0x13b42358b43122a 0x38622dbc147124e))) (q (q (w 0x4a195c32b07b2 0xcac19d8221169a 0xcae3128a67028e 0x51c1958ee10669) (w 0x6940ab80c68657 0xc6c1aa85730b92 0x13ec0dd8479024e 0xd9411083030026)) (q (w 0x248408d83350676 0x1894533814708d6 0x46e48a84ed0656 0x254c5d58a631229) (w 0x46c02587cf166a 0x46e49385b708d6 0x245431284fb0e1d 0x3ada08dc9270236)))))) (q (q (q (q (q (w 0x110c235862507a2 0x245408d892709e6 0x54c0168d088657 0xa2479683930772) (w 0x2d0c60882e10526 0x148a144cc250e4e 0x152c3e780d31bb2 0x1db414488971542)) (q (w 0x1c9438a832b0606 0x110c2798b5711fe 0x24436085ad080e 0x11ac59a89530236) (w 0x245433389270c4a 0xa2618185470237 0xcae30f82211535 0x185419d8a9d17cd))) (q (q (w 0x245433381010656 0x17a42f587270e4a 0xc0c08d86fd14ae 0x295a195c9150ede) (w 0x184c01f833b0476 0xcac38a86c30c22 0x1c9439385eb0bd2 0x1dbc181811b0cce)) (q (w 0x1594144403f922a 0x159448a423b922a 0xcec19e8a3e8513 0x40c3498617066e) (w 0xc0c361823b12a6 0x245435f8c250512 0x254c2d28d668657 0xd5648a86c30476)))) (q (q (q (w 0x254c22581470655 0x2882195c3550476 0xc0a1aac32b16ae 0x1ecc31183d18a9a) (w 0xd5407d81010f9e 0xcac5ab811b122a 0x189c10c861e86ab 0x16842d28012880f)) (q (w 0x1594567830288d7 0x162c29d8337067a 0xee42258147122a 0xd541f08c250442) (w 0x13b6392853e88f3 0x2ada279c61b0a36 0x2afc39e84ad1e2a 0x2a8453f878917ca))) (q (q (w 0x21e443b888103b2 0xc0a2d6c9210e5e 0x245431385ad0c46 0x309423c84f30b5b) (w 0xa7c11083e107ae 0xd541dc832b122a 0xcac276861a853f 0xa7c00981ab0206)) (q (w 0x37f2195c355089a 0x6ac195821f0a2e 0xd54226829f0026 0x2f9439e83f48657) (w 0x21e44408aa10f12 0x24842d6872f059a 0x188c31383031686 0xf8c1ec8c250656))))) (q (q (q (q (w 0x24541dc829f0026 0x2a7214fc355089a 0xa7c08183e90a2e 0xcae1e887ce859b) (w 0xcec28d80fb0c46 0x46c48a82cd185e 0xa7c1aa844b028e 0x46c11d89528237)) (q (w 0x8ee490872e8237 0x20e403c82b111cd 0x46c55a874f1872 0x6240c98c5080f3) (w 0xd2c3408079156e 0x2ad461c8ad7157e 0x1cc55b40798236 0x1a0455f807900e2))) (q (q (w 0x30e4566811b156a 0x76473540798236 0xd2c55a8079053f 0xa7a03cc11b1872) (w 0x1bcc3af429f8696 0x254a166c76d17ba 0x36c3a580e31522 0x2f9439e8a7307ee)) (q (w 0x21e443b8aa1141e 0xa143c987c10e5e 0xd2c41c8681171a 0x245414f82cd056e) (w 0xa7c79c8806853f 0x309435f811b1872 0xadc1dd891500f2 0x1e461286bf059a)))) (q (q (q (w 0x1e608d8c39122a 0x1e603c82890605 0x3a146f4411b96fe 0x2cc441c89a88513) (w 0xa7e03c8bcf0236 0x1f3a097c0d3025d 0x32043f842b78a92 0x152444a87ce86ab)) (q (w 0x1dbc48a43d1922a 0x245478282b687c3 0xf8e174880a856f 0xadc5a18b3d1092) (w 0x10d403c8bcf0a02 0xade1e88c390236 0xf8427580610e65 0xade15b8d090cce))) (q (q (w 0x254c22a8079016d 0xf4648a8895056e 0x1ac27c84bb1921 0xca6194872a87c3) (w 0xf847048bc50e6e 0xf4403c89150ede 0xadc4a984550a16 0x31f469689f088f3)) (q (w 0x1e41e8850b08f2 0xf4615b895308aa 0x14840f48f051685 0xf4461c8bcf122a) (w 0x2a6223cc3a900f2 0x3243c38a5d08b6 0x387c29287e91686 0x106c2fa8b9b0a16)))))))) (q (q (q (q (q (q (q (w 0x11545e7891508f2 0xadc4a983d11872 0x14f223cc11b00f2 0x33f46568bc517be) (w 0x142c03c857317a6 0x13ce708874289db 0x30e455a8cf30e85 0x146c3b48c248a37)) (q (w 0xea417484ed1ae6 0x11e43e783490a16 0xadc4a983d11872 0xcac15bc455122a) (w 0xadc1a983028657 0xadc52b83028693 0x11e61e58f1487a3 0xac630382b10c05))) (q (q (w 0x20ca25dc4bb1c11 0x1e43e78869063e 0x168c48a876d08aa 0x295c15b83030a9a) (w 0xcaa18fc2b70606 0x165c2cc822918fa 0x1d0c2bb850b1a12 0x1a0455b8051075a)) (q (w 0x21e455083d10a56 0x21fc51785851662 0x29fc7108079179e 0x46c18f8c2510ee) (w 0x1dc1e580428453 0x20e4569822900e2 0xadc181831f184a 0x1dc1a4872e80ef)))) (q (q (q (w 0x37f203bc2b70606 0x15c37742298b4a 0x10c1e58ab70f3a 0x1b841d48b231b5e) (w 0x2b4c41c8681122a 0x22043c488791542 0x46c0188b311c42 0x21fc5178079179e)) (q (w 0x8b4428887714fe 0x334c23942b786a6 0x180c2c5842f0ad2 0xb2c38a869315c6) (w 0x594684850d07fa 0xeb43a185730aee 0x2a8408d8bcf0cce 0x1e2443f8a2f10f2))) (q (q (w 0x245427d88511102 0xadc4908077124e 0x1a4c6e5431f80f2 0xf2c0c4874f07f6) (w 0x248418f8031053e 0x1e45e78667056e 0x21fc51788790236 0x22043c4887714fe)) (q (w 0x249c48a84fb10a2 0x375414f42b780ee 0x41c0188d09014a 0x2a845178a7f056e) (w 0x214443c887f10ee 0x1cb408d8079179e 0x1644379828880f3 0x199c27d876d17b6))))) (q (q (q (q (w 0x249c3198079184a 0x1c5a083c91500ee 0x6bc36383fd0596 0x15cc2e385d10de6) (w 0x13ec3b683a91646 0x1dc49389150cce 0x2a844908079184a 0x8ec440878910f2)) (q (w 0x168c5014107820e 0x1dc56e89268237 0x1de0838303122a 0x41c18189150ede) (w 0xd9c7128966820f 0xa7e2f481008477 0x2d7c15bcbb71181 0x4c73b83e8863f))) (q (q (w 0x31b41358f670e1a 0xbe45c38de702ae 0x15541a3432b8bce 0x19247d686f28693) (w 0xa846b543d18ed6 0x13b61008d2a88e7 0x3a32239c76b08e5 0x2d4228dc2f91e6e)) (q (w 0x9b44bf40c5818a 0x16461788a2884db 0x58412b867d1cd1 0x2c5c1ba8a07061a) (w 0x20143fe888d0fc6 0x1e8c5b48207040a 0xcfc1d18c491016 0x169c160851a8747)))) (q (q (q (w 0x2b6c1b285a90de6 0xf6c66b87b10ec2 0x29444e1451b8ed6 0x26da2d6c9c9138a) (w 0x16de4de89b914a2 0x275a2fac76b0ec1 0x2eec16485d71ab2 0x159478f85ad0a02)) (q (w 0xf441a38df50082 0x17d619f85f50772 0x26e2303c76b17ad 0x159430389b70292) (w 0x17d41e883471bea 0x1c8c3de8b6c8beb 0xee415085be8c23 0x2d4c0f18c1f0c22))) (q (q (w 0x20f420e84210bf2 0x25b42808b69102a 0x25ac1e883470c0e 0x247c459876b18be) (w 0x19a4020896f11da 0x25cc2eb856512ea 0x17d46fa81d50c56 0x35fc0f18d388543)) (q (w 0x21046a680cf0706 0x387444688d104ce 0x22cc6fa803312f2 0x1044b788ed123e) (w 0xe644a786690bae 0xcc2019c3d1068e 0xcc4b68a0d0a16 0x25d44b5896718ca)))))) (q (q (q (q (q (w 0x317c315833d0dae 0x1dac0ea87370aca 0x205c1a340339bea 0x37d478f85d707a2) (w 0x99e15085650066 0x99c4ed8b9d13ad 0x37d415080330aca 0xce1e8834705d6)) (q (w 0x99e3af886f0de5 0xf7437942a18ed6 0x2f52198c7610ebe 0xe0e3b583310542) (w 0x26dc4de866d1839 0x5c4e743d1936a 0x28247dd442192ea 0x2da441e88870bf2))) (q (q (w 0x25ba210c4210beb 0x2f3c21085010b5a 0xd1c02084219e3e 0x18bc3b58737067a) (w 0x16da2d6ce4103aa 0x2f5c4b645b797ae 0xcc41a385ad0b6e 0x1cdc19e83830066)) (q (w 0x39040ea862f0ed6 0x174c28084ec8b5b 0x27244e989bd131a 0x10433386770cbe) (w 0xafc2d18331068e 0x219c3b5875f0de6 0x2e746d189d28b6f 0x1dac19883470b6e)))) (q (q (q (w 0x175428085f48b6f 0x25c44b7896d1142 0x168c1b4801f0b6e 0xcc02085ad0ebe) (w 0x1cdc19e82a10706 0x39040ea862f0ed6 0x107462c84088b5b 0x2db409b8c1f0f26)) (q (w 0x78c0f583bb165a 0x105c52f8e450562 0x1f2c6bf80971662 0x1fc43f18435152e) (w 0x1ff44218787145e 0x1e6c4058b691942 0x29241a38ccd0f46 0x25b2204c5d50c76))) (q (q (w 0x268c2f0898119be 0x260c5f1896e8b6f 0x229c29245e1934a 0x2a3c29e887b023e) (w 0x13fc28085b70b46 0xd1c2f08737067a 0x16de020876b0662 0x3c1c0838da31919)) (q (w 0xee406d8da10fe2 0x142c4398a8f0322 0xda42db84090b46 0xcc41a380410c76) (w 0x75415083830066 0x16b43b58737067a 0x1d945cf81788813 0x223450489628b6f))))) (q (q (q (q (w 0x17861dd87a318aa 0x230c65883a31379 0x1cdc19e85e1125e 0xeec1cc85d50ed6) (w 0x1ff43f880b08747 0x230c3d1880b1a56 0x10cc21a8431125e 0x1dac39b833d0746)) (q (w 0x31544aa43a38baa 0xcf41dd83a31346 0x354c2ea876b0e6e 0x24a1d1c3470cb6) (w 0x210406781e31afe 0x282444688d11772 0x26f428383990cee 0x255c4d1892f11fa))) (q (q (w 0x33fc67d89b31372 0x150c2db85a30746 0xd1c02084090c62 0xa841c180330662) (w 0x1dac39b833d03aa 0x35a2049c5d50b5a 0x73438088e30ae6 0x644127858b0cbe)) (q (w 0x274c2e98bcf10d6 0x25c440d8cb70ffa 0x7541c1863b06d2 0x232c48185ad0e6e) (w 0xd1c1cc8f9f126e 0xa844c2876b0662 0xcc04989c10a02 0x15244ad41cd8082)))) (q (q (q (w 0x1dac0e686310a86 0x24c2d689a703aa 0x2f5c4da41cd8066 0xcc3b58093039a) (w 0x259c2c8894e8067 0x1e245f983f505aa 0xe6c44688910fe6 0x14042ea84ec8127)) (q (w 0x27144c48975139e 0x24e44280931592 0x11c443383bb1e2d 0xd1c04983b91f3e) (w 0x7740ab40938082 0x7761758420839b 0x88a150c34707a2 0x26344e989790baa))) (q (q (w 0x7c1d488828447 0x173c27482230126 0xa8413b83e5033a 0xb6c3498041068e) (w 0x2b740198e59058e 0x1cdc19e8e4118be 0x247411940938ed6 0x15cc00f84750836)) (q (w 0x13942e38d910252 0xf7c5e784f114a6 0x24c43a83db108e 0x1cdc72c80330d26) (w 0x39043b58c5f15ba 0x14045c289c08127 0xba44c3412999fe 0x88e42087a3180e))))))) (q (q (q (q (q (q (w 0x1354111851b068d 0x1b4436a8bcf0d8e 0x390401980930de6 0x17e213bc887111a) (w 0x9da1c1c8411e3e 0x7a44b6896f0a02 0xb6c020888d0706 0x1b4436a8bcf0d8e)) (q (w 0x390401980930de6 0x1e8c28d8c7a84ef 0x25b44b785010446 0xb6c020838303d2) (w 0x1b4436a8bcf0d8e 0x390401980930de6 0x25d47d989788447 0x1bcc36886c712e6))) (q (q (w 0x9dc72080330126 0x12143c6802284ef 0x1f4c11b82ef05da 0x211416a8d0d1bae) (w 0x17e445b88f1130e 0x7c78f81e91776 0x1a4c28d8369021e 0x1b545e786c708aa)) (q (w 0xcc04986f30da2 0x1dac39b833d1c82 0x88e13b822310aa 0x10411181dd068d) (w 0x1bcc36886d50d8e 0xcf472080330126 0x260a0eec76b0e6e 0xb541a38a390a36)))) (q (q (q (w 0x7744e089c5002e 0x2f3c36386930082 0x24c37986d10daa 0x5e13b81e90066) (w 0x26e41118149068d 0x10400b89b3136e 0x1bcc36386d105b6 0x5e13b80330126)) (q (w 0x1b4436a86c70541 0x390401980930de6 0xb6c3b58737067a 0x4a414641498082) (w 0x2e6442481490a36 0x7a400b84ff0e42 0xb6c349804104ee 0x1bcc36886d5179e))) (q (q (w 0xcf472080330126 0x260200bc76b0e6e 0xba4237897f1042 0x1e8c67b830c8127) (w 0x2dec2fb841b0126 0x1d1444688410fce 0x3ccc742829d072e 0x1a4c2b98f1f0d16)) (q (w 0xaec162875d067a 0x9043688bcf0582 0x75431d83630216 0xb6c2d4876b0e6e) (w 0xcc37986c71c9e 0x374c39a4129802e 0x13fc291851f1cde 0x20f452d80928293))))) (q (q (q (q (w 0x732049c5f7102a 0x106c28f87250e52 0xcc3498f1f0126 0x9041b18bcf05b6) (w 0x1cdc0ea80170c76 0x42c09481490ed6 0xb04727863b06c6 0x1d7436886c7058a)) (q (w 0xb6c01985a90de6 0x1dac39b81d5002e 0x5e404788708127 0x1dac00b80331c9e) (w 0x1bdc60080128217 0x1d8c163810b0d8a 0xcc3b581d50126 0x4c0478c968127))) (q (q (w 0x1b5436984730de6 0xcc3b580930d7e 0x227c29f4017802e 0x24e40980948067) (w 0x1e247228ca918e9 0x22344488aa10fce 0xb647ad83a91592 0xcf400f834717aa)) (q (w 0x42e2f38f6e812b 0x19dc04941298e0a 0x281a0a4cf1f0252 0x5e617483c719e6) (w 0x4a40e841cd8292 0x25ec77f83a903d2 0x7440e6823a83a3 0x32fc04a8149067a)))) (q (q (q (w 0x142c39c8e2d003e 0x4a40424149802e 0x5244f488131416 0x1ce465f8e2d012a) (w 0x1502042c50b002e 0x3dbc225853d1c1a 0x331a04ac9e9131a 0x3b1c0908de71f7a)) (q (w 0x15042d2816f023e 0x3dbc671844b0a7a 0x3c7c0bc41498a32 0x146404a814902df) (w 0x142c042863b1caa 0x25ea0a4c33d002e 0x25400f81cd973a 0x21431d8e550a32))) (q (q (w 0x8ea0e8c0170a16 0x74400f81490cee 0x18ec72a8519012a 0x52600b850b010a) (w 0x2e0a0eacb9d12cd 0x1884173858b03ee 0x3b1c395844b0c86 0x75419f816f1ede)) (q (w 0x52439b803301f2 0x13c00f809503a2 0x18ec28c850b1caa 0x25ea019c017010a) (w 0xb647ad85551ab2 0x7c00b8033068e 0xce042863b0a32 0x3242fb841b198d)))))) (q (q (q (q (q (w 0x175444688d11082 0x2b2419f8677009f 0x5e204ac2eb13aa 0x7c04a833f0cee) (w 0x229c7714095868e 0x3c4c4f88c7d0b42 0x360c28583a9012a 0x5c04280330c56)) (q (w 0x2c040588f12812b 0x1fcc5bd87fb13e2 0x225c21784330862 0x274c1578ae11132) (w 0x27a446d8947135e 0x142c00f8347012a 0x5c04280330c56 0x3c4c4098b32812b))) (q (q (w 0x10bc2a089f101b6 0x2dec3f989d3160e 0x31f42d084228163 0x282405841498452) (w 0x7c2c588611132 0x1e9a058c0171542 0x19943338693140e 0x111c00982691efa)) (q (w 0x119c67188090bda 0x1fcc51788991a16 0x36c07c8b330fea 0x14f429f842f0102) (w 0xcfc00f8aa10162 0x2540a48f13078e 0xcc31580170a16 0xcfc1e38ca9010a)))) (q (q (q (w 0x2540a48f1305d2 0x214019862b0a16 0x13c50340b1802e 0x27541d4833f0cee) (w 0x3c4c17480b113d2 0xcc31580950292 0x214285801f002e 0x28dc21685248067)) (q (w 0x14f42a085a51d0e 0x2ec395404f8a16 0x1824225808596f2 0x142c01980b711de) (w 0x182404240958e66 0x102c6758cad00d6 0x1ccc2858033012a 0x2562858d1c810b))) (q (q (w 0x367410e867716e1 0x2e9467e40b18ae6 0xee41eb83470162 0x4c0a3853b0676) (w 0x1134225860f0972 0xd8c114863b1cde 0xcc04a80c9010a 0x1cdc19e87330a16)) (q (w 0x17446e984d6810b 0xcc67e8bd31cde 0x224c5bc8a128163 0x97c4588ed88293) (w 0x106c7048cdd0d9a 0x161c2c481490a4a 0xcbc31d80b10ae6 0x1cdc019801706c6))))) (q (q (q (q (w 0x168400985410e66 0x142c042853d0b4a 0x13c7438b768163 0x14f42a085a50162) (w 0x2162858033010a 0x1d6c78f8b71068d 0x1a4c3668f5f0722 0x2fbc31d8cdd0242)) (q (w 0xfd2058ccd50192 0xf041a8830d15d2 0x27a2090c2eb0732 0x198478f81210262) (w 0xd1c70082cb0576 0x38d410a82431afa 0x13439880b10c56 0x7344f140b18192))) (q (q (w 0x2e744b8412193d2 0xca439c41318876 0x382400e81f30162 0x4c7438691085a) (w 0x1694035806902f6 0x14f42a081490b42 0x3404042850b002e 0x2c60198bd319fa)) (q (w 0xd1c330803f16e1 0x290c15f8e4d1b3a 0xcec39883b907ae 0xfe2d08c2f066e) (w 0x18241a4850b1edd 0x32401f83690e72 0x2a7467e840b17a6 0x4845f78a550a16)))) (q (q (q (w 0x2ec25b88cd1a02 0x2a7475f8085002e 0x2de40618bc50a16 0x2f4c019842d00d6) (w 0xfe67e80b10816 0x31e205dcb7113d1 0x2ec0f888990fce 0x28c1c8834717aa)) (q (w 0x37dc78f82471b86 0x18ac6d98563042e 0x2a742c58ebf007e 0x2de40618a55178a) (w 0x1ac03680d91842 0x3354058840b085a 0x5c67e8bd30192 0xfe2858033009a))) (q (q (w 0x21a46928d1b0a49 0x16ec2c3858914aa 0x142c0198085007e 0x2163798108807f) (w 0x2c67c28e570e29 0x2ee351858f15c5 0x2bfa06cc50d0e55 0x1c6d441098c5a)) (q (w 0x335464e400781a2 0x3edc17c8d190293 0x242c00f827f0772 0x23741a8893f11a6) (w 0x2d9a0b7c04113c6 0x23741a88d190192 0x318c61d8cc883a3 0x3cc66a89751312))))))))) (q (q (q (q (q (q (q (q (w 0x13ac2be8d1903a2 0xea400f816f0fce 0xfc2a489b881e7 0x25d461d89ab02df) (w 0x1f9c18988dd03d2 0xbe464e83b904fe 0x24fc485801f19aa 0xea400b89e311a6)) (q (w 0x74646e83510192 0x27fc62684850eed 0xb446082b30d5a 0x142c40889b90b1a) (w 0x24fc469890b09fe 0x175c27f84d513c6 0xd1a0eac7db14fe 0x14940648b7103a2))) (q (q (w 0x2942fb841b03aa 0x21043f38a7f1a7a 0x41c59d888d110e 0x23741a8801713c6) (w 0x3a920e8c9d70bae 0x7444e280f30d4e 0x3ce00b89e313c2 0x2943ce8dad1a4d)) (q (w 0x7563168b1a83a3 0x28da0eec6b70cbd 0x145429e85410b4a 0x4c6e0865883e3) (w 0x54c032856f196a 0x14345c38ce51456 0x26147da86de83e7 0x87648189371196)))) (q (q (q (w 0x274a111c0d70a51 0x389c0f9423b9882 0x2d2439c41f385f2 0x90e3458b488483) (w 0x1a5412fc01713a9 0x277213bc6291ef2 0x18a47bc8277002e 0xa3600b89e284ef)) (q (w 0x9de3148f7904ee 0x30d214ecf790519 0x3de412f42a1802e 0x25ca12fc29d0542) (w 0x275c4ed829d973a 0xa8434b81208543 0xa8612f80170c56 0xa844d5816f11b9))) (q (q (w 0x1a5c4e1416f84ee 0xea47864277938a 0x1e7a150c69713b6 0x19fc25e8d4f0362) (w 0x2bda157c6e30cfa 0xa1a15dc3cb0362 0x3a440f2800904b2 0x1f641e383c10dae)) (q (w 0x30f403f89ff05a6 0x15d415d85770f3e 0x34f415786ff04ee 0x223444887e70f12) (w 0x1a8c35283a90542 0x276c49d88cf120e 0x1ce419e87490b66 0x9662b9816f0d2e))))) (q (q (q (q (w 0x9de34b8b9d13b5 0x1954565811115ed 0x1e2413b86d7078e 0xcf412c8b231122) (w 0x233c483816f0e72 0x1d242d989db1276 0x2c2414e42598d2e 0x3de434b89db04b2)) (q (w 0x7c079836884b3 0x9640b787390752 0x5e43e3867281e7 0x1f9c0e5820b0a16) (w 0x9fc47389b9019e 0x26247db80150caa 0x1ce4079822d06c6 0x242c7bc85ff02de))) (q (q (w 0x1abc3a4893f11a6 0x23741a883a913ae 0x9644f080f384b2 0x2f4a13bc28d04b3) (w 0x29ac3be8cf10b76 0x1ccc01f828795e2 0xa3612f816f0d26 0x142c5e984bb0a49)) (q (w 0x96400b89e8853b 0x5c6d981208543 0x96412f8017131e 0x1ddc0fb8ea2855f) (w 0x174c2f185e50c36 0x2cb44ff8d19177e 0x223446887f30192 0x3ecc1d482e9067e)))) (q (q (q (w 0x19ac4a588df122e 0xa841578017137e 0xa344ee869b0d32 0x1a4c0b7827704be) (w 0x28020b7c259002e 0x278a06ec0e101ba 0x3864f489dd1f66 0x263a12ccb5f13c5)) (q (w 0x2fc44ea425f901e 0x142c7398ca312f6 0x1df471b89d484ef 0x2f4c29285bb0836) (w 0x30ec7d88c330192 0x142c33583510242 0x278c4f4827712ca 0x22343f38841007e))) (q (q (w 0x2efa13bc9dd01c2 0xba4353828d8bae 0x9644bd8db3131e 0x19ac447886502de) (w 0x2dec57c89d513d2 0x278c4ee80e1111a 0xa3212cc277137e 0xcfc46880c91a32)) (q (w 0x48461d898f05d2 0x223412c89b10752 0x27744f1866b01c2 0x38613b89bf13d2) (w 0x9661e38a8d1f65 0x9de048808d0b71 0xf64146c3d70025 0xb0c30d42a1871a)))))) (q (q (q (q (q (w 0xabe1c68c8716c6 0x2ea215bc2b70dd1 0x308415042c38b1a 0x198c2708498858b) (w 0x3a2409042d38cbe 0xb6e0d180188243 0x3f0434986cd1e99 0xca620d89b104d2)) (q (w 0xb120e6c1cd13d1 0x55c13582d31836 0xb165c382f91212 0x24321c1cb6b131d) (w 0x1f344248a9908b6 0x263c1d48c810a42 0x26c44f4876f18ca 0x17544bd81e90242))) (q (q (w 0x7344f1856513aa 0x38245c343a38a16 0x1fb445283e10316 0x29d41008845131e) (w 0x2dc022841b07de 0x1cdc19e83a312ca 0x1dbc09089b10a16 0x7a44f4856513aa)) (q (w 0x1164bd81cd13c6 0x24344248ae71735 0x293c4b28c65131e 0x7a402289bf086a) (w 0x15944ea89e90ede 0x26c44bd81cd13c6 0x47c5e240458242 0x197a090ccfd17a6)))) (q (q (q (w 0x142c26640b18162 0xc04395418b8c52 0xe8e39d8cf8839b 0x16341e8c43b1391) (w 0x212a1f2cb0d177a 0x7fe0ff86b30792 0xfbe3a683a30e9d 0x102600e85ef05a5)) (q (w 0x53a210c5170451 0xcd20a7c57d02a2 0x4a211cca51f32 0xcec1f482210842) (w 0x6a4082442181f6 0x15ba082c77d14d6 0x10c622e8afb1926 0x2eb2219cde70025))) (q (q (w 0x224c29244478736 0x15dc5d6444d884e 0x12ac254874488b7 0x1434677874288cf) (w 0x3872237caa10742 0x348c5e944718be6 0x11c44058501125e 0x24cc57382eb14be)) (q (w 0x11be1a98aa108de 0x11c62ea85571015 0xe8417588b508dd 0x3464499446f95ce) (w 0x11ce5e9892f005a 0x324186833d1cb9 0xa3c48f863108e6 0xfe42b9880314fe))))) (q (q (q (q (w 0xe8417583c11646 0x26c04c8ae71542 0x252a1fcc46f1286 0x282449f4473802e) (w 0x11bc4a1847307f2 0x282446e43f99542 0x26e2237c30d06a2 0x17cc33b890b0b62)) (q (w 0x3441a88a5f038a 0x2ac064857317a6 0x943ca87ad0f22 0xe84573886b08de) (w 0x57c175887d07f2 0x12b43fd83c114de 0x11be5508a071646 0x77223ac641020d))) (q (q (w 0x228c23741dd8bce 0x105c2388fa0896f 0x12dc57382eb06e2 0x11bc08381dd14de) (w 0x1fec1e0886b049e 0x2a845918a070cce 0x148c19e8c0283bb 0x22cc66044178e72)) (q (w 0xfe40ee8551096e 0x29bc0af84ad10fa 0x1fec1e08ae7051e 0xbac5508b23140e) (w 0x11be26f866083bb 0x387433b88a313c5 0x5c0ee8aa1008a 0x2cac698809e88e3)))) (q (q (q (w 0x2b9c1d082eb06a6 0x32240e28a1e813f 0x332c43544b78aae 0x262c40583bb0ba6) (w 0x12e623887fb05d6 0x12ee48788d71401 0x12f64e385011375 0x1e5428088fd096d)) (q (w 0x29b466882831982 0x2b9c17583531656 0x387425683f90ff6 0x12f455083a10e86) (w 0x1db408d804108e2 0x34c4405411b89fe 0x387457382eb06a6 0x12f608d8aa10742))) (q (q (w 0x1db435c82670971 0x46c5508e1d0cce 0x2a8470e8107097a 0x2a8423a8e1c8237) (w 0x387433b89de88eb 0x12e6550811b08e2 0x33041d5890b013d 0x12b452f82830f2a)) (q (w 0x1d0c66883f91c3a 0x12e41a98a6d0742 0x2b9c1758aa10236 0x46e657886a813f) (w 0x1fec17584b71be5 0x2a841d087431c3a 0x1ebc3ec8006896f 0xbac22f877f0f32))))))) (q (q (q (q (q (q (w 0x12b401283f90ff6 0xe843a181691c3a 0x2b9c1d083111542 0x2a8470e81070c82) (w 0x361441d400785d6 0x1c1ac80cb121e 0x2f2423883f91016 0x5a470e84ad004a)) (q (w 0xe841888aa10e86 0x1dfa003cae705d6 0x12b41fc87af08be 0x2a841d087431c3a) (w 0x2f2400380af198a 0x2a843a18169004a 0x2b9c17583a10622 0xd660ab8eae800f))) (q (q (w 0xfe42bb84b70f29 0xe843a184ad004e 0x1c5508e1d0506 0x1423a837a896f) (w 0x1fec66084b70aae 0x202c14187990fb2 0x1d0c70e84ad0be6 0x1c0138aa10742)) (q (w 0x46a002c2eb07f2 0x2cc0a0807b031a 0x1fec1758b3b06f6 0x1e643ec877f0f76) (w 0x1d0c25683f9004e 0x2a8470e82830742 0x17cc4058557000e 0x21ac53781c502be)))) (q (q (q (w 0x1c3fd82eb0782 0x2a8470e83a10e86 0x1d0c1a98cd0800f 0x279c5738aa10742) (w 0x1404f800708e2 0x199c6368b72800b 0x3e5c00989bf0652 0x34044888e4919c2)) (q (w 0x14342be80451c52 0xe0c443400789d6 0x1ce44f48363140e 0x107449c407b808a) (w 0x20442fb82e905de 0x1a845818841177e 0x281c1d48849111a 0x237c48b89e9060a))) (q (q (w 0x175421a8045045a 0x2ce4518044813f 0x19dc4df8ced013d 0x114315803f13aa) (w 0x1c05989e31362 0x107c4a2409f93d2 0x302c3e280e304be 0x7ac12289bf19da)) (q (w 0x245c4a5803f0cee 0x2cc4f1822d11be 0x21943f98841000e 0xea469e8b9b111e) (w 0xba444687e71812 0x259419e8363131e 0x11404f873906ce 0x2cc4f18a0913d2))))) (q (q (q (q (w 0x106c67a400793d2 0x18d42ea8e3700f6 0xcfc1d488d10192 0x210461d898f05d2) (w 0x278c33b8a07111a 0x11400389e90166 0x1de43e2841e80f7 0x38c5df83c30646)) (q (w 0x179c0c589bf1eea 0x1fcc68c807b13aa 0x234444680c90196 0x19dc7398965140e) (w 0x3844c782e9067e 0x245c0598c3b13c6 0x27a41d4822d11be 0x1e62003c045000e))) (q (q (w 0x1d0c39f83ad0d02 0x15dc2ba8798808b 0x3dcc74d4045808a 0x1ee2f684970106) (w 0x1e9a041c59f0ad5 0xcda04fc9e91e7e 0x2ce2f386211d8e 0x188429e84fd0a81)) (q (w 0xb82070c5e70896 0x197c3898831056a 0x57e0fb82788237 0x36bc4038b13012d) (w 0x25e116834f0752 0xada0c6c3a91b5d 0x26e34e809b013a 0x49204bc097128d)))) (q (q (q (w 0x251a04ec147084e 0x7161a98ac3031a 0x21212fc08700dd 0x1db41668bdd0d8a) (w 0xa0e392835a810b 0x250a15ac3b915b1 0x3142166c1c508e6 0x4a449d4323867e)) (q (w 0x5e40c68c310cd6 0x15942858df7127e 0x36cc49182e91612 0x247c0e289430c56) (w 0x4a61668947012e 0xc8c0718b091235 0x25c48f8099078e 0x24bc4a381c51286))) (q (q (w 0x248a04cc2cd0252 0x7144a180991b66 0x320a04cc097123e 0x14402a80990876) (w 0x1c4039805300ea 0x4a621d893e81c7 0x5e649f843b128d 0xb360e287371285)) (q (w 0x5c3b781791295 0x14402a80991906 0x1c4039805300ea 0x5e616681c51286) (w 0x20143f38aa1115d 0xcf41d4818d100e 0x5e41b1892305d2 0x25c48f81c51286)))))) (q (q (q (q (q (w 0x26c6414179928e 0x1d402880550132 0x24bc038807300a6 0x251a04dc93f02f2) (w 0x5c4a140e381c6 0x3c14094418d838a 0x247c48d818d1296 0x320c0e28943012e)) (q (w 0x1d402880550132 0x251c038807300a6 0x247c318809a831b 0x26e0e28943012e) (w 0x250c00b80e31295 0x298449f40e3838a 0x5c4a5809b01c6 0x250a04dc1c51286))) (q (q (w 0x38e09481c514c2 0x6340bc8549125d 0x24ac31a80e28253 0x251c04d8d7b0252) (w 0x7144a180991906 0x1cc03a8097123e 0x14c028805500e2 0x14e55889bc80a3)) (q (w 0x5340a1848d00dd 0x2a9202ac26b04c6 0x1c63128b110572 0xec5818a2f1509) (w 0x8d4476403b8072 0xee01d890e80e7 0x1dbc485843b1225 0x1d601d8017122e)))) (q (q (q (w 0xbea04bc54d11d1 0x168463e409986c2 0xcf41b187ea8137 0x1fdc01d80750e6e) (w 0x1f4c0398b31109e 0xe401a8b31109e 0x2dd447840358baa 0xd448180371b66)) (q (w 0xdc5ce88ec806f 0x244c2b2890b0cee 0xd44818017122e 0x18b44f98a04806f) (w 0x299c14f4039888a 0x864535844514ca 0xee01a89030c5a 0x2224039c54b11d1))) (q (q (w 0x1ca03ac037121e 0x1d44f7807386c2 0x243c30e8a670bd2 0x240c3168219006e) (w 0x1d601d88fd006a 0xdc48780731a8d 0x23f401a890305fa 0x152c48740738076)) (q (w 0x386a071c8fd006e 0xd8421188890bd6 0x10fc03980e311d2 0xbf401d80750886) (w 0xd448182190c5a 0x3ec2a388fc8077 0x23e404b8037121e 0x1ce01b890f0076))))) (q (q (q (q (w 0x243c01d854d11f1 0x14489403b806e 0xd846a382f911ea 0x1cbc43c803b11d2) (w 0xd4481807306a6 0x336a01ac037121e 0x243c397887f0f0e 0xd4476835d006e)) (q (w 0x1faa01ac037121e 0xd4478834b0fde 0x198201ac037121e 0x150201bc66708fa) (w 0x17ac07f403b817a 0x179c23640738bd2 0x137c25a40758c5a 0xd7c4ce40978cca))) (q (q (w 0x25dc6ab898a81c7 0x152446e4129933a 0x5e61f0842c8287 0x1ae471186db0b7d) (w 0x5e60bc851e831b 0xb82094c12913a1 0x10220e2c71711aa 0x111a11acc6d0966)) (q (w 0x8744e9429f9896 0x8bc4bf421d92e2 0xd44d788bf12d6 0x8bc4c042b980a2) (w 0xd4461896d137a 0x139c2dc422f80a2 0xbee0288790859b 0x1e52191c0510f25)))) (q (q (q (w 0x14402e432980a2 0xd6e028879880bb 0x1fa1afc0510efd 0x1e5a03fc03500a2) (w 0x1e021bdc03500a2 0x1e721c1c03500a2 0x1e2a1fcc051006a 0x27fa20fc03500a2)) (q (w 0x1dca211c03500a2 0xd43bd446d806a 0xd40288c6e88e7 0x12de01a877688eb) (w 0x3aa005c0350015 0x3302075c03500a2 0xd43bc44b980a2 0x13360288d6e897b))) (q (q (w 0x34ea26bc0511a81 0x356a270c03500a2 0xd464444e5806a 0xd40288c4c89e3) (w 0xd40288dac89fb 0x146601a8d848a2b 0x9fe028803504fd 0x146e01a8051183d)) (q (w 0x14860288035163d 0x14ee02880350b2d 0x150e01a80511879 0x155e01a80510c01) (w 0x158e02880351a25 0x4602880350021 0x164601a80511a1d 0x37b22cbc0511909)))))))) (q (q (q (q (q (q (w 0x1445f545a580a2 0x14401a81fc8b5b 0x149e028852683fb 0x5602880350029) (w 0x16c60288035155d 0x16ce01a80510ca9 0x10e02880350085 0x2d602880350169)) (q (w 0x16de01a80511695 0x16fe028803511ed 0x2822f0c0511051 0x14424f40a180a2) (w 0x144475449f806a 0xd460945e3806a 0x14447345e580a2 0xd436f45f3806a))) (q (q (w 0x14450b45f580a2 0xd46a54601806a 0xd4269460780a2 0xd412244d380a2) (w 0x1440e8424580a2 0x1446d241d1806a 0x14406e4609806a 0x14429740dd806a)) (q (w 0x14425d4035806a 0x11602880448977 0x8ec3ac8b910f4d 0x2712028c9d300a6) (w 0x14be586858d07ca 0x27242ea8501101d 0x1d4444c85b313a6 0x315c3968001078e)))) (q (q (q (w 0x230c2d989bc8c1f 0x163446385b28c23 0x183e308860f00a6 0x155a30ac46d05f5) (w 0x155e19f827f0fe6 0x15ba30ec473083d 0xf32310c45d02a6 0x136474743cd84d6)) (q (w 0x6e44ec44d981f6 0x190e083873e8373 0x12e208fc11f0a49 0x1956140864982d6) (w 0x6e2254c4a90c91 0x54c21841b982de 0x51c19780c68863 0x153e109854e865f))) (q (q (w 0x55c285821f0505 0x196636586648507 0x2bf232dccf10a45 0xc7a336c3db106e) (w 0x2a7c4b1431f8d3a 0x18943608dba8ce7 0x19f6655877d14d6 0x3c60dd80f10255)) (q (w 0x4ae20f87c70411 0xb8a33fc4190601 0x33cc2f1404d809a 0x178e741874e85c7) (w 0x26cc6f184350b59 0x260c01f89c105d2 0x26941b186310c56 0x231c7d887370e66))))) (q (q (q (q (w 0x18222d6c017000e 0x2dd41a180df1c1e 0x260c67c83a907ce 0x19dc21d89c11b66) (w 0x16b43b789c51392 0x37e0878017000e 0x271400b83d1000d 0x2c2465f89c10c62)) (q (w 0x108a06fc0df12b2 0x33e42fa43d18d46 0x37c4b788c71306 0x25bc4fd8eaa87cf) (w 0x34244e189c901be 0x25bc5ce89c48b5b 0x1c4a304c9c901be 0x4a348c6230d6e))) (q (q (w 0xcec0d086bb155a 0x9a451d8691044a 0x2fdc1c6838f04c6 0x256234cc2f90ede) (w 0xfd44038c6509c2 0x4c27a87170596 0xee41ec83d70d76 0x269471286670d32)) (q (w 0x231c744834f0752 0x25bc0f485ad1392 0xf9c304876f01be 0x192304c0071392) (w 0xa4c79683b702e2 0x12e459143b785f2 0xd944ac84e1111a 0x31dc03282251d5a)))) (q (q (q (w 0x7a4463815902e2 0x1a043418e89134a 0x18241f383b70d22 0x27143b78e250cce) (w 0x16b406f896f173a 0x36e234cc9c9000e 0x104c20480bd0d7a 0x1a6403782631aba)) (q (w 0x30842d683b70d22 0x1dbc1f382f90c12 0x2e744e28e250cce 0x272400380df12de) (w 0x13d46f781c4876f 0xf641eb86bb0026 0x1dbc7128667076e 0x18241f38b9d138a))) (q (q (w 0x37c4b789c90b5a 0xd3c2f241c5800e 0x272463081e905d6 0x1c06f896f118e) (w 0x5c06fc1c5068e 0x1afc0388ec2838b 0x13bc23d43b78c4a 0xa4412543e78856)) (q (w 0x222409742498492 0x11dc21382490422 0x1241b083e700de 0x17ec20d8e38825f) (w 0xea41898d490192 0xf9e0f48a888523 0x17f2277c35b0fc1 0xcda2d6c72f146a)))))) (q (q (w 0x148a304c3611112 0xd5c1f346918e4a 0x2e0058d1e86af 0x108a1f3c1710179) (w 0x1a5434746998fae 0x27644ef89d10bba 0x5bc3ad468f93ca 0x1abe1ed8be88d37)) (w 0x3d2a35ec399068d 0x53c48881cd0816 0x179c275857d0a1a 0xd83)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8053252101),(2,27985420347),(3,17047691390),(5,252559716987521837669936152580),(6,76775940216086230847529086),(7,169328549060628),(8,8539208914063286560316828273639428),(9,13825851550),(10,4686035992508094423044),(11,2089209),(12,981874339568910491),(13,981891931754954907),(15,136905305038960),(16,1071985919434211494),(17,145140366901257),(21,140203236450487),(22,1720444882751512638),(23,1400997),(24,14094924830806597451855),(25,1121528263040630937),(26,15495837047796296769540),(27,1071985915339841611),(28,1040453574143320233),(29,8043748805519258910875),(30,1085478024403820697),(31,136905305546952),(32,2089179),(33,15495837047796296826884),(34,14943574136288721600516),(35,1513254010252525640),(37,11275534473),(38,4868370110340477810546694444859544),(39,7933018795983542599832),(40,628946083992634233685564973180),(41,981902375034781791),(42,8670884048183659585691),(46,1842014031989407748),(47,15906611389),(48,129758010237125),(49,9187559539621787312240),(50,1058448729051619482),(51,9408924972110828609702),(55,13691617436),(56,77380661380308376802107567),(57,1040456322922045591),(58,1058472919515340958),(59,140753192853613),(60,1053912140182659181),(61,1062978719374139579),(62,13503521126143666995231),(63,222656339492894),(64,126457461932231),(65,990912328638914714),(66,17114734779),(67,873801142919995547),(68,1067474072060133531),(69,139651869827254),(73,9372026979811073523836),(74,128107534672020),(75,71939757254721205347827882),(76,968374536541331609),(77,968389382498607257),(78,120959769436339),(79,13209012799739687567430),(80,1747458785141817348),(81,16107577515),(82,210015244476447),(83,13020446739),(88,4888650045274046785122026651254952),(89,581901641235950890175106957470),(90,7261417106009994342780755981352964),(91,1035946125218578584),(92,106663500800149),(93,4686017992405652463672),(94,119857237680279),(95,1017931175744962711),(96,4685914397519326462002),(97,106663500767381),(98,8634112161074939969691),(99,63475763668198435427893396),(104,1243008891927830546),(105,106663500783765),(106,106663500816533),(108,15168397490),(110,215425143324316055107249823748),(111,139654688620634),(112,8671010164369006289062),(113,1116994974384062515),(114,14160961622),(117,421968579764885573702909716409178833223698),(118,572025879535648827),(119,17181958359),(120,7158066371160383324296),(121,9187559541269309923439),(122,8560329699925943459993),(126,139650460008499),(127,968380583385489559),(128,968380584794800279),(130,8523364146486831243416),(131,15704498285),(132,8781690634857973473449),(133,8671010164369006280891),(134,195721459228708),(137,93699647046336012115451942),(138,11216124833512066236456),(139,544992184458739750),(141,633898146676459639962121027752),(142,74960559008592153927794850),(143,945863686303719575),(144,8486493184035338526873),(145,72846562137745039782396073),(146,14765555891),(148,614087779583185000446676451410),(149,23576045938032805247467550),(150,7379521876186828554388),(151,70125335395019149645414553),(152,1035920281795797105),(153,1860056472676393039),(161,1121528256127492169),(162,72846303901342956650905769),(163,13020618931),(164,855786745484214421),(166,873801142920011931),(167,14698373279),(169,986394983572717723),(170,1117021365884354628),(171,1728674),(173,4612100382582213328932),(175,1085496718383702055),(177,1441185969377509405),(183,136905305702511),(188,77380144776887175350861976),(191,1058467421688979645),(192,8117414157133615939737),(194,11437233557518980227103),(195,1630372891680661578),(196,210015244001311),(197,1121523315976626377),(198,1153061708514549943),(200,1148554810352296158),(203,130870905869634289627512854),(204,1148518522038804630),(205,824256599485063327),(218,1297054836638056472),(220,1080992561953177711),(223,88521290514584),(226,16711893082),(227,1720477324451766382),(229,1387141674337361955),(230,124258908389563),(232,14353287334229856444462),(234,69822882502625414641688712),(236,1697925783156621341),(238,1878137942335004731),(240,1080966176425631868),(243,1333096279047479334),(247,71335294344902343807885467),(248,968382784623526040),(249,1058466873409495223),(250,11544101029),(253,1612349146650714147),(254,53171411936819234062960055222343532568),(255,69825900961833),(260,10846928735012546469922),(261,10847144907794660253730),(262,10847144912193109418018),(263,1441218405373272112),(270,1035927981128671334),(273,120959433679001),(274,1035923583082487970),(275,13355929156956256428111),(276,118211594346655),(277,1085498917742534847),(279,7896026211047369834582),(280,4686036005156035461182),(281,1035927981128646724),(282,71335294322393141763981475),(284,208915598516284),(285,1144046262183493743),(287,75264192600716639987114153),(288,136905037144248),(289,131957100716251),(290,118790096345330748506652676),(292,8560118007651766681736),(294,122608902586519),(300,4686036006805437243447),(301,628946083992472056265190506590),(302,544968544019169300),(303,7527145383217088184475),(304,574474001110883039772300050585),(307,140754603065527),(310,126037896212163589038473275),(314,1080990368768450646),(315,1144036915530088623),(316,1085496718383702182),(317,11807303349947962114093),(318,102266796212287),(319,15495837047792337354756),(321,1044962121304572087),(322,1441211808303480877),(323,9482698438156876439753),(324,1153054010657808556),(325,1071985919098699949),(326,927846539149631646),(327,20670013481),(328,14021128946819782869028),(331,631420149132809441467375648930),(334,124808999796884),(335,6715371516295272693819),(336,7600905337914900496554),(337,1914091971288031279),(340,855785096552456355),(343,5152306513329557561975853075021994),(344,1612345298024710191),(345,210015244501039),(346,1396220891603853350),(347,38387564232371127284531248),(348,7379517376983502389320),(349,11806488233050024173593),(353,38388006954229446338076732),(354,8707921672962785632439),(356,15704490083),(358,9372022472365571752094),(361,71335294344911141041881258),(363,11216124826914795126824),(364,139650460467263),(365,981889733067243675),(368,97318457409704),(369,4361238037989615738900987257438212),(370,12618253041643951898694),(379,6369374840931900075437192479227932),(381,1747438439814627332),(382,1040442027123564713),(384,13020651699),(385,136355146301549),(386,15385147569556842930258),(396,1022646675111050293410137563159),(397,27918278712),(399,38387564223370525368049705),(401,1769956437951479812),(402,1720444884227907663),(403,1414232545897725978),(404,1783467236833591300),(405,1062978720179380407),(407,519993456228230582797042139284),(408,140754603065531),(409,70126220951325229083672742),(417,1724912746170343449),(419,16711630906),(420,1121528261094211711),(422,4685936915517463314482),(426,1400734939745804329),(427,66523809259540),(428,11544051860),(429,1823999633479925764),(431,1805985234970443780),(437,8781713157803979710637),(441,1441211807900737568),(444,68726389317673),(445,220457316237342),(446,8781690621113876734121),(449,224855362748446),(462,4203860631213348552322733386106325688694276100),(465,8043744286521703522367),(469,229256563925051),(473,207264519176251),(474,66524480421908),(475,77380661380308376802107560),(479,172627285237786),(486,8670811985641483829411),(487,116007000260667),(488,14462819373070820950046),(490,169328146489385),(496,1153054009516925080),(497,229254751731767),(498,628946083992634233680665911391),(499,119859452272791),(500,1040435979809480854),(501,1153061706232447158),(503,14094294374692823228526),(508,213860246470686),(515,8892402627246200119465),(516,8707921668563799457955),(521,348489191548211871577242687200860810068124),(523,93096475633831227731443762),(524,909835989534924979),(527,217708537167902),(528,69823399110542519071817881),(529,215509513912350),(530,6491123774565774360724352868352029),(534,112163609419970),(536,70730278001244872233148578),(537,8707921675710759395486),(541,69827377897575),(544,14430101705),(547,563016480049291320),(550,945866435753902232),(551,963883583378350274),(552,120960373579971),(553,574473699359187614264108327065),(555,27985068067),(557,4612231004014105788445),(558,14698569890),(559,25502392365),(560,732884986698327732906499579940),(561,14765555733),(562,14764515349),(563,1711436583045472316),(565,14967038126),(566,1751936541212688388),(567,8781713157805389242538),(568,229264885522491),(569,1787965338231652356),(570,225330175238654026754770034692),(571,1044948926493917320),(572,14094753694017871347743),(579,1878129152416587874),(580,127007687401635),(584,756672915240222818),(585,932356736383549611),(589,128656686538949),(591,2576101250941131395784070798860322),(593,1085496718383702214),(594,3137657),(596,3431499759613685104644),(600,628946084140271246017618624678),(602,71939757254718455763452074),(603,1769950939722170372),(604,3431499763460834820100),(605,614054530138126393590352691218),(606,216060678782980),(610,13578415989046484197455),(611,1657386792527847503),(612,210015244394575),(613,1396215948364988438),(614,255041944849009797557095907332),(616,1053963273781854356),(617,1751961284318208030),(618,227055728476219),(619,1765463285496799278),(620,631424381664576278618386407544),(624,15532721500151454310404),(626,14463967798669093511201),(629,1794244),(630,31133455786242757116747817),(631,1373639670742876164),(632,1787979085415464964),(633,4612100383681993441312),(635,66495384677313631660351524),(638,57491017589530227767376192838092308498),(648,1148547663124029642),(650,1751970081485447198),(651,14430134434),(652,213861655527428),(653,225328059175747842285173432324),(656,945824577541351404649922805790),(659,6287846589754574855837353913933828),(663,76775645018632108603596895),(665,1387177412827471901),(666,71032730672951778725888163),(668,122609707712663),(669,3505286745255513014302),(673,34155032438489284604035076),(679,8560329699376321863843),(682,131952670662715),(683,38388006922698749441925124),(684,20771418766623103065175181218470658098),(689,4686035998557220560900),(690,16712081639),(691,1058449279075770522),(694,1396182409099534358),(696,1878125847572742251),(705,9408920470160737034395),(706,13208440770560141156425),(712,4686035977114931609604),(715,307042983687591149205452980228),(718,963883583579685063),(722,51509674140279809521464314950674956292),(726,544994933103591460),(728,229256563875844),(729,572025875843940356),(730,1153061708514386127),(731,255037713608641146354984435716),(735,762594036225589366393525125124),(736,14094147732),(737,999920077515251863),(738,1153061708312830135),(742,1035945572240924774),(751,1612349146651091011),(752,762594035856627467720623063044),(753,572017632728301606),(754,38388006738036870263111684),(761,4686035978764199182340),(762,4686035978764199206916),(768,470966416113736319603704212603372017197074),(771,567654465922341199449848743887566182514692),(772,58639654561374146215035033),(775,75264118755186947553419284),(776,963840145017462804),(778,22972025741072761161400324),(782,23576488659887275137712132),(784,8117553791814291906722),(795,14698127513),(796,405366852450582597),(801,208922913775708),(804,3431499763461975801860),(805,7343049350197241128486661276581930),(810,3431499763461975744516),(811,72241988714110318246510746),(812,8671010170416118972586),(813,1040456323258007703),(822,631414104503711368321770504344),(825,89469365989450234165428260),(826,1148547112495407279),(829,1603450799718334509),(830,1085494518957662409),(831,909835989534859443),(835,136353804779672),(837,16108069098),(838,71939757254703061325463722),(839,74962256307231154112004138),(840,15235514516),(844,164382223220766),(845,1121528264315437180),(848,563012082740985903),(851,1121528264315855017),(853,13208350698567593484326),(855,9408911463508352622755),(861,132507192090782),(862,16711630909),(864,1058473471284830395),(865,132507192058014),(871,140203773485214),(876,128657558937772),(878,70126220951342273326072006),(882,37782916783066031587999818),(885,1657386792527724585),(888,7010586999661312336025),(889,17114587310),(890,86321931665544),(892,13208949749337790668870),(897,8560329705974398599363),(898,127558852731075),(899,1080981568514629744),(900,572015983461122086),(901,38387342839901100647579680),(903,1044962121103253699),(909,77380144848956864352059560),(913,237501088940082),(931,208915598639149),(933,1297054836503805975),(937,1720444884026638391),(939,69292297416595456813086117321003950130),(941,1080992564704673902),(954,27985420380),(958,127008492937417),(961,14130485214428430483478),(962,4685936919366223913033),(963,3481897),(964,3547457),(967,3252489),(976,195720653922345),(977,231453774987314),(978,235302065684530),(979,1612415118758232134),(980,3514715),(981,2367765),(982,3252501),(986,3186971),(987,3219739),(990,3547451),(995,3252519),(997,1603418372716699653),(1000,563016480049291319),(1002,3186987),(1003,3219755),(1005,3383643),(1010,1144050657008746559),(1011,3449141),(1014,3547445),(1017,3449143),(1020,3383611),(1021,3416379),(1023,3416411),(1024,9445881501855595847854),(1029,229254751731762),(1030,3219787),(1032,28253503523),(1033,139650191556671),(1034,486442641329258546),(1035,59380205051945),(1036,3219805),(1040,1612349146651091017),(1042,3449175),(1043,14056842373115293614106),(1045,68727597793336),(1046,83571206201431),(1047,14094393464882962882622),(1055,66527702040617),(1056,3449189),(1057,3481957),(1062,210015244632123),(1064,3080313),(1065,3416427),(1067,3481963),(1069,6862945468334656176184),(1071,25703719020),(1074,3481969),(1076,14899929286),(1078,71939794188738999694713002),(1086,114859537981652103437107245),(1093,136904701452472),(1098,136905372393625),(1105,16712081577),(1108,210022761488511),(1109,563016481123041336),(1110,8855509141299683492042),(1116,140754603065551),(1118,119860593516741),(1120,1720444884026613847),(1122,999917328266616994),(1124,74960263567918360152178708),(1128,4612172440176251256852),(1130,9445818463005819003055),(1132,995399983804268701),(1134,136905304703000),(1136,9445881501855730032792),(1137,132507057873052),(1138,1080994768224821443),(1143,14094467229),(1145,1058448727709327517),(1149,77380661380294631497326750),(1151,1071984270166769859),(1152,581896805975502385715441229960),(1154,963872587053187123),(1156,15772180658),(1160,1058466873409683663),(1164,195720318378052),(1170,1396163717401862169),(1172,1720571878760570927),(1174,14094393462680986837086),(1176,25301065841),(1178,14094924879186719760487),(1182,1387141674337493012),(1184,195720317820963),(1186,1396146674501730326),(1188,120960373563587),(1190,792373507637275007030577659936),(1199,117656066269209),(1269,1117010368755318838),(1270,68727597834296),(1272,968389381894627481),(1274,23892639749),(1275,1071986469458452675),(1276,544989436484976690),(1278,1387177408465395732),(1282,1040453574143393993),(1283,25502392428),(1284,25502392433),(1285,8855473083361713447036),(1287,3383607),(1288,3088695),(1290,8389599345),(1292,13154746516),(1293,1062978719374139562),(1294,130306893562061),(1295,1414199006430838810),(1297,129208120131762),(1298,8781695141208057520291),(1299,93695551328666912121307177),(1301,8670969634721742938274),(1302,1148548761293119647),(1303,3481959),(1304,68725651202068),(1305,6369414459848860486064506487029797),(1310,10805797016),(1312,8855405533762396479591),(1314,76775939671081947264417852),(1315,68726859587658),(1317,1630365194897940522),(1318,1071985917487964323),(1322,14899929238),(1324,195720318345252),(1328,16712081640),(1332,122608030015637),(1333,127008023060630),(1336,14832074842),(1337,1396148323836420118),(1338,195719982514212),(1339,1085496718316355740),(1340,13208364209366475857993),(1341,544997684701659177),(1342,544996034964029478),(1343,3383679),(1344,207266465431614),(1345,4686017992406457630776),(1347,118211593429015),(1349,14899962010),(1352,17114521750),(1353,1153054010657808544),(1354,118211593625623),(1360,3416445),(1361,3121529),(1363,169883070218334),(1364,117657945735289),(1365,4464607518428148195369),(1369,209469783924830),(1372,11806425148020893351983),(1373,1603350194404778020),(1374,14094456518573059702887),(1375,210015244378174),(1376,8191322758109472342169),(1378,3383639),(1379,72846340961481333786484887),(1380,208915598811195),(1383,572023679438274616),(1384,999920077515235481),(1385,3449209),(1386,140201558532283),(1387,210015244501047),(1390,140754200436937),(1391,3416421),(1393,572023680512278584),(1394,1387175208099717139),(1395,3416373),(1397,8670938104025383977143),(1398,1873531533873578016),(1399,113262516822174),(1401,140202162479287),(1402,14093884491596093415511),(1403,1441220604396503072),(1405,70730351792736861527957666),(1406,1148521271623344282),(1407,8781695141208057634985),(1408,1612358493171146790),(1409,196819494158374),(1410,196819964190790),(1411,1612358493171146822),(1412,136904701190297),(1413,8781713157805590405283),(1414,1144046262184230998),(1415,1720444883556876367),(1416,77380144830941916288123055),(1418,130307833176236),(1419,175925820317728),(1420,1720477324451766366),(1422,195719647174733),(1424,25233924137),(1425,25502392412),(1426,1085496718316200105),(1427,3407993),(1428,8781690634857973596329),(1429,169332911333412),(1430,170430141227039),(1431,1387141124581466137),(1433,170428463505430),(1435,229256563843149),(1436,1603413424443719748),(1437,208915598762044),(1439,170428262178838),(1440,1396163717200535577),(1442,1603340847549096009),(1443,1612358492768493606),(1444,15839600859),(1447,486442641329111076),(1449,23891632173),(1450,210015244443679),(1452,9187302805307043135638),(1453,1720444884228071518),(1454,170432825581606),(1455,1657386792662171689),(1456,68312352435422232300568732),(1458,1657393389933281360),(1459,1387141674337378324),(1460,227055728476210),(1462,172627486793754),(1463,1612349146650828835),(1466,572025879400996886),(1468,89620667891861),(1469,3449191),(1470,3137895),(1472,66499000698574775524999317),(1475,124258908332215),(1476,1121523315238314120),(1477,1148520721666203814),(1479,1058467972921122988),(1481,1153061708111864030),(1482,169328817659940),(1483,195720318345257),(1484,15385530367275342118948),(1485,169333179736100),(1486,8389533737),(1487,113812272791734),(1488,1080990367828926536),(1489,9150409311109021220904),(1491,136904164745400),(1494,563016480049299512),(1495,563016481123303480),(1497,4686036005156035477596),(1498,563009331009085466),(1502,8486484176281428344927),(1504,9150512907099087233144),(1505,563016481458847800),(1507,571990141716267044),(1509,120960373465245),(1510,3984960623671989649449),(1511,15705358435),(1512,121510129410196),(1513,14765711508),(1514,12483739699),(1515,140754603065559),(1516,8892402629447102578844),(1517,77380661380308926557708457),(1518,1153061708514156719),(1520,1396148323836420134),(1524,1071985916682657955),(1526,8523251547150365376681),(1530,13208440770560141221967),(1531,1058450378654703779),(1532,1720444883825385566),(1533,140202632265839),(1534,4686036004055584063548),(1535,855787295844130979),(1538,14765162565),(1542,8781713157805590569165),(1543,8892402629444485013660),(1546,117658147291287),(1548,8892375589155761365145),(1549,1062978718837366954),(1552,1679549),(1553,8523251548799699968169),(1554,139653681234029),(1555,210015244501051),(1557,8338932739496235008195),(1558,8892402627248079315142),(1563,136904701313193),(1565,136902688039081),(1567,886435798184887008475155849256),(1569,1044957722989633672),(1570,1148547113099706558),(1571,1855551773201891388),(1572,29621708125842119395303462),(1575,136901614297225),(1577,229255087276082),(1578,242662544862056434120058617881),(1579,69825297047574),(1581,1603340298128564265),(1582,15168061602),(1584,981886981871714367),(1586,140754199961753),(1587,1022421581367271574),(1588,1153061706769293465),(1589,1148547113099509926),(1590,1062978718233223331),(1592,15906562237),(1593,7932955736791659724953),(1595,1058450378587398298),(1598,999917328870596761),(1599,122060220588185),(1601,569483248557709473859642834972),(1603,76775607935975732257636522),(1607,1387175209643384873),(1608,1153042464845824152),(1609,128657827389637),(1610,195720318058537),(1612,8120655913),(1613,8855509141299683459269),(1614,855786745484230805),(1615,136355146301539),(1617,9187518998432873783449),(1618,8523251547150365376687),(1619,102266795696182),(1620,1030031100196445177233518551090),(1623,1342130966160039973),(1625,66524480495657),(1626,120960977592474),(1628,9150639029325103300719),(1629,34154442070625181493436452),(1630,8855491115352408834134),(1631,136904768299161),(1633,2580789),(1636,129207314743448),(1639,125736218285698874174005298),(1642,10403119253),(1644,563009331210444842),(1647,1400676113860452393),(1649,129206710657187),(1651,1612413472376471655),(1652,1121523865262678185),(1653,128106796474565),(1660,981884782848458815),(1662,14765711556),(1663,981902378725433398),(1664,13624737989),(1665,120960373579976),(1667,1040453573203165270),(1669,1720444884228071486),(1672,572019282264440900),(1674,1747441190875791432),(1675,117661368910023),(1676,1794196),(1687,14094276342698436444246),(1688,1387168615258095672),(1689,963870386016559158),(1690,1720444883556851791),(1691,23891640325),(1694,1387141674337247251),(1695,11437233557518980341782),(1697,1085494518957334697),(1698,1441220604396503088),(1699,8523224525002509721750),(1700,1387163115082678308),(1702,1896074820777869348),(1704,8855473075662179123308),(1706,15533194430345103900774),(1710,855786745484386458),(1711,8523413693780588830883),(1712,1711489362825150524),(1713,563009331076202532),(1714,563012082405621810),(1716,1153042464845832345),(1718,29621708112329671178600470),(1720,1441184869865873447),(1721,1153058409979232408),(1722,209463542431794),(1723,1715930288813129778),(1724,38386752472029849033523238),(1727,1603350193397932105),(1728,10920981429183024775204),(1729,140754199847065),(1731,1085495067035598984),(1732,11437553313642615029798),(1733,29621708116834920140521492),(1734,115463853326510728799469615),(1735,169328549183533),(1737,14462490573459618586658),(1738,14093884491595019575358),(1739,229263408775218),(1741,68311909709049317496742046),(1743,8671014676765800259753),(1747,7018411948854286449054533474811925),(1749,1711563579859771433),(1752,9482747978302466097320),(1753,136904701305001),(1754,9408897926320587399322),(1755,1144045709810909342),(1758,140754603040951),(1759,210015244632111),(1761,131954214576300),(1763,115460264927385),(1764,195717969240100),(1766,1720444883825385534),(1767,8191322743263917785246),(1770,208915598630941),(1773,64684541936387270565503131),(1774,169328549142548),(1775,8892402627248079167657),(1776,14093884491596361850967),(1779,1062978720179380399),(1780,1153054010657964233),(1781,1896052830545313828),(1784,71032767543893887709749302),(1787,12215058489),(1788,1121524965579645097),(1789,72846488553457668425375913),(1791,1153058409979240617),(1793,8781713157805590503619),(1794,13135468926553584599060),(1795,130307363242181),(1796,124808261599429),(1797,1022438075786690760),(1799,210015244656687),(1801,9408879925118163730598),(1802,13135162736758263480423),(1803,1035952722691031239),(1804,8892375605648435757214),(1806,208915598770235),(1809,1153061708111470767),(1810,8389492777),(1811,129207314702514),(1812,136904902926505),(1813,11437526295343385591830),(1814,136904768413849),(1815,228706942173243),(1816,7010587002960048496790),(1817,118211594526868),(1818,842274297670394025),(1821,8523301090044801261718),(1823,1080963974650716214),(1825,12215189561),(1829,77380661380295731948413097),(1832,1071985919098437707),(1833,14094370921041806483550),(1835,97318457401512),(1843,1148548761762881719),(1845,25233924151),(1847,88521290481813),(1849,136902687924377),(1850,1148544913472209071),(1851,842270998262964375),(1852,9187550532427431878822),(1854,1035930177400258623),(1858,1810604),(1860,16712081609),(1862,633902376736029476273035395222),(1865,169328817414163),(1866,7932955736241568293017),(1868,66527030820923),(1869,14832853164),(1871,14094456506474539180094),(1875,563010433741979690),(1876,1148549312122437783),(1882,72543740522151658934304928),(1884,70729171052474814881349786),(1885,77077876509566760127430710),(1887,8523364145386782736542),(1894,131406606360739),(1898,8781690634858913095846),(1899,75263565298804501731590297),(1902,15906349212),(1905,141302211166404),(1910,7010587004609114611861),(1912,14020642520683947442296),(1920,968387181864665239),(1925,1144050660901961848),(1926,1711499815500619836),(1928,16108069021),(1929,1144046262183968822),(1932,1062978719843868847),(1933,8855473066866287550488),(1934,14094393464882962882654),(1935,16108044397),(1939,16644489273),(1945,117661167190140),(1946,117661166960761),(1949,999920077448487072),(1951,1053968765165731951),(1952,13355938164705535516714),(1955,8892402629445491703964),(1956,1044962122311262411),(1957,8560329705973794521246),(1959,628946084140271246017618886854),(1961,1040453574143393999),(1962,8855256902880065314898),(1965,1144046259231064188),(1968,8560329705973794463902),(1969,4464575970687882510377),(1971,1040445327000658083),(1972,11437945196085938978878),(1974,9372026982010096779388),(1976,8892402629447102455981),(1977,8707921672961711890605),(1979,136904768741597),(1981,9408879933363896836265),(1983,102263105224767),(1986,1044962122311000235),(1987,15385025962469889556503),(1991,11806335074928565813277),(1998,231451358846998),(2000,1387235141550932070),(2001,1035945575462150246),(2003,113811936993429),(2005,1148544913472184495),(2007,8671010170415783207082),(2009,208915598811243),(2011,1144046258962169919),(2013,11275304997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2314786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b434980a116bd 0x39c3f9875710ca 0x225c44d81f90bb2 0x35e40608c571132) (w 0x37c0298e9f0a02 0x24c5e383a70d82 0x1b8416a885b1eda 0x204c4f4897911b6)) (q (w 0x26341748fbb002e 0xd5451341f98a56 0x7e43b789e086ab 0x7e639c8733067a) (w 0x7321aac2e906a9 0xa3c2e9899f0e06 0x274c6548ae71732 0x7e44de850b06aa))) (q (q (w 0x204c19e8fbb05d2 0x25e400b89e90e72 0x2ac2ae41f9931a 0x18428c80df00a6) (w 0x183433380a101c2 0x15cc20d88e5192a 0x1c7406485230a4a 0x2b9c3ff8b99061e)) (q (w 0x5c4f488db15be 0x7f2029c62313c2 0x61407089bd1b2a 0x225c6c083fb03ee) (w 0x14c3e687f1100a 0x179c5e381cd074e 0x204c7b682d503c2 0x3eec00b89e9021e)))) (q (q (q (w 0xd040fc862313c2 0x14e4c682e912f2 0x321c5fb808b0969 0x7845e3826b072e) (w 0x143c7aa89db05aa 0x13fc394850d02ae 0x3eec4f080530e4a 0x27a44c689790c46)) (q (w 0x26ba029c1f9002e 0x24c5ae862f19be 0x274c100801713d2 0x7e4049c979131a) (w 0x9ac5b0405380a6 0x3c4476e8c5d01b2 0x1a6c17c832b0bce 0x36600b89e90692))) (q (q (w 0x3860298e2d0c46 0x278457a80111131 0x27a446d84550c5e 0x25e44de8db1002e) (w 0x4600b80df13a6 0x138c19b81ab15dd 0x31f44f880fb18e6 0xd9471680110a16)) (q (w 0x3eec070805318ca 0x5c3b78f5a8023 0x7f644a8052830b 0x8ec6a886670481) (w 0x61417c801103fa 0x14c1b28c6501c2 0x381c3954011802e 0x14e286824109d6))))) (q (q (q (q (w 0x208427584871091 0x27a401989bd00a2 0x18c411d8e73135e 0x274c2ea8017197e) (w 0x257a008c0111612 0xce4b18455007e 0x22643a940518022 0x2a2c7b4858b0fe6)) (q (w 0x3354409898d19d2 0x5c4f48c3b0c6a 0x8ca070cd190022 0x106c2be8f5b03e6) (w 0x1445d080e109d6 0x1d6c00b823b13d2 0x1445d0823b01c2 0x3cca028c01713d2))) (q (q (w 0x2c12070c011007e 0x2dec27f8b33150e 0x225c40589bd0fe6 0x2af417480c11132) (w 0x38461d898d1026 0x274c2ea823b13d2 0x38600b805101be 0x616023805d103d)) (q (w 0x1ba478f84e91201 0x1d3444d886516be 0x8ec21788690b16 0x278416a8a0b0096) (w 0x2e8400880e112f2 0x7f6285801713d2 0x1ba41fc86791a29 0x218c69a80a516be)))) (q (q (q (w 0x8ec5178b7b1136 0x274c0ff89e105aa 0x6c40cb423393d2 0x20741fc846d0272) (w 0x227425380dd008e 0xadc18f8bf50bbe 0x7f44de83e515ea 0x236c1198b0503f6)) (q (w 0x175411d801112c6 0x7fc4f082d501be 0x5c4f489d300a2 0x4401980e112f2) (w 0x105c36086bc8067 0x3a7c538850d0d4e 0x1fcc5738899005a 0x204c17489250fe2))) (q (q (w 0x27a43158db3131a 0xcc0088963002e 0x15244d74047937a 0x444b181f90c52) (w 0x36402389bd0066 0x1f0a023c0470066 0x2e2401f405186f6 0x11c01980110096)) (q (w 0x30c2dd869081b3 0x4143be818b14d6 0x36cc3998705007e 0xcc02380d90c56) (w 0x11e2b280338022 0x1fb41478b87133d 0xf8453a8e09108a 0x274c28580b70836)))))) (q (q (q (q (q (w 0x11c56e8fbb0022 0xcc3b78dff12f2 0x1dbc56e89af12be 0x46019801112c6) (w 0xcc023809314c1 0xcc53086310022 0xce02881b48023 0x108a023c2110799)) (q (w 0x1852028c0a50566 0x24e242847f04a2 0x162c06d87830ea9 0x5c003853d0a82) (w 0x5043db84228187 0x2ac0ae813e81b3 0x9ac16d839281bb 0xf1c66740df97ee))) (q (q (w 0x2e744b640e185d2 0xd1c2aa8006820b 0x5063b78d728273 0x65e32f8e570e2d) (w 0x385a0fcc06d0e35 0x1c942a0853f0b42 0x3d847c2839083fb 0x90605483208467)) (q (w 0x2d2128cf490b39 0x37241858031014a 0x21043f38b7b14fe 0xd3c2ea888d110e) (w 0x29469a83f8851f 0xc7e1e385f2856f 0x155c06484ff0a45 0x22ca190c3c70b66)))) (q (q (q (w 0xc8401388d31976 0xd061d482e9078e 0xd260d883cb0e15 0xd567898c3b007d) (w 0x273c4608259161a 0x281c4438a7f01e6 0x273400b8007020e 0x35544518e29038a)) (q (w 0x3ce0838a07111a 0x2e5c4b98935187d 0x3a2421d8e1484b3 0x22345bd884104b2) (w 0x41c503888714fe 0x3ce0798017000e 0x3c741e383550a5d 0x38a400b8007105e))) (q (q (w 0x221c53f80f31146 0x155a079c107140e 0x14bc2808c570002 0xf1c13a872d038a) (w 0x10ec00f4001800e 0x5c00380011992 0x7cc5c04259807e 0x15f42758d190a1a)) (q (w 0x24b4238889686ab 0x1a74673437b868e 0x199c46e8b59058a 0x14dc3a0854901b6) (w 0x225c4128b7b1542 0x71428084351132 0x2bd40a143cd85f2 0x714297837b079a))))) (q (q (q (q (w 0x9d412c8f1306aa 0x3cc1d48ba1007e 0x9664518017000e 0x5427f82e31619) (w 0x1a742ea88d30ac6 0xba41e383430e9e 0x39cc7898f1b1bee 0xea445182591876)) (q (w 0x1dd200ac017000e 0xf1c1a08ca90ae6 0x142c7898e4305d2 0x2f4c04a8f7684b3) (w 0x3b5c575806519aa 0x8a446289090026 0x1104671825905f2 0x15541a3803f0a16))) (q (q (w 0x2c8a04ac017000e 0x1a442808573104e 0x4d40a980b9038a 0x2c8c5598d5c826b) (w 0x11ba12cc5731d0a 0x4c16682630cce 0xee41ec806f17fa 0x7cc06a8c9d0856)) (q (w 0x19412c85230a3e 0x1c1d4858b026a 0x338c17c8909002e 0x6fc79d42cd970e) (w 0x35464e83d90026 0x14bc12c852301a6 0x6fe17c8a8b00ca 0x9d40a9852f0269)))) (q (q (q (w 0x152478d4135800e 0x9665d0863b1c5a 0x2e1c09a8275037e 0x25417c890919c6) (w 0x542aa834701e6 0x96209ac017000e 0x25413a8135059a 0x1c00a8555068e)) (q (w 0x2d8209ac0f3002e 0xb141358f111dba 0x4d4392850d02ae 0x1c00a8555068e) (w 0x209ac0f3002e 0x3c4c72183410afa 0x1c0798095026a 0x238a000c015002e))) (q (q (w 0x1dbc3998b490c6e 0xc84012860e812b 0x11b209ac017000e 0x210440882ef1b92) (w 0xadc1e588990bca 0x2c8c2bb82fb07f2 0x16343c28681051e 0xde471281ff03d2)) (q (w 0x25fc4c08cff0baa 0x6fe1d48967116e 0x4d42b9834d045d 0x1c0df82e9078e) (w 0xcf400a8e89002e 0x2540e2876f0e6e 0x4d607980010282 0x1f2c4b381e9051d))))))) (q (q (q (q (q (q (w 0x2234550884101c2 0x3861d48b230572 0x142c07085730241 0x50404a81c5026a) (w 0x1ccc0798017000e 0x4744876f0e6e 0x11c47174095802a 0x2e1c43483470b16)) (q (w 0x2dc1f08e0919d6 0x3a2400b80070a16 0x1dbc04a8c650e66 0x7a42f240e18002) (w 0x225c016896d1186 0x7141e0847105d6 0xa4c35d84128243 0x33541ca839307b2))) (q (q (w 0x382447182630a4a 0x5e42c385891d0a 0xd543b78c65170e 0x172209ac2f91212) (w 0x1c0404b858911e6 0xb1413588e30dda 0x242409a872502ae 0x384090834705f2)) (q (w 0x1cdc19e809506aa 0x43b78e890e66 0x3cc00b8007002a 0x4d439282c48003) (w 0x4c471289cf0cce 0x400b800712e2 0x12da00ac0f306aa 0x13f40288537080a)))) (q (q (q (w 0xcd405386a301b6 0xee41e48e530e9a 0x20944088a7f0fb6 0x22344438bfd0a02) (w 0x19dc50483e504ea 0x228c1b189cf007e 0xdc417c8909002a 0x232c1d48017000e)) (q (w 0x3cc1aa81c50002 0x2563f3827e802b 0x37fc39b8fa1067a 0xb44da803f0ede) (w 0xd1c73e8471112e 0x1c1aa81c5002a 0x446580f3002e 0x4c474489ce802b))) (q (q (w 0x5c00380151876 0x29545de40158002 0x2dd412d80db0b16 0x273c06486771a32) (w 0x8744c288a30b66 0x1c00088cb002a 0x30842044001802e 0x145a00ac26b17ee)) (q (w 0x400840e18132 0x17441a857a81e7 0x48607989d080bb 0x352418984650bf5) (w 0x2b7c0f485730752 0xd3c397887915ce 0x3e3a098c12113a6 0x28447154135875a))))) (q (q (q (q (w 0x5e61ae82010e5e 0x6fe2da8bdd1001 0x156c3a2824f006d 0x1ef43d4888d06ea) (w 0xde39187a50f46 0x37ac3ed86010625 0x87617682ef0fce 0x2984117cb9d1311)) (q (w 0x9664c6836712ce 0x18a117c76f045d 0x440798623173a 0x18e6c189670e66) (w 0x263212cc2590e71 0x8be4b38063045e 0x1cc41178c3701e5 0x3c4a031c06304b2))) (q (q (w 0x17da117c0171146 0x108c25b84bd083a 0x138470781e30266 0x22dc4bf803f1302) (w 0x210433b8017131e 0x1f9c749888714fe 0x25444c48a09111a 0x4ce00883a900c6)) (q (w 0xfbc0e386c11bf1 0x14b43d141c78c56 0x1f9c74988b7097a 0x2f544c083a9111a) (w 0x84c0ab81cd1632 0x1a4c30c843f1cf2 0x22443c482bb0266 0x18c4a88c37067a)))) (q (q (q (w 0x263c0e3816f1be2 0x28244438a7f002e 0x8bc2b289890c56 0x383c19284230022) (w 0xaec4438a7f1302 0x262450488910f12 0x254461b833d0aca 0x4400b898f00c6)) (q (w 0x16ec32d41c7845e 0x142c0c5877d14d6 0xaec09981c704b3 0xcf450488910f12) (w 0x159461b87331312 0x25440088017131e 0x4ce117862b00c6 0x18c09983691115))) (q (q (w 0x25fc0318d328267 0x1594099803f0266 0x38fc03181408267 0x263a031c133130a) (w 0x4aa031c063002e 0x4ce2ea8b030562 0x84c00980d301e1 0x71e024824704c2)) (q (w 0x148c21580d500dd 0x170a06ac1570a3e 0xea434741a98352 0xe447c2826e845f) (w 0x98617f8534848f 0x7144e383ab164d 0x21444e3428f8082 0x41c5034293838a)))))) (q (q (q (q (q (w 0x21e400289c88573 0xb5a166c995058b 0xb1439742e38fba 0xb160e289c706a6) (w 0xa4a190c0050635 0x57406c42cd859a 0x2db4156818f0156 0x1f9c3fd830d06ea)) (q (w 0xe641758807100a 0x63e1f3838c81b3 0x133425b8b2d1b25 0x175430286030386) (w 0x250410541c38bbe 0x271c4988e6a8417 0x9a437942ad838a 0x108a1a0cc450d1a))) (q (q (w 0x21fc1494343878a 0xd562a389a4869b 0xc262fc83090e81 0xd760e28353138d) (w 0xd8e2ea80310c0d 0x1f0a1b3c1570a45 0x1cbc4e3437b86be 0x195459d4393838a)) (q (w 0x270c321810d163a 0x21e45508adf118e 0x7144e3835d0e5e 0xf163408322821b) (w 0x97a1e6c5471365 0x154009848b0926 0x192202ac26904c6 0xba46c6425f9b56)))) (q (q (q (w 0x6ac273801287cb 0x14144054405858e 0x271c1ae8ae28827 0x105e349858b038a) (w 0x2b4c0e28e6b138d 0xe74397446f9132 0x27241ae866b0a8e 0x1b444e289c11386)) (q (w 0x1bcc4d986c70daa 0x231c20b89cb0b46 0xe7634981c5138e 0x272c2c58a810525) (w 0xb3220bc3b90de6 0x2b3c4e3447187ae 0x260c1a5847f838a 0xf74166447188e2))) (q (q (w 0x11bc3a842cd882e 0xb3423889ca87bb 0x7144e383b9082e 0x39ac4c142cd8b16) (w 0x308443689c2882f 0xa8428b85410e12 0x88415e821b1382 0x16841ce833b03ee)) (q (w 0x11fc67c8c6105f2 0x199c166846b0b16 0x1cbc43c8aa1140e 0x7144e389c906ba) (w 0xe5210dc5a31396 0xbe415083e787ce 0x11bc134810688df 0x31845508a070436))))) (q (q (q (q (w 0x1cbc23f887919f2 0x168423582cd0b16 0x7144e385a31396 0x1c5210dc9c906ba) (w 0xb7433387130b7a 0x27042f38c5c88e3 0x33e434e82f917d2 0x1d443a689951386)) (q (w 0x21dc53f8c2716b6 0x2714166839d0b16 0x7144e3835d0e5e 0x121e15689c888ff) (w 0x124e4c1848b938a 0x55c291890901a5 0xeac4ca44e18d5e 0x274149887909c2))) (q (q (w 0xe7471185bb1392 0x272c24986f3138a 0x25642a389a508fe 0x271c10d89b30a96) (w 0x2a8c149409d838a 0x270c4e289c91f66 0x41c70e409d813a 0x271c39788791542)) (q (w 0x27244ca835d038a 0x16a42d388fb031a 0x26521d5c09d0eda 0xeac20b447f810a) (w 0x11fa20bc1c5138e 0x105c43b8a0f17c2 0x1c44b789c10402 0x1db437984fb1c96)))) (q (q (q (w 0x7144e3834b013a 0x271c1aa83ab1306 0xeae10d89b3038a 0x271c10d83551365) (w 0xb5c09a4355838a 0x2cdc3c4845f0af2 0x2eb443c88811542 0x1b841d484178e5e)) (q (w 0x27241ae81c5138e 0x20d403f87e1013a 0x7a4148447f8706 0x2a8456f835d09c3) (w 0xacc23f887915ce 0x29fc58789b316aa 0x272c10d829310ee 0x11fe2c589c90756))) (q (q (w 0x30b44e180790ae1 0x18940e289c70946 0x1416069836e89d3 0x6942828157065d) (w 0xfa419d83351c76 0x13a4271824d0026 0x26544c182f90e1e 0x21dc53f8c2715ae)) (q (w 0x71413b82cd10f2 0x11fc4e0862509f6 0xeac4e589c906aa 0x162c1ce821b013a) (w 0x29dc03c8bfc865f 0x38ec37a88bd19f2 0x138c126847b0752 0x25644b78c190092)))))))) (q (q (q (q (q (q (q (w 0x1894197854b1642 0xd5427d847f1382 0xeac4e582771392 0xb3410d89b3013a) (w 0x2760e289c70b16 0x231c2988f9d0069 0x271c04e877d1366 0x260c67c83dd038a)) (q (w 0x13ec3b683b68437 0xa2414a871884ef 0x272c3b686bf0e22 0x27427d89c90436) (w 0xa2624389828437 0x122a10dc21b0925 0x86e4c1821b0c4a 0x27144e4835d13d9))) (q (q (w 0x2462166c1c5138e 0x1e43218b3b0952 0x7144e388c71386 0x38740e6899480f3) (w 0xd7439788791542 0x2c2197c1c5138e 0x87c0ab832f0cce 0x1e435b85e704f2)) (q (w 0x21e456f8aa108be 0x271c13b872f1396 0x13ec38781c50436 0xb344e4835d0c4a) (w 0x2a8422f807884ef 0x271c397887915be 0x51203cc35d038a 0x9dc2a5895906c2)))) (q (q (q (w 0x13ec312870f028e 0x1df44d9821b059a 0x86e04e81c5138e 0xa4213bc3a91391) (w 0x7a45738aa115be 0x1fc3f0894d04f3 0xa944e580310796 0x7640b281350eda)) (q (w 0x1a042b984b91bd2 0x9dc3a08bad0d06 0x2a845178a7f0f12 0x21e443f88771102) (w 0x270446385d50e5e 0x7144e386e10436 0x59604e89c906ba 0x3560ab894901a9))) (q (q (w 0x29f40c189410255 0x399c34986cf14f6 0x272c262828f132a 0x210c4328a2f0546) (w 0xd7433b834d0876 0x271418a809d1392 0x9de0e289c71382 0x175413b810d1391)) (q (w 0x43610d89c102ca 0x13ca0b2c52707c5 0x15cc3b283b90752 0x2743b685cf035e) (w 0x1ae403b8bae835f 0x1db46f48573035e 0x27240e284fb138e 0x2b4c0214077813a))))) (q (q (q (q (w 0x272c67c8293013b 0xa244e289c900ee 0x231c08689830696 0x12e203bc1c5138e) (w 0x21e40ec8aa10472 0x1e241428740821b 0x21e4440810d1542 0xf1c463809c821b)) (q (w 0x7144e3834b0726 0x1184375409d9392 0x6be16a8c9503d2 0xee460d846f0675) (w 0x1d0c3a0810d0cce 0x2744c182f9118e 0xd7439788791542 0x272403c815704d6))) (q (q (w 0xb144ca81c5138e 0xa847b386588437 0x9ac10f821b072e 0xbe42f38a2302ae) (w 0x272403c809d1306 0x1aea10dc2c5132a 0x18f42148715029a 0x105c27c822d0982)) (q (w 0x15440c87dd00de 0x108c1fc82cb04c6 0x4d45fb838f071a 0x199c1dc83cb02b2) (w 0x1d042b9810d0972 0xbe446383a90e86 0x265403c809d1306 0x117c4408789058a)))) (q (q (q (w 0x161443c8b371542 0x21dc53f89290baa 0x2694397887f145e 0x7144e3835d00ee) (w 0x27244e0843b138a 0x1f745b3841680f3 0x5a421183f91032 0x1d0c08684b90796)) (q (w 0x24a421d8079072e 0x27042ea8b370b0a 0x21fc5178ae7118e 0x2a8422f887714fe) (w 0x1dc4d2872f10f2 0x27240e289c706ba 0x2bcc1e640798436 0xb144ca80791396))) (q (q (w 0x7144e38077134a 0x2741568982813b 0x6fc1e6409d9392 0x265404e89c50eda) (w 0x269403c89cb058a 0x1de0e289c700ee 0x1d2a03cc0e118f9 0x5c400c409d86f6)) (q (w 0x3860b0830c8033 0xbda086c2ef08e5 0xfc43db832304e6 0x9020e2c3c109ca) (w 0x24325421b815a 0x165a004c2090392 0xbbc20941c98956 0x17bc5854239899a)))))) (q (q (q (q (q (w 0x9de34082fa8483 0xd5c18581670141 0x363a144c1e9107e 0x1c4f3428f86a6) (w 0xa861a3899c8527 0x142151c2e90181 0x303403742a59a6a 0x12c5c480f2855b)) (q (w 0x30ec2208ed7058b 0x142c11486e1007e 0xfc61d82c48597 0xf84704401f803e) (w 0x1dbc7448c65016e 0xb2c00f40b78aca 0xbe42858b87016e 0x2de42f88c0803f))) (q (q (w 0x3c440ab8edd01bd 0x2dc0dc832b1446 0x1dc17c872d020a 0x7c07986770dc2) (w 0x36cc07940df800e 0x50c13a40df81be 0x30ec6d988a31356 0xcac0834105800e)) (q (w 0x15944ba8e250cce 0x7c06f810501e6 0x15940c5803e803f 0x41617c8a2281bf) (w 0xbe44848ce30201 0x17bc13041438a16 0x7e00f80108317 0x9860e983e717fd)))) (q (q (q (w 0x5200fc017003d 0x5c414b40159dba 0xbe4029427580d2 0x18bc1214053803e) (w 0x14e00f80530e72 0x31c65a851d08ed 0x35741eb832d0026 0x53c2f881530c52)) (q (w 0x113462782f90e56 0x7c28686d900d2 0x3462121c05306ca 0x1b64034824316f2) (w 0x90e00f805306ca 0x346214bc57d1969 0xf5c009829719aa 0x14c00f8365029e))) (q (q (w 0x54c2078524852f 0xa7460a833b03ae 0x14c1b282970292 0xbe4286872b0486) (w 0x3a6c2684243803e 0xa5c0a482431aba 0x7c17c805306ca 0x14c2be81f280a7)) (q (w 0x179c000401f803e 0x15f42b78497039a 0x36da029c50d0022 0x179c07941f38d9e) (w 0x55c14bc1cd0487 0x15cc0648a30853b 0x18c20681250a4a 0xa744848157003e))))) (q (q (q (q (w 0x10a475a41258022 0x8c42b9851f084e 0x6740d583df000e 0x7cc333822b011e) (w 0x49433286630d26 0x55c1dc801f0022 0xa7448483850bda 0x9ac02f8234824b)) (q (w 0x12d41158f10846b 0x7400f80170116 0x3b74029826b0bde 0x172200ec1250ace) (w 0x12bc7668013033a 0x31b41208f191836 0x159c11a801d0812 0x49467185ef04d6))) (q (q (w 0x644788401d80a6 0x7cc25a80970116 0x1ac16981a3003e 0xe1c48485ef05b6) (w 0x741c48ce30a1a 0x14c1218c5c80a7 0x149200ec01d070e 0x90c0e68f7111ca)) (q (w 0x745f4815700de 0x745f4836680a7 0x22c46c80528117 0x12cc3304053803a) (w 0x14e0458053097e 0x18c2b98a310021 0x22e02980c9003e 0x1c9c18084510cc9)))) (q (q (q (w 0x22c00e8be902ae 0x242405c83948117 0x2fa4029808b012f 0xe2c7134053803a) (w 0x4c26f8cb50c42 0x98c0a78b8f1d36 0x2e4348408b84d2 0x745f48c5d1212)) (q (w 0x21c05c806f17a2 0x2fa40ab890904c6 0x3a12092c053003a 0x38220c8c05304c6) (w 0x64428f80d51842 0x55c62e8125071e 0x745f4805304c6 0x2f6406b8140824b))) (q (q (w 0x14bc12d41a38e4e 0x19fc3b38449000e 0x440d188e51856 0x2fa40458157003e) (w 0x4941808727003a 0x22e02986530cce 0x745f4826306b1 0x602045c08b00a6)) (q (w 0x326c7428141036e 0x1064213842900de 0xc043938263003e 0x194c092838b06fe) (w 0x14c134808b0026 0x55c0c8851e8117 0x22c205801d17d2 0x1ba045c1250602))))))) (q (q (q (q (q (q (w 0x19744fb848d11de 0x98c0ab808b0283 0xc04393801d17d2 0x2872045c053024a) (w 0x11ac29e4181897e 0x60403788ef0816 0x1c9c180808b0282 0x14c1318269024a)) (q (w 0x14e00e8be902ae 0x22603488d90111 0xfa045c427007d 0x238c045867f087a) (w 0x31740e683910112 0x1934328864f18e2 0x142c6718053003a 0x286c208803a8117))) (q (q (w 0xe4439383011ee6 0x3ca01dc263071a 0xec1c089090216 0x42e00e850b0116) (w 0x14f40f8811f174d 0x3dcc0bf84110a82 0x42c6ae87270602 0x142c045803b003e)) (q (w 0x10347b9403b803a 0x25c085c7270602 0x98c01d851f17a6 0x22c2858ce3003a) (w 0x17b424681ee8077 0x33f204bc0b91212 0xec03784291d0a 0xc0432b81cc8173)))) (q (q (q (w 0x38cc04b80b9024b 0x14c00e803b00de 0xee045850b19c6 0x109c2058dc7009d) (w 0x142c477806900d6 0x13c0438124809f 0x7c2858ce30076 0x172201dc053003a)) (q (w 0x27f2027c4e709b6 0x1d346fb88990fce 0x13c00981ad0b16 0x9a40088017000e) (w 0x35c0ba8391017e 0x1704064817b02fa 0xec349801f00c6 0x7402981250bda))) (q (q (w 0x7c4fe806280d7 0x7c031833f0022 0x5c003858d154e 0x1c308808780ee) (w 0x18c00b807b0117 0xec0298693003e 0x14c092807b8192 0x42c0374097803a)) (q (w 0x1ac04b85250852 0x7402981251212 0x10a45e5806e80d7 0xe4414d805f0a3e) (w 0x74092806b0ca2 0x74044405f80a6 0x96a035c05f0716 0x2444009858b0d9a))))) (q (q (q (q (w 0x1844043814f1456 0x7c0318017000e 0x338c01d80530d26 0x238c29180c90022) (w 0x1ae333890900d6 0x147400b84eb0115 0x1a4c00f80630192 0x21e035803b00a6)) (q (w 0x1c5d983a30461 0x442b980171a32 0x7c333806b010e 0xee01d80530d26) (w 0x198c206807b0a49 0x24241c585ed0076 0x5201dc29700be 0x143463b8bf702e2))) (q (q (w 0x5600e803b02ae 0x1b4216401d9bf2 0xfb4109823f048e 0x5400f84b10026) (w 0xee2b280170c56 0x18ac01d80910465 0x7dc1748d888077 0x3d2a029c08d0962)) (q (w 0xec20588ff009e 0x147c66a80531cde 0x37dc31580630a46 0x15cc44c87f31612) (w 0x41c3a083970c86 0xfbc44b8aa10022 0x542b2816f003a 0xee00f8017000e)))) (q (q (q (w 0xabc10982650961 0x18ac01d872902ae 0x440838741072e 0x741f788971542) (w 0x1c00a856502de 0xa8a01dc01f002e 0x335464e86110772 0x174c39386910192)) (q (w 0x18c32185730076 0x2a8403b80111612 0x5bc00e83ef112e 0x5c00380150aca) (w 0x159401f401d803e 0x18ac00e873304b2 0x102c0308f4e803b 0x10c4345859b0bd2))) (q (q (w 0x15f4275848915f6 0x159400b80150a1a 0x7405b8cbc8077 0x542b2816f0022) (w 0xec03b8017000e 0xda2029c0df0077 0x159401f888b1946 0x7c00e87250076)) (q (w 0x41c008401d80a6 0x560798015003a 0x4e200ec69904a9 0x225a00fc017002a) (w 0xee03b802d03ba 0x3354664808300e9 0x143468c857d1c52 0x36cc16c803b1612)))))) (q (q (q (q (q (w 0x4400a834701e6 0xee00f8017000e 0x7742c8811115d9 0xd1c46189570c22) (w 0x541d48017000e 0x1a4c06140538022 0x14c01f8445050e 0x2f5419e8733079e)) (q (w 0x2c24315806305b2 0x1c0798db3186e 0xec00a8347002e 0x15940004007803e) (w 0x2b22000c0070022 0xca003c5d51aea 0x58c1fd8abf014a 0x1da008c8071132))) (q (q (w 0x1471740158082 0x7e1788d6c802f 0x48a019c6bf04cd 0x311201dc26907ae) (w 0x1bcc3b3403f8de6 0x197c02a865c80a7 0xe3400c839480ab 0x2f202fce770033)) (q (w 0x18675c826f00d2 0x18e1ed83e902ad 0x641ca80850b05 0x104031822503a6) (w 0x6617c83db0676 0x89430986f31ccd 0xcec00c872b03ae 0x6a00cc2f907b6)))) (q (q (q (w 0x2142c180c504ea 0x6410c82111d72 0xf6c17c80410676 0x3ae4030818e8033) (w 0x5cc0278d9a80c3 0x76c0e781a1147a 0xbe4020826100be 0xaa41b085391cce)) (q (w 0x3a9c4ec404f87b6 0x2572031c00113ca 0x394416854b1d4e 0x17c127839700c6) (w 0x399c34982f90082 0xf6c15483610a72 0x2bf402780bc80d3 0x25ca027c04100d2))) (q (q (w 0x21e44298647107e 0x2792034cbcf0e5e 0x1b1478f8069045e 0x552034c0010d26) (w 0x1a4029406b8002 0xdbc07b8d9b1c26 0x1cac027824f039e 0x2e2c19e805f03b6)) (q (w 0xf6c00c806104c2 0x6600082f90082 0x171474682c108dd 0x2441ed82f90082) (w 0x9940ab404f811a 0x10404883db08de 0xdbc207811e80bf 0xaf45c58265023a))))) (q (q (q (q (w 0x10404883db08de 0xbe400c805f0e56 0x327429140618002 0x16ec17c80611bb6) (w 0x11bc1608e67009e 0x17c020809107b6 0xb0473385a30032 0x2441ed804108de)) (q (w 0x5c400d404f8032 0x8841c68395018a 0x13c19d8199057a 0xbe40208019011a) (w 0x3bb40a4401987b6 0x1db40c6401b85f2 0x21e45ea8c52809f 0x1ae43b688b880bf))) (q (q (w 0x1a6000868680c3 0x14dc036c58b0ebd 0x208c4248b03062e 0x140421a85d51016) (w 0x1dc07189bb135a 0x27ac1a580010082 0x44f5407b8002 0x21e48289f88107)) (q (w 0x151c4c8826d0635 0xc844c94087810e 0x17540438501137a 0xfdc43e809c810f) (w 0x32bc6e440898736 0xfca045c7d508da 0x1efc17d81b504e6 0xdd41bb81370116)))) (q (q (q (w 0x201441e87fd1afe 0x81c10280e901ce 0x7c4058b690f46 0x14041cd85d51892) (w 0x26ec4d6899d13ca 0x20c04388d701c6 0x1dc034810f00f6 0x26f203dc0010082)) (q (w 0x190403d40878fa2 0x18cc229407b97ae 0x2eb414f8df70117 0x23627d898d194e) (w 0x31544bc808b12c5 0xd2c22385d509da 0x23417884fb0bfe 0x238c46a408d8bfe))) (q (q (w 0x17442e381bd0de6 0x1cba04bc4fb0eda 0x10403b850100be 0x17e2b980971bee) (w 0x10403b8501011a 0x18456a807b17ae 0x1ae4027876d0772 0x37a472586f2811b)) (q (w 0x21c7b1857312da 0x2f5c0468981120a 0x18456a807b09f6 0x1ae4027876d0772) (w 0x13c02f807a810f 0x1ae43b68bd71326 0xee40308ad5010e 0x25a418c817880bf))))))))) (q (q (q (q (q (q (q (q (w 0x1c442368633086e 0x1d1c333868105f6 0xbcc17a805f0e7e 0x21dc550880b145e) (w 0x39ac0ec887910fe 0x25f4280834b0baa 0x21c45d899f1326 0x13ec5eb804100ee)) (q (w 0xee40308ad500f6 0x17e35c804f0eda 0x1fc45a0808b12c1 0x14042ea880b0252) (w 0x262c07189bb133a 0x2b5403d84fb00be 0x10403b85ff00c2 0x1ae43b68bd7009e))) (q (q (w 0x12d202fc0010772 0xafc6358faf0822 0x2e4c0d586f315de 0x25a030c0410bce) (w 0x1b942e68fa30ae6 0x3c64332866708fa 0x26d428089d113a6 0x17c35c876d17ae)) (q (w 0x415f804100ee 0x15dc2ba808880f7 0x315440287bd110e 0x1c8c5b48037003e) (w 0xee403d85d31b2e 0x26d428082f11196 0xe6c020807717ae 0x26141a5899713a6)))) (q (q (q (w 0x13c5cf806113a2 0x402f86b90eda 0x7e35c876d00da 0x44e88a931f45) (w 0x7c3798013033a 0x2f5c0278b9f00c2 0x21402f86b90eda 0x7e35c876d0ec2)) (q (w 0x186201bc5d90a35 0x32644bc404184a2 0x13e00089e5133e 0x18fa02fc0010c79) (w 0x44b040618002 0x1ee00089ba80db 0x2792043c0011359 0x44ef40898002))) (q (q (w 0x25e000898a811b 0x276204ec00106d9 0x446b40b78002 0x2f600089768173) (w 0xdba05fc0010ee1 0x45d140c38002 0x37e000811c818b 0x3c2a071c0011de1)) (q (w 0x479340f38002 0x47600087e48217 0xc0a08fc0011781 0x446441238002) (w 0x4a60008a44824b 0x327a006c0010019 0x425d41378002 0x50600084d88273))))) (q (q (q (q (w 0x32e20a7c0010d1d 0x40419d40018002 0x1c9c2f582210bd2 0x3ec1b083368203) (w 0x58e1a9808882ab 0x2bfc20a87270289 0x19920a2c627080e 0xb1c39381470822)) (q (w 0x8547188155057e 0x145c63e89f108d6 0x2fb20aac0fb0132 0xbf40ea82491b86) (w 0x10142a2416f8432 0x1c9c0a3844b1daa 0x5ce10c8d470672 0x5be024862d02dd))) (q (q (w 0x3ec04c851702e5 0x3ee36181448133 0x320b9c3530241 0x17ac6af400d803e) (w 0x2661b0809882f3 0x3d4a0bdc5e71b3d 0xbfc023417d8a16 0x5fe2358dce808f)) (q (w 0x2220c0c1470c11 0x44c044418d8922 0x63e1a9867a8227 0x19b20c8c3510575) (w 0x34dc122419985f2 0x6861a283e4833b 0x155a001c0030bc1 0x143403b41a3878e)))) (q (q (q (w 0x6b628980768357 0x1da0dbc45d00ed 0x125c03b41cd891e 0x74e2d58076839f) (w 0x1da0eac49500ed 0x15fc03b41d78afa 0x7762c0807683b7 0x1da0f7c59900ed)) (q (w 0x167c03b41f18b36 0x8462d7807683e7 0x1da0a8c15100ed 0x54c03b414b8296) (w 0x84e2b5807682a7 0x1da10ac56900ed 0x154424c40778ade 0x8962a885b88443))) (q (q (w 0x1520bec5a102f9 0x31a447040558482 0xe17680028457 0x8be0d581d70429) (w 0x8c65838b7d15e9 0x1722119c46b00f1 0x386211ac1bd03ba 0x3c4361423f842e)) (q (w 0xa640f6871501a6 0x13ec38782df038e 0x3c601e84430092 0x7b637384a70dd1) (w 0x90e2f5821f0665 0x29e2122c2eb1b15 0x1aaa123c5dd0d52 0x4a124c5dd1ae2)))))) (q (q (q (q (q (w 0x168c0be8a2d1f56 0x9560bd803e84a3 0x96605b866b0119 0x42c1a781450179) (w 0x13c4194425b867a 0x25c085893c84c3 0x126c7d3821284cb 0x29a403b42679926)) (q (w 0x99c28f426b842a 0x74c009426784d6 0x6404b41d38422 0x1da108c2e90542) (w 0xaac00e426b82a6 0x2fd41018008803b 0x262ee8b4716de 0x1ba0a0c14118fd))) (q (q (w 0x84a0edc1db03ba 0x3c0419a41dd82a6 0x644cf4203994a 0x52c03b426d931a) (w 0x7540f8821484df 0x6dc0ed821484e7 0x76e020854f0516 0xc220eac1d50cb9)) (q (w 0xbea13acadf1542 0x2e41fc8139019a 0x3a40738138819b 0x3d4563853e81cf) (w 0x3d62358ac081d3 0x19747b881cd00dd 0x179c36581d4850f 0xa2e35283d083ab)))) (q (q (q (w 0x178a14bc5eb1449 0x81e1e986b3040e 0xa660e785ed0cb9 0x52c14c8c0f02a5) (w 0x26c08f84208537 0x191404986468137 0x24e32081230172 0x150a14ec3c30685)) (q (w 0x11c4c741b38366 0x3f417481df12f6 0xa4c12e831316ce 0x309450389e881fb) (w 0x44108120853f 0xaa6390855e8547 0xabe03b8c930425 0xfd41fb81b10365))) (q (q (w 0x6ce00e8a4a8363 0x6ac15dcd030429 0x6e215fc1ef057b 0xb062c688c11ca6) (w 0x11640598d11016d 0xf6406d8537085e 0x1841b08c231a8e 0x2340438283043e)) (q (w 0x20942c6872909fe 0x6ac0ab82c11132 0x48421a8230843f 0x2340438069043e) (w 0x5ba10fc1ab00f6 0xabc28f416f86c2 0xa6c0a886ba8463 0x1de0e680770507))))) (q (q (q (q (w 0x19120e6c1e309e1 0x2d1214dc4fd0d5a 0x3145c542af8cf2 0xb0619e810b069e) (w 0x2a050c3a70141 0xef455c42c59ae2 0xb2e40b80bc858f 0x43209dc13b077d)) (q (w 0xe7c070410d85da 0x6dc0ee40e185d6 0x131c0ca81b2836f 0x6ce5ad8d0b0d2e) (w 0x4a0c2c1850dd1 0x19400941dd83e6 0x7600e8dcc859b 0xe2169c2ed0255))) (q (q (w 0xe6222837d08d6 0x72a16dc1ad1409 0xa2409589410142 0x21e45738adf07f2) (w 0x8346c040a18e5e 0x21e443f84570f0e 0x2f20e5c34f03d2 0x7b40c242f182de)) (q (w 0xd3c178806c830b 0x6020f6c3510216 0xe9c0c242f18bda 0xfda0c2c2cf1ae2) (w 0x14f208ac3fb022a 0x2f2179c1ad03de 0xd441a7806d02aa 0x3a541eb823282ab)))) (q (q (q (w 0x7bc03c423385f2 0x4e6242813880f3 0x5460a881f30425 0x7e217aca3d0425) (w 0xecc39741f980be 0xe645198b2a85ef 0xbe404d42fd85d6 0x940138e048137)) (q (w 0xe945ca40278052 0x13ec045402983d6 0xc0e09f856085ff 0x26244e782e918a5) (w 0xc3625e85f68613 0xb6a18bc5730425 0x6b429f42db83de 0xd44c0431983de))) (q (q (w 0xa5458a85c68643 0x1c438c87110de6 0x1afc00f862509f6 0x22a437840718eda) (w 0xd8410c80fb028a 0x2e408e85f481f7 0x51604b82930112 0x13ec14ac2f50b91)) (q (w 0xa0a17ac1ad03de 0x84c0a5c14b11c6 0x2eb40b4825c8657 0xa0c18b425d8762) (w 0x238c0f781ad175a 0x6b60ac8dd50762 0xc5e1d781eb1ac5 0x2d92108c2eb0421))))))) (q (q (q (q (q (q (w 0xa2e211828b0992 0xcb61d781eb1a99 0xa2e70784790515 0xcbe09b821116d1) (w 0x2c627d86250161 0x14a2199c6b70bce 0x3fc361433781a6 0x1a446a1433994d6)) (q (w 0x8d437a80d7049a 0xf423d842b00de 0x75c313804901e2 0x5ac18940d789f6) (w 0x18946c340f182d2 0x236c078805c846b 0x14546df81d080bb 0x29446d859705f6))) (q (q (w 0xf242c7861c83a3 0xaa41fb855d0802 0x5740b0872105da 0x2d9c18585fb015a) (w 0x1740e883a71a62 0x1ffc5738adf11b6 0x294440878910f2 0x176397887714fe)) (q (w 0x1adc0108e0301bd 0xee40fb818b0bce 0xa140f381f513b6 0x25e433382710ce2) (w 0x1ee40558472815b 0x176c2ec8da70abe 0x12842fd8e050e3a 0x16602c84ab095a)))) (q (q (q (w 0x17414280ad1025 0x1ffc3c3878900b2 0x22041b88adf15ce 0x1cbc027887910fe) (w 0x236c4f089791f76 0x374390856080b3 0x2ae0f48b670616 0x80c2b0850112d9)) (q (w 0x43c69e80c3027e 0x25a44a682f9036a 0x2b8c26780ab12ce 0xf2421184c30b1e) (w 0x9fc05280350772 0x1f843e087b50752 0x9c1ad832305f6 0x1453f87891baa))) (q (q (w 0x2b7c5508ae70ffe 0x21e443b888115a6 0x16434086830e5e 0x13c7b88a1880b3) (w 0x106c1ab86b70192 0x16b42e9871f0592 0x27844bc8fbb031a 0x16602c882b00b2)) (q (w 0x2ae397827910f1 0xd5a056c9e912f6 0x2b206ec41b08c6 0x1eac068405980b2) (w 0xc4c1fe82ef036a 0x15c0f282d107aa 0x5e419c8038815b 0xe631384fb0e1e))))) (q (q (q (q (w 0xa5c11481011d7d 0x26341dc84071bbe 0x2b8c56b87510d26 0x1cbc43b8a7f0c4e) (w 0x5762a6896281bf 0x26bc06f858b01d2 0x10bc17240398072 0xbe410c84070676)) (q (w 0x1a4c1dc8f7f1026 0x14042c688c1005a 0xe206fcac514fe 0x37c4de80e50c4e) (w 0x16439789e110ee 0x29c26783028073 0x394c03e86b50a02 0x1d341598b191a5e))) (q (q (w 0x29c2c68320814f 0xd6c1af885d0f76 0x17fc0838681164a 0x29fc27d870f140e) (w 0x29e313845f1baa 0xc8201ac03512fd 0xae201ac0350a8e 0x16c40538035164a)) (q (w 0x2b9c5508adf004e 0x14fa01ac0050ffe 0xa5c75f846b01fe 0x1c1435b84a302f6) (w 0x142c15c80a78c4e 0x1c1a01acaa1006a 0x130c19d80130206 0x108c10c82f906c2)))) (q (q (q (w 0x3edc6f383231846 0x199c34083b90792 0x281c13f80a51e1a 0x3754469899b0752) (w 0x1453f803508be 0x21e443b8ad31542 0xd6397803900b2 0x27a439785b110f1)) (q (w 0x278c00689dd11be 0x12e201ac059006a 0x8fc0e9403981e2 0x1df42228a6b00e6) (w 0x34a02cc6270cfa 0x14a402581270486 0x189427d870f046a 0xb2435b80b08097))) (q (q (w 0x12c20d85fb0ba6 0xc3c17785be8097 0x19bc20d85290192 0x236c16489db0bf6) (w 0x2b7c4d78dc915ce 0x1ce7dd872f10f2 0x379c12081dd036d 0x2c635b81d50532)) (q (w 0x3eec17c804b00e5 0x1cbc43c8adf009e 0x3e1c2b6404b8cce 0x263440982e915ae) (w 0x2c4164804b00e7 0x13c43c81d70cce 0x1cbc43b8a7f141e 0x37638f80dc8097)))))) (q (q (q (q (q (w 0x26f402584f70319 0x12e0eb89791f76 0x12e206fc1470e55 0x2eb41da825d004a) (w 0xa641d480df17aa 0x1a042f386b70162 0x6ac33381070d06 0x96025882b03ae)) (q (w 0x12e0f781d70579 0x9601a802505b6 0x944f080ab12e9 0x17a468b826a804b) (w 0x189c6ef8407052e 0x1ce4de80730157 0x16c13d8cc30389 0x134c3ee82d700ae))) (q (q (w 0x83c23c83f7054e 0x21346138abf01b2 0x3dfc1758399094a 0x8c202bc8db133e) (w 0x544361829702a6 0x13ec38781ab03ae 0x2aa202dcb250c4e 0x148202cc0d700b2)) (q (w 0x263440985d70342 0x26f4055807316aa 0x29fc507804b0bfe 0x164397887910ee) (w 0x6ac0eb81510d86 0xd4012822d00ae 0x7cc0cd85c880b3 0x377c133869080e7)))) (q (q (q (w 0x2c940a380730d86 0x1c3c0eb81ab0432 0xa52039c62709f6 0x41a06cc1d70356) (w 0x2ff400986671bf6 0x3642c581f303e2 0x35c27d807305b2 0x41c45540738c4e)) (q (w 0x3a62f381da81bf 0x7c45fe84710025 0x29c074858b03e6 0x37c59286b705b2) (w 0x189c0d583a900e6 0x92c2348ee280e7 0xdf4588805b013a 0x7c4009821705ba))) (q (q (w 0x189c06b84fb01b2 0x6ac0eb81510d86 0x1b0c15f80aa80b7 0x2ae0d581d702a2) (w 0x2afc0c9853101d5 0x29fc1e38ad70e9e 0x223444380a90fe6 0xea45038b7511a2)) (q (w 0x20c03482e9021e 0x9ba025c1070096 0x2c405388e30082 0x16c055804b0bce) (w 0x75c03981510d86 0xd402c86270356 0x7542194025804a 0x266c33381510083))))) (q (q (q (q (w 0x2a8400287411e1a 0x6ac0eb872f10f2 0x944f083a9006a 0x1d0412f8bae804b) (w 0x2c4006866712f6 0x16c422f89a113ba 0x21e456f8aa1000a 0x27a401a81d70e5e)) (q (w 0x3601288df13c6 0xa2439082e90395 0x1f1c0118ae5097a 0x8dc1fc84230f1e) (w 0x383c16a80a5083e 0x17fc46d89791f76 0x21e457380bb08aa 0x21dc53f887f0f0e))) (q (q (w 0x3450a800d0e5e 0x37842c58d068047 0x424409402596b6 0xd6460802d0d26) (w 0x3940be84450db9 0x276c2f38035137a 0x1cbc43b8a7f004a 0x2854011862d001a)) (q (w 0xc1064023801a 0x107c33c83c70f8e 0x2940d78d810022 0x43c16a818f1c1e) (w 0x17fc4bc8fbb0ce6 0x2b9c56f8ad30176 0x21fc3c3886510f2 0x1b84397887714fe)))) (q (q (q (w 0xe01189af001a 0x26f44c6809902b9 0x2b5c54a856c8023 0x26f40728011078e) (w 0x29fc4d780030a8e 0x8c3978877141e 0x4650a800c8007 0x37464a40038006)) (q (w 0x1043338979031a 0x7843d0815113b6 0x2b7c37081ab12f2 0x75c006872f10f2) (w 0x18e40c340238006 0x9637089db1672 0xbf201ac15100e9 0xd4020c99f1efe))) (q (q (w 0x383c5aa807f0fb2 0x26f419280250c82 0x2b7c0d589af05b6 0x21e442987fb15ce) (w 0x34397887714fe 0x8e011800303ae 0xaea010cd170041 0x75c0d589bd03de)) (q (w 0xc01184550a8e 0x6ac01a40038022 0x28544f4401183ae 0x32ca001c00d0006) (w 0x3bc4de400d873e 0x140417b40238eda 0x54042899f0046 0x9b2011c01f0592)))))))) (q (q (q (q (q (w 0x21dc40584d505d2 0x8c4f0402590f2 0x2144cc40358006 0xba475d404b803e) (w 0x14046f3880b0de6 0x281c4dc8d310cce 0x266c36482510752 0x9c2d8804b13ae)) (q (w 0x2b7c5508ae7000a 0x12e00a872f10f2 0xa02cc5a30ef9 0xd0201ac0350096) (w 0x10fc221830115aa 0x7dc635861b00c2 0x179c364804f1b02 0x25e47dd87a113b6))) (q (q (w 0x7dc089404b8dc2 0x10fc22181c70c36 0x18b402c81091652 0xfc15a898c80c3) (w 0x31ac7bd81f70432 0x29cc4c6403f8bce 0x2a44015899f01b6 0x18401f8d1704a2)) (q (w 0x1b2432f802f0146 0x199c78f85110bce 0xee473a80f4805f 0xe7c597837712c6) (w 0xfe2d180150a36 0x26344a28d3f0015 0xca401f899f0032 0x16406d89af055e)))) (q (q (q (w 0x13c44de817d1522 0x1c8428085090a0e 0x2d4c0f1802509fe 0x17fc16489db0bf2) (w 0x1fec5738adf002a 0x8b443b8a0f10f2 0x140417487568017 0x9544de898d0772)) (q (w 0x5431680590212 0x132a01fc6c90bce 0x94401580db04fa 0x1b2401f8f351522) (w 0xc025802f0016 0x283c43f87870dc2 0x2b7c573802710ee 0xe01a872f10f2))) (q (q (w 0x18b403a83df04a9 0x2e2c1b081988017 0x285400140278432 0x17429d4003806a) (w 0x316c33481950472 0x276c571874f03f6 0x24a446d8f3f013e 0x12ac2ea89e90062)) (q (w 0xbe4e98adf14ea 0x236c0068c8f0b2d 0x2b408c8236801b 0xe9416883731bba) (w 0xd61c188590d0a 0x75c0f782830425 0x2d5405289bd01ca 0x1b84006899f006a))))) (q (q (q (q (w 0x175401889290cce 0x25e47dd8a750956 0x282006c64113a6 0x2b8c1ff8195016a) (w 0x2c145418b011556 0xbc00689e10476 0x1e2453a89290062 0x2b9c3c38a2f14fe)) (q (w 0x21fc43b888115be 0x236c397818d10f2 0x17544f48fbb12f2 0x25ca006c00313a6) (w 0x20fc43c88b30b62 0xc0838bcf0e5e 0x8847a3402f801a 0x242461081710632))) (q (q (w 0xf5c134838d0286 0x110435d801300ca 0x116a01ac2f90452 0x29fc15b82fb075a) (w 0x2c8a01fc72f10ee 0x4d2025c9710262 0x2c8c30383f905c6 0x2a8422f896d16aa)) (q (w 0xc449486e104f2 0x11e41b1405d8baa 0x9e44b481ad0752 0x28bc002804b00ba) (w 0x1e2443b8a7f10fe 0x117c56f89f51102 0xc39788791542 0x17650a89ce8097)))) (q (q (q (w 0x7a4591803f0071 0x10ec4948b3712ea 0x2b9c017804b00ba 0x21dc53f887f145e) (w 0x2a8422f8adf13ea 0x34001872f10f2 0xbc270897a805f 0x21e456f8aa115ce)) (q (w 0x8e2006c00d0e5e 0x1f1c42988c10012 0x26f2004c031083e 0x135c406800910d2) (w 0x1d3c217858b032a 0x3cfc4ed809f15c6 0x21fc517887911b6 0x27a4397887714fe))) (w 0x993a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053968765165699183),(1,15503138872),(2,27985420347),(3,4612194981815633010738),(4,5152311464783719811012146871255080),(5,9408897950511386812585),(6,139649252007992),(7,169328549060628),(8,8671010156670881177690),(9,13825851550),(10,2089050),(11,69827377741883),(12,140203437547703),(13,855786745819873429),(14,63473212929699697818180392428180357150),(15,17114734827),(16,71939757277234254675771558),(17,1148550404453113912),(18,13909993578133164146770),(19,77077544360068350601519273),(20,20669980717),(21,140203236450487),(22,1720444882751512638),(24,14094924830806597451855),(25,1153061708514517175),(26,72846451569885433361293495),(27,245139633645072363017155600388),(29,72846562340409222574235817),(30,1085478024403820697),(32,6369439276682660629479398751158318),(33,15495837047796296826884),(34,14943574136288721600516),(35,8670811988390464225443),(38,4868370110340477810546694444859544),(39,12483625084),(40,14463967798671241338958),(41,140203706007726),(42,8781713157805590405275),(43,460552082584271754152343175208),(44,140203236450505),(45,8892371085555395797082),(46,1080990362795712614),(47,128108541313192),(49,1053908290884829226),(50,1058448729051619482),(51,9408924972110828609702),(52,14362935448),(53,128658296471620),(54,10201530392),(55,13691617436),(56,140203907670217),(59,596758434229871177646676074586),(60,968374536541249626),(61,14362280022),(62,13503521126143666995231),(63,222656339492894),(64,126457461932231),(66,17114734779),(67,13422755912),(68,1015928),(69,596756620066324459212292563097),(70,16107110512),(73,60150000970799032473778193407108415506),(74,11400659863428816896004),(75,12214796342),(76,1040449723704877209),(77,69823399128555268313653368),(78,12416630936),(80,164715442923043954983924245311458994536452),(82,210015244476447),(85,72846303928366203682496602),(89,581901641235950890175106957470),(91,15704457322),(92,983045),(94,11275272232),(95,17249059056),(96,4685914397519326462002),(97,12416516248),(98,824250549083619368),(99,63475763668198435427893396),(102,2434082294056354720282012794732565),(104,1243008891927830546),(105,106663500783765),(106,120959769346210),(112,1387141124581498909),(113,1711499815501119608),(114,14160961622),(115,297131906443057227474093228055),(118,572025879535648827),(119,17181958359),(121,139654084739192),(125,115461308144272744767496319),(126,762647839660043648946464555028),(128,8523418197379478118575),(130,1058472920119468215),(131,15704498285),(132,8781690634857973473449),(133,1491001),(134,218257487716356),(138,792373507637284014229966618656),(139,544992184458739750),(141,633898146676459639962121027752),(142,139650191523903),(143,927846539149631608),(144,15436021862),(145,15704457325),(146,6862751811351320395796),(148,9371486481879185195068),(149,23576045938032805247467550),(150,7379521876186828554388),(151,70125335395019149645414553),(153,886396200846194710691126198302),(155,15704457315),(156,2434154099112547948356074083696658),(157,172629432950815),(160,9408807852128412573816),(161,1058464122482909335),(162,139650191523881),(164,855786745484214421),(165,1085496715363180634),(166,873801142920011931),(167,8855491124145280221226),(168,990907379293085786),(170,1058464122213957689),(171,1728674),(173,4612100382582213328932),(175,1085496718383702055),(177,1015865),(178,69292297126878494855813164391146512388),(183,8855477597407708258457),(185,15435874361),(190,15503909071),(191,968374536876867742),(192,7158160952250988773529),(194,500948815519637470450995181847794915008516),(196,210015244001311),(198,92367299117154),(199,1603450800255672365),(200,1441221708135784473),(203,5192893617573557370566395716550824),(206,14500744182779632386066),(209,4686036001305999630340),(212,120960239001751),(213,1728602),(216,6490650871194270698445886376321028),(217,63478101621770852752711491466002006050),(218,1297054836638056472),(220,1080992561953177711),(223,1153061708514386107),(225,59489240630730059022856183175536852996),(228,307042983687591145357162283012),(230,1787979085415489540),(231,129206240960602),(235,1810522),(236,1697925783156621341),(246,1080990917651791929),(247,14967038042),(248,14966972506),(252,77380144848955764840661160),(254,1035952723295010966),(255,69825900961833),(257,69823399110542519138967730),(259,69825901027375),(260,10846928735012546469922),(261,107605245117662175701565479),(264,140203436998707),(265,999920077649428570),(266,999920077649821786),(269,11437260579666835709971),(270,4694869026381144719121080584959349384471216164),(271,594275904173758736459950448760),(272,927853687049044059),(273,120959433679001),(274,9371950409822925733979),(275,13355929156956256428111),(276,118211594346655),(277,1153061706769498295),(279,14899822682),(281,968376736504160409),(284,8458019849992731988930737840832516),(285,1144046262183493743),(288,1071986469458370723),(290,3615931166605825212436),(291,1612347497383583817),(292,108210667253658274253701167),(296,1148548762367090875),(300,1080992561818959981),(301,1085498367583125561),(304,27506124898046812728033284),(306,1387208748841795604),(313,1058466872805679194),(314,1878069771338793017),(315,14315236411078370099204),(319,15495837047792337354756),(323,596759038729742035897977897050),(325,7951650462054450729496283357610040),(326,927846539149631646),(327,169332911259693),(328,14021128946819782869028),(329,17046683768),(333,270912165858610491116766683747849675196010556220096530),(334,215509514051639),(335,208924256845950),(336,12483231802),(337,108207494967633548543713353),(338,14463967798671845343323),(342,71939794188743397942329500),(344,1612345298024710191),(345,210015244501039),(352,1148520717370572857),(353,38388006954229446338076732),(354,53171188800602428525715442438473138180),(355,11806425146921314615343),(357,756670715344470075),(358,8670897558983346995354),(361,23576045960554101986353182),(363,11216124826914795126824),(368,97318457409704),(369,14315177831297999798312),(376,71032767548420579833168025),(377,14430027866),(378,8892321553657015500890),(383,72846267097938897615003801),(386,15385147569556842930258),(388,15385665547840386891858),(390,14500744182781242916868),(395,68726724952109),(396,14429634650),(397,27918278712),(399,572025875844087812),(401,1769956437951479812),(403,1414232545897725978),(404,1783467236833591300),(405,72846451601416128915005530),(406,1896084169847930925),(407,1860126849541013586),(408,140754603065531),(409,8892393622248183373992),(411,990899683181478041),(420,38387342839900000867311641),(431,1805985234970443780),(433,69293758047160790948467845551450456068),(437,8781713157803979710637),(444,68726389317673),(482,14499703851815465615364),(501,1153061706232447158),(527,217708537167902),(529,215509513912350),(530,6491123774565774360724352868352029),(541,69827377897575),(551,963883583378350274),(555,27985068067),(559,25502392365),(562,14764515349),(563,1711436583045472316),(565,14967038126),(566,1751936541212688388),(570,225330175238654026754770034692),(572,14094753694017871347743),(591,2576101250941131395784070798860322),(603,1769950939722170372),(604,3431499763460834820100),(606,216060678782980),(610,13578415989046484197455),(617,1751961284318208030),(618,227055728476219),(624,14021128946819782869033),(631,1373639670742876164),(632,1787979085415464964),(638,57491017589530227767376192838092308498),(653,225328059175747842285173432324),(665,1387177412827471901),(684,20771418766623103065175181218470658098),(689,4686035998557220560900),(694,1396182409099534358),(722,51509674140279809521464314950674956292),(728,229256563875844),(729,572025875843940356),(731,255037713608641146354984435716),(754,38388006738036870263111684),(804,3431499763461975801860),(826,1148547112495407279),(840,15235514516),(848,563012082740985903),(861,132507192090782),(865,132507192058014),(871,140203773485214),(882,37782916783066031587999818),(888,7010586999661312336025),(889,17114587310),(892,13208949749337790668870),(913,237501088940082),(962,4685936919366223913033),(963,3481897),(964,3547457),(977,231453774987314),(979,1612415118758232134),(982,3252501),(990,3547451),(1003,3219755),(1005,3383643),(1011,3449141),(1017,3449143),(1020,3383611),(1021,3416379),(1023,3416411),(1029,229254751731762),(1032,28253503523),(1034,486442641329258546),(1040,1612349146651091017),(1045,68727597793336),(1056,3449189),(1062,210015244632123),(1067,3481963),(1074,3481969),(1076,14899929286),(1110,8855509141299683492042),(1120,1720444884026613847),(1128,4612172440176251256852),(1137,132507057873052),(1172,1720571878760570927),(1274,23892639749),(1283,25502392428),(1284,25502392433),(1287,3383607),(1295,1414199006430838810),(1303,3481959),(1312,8855405533762396479591),(1315,68726859587658),(1318,1071985917487964323),(1324,195720318345252),(1337,1396148323836420118),(1338,195719982514212),(1343,3383679),(1345,4686017992406457630776),(1352,17114521750),(1360,3416445),(1373,1603350194404778020),(1384,999920077515235481),(1385,3449209),(1386,140201558532283),(1391,3416421),(1393,572023680512278584),(1395,3416373),(1401,140202162479287),(1403,1441220604396503072),(1408,1612358493171146790),(1409,196819494158374),(1410,196819964190790),(1419,175925820317728),(1422,195719647174733),(1425,25502392412),(1426,1085496718316200105),(1433,170428463505430),(1435,229256563843149),(1437,208915598762044),(1439,170428262178838),(1447,486442641329111076),(1450,210015244443679),(1459,1387141674337378324),(1469,3449191),(1475,124258908332215),(1477,1148520721666203814),(1485,169333179736100),(1486,8389533737),(1494,563016480049299512),(1498,563009331009085466),(1505,563016481458847800),(1510,3984960623671989649449),(1516,8892402629447102578844),(1517,77380661380308926557708457),(1520,1396148323836420134),(1530,13208440770560141221967),(1532,1720444883825385566),(1533,140202632265839),(1534,4686036004055584063548),(1538,14765162565),(1552,1679549),(1553,8523251548799699968169),(1569,1044957722989633672),(1571,1855551773201891388),(1587,1022421581367271574),(1588,1153061706769293465),(1589,1148547113099509926),(1590,1062978718233223331),(1598,999917328870596761),(1599,122060220588185),(1601,569483248557709473859642834972),(1608,1153042464845824152),(1613,8855509141299683459269),(1614,855786745484230805),(1644,563009331210444842),(1664,13624737989),(1669,1720444884228071486),(1675,117661368910023),(1688,1387168615258095672),(1697,1085494518957334697),(1698,1441220604396503088),(1702,1896074820777869348),(1710,855786745484386458),(1712,1711489362825150524),(1713,563009331076202532),(1714,563012082405621810),(1716,1153042464845832345),(1723,1715930288813129778),(1727,1603350193397932105),(1728,10920981429183024775204),(1754,9408897926320587399322),(1758,140754603040951),(1766,1720444883825385534),(1767,8191322743263917785246),(1770,208915598630941),(1773,64684541936387270565503131),(1780,1153054010657964233),(1797,1022438075786690760),(1799,210015244656687),(1810,8389492777),(1818,842274297670394025),(1832,1071985919098437707),(1858,1810604),(1865,169328817414163),(1868,66527030820923),(1876,1148549312122437783),(1935,16108044397),(1952,13355938164705535516714),(1976,8892402629447102455981),(2013,11275304997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2314786 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8e408b81650265 0x21fc51788790baa 0xbe3978877141e 0x29642fd81670391) (w 0x78c007828f0616 0x3e2ea88db05da 0xc44948b55005d 0x21dc53f887f145e)) (q (w 0x26ba01cc5d50e5e 0x263409985b7006a 0x202c02082e905de 0x107c03f84f10fb2) (w 0x1fec57388db014a 0x19042ea80311252 0x7bc1958056807f 0x26f4072803f03ae))) (q (q (w 0x236c370800f0072 0x28bc43c8ae715be 0x1cbc43b8a7f10fe 0xb4c050400f8c82) (w 0x2c045718195078e 0x3c4f0823b1506 0x29fc49480310012 0x1cbc43f8877145e)) (q (w 0x27a446d800d045a 0x2600189d30baa 0x1a0c3a082810bf1 0x1442408560801f) (w 0x21dc03e8a7f027e 0x4342c7872f15c6 0xf244058c8305de 0x1e2402184f108f2)))) (q (q (q (w 0x220456981e314fe 0x2b7c397829110ee 0x34c459d80050ffe 0xca41918ae70752) (w 0xd7c3dd804510ba 0x232c50386811baa 0xc3708aa108be 0x357414689848073)) (q (w 0x1bc2d981f10e4e 0x5a435d8213050e 0x5440a5807702b2 0x15cc01c81ab0972) (w 0x265c4e686670d02 0x2cec22f8a071646 0xea44658aa1000a 0xc4ea831b0006))) (q (q (w 0x10945d640398012 0xd8c03f83ad0fc2 0xc62ea80311252 0xf2c0ec84ef0229) (w 0x22043c480310312 0x175456f8aa1001e 0x28bc4948879166e 0x1cbc43b8a7f10fe)) (q (w 0xfe370822d0063 0x10dc08b82b10411 0x115c40582e9021a 0x28bc43c85d50a02) (w 0xea020c72f10fe 0x8a40bf80438d76 0xba4183898f01fa 0xa440f184f11016))))) (q (q (q (q (w 0x1f2402089bf01ca 0x8b46ea80450652 0x175456f800f15ce 0x1a0400289a10752) (w 0x1cbc43c8aa1140e 0x263c01d80128097 0x84c29986bb03e2 0x6ac0a584b902a2)) (q (w 0x268434085730096 0x1414f8a071646 0x2b9c4fa800f007e 0x1cbc43c8adf1542) (w 0x3400180390baa 0x984324400f8012 0x1d0458e81e302d6 0x19dc5e183051576))) (q (q (w 0x21e4550845f15be 0x278a01cc5d50e5e 0x27d402e80390062 0x3c397887915be) (w 0xc006822d0012 0x36083882a8013 0x274c02e89d3003e 0x340118008801f)) (q (w 0xc12006c009003e 0x266a011c3090cee 0x2b7c00289f50072 0x1b3c2dd87668063) (w 0xcec06180f70a52 0xf6c17c8b8b0036 0x80420d898d1b7a 0x360453a8f1f03ee)))) (q (q (q (w 0x25e47dd818d009e 0x36d200dc9e10baa 0xba01dc3db1bb6 0x1e9c0c18439030a) (w 0x2fec36788210c0a 0xf6c01d86f300a6 0x267c17382e9131a 0x3a64405802508ae)) (q (w 0x175400a89bd0a02 0x1e2443f8a2f10ca 0x27840c789f51102 0x1cbc43c8adf15ce) (w 0x11d474c4025845a 0x373c4cf83270382 0x15b44c68af30cea 0x290434f83b9034e))) (q (q (w 0x10bc37c8b050562 0x142c548853d01b6 0x278400d80250b46 0x1e1c3fd85d5002a) (w 0x21dc507887f145e 0x1cbc43c8adf13ea 0xc004800f001a 0xa440e680228037)) (q (w 0x138402089b915e6 0x281c3e486810652 0xe4018845f008a 0x2b9c4fa801b1baa) (w 0x1cbc43c8adf1542 0x2400a800f001a 0x34c34840038006 0x3634183c48013)))))) (q (q (q (q (q (w 0x1074278810d0f45 0x17e42fb832903c6 0x2fe2007c8411afe 0x142c082401b893e) (w 0x7a40f582e28047 0x179423c84d3054e 0x225c3a88d450e9e 0xbac00283c1100a)) (q (w 0x1d046ea8276804b 0xb5c6a288051542 0x141c278846d0fbe 0x7ac59980db0632) (w 0x179410280af0fe6 0xc7c2d981a304fe 0x4740a282e9040e 0xa4c04480b9012e))) (q (q (w 0x85417a8080805f 0x75c0f782f318fa 0x137452640318a16 0x11ac6e7801310d2) (w 0x142c11486bb0086 0x225c241801c8073 0xd24523806303c6 0x418b8d630b62)) (q (w 0x1b401c8123016e 0xa8401881210466 0x2e404486e1004a 0x2e1c0a181fc803b) (w 0x2f47128123006a 0xa84285802f003a 0xa4c1d486e1004a 0xc09080b90112)))) (q (q (q (w 0x52c13982cc803b 0x92400d402f82a2 0x78c4028849112e 0x358c2d88a4700c6) (w 0x2dc000806b062e 0x2241d480b90246 0xba00dc0030242 0x22a017c1ab03ae)) (q (w 0x13ec01e8de909c6 0x137c1788bd88063 0x171c38881bd047a 0x90427a85d10e2e) (w 0x327201ac6bb0026 0x6ec09685cb034a 0xe617c83d901ee 0xd427a8d6911c5))) (q (q (w 0xc401c80430026 0x1c443338bfc8063 0x67c1c786bb0772 0x32442e8816d02ee) (w 0x1a427d86331bd2 0xbe404483a90062 0xc603d802f0b1a 0x197c27a85ed0441)) (q (w 0x98c34987170cc2 0x161c09482df0d12 0xea401885731d0a 0xbc149858d0112) (w 0xdac170403180f6 0x89438b809109be 0x37a42e881bb0d76 0x55c705403589f6))))) (q (q (q (q (w 0xe435d82410236 0xbc01a81f900be 0x1aec3488196806b 0x5b40cf817500ca) (w 0x13ec6f48c910ba2 0x3894333803500d2 0x7400d8031017a 0xea437080250542)) (q (w 0xc04480b90526 0x223410e8886806b 0xd201ec74302b6 0xde4340803d0ae6) (w 0xc405e81e91c4a 0xbc280858d0242 0x1b8401282a10036 0x2e404482930752))) (q (q (w 0xd6001801d00f6 0x22c0978c4315a1 0xfe27d86330092 0x22020cf710559) (w 0x340411140098bda 0x4c004865d0082 0x2635d80430482 0x69402a86fb0b91)) (q (w 0x6ec633812d193a 0xbe400483d901ee 0x3c446400986c2 0x238c503831702b2) (w 0xfc04380090cce 0x6c01781210baa 0xea437080250542 0x3e00180b90112)))) (q (q (q (w 0x90438a82df01a9 0x18cc27d86670d76 0x55c0a680c68083 0x109c215822118da) (w 0xf640d481490a52 0xbe43338041011e 0x17da020c4fb005e 0xee44208149180a)) (q (w 0x10e5038bfd111a 0x3c021804100d1 0x163417c81210baa 0x94150801b005e) (w 0x2e404483a90dc2 0x1d42007c00300f6 0x1f6c23e82ef09fa 0x1acc33087a314fe))) (q (q (w 0x223444386930d62 0x1d0c094868904c6 0xa4c04485731d0a 0x64421140418542) (w 0x2d9c5fa82ef01a2 0x1f9c5bd87a30f12 0xa943d68899113a 0xf42bb800d0652)) (q (w 0x38940ff83790d02 0x10400780bd03d2 0xbc2c68501006a 0x1ec09085d50542) (w 0x1b84012801b003a 0xa4c05c80890752 0x2fd42d2400d8006 0x9fc28187f316f6))))))) (q (q (q (q (q (q (w 0x25c08e82e90346 0x175400e807b001a 0xa4c04480b90242 0x350c061400d8006) (w 0x47c10180130202 0x142c0be809b0452 0x16c055400f85f2 0x1ab409c829a8037)) (q (w 0x140401688c10566 0x1b4749801b0b1a 0x215c3ed847901f6 0x78c40288970fce) (w 0x16c4446888f110e 0x2dc09b8a071ac6 0x3c03d8b250246 0x1b8401282a1001a))) (q (q (w 0x2e404482930752 0xee404a400f8006 0x14a40648c9d16ce 0x1541998d011d0a) (w 0x179c35b865d1ee2 0x2f471286670246 0x9415082f9001e 0x22414983a90dc2)) (q (w 0x3e00680030172 0x2e4044815f063d 0x201420182c48037 0x4dc2fb85b10ac6) (w 0x86c00d8123016e 0x21043f9862703c6 0x16cc13f80bd0bca 0x4740a282e9063e)))) (q (q (q (w 0x342ff800f012e 0x2241d482930172 0x342c12b400d8006 0x3e70783c119b2) (w 0x38d400984490165 0x5bc1b081810072 0x1634008401b85f2 0xc3420e8043010e)) (q (w 0x1b474984b7097a 0x1f9c42080b90036 0xbe421d80c5111a 0x2f4023802300f6) (w 0x6cc05b81df173a 0x1f5c00782a110ae 0x1e2444788650516 0x28244438a7f1122))) (q (q (w 0xc5c1d48d6303c6 0xc044808d0cee 0x98c3498e508023 0xb0c2c685010dca) (w 0x1ec2b981d71d0a 0x179c15080110046 0x1f5c00781b3016e 0x2194145831710ae)) (q (w 0x29fc4488789111e 0x358c0f18a09110e 0x2241d4808d0cee 0x5840ce400f8006) (w 0x474132821b15ee 0x1e24145800f012e 0x1f9c3f9886514fe 0x223c44388911082))))) (q (q (q (q (w 0x19dc5048317111a 0x3404680f3017e 0xc14980890752 0xa840df807a801b) (w 0x2f345a783a10a02 0x84400a808903d2 0xcbc623400f803e 0x1ec2e385010ae6)) (q (w 0x13ec5ed822b0de6 0x1db400a80890c66 0x3ba008c01f0246 0x4ec066401b8eda) (w 0x10743de81eb03c6 0x2d3c158888708ce 0xcbc40a82450e46 0x6c03d8501086a))) (q (q (w 0x540088087048e 0x2f41d480b70422 0x4dc0918121001e 0x2124006876d003e) (w 0x3e0018089000a 0x106c0648d610a51 0xcbc40a8245110e 0x36c548807b0a02)) (q (w 0x1fc40078097167e 0x4dc1088015000a 0xea4006801f0246 0xa82007c0030112) (w 0xc006800f010a 0xfac038844e801f 0x19c30f8a910bd2 0x2f8453981f701b6)))) (q (q (q (w 0x1db43138033012e 0xb2c04282a10d7e 0x21415080050fe2 0x7c09b8123001e) (w 0x3e0018089001a 0x154c20f810d0ab1 0x2fe46e682ab090a 0x3d041138645014a)) (q (w 0x223c443885714fe 0x48c00085dd140e 0x48405c8089016e 0x461a9800e8003) (w 0xd44000807900d9 0xd3c1d48155017a 0x42c00880890526 0x162401f4001801e))) (q (q (w 0x6e17f8633025e 0x34040e781c1066d 0x164c0eb822f0266 0x304424858b0b2a) (w 0xf041758005002e 0x4ac581401d8baa 0x21241e483cb1022 0x281c13a8bfd111a)) (q (w 0x1043c280090cce 0xc401785010b1a 0xa4c18a801d0542 0x10d42ea80890752) (w 0xd3c05e801b010e 0x403d800f0216 0x2122004c0110242 0x2405b82a30b62)))))) (q (q (q (q (q (w 0x224085801b010e 0x403d82930172 0x44007834f017a 0x3c1a8806c8003) (w 0x281a000c0110002 0x1ec28084d5110e 0xd442ee806d18d2 0x5cc05b81230542)) (q (w 0x643b6816306a6 0x42c0008015003e 0x3b41504001801e 0x48c14986f107b2) (w 0x1b0c05e80c500da 0xd4434986b70d7e 0x58c008825b069e 0x3c08580010bfe))) (q (q (w 0xc4423285fc8003 0x2613881eb1d0a 0x3cc001c3530005 0x1274456400f8002) (w 0x130c26e83b90362 0x5fc00987670bde 0x40c00086750d9e 0x462d188691522)) (q (w 0x32c06788570125 0x177434a8253111e 0x2dc0a780e3024a 0x1b4402801104b2) (w 0x168c1508c7f000a 0x2e4007801515e6 0x404680890752 0x1b2008c0030242)))) (q (q (q (w 0xd3c1a880bd0282 0x46001800f0022 0x140415082eb000d 0x44007801500f6) (w 0x224000808d0242 0x1a4c0e140078006 0x1e8c6a6805305de 0x22343f888490076)) (q (w 0x28243508305017a 0xbe42ea8677173a 0xea405c800707b6 0x484000808d0112) (w 0xc008807b0a02 0x38a009c00f002a 0x2dc10880191aee 0x1ec28081210002))) (q (q (w 0x3c00a80030022 0x1b3a009c0130033 0xec19a805301ee 0x1b400383db05f2) (w 0xcf41a780bd06a2 0xc00880190026 0x12dc14e4007801e 0x78c2848507098a)) (q (w 0x35343d188651666 0x223444787f316f6 0x175433b8a0901b6 0x2e408580151522) (w 0x404680890752 0xc04b82e90242 0x3592008c00f000e 0x4403d85010baa))))) (q (q (q (q (w 0x40468089002a 0xc04b82e90242 0x32003c00f000e 0xac003400d8e92) (w 0x3e001800d0526 0xbac50f80370f45 0x308412780270542 0xcb44568665093a)) (q (w 0x1b2463581091a2e 0x140419788110bce 0x5405c800f00f6 0x2f433b800d0526) (w 0x1c2ff8b9d018a 0x282444387f9111a 0xc000808d0112 0x462dd8528801f))) (q (q (w 0x6d410581110639 0x17fc0ce87c10f8a 0xba44688b9d000e 0xeec01487f31082) (w 0xb1c44387f90276 0x1e2458b80e10752 0x282444687e71122 0x3c04b8bb5027a)) (q (w 0x224000808d0cee 0xc0068293002a 0x185c04e804c8027 0x3aa429e80f90c16) (w 0x1642d1817d04a2 0xa4c003850b1522 0x2e7405e800f001a 0xa84000808d0112)))) (q (q (q (w 0x39a00cc0030026 0xfd459984c3059e 0x443b383b915aa 0x2c64d85d90662) (w 0xcbc3d185e70d92 0xa8400c807b0a02 0x1e245cd81e30026 0x224406487e70fe6)) (q (w 0x234405e888d110e 0xea433b8b9d1412 0x54000808d0112 0xba4003800d0526) (w 0x2e001800f012e 0x1a4c0dc8021045d 0x5c426802d0b16 0x40f682930782))) (q (q (w 0x26403d85ff018a 0x42c003835100da 0x225c005834f017a 0x160018089000a) (w 0x1274127851b143d 0x31ac68b88ad0cca 0xcbc2e985d90d92 0x31405c87a31022)) (q (w 0x1fe403d85010bfe 0x21041d48009110e 0xbac504888d0fce 0x264044808d0cee) (w 0x2f4085835100da 0x7b40028015069e 0x400380030016 0x6e2002c0030542)))))))) (q (q (w 0x29fc0eb874f04e6 0x28245fe88870b1a 0xee408f821f0cee 0x141608c230526) (w 0x2f4036809900f6 0x42c0f6834f06a2 0xea4046800b067a 0x1c2ff80030112)) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  intro h26 h32 h44 h50 h52 h58 h59 h61 h64 h90 h96 h106 h112 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,Z907,(R u1 Z1647 1),Z2607⟩,⟨⟨(R u71 Z301 71),Z3864,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1863,(R u50 Z2770 50)⟩,⟨⟨Z516,Z3962,Z516,Z516⟩,(R u121 Z1261 121),(R u57 Z2076 57),Z2897⟩,⟨⟨Z682,Z4067,Z682,Z682⟩,Z1460,(R u112 Z2359 112),Z3328⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,Z942,(R u50 Z1705 50),(R Z2646 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2813⟩,⟨⟨Z558,Z3982,Z558,Z558⟩,(R Z1345 u59 59),(R (R u106 Z2165 106) u108 108),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1488 26),(R u112 Z2413 112),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z992,Z1777,Z2700⟩,⟨⟨(R u65 Z409 65),Z3916,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1152 71),Z1952,Z2838⟩,⟨⟨(R Z602 u5 5),Z4008,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1377 26),(R (R Z2220 u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,(R u32 Z1538 32),(R u112 Z2471 112),Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3827,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,Z1812,(R Z2750 u125 125)⟩,⟨⟨Z481,Z3938,Z481,Z481⟩,(R Z1210 u96 96),(R u71 Z2000 71),Z2859⟩,⟨⟨(R u6 Z644 6),Z4029,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,(R Z2302 u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u26 Z847 26),(R Z4163 u126 126),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1578,(R u57 Z2503 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,Z919,Z1661,Z2623⟩,⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),Z1880,Z2783⟩,⟨⟨Z524,Z3970,Z524,Z524⟩,(R u26 Z1280 26),(R u57 Z2083 57),Z2902⟩,⟨⟨(R u7 Z695 7),Z4073,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R u112 (R u106 Z2368 106) 112),Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3733,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z949,(R u106 Z1724 106),Z2681⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u6 Z1923 6),Z2818⟩,⟨⟨Z570,Z3988,Z570,Z570⟩,Z1351,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u26 Z1494 26) 32),(R u112 Z2418 112),Z3408⟩⟩,⟨⟨⟨Z187,Z3786,Z187,Z187⟩,Z1001,Z1784,(R Z2725 u61 61)⟩,⟨⟨Z421,Z3922,Z421,Z421⟩,Z1158,(R u7 Z1968 7),Z2843⟩,⟨⟨Z613,(R Z4012 u126 126),Z613,Z613⟩,(R u32 Z1381 32),(R u44 Z2232 44),Z3211⟩,⟨⟨(R u1 Z804 1),(R Z4138 u126 126),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),(R u112 (R Z2483 u108 108) 112),Z3505⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3833,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1829,(R u50 Z2754 50)⟩,⟨⟨Z493,Z3943,Z493,Z493⟩,(R u57 (R u26 Z1220 26) 57),Z2011,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1422 u90 90) u96 96),(R Z2323 u125 125),Z3295⟩,⟨⟨(R u50 (R u26 Z860 26) 50),(R Z4167 u126 126),(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,(R Z1583 u96 96),(R u121 Z2528 121),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u65 Z1679 65),Z2632⟩,⟨⟨(R u71 Z313 71),Z3879,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1889,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z528,Z3974,Z528,Z528⟩,(R (R u26 Z1294 26) u58 58),(R u121 (R u106 Z2100 106) 121),Z2906⟩,⟨⟨(R u7 Z703 7),Z4078,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2398,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3743,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z972,Z1749,Z2691⟩,⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2823⟩,⟨⟨(R Z578 u108 108),Z3996,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1365,(R u44 Z2177 44),Z3096⟩,⟨⟨(R u32 Z745 32),Z4112,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u26 Z1500 26),Z2422,Z3422⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3801,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1013,Z1795,Z2730⟩,⟨⟨(R Z443 u42 42),Z3930,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u32 Z1174 32),(R u7 Z1976 7),Z2847⟩,⟨⟨Z622,Z4017,Z622,Z622⟩,(R u32 (R u26 Z1387 26) 32),Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4155,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1550,(R u112 (R Z2487 u108 108) 112),Z3512⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3840,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1057,Z1841,(R u50 Z2760 50)⟩,⟨⟨Z501,Z3949,Z501,Z501⟩,(R u57 Z1229 57),(R u112 Z2042 112),Z2888⟩,⟨⟨(R u70 Z667 70),Z4042,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R Z2328 u125 125),(R (R Z3312 u96 96) u126 126)⟩,⟨(R (R Z895 u90 90) u114 114),(R u32 Z1601 32),(R Z2537 u114 114),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,Z1687,(R Z2641 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3883,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2809⟩,⟨⟨Z538,Z3978,Z538,Z538⟩,Z1336,(R u121 Z2107 121),Z2910⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u26 Z1482 26) 32),(R u112 Z2409 112),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z981,Z1763,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z399 65),Z3910,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2834⟩,⟨⟨Z593,Z4004,Z593,Z593⟩,(R Z1373 u123 123),Z2209,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u112 Z769 112),Z4128,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1534,Z2434,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3817,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1030 u5 5),(R u44 Z1801 44),Z2742⟩,⟨⟨(R Z468 u90 90),Z3934,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1190,(R u71 Z1993 71),Z2854⟩,⟨⟨Z633,Z4023,Z633,Z633⟩,(R u26 Z1391 26),Z2287,Z3246⟩,⟨⟨(R u65 Z835 65),Z4159,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1572,(R u57 (R u50 Z2496 50) 57),Z3524⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3859,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1067 6),(R Z1850 u108 108),(R u50 Z2765 50)⟩,⟨⟨Z507,Z3955,Z507,Z507⟩,(R u121 Z1255 121),(R u112 Z2051 112),Z2892⟩,⟨⟨(R u70 Z674 70),(R Z4046 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1452 u61 61),(R (R Z2351 u42 42) u48 48),Z3320⟩,⟨Z900,(R (R u32 Z1611 32) u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,Z911,(R u1 Z1649 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1866,(R u50 Z2771 50)⟩,⟨⟨Z519,Z3967,Z519,Z519⟩,(R Z1263 u90 90),(R u57 Z2078 57),Z2899⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,Z1462,(R u106 Z2360 106),Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3718,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z945,(R Z1715 u42 42),Z2678⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2814⟩,⟨⟨Z564,Z3985,Z564,Z564⟩,(R Z1346 u59 59),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z726 71),Z4103,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R u112 Z2414 112),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z998,Z1778,Z2712⟩,⟨⟨(R u65 Z411 65),Z3919,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),Z1958,Z2839⟩,⟨⟨Z609,Z4009,Z609,Z609⟩,(R u26 Z1378 26),(R (R Z2221 u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4135,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1539 32),(R u112 Z2475 112),Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3828,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,(R u44 Z1814 44),(R Z2751 u125 125)⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,(R Z1213 u96 96),(R u71 Z2002 71),Z2863⟩,⟨⟨(R u6 Z647 6),(R Z4030 u126 126),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2304,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u50 (R u26 Z854 26) 50),Z4164,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1579,(R u57 Z2505 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u65 Z1670 65),Z2626⟩,⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1881,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z525,Z3971,Z525,Z525⟩,(R (R u26 Z1291 26) u58 58),(R u121 (R u106 Z2093 106) 121),Z2903⟩,⟨⟨(R u7 Z697 7),Z4074,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2382,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3735,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z950,(R u106 Z1730 106),Z2682⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2819⟩,⟨⟨(R Z575 u108 108),Z3991,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1353,Z2170,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4109,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1496 32),Z2419,Z3413⟩⟩,⟨⟨⟨Z188,Z3787,Z188,Z188⟩,Z1002,Z1786,(R Z2726 u61 61)⟩,⟨⟨(R u26 Z424 26),Z3927,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1163,(R u7 Z1971 7),Z2844⟩,⟨⟨Z616,Z4013,Z616,Z616⟩,(R u32 Z1382 32),(R u44 Z2233 44),Z3231⟩,⟨⟨(R u1 Z806 1),Z4139,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),(R u112 (R Z2484 u108 108) 112),Z3508⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3835,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1832,Z2755⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,(R u57 (R u26 Z1223 26) 57),Z2023,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4036,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1423 u90 90) u96 96),(R Z2325 u125 125),(R u112 Z3296 112)⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1584 u96 96),(R u121 Z2529 121),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u65 Z1681 65),Z2633⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3880,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1890,Z2806⟩,⟨⟨(R u44 Z531 44),(R Z3975 u126 126),(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R u26 Z1295 26) u58 58),(R u121 Z2102 121),Z2907⟩,⟨⟨(R u7 Z704 7),Z4080,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2399,Z3373⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,(R Z973 u52 52),Z1752,Z2692⟩,⟨⟨(R u1 Z386 1),Z3905,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2824⟩,⟨⟨(R Z579 u108 108),Z3997,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1370 u123 123),(R u44 Z2179 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z4123,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2424,Z3425⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3803,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1022,Z1798,Z2736⟩,⟨⟨(R u106 Z451 106),Z3931,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1178 32),(R u7 Z1978 7),Z2849⟩,⟨⟨Z625,Z4018,Z625,Z625⟩,(R u32 (R u26 Z1388 26) 32),Z2278,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4156 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1552,Z2488,Z3515⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3841,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1060 6),(R Z1846 u108 108),Z2761⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,(R u57 Z1231 57),Z2043,Z2889⟩,⟨⟨(R u70 Z668 70),Z4043,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2329,Z3317⟩,⟨(R (R Z896 u90 90) u114 114),(R u32 Z1608 32),(R u50 Z2548 50),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,Z1693,(R Z2642 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3884,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2810⟩,⟨⟨(R u44 Z540 44),Z3979,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1339,(R u121 Z2109 121),Z2911⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),(R u112 Z2410 112),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z983,Z1768,(R Z2696 u114 114)⟩,⟨⟨(R u65 Z402 65),Z3911,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2835⟩,⟨⟨Z596,Z4005,Z596,Z596⟩,(R Z1374 u123 123),Z2214,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u112 Z772 112),Z4129,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1535 32),(R u112 Z2464 112),Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3823,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1032,Z1803,Z2745⟩,⟨⟨Z474,(R Z3935 u126 126),Z474,Z474⟩,Z1193,(R u71 Z1994 71),Z2855⟩,⟨⟨(R u6 Z635 6),Z4026,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1392 32),(R Z2297 u61 61),Z3247⟩,⟨⟨(R u65 Z837 65),(R Z4160 u126 126),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1573,(R u57 (R u50 Z2497 50) 57),Z3534⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3860,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R Z1851 u108 108),(R u50 Z2766 50)⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,(R u121 Z1257 121),(R u112 Z2054 112),Z2893⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),(R (R Z2355 u42 42) u48 48),Z3321⟩,⟨Z902,(R (R u32 Z1612 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,Z913,(R u1 Z1653 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),Z1869,Z2777⟩,⟨⟨Z521,Z3968,Z521,Z521⟩,(R u26 Z1274 26),(R u57 Z2080 57),Z2900⟩,⟨⟨(R u7 Z691 7),Z4071,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R u106 Z2362 106),Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3719,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z947,Z1720,Z2679⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2815⟩,⟨⟨Z565,Z3986,Z565,Z565⟩,(R Z1347 u59 59),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z727 71),Z4104,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u26 Z1492 26) 32),(R u112 Z2415 112),Z3388⟩⟩,⟨⟨⟨Z161,Z3783,Z161,Z161⟩,Z999,Z1780,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z412 65),Z3920,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2840⟩,⟨⟨Z610,Z4010,Z610,Z610⟩,(R u26 Z1379 26),(R Z2222 u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z798 1),Z4136,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1540 32),(R u112 Z2477 112),Z3500⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3829,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,Z1826,(R Z2752 u125 125)⟩,⟨⟨Z486,Z3941,Z486,Z486⟩,(R Z1214 u96 96),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,Z2306,(R Z3262 u123 123)⟩,⟨⟨(R u26 Z856 26),(R Z4165 u126 126),(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1581 u96 96),(R u57 Z2506 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3627,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u65 Z1673 65),Z2627⟩,⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1884,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z526,Z3972,Z526,Z526⟩,(R (R u26 Z1292 26) u58 58),(R u121 (R u106 Z2096 106) 121),Z2904⟩,⟨⟨(R u7 Z700 7),(R Z4075 u126 126),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2394,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3737,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z951,(R Z1742 u114 114),Z2683⟩,⟨⟨(R u1 Z376 1),Z3902,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2820⟩,⟨⟨(R Z576 u108 108),Z3992,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1354,(R u44 Z2171 44),Z3052⟩,⟨⟨Z735,Z4110,Z735,Z735⟩,(R u32 Z1497 32),Z2420,Z3415⟩⟩,⟨⟨⟨Z189,Z3789,Z189,Z189⟩,Z1003,Z1789,Z2727⟩,⟨⟨(R u26 Z427 26),Z3928,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u32 Z1168 32),(R u7 Z1973 7),Z2845⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,Z1384,(R u44 Z2243 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4153,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,(R u112 Z2485 112),Z3509⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3837,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),Z1837,(R u50 Z2758 50)⟩,⟨⟨Z498,Z3945,Z498,Z498⟩,(R u57 (R u26 Z1225 26) 57),(R Z2033 u48 48),Z2886⟩,⟨⟨(R u70 Z661 70),Z4038,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u90 90) u96 96),(R Z2326 u125 125),(R u112 Z3298 112)⟩,⟨Z872,(R Z1585 u96 96),(R u121 Z2531 121),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,(R u65 Z1682 65),Z2636⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,(R u70 Z1099 70),Z1892,Z2807⟩,⟨⟨(R u44 Z534 44),(R Z3976 u126 126),(R u44 Z534 44),(R u44 Z534 44)⟩,Z1322,(R u121 Z2104 121),Z2908⟩,⟨⟨(R u7 Z706 7),Z4081,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2401,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3749,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z975 u52 52),Z1754,Z2693⟩,⟨⟨Z391,Z3906,Z391,Z391⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2829⟩,⟨⟨Z580,Z3998,Z580,Z580⟩,(R Z1371 u123 123),Z2183,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z761 u48 48),Z4126,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2425,Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3805,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1025 u5 5),Z1799,Z2738⟩,⟨⟨(R u106 Z454 106),Z3932,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 Z1181 32),(R u71 Z1988 71),Z2850⟩,⟨⟨(R Z627 u69 69),Z4020,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1389 26),Z2280,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z832 65),Z4157,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1553,(R u57 (R u50 Z2490 50) 57),Z3517⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1063 6),(R Z1847 u108 108),Z2762⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,(R u57 Z1232 57),(R u112 Z2045 112),Z2890⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),Z2337,Z3318⟩,⟨(R (R Z897 u90 90) u114 114),(R (R u32 Z1609 32) u64 64),(R u50 Z2560 50),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,Z937,(R u50 Z1696 50),(R Z2644 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3886,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1905,Z2811⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,Z1343,(R u106 Z2161 106),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z720 71),Z4087,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1486 26),(R u112 Z2411 112),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z984,Z1774,(R Z2697 u114 114)⟩,⟨⟨(R u65 Z405 65),Z3912,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u70 Z1950 70),Z2836⟩,⟨⟨Z599,Z4006,Z599,Z599⟩,Z1375,(R (R Z2217 u108 108) u123 123),Z3178⟩,⟨⟨(R u112 Z778 112),(R Z4130 u126 126),(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1536 32),(R u112 Z2469 112),Z3467⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3824,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1034,(R u44 Z1804 44),(R Z2747 u125 125)⟩,⟨⟨Z478,(R Z3936 u126 126),Z478,Z478⟩,Z1196,(R u71 Z1997 71),Z2856⟩,⟨⟨(R u6 Z638 6),Z4027,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1393 32),(R Z2299 u61 61),Z3257⟩,⟨⟨Z840,Z4161,Z840,Z840⟩,Z1575,(R u57 Z2499 57),Z3545⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3861,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),Z1852,Z2767⟩,⟨⟨Z512,Z3959,Z512,Z512⟩,(R u121 Z1258 121),Z2060,Z2894⟩,⟨⟨(R u70 Z677 70),Z4063,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R u112 (R u106 Z2356 106) 112),Z3322⟩,⟨Z903,(R (R u32 Z1613 32) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,Z916,(R u1 Z1659 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1079,(R Z1874 u5 5),Z2782⟩,⟨⟨Z522,Z3969,Z522,Z522⟩,(R u26 Z1277 26),(R u57 Z2081 57),Z2901⟩,⟨⟨(R u7 Z694 7),Z4072,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R u112 (R u106 Z2366 106) 112),Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3725,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z948,(R u106 Z1721 106),Z2680⟩,⟨⟨Z368,Z3899,Z368,Z368⟩,(R u7 Z1120 7),(R u6 Z1921 6),Z2817⟩,⟨⟨Z567,Z3987,Z567,Z567⟩,Z1350,(R (R u106 Z2168 106) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u26 Z1493 26) 32),(R u112 Z2416 112),Z3390⟩⟩,⟨⟨⟨Z163,Z3784,Z163,Z163⟩,Z1000,Z1783,(R Z2722 u61 61)⟩,⟨⟨Z417,Z3921,Z417,Z417⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2841⟩,⟨⟨Z612,(R Z4011 u126 126),Z612,Z612⟩,(R u32 Z1380 32),(R u44 Z2231 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4137,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1541 32),(R u112 (R Z2482 u108 108) 112),Z3501⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3830,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,Z1828,Z2753⟩,⟨⟨Z490,Z3942,Z490,Z490⟩,Z1216,(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4033,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2317,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u50 Z858 50),Z4166,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1582 u96 96),(R u121 Z2525 121),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,(R u65 Z1676 65),Z2630⟩,⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1886,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z527,Z3973,Z527,Z527⟩,(R (R u26 Z1293 26) u58 58),(R u121 (R u106 Z2098 106) 121),Z2905⟩,⟨⟨(R u7 Z701 7),Z4076,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2396,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3739,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z952,Z1746,Z2690⟩,⟨⟨(R u1 Z377 1),Z3903,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2821⟩,⟨⟨(R Z577 u108 108),Z3995,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1356,(R u44 Z2175 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,(R Z4111 u126 126),Z739,Z739⟩,(R u26 Z1499 26),Z2421,Z3417⟩⟩,⟨⟨⟨Z190,Z3792,Z190,Z190⟩,Z1004,Z1794,Z2729⟩,⟨⟨(R u26 Z433 26),Z3929,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u32 Z1172 32),(R u7 Z1974 7),Z2846⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,(R u32 (R u26 Z1386 26) 32),(R (R u44 (R Z2246 u42 42) 44) u48 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4154,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,(R u112 (R Z2486 u108 108) 112),Z3510⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1053 u69 69),Z1838,(R u50 Z2759 50)⟩,⟨⟨Z500,Z3946,Z500,Z500⟩,(R u57 (R u26 Z1226 26) 57),Z2038,Z2887⟩,⟨⟨(R u70 Z664 70),Z4039,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1427 u90 90) u96 96),(R Z2327 u125 125),(R u112 Z3307 112)⟩,⟨(R Z892 u90 90),(R u32 Z1589 32),(R u121 Z2532 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,Z931,(R u65 Z1685 65),Z2639⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3882,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1895,Z2808⟩,⟨⟨(R u44 Z537 44),Z3977,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1330,(R u121 Z2106 121),Z2909⟩,⟨⟨Z709,Z4084,Z709,Z709⟩,Z1481,(R Z2404 u48 48),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z977 u52 52),Z1760,(R Z2694 u114 114)⟩,⟨⟨(R u65 Z396 65),Z3909,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2833⟩,⟨⟨Z590,Z4003,Z590,Z590⟩,(R Z1372 u123 123),(R Z2196 u59 59),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z766,Z4127,Z766,Z766⟩,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2427,Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3806,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),Z1800,Z2739⟩,⟨⟨(R u106 Z460 106),Z3933,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1186,(R u71 Z1991 71),Z2853⟩,⟨⟨(R Z628 u69 69),Z4022,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1390 26),Z2283,Z3245⟩,⟨⟨(R u65 Z834 65),Z4158,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1571,(R u57 (R u50 Z2493 50) 57),Z3519⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3858,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1065 6),(R Z1849 u108 108),(R u50 Z2764 50)⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,(R u57 Z1235 57),Z2049,Z2891⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),Z2339,Z3319⟩,⟨Z898,(R (R u32 Z1610 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z939,(R u50 Z1699 50),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1912 6),Z2812⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,(R Z1344 u59 59),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z721 71),(R Z4088 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1487 26),(R u112 Z2412 112),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z985,Z1775,(R Z2699 u114 114)⟩,⟨⟨(R u65 Z408 65),Z3915,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),(R u70 Z1951 70),Z2837⟩,⟨⟨(R Z601 u5 5),Z4007,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1376 26) 32),(R (R Z2219 u108 108) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z786 u96 96),Z4131,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),(R u112 Z2470 112),Z3469⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3826,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,(R u44 Z1810 44),(R Z2748 u125 125)⟩,⟨⟨Z480,Z3937,Z480,Z480⟩,Z1202,(R u71 Z1999 71),Z2857⟩,⟨⟨(R u6 Z642 6),Z4028,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1394 32),(R Z2301 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z845,Z4162,Z845,Z845⟩,Z1576,(R u57 Z2502 57),Z3547⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3862,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),Z1860,Z2768⟩,⟨⟨Z513,Z3960,Z513,Z513⟩,(R u121 Z1260 121),Z2064,Z2896⟩,⟨⟨(R u70 Z679 70),Z4065,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R u112 Z2357 112),Z3325⟩,⟨Z905,(R u1 Z1644 1),Z2594,Z3596⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
