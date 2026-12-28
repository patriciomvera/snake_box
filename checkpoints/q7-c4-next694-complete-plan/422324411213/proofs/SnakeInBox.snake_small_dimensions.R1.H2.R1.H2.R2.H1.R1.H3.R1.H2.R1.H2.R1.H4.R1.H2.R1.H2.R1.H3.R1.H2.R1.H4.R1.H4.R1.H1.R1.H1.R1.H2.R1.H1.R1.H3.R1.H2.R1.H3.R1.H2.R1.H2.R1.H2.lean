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
private def s2002418 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228243499) (lf 5839151127) (lf 3244331)) (node (lf 1450129) (lf 466985) (lf 1053968771877191842) (lf 3473779)) (node (lf 981886983818403986) (lf 4228358193) (lf 62129856929839) (lf 16107044871)) (node (lf 56628540203047) (lf 129207314784459) (lf 210015244501054) (lf 128655343566906))) (node (node (lf 1613957) (lf 3288719401) (lf 8120770585) (lf 3359035)) (node (lf 1677893651) (lf 136351858360472) (lf 1071984270166769830) (lf 3473791)) (node (lf 6375612447) (lf 1613893) (lf 131407411994831) (lf 14362001425)) (node (lf 10920724719606218145828) (lf 6376005711) (lf 2105593) (lf 139652339056726))) (node (node (lf 630801) (lf 12550856883) (lf 14967070927) (lf 3342667)) (node (lf 100615985504407) (lf 499771) (lf 1117024664621220008) (lf 14630469637)) (node (lf 1318945) (lf 118211393167559) (lf 132507192107241) (lf 102264782405656)) (node (lf 10994736874783114616866) (lf 16040845519) (lf 3178765) (lf 10994736874783114616866))) (node (node (lf 1433745) (lf 105015777091735) (lf 17181687968) (lf 3408231)) (node (lf 828750302635278472) (lf 69823216705591) (lf 62129722712109) (lf 10201653272)) (node (lf 15235080355) (lf 110514274869385) (lf 25233924152) (lf 131952670539816)) (node (lf 3288703013) (lf 1761491) (lf 3277079) (lf 3288703013)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 47834326425623) (lf 3260721)) (node (lf 3422724115) (lf 8120639529) (lf 195720318304292) (lf 3408249)) (node (lf 2214830101) (lf 1441185969377509408) (lf 69826572574767) (lf 17046683655)) (node (lf 100616656707747) (lf 1679437) (lf 141304358887615) (lf 117661166649416))) (node (node (lf 319495) (lf 91882494582086001678942224) (lf 122610245001371) (lf 3375425)) (node (lf 10537312403) (lf 11584834534455804051482) (lf 132506789404841) (lf 1089543)) (node (lf 86441664369572614550798358) (lf 11953832472922519257092) (lf 140203773452495) (lf 15435874321)) (node (lf 128105521160359) (lf 6375989319) (lf 3187075) (lf 136354072559706))) (node (node (lf 1417361) (lf 12550824083) (lf 17114587351) (lf 3342673)) (node (lf 6715326495144419672198) (lf 12685107373) (lf 13355938164705535475754) (lf 15704342533)) (node (lf 10805829789) (lf 127008023109831) (lf 9445818464107210014928) (lf 126454038577176)) (node (lf 129205167038635) (lf 12396576851988690042896) (lf 3326221) (lf 129205167038635))) (node (node (lf 1695879) (lf 855785096552431766) (lf 843875) (lf 3391851)) (node (lf 50031738724379) (lf 105015911309487) (lf 16175177963) (lf 12214919222)) (node (lf 3020234789) (lf 128106595131529) (lf 17181909176) (lf 109963377180726)) (node (lf 15906218155) (lf 14698602707) (lf 3178785) (lf 15906218155)))) (node (node (node (lf 873787397950718084) (lf 11745452199) (lf 122060220809414) (lf 3473717)) (node (lf 10134659219) (lf 8120639513) (lf 1612349146651181126) (lf 3539321)) (node (lf 12684861595) (lf 5570617411) (lf 69826438291535) (lf 11274616849)) (node (lf 127005875314855) (lf 13758980293) (lf 140203706269886) (lf 131954818023496))) (node (node (lf 1368199) (lf 1466419) (lf 1826911) (lf 3522881)) (node (lf 47830433718291) (lf 103916399648939) (lf 136905372803273) (lf 11274616837)) (node (lf 14966595743) (lf 918844288368394372) (lf 9372026984762097385646) (lf 16107044881)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 3260675) (lf 136354877866086))) (node (node (lf 1679533) (lf 1387139474911428628) (lf 140202699612375) (lf 3342687)) (node (lf 1253401) (lf 4228341815) (lf 129207851638955) (lf 16643981317)) (node (lf 1335331) (lf 1646665) (lf 811059) (lf 139648178307096)) (node (lf 129205167022243) (lf 16174948553) (lf 3260687) (lf 129205167022243))) (node (node (lf 927837191354318982) (lf 3825655849) (lf 7181492323) (lf 3375473)) (node (lf 102815008792731) (lf 140200551866527) (lf 15906726061) (lf 13422878792)) (node (lf 94569074278532) (lf 1044949476249747592) (lf 2097388) (lf 128655075131446)) (node (lf 12684992677) (lf 14698569875) (lf 3227943) (lf 12684992677)))) (node (node (node (lf 565253) (lf 16040452263) (lf 999917328870719638) (lf 3408183)) (node (lf 14161207443) (lf 136901614297241) (lf 127008828350631) (lf 3359103)) (node (lf 846764701413228692) (lf 15235326147) (lf 140203907735783) (lf 12482723857)) (node (lf 127005875364007) (lf 15906480325) (lf 141304358969585) (lf 126458199326806))) (node (node (lf 7379382255801213173892) (lf 417811) (lf 69825364418639) (lf 3227975)) (node (lf 47832447049751) (lf 855787295844221082) (lf 1117024664621465800) (lf 12483338298)) (node (lf 12819095703) (lf 56630687883331) (lf 1657386792662171696) (lf 17046683665)) (node (lf 1400875) (lf 14966972619) (lf 3449251) (lf 139653681234026))) (node (node (lf 647185) (lf 11437260579666835947558) (lf 9371950412022486253726) (lf 3424613)) (node (lf 101715094462613) (lf 4228309023) (lf 1062978719843958954) (lf 1187847)) (node (lf 3422871587) (lf 44535120437257) (lf 1859763) (lf 117659019165736)) (node (lf 1417261) (lf 5839151171) (lf 3178773) (lf 1417261))) (node (node (lf 401425) (lf 3825655833) (lf 15504007363) (lf 3482023)) (node (lf 120409073901723) (lf 1144019321196298414) (lf 1957999) (lf 15435874311)) (node (lf 30239724216359) (lf 58829979607107) (lf 1933500) (lf 109963645616186)) (node (lf 3288719399) (lf 14094467220) (lf 3457321) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468971) (lf 6376054807) (lf 3260715)) (node (lf 1712273) (lf 466969) (lf 7315677221) (lf 3539315)) (node (lf 1286173) (lf 11806195463340117327904) (lf 69826572574823) (lf 16107233392)) (node (lf 88858040197222780681601030) (lf 129207314800843) (lf 1720444884026638398) (lf 131953878499386))) (node (node (lf 1105927) (lf 7583703087) (lf 189124053631000) (lf 3391803)) (node (lf 1946361877) (lf 1531963) (lf 1071983720075411622) (lf 3506559)) (node (lf 6375596059) (lf 4899512387) (lf 131407411994799) (lf 14362484822)) (node (lf 10920724715757726105608) (lf 7449747535) (lf 2105585) (lf 126458467762266))) (node (node (lf 368669) (lf 12282388643) (lf 17114587355) (lf 3457359)) (node (lf 118209782161559) (lf 4094124061) (lf 1925227) (lf 14630821978)) (node (lf 2214846489) (lf 127007486189767) (lf 132507192074449) (lf 109961363914776)) (node (lf 129204361732267) (lf 1712209) (lf 3195149) (lf 129204361732267))) (node (node (lf 1695889) (lf 855785096552530086) (lf 140752388227232) (lf 3424615)) (node (lf 828750302635262088) (lf 69823216705583) (lf 7315742797) (lf 11274616839)) (node (lf 8338730055520019054755) (lf 128107132035271) (lf 141303956185273) (lf 136350717116456)) (node (lf 11879686315) (lf 1794259) (lf 3195163) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 11879702699) (lf 12617996332616565440534) (lf 3375413)) (node (lf 1812127763) (lf 8120639513) (lf 195719646969892) (lf 3424633)) (node (lf 4093911069) (lf 1441184869865881632) (lf 69826438324327) (lf 17046757502)) (node (lf 127004935774371) (lf 5436448843) (lf 140754603065566) (lf 119860189937736))) (node (node (lf 581639) (lf 132503030849705) (lf 122060489244874) (lf 3408193)) (node (lf 10537345173) (lf 11584834533905444192282) (lf 136904835915977) (lf 1089553)) (node (lf 10805829787) (lf 13490495683) (lf 140203773452463) (lf 15436226662)) (node (lf 128105521160357) (lf 7449862223) (lf 3195139) (lf 139652607492186))) (node (node (lf 1679505) (lf 837769598262853778) (lf 14967038111) (lf 3424599)) (node (lf 7895918115861830975622) (lf 12685107357) (lf 13355929156955920744490) (lf 15704563818)) (node (lf 10805829785) (lf 7896134315035445444742) (lf 9445818464107209818288) (lf 128653061865496)) (node (lf 102816082649251) (lf 14027448521) (lf 3162383) (lf 102816082649251))) (node (node (lf 1433759) (lf 855784546461073558) (lf 876643) (lf 3441003)) (node (lf 50031738707987) (lf 105015911309471) (lf 132507057873101) (lf 12482723847)) (node (lf 335909) (lf 1044949476249747652) (lf 16712007864) (lf 117659958689846)) (node (lf 11879686309) (lf 14430134467) (lf 3211553) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 122060220809366) (lf 3506485)) (node (lf 10403094675) (lf 66524279021593) (lf 1612349146651181094) (lf 3187075)) (node (lf 10805813397) (lf 13356277955) (lf 132507192090855) (lf 11275477032)) (node (lf 100617059360931) (lf 15906480331) (lf 17249067257) (lf 136352864600136))) (node (node (lf 1630343) (lf 450611) (lf 69825364451415) (lf 3547567)) (node (lf 47830836387863) (lf 103916399648923) (lf 136905372803241) (lf 11275378728)) (node (lf 10671579287) (lf 1630279) (lf 1974385) (lf 16107315312)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 3293443) (lf 139653412798566))) (node (node (lf 918828892453732484) (lf 1387141673934684180) (lf 140202699612319) (lf 3514795)) (node (lf 18143619768341) (lf 4228341807) (lf 1071986469458690250) (lf 16644087928)) (node (lf 2617548835) (lf 4899528773) (lf 679987) (lf 100066832859176)) (node (lf 837765199746654370) (lf 8855378520966094717072) (lf 3293455) (lf 837765199746654370))) (node (node (lf 1187857) (lf 3825655833) (lf 6913024067) (lf 3408241)) (node (lf 120407194837147) (lf 140200551833775) (lf 16175177933) (lf 14362001415)) (node (lf 94569275629700) (lf 1044949476249731208) (lf 17181802684) (lf 131953610063926)) (node (lf 15906218149) (lf 14161584277) (lf 3309863) (lf 15906218149)))) (node (node (node (lf 1122437) (lf 16040583343) (lf 8120885321) (lf 3424567)) (node (lf 14161240211) (lf 136901614182553) (lf 1071984270166999238) (lf 3383707)) (node (lf 2214846491) (lf 13624729795) (lf 140203907735759) (lf 12483436602)) (node (lf 8486322024707295297670) (lf 1062963875027697860) (lf 17249067257) (lf 128657222615126))) (node (node (lf 7379454313395251101828) (lf 3959873587) (lf 69825364418591) (lf 3162443)) (node (lf 84023517438318590189256710) (lf 846779546229620890) (lf 1117024664621465768) (lf 13422862408)) (node (lf 14966579351) (lf 56630687948871) (lf 13577312605488510795824) (lf 17046839422)) (node (lf 58827831877675) (lf 16040714443) (lf 3482023) (lf 136355548954736))) (node (node (lf 385055) (lf 11437260579666835947542) (lf 17248690337) (lf 3457381)) (node (lf 88520954912905) (lf 8523341879) (lf 1071985919098699946) (lf 1105937)) (node (lf 11476967587) (lf 4899512329) (lf 1728691) (lf 119858042454056)) (node (lf 3288703019) (lf 5839151123) (lf 3195157) (lf 3288703019))) (node (node (lf 663569) (lf 8120639543) (lf 15504007331) (lf 3359091)) (node (lf 120409073868947) (lf 1144019321196298398) (lf 62129856929895) (lf 15436144742)) (node (lf 56628540153895) (lf 12175256455500821782594) (lf 2089087) (lf 117660227125306)) (node (lf 4228259887) (lf 14094467220) (lf 3522857) (lf 4228259887))))) (node (node (node (node (lf 1204359) (lf 4228243495) (lf 52232641470535) (lf 3309867)) (node (lf 1543675923) (lf 991289) (lf 6644342821) (lf 3252619)) (node (lf 2214830107) (lf 1441185969646010416) (lf 62129856897071) (lf 16643981319)) (node (lf 88859811084653856798556166) (lf 981897982156300482) (lf 1720444884026638398) (lf 136351925076026))) (node (node (lf 73735) (lf 7583703085) (lf 1794139) (lf 3440955)) (node (lf 10182728842672787832836) (lf 94902964506261946789871642) (lf 136905372803303) (lf 3539327)) (node (lf 6375596055) (lf 5167947843) (lf 140203773485263) (lf 14630469649)) (node (lf 10920724719606218145800) (lf 5302214727) (lf 17249018097) (lf 128657491050586))) (node (node (lf 9887797121271134814212) (lf 12282388627) (lf 14967070879) (lf 3178833)) (node (lf 118209782145171) (lf 499757) (lf 61030076801067) (lf 15435874309)) (node (lf 2214830105) (lf 127008023060679) (lf 141303419347177) (lf 117657945423896)) (node (lf 102815948431523) (lf 62127843434573) (lf 3244301) (lf 102815948431523))) (node (node (lf 1302663) (lf 855785096552530070) (lf 17181573280) (lf 3457383)) (node (lf 1269787) (lf 69823216672815) (lf 7315742765) (lf 11275395112)) (node (lf 1351717) (lf 128107132035269) (lf 17181909224) (lf 139649252048936)) (node (lf 11611234469) (lf 1728707) (lf 3277083) (lf 11611234469)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 122609976631447) (lf 3391797)) (node (lf 5570224147) (lf 3825541145) (lf 195720318058532) (lf 3449251)) (node (lf 10805813403) (lf 5033730115) (lf 61030076833871) (lf 10200743953)) (node (lf 100617059377319) (lf 5167996997) (lf 140754603065534) (lf 126457259802696))) (node (node (lf 1122439) (lf 797232803100295312) (lf 122060489244826) (lf 3440961)) (node (lf 702645114753925252) (lf 105016045559979) (lf 136904835915945) (lf 1187973)) (node (lf 10805829783) (lf 13758931139) (lf 8855513644349823500462) (lf 15704342545)) (node (lf 6789194545579406164104) (lf 100949364644900102929465414) (lf 3219847) (lf 128658296356966))) (node (node (lf 1417373) (lf 1387141674337452068) (lf 17114587343) (lf 3211609)) (node (lf 7896026202252887867526) (lf 103916332482716) (lf 131407546245291) (lf 16107044869)) (node (lf 10805813401) (lf 8486430125394151096454) (lf 9445818464106941382832) (lf 131951596797976)) (node (lf 129204361715875) (lf 14027432137) (lf 3211535) (lf 129204361715875))) (node (node (lf 1695903) (lf 1515577) (lf 811075) (lf 3457387)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 132507057873069) (lf 12483354682)) (node (lf 368677) (lf 936859236700815496) (lf 140754200363192) (lf 119858981978166)) (node (lf 12685025453) (lf 14430134419) (lf 3277089) (lf 12685025453)))) (node (node (node (lf 172037) (lf 16040452267) (lf 118211594469526) (lf 3522869)) (node (lf 12013707411) (lf 101717107875993) (lf 1612345298024710182) (lf 3219847)) (node (lf 12684894365) (lf 13624713411) (lf 140203907735787) (lf 12214255633)) (node (lf 127005338427555) (lf 14027432133) (lf 17249067249) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 483379) (lf 69825364451407) (lf 3178821)) (node (lf 47832447000599) (lf 103916399583387) (lf 132506789159081) (lf 12214902838)) (node (lf 12819095707) (lf 47834058006599) (lf 62129856946225) (lf 16643981329)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 3350935) (lf 131957099724906))) (node (node (lf 253969) (lf 1387141674337337364) (lf 140202699579599) (lf 3375461)) (node (lf 2214797333) (lf 4228341791) (lf 1071986469458690218) (lf 17046683653)) (node (lf 2885984291) (lf 40136939708425) (lf 203416228479026) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 1728595) (lf 3326223) (lf 1053937981860438178))) (node (node (lf 139273) (lf 8120639543) (lf 7181459523) (lf 3441009)) (node (lf 120409073885339) (lf 140200551833759) (lf 16175177901) (lf 14362402902)) (node (lf 1368103) (lf 58829979623499) (lf 2097340) (lf 136351656640566)) (node (lf 15906349229) (lf 1720516) (lf 3375401) (lf 15906349229)))) (node (node (node (lf 1220741) (lf 8781505959783715651750) (lf 5839069209) (lf 3473719)) (node (lf 7748434236364146507923) (lf 101717040758936) (lf 1071984270166999206) (lf 3408255)) (node (lf 2214846487) (lf 14161600707) (lf 140203907735727) (lf 13422362641)) (node (lf 1384489) (lf 1695823) (lf 17249067249) (lf 131955757547606))) (node (node (lf 237585) (lf 3691405347) (lf 12913148743045081579550) (lf 3195211)) (node (lf 100615582834835) (lf 855786745484361882) (lf 1080992019110232232) (lf 14362001413)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 1657386792661942320) (lf 92369177608216)) (node (lf 58827831861283) (lf 14966972615) (lf 3547567) (lf 139654083887216))) (node (node (lf 9961593105864873607174) (lf 11437233557518980268054) (lf 17181688016) (lf 3539301)) (node (lf 101715631349909) (lf 8523341871) (lf 1941613) (lf 1187975)) (node (lf 15235063971) (lf 114912455614661) (lf 15168323762) (lf 126455112319016)) (node (lf 3020251173) (lf 6107586627) (lf 3277077) (lf 3020251173))) (node (node (lf 1187977) (lf 31339772715033) (lf 15772442819) (lf 3391859)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 69826572574827) (lf 15704342535)) (node (lf 56628003266595) (lf 120410416455883) (lf 210015244632158) (lf 119859250413626)) (node (lf 7449485359) (lf 1605780) (lf 3162411) (lf 7449485359))))) (node (node (node (node (lf 1335431) (lf 7449468967) (lf 52232641470487) (lf 3178801)) (node (lf 1812111379) (lf 3825541145) (lf 195720318304324) (lf 3375481)) (node (lf 1946378261) (lf 1441185969646010400) (lf 69826572574799) (lf 16644104312)) (node (lf 88859811120685952352403462) (lf 1053955576194228418) (lf 141304358887647) (lf 139650460008506))) (node (node (lf 188423) (lf 7583703081) (lf 52232909905995) (lf 3350935)) (node (lf 10268876947) (lf 11584834534455804051498) (lf 132506789404873) (lf 1105925)) (node (lf 6375858207) (lf 5167980613) (lf 140203773485231) (lf 14630920282)) (node (lf 10920724719606218129416) (lf 6375989323) (lf 3162371) (lf 131956025983066))) (node (node (lf 1286289) (lf 12550824099) (lf 14967038159) (lf 3211601)) (node (lf 118209782210711) (lf 499741) (lf 13355938164705535475786) (lf 15436128358)) (node (lf 10625473221738958618640) (lf 127008023044291) (lf 132507057856721) (lf 119856968712216)) (node (lf 129204227498147) (lf 62127843434569) (lf 3260685) (lf 129204227498147))) (node (node (lf 1433735) (lf 828762948696850582) (lf 1859683) (lf 3539303)) (node (lf 50029859676187) (lf 69823216672799) (lf 7584194605) (lf 12214255623)) (node (lf 303139) (lf 114912455598217) (lf 140754200363192) (lf 102266795671606)) (node (lf 12684992683) (lf 1728659) (lf 3490079) (lf 12684992683)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 122609976533143) (lf 3424565)) (node (lf 82814444134824463330082835) (lf 8120639529) (lf 1892455) (lf 3473785)) (node (lf 10537361557) (lf 5033746499) (lf 69826438324303) (lf 10201735192)) (node (lf 127005338443943) (lf 5436448837) (lf 140754602934462) (lf 128656283091016))) (node (node (lf 1237127) (lf 1080961229026328720) (lf 120410617757850) (lf 3473729)) (node (lf 1237015) (lf 105016045559963) (lf 128108608430249) (lf 10201636888)) (node (lf 12819112095) (lf 13758963909) (lf 9372026984762365821102) (lf 15704662122)) (node (lf 8560118009301034123428) (lf 14027448523) (lf 3227907) (lf 131956831289446))) (node (node (lf 1679517) (lf 1387141674337452052) (lf 17114587295) (lf 3318163)) (node (lf 7896026205551422750854) (lf 1564735) (lf 131407411765419) (lf 16107217008)) (node (lf 725166411895472272) (lf 8486466157489704943750) (lf 811091) (lf 136349643374616)) (node (lf 129205167055019) (lf 16174948557) (lf 3244303) (lf 129205167055019))) (node (node (lf 1695919) (lf 466999) (lf 811043) (lf 3285391)) (node (lf 87421711769747) (lf 140200551866543) (lf 15906726093) (lf 13422362631)) (node (lf 95119098552483) (lf 1044945627757707400) (lf 17248919741) (lf 126456051843126)) (node (lf 15906250925) (lf 14698569923) (lf 3211559) (lf 15906250925)))) (node (node (node (lf 303109) (lf 12819226791) (lf 122060220711062) (lf 3359031)) (node (lf 10403111059) (lf 136901614297257) (lf 128108608643271) (lf 3416479)) (node (lf 12684861589) (lf 14161584323) (lf 132507192090831) (lf 12215001142)) (node (lf 127005875298467) (lf 15906513101) (lf 2105599) (lf 119861129461846))) (node (node (lf 110512261243017) (lf 417827) (lf 69825364451359) (lf 3162439)) (node (lf 47832446984211) (lf 855787295844221098) (lf 136904835670185) (lf 12482723845)) (node (lf 14966579355) (lf 56630687899719) (lf 1657386792662171728) (lf 16644186232)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 3416479) (lf 136355146301546))) (node (node (lf 385041) (lf 1499191) (lf 140202699579551) (lf 3391845)) (node (lf 88520954929301) (lf 8523341883) (lf 1071986469458493610) (lf 17046741118)) (node (lf 2886000675) (lf 5436416069) (lf 1859795) (lf 109962437656616)) (node (lf 1053944579064430763) (lf 6107619411) (lf 3490067) (lf 1053944579064430763))) (node (node (lf 270353) (lf 3825655849) (lf 15772475619) (lf 3457393)) (node (lf 120407194820755) (lf 860289795624386718) (lf 1080994218401956012) (lf 14630838362)) (node (lf 30239321546787) (lf 58829979639883) (lf 17181802684) (lf 139650191573046)) (node (lf 3288719403) (lf 1720468) (lf 3424553) (lf 3288719403)))) (node (node (node (lf 1351813) (lf 1450033) (lf 8120885273) (lf 3522871)) (node (lf 1220629) (lf 136351858475160) (lf 1044962122311188646) (lf 3441023)) (node (lf 4228128799) (lf 15235342531) (lf 140203773485287) (lf 13422960712)) (node (lf 26940786663461) (lf 5436465223) (lf 17249018097) (lf 136353804124246))) (node (node (lf 368657) (lf 3959840787) (lf 14967070935) (lf 3293515)) (node (lf 118207768879251) (lf 1548349) (lf 1117020816129196200) (lf 14362386518)) (node (lf 8191210140627843104918) (lf 127007083520195) (lf 1657386792527724592) (lf 100065759117336)) (node (lf 10994520702001000833058) (lf 16040714439) (lf 3383707) (lf 139654620758136))) (node (node (lf 1302673) (lf 101717107957911) (lf 14899871904) (lf 3359079)) (node (lf 720660063086346376) (lf 8523341855) (lf 7584194667) (lf 10200743943)) (node (lf 11476983971) (lf 128106595147973) (lf 2039929) (lf 128654135607336)) (node (lf 4094009387) (lf 6107586579) (lf 3227927) (lf 4094009387))) (node (node (lf 1319057) (lf 66524279136281) (lf 15772442787) (lf 3424627)) (node (lf 981871590655615122) (lf 1144019320927797406) (lf 62129856929871) (lf 15704580202)) (node (lf 56628540137507) (lf 120410282221763) (lf 210015244632126) (lf 126456320278586)) (node (lf 3154468903) (lf 1761367) (lf 3195179) (lf 3154468903))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10523e0c191093d 0xc5426947c38186 0x1a6c34347c58632 0x1f1e2aa85610cf6) (w 0x17323e4c5cd00b9 0xc02e85ab0d2a 0x5fe0bf81810f97 0x15fa0c0c3450821)) (q (w 0x15643e047cd85c2 0x13c427780528f83 0x17f434986448f9f 0x1f460b284888bfb) (w 0x17023e9c69b0c2d 0xc02285a70d26 0x169e2d380028fab 0x170a3ebc4fb0925))) (q (q (w 0x17342e1c0450b5a 0x7d41c980528b9b 0x1f3a3ecc4d509b6 0x11dc2ae47db8596) (w 0x1f7e0bd82588fbb 0x196a3f0c0b504b5 0x3ec216465b8b76 0x1f9604f82508fc7)) (q (w 0x1874332c6790cc9 0x1fa634b86888fcf 0x16542c547eb8cae 0xe4c2b847ed8a36) (w 0x1fc60e582bc8fdf 0x1fce1c981e900a5 0x162a3fac47b0021 0x86c03847f78b32)))) (q (q (q (w 0x11ac26f84c88ff3 0x1ff60e884da8ff7 0x1ffe29583bf00e1 0x18d23fcc3bf0ff1) (w 0x6fa400c63b0d26 0x34c12d480383ee 0x18a430d824f060e 0x1a7c2df85b90c16)) (q (w 0x104a314c2330d32 0x11b4001480587c2 0x15a22d6c5ad0b56 0x11a424448078b36) (w 0x202e34d865e9013 0x180e2f2866f0c05 0x1832406c5a50ac9 0x14642a647e98fd2))) (q (q (w 0x20461f08414901f 0x127a31cc6850c71 0x1a3434f4813868a 0x205e1998810902b) (w 0x94240cc3451021 0x188240dc017002a 0x1a142f846218b7e 0x2076234848a8be3)) (q (w 0x207e34485b70cae 0x2086345868d0ce9 0x1a62411c80b0d0d 0x209e34388258d36) (w 0x196c30848298afe 0x11a4128848b1057 0x20be2d08568905b 0x10b230ac5bd0c29))))) (q (q (q (q (w 0x13e424e483187c6 0x20d622484129067 0x16dc330483787c2 0x20ee3e9860a9073) (w 0xec42b283630699 0x118c209841707d6 0x19ea1b1c59b0892 0x20f62aa860b0d36)) (q (w 0x16022ddc5bb0bf1 0x15f22fcc5bf0d32 0x209c2c0483f8a0e 0x17e62fc860a9083) (w 0x15fa2f1c6950bc5 0x1582421c5810756 0x18b4422c5b90d16 0x1a2c346862c908f))) (q (q (w 0x212e34385609093 0x213e34c884d8b7e 0x16e434548518b02 0x1a2e19783f48b73) (w 0x15fa429c4b10ac9 0x140c4144855902a 0x13d402948298ac2 0x216634b865690af)) (q (w 0x15f242dc43f0825 0x1a5c306485d909e 0xe8e1d1857c90bf 0x1242430c85f0c55) (w 0x12942b248638666 0x219e10b807090cb 0x162a434c3450935 0x115622a886b8a52)))) (q (q (q (w 0x21b623485030925 0x1242437c4690929 0x21ce281887188d2 0x2072279c4f310ad) (w 0x163a00bc019002e 0x209432a48578892 0x17de34685f690eb 0x21ba2fdc5bd0bf5)) (q (w 0x197e42585bf0cbe 0x216a1a6c3130699 0x16d42ea43e987d2 0x175632885b580ba) (w 0x12421d1c3a10745 0x202c32a4651866e 0x212e11381a69017 0x1602325c68d0c95))) (q (q (w 0x1a6c32a485b85b6 0x21e6415825490ef 0x15aa43dc5150fed 0x9b42b4487d84da) (w 0x16dc344856090ff 0x220e16d857e9103 0x1832442c19704cd 0x13e442e460d9102)) (q (w 0x221e0c482669103 0x126a444c4f90af9 0x1fbc1c2488b8686 0x223e0c881b4911b) (w 0x122231dc6930c75 0x16a42d348919056 0x6d40c887168b4f 0x17062e080448b53)))))) (q (q (q (q (q (w 0x20c0408595101d 0x59426e8808901f 0x8d4160824c9127 0xb041834895850a) (w 0x28e051824e912f 0x96a44cc50b1105 0x173402e489b8466 0x16ae34a85aa8b9b)) (q (w 0x227623584df090d 0x227e12c88550c35 0x96a450c17b0929 0x229605a88a385a2) (w 0x96a453c50b0925 0x142c24848a98476 0x22b632a84889157 0x15c22dec5bd0c61))) (q (q (w 0x11ac24446318b2a 0x16dc32b8488915f 0x65c24f45b78d12 0x22c60cb84a28caf) (w 0x1f4136827f0b51 0x13f42be427f8102 0x22ce15f824c8b53 0x3fa45ac2270a71)) (q (w 0x89c0d2409b8136 0x22e60b58254916f 0x1b7435684790fe9 0x2c00684808feb) (w 0x16fc33d85549177 0x19ee16082a88b7f 0x22f638780c301c1 0x1a7c45fc68d0cc5)))) (q (q (q (w 0x186e346861a9183 0x216c12c88c38d3e 0x20e433e48c585b6 0x231e26e84869073) (w 0x2042cf84a50a99 0x21dc30b48c98106 0x232e0b5880890ef 0x2042466c32107f1)) (q (w 0x22f438b48cf8186 0x1f4136827b0522 0x13e42c648bd80fe 0x14e2469c2cf11a3) (w 0x2332468c2cf11a2 0x13742b948cd813e 0x8cc12648d5857e 0x1ff623f87fc91af))) (q (q (w 0x236627d84710921 0x158246dc16b0499 0x1a6c33848dd917a 0x1a6629b86718d32) (w 0x1a2434dc2850ac1 0x23861b6871e91bf 0x122a471c3e10301 0x1c4a472c32102ca)) (q (w 0x17213fc29304fe 0x137c45742938b9e 0x21c619b88708b9f 0x1042473c2d70afd) (w 0x168c23148e987c2 0x23b62cb846291d7 0x19da1acc359034d 0x140c24846778cf2))))) (q (q (q (q (w 0x23c60c5849c91df 0x23ce43988c10b01 0x23d638984b706e1 0x15542be88150cfd) (w 0xd3a40ac4690a06 0x18c1b883730656 0x23de041807d0dba 0x23e62ca85190b15)) (q (w 0x119c3fa88ef0e55 0x1cac23b872e91df 0xaf247dc50309fa 0x18cc30f44d189a2) (w 0x185e42686168c3f 0x1572319c68d0cb1 0xcdc47046598482 0x2136041807d0666))) (q (q (w 0x162a470c2270a7d 0x8d412648fd8b26 0x7401083fa91ff 0x7408b84f29203) (w 0x124440584869207 0x241618a83869017 0x172a483c82b0499 0x20e424845cb8d26)) (q (w 0x1eb241cc3370aaa 0x1062484c46908d6 0x241c46544198272 0x1c4c119826f02d6) (w 0xbb439584b30e2e 0x16642c688c90a9a 0x1592464c0830102 0x18c426e88c90a82)))) (q (q (q (w 0xb342cc8575057e 0x166402380490aea 0x18c61f083f6808f 0x232611a82330ecd) (w 0x241e2cc84490b15 0x242e01780331021 0x163c097813906c5 0x1464485807108ae)) (q (w 0x11c483851b0a3a 0x14742a640478b32 0xc4433422b8456 0x19f633e855486c7) (w 0x219e11d82d104b1 0x16642b2490784ee 0x13c02882cc9217 0x243e3f4824c921b))) (q (q (w 0xadc15d82eb0135 0x198a04dc2410aba 0x11ec32b466390aa 0xb9c21d85808caf) (w 0xbec03582f890ab 0x4443f7805285f3 0xbee418842b03ea 0x13da488c3e30aea)) (q (w 0x9aa489c04f009a 0xb841544915832e 0x64413149178476 0x18de34986369233) (w 0xaf415b81110fb1 0x246e23484928d27 0xdb22b6c4b70ad9 0x74415b491d8786))))))) (q (q (q (q (q (q (w 0x2486285857c923f 0xdca491c3cd08bd 0x56c0b84373806e 0x16ae2d5800282b7) (w 0x81e104820704b1 0x172104c1e903a9 0x13b402945cb8b96 0x1a5c33444eb89d6)) (q (w 0x183e346860e89db 0x19b2334c43108bd 0x9cc3f0466d8cf2 0x11dc29084d2924b) (w 0x19c42bf49278706 0x24ae12089189253 0x24120f1c1e3045d 0x7c0b849058722))) (q (q (w 0xcc6010833082e3 0x5ca0cdc0310335 0x2041174173803e 0x33e01780ce845f) (w 0x32a066c02f0199 0xbc06440cb805e 0x1fe601987f88193 0xe20edc1db1005)) (q (w 0x1fc0a74039805a 0x8b6040822c829f 0xf4a056c01d0159 0xb401d43d38106) (w 0xd2e019834a8077 0xd321a7c033069d 0x2040f1434d8066 0x56e0f2815a83c7)))) (q (q (q (w 0xca20f2c07b0791 0xac19e40198032 0x61e01481868653 0x6120c1c0290305) (w 0x5405241858052 0x29603b8146802b 0x2ea0a3c0790451 0xcc3ff40bb804e)) (q (w 0xcf612189148453 0x5fa1e4c29b0ad9 0x11a4405417f8052 0x9ce13986288adb) (w 0xa2d7c5af0005 0x16cc00145b18b62 0x16ce2e380448007 0x1122e2c5c50089))) (q (q (w 0x174402e40458b92 0x1762e9805c8b8f 0x4a2047c5d7011d 0x190c1d641298bce) (w 0x17263408554875b 0x15522e8c67f0aa9 0x19e41d645558d06 0x23e329808e875b)) (q (w 0x188a094c6530251 0x1a5c33e45d38d2e 0x174634685d08baf 0x17fa2edc6950bb5) (w 0x1a5431e45e78d2a 0x177e34285de8bff 0x18222d7c6850b5d 0x19bc2d846098cde))))) (q (q (q (q (w 0x16ce33785b28b63 0x18fa2e3c66f0b8d 0x193c00146238c9e 0x176327805c8007) (w 0x42022c6270089 0x1a4008402f805e 0x189e353801080d3 0x42011c0230021)) (q (w 0xc4008402d805a 0xce01980108063 0x42032c0650021 0x1b6c008406780ce) (w 0x18f636e80108c53 0x4231fc6f70021 0x1b9400846438dda 0x194e37d80108c9f))) (q (q (w 0x42337c6e10021 0x1bfc00846798de2 0x19fe38580108cfb 0x42340c7070021) (w 0x1bd400846838dd2 0x4638180108d0b 0x1c2002c00500e1 0x240384007800e)) (q (w 0xe600d80388013 0x78a01dc01b0075 0x7c0ad40718416 0x4e0098626803f) (w 0xb2011c6a90045 0x1aac314401b8036 0x56e356863c805b 0x190a0f1c6c30c7d)))) (q (q (q (w 0x1acc327420b8d72 0x18a636386528c4f 0x19e231ec6af0cdd 0x1b2c33e463f8d76) (w 0x193e36b867e8c87 0x1a0a329c6d30d01 0x1afc342466f8d6a 0x4636780108cf3)) (q (w 0x19f611a828111b5 0x121a33fc4ab0ad5 0xc4251468188ce 0x31413246838066) (w 0x1d1c05a876c8d0b 0xee03e803a8d1b 0x32a34ac32f06d9 0x11f42ae46978276))) (q (q (w 0xb842c046a787ca 0x1aae23584868d53 0x3f2356c85b0ecd 0x13ec26346af826e) (w 0x1ad616b85808d67 0x11c445346ad8d5a 0x1aee1de834e8d73 0x1afe019802f0829)) (q (w 0x128a361c4eb09a5 0x8640b146c7832a 0x4dc07f46cb842a 0x1a4e0e886928d9f) (w 0x9620e1c1c309ad 0xb0433e46d38476 0xa2413a87528cfb 0xb5c2fc867c8daf)))))) (q (q (q (q (q (w 0x1e6c28f87988db7 0x175c23487988dbb 0x1b9623485d68dc3 0xa4a374c5d70d39) (w 0x1c0f145df8bbe 0x78e3938009000a 0x1f52376c4ab0ac9 0xa642b446f181d6)) (q (w 0x542d885dc8deb 0x1bee1df834a8def 0xc1237fc2e104b5 0x1a92381c2270502) (w 0x5ec35c47078b7a 0x1c9e06182648e17 0x1eea3eac2270609 0x2172381c7630e06))) (q (q (w 0xf742eb47ff8a16 0x30c20943dd88ea 0x942405c3e11007 0x216442f848b119a) (w 0x1ca437c85cc914f 0x175c1ef85ae8e53 0x20ec33e43dd87ba 0x233628187cc87bf)) (q (w 0x1aba48ac3e307ed 0x14c3f7842f0126 0x24044888915022e 0x15d42b881f507c6) (w 0x1fbe1dc89048d5f 0xbee2ba82fb0ae1 0x23fa480c16b0919 0x1322488c16b0c1a)))) (q (q (q (w 0x1401844e389c6 0x71c26a492d8012 0x180c0e0492f88fe 0xf542df460381da) (w 0x81c2ef80ba9263 0x16e431245df84b6 0x24d607282a89267 0x69a49bc46b0f6d)) (q (w 0x24b249cc07500f2 0x105249dc1970692 0x16fc456493d868a 0x24fe1688776915b) (w 0x7022d6c46f0b59 0xa2448844c5898a 0x250600386529223 0x3b24a1c0070c4d))) (q (q (w 0xf841fc49458bc6 0x1bfe11d86fe928f 0x28e11a82c30145 0xb0e3e485e70381) (w 0x252608780930159 0x94014816b0345 0x25362e385ec9297 0x15724a7c137085d)) (q (w 0x253c215495188fe 0x254e1db8386929f 0x2556189835f0661 0x10ba4abc4690ba1) (w 0x183c12749598722 0x25364a680a492b7 0xcc24aec3e107e9 0x258618a895f8722))))) (q (q (q (q (w 0x12942b5496387ea 0x1c0e160870292cb 0x1c0a4b3c2c10fa9 0x217c348862b0ac2) (w 0xb5c140867d0c2a 0x1c1e38385808e07 0x11924b3c2d712ce 0x11432449698786)) (q (w 0x11c42eb404583ca 0x25ae27e857e8c93 0x25b603f808308c9 0x7600e802107f9) (w 0x15fa010c16b1271 0xb8e17189398a12 0x25be03d80790a79 0x16a24b8c65b0b91))) (q (q (w 0xb0a43ac89d10ea 0xaa40b3816d0246 0x217c2e98895054e 0xb0411a85610d12) (w 0xb8c2bf884309fa 0xa1416b884f0b02 0x1c4437187630ec2 0x140c3d642c38e06)) (q (w 0x173a171c57d0b52 0xa044b345cf82d6 0x10f62ea843c8e07 0x173a2eac6330b9d) (w 0xb324b3c6110cb6 0x15d408a897383ea 0x10c415184610ae2 0xd941e949758b42)))) (q (q (q (w 0x11841d983950aca 0xece2d083fd08ca 0x93c183809f0282 0x1a942de869f0c1e) (w 0xb0416b82350b02 0xb0c4ba85a110fe 0x3ac07480148587 0x5540ee81c090ff)) (q (w 0x1fa63f4824e83bb 0x2b24bac5a30ae9 0xc841fa49778122 0x108420e879e92f3) (w 0x10541de834c92f7 0x144e289849c92fb 0x25fe0038009005d 0x1f5a4c0c32f12b9))) (q (q (w 0x8e412747d788e2 0x49c3e449838142 0x11e423d8642930b 0x26264b88486930f) (w 0xada00cc38d0031 0x45c1d9498b85da 0x4c40a743b3822a 0xe5c4c6c45d08ca)) (q (w 0x15d40fa83b300a6 0x154412643b38ae2 0x173a4c8c489131f 0x19ca4b8c46b12e2) (w 0x121c4c9c8b510b2 0x121a4cac46b09fa 0x265e233855712f2 0x26660ff8157037d)))))))) (q (q (q (q (q (q (q (w 0x15824cdc12b08bd 0xaea4cec5371042 0xf44232499f83d2 0x268e1e883709343) (w 0xb24165839900a5 0x1abc2ba89a58ae2 0x22be0b688ae8d5f 0x15a24d3c3b9085d)) (q (w 0x11bc2d349a98536 0x11343f649ab88da 0x16de2db8560935b 0xb6c12c49af82d6) (w 0x26ce0e784d49363 0xb9617282070afd 0x81e11182070a71 0x26d6343882510b5))) (q (q (w 0x162a4dbc5970b1d 0x42c18249b98b2e 0x9b40d6410b8612 0x26f630f825c9377) (w 0xfea4dfc30d06f5 0x4942c043fb87c6 0x10f2092c2e704b6 0x15aa173c5811086)) (q (w 0xb4444b443d895a 0x2e412d489784de 0x2706119826f05b2 0x1862462c4331189) (w 0xbbc15e46e58dca 0x86c17f49c3839e 0x271e0e782bc938b 0xb1412681e10609)))) (q (q (q (w 0x27262d2886483c3 0x81610281f90609 0x8ba1f4c0c307d1 0x4842c0422f841e) (w 0xf042694121823e 0x247431f49cb8856 0x27362ca858e923b 0x122a4e7c4330b01)) (q (w 0x15fa4e8c32308da 0x10cc2d449d38a16 0x275e09980ca93ab 0x16324ecc5950b19) (w 0x148c4d949db8a3e 0x12cc40649b388ee 0x277e2cb857093bb 0x278621d82df0b05))) (q (q (w 0x1afa4f1c4770945 0x1a0c31449e58ab6 0x15d24f3c4f90a06 0xd5c48e49e98b2e) (w 0x19dc24385370642 0x6c34f86a10c66 0x19ba1abc01d0066 0xbc136826905b6)) (q (w 0x13f42bf82cf0062 0xf7248ec01d0c86 0x16ac1bd81db047e 0x1f2414986410c0a) (w 0xc3410085b500ba 0x1fec29c8155071e 0x19dc2448487098e 0x1a3c1d1885909da))))) (q (q (q (q (w 0x24742b0899d0d12 0xd5c2d4857f024e 0x8c016801308d6 0x4432184fd09ba) (w 0x8e1d089848027 0x9d4119890f0ac1 0x80600e89e6805b 0x3f211fc5a30ae1)) (q (w 0xa1412743578222 0x8c615f8231013e 0xfdc118885f11bd 0x16842bc86530ab6) (w 0x744f242318ae2 0x156c34584f686f7 0x165c32743dd83ea 0x10cc2be40138026))) (q (q (w 0x190620d863e8b6b 0x15d420f85a10ca5 0xfdc05581170c7a 0x742ad86bf0cf2) (w 0x1684009865291bf 0x13cc3e783dd0aea 0xfd41cc833111be 0x74118855b02b6)) (q (w 0x8c61cc83308027 0x1f3a1eec01d0fb5 0x743ec47cf803a 0x14e00e80528fb3) (w 0x13ca3edc01d0fe5 0x7427544f3803a 0x1a0e00e868289d7 0x1afa019c01d0065)))) (q (q (q (w 0x7401846bf803a 0x1a600e80688063 0x192017c01d005d 0x743614065803a) (w 0x19e00e80668d87 0x24b2349c01d0d25 0x7449d47f3803a 0xbee00e82fa91bf)) (q (w 0x25fa1d9c01d0765 0x744d2490f803a 0x7600e86ae923b 0x962357c2250b99) (w 0x18f2496c23304de 0x1c3c0038009000a 0xf8c4d388308c7b 0x15843f5889c9277))) (q (q (w 0x120e241898e92ff 0x126c19f81970065 0x7f43e44985893a 0x26962bf88430242) (w 0x1c00280090cdd 0x63c24e49a78e2e 0x279e1e8845c93cb 0x15d42b882cb09e5)) (q (w 0x1584410853893d7 0x7ec49c4821844e 0x24e60e884d883f7 0x131a4afc7c512bd) (w 0x224433e49ed89be 0x17cc0c149ef82d6 0x278419d82dd00ba 0x21b4439819d0b06)))))) (q (q (q (q (q (w 0x1ccc25d84310a06 0x1fc03985a308be 0x199424786d90106 0x59c34388250d1e) (w 0x1c7c19083710916 0xccc19b884d05b6 0x10c428188730b06 0x1f42d1845f0e66)) (q (w 0x2164234808300fe 0x209434786650d12 0x1ce34d855f0d0e 0x1b66245855104a1) (w 0x1c4c257818b0361 0x56c36c816502d6 0x27c05383210656 0x1f4142891507ea))) (q (q (w 0x1a2442f88590102 0x20c22f845907c6 0x15ec031805f00fe 0x107c20d870f0e3e) (w 0x25b2031c3ff0d36 0xa24389407380e6 0x33c0ad8197036a 0x1c3c07080e30122)) (q (w 0x1f402f826d04fe 0x19a2067c08100fe 0x1caa071c08300fe 0x273a031c07300c6) (w 0xbfa039c3d70dd2 0x1c4c15b81b10322 0xa1416089af0e36 0x167c2ca85450e6e)))) (q (q (q (w 0x15d42bc84dd09ee 0x20403e805f0096 0x7542ac8467057e 0x11ec0b8847700c2) (w 0xc64118405f8092 0x75618c833080c3 0x15f213fc0fb085d 0x16944b6471f91f6)) (q (w 0x23d619988f4909b 0x22fc33b88ef116a 0x38c2d4869f0d42 0xc64198808300fa) (w 0x137c025855707ea 0x23be426873309f6 0x22ec47785930e75 0x22ee395896d0e5e))) (q (q (w 0x1b64439816b11e9 0x18cc30788bf0506 0x1cec071871f0d3e 0x56c053870f0b26) (w 0x1f439588bb08fe 0x27c190896d0106 0xcc4426873307ee 0x12c2ab83f50632)) (q (w 0x173c0b5887881c7 0x126402f81b10e26 0x1cbc1b8826d02e2 0x11dc23d84ab0cfe) (w 0x2134399833101c6 0xfd41fb8319013e 0x20403e80490096 0x95202fc5570106))))) (q (q (q (q (w 0x16744b640e3857e 0x16762ab83f48933 0x1cca36cc7eb0915 0x23dc40780cf12fe) (w 0x16740ea83190642 0x18c39d83ff0096 0x2272067c05f0e6e 0x129c344873310b2)) (q (w 0x16740ea83210d36 0x33c02f87370096 0x12ec4dd897e8e3f 0x1cdc040807d0e66) (w 0x58424c87eb80be 0x33c38f848102ba 0x17c39b80630e76 0x1cbc2ce83190642))) (q (q (w 0x121c26e823e819f 0x12662ce832108ce 0x1a3c38fc2890ac1 0x12d438984990cb6) (w 0x56c0ae81610fd6 0xd7c40880910fea 0xc64190805f0e6e 0xfdc025859d03aa)) (q (w 0x33c391872f0aae 0x13e42ca854c82bb 0x20445584910e76 0x237224cc4670106) (w 0xccc24c86650d1e 0x1f41b883450e56 0x12c2ce81d50106 0x15b224cc05f0e6e)))) (q (q (q (w 0x126439984fb09be 0xdc419983450e56 0x1f4067872302ba 0x16740ea83210106) (w 0x6c2067c72f0096 0xccc1af865f02ea 0x12c0ea808100fa 0x5ac389804902e2)) (q (w 0x158434488590916 0xc84053870f0516 0x17c39b84770e56 0x33c23f815b08ce) (w 0x155c1fb859d0632 0x9ac0d482648093 0x18c39d82ed0103 0x1241b888110e46))) (q (q (w 0x8d4119871b0e2e 0x15e438982bf049e 0x121c24584dd02d6 0x1584344885910be) (w 0x244053870f0516 0x27c067847f02b6 0xc8418c81d507ee 0x20c03e804b0b3a)) (q (w 0x1cdc2ac855708ce 0xafc182404980be 0x12e26e85350af2 0x904024840d0ab9) (w 0x682024c2d70e36 0x1c4c02fc22702d6 0x12413581750322 0x140c38d872b0482))))))) (q (q (q (q (q (q (w 0x15f438b82cf05ae 0x16ec412885b0b02 0x22f42b0868f0d0e 0x1fc22f80630e46) (w 0x12639d87330106 0x2102031c8d10609 0xb6c3f0407d85ae 0x20c3348048819f)) (q (w 0x168439b859700fe 0x239a024c96d0b46 0xeac29b407f89fa 0xa3442540838742) (w 0xfc43f1415b806a 0x6a611186ae82bb 0x93a206c53109a9 0xa1442244998466))) (q (q (w 0x153627485708a6b 0x22d22cec3ed0ab9 0x124a32fc4fd1252 0xb6c234817b0cc6) (w 0x19a616f85808cc7 0x2b20c3c5ef030d 0x8cc49246af801a 0xfdc1f283308e1f)) (q (w 0x54c244471387fa 0x8cc12e471788de 0x1c6e19583f484bb 0x1c8e42c885f1321) (w 0x98a395c2d11151 0x218c1b6472f8312 0x1cde4de86668e67 0x24b239dc1751065)))) (q (q (q (w 0x2c05647e185b6 0x9041768262815b 0xd414681a68fc7 0xa3613788d6834f) (w 0xd8a3f5c0070fe5 0x1c34143638092 0x1a0e02480050012 0x1a0a3f9c09713ad)) (q (w 0x2431447f59116 0x203e0248007000a 0x262a419c477130d 0xc3400c48458482) (w 0xc3628f89e28033 0x1b1a425c47f1271 0x1ec01146c788f6 0x213623888aa8047))) (q (q (w 0x1ca2431c46b13d9 0xa244d747298d8a 0x124087805290f3 0x1a1612286849117) (w 0x33a454c4e5115d 0x137c4ca40cf84f2 0x22be0ce82c29157 0x104a3f5c0490fd5)) (q (w 0x8643f540c7818e 0x22ee09c87f88433 0x163245ec21b0a59 0x14942c548d18a4e) (w 0x234617988d091af 0x243a46ec469090d 0x162a477c049000a 0x23d6024858f1176))))) (q (q (q (q (w 0x1d4a47bc13905ed 0x1d5247dc26f0502 0x9bc451490f82d6 0x15b619b856c9147) (w 0x24962eb869d0b09 0x1322494c3331099 0x166c2c7496d8372 0x262e1e9845c930f)) (q (w 0x81a4cac27b0ac1 0x26be2e085cb0466 0x23a24ddc825139d 0x53a1a0c4470682) (w 0x12bc40949bd8226 0xedc18d83849027 0x11fc10981d293af 0x82a0e9c4d309ae))) (q (q (w 0x12400380050012 0x27b616d858293c3 0x9640d083010499 0x19743e985fb0c2a) (w 0x11a40b5848b0caa 0x322180c27102f6 0x22ec24e40c98122 0x22ee0248267093e)) (q (w 0x250e02480091285 0x27c602487cf09a9 0x214a2edc5db0bd5 0xb6c3de49f38b4a) (w 0x163410c826a93eb 0x124004894093ef 0x27e614a87269283 0x12824fdc1f102e1)))) (q (q (q (w 0x1400480070066 0xf72250c0490fd6 0x1243e743dd8092 0x1f6602487d88f9f) (w 0x1fe2029c04900a5 0x12401c47f98092 0x1f6e02487da8073 0x13ca114c0490451)) (q (w 0x12448144f38092 0x13ae02484ea9207 0x12004c0490011 0x12400340058092) (w 0x1b0e02486c2800f 0x237a349c0490d25 0x12417d48df8092 0xece02483b285f7))) (q (q (w 0x7248ec0491239 0x1244f5401d8092 0x27ae05383f68093 0x136410a85171285) (w 0x11fc313451789a6 0xada23ec51708fa 0x4d428bc2c9038a 0x26c24fec0ff00a6)) (q (w 0x27fe13b823d02ee 0x14a42c883bd0945 0x168c0244a018aae 0x1fec502c79d1407) (w 0x19e40e8879b0372 0x281e1f083e707ca 0x13b450384fd1409 0x7443cd869b0d12)))))) (q (q (q (q (q (w 0xf841f383e50cf2 0x16542e7879c940b 0x1daa503c4f90b1a 0x281c1768a098466) (w 0xf9433c81d10f36 0x1a5a503c3e107ce 0x1f8c2c8826b052a 0x281c3ac8a0905da)) (q (w 0x1a2442c855b09f2 0x16fc50287a102be 0x11ac34d868707aa 0xf9433c81d10f36) (w 0x1220afc3e107ce 0x57c3fd46978b2a 0x1a2427686970f3a 0x7443cd81b90d36))) (q (q (w 0x1e841f383e50cf2 0x26ba0afc3e1140a 0x93c12d8109023a 0x14c11283890466) (w 0xb2c1648307060a 0x1c1ce89e9057e 0xbb417882ef0ed6 0x1c8437986bd059e)) (q (w 0xa141f383e50cf2 0x1a3c33b868910be 0x1a442de86870fa6 0xe761f0879d0d36) (w 0xaf416586cf136d 0xf8c1f3839d056e 0x1daa1cec15f0ab6 0x4cc0b2826b005a)))) (q (q (q (w 0xadc15e8163057e 0x1c48d858902ea 0x149c29286dd111a 0x1e6c26a884b09f2) (w 0x1e741ce84dd09be 0x19e41f1855b0aae 0x1a3c33283e707ca 0x1a5c1f0815f0d36)) (q (w 0x1b1c0cb82fe873b 0x1e643fe89d70946 0x13e427e85030f36 0xb3c07f857f009e) (w 0x155c15d82b7026a 0xf9c1f286790ab6 0xf843ce83e30f42 0x155c1ee84d48b13))) (q (q (w 0x1f242f381da8d7b 0x10dc21a853903ee 0x137c2d484fd0992 0xb6c3b545e788d6) (w 0x4cc298833d0d8f 0x44407f806d00d6 0x13e42bf82cf057a 0x16242f3879b0d7a)) (q (w 0xe743d08a030f3a 0x1c84379855b02be 0x19e40a883e30f2e 0xa8c1f083e707ca) (w 0x1a3c33b868909da 0x57e34d8687104a 0xb2c1cec2c900a5 0x1dac3e9892c8b13))))) (q (q (q (q (w 0xb0c2b081890d0e 0x179e142817505ae 0xb5c2b08933054d 0x1b3e295858c8d7b) (w 0x1a7a3e3c4710f8d 0x62c37047e38a6a 0x24442b087590d12 0x189415346e1846a)) (q (w 0x27643d082d70a6a 0x6e40eb86cb0426 0x8d42ad855702c6 0x22520ebc77b0582) (w 0x1b840eb81651122 0xa143cd846b07aa 0xf9433c877b0582 0x13d426e815f07ce))) (q (q (w 0x75e1f0823f09d2 0x594142860d1129 0x13d61f0815f0ef6 0xc3424e84af0695) (w 0x1e643cd86dd1402 0x175c167846908d6 0x1d643128689054e 0x6e448885350ac2)) (q (w 0xa1416086e102c6 0x156c1ea8557046a 0x1dec1f383e50cf2 0xc3627a83e102be) (w 0x179c35e81b902c5 0x1e8411a82850582 0x19e42ad8557061a 0x57c3bd83e707ca)))) (q (q (q (w 0x57e27a83e103ae 0x127a0e6c1cd000d 0xeca0ebc49d0df6 0x57c3cf82c30536) (w 0x11a441e430d87c2 0x1d643cc84f58cfa 0x159418684b3094a 0xf840af879f07aa)) (q (w 0x57c3cf85a1046a 0x20bc3cf430d87c2 0xc3618683e102be 0x1cfa2f3c4b11215) (w 0x215a148c29104f6 0x2184126460d8b2e 0xe0402946bd860a 0x1b76418842b01ea))) (q (q (w 0xba370c19104cd 0x117a37dc47b08f2 0x1cfe027811307a6 0x2400280070cf1) (w 0x1ff608a814e8cf3 0x23ba417c96d056d 0x193a41ec5230a42 0xf4a430c0050012)) (q (w 0x128a446c465088e 0xd1c0194891868e 0x24ce22689b89217 0x25b6257833f0f81) (w 0x27620c6c18d04d1 0x1fe420b49af8a3a 0x173c26f899293b3 0xbd422785909403))))))))) (q (q (q (q (q (q (q (q (w 0x9141218012940b 0x1f5614787d4940f 0x1642378c0e90de1 0x24142174a098a3e) (w 0x1192505c3e31276 0x1c4304a0d872a 0x283e225844710c3 0x284648d88230ac1)) (q (w 0x68e0b582810345 0x1b0e02983810d85 0x269a509c17f04b1 0x2856136827504ce) (w 0x140c27e88330c51 0xabc2bc42018402 0x28661f1842d142f 0x117250dc27b12fd))) (q (q (w 0x16242bc4a1d86ca 0x1e7444e879a943f 0xf8c220842a9443 0x1eec23588789447) (w 0x2862512c7b50ec2 0x286649d8a230852 0x1d42511c2470ab9 0x8cc1804a27883a)) (q (w 0x1b6636c85608603 0x24ea514c47b1445 0x2c198804f01fa 0x28ae0368a19001e) (w 0x117a516c10f01f9 0x24ec07e810d0882 0x28ac1b2806d0016 0x84c26a493b9432)))) (q (q (q (w 0x286c3bb4a198436 0x1efc50dc7b90f7a 0x28be14885609457 0x28620e5c1cb02c5) (w 0x106c3d04a3188fe 0x28b41fb4a338f2a 0x1ac1f1800b1416 0x4d44184a359462)) (q (w 0x10743a74a37827a 0x1a51cc7930f3e 0x28d649d8a37146a 0x28d450bca171415) (w 0x24ec51b80071462 0x28b60498a2c9277 0x22763dc889d0f79 0x28c6142826f0ee9))) (q (q (w 0x245251ac0050021 0x28ee5058135145a 0x1e043c2897f0f05 0xd2e189834a947b) (w 0xd2a51fca2d07ed 0x9d43bb434b86be 0x241418a80689483 0x291628585849487)) (q (w 0xbda50bca171475 0x8d433d4a3b80de 0x1e1411a82a88cf7 0x1dfc28187828553) (w 0x1efc4578762948f 0xfc413f4a498f0a 0xee600283b904ff 0x5760ae8a430855))))) (q (q (q (q (w 0x70e10d81c303a5 0x1e1c2b082350fd1 0x1a7a1f8c85103a7 0x1ad411a895b92b6) (w 0xfc4521c7850f7e 0xafc17c826704da 0x27c10b82cf0af2 0x292e1f183f70122)) (q (w 0x110c52585a11319 0x28b405488310862 0x19c1b289eb07ee 0x70c3e2895f0ab2) (w 0x28dc1f1821b1432 0x10b20e1c93b142e 0x110c3e2c3e3147e 0x70c51b82fd146e))) (q (q (w 0x24ee20f87508387 0x2564029495f8f42 0x15e416482cb055e 0x162a0e1c1c307c6) (w 0x91c35f42af8436 0xcc24acc55d0492 0x142c3da4a17896a 0x13f43d64a378f5e)) (q (w 0x241251bca370a06 0x28fe21587c500da 0x1e0207ec00501f9 0x25842154a4b85ae) (w 0x1d1420d8742949b 0x293e09b8a2c8e87 0x1d4a528ca0b122a 0x294451f4a5382d6)))) (q (q (q (w 0x19252ac3e3147f 0x293c217492f925e 0xa1442e4a578856 0x3dc497805294b3) (w 0x111441840f381e6 0x3ce4a7838101e6 0x3de23f81cd09a9 0x24be20a80910d7d)) (q (w 0x153252dc2db0ecd 0x297e52a8a5d8b46 0x1e52530c3bb1209 0x29842154a638836) (w 0x3f22c8c4430b22 0x10bc0278523026e 0x25841988a4d09a6 0x3f6257892708ee))) (q (q (w 0x58a09bc06b0a61 0x4ac3e24a6182de 0x2934216836508be 0x8442514a658886) (w 0x299e23b852309aa 0x299c4f082c310c1 0x11041a58a5f01fa 0x295453287c5087e)) (q (w 0x134c10a84d881fb 0x1dc443a87728697 0x246048802e94ab 0x19bc34d827b0fd1) (w 0x29a642e81d294cf 0x8640d6826d1486 0xb5c5234a4389f2 0xa4453483f103a6)))))) (q (q (q (q (q (w 0xa464648a6713d6 0x1efc35a8a3112b5 0x20446482910f0a 0x3dc4f880910ab2) (w 0x79c07e84bb1486 0x14c1b481ed03e2 0x295c08b838112c2 0x10c42208915013e)) (q (w 0x29942bc87c5057e 0x20652f81c3147e 0x10b2048c7e90ac1 0x25841b284451336) (w 0x2061f18081129e 0xfda07bc3831395 0xb5c3bf40fd8156 0xfc649f87868523))) (q (q (w 0x1e0a3e2c097005d 0xb5c3bc47e98586 0x25ec20f8788927f 0x36413547438e86) (w 0x281c2ae495b84c6 0x30606088ee92f7 0x1d02483c17b120d 0x272e3bd899b883a)) (q (w 0x28b251fc67d0eb9 0x282c4828a4380da 0x98a52bc3e314ae 0x140c3314a5f8332) (w 0x299e2d0857094cb 0xd2c29840818102 0x1454361434b89a6 0x29ae147885c94d3)))) (q (q (q (w 0x1dd20e5c1cb000d 0x110c0ae4a6d85b6 0x29c642e864e94df 0x1dba539c1d10579) (w 0x27d43b94a7585b6 0x190c43a864e94ef 0x6540034a798022 0x1104123847b0396)) (q (w 0x5742188a788397 0x16445148a798642 0x2040e18a0b01f6 0xa2436c459187c6) (w 0x190c313846b02d6 0x72a36cc3210ca6 0x1b64198805102e6 0x25844a784a904fe))) (q (q (w 0x2042c884a7149a 0x80442e41cb87c6 0x1646124855c8953 0x20436e82c90af1) (w 0x4c2ae46d987c6 0x11dc1f180810b22 0x3e415e45918396 0x164412381d1000e)) (q (w 0x70c0e589271366 0x9a433740f98102 0xbc018826d04ea 0x9d616d87708397) (w 0x10b41c880f500a5 0xf8c53745918856 0x1ffc32746dd8102 0x18a432181cb0dba))))) (q (q (q (q (w 0x10c43f7827f0ca6 0xf8c04081c302ba 0x145c2c8415d81f2 0x28dc2be4517848e) (w 0x98c0d581628b23 0xcbc02941ab8312 0x3d425c82c90dbb 0x57428b87ef085e)) (q (w 0x2041f181c301f2 0x5844ad415d8af2 0x145e2d1857682c3 0x5760ae8a030101) (w 0x15de34d816b103d 0x1ffe32986290c4e 0xee236cc6d902b9 0x114c12480fb1386))) (q (q (w 0x27609d809c81f7 0x1362229c24714e5 0x135240fc42f056a 0x194c32786d71102) (w 0x1b5e12482410562 0x194c32784f914d5 0x9fc4a784d308fa 0x193c0e584a888fb)) (q (w 0xae412486530022 0xd2e218834b0852 0x92415880670819 0x72c281885c8563) (w 0x194c31480110c9e 0x103404e83b8881b 0x7240e78053022e 0x3dc21882b1057a)))) (q (q (q (w 0x27640f842908a6 0x10a415c82490ffd 0xac6218832108fa 0xac407dc0fb0ffd) (w 0xf8c04081c30642 0xac607c86d902ba 0xae40e480f50db9 0x70c1588559056e)) (q (w 0x3e425f815d0102 0x726123891e81eb 0x29a4361888910c1 0x216c221864e8563) (w 0xac42ac826b0cde 0x72c2b08687104a 0xc4017806700d2 0xe4413f894f0ca6))) (q (q (w 0x3d450b804f00a2 0xf8c04081c30392 0x14636c843102ba 0x133c3ff80f30771) (w 0x10c436b82bd039e 0xc8407d881f0852 0x156421484d081e7 0x5ac016866e81eb)) (q (w 0xc4017862704d6 0x156407a827f0ca6 0x114a016c2bf01e6 0xb2079c84b0852) (w 0x1b6407980f907c6 0x1440e1808102ba 0x13e428a8a70805b 0x194c15a81cb09ae))))))) (q (q (q (q (q (q (w 0x285c1c8827f085e 0x10c41f18051005a 0x2040ae86d901e6 0x110c1a5402d8386) (w 0x70c04086d901e6 0xf8c07b80f9005a 0x110c206405182ba 0x10c402880f504fe)) (q (w 0x2040ae86d901e6 0x14607c802d0386 0x207c1c884430139 0x14c42c38570813b) (w 0x19c03482b509ae 0x27407a827f085e 0x1b64079802d00a2 0x3e41f180810386))) (q (q (w 0x1dc2016ca6702ba 0x16a453b405190b6 0xe72028c58100a2 0x1d7a040c579065a) (w 0xd5a04ec6ab1202 0x10bc4a7855d0566 0xfbc18a83190af2 0x1da2016c02d001a)) (q (w 0x1de43ab878d120e 0x3d616b83f081e7 0x19e207bc3e307e9 0x1c00480050c82) (w 0x3ee002894081f3 0x1c2c11987e71361 0xba4003415d82f6 0x29b43df41c385d6)))) (q (q (q (w 0x73e51b857e8397 0x15f453b850314e9 0x22fc426427f8b02 0x20e04183a90cea) (w 0xba158c4730921 0x19b435040bd817a 0x151401683f48567 0x10c41f182fb062b)) (q (w 0x279a1a5c50b14b2 0x4340a743578b46 0x27c071410d8256 0x1a2442f83fb0af2) (w 0xa2426e8561005a 0x1d74071c87902d6 0x1d7a095c9090696 0x38e484812b01c6))) (q (q (w 0xea420283110651 0x4ac0ac85d68257 0xa4c2f986390306 0xea416e812700ba) (w 0x209442689d31132 0x1a2434786870cca 0x49e28585611422 0xb2095c3a7137d)) (q (w 0x3dc0acc321118e 0x1252188c68910b2 0x250a1a5c02b0052 0x1e4184439d800a) (w 0xb407b43a980ee 0x119408989148773 0xee42a2854709d6 0x1242071c0e307df))))) (q (q (q (q (w 0x1a4a206c5110676 0x19f2214c47f048e 0x142c473869f0c1e 0x1e143b187b10f6e) (w 0x13a42a280e30092 0xc442b040e38772 0x3da239c2850623 0x90c397447d92c2)) (q (w 0x12a611a877a892b 0x12225fc9630855 0x12fa18ac3e3062a 0x38e1f180e3096a) (w 0x38c18a8a5101ed 0x282c1fd40e387de 0x15c427989030222 0x16fa088c5750a9a))) (q (q (w 0x84c15c43ef846a 0x122c415828c897f 0x134612382ba899f 0x27c42c815907f5) (w 0x8d42b080910d12 0x1e1c15f87bf050a 0x1ecc2348975062a 0x240c2b840e381c6)) (q (w 0xfee1e6845c862b 0x58a269c47f02c5 0x49c42e44e983a2 0xdf41bf834e824f) (w 0xdfe3e7857886fb 0x13ae47388830ecd 0x11a428181590e65 0x19940acc5370786)))) (q (q (q (w 0x1a2434788590cee 0x2ac48a45118a06 0x174c49a81188a2b 0x15840488689013e) (w 0x1dfc14282c1046a 0x14543e742918522 0x19dc0ac45158772 0x1a7c3508633117e)) (q (w 0x1ed4142812682b3 0x28dc39887010f5e 0x15160c481ac824f 0x13dc53c81f303de) (w 0xcac52b826d1462 0x27ac07b8561065e 0xdc28883e3122a 0xd4428a8909024e))) (q (q (w 0x38c25c84bb033a 0x18ec4df451189ba 0x13b40f284c70c8a 0x2174344838f0742) (w 0xe864bf8561133a 0xe82288c5110771 0x14443d6828509be 0x24240938a37084a)) (q (w 0x67425c83510a2a 0x1ae2093c0e30976 0x6b43358175117e 0x6e4038801f0ff6) (w 0xe6c1be836c8743 0xf341fd856f005a 0x9041d082b70b12 0xb3c0e583e9052a)))))) (q (q (q (q (q (w 0x24844e987850862 0x12ec01b815911ce 0x137c3d88a370972 0x49c3dd85150f6e) (w 0xe7c022402d81c6 0x1d341458310808b 0xe3c022412788d2 0x25bc29b887302da)) (q (w 0x199400b880911ba 0x1a2434788590cee 0xd44093869b0a06 0xee426e87cf0206) (w 0x5e07184b9005a 0x245407b89491415 0x5e0168017008b 0xcac1488a230c51))) (q (q (w 0x265c08b81130152 0x13741f1891501ee 0xa2c2b0868910b2 0x12e401687cf0e92) (w 0x40e00b80e30772 0x7ec4df85ff0045 0x16a42bf838f0746 0x121c4ce853910c6)) (q (w 0x40c4848a370f5a 0x21642768677104a 0x1584344868f0d0e 0x1be43d787490516) (w 0x10941dc84dd002e 0x114a00bc02d01c6 0x239c2c18785059e 0x20c432981590862)))) (q (q (q (w 0x252405483690656 0x13743e7891501ee 0x140c01684b90772 0x5c3d880e30f76) (w 0x5c0168044802f 0x8e08e80a4802f 0xb63c382c103a5 0x1ecc23484730f7d)) (q (w 0x7e429c4017802e 0x199433b85051236 0x38e228858a808b 0xbda081c2f30b19) (w 0x1a3c34d4127825e 0x2420e9c65b02b3 0x11c435941f98582 0xc462f580a48523))) (q (q (w 0x14b21b4c41b0ef5 0x180a1bec06d00d6 0xc1418381f70236 0xe7e0368a3a8737) (w 0xe863b989070ec1 0x118a17dc3e305f5 0x229c33043a3825e 0xfa60038a348773)) (q (w 0xfee51b84fb0f71 0x118209bc06d026d 0x89c35e4451825e 0x118e26f865e88a7) (w 0xe82239c2c104e5 0x1d843c187af07be 0xf7e14d856a8743 0x1034437885502fd))))) (q (q (q (q (w 0x199434f83d907b6 0x186430e861b0bae 0x9e4452440d88d2 0xfbc30542798476) (w 0x16842b24511849e 0x151e17a89e08a2b 0x5f6282817d0925 0xc2e03b80790615)) (q (w 0x17043e4817d0b4d 0xe344df417d8b86 0x160e2248a0e8a0b 0x4aa2c3c55f0e85) (w 0xa8c07a412b871a 0x6660cc88de81eb 0xfea1c6c47b1161 0x8cc45143fb891e))) (q (q (w 0x6ae12181aa891f 0x28520aec28102b9 0x27f408045ff8fd6 0x18a603c89a48c07) (w 0x284a028c57b00a1 0x18e612d80b9016e 0x136c50c839313ad 0xd8c25186830426)) (q (w 0x11342c6813d0427 0x166c2c5844308ee 0x115c109463b8a3e 0x11dc4ed84550b16) (w 0xfea071c51f01c6 0x16841d942138a66 0xfee14788208767 0x180a28fc8ef0bfd)))) (q (q (q (w 0x52c23045ff8016 0x34007824a8c07 0x93c0b386f68497 0x18fa320c26f051a) (w 0x18fe0028009000e 0x193e33e883b120d 0x66a0c6c2950319 0x66e0db81b3041a)) (q (w 0x15f416784f90851 0x12dc1ef41b78b02 0x194e1118538841b 0xac232fc9931195) (w 0xc413342b18672 0xd8c133402f805e 0xce606188868063 0xada335c1f102e5))) (q (q (w 0x137c3b9468385fe 0x9bc44d46938ee2 0x13742b7882e8d67 0x1d5433187668d73) (w 0x1af612389508cc7 0xaea361c0bf0829 0x12cc1ef44bf897e 0xa6401887268daf)) (q (w 0x5cc36540318186 0x1bf439685cc8d97 0xe5c22e45cd8d92 0xa36305828c8d93) (w 0x1b664d484bd0ac9 0x190a0b8c1f302e1 0x2440789a702ba 0x8cc37446dd873a)))))))) (q (q (q (q (q (q (q (w 0x12741df849e8dd3 0x127c10c849a877f 0x131c159857e8937 0xace27e84df08d6) (w 0x126c1b187f90939 0x1bf60e282ba8def 0x1c2e1dd83b70719 0x1e3a1aec35d08bd)) (q (w 0x1d42393c79109fa 0x1cb63d087770e1e 0x1b3a397c61b0d65 0x1464250473385de) (w 0x146629184da8943 0x12823a1c52313c9 0x1cdc45044a1894a 0xcdc0bd827d016a))) (q (q (w 0x9f625b8564816b 0x1dfa00ec01d01ed 0x18426d4737947e 0x1864b084d712c2) (w 0xee21fcc0a707f1 0x11a411988a102d6 0x135e17986ce8773 0x15923f3c9670cf9)) (q (w 0x91c00947ff8b36 0xbee2cb82fa9013 0x15d240fc2850121 0x244c4b94821923a) (w 0xad43ed85789057 0x5fe16c817e856b 0x141600c88010a09 0xbea1b0c3610361)))) (q (q (q (w 0xa7c0d742fb8886 0x860108710835f 0x136a221c0370361 0x20ac2b847db839a) (w 0x5fc31c48018aea 0x5fe1ed855304f6 0xf6e23d818b077d 0x138611284e10a71)) (q (w 0xa9611a82c10549 0x265231cc51d0205 0x162a411c4911046 0xabc42b482b8a56) (w 0x140038642855f 0xbb42c746438012 0x20ee1e188e0905f 0x213608d81051299))) (q (q (w 0x26521f4c00907d1 0x13f43db8855936a 0x27b2440ca2b14aa 0x21d43db8995104e) (w 0xc845158a551102 0xf8c21882fb07ea 0x1eec42a87729103 0x10c417d88810f7a)) (q (w 0x47c08e825a90ab 0x47e27e8862823b 0x162440482b50d05 0x43c049806d00de) (w 0x24141c8832b14ae 0x11f417d80f7122a 0xf8c42a88310856 0x20d447a84108127))))) (q (q (q (q (w 0x15c41cb8464856b 0x5e17d801688fb 0xfd22b3c4ad0acd 0xf9c1fc468382be) (w 0x202606483f687f3 0x1b409d834d11d1 0x201241ac3e11012 0x257441a885592fa)) (q (w 0x15a44d484ad052e 0x22061f0827d0aca 0x1bf242ac3e110a9 0x1acc3b946fd848e) (w 0x20d442a488794ee 0x4ec404483592ba 0x20261f084150822 0x1a7a440c5a11101))) (q (q (w 0x1cbe42d82db0e5e 0x21541a6806d0191 0x1b4e07a86d28193 0x1e5a444c2db0ed9) (w 0x3d452d468d8d1a 0x13e427540f587e2 0xadc09a89c487e3 0x143426348998576)) (q (w 0x57c1fb437786ee 0x103c09d849a898f 0x7c03881ac8277 0xf6423a85d68937) (w 0x143620d868288eb 0x3e41e884a706e1 0x2400280330036 0x6c4d14683800e)))) (q (q (q (w 0x1c00480050066 0x226c40880f89137 0x24002803311de 0x204244dc0fb000e) (w 0x24002803311de 0x15dc1ce48a3800e 0xc8445180f9096a 0xf441b64577901e)) (q (w 0x22961f086be9147 0x6c2bb88a301f2 0x1c00480050066 0x1a0a2bbc89b01f6) (w 0xcc47785771022 0x3ec0038009000a 0x1f3c0f984f68aef 0xfd42bc81ad065e))) (q (q (w 0xafc10f82270c4e 0x1a442de83070612 0x5040a682cf0ac2 0x23bc3f580e104d2) (w 0xa142bb80110036 0x1c004800501f2 0x3ec33c841f0c7a 0x12ec419897a81c3)) (q (w 0x1400480110b9e 0x2612313c39d000e 0x14f4233880f09f2 0xc841e1848b103a) (w 0x5ac313836f06e2 0x1a2434788590cee 0xa541ce82270ac2 0x44019801b01c2)))))) (q (q (q (q (q (w 0x1407c82850aee 0x107c31e80070012 0xada070c0fb0cf2 0x15e417f87cf0412) (w 0xb04105801313d2 0x27c0558091057e 0x14142823307ee 0x107c31e80070012)) (q (w 0x3844d380fb0cf2 0x1c00280090d7e 0x8261e6869481c3 0x82e4f481f513bd) (w 0xcc07c820900a6 0x1c00280090036 0x53406f40f981f6 0x147c2b0436f8156))) (q (q (w 0x8042be869f0b72 0xdbc07c88610866 0x107c31e83e303c6 0x3ec00d88ef0cf2) (w 0x1400485770022 0xf84070855b000e 0x12c44d1401181c2 0x3e6403801081c3)) (q (w 0xe7407c8a6510c1 0x19fc407856b096e 0x4c01740f98022 0x1c00280f90cde) (w 0xf5c4b840138012 0xff406e83b281f3 0x204422c8461143a 0x142b288ef0066)))) (q (q (q (w 0x14cc0098009000e 0xb3207dc011003a 0x82c1d9858906de 0x23bc07d820913d2) (w 0x2400280330036 0x3ee2998011000e 0x4c07d85630a29 0x168400840138022)) (q (w 0x1f3c4b8864281f7 0x740f183d70ae2 0xa6c4d3839d0466 0x107431e86f506de) (w 0x6c47788a50cf2 0x440048007000a 0x4e07d80130c7e 0x168400985690021))) (q (q (w 0x38431f40138022 0x19e4019801b083a 0x1c0048011114a 0x6e00983e9000a) (w 0x1b5c019c54d0db9 0x1c00289650b46 0x18f400983e90022 0x219401940e18036)) (q (w 0x1c00983e90b4a 0x6c31e829b000a 0x68a019c01101c2 0x21642fd848b06b6) (w 0x5ac23486610cce 0xe740bd833710de 0x16644d4880f0c7e 0xcc43084a10bce))))) (q (q (q (q (w 0x444528679134e 0xfa400280070012 0xce00d863d0026 0x9a42cc824105f9) (w 0xcc37a8299005e 0x4c1f4801b0c7a 0x1c3f580050022 0x13d2002c8ef0012)) (q (w 0x23c3094007846a 0x3ac05880a11306 0x15d2004c23507ae 0x22d2008c57107ba) (w 0x4e3ea84fb11aa 0xaba00dc4df0f1d 0xc7424f402f8892 0x194002403383ae))) (q (q (w 0x222a032c06900ce 0x19e1fa83f70732 0x163a034c06f05fd 0x23e1cf858d0782) (w 0x1d6a058c5a10a99 0xbd400240e18cfa 0x49e093846081f7 0xfd404f83211059)) (q (w 0x235a0ebc16b07ee 0xb0a100c005089a 0x1b9a134c4a5095a 0x9e013802904ba) (w 0x1f5c27d81570ff5 0x1a3c332868909da 0xabe4ab869e84bb 0x144a0d7c443035d)))) (q (q (q (w 0x1c7c3aa431d88ee 0xe762ad83f486b7 0x10621cfc4fd0f75 0xefc29743e9827a) (w 0xfa41b14419893a 0x26721f4c90b0946 0x13f43a5448b89be 0x161c51c44a18ea2)) (q (w 0x105409d841089eb 0x734291821c8277 0x1e720cac005032a 0xdaa10ec74d083e) (w 0x13421b5c33f0656 0x241c3c344d183a2 0x144e3d987770eca 0x12054c0a900c9))) (q (q (w 0x11542c786cf08ae 0xbc4177800488af 0x115622a84570a3f 0x10f2297c5030b69) (w 0x4d417f443d8536 0x167215dc2bb056e 0x1f0437045638492 0x161e25b85148aef)) (q (w 0x1666036806f05f9 0x271a024c59f0091 0x252415c459d85d2 0xfb41f580648b4b) (w 0xfb6374885a87d7 0x135426d83930709 0x13541dd84d88727 0x232c43b87de8bcf))))))) (q (q (q (q (q (q (w 0xc942e146138466 0x1b403443258b56 0x4bc096826a80d3 0x189e2d086f4825b) (w 0x12124c24900c9 0x9844ec463d889e 0x112417a85691372 0x1154093859b10ae)) (q (w 0x9863068449005e 0x1ad231ec44d0c79 0x13c4c5463f8866 0x19be50689548c87) (w 0x188c02e84370255 0x4ae1d381bf0c0a 0xd140c083c10275 0x236c3a9413b8956))) (q (q (w 0x6fe464824e8303 0x232430789570e6d 0x1e6421987a2874f 0x19e61708a448c47) (w 0x162a33fc2350f0d 0x2732341c58d027a 0x1df234ac9af0c7a 0x18e407d46bf85ae)) (q (w 0x1dda31cc9ad0d2a 0xfda36bc7530db6 0x15a218ac575062a 0x2034259829d0b3e) (w 0x4462cf81108dbb 0x1de43ab80070f19 0x1d6400387988dd3 0x1c3d9471f8ef6)))) (q (q (q (w 0x17223e0c7870eca 0x1fae33284691192 0xf5c070c0e10ef9 0x1fae330885f0fd6) (w 0x177438983890b65 0x3a443f809f02da 0x182c33d81bf049a 0xb041d385bf0c4a)) (q (w 0x1d541eb82d104de 0x228435887110eb6 0xcdc23488c901a2 0x44436e80490fd6) (w 0x203425984a50962 0x1db41eb8006837f 0x12cc0df87530ece 0x6fe024880d0222))) (q (q (w 0x182c2df854d1211 0x6fc3d1873707ae 0x129408884b30b3e 0x6fe02488c9101a) (w 0x1dac3ac864f0f31 0x129425981bf0ef6 0x1b920dfc049101a 0x1e2c3c680f307ae)) (q (w 0x12446481bf0f12 0x203425884a50966 0x22cc2b940f38222 0x184c30c84dd10be) (w 0x9c40bd82db1362 0x1e343ca823302d6 0x20720dfc7570ed2 0x22840b581a306aa))))) (q (q (q (q (w 0x186442c846902f6 0xd5630e86650b76 0x161428580b10ebd 0x12cc1aa876505b6) (w 0x186c34f8047101a 0x60446a88ca874f 0x6fc47d83a70ea6 0x129425880f3008e)) (q (w 0x21642cf880d0966 0x23220c0c61910be 0x10520c0c1810092 0x1a7c1ea88bf1252) (w 0x1d7c2858679124a 0x2bc50187550162 0x12cc16d86b30fbe 0x144a058c233101a))) (q (q (w 0x3cc02380b10092 0x203425988fb094a 0x12436b87668163 0x11a440684b30162) (w 0x2c607980470302 0x1ecc02486db0efd 0x3cc02380b10eba 0x2c640684b3094a)) (q (w 0x3ce3d083d70f55 0xf5c3c5841d0e8d 0x1db405a87a28303 0xf5c3c5875b0e8e) (w 0x241a05ac5530a9e 0x1d643cc877b06aa 0x20d40dfc7890ed6 0x12cc0248111016a)))) (q (q (q (w 0x2d640684b1094a 0x10c440280d907ed 0xe9e2cf85690162 0x1e8c20282710771) (w 0xf5c058875b0eda 0x129405a83a7037e 0x44440684b10966 0x1e6205ac04907aa)) (q (w 0x154c1ea875903ae 0x12cc2b4826d0302 0x44440684b1094a 0x6062cf80b50dea) (w 0x15d42ae890d03a9 0x15a412fc85504be 0x1294258895d0092 0x6041ea859f101a))) (q (q (w 0xd544d840b5816a 0x1eac119817b04ee 0x6063ad876d0f46 0x1c7c30588390e6d) (w 0x21ec27c89090b7e 0x2c446484310fee 0x2d440684a50966 0x2c2023c7b3008e)) (q (w 0x203425281110c46 0x1b741f083a684e3 0x9dc138804684ef 0x129402484b10f1a) (w 0x15042b84047901a 0x167c21987c10fee 0x10c42528049016a 0x38440684b30162)))))) (q (q (q (q (q (w 0x124088866110be 0x602070c80d0966 0x13e447e87c10866 0x4440df80e110e2) (w 0x12940248047016a 0x12c413b80b10862 0x124374880d0966 0x203425884b3094a)) (q (w 0x12cc3744047816a 0x2d440684b1094a 0x1074003873c8163 0x1c7c2cf80470dea) (w 0x12cc25280b50162 0x8840c340e1901a 0x68c0d3846f0b5a 0x8d42dd85550012))) (q (q (w 0xa1c30886150582 0x1d2451f803502d6 0x38436286f90eba 0x203425284b30e3e) (w 0x11c37a8257016a 0x1e8a01ac0b10b3e 0x12cc01a875b000e 0x2d4088880d094a)) (q (w 0x1dec37a899a806b 0x11c2cf80b1006a 0x97c4ae40359406 0x12c425283e10ad2) (w 0x167c0238035101a 0x11e1d980358092 0x204a024c59308a9 0x223423040b18316)))) (q (q (q (w 0xd42d08575022a 0x14942938004816b 0x1184321814e81c3 0xed422e411188a2) (w 0xd413084bc8303 0x26a20c3c5a10a2a 0x164c46941a78b42 0x19843de87df0926)) (q (w 0x5ec0ae84710c32 0x1ed413782330c92 0x3fa0aec0350ec2 0x211415e82cb012e) (w 0xdf429689f7042a 0xbb4417858d0782 0x83436c40978482 0x20ac1788004837f))) (q (q (w 0x159a10ac58f10d6 0x168400e42218536 0x45c0f882cc84bf 0x11e423d806483e3) (w 0x1ef4397877284c3 0x4ee09d886884e3 0x9de485840f0679 0x1fe4121824507d1)) (q (w 0xd24401813d0062 0x1a1413b42458f86 0x9142ac803084ef 0x1f0c1a48277027a) (w 0xfaa018c2991006 0x30c018855b110a 0x2bc13840318532 0x91620884150862))))) (q (q (q (q (w 0x1ef43f48959068e 0x9de018829b07c2 0x2fc20a84970a29 0x9de1f0827704c2) (w 0x98613084970d85 0x9842b1890b0489 0x10f42b587e91452 0x9dc3de83e10062)) (q (w 0x4ec05f86fa848b 0x91205fc4ab127a 0x1bc209dc5650b36 0xfe41bd867b02a2) (w 0xc9c19184e50c42 0x133c4f7860b0642 0xb040b5846b0cfa 0x1e0c3da824b059e))) (q (q (w 0x124071855d08ae 0x1cc438086cd0b26 0x1e9c3c880310ee6 0x98405f824505f6) (w 0x4ec256876107c2 0x8cc0b588ac8063 0x1ed405fc46b0093 0x1e9c1eb87730c76)) (q (w 0x8843b0879d05f6 0x166c37a80310b36 0x5ac2df828c81c7 0x1ed4235813b8466) (w 0xafc31387730c76 0xf5c07184dd0ae6 0x1d843ce82fb0f4e 0x38e018859b0442)))) (q (q (q (w 0x13743da83d7017d 0x7453380110f4e 0x119c4f887b4817f 0x4ec14984f90a1e) (w 0x5e40dc836f0b0a 0x2dc20184010b5e 0x1b4c4e082a7015e 0x18844e8888713fe)) (q (w 0x182c32d88250fa6 0x1e0c160867d0c22 0x1bb43c8803b017e 0xa6c3b0823302d6) (w 0x1dcc4fa856904da 0x1e7439887010d9a 0x1bd407187bd0062 0x440ae40318b42))) (q (q (w 0x741d087a707ae 0x1ebc3b985a10792 0x21ba05fc6270062 0x251c33080d9102e) (w 0x440ae83d5114e 0x11a40b583010642 0x1dcc1d0823302f6 0xc43d786f50ad2)) (q (w 0x1e7410687610502 0x230c3ef40bf817e 0x1ebc3b98a7704fe 0x168405f40d98f7a) (w 0x38e4498162817f 0x164c3de8a7700e5 0x15a43ce87a708d2 0xc43d783e107c6)))))))))) (q (q (q (w 0xa6c31387730466 0x166c4fa415d87ea 0x12f42b28355125a 0x1d840bd80bf0f22) (w 0x189c3b980310f5e 0xafc1bf415d82ba 0xec42d0845c82f7 0x9c42188411069a)) (q (w 0x15ec1f08855015e 0xf5c15789ce841b 0x8cc3d7820d0f3a 0x2fc018877305b6) (w 0xf4a110c15d0c4e 0x9162308465089a 0x92e05f80310979 0x1ef4125829b100d))) (q (w 0xf7c3b042218442 0x8343ce843301b2 0x2fc11087ff0f7a 0x9bc0ae82330062) (w 0x18c6270ee6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,13825851550),(3,56630352240681),(4,27506272399950056180097043),(8,17181794491),(9,7464719093144674435756217483116585),(10,1243008891927830546),(11,136355080093915),(12,178125917454405),(13,1053952271551668296),(14,2097371),(15,1400997),(16,162738995658769),(17,1297054836503805975),(19,170436516577287),(22,9371783728252496314388),(23,140754602877103),(24,1121528258879160411),(25,70126220951341723637317798),(26,2040049),(28,13423018121),(29,13423149193),(34,1914091971288031279),(35,2039960),(36,486442641329152041),(37,11806425174962216615992),(40,14094393464879741657182),(41,13691617436),(46,14942214005766452543494),(47,1333127615867068454),(48,1071985917353828522),(49,7464719093149618163168518513033264),(50,13020446866),(51,130306222162075),(52,139651869827254),(56,16107577515),(57,4685914397519326462002),(62,207266465431611),(63,1720444884228071483),(64,1062957827042533532),(65,38387564223372725196677199),(71,1153061706232447158),(72,544968544019169300),(73,1117024664688484534),(75,633902377990606257510097051831),(77,68312352435422232300568732),(78,1603410121479520324),(81,1387141124581466137),(82,1297054836638056472),(84,106663500816533),(86,89620667891861),(88,8523413693780588830883),(90,1121514518407086237),(93,10256777031044749778962),(94,873798943896707223),(96,927842140230459543),(99,999917328870596767),(100,569517405213673166895515369621),(101,963857191877664914),(102,963870386017198226),(103,11437553330685045260313),(112,140203773485214),(113,881484945164732978026796834919),(121,1144034166481862739),(122,139650460467263),(123,1794244),(124,4169446095852105252905),(125,1148531167496429742),(126,14094147737),(129,1153061708312797359),(133,1441185969377509405),(134,10805797016),(136,77380107892404028163219608),(142,11437233557518980227103),(143,1630372891680661578),(144,210015244001311),(146,115463853326510728799469599),(147,9445732869872410869934),(148,129660762420795607546544150),(149,172879228499638258845803380607088704225286),(150,824256599485063327),(155,1144046262788341919),(157,441397847486029865),(163,11216124826914795126824),(167,88521290514584),(172,3473529),(173,10920981438528873594905),(175,14160961622),(176,68613550850134814577860757),(184,15906152610),(185,11544101029),(189,15771861053),(190,267897727120140612170597113742653769388235147372969988),(191,421970241644703557378208639478447311290372),(192,140753529192655),(193,10846928735012546469922),(194,10847144907794660253730),(195,1148554808607178920),(198,7010587002960048496790),(202,71032915225967506482290846),(204,8523364145387386757278),(205,574473698252265855907775398024),(209,162730472685576),(211,16711491737),(212,2292105426830165765949484571869188),(213,70428267776658012068192419),(215,614088384599497134373885755556),(219,14094370921041806483550),(223,9445854494003337437337),(225,927846539149631651),(228,1058450378654703779),(229,1144050657008746559),(230,1058459173606678686),(231,14094393464882962882622),(233,2924665),(234,124808261599429),(235,945812550355140649),(237,1342104578082299938),(238,1342130966160039973),(240,11807303349947962114093),(241,981897980142665818),(242,1513254010252525640),(248,103916332425365),(252,544967994263355412),(253,1720444884227596335),(256,1153061708111397022),(258,1441184869865873447),(259,911217564834510596294926811183),(260,112713432350856),(261,2089133),(265,1144042955796766823),(266,1153061707843354811),(268,131405465313438),(270,1080981568514629744),(276,1148549312122773662),(277,77380661380308926557708457),(278,97318457409704),(279,131954214576300),(280,130305551278274),(287,1974508),(290,9445881515599357083808),(292,106665178718370),(302,1697919189107138595),(303,2040027),(308,1121524415823077435),(313,1724912746170343449),(314,1053942376886517823),(316,1396163717200535577),(318,140754200109225),(328,13355951675504417628234),(329,14610172612439680614406),(338,1414164371814563866),(340,94909827262544455701856282),(344,1612349146651091011),(345,572019282264277054),(346,1153061707239317714),(349,76773726363573865208463530),(353,131952670662715),(369,14094366441079263076446),(370,115463853326510728799469615),(371,7748194932568920649095976520384518),(380,139650796044470),(381,2089179),(389,175925887434769),(390,116007000260667),(392,1765429197884588056),(394,17181843666),(398,1085496718383702182),(402,7971157823259966379557825250639876),(404,12027664488512367419458),(408,112163609419970),(412,64986552030362042941857945),(414,1040435979809480854),(416,14430101705),(421,196819494387719),(422,1035941177416278213),(423,1035945575865442498),(427,16175055049),(428,732884986698327732906499579940),(429,1693455725747970106),(430,999909631551119520),(432,574464934093543529900582158500),(433,113262516822174),(436,963872582959439930),(437,1044962121103253699),(441,8560226109437798326425),(443,109411771653785653128945743),(447,15772123292),(454,1071983718196240547),(457,71939757254718455763452074),(461,3568263526443546791099684667418792828747341842),(462,1605811),(463,9150665994297548857451),(465,1153043564357738655),(468,175926021652497),(470,128452427041132916654030918),(479,1044962122311262374),(489,1080978823360118984),(493,1044962121035882659),(494,130307900022971),(501,14430134434),(502,572011035054719031),(503,227055728476219),(504,1720506461778788479),(509,544997684701659177),(518,6308143854638697892265160079441924),(524,628946084140271246017618624678),(532,1071985916682657955),(542,136904701190297),(545,70125113921492577663877273),(552,140752388087967),(553,34154442070625181493436452),(561,572019282264178729),(569,1724912746103234585),(570,1878059874324602930),(574,17181548704),(577,1387168615258095672),(581,4464621033075925188664),(583,170428262178838),(586,855785096552456355),(588,1387141674337493012),(589,8855265911731607879816),(592,9371999915327724838936),(596,117660227125299),(607,846779546229661850),(610,90069069184355891866329122),(611,9933103190),(616,1058449279075770522),(617,8670771448846790983843),(619,1153061707843035311),(624,1657386792662163501),(625,13355938164155175510058),(628,71032730672951778725888163),(629,1720477324451766382),(630,3416427),(633,16175177884),(634,136353804779672),(642,405366852450582597),(646,13154328649),(648,29621708116834920140521492),(650,2040040),(651,16175169724),(652,8671010170415783207082),(655,140201558532283),(663,14093884491596093415511),(666,3448953),(674,55617340003330373889319048),(675,77076621919280773914279994),(678,17181843691),(694,4058770141606545268804),(699,70126220825224439517225110),(705,122609976328318),(707,16711753897),(708,13691756731),(712,14094393464882962882654),(716,139651869827258),(718,8670811988391068295322),(722,7010609527555859087509),(723,14351864145614343290884),(724,1720444884228071518),(725,14499438098204019703812),(726,1769969080590188548),(727,14647012050793696116740),(728,14794586003383372529668),(729,14794631044877875544068),(730,1720444884026613847),(731,544994935116857380),(732,3449209),(733,3481897),(734,3547457),(735,227055728476210),(736,14315015698961427202052),(737,14499483139698522718212),(738,14610163604140780027908),(739,14794640053176776130566),(740,233103042428978),(741,14351918195407746891782),(742,579387977797812130688010534940),(743,195720653922345),(744,231453774987314),(745,3416379),(746,231454781825065),(747,229254751731762),(749,2367765),(751,28317832031714857941190544562782150670487830790150),(753,3219739),(755,1062978719843999914),(760,3252519),(763,3449129),(764,169883070087230),(765,3547433),(766,2761003),(767,8043699248328822980763),(769,140752387825817),(772,3285297),(774,17114521790),(775,3449141),(778,3547445),(779,20871847992),(781,3449143),(783,3547447),(784,3383611),(787,16711606425),(788,118488824206697214043758598),(792,1761428),(793,3449189),(795,3187015),(796,140754603090103),(797,140204444573927),(798,17114587310),(799,1720444882751512635),(800,51176616625322531406110407834294337540),(805,3449175),(808,13208364209366475923529),(809,1657386792662171695),(811,1044962120432017571),(812,124258908332215),(813,3481957),(815,508967238280994857),(817,56221765983597650670051386),(818,3481959),(820,210015244501023),(821,12684951717),(822,3481963),(823,1153049611067760800),(824,3137905),(827,3481969),(829,172627486793754),(830,20670013481),(831,139650460008499),(832,195728304341060),(833,140754603065503),(837,14094541001),(838,8043744286523381202967),(841,1080992565644075062),(842,17114734782),(843,17114734779),(844,1724940787072729168),(845,3080313),(851,15772180658),(852,1720444882952609847),(853,195720318378052),(854,1720477324451766366),(855,107212853936277),(857,170428463505430),(858,210015244501051),(860,7342868649337962796115985582350434),(861,1035950524204638402),(862,129206710657187),(863,981886981871714367),(867,963870384338944063),(868,140753394974925),(869,72241656452032362389504163),(871,1153061707843092655),(876,9445854494003337691289),(877,69825297080361),(880,8523224525002509721750),(886,140754200355017),(890,140754199961753),(891,8560329705973794463902),(894,846779545894019226),(895,11437553315291949621270),(897,572019281391738921),(899,176480139853886),(901,1040445327000658083),(903,1396163717401862169),(907,195720317820963),(909,14094508227),(913,1878060422268387364),(915,8855491107653075984456),(916,569483248557709473859642834972),(917,1396148323836420118),(918,93701122929993591508942910),(919,69825297047574),(921,1153061707843068079),(925,1044962122310475815),(927,8855437067760981745813),(929,8671014676765800259753),(993,968389381894627481),(994,106663500800151),(995,4464594007628192350258),(996,14462598659850004201478),(997,1582191371073917402547305542893572),(998,1720444884026351671),(999,15906726044),(1000,195724143591522),(1001,3383607),(1002,11806461204855593074729),(1003,1612350796187099174),(1004,8781708649255677542556),(1005,71939757254711858424995998),(1006,129208120131762),(1008,170432825581606),(1009,3137657),(1010,1387190602604888100),(1011,62129588101161),(1014,140203907596495),(1015,128657827389637),(1016,7010605019008228155546),(1017,117658147291287),(1018,71939646596776409353797790),(1021,1630365194897940522),(1022,103914654646424),(1023,17114800360),(1024,140753596399802),(1025,999917328870596761),(1027,17114800312),(1028,118210789032088),(1029,122060220588185),(1033,8523413693780588830886),(1034,4685981958111276711986),(1036,127008023060630),(1037,169328549183493),(1039,66524480421908),(1040,17181483195),(1041,4464607518428148318263),(1042,3383679),(1043,3137913),(1044,4686017992406457630776),(1048,14899962010),(1051,17114521750),(1053,1657439569421631529),(1054,1076489519061254295),(1055,1720444884227965007),(1056,207266465431614),(1057,210015244378174),(1059,21542936632),(1060,3088705),(1061,1062978718233223331),(1062,23575750731573682906464262),(1063,25703686200),(1064,572023679438274616),(1065,140754200436937),(1068,3416421),(1070,572023680512278584),(1071,3416373),(1073,1630365194897940554),(1074,140754200436967),(1075,1396148323836420134),(1077,1153061707843354831),(1078,1612358493171146790),(1079,196819494158374),(1080,1612349146651091017),(1081,1612358493171146822),(1082,572019282264440900),(1084,66527702040617),(1086,16712007737),(1087,10183012588691168362517),(1088,16711868585),(1089,210015244632119),(1092,981884782848458815),(1093,112161730027669),(1095,70126220762173494508462216),(1096,8781690634858913095846),(1098,169332911333412),(1099,175925820317728),(1100,76775607935975732257636522),(1102,13135225826743652696132),(1103,38387453335714659312222246),(1108,23891632173),(1109,572019282264227881),(1111,131949918642217),(1115,10920981429183024775176),(1116,1387141674337378324),(1117,574474002033287802400930152614),(1118,8855513644349823500479),(1119,3449191),(1120,3137895),(1122,38386752472029849033523238),(1124,12483739699),(1126,14093884491596093153335),(1127,118210789040281),(1128,1153061708111470767),(1132,1612350796187099206),(1134,195720318345284),(1136,1657386792527724585),(1137,127008492937417),(1138,195726291542114),(1139,210015244632123),(1140,14899929286),(1141,132506051018912),(1142,140202632413344),(1144,8781695141208057520291),(1145,4685981958111276613694),(1147,860289795624386711),(1148,140203907670238),(1151,1387141674538827812),(1152,195720318058537),(1153,132507057496213),(1154,128656686538949),(1156,15705358435),(1158,13758865594),(1159,102265856147493),(1160,66524480495657),(1161,131957302050973),(1163,11585127268431583174682),(1164,8523251547150365376681),(1166,140750710350011),(1169,122059549647008),(1173,8523251548799699968169),(1175,7933045816481526595733),(1176,227063311908914),(1177,17114710223),(1179,136355146301539),(1180,8707921672961711890595),(1181,1143997876692525143),(1183,900822188578897983),(1186,14499546182396724600850),(1188,10403119253),(1189,162731479343111),(1193,1053954476615459010),(1194,128106796474565),(1196,1017931727380168891),(1197,7010587004609114611861),(1198,1761476),(1199,1144031963297857657),(1200,13624737989),(1201,14094524616),(1204,17181179985),(1205,1720444884228071486),(1206,8523301092793580413097),(1207,202317723713553),(1208,508965587268288553),(1210,1974460),(1211,85772108750997),(1212,1720389),(1213,124258908389559),(1215,544997684500004920),(1216,14430085321),(1219,140204444467390),(1220,486442641329258546),(1222,140751448277144),(1223,1387163115082678308),(1224,13135468948544085753892),(1226,25233924151),(1228,1342104577746755623),(1230,4464621033075992297528),(1231,8744603470484557111450),(1232,140753663238304),(1236,140754199847065),(1237,1751954682080706564),(1240,11437553313642615029798),(1241,1062978720179380399),(1243,17114579134),(1244,17114710238),(1245,1860056471199998014),(1246,88521290481813),(1252,16712081639),(1253,963872585039814714),(1254,140203907596478),(1255,1720444882751512638),(1256,195717969240100),(1258,14093884491596361850967),(1262,16712081577),(1263,2089196),(1264,927843789497942074),(1265,1071985919434211494),(1268,2089148),(1272,1071985919098437788),(1273,16712081609),(1276,7932955736241568293017),(1277,12684927138),(1280,62129789820969),(1281,1974459),(1282,140203705950367),(1283,13020618931),(1284,1148547113099706558),(1286,140751247286432),(1288,544996034964029478),(1293,76775645036626709998149700),(1295,15839363259),(1296,13135162773048992120900),(1298,9150666053124642177132),(1299,1143997876692246601),(1302,102265185853589),(1303,206720401080441),(1304,16644489273),(1305,1144031966519083129),(1307,1080992568865448047),(1310,74962256307206961366515768),(1312,1144014369366941753),(1313,113811936993429),(1315,8855473085557985108026),(1316,9372063014105919062136),(1317,1053944575909773375),(1319,122608030015637),(1321,100066832859173),(1323,1053962722549907605),(1324,69827109437534),(1326,1974507),(1327,8523251547150365376687),(1328,68310876628332994337489059),(1329,1144024264971591767),(1331,2040044),(1339,1144046258962169919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2002418,get4 s2002418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2002418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6018825f0f4d 0x1fd205fc3e10569 0x92206cc0050a42 0x1d0c06c415d848e) (w 0x83621986c681b3 0x163c2c685270c79 0xbd410042218b36 0xc43a6420191a2)) (q (w 0x15f435a8a468493 0x165c0c089b88497 0x33600580cc84c3 0x3fa065c00b0195) (w 0x2c080426f8016 0x3600680fe8017 0x19204cc09900c9 0x25403240ff87ce))) (q (q (w 0x29e0538064812b 0x192062c0c500c9 0xf9407f406581de 0x3fe4b68a0681df) (w 0x24ba080c2410b39 0x90c19c427187d6 0x9fe238837684ef 0x5fa04bc2fb012d)) (q (w 0xd2c0be417f87b2 0xa1e077855c82fb 0xf4c1d8844711d1 0x121c0b38324851b) (w 0x61214cc5ad0912 0x18f42c741858be6 0x165c10088d1055f 0x142416e857e856b)))) (q (q (q (w 0xb140b6899085bb 0x7f42e5416d89ce 0x140c44142c58756 0x15c408b87ce85e3) (w 0x200217ac6310aea 0x163a180c0350b2e 0x135c31e886b0a8e 0xc041b487848647)) (q (w 0x23dc41b43258ef2 0x165c017860d0c72 0x49e22481268673 0xc8c130c2611179) (w 0xbc3068339024e 0xbe2cb84490b16 0x4bc4754127864a 0xce625a822a864b))) (q (q (w 0x4ec1a3c2bf13d1 0x18f423583390eaa 0x18e41e8876706ae 0xbec3be83d70b2e) (w 0xb3c08585c28673 0xe3c0f286cf0c8e 0x13ec27f88e10efe 0xfec0b486770b7a)) (q (w 0x11ac2db868f0d22 0x1c6451e835b09be 0xa3c0ce87810d6e 0x165c3c182270f0a) (w 0xbc3bd833906a2 0x5a61808781024e 0x14e40f285fd03b5 0x13b433b827f0ff6))))) (q (q (q (q (w 0x1a24347825d071e 0x1e1451e8561133a 0x1e043c184fb09be 0x1b3c3bf828503b7) (w 0x9763c282fb0efa 0x12bc20f84430e81 0x16dc0ed81650efe 0xd8c107876704f6)) (q (w 0x137c235825d05e6 0x1df42cb81690eaa 0xce43c1835105f6 0x1e04093802f0ef6) (w 0x1ac03783010f0a 0x138c085817c82d3 0x60c4cc805b0446 0xb3c2f786010026))) (q (q (w 0x163c19d85ab0b5e 0x138446c87d70562 0x13b433b86650b7a 0x1a441198239046e) (w 0x1a6c3e386890d1e 0x1c64375847109f6 0xbec3be83d70d6e 0x4bc4764013850a)) (q (w 0x165c191858f05ee 0x4c3bf405b8c7a 0x1e0c3c2859700b6 0x49c017877b0672) (w 0x5a431e87810602 0x281413d87668027 0x1df43bf852d03b6 0x16e4f0878505f6)))) (q (q (q (w 0x1d9c27c827b1339 0x137c02d83230b16 0x1e143c185970f02 0x4c1e183cb0c7a) (w 0xbc3bd833902d2 0x1e04180812706a2 0xbe2cd827c8027 0x1d5202dc59b0db1)) (q (w 0x1d9c25b82bf0276 0x4c15a85650aea 0x198a009c59308d2 0x11c3bf8627034e) (w 0x1e1c3bf87830a06 0xf54009410b806a 0x232401a81d700b6 0x166c3bf87550dea))) (q (q (w 0x4e085880704da 0x11a05fc449017d 0x69c4e540138026 0x2204009827d0ef2) (w 0x4e085859b0026 0x20fa085c2010441 0x2d43e741278872 0x1e042ba890d14ce)) (q (w 0x16840c387871156 0xafc22940b58eaa 0x1e0c2bd857501ea 0x1d542b4826d1392) (w 0x1594256890f1192 0x3e43c0413b8026 0x1e1c17d863b0efa 0x27243c1877b0276)))))) (q (q (q (q (q (w 0x4c2b284ad0eaa 0xc8405a40f99192 0x27243c180f912ba 0x4c2b284ad0dda) (w 0x2d61ca828c8027 0x11c31385a10025 0x3e60cc826a8027 0x1bb209dc1390195)) (q (w 0x12b428a41698b42 0x61e21888e282fb 0x320ccc4370cd1 0x9ba006c7c50266) (w 0x12006c00d0266 0x10aa099c4470896 0x175a0ebc3bd076e 0xf3c4c641db8466))) (q (q (w 0x112c0634201809e 0x88623c80c4818f 0x18f212ec6710b69 0x8562cd82150e66) (w 0x9ae2cd86cf055d 0x16241fe80dd08f9 0x15d402385691042 0xc02157c59b04ff)) (q (w 0x1210ac2150c76 0x40e49986830206 0xbbc31e42b18b36 0xff2180c58d0b16) (w 0x53408b846506ca 0x1ffc2ba89df0f9e 0x15a401782b1053a 0xc0425888010b36)))) (q (q (q (w 0x12f2158c59b0ffe 0xac43ff8215006a 0x12cc0df80468563 0x166c3ff82150562) (w 0xbdc301829c837f 0xbc15782610216 0x166c2b488530dda 0xbe0df89870436)) (q (w 0x14742cd82af1001 0x6fc017863d0a4e 0xbc02d8046805f 0x42e0df863d0a3a) (w 0x6fc02d81810221 0x12017c59b005e 0xbc28d85430746 0x1ffc085858f0436))) (q (q (w 0x12017c1bf0b36 0x14a4135863d08a2 0x6fc2cd802f0a56 0x16e23b8958805f) (w 0x37423280b512b9 0x16842b485a10c62 0x2b404a855c8217 0x2554064804f092e)) (q (w 0xf84085895d0626 0x19bc4ae40958aca 0x18c404a80c7137a 0x2562b283e10216) (w 0x26f42328a0d0519 0x326085895d0c62 0x44635780ad04e1 0x254208844b0191))))) (q (q (q (q (w 0x28ba04ac5a107c2 0x6dc02840c98b72 0x15ec4e7843301ea 0x14bc460886c8303) (w 0x25420e879c837f 0x86e257888e842b 0xff2130c5a10021 0x84c3d9426b8156)) (q (w 0x85610a82488427 0x97c04a80f30091 0x137c25584ad0eca 0x1ee43de821308d6) (w 0x189c02340498eee 0x1e92024c02f0092 0x9fa109c7a709fa 0x1b6c00942498b42))) (q (q (w 0x2543cd84330492 0x1d7c12f82130956 0x9c60248a37095a 0x1c9c13884fd0429) (w 0x14540248a370956 0x26a43f387648093 0x168412480470026 0x1210ac7b90f7a)) (q (w 0x9c615b82eb05d2 0x226415d82170939 0x97429e4217856e 0x4c079800684bb) (w 0x8542d0801105ea 0x27cc01787b30eca 0x1e2d08169003a 0xa9200ec8710f65)))) (q (q (q (w 0x8c0ec81050382 0x45c2f48605059a 0x50406f85a70006 0x5e418180af016e) (w 0x3d43d0848f02ee 0x1d44313810b0eee 0x18ac4e8815b0342 0x196c2dd87d30c42)) (q (w 0x19f4308860b10be 0xafc113816b0502 0x168413085750026 0x1d9401d86d50e12) (w 0x85426180070f2a 0xd43de40078a66 0x1f3c0404007800e 0xf941fb83f50156))) (q (q (w 0x37e16786b88077 0x1e72079c20d1111 0x4163a6877304f2 0x3ce2be80f30afd) (w 0x42e3ad88af0ef9 0x9920adc3eb018d 0xfd2060ca5f0182 0x106c38e41779262)) (q (w 0x686017873882f3 0x70638286d10f95 0x766007823107f9 0x836003829b144d) (w 0x1e8210ac9dd000d 0x1e542b48095041a 0x1c2c385a1042a 0x8363458052800f))))))) (q (q (q (q (q (q (w 0x85621c84350f2d 0x11dc251883d04cd 0x1a3c2dd802084cb 0x299a13fc19d0ac2) (w 0x1e403d853f09ba 0x1cc401085f70cea 0x67413f8735094a 0xa2413f428d8502)) (q (w 0x5d418e427f8e6a 0x158434785bb034a 0xa3c146807900ea 0x692144c0350e6a) (w 0x19dc2dd896f0e76 0x1d414785610d1e 0x1cc4146847700f2 0x13742bc40758512))) (q (q (w 0x19d4185853f057e 0x842dd85f70c5e 0x1cc40ce807900f6 0x1d439a887d0512) (w 0x137c29d4075851a 0x14cc024807900f6 0x15c01e80550b9a 0x69601f80590082)) (q (w 0x17340d285d50ce9 0x10402b803d00aa 0x1cc403a803f00b2 0x97203ac27f006a) (w 0x696281807900f6 0x17dc0ce82810041 0x1cc4281896f0cea 0x10403a8729006a)))) (q (q (q (w 0x15c01f8059007a 0x8613f81a100aa 0x1d6503832b0739 0x63416787070751) (w 0x11242238739000a 0xfac0ad88030862 0x1c4414a80c304ee 0xfda0adc2850042)) (q (w 0x18b4307824f013e 0xa14160830b046a 0xafc2d283f6833b 0x90417488470616) (w 0x31c002819d0e32 0x108438e83e10682 0x56e142815b0e1a 0xae4033c1e900cd))) (q (q (w 0x1c642bc8241056e 0xc2415f82c1059e 0x1a6c34885bd0616 0x1de142807900ee) (w 0x125416788470751 0x1c3414a807701de 0x1c440ad8721083e 0x27a203bc2850042)) (q (w 0x21241d4415b8b12 0x1dc38a8285132a 0x14f427c8300833b 0x1c6439c86770b2e) (w 0x158416882db0d1e 0xa1403c807b033a 0x1e639880770e2a 0x1a5c17b863d0649))))) (q (q (q (q (w 0x168c03b86950456 0x8438884b507a2 0xb6c0ce407980f2 0x1dc38a80790e72) (w 0xce2ab803280f3 0x1ce203cc07902f1 0x1c5416782db0c1a 0x67403c872100ee)) (q (w 0x1e62cb858c80ef 0x1c4403b817d0e69 0x2204388407b8042 0x8603b87350042) (w 0x10403d81a50e51 0x15c01f8059007a 0x1cc4010872100aa 0x68403b8735006a))) (q (q (w 0x1c92010c0770e6a 0x1dc39a802104be 0x7c0b884d48043 0x1e9c01a87a8807b) (w 0x1b413882ba807f 0x19940ac404180d6 0xae014802b10de 0x1c1202ac1a30dc5)) (q (w 0x106c377402b8056 0x1662d0802a80af 0x200a03bc4210dbd 0xa5c013407b888e) (w 0xac02c856904da 0x1541a586670c3e 0x941a586670bf6 0x252015c4690052)))) (q (q (q (w 0x1be42d086ed10ca 0x272438040558056 0x1b9a02cc02b0df2 0xa43e987e10c4e) (w 0x107436f802f0e12 0x22da0acc0550de6 0x1b8c0ac85f50502 0x16420e86df087a)) (q (w 0xac37c8029004a 0x1bba012c0550de6 0xac37c802502d2 0x204c32b8220804b) (w 0x12bc0c88819068a 0x1b7a014c02b0df2 0x1c1405e8055883e 0xa5402a4059804a))) (q (q (w 0x11e402c857700ab 0x94382849f0cae 0xac37c84af0322 0x1b8202cc0290de6) (w 0x3fc012870500aa 0xa4379802b0df2 0x9420f870480ab 0x11ec45d41598de6)) (q (w 0x1b7c14a80c1017a 0xd0c19f805502b2 0x12bc07f802900b2 0xa601586f90322) (w 0x1c14061841b0de5 0xa43778077004a 0x1bba02ac0250e0a 0x9438280290842)))))) (q (q (q (q (q (w 0x281c18983f480b3 0x1b7c14a86e10ab6 0xac37c805500b2 0x1c1401480568057) (w 0x233c03b4055804a 0x1bbc01580550de6 0xa601287050052 0x158434785bb1295)) (q (w 0x1b8c14780250e0a 0xa601287050052 0xfd407e891d0599 0xae2cb820b13d2) (w 0x1b9c13d8617004d 0x9601287050052 0x9e05480650231 0x245c15581df0989))) (q (q (w 0x23404586050bae 0x4941d585df00ba 0x1aa417086ff05ca 0x942e9823b0f9a) (w 0x11dc06c40298042 0x8041984055895e 0x4ec131405787ea 0x842e0405984ce)) (q (w 0x19601085c280bb 0x16ca03bc0210b89 0x842e3408b8042 0x942e5408d804a) (w 0x8414940c18042 0x843e440d9804a 0x942d34125804a 0x56601285ae8277)))) (q (q (q (w 0x16c20b8c0250b55 0x940014179804a 0x9401085de8007 0x676012862882fb) (w 0x6a20d0c0251355 0x19020d1c0250042 0x8420641a5804a 0x5fe010817e8353)) (q (w 0x77e01280211099 0x4ae01280210255 0x80601080250589 0x88601080250531) (w 0x96012802105cd 0x172010c0210381 0x744269405d8276 0x10ac1d7845e8383))) (q (q (w 0x294a115c3e30882 0xe7c3db425d8466 0x98e51b885c84bf 0x14e212fc04904bd) (w 0x1a1c33b882503f6 0xa4213bc5030d1e 0x22fc2768491074a 0x20c2be869f0d3a)) (q (w 0x1bfa041c4710a06 0x3ea13fc415015e 0x65c01940fb85e6 0x13da019c0ef07c2) (w 0x85e10b81d103d2 0xa0615381b909b1 0x136a07ec0fd0f9d 0x4a2144c4770a42))))) (q (q (q (q (w 0x39c0a182df0166 0x18dc06080650652 0xe2c0f286450c8e 0x14e40228537044a) (w 0xc3c1d286770a06 0x1a8435188bf10e6 0x140c21985b50d3e 0x2ce4ad83fc808b)) (q (w 0x60a02cc24300b1 0x6a2060c0d90be2 0x8cc3cb80cf066e 0x12b43b680950f46) (w 0x15943c582970966 0x1c360827d0ad2 0x1d1a04ac5a1005e 0x1c0858095034e))) (q (q (w 0x157c01f85330492 0x7ac0da403f805e 0x25fc3cd40958366 0xb5c03940d9850a) (w 0xa5405e826681cf 0x4a62ab83f6817b 0x25fc3cd841f0e95 0x62c4844143843a)) (q (w 0x2720c1c487013a 0x1a2442c81830362 0xc841b283670ac2 0x1c2c00b8370813b) (w 0x75c115842b01b6 0x17fc04982710882 0x29c2af86fd02ba 0x3cc0c08212802f)))) (q (q (q (w 0x60c3408163140e 0x21644128a21113a 0x295c2b086890d0e 0x7cc0f4809d002e) (w 0x50c27b80a703de 0x168c26e89e91226 0xe641f983210aea 0x7341c940178656)) (q (w 0x117c418813f0796 0x1ab4275843109f2 0x3d417c80cd0e5a 0x1a1c41287d312f6) (w 0x44c23f84d10ac2 0x1f3c05580a9021e 0x27a41f9832b002e 0x10cc03e8740802f))) (q (q (w 0x1d1c3a884d10ac2 0x27a43e780ab021e 0x10cc42e407d883e 0x8743a387510942) (w 0xb3c4ad4093883e 0x1442c0809d832e 0x141435540cd85c6 0x10cc10987a510c6)) (q (w 0x13b441280cd042a 0x1584344868710b2 0x82410d834e819b 0x26c029822f0b32) (w 0xa5424d8a6112b6 0x10cc1f687730312 0x1ed43d3803708d6 0xd442af80cd144a)))))))) (q (q (q (q (q (q (q (w 0xa5424d40cd8126 0x19fc3bb809b0312 0x1d942eb80370466 0x11ac2b088790d12) (w 0x244c04980cd0f72 0x57c07783e500fa 0xe741fa855707aa 0x15d42d1801701ee)) (q (w 0x1ef200bc9e909ba 0x1e4203ec7b912fe 0x288420d878f12fe 0x1e544ea87908127) (w 0x14343c587890f1e 0x2094049832101ee 0x1584344868710b2 0x13d4055837f09e6))) (q (q (w 0x157c4f48579002e 0xc0411486ba802f 0x14c06d82cd0412 0x1ff422e8131022e) (w 0x4c41cc83f507ca 0x14c23e839708ba 0x24e2b7811703ea 0x21bc26a817501c5)) (q (w 0x155c438833709f2 0xc0c240cd8ab6 0x38e07d858e8007 0x702079c13d06c5) (w 0x1f941fb40f78312 0x25c432e83d50c2a 0x1eb4119816b0b9e 0x43e3b7875d0f5e)))) (q (q (q (w 0x140c16182490cc5 0xbc00380350eba 0x43c26e865e8227 0x4c1308a670092) (w 0x9b400380350586 0x44c01785a10ad2 0x12dc02386270062 0xc601a81690a2a)) (q (w 0xbc00382690025 0x168436c85150492 0xbe0188047006a 0x492018c6af0461) (w 0x96a01ac0ed0bc6 0xbc3d84047810a 0x19603283108093 0x1f4c16c811d060d))) (q (q (w 0x43e34885bd0d0e 0xfdc19780a900a5 0x862054c0ef07ea 0x136426a81370776) (w 0x47612384e88227 0x49601f869b0f51 0x3ee4e687ed01f5 0x1782098c5950c71)) (q (w 0x2ee05d81470c12 0x42401181790bd9 0x225c13c8153016e 0x1db423a88670e56) (w 0x168c2a681310f4a 0x209436086b50f56 0x1a442de86870fa6 0xb0442f824f112a))))) (q (q (q (q (w 0xfc3d48285046a 0xfba09ec77d0d12 0x1e943958471080e 0x23e42a6876d0f46) (w 0xfc3d4828501f6 0x168c21886870fa6 0x21c4a241698efa 0xc1c33d8109033a)) (q (w 0x1eac35f843b060a 0x16f434388250ba6 0x1a2442f824f0d22 0xa143be82350582) (w 0x4f40b4803f0f52 0x18c26e89de827b 0x1a4433b85bd0b2e 0x1ea414285610d1e))) (q (q (w 0x1afc3d582c1007e 0x4f42b040638546 0xa1403187a702d3 0x18e151803f0f52) (w 0x16f444b80fb0ed9 0x1ea414285610d22 0x34c05d4179807e 0xc14102819f010a)) (q (w 0x93c433872b03c2 0x217c3e985bd112a 0x1a1c348813d021e 0x1db416881250d12) (w 0x1ea4142817901f6 0xb0411a82a3007e 0x5a43cb40bb8f4e 0x1ea414280bb0892)))) (q (q (q (w 0x2ee3d382a3007e 0x19ec06a820303bd 0x217c2e9824f054e 0x29206ac2c1046a) (w 0x940a3841f0086 0x8040fe85e90c0e 0x48406a862b060a 0x1ad447382c1050a)) (q (w 0xa8c35f87e31086 0xfc3d480bb0f56 0x21c0838034804b 0xa9c33d82030246) (w 0x18ac30785d3049e 0xd616082350c5a 0xd418389110049 0xb0414286b51086))) (q (q (w 0xa8c35f87e311ce 0xfc3d480bb0f56 0xf1427f848a804b 0x3b42f2808b011a) (w 0x46c04381f70736 0x1b04153867b02aa 0xc140f088950ba6 0x217c1278109004a)) (q (w 0x16f418382350d12 0x1ea414281250d22 0x30201ac2c1007e 0x23643eb833b02a6) (w 0x18c29582270f46 0x40c2c787970c7a 0xad42cb860d0f4a 0xb4416987ab0eda)))))) (q (q (q (q (q (w 0xd416782d50d7e 0x1a3c42f8665112a 0xa8c01281250d12 0x18f2012c03f0f52) (w 0xc0404b858f0a56 0x3201ac597056a 0x962006c2bd0596 0x1ea2021c717047a)) (q (w 0x1a1a031c03f050a 0x25fc2b0832102ee 0x1e9401f87a908d6 0x1ea4031885c810f) (w 0x22e27c8431007e 0xff2046c0250ef9 0xc844f489df0126 0x106c3c5828512fe))) (q (q (w 0x1e9c01f87a90f2e 0x18f428e85270f4a 0x22e04587ab0892 0x1eac21888410249) (w 0x23204bc2cf0c7a 0x21443d440bb85d2 0x2ec3b6827b007e 0x25c177808c8177)) (q (w 0x35405d87aa81ab 0xfc3d482cf012e 0x280c3be40978862 0x3413840bb804a) (w 0x11dc143400d8482 0x90421487a301ab 0x1df43d288890a06 0x1ad42d485810afa)))) (q (q (q (w 0x22c2188687104a 0x18c2b087a7012e 0x29a031c03f0f52 0x22c03c40ed8076) (w 0x2ec03187ab012e 0xdfc0a4805480c7 0x25ac18387a5057e 0x1a4444488250b7a)) (q (w 0x165c2b087ab0d0e 0x117c22e87a70282 0x1db413d806306ae 0xfda03cc03f0f52) (w 0xfc3d4827b002e 0x22c47880ee8117 0x15e426e899d09f2 0xfc3d4827b057e))) (q (q (w 0x3c41bf408b88ee 0x39448b877d0b12 0xf40d74097827e 0x78c0ca818f0a46) (w 0x22c182821f012e 0xf0c03188e308b6 0x1a242e983cd0796 0x1e9423b86910b7a)) (q (w 0x1584343882512d6 0x1e9c444876d04f6 0xfc3d4807907a2 0xf4008808c807b) (w 0x2094444896b0f4a 0xf443d385610d0e 0x1ea43b6827b00f2 0x244c1664011807e))))) (q (q (q (q (w 0x277c0ad8a09007b 0x1aca045c9e90416 0x1eac4448011015e 0x158434387d30116) (w 0x18c03c83d1079a 0xfc3d4876d04f6 0x117c26e883a8023 0xc2415f81410af2)) (q (w 0x9ec03188890faa 0x89c01f87a90eda 0x1e44db87aa80f3 0x1a3c34886770b7a) (w 0x18c1ab87a70ac2 0xfc3d4876d04f6 0x46008875b0117 0xff204bc06306ad))) (q (q (w 0x165c049808d1042 0x18c47187ab13d2 0x156c10b80ee81cb 0x3f4387874681e3) (w 0x11dc1ee84ef01e2 0x15ec4b582f90f4a 0x18c471879701ca 0x1a1c3e98825059e)) (q (w 0x1db413d87a70ac2 0x248a072c03f0f52 0x26cc2c482ff025e 0xbe44b587a50af2) (w 0xb3c03189df0f56 0x9ec2b08687104a 0x3c601f87a90eda 0x1e43ea83470f55)))) (q (q (q (w 0x1e9c07280f080f3 0x1e2008c011012e 0x22c33b85bd059e 0x1d6c2b0868f0d22) (w 0x4425384af0f4e 0xfc3d4876d04f6 0x165c43580e28023 0x78a03cc0630f56)) (q (w 0x22e096810d097e 0x15435381d1004d 0x22c49184f700a6 0x1c40f4801f0886) (w 0x12bc03a806304e2 0x26f4094401f8322 0xefc22f836b017a 0x1d403683cb07b6))) (q (q (w 0x15e2013c191095e 0x7e0318027003e 0xf3409683730ff9 0x7c2c48923065e) (w 0x644257807500c6 0x5d402f401f811a 0xa3c2b0868f0b76 0x26a013c03f0f52)) (q (w 0x7443358173009a 0x11dc3ee80ef023a 0x1e9c08585cf0f4a 0x1a2442c80270eb6) (w 0x7c3ad828f0ac2 0x1ea43d3807900ea 0x4604b8011007e 0xadc16782851051))))))) (q (q (q (q (q (q (w 0x1eac046803f0f52 0x7e0fa81e90416 0x53c14a80d704cd 0x3bc3ad8189025a) (w 0xcbc1fa83fd07f6 0x1d400f84f71246 0x18c3d2891309f6 0x137401f87a90f4e)) (q (w 0x45c268808c803f 0x74c46e40279116 0x1ea401383fd0642 0x1c6c0544027807e) (w 0x1f3c013805581de 0x13c400f84dd09de 0xb24046401f803e 0x632013c04d06fe))) (q (q (w 0x14c40568173001a 0xeec1fe81630386 0x212c19787d90226 0x1df42c482cb03a2) (w 0x1542bc847f004a 0x7c013807513be 0x10ec060400d8f46 0x284413b82370f2e)) (q (w 0x1a6c043898110ba 0x15e45008589050a 0x1eac04184fb0efa 0xfc3d487a509be) (w 0x7c00689df004a 0x1e8c12b80970f4e 0x2224414400d8022 0xfc3d4876d04f6)))) (q (q (q (w 0x1e5c0af8410803f 0x76a013c03f0f52 0xccc013833b02fe 0x18c36088230926) (w 0x199434387d30d12 0x1ea413d85610d1e 0x26e2013c469007e 0x1eac01384f900c6)) (q (w 0x1e9a00fc76d003e 0x1e8c006801f06ae 0x1e9a006c0630022 0x42403240118176) (w 0x93c087838901a6 0x217c15f8589060e 0x8cc34885bd0d12 0x7e34387d30d66))) (q (q (w 0x21405282210bd5 0xc1c127810f01a6 0x16f4344885f10b2 0x1f4c35982330d22) (w 0xec19840278d0e 0x17e02780ab07fa 0x105c3d183490e7d 0x17c34682f10c62)) (q (w 0x1df4057801f06fe 0x1b04012816d0d66 0x14cc12b800d00c6 0x1f4c344885f10b2) (w 0x1a1c412896b0f4a 0xb6c008827b0ac2 0x2382008c03f0f52 0x89c480816b06b2))))) (q (q (q (q (w 0x28402f8746803f 0x9443d2815906fe 0x11ac237832700ee 0x16dc24682c70aa2) (w 0x5b4360872313a2 0x1584344885f10b2 0x1e9c142800d0f16 0x137401f87a91406)) (q (w 0x37c4b540658af2 0x1b63d387a50426 0x1b407b80ef07e9 0x1db41208321090a) (w 0x1a1c41284ed0022 0x137400f875b0aea 0x1a3c33b85bb0af2 0xa142b0868910b2))) (q (q (w 0x343c58a030f4e 0x943be806502ca 0x352036c03f0f52 0x23743d287a301ee) (w 0x1940b2806d12fe 0x15e426e801f0eb6 0x1e9c008876d0482 0x2164012877d1406)) (q (w 0x1a3c2dd86770d12 0x343c582850ac2 0x18c200fc03f0f52 0xccc3cb880b0222) (w 0x11a428188730ca2 0x1e9c008876d00c6 0x158434786651406 0x1ea4006878b050a)))) (q (q (q (w 0x1df400f82cb007e 0x70c0d54065804a 0x212c0e884c10e16 0x11dc3ee80ef0066) (w 0x4aa036c24109de 0x11ac26482dd046e 0x137c4bf885d023e 0x1b43d28213010e)) (q (w 0x7c2c480650f46 0x217c276882502da 0x1584344868710b2 0x1db450187a7050a) (w 0x3401f87a90022 0x56a006c0250efa 0x165c012877d0d92 0x343d5806313be))) (q (q (w 0xa4000817c801b 0x11a000c8430476 0x140432940118112 0x9607684c6803f) (w 0xa61bc837500b9 0x1e12003c0070f7d 0x11fc08e40138026 0x5cc026837e807f)) (q (w 0x15e2023c03f0cd6 0x69202ec3f7022e 0xbec00640638466 0x6e00d879080cb) (w 0xc84048817b00f9 0x18c41fa809f0156 0x1d4411983e1000e 0xba40b040778a66)))))) (q (q (q (q (q (w 0xc7c3188583014e 0x90440588cf0cb2 0x290403b407987c2 0x1d4400380790eee) (w 0x1dc50187bc80ef 0x1e601784f480ef 0x1302041c02f0975 0xbc25c4085805e)) (q (w 0x226017874e810f 0x1e4a045c02f0f3d 0xbc3dd408d805e 0x26e0178774812f) (w 0x1eda050c02f053d 0xbc36840a5805e 0x2ee01787628153 0x292205ec02f0541))) (q (q (w 0xbc51e40c1805e 0x35601782a881a7 0x72a06bc02f1461 0xbc49b40df805e) (w 0x86017802081c7 0x99a017c02f00d9 0x2462036c0c3052a 0x3fc10d8095045e)) (q (w 0x3cc03640958322 0x12bc04a406d93f2 0xa140034095806e 0x2c623d80b081cb) (w 0x9c2076c4770a31 0x11e444840f18482 0xd634b803481e7 0x1a07bc24701ed)))) (q (q (q (w 0x168c18a40fb9436 0x40e142816c81ff 0x27a2083ca33000d 0xf8c00640938126) (w 0x4361c0800c8217 0x32087c3830019 0x1104006411b887e 0x486222800c823b)) (q (w 0x32091c42d0019 0x10bc00641258856 0x4b62128384801b 0x2a097c42504dd) (w 0x109422c400b884a 0xd61768034827b 0x3c2049c09313bd 0xf341e5849b0b12))) (q (q (w 0x14ba09fc03706da 0x3fa0a3c8731182 0x8d4288414f8216 0x16404c826682a7) (w 0x29426f809680b3 0x26c06b84988133 0x11ec23c80a682ab 0x58608583f682b7)) (q (w 0x1fbc4828a430245 0x494527800c82d3 0x5ac0b483f482d7 0x10620b4c10b02c2) (w 0xb04009416d8322 0x137411f809882e7 0x1f4c13f808a8133 0xcc430583d70626))))) (q (q (q (q (w 0x35c486815502a6 0x27c00982bf0136 0x48a0bbca0307ee 0xc6c4a941798862) (w 0x7b425a822c82f7 0x5f61e8854b0a92 0x1d12065c0cb0679 0x4aa0bfc08b0516)) (q (w 0x132408f81fb02ce 0x16a43e684891152 0x1a7432a866d0a72 0x16fc2e489890ce6) (w 0x49a095c2330bae 0x49e1e385070d32 0x8605c80b70041 0x2e600281cd01d9))) (q (q (w 0x14a076c8150091 0x237202ec4f700ba 0x5200dc78d0036 0xe441fa40118022) (w 0x42c0b08949001a 0xe240a281a2802b 0xafc2c48305060e 0x1d9407b8776828b)) (q (w 0x22e433f823302ca 0x3de003809104aa 0x58c24f807106c1 0x11a43d9818b095e) (w 0x19f42eb81650eca 0x16243c3867f112a 0x3dc04f83fd065e 0x156c1ea8557057e)))) (q (q (q (w 0x1c642f800701de 0x12bc0b184cd0939 0x1ecc0b287650316 0x137446e848d1202) (w 0x1a2442c80710af2 0x155c00387b90ac2 0x3de29980ef0ab6 0x4ec31a841b0031)) (q (w 0x137435584cb06f2 0x1c0af86d50af2 0x11ac08580ef02a2 0x125414a893a8033) (w 0x58c0dc8019055a 0x1c0af855b0aae 0x1ef200cc0ef0312 0x137c09dc5710b46))) (q (q (w 0x640b2848909ba 0x8cc3bb823908d6 0x137409d40198cfe 0x643b288790b9e) (w 0x1a242eb885909da 0x11ac00383d50ac2 0x83c17e401981ca 0x125413381ad0272)) (q (w 0xc8435541398312 0x8c209dc3e107ea 0xc4c4044167862e 0x15e40c1c2310303) (w 0x25aa0c2c3e107ea 0x1e6c3b5879d05b6 0x63621980508317 0xff2082c1050f05))))))))) (q (q (q (q (q (q (q (w 0x27543c1418f82ce 0x10cc4e786b51496 0x1e7403f877a8323 0x1ad203fc1910f36) (w 0x62a0c8c0d3109e 0x104097418b831a 0x48a020c1c50dfa 0xa220c6c00d0fde)) (q (w 0x4d419e41958e16 0x2e40a481190fe6 0x1e8205cc195025a 0x1d443bb878704f2) (w 0x4d642789ce8233 0x5263a289cf0ea1 0x1d143a0863f0ea1 0x46c4a48122833b))) (q (q (w 0x16220cfc10b0c62 0x244c0184015802a 0x1dc434986aa8063 0x15e415f80910466) (w 0x27c1fa80310642 0x216403c83e10c62 0xc606b8a2f0d12 0x9520d1c1f90f0d)) (q (w 0x21c0cd881f04ba 0xcc44fd890d00b6 0xafc08b86af015a 0x28bc344885f030a) (w 0x27c01c80a101ae 0x1e431883e107ea 0x109c09540318062 0x97c07182b310ea)))) (q (q (q (w 0xe604b80a50132 0xcc431581451219 0x1abc0cc884310be 0xafc08b827302aa) (w 0x2a406b81830af2 0x27c04b80890136 0x18c40cf83e107ea 0xc406f800700f2)) (q (w 0x168c0c080568063 0xc403c83e107ea 0xfdc4a4818c8063 0x257a02bc10b07ea) (w 0x28bc34388250316 0x57425f405b80ae 0x1ab408c4015802a 0x10c40908005002a))) (q (q (w 0x25240068123021e 0x42c1fa83f70656 0x1f4c412805b0062 0x13440268054802b) (w 0x2b402a408786fe 0x252404381170592 0x3bc21981b6810f 0x28604383f7098e)) (q (w 0x12c16080a3004d 0x273c3b5877b0206 0x414275881b0292 0x35c05088c901ea) (w 0x217c42c805b0062 0x16f43e988250d12 0x28bc34380150d22 0xff419080f6802b))))) (q (q (q (q (w 0x46404383f7004f 0x1a1c3e980150f7a 0x130c01880d7145e 0x267c2bc401580b6) (w 0x12e2c4815d00ba 0x16e0288187039d 0x1f402580f5109e 0xc844c083e101ae)) (q (w 0x1e0a050c95d0656 0xb043b3877f05e2 0x1ab421888e30122 0x1a7c0d188c901ae) (w 0x28404388c90192 0x54318809f1292 0x93a00ac03101ae 0xfdc04f808702e6))) (q (q (w 0x25ac4e780a50216 0x186430d885f0d3e 0x28e1198089019e 0x12c02d847301a5) (w 0xc844c083e101ae 0x12202dc95d0656 0x1ab4466843111c6 0x21c00982c104e6)) (q (w 0x22c318894900b6 0x1c04480970146 0x35c00a809b01be 0x4544ba40158062) (w 0x168c1e8898d08ca 0x56018801500b7 0x2584092843100a1 0xc60c5810b07ea)))) (q (q (q (w 0x1ee407d801912f1 0x1a1c41280310147 0x29a018c0d70ac2 0x4340b080c99096) (w 0x57c35e8024819f 0x3bc05383f6804b 0x33c0128433036e 0xec1bf87cf0b12)) (q (w 0x258c092410380be 0x43bd41058216 0x4144e784370ed6 0x3d4356857f0862) (w 0xc400a80d10206 0x1a1c3e988250d12 0x24e2000c0d70ac2 0xff409480ef12c2))) (q (q (w 0xafc048809f07ee 0x43602f837f0f9e 0x42401185db0021 0x1acc16088970122) (w 0x8cc08680f50f0e 0x1f4c2de80010eee 0x35c2b086870d22 0x6018801501a2)) (q (w 0x56c208831312b1 0x25fc53b401187c2 0x10c400881cf04ea 0x1584343882500a2) (w 0x18c406880d700ee 0x54000895d0642 0x35c0fc80d28023 0xc84318809f1192)))))) (q (q (q (q (q (w 0x46008800112ba 0x79c4b081d509b1 0x94011c90d059a 0x2ac008837f0f9e) (w 0x41ff863112ba 0x10c0104001802a 0x18cc0468127003e 0x1a8433b869f0c36)) (q (w 0x22c23a809712d6 0x186c12d869d0132 0x25c052896b0d3e 0x1a7c31980990276) (w 0x8cc04b80a512d6 0x93c08483068023 0x183c2de80b700c6 0x1a7c352872f08da))) (q (q (w 0x33c4e7843300e6 0xdfc3e782bf0b12 0x8cc05480d100be 0x7e04d80d70076) (w 0xf8431886bd014d 0x7e01d801f0116 0x93c0b589bb0c15 0xfdc1fa809f12c2)) (q (w 0xc24182068043 0x183c30d8677016e 0x1a84397881508da 0x10cc03981510d3e) (w 0x42c07789cf118a 0x2a4457802107aa 0x4c1608233012e 0x35c04d8011003e)))) (q (q (q (w 0x400a80df000e 0xdfc3e780228043 0x18c44ae80ab0047 0x4400f80210116) (w 0x404d80df000e 0xfc2000c01501ae 0xafc0484011904a 0x2ac2798517003f)) (q (w 0x280c46480d7013e 0xff40b3823e8043 0x400a802107ee 0xcd44b483ac8043) (w 0x6ec0a080290a1e 0x81407481df037a 0x26c433d82a7060e 0x186c2e985bd016e))) (q (q (w 0x1a7435086a50e5e 0xb044e784330d3e 0x145c0718176804b 0x18c44ae80ab09e6) (w 0x4c012808b061a 0x26c0468007014a 0x232407a80210152 0x29742d18a03029e)) (q (w 0x5406880d70002 0x1a2c2c480168003 0x5e00080d707ee 0x5c085884f0315) (w 0x213c03f401781ae 0x5e06b801702d2 0x8634580fd143d 0x57c219884f036d))))) (q (q (q (q (w 0x35c010810b01de 0x2ac00f837e804b 0x57a00fc3f7013e 0x3d400f810b026a) (w 0x35c00b80251192 0x9aa00bc001002a 0x1c407b837f0642 0x130c344801f004b)) (q (w 0x1ddc11980a30ac2 0x5406b80170f7a 0x23cc00140178002 0x7fc0ab8409080e) (w 0x38c23187fb0ba2 0x11d4276869f0152 0x2dc052896b0d3a 0x227c34f861b0d66))) (q (q (w 0x35c052825f12d6 0x22c04b800701be 0xe00b809b0466 0x5544f880110c15) (w 0x29c16081e708fe 0xcac009837f041a 0xfd4010809f0156 0x1c000801507ee)) (q (w 0x5c432684228023 0x544397846d016e 0x42c077843300e6 0xd4400a80d10022) (w 0x1c06f80a90002 0x5c04d82330116 0xe1c09240038006 0x10415b811b00d2)))) (q (q (q (w 0x14c0ae8589038a 0x5a400580a08023 0x2ac4c083e10022 0x44ae832b014e) (w 0x2e00a80030c62 0x238c09181371459 0x13542f3812d0236 0x1f3c23f81c709b2)) (q (w 0x260402983e10042 0x257419580a70156 0xe404d40178c62 0x4400580f502d2) (w 0xcac053801701f6 0x26044ae80ab0642 0x5400183e10c62 0x13cc2b840038002))) (q (q (w 0x168c1e88465029a 0x600a80010006 0x18f4097851f0fe1 0x11f422e814b089a) (w 0x13dc4008913072e 0x165c4ef820b00ca 0xe01580ef0ab6 0x1f3c27781150489)) (q (w 0x2c00180788017 0x42cb89df13d2 0x113c07087da8007 0x13dc096811508c2) (w 0xcbc48e808f00a6 0x24c1fe8129001e 0x27a4032800300aa 0x42cb89df0416))))))) (q (q (q (q (q (q (w 0x277c0c7802a8007 0x2fc001890300f2 0x44ef89e90b2e 0xc27981151342) (w 0x27a44ef8597017e 0x643dc40018002 0x1e5406687b28007 0x3c41678195139e)) (q (w 0x1dea005c1d10392 0x46254817f03f2 0x3c200ac0e50059 0x256a00bc57900ce) (w 0x162419680a70326 0x47400282e9002e 0xfdc082800d0242 0xfd4000824112c2))) (q (q (w 0x56c32c400d80f2 0x16d406c879c803f 0x288420d801a8053 0x28dc014869f0c66) (w 0xec064401b820e 0x3400f801b01fa 0x258419083f70002 0x1f2006c07907ea)) (q (w 0x14d434f807f01ca 0x2584006816b0046 0xfdc1fa80ab0642 0x2744e7400d80f2) (w 0x16d200dc4330b22 0x42c001841b0e4e 0x13e400e402382be 0x16243ec8795005e)))) (q (q (q (w 0x744005805f0206 0x3bc08585570046 0x106c49f400b82be 0x20940058a63139e) (w 0x1a3c34388590cca 0x42c0af869b0d12 0x2e0008079001a 0x15e404080cf0b11)) (q (w 0xcdc26e8099028e 0xc8402485030ada 0xfdc1fa80ab003e 0x25c003808d00f2) (w 0x1f3c140400d8116 0x1a7423380e30ba6 0x25840b589cf00e6 0x1e41fb83f50156))) (q (q (w 0xb5c16082350116 0x1c000800d0026 0x6dc12f400d8016 0x29200ec4330b6a) (w 0xccc1a9826510ea 0x1b8417580af0816 0x65c04282951256 0xf5404b808d0066)) (q (w 0x1a7c32584330ab6 0x8e08580ef003a 0x8c0248337028d 0x22c04b808d00f2) (w 0xb3c05940238216 0x8e01180008053 0x68414185d910fd 0x59403988ff04a6))))) (q (q (q (q (w 0xa9c07581b902c6 0x183c2e9818901aa 0x1c0c34f869d0176 0x8d416082d70d6a) (w 0x3bc21980230026 0x342ab855b0216 0x2a400380970116 0x12a005c0010016)) (q (w 0xcac19780871292 0x1514041400d87ea 0x5ec06e80db06e2 0xf2c08e812508be) (w 0x5c02081f303de 0x29c00f804b00ba 0x15e400680210156 0xcbc1fb80750b12))) (q (q (w 0x92a006c3f50656 0x1f7421880178fc6 0xfdc4a480570246 0x861428142803f) (w 0x1f740088433002d 0xfdc04f801f0042 0x1fa008c3f50642 0x540b4801f8fc6)) (q (w 0xfdc000800d013e 0x44c0b140218016 0x1f3c23f81c703e2 0x83401087dd06fe) (w 0x5400880ab014e 0xcac1fb809f00ea 0x4005800d07ea 0x273c0bc85808023)))) (q (q (q (w 0xa0c127860b104a 0x8604f80891292 0xa54106816f0271 0x8405580a7006e) (w 0x22c11a82c105ae 0x4400980c1000e 0xfdc1fa832b001a 0x46000800b00ea)) (q (w 0x5b403582e90195 0x65c02c80bd095e 0x98c010c00f0aae 0x209421981b7050a) (w 0x8e14285610d0e 0xc00c8087004d 0x1d414280230f7a 0x3bc08580010016))) (q (q (w 0x1272011c01102be 0xff427c838d06be 0x65c03a801b0b6a 0x28dc52c401b8fc6) (w 0x25200dc4330036 0x65c0238027852a 0x6c3f181b68057 0x42c2ab80010866)) (q (w 0x9200dc15f01de 0x158434480030032 0x8c00d80e50f7a 0x672001c0110016) (w 0x15843438825083e 0x440af810b050a 0xd7c014401b8006 0x20944f1849d139e)))))) (q (q (q (q (q (w 0x1a6c42e868709f2 0x10cc03a8197050a 0x5e219801f002e 0x217c07b8485131d) (w 0xb0434480190bae 0x1ef433f87870ac2 0xc00d801701ca 0x155c005800102be)) (q (w 0x44077810b07aa 0x47c02280488007 0xd4404c80a50042 0x13b404480970152) (w 0x22c003801d0d3a 0x2e446e8048802f 0x16242bc837f09ba 0x7441fe8321065e))) (q (q (w 0x1a7c3198017010e 0x40058075003a 0x44077800f0216 0x3e001808b000e) (w 0xc14300822303b9 0x16f40ac824d054e 0x11ac236860f0ba6 0x1cc34f869d0d4a)) (q (w 0xb0416b86b50012 0xa0c0078013046a 0x2a407781510112 0x42c0038433012e) (w 0x26001808b0022 0x6e40c487d102c5 0x97c50087fb0176 0x25c04c80a501c6)))) (q (q (q (w 0x1a74276869f0c66 0xa54472813e801f 0xccc0ba8047007e 0x1240a381bf08d2) (w 0x1a7c319800f0056 0x25c0008075003a 0x8d401380ec801f 0x2400780130182)) (q (w 0x1c04b808b0866 0x155c00580010006 0x44077810b07aa 0x40407c84808007) (w 0x2b44bb811105d2 0x75422f804f0266 0x3432c80b50632 0xf841fa80c70482))) (q (q (w 0x281a004c6311292 0x92c10887dd01e6 0x1a1c27c882500c2 0xa140c8856110ba) (w 0x2e19083e1002a 0xb0416b85f9049d 0x2240098283046a 0x4cc005800d800e)) (q (w 0x27c05a845f0862 0x31c4de800907ea 0x4001863107c2 0x1584413824a8017) (w 0x20642098431001f 0x1b2c1c6401187c2 0x5e1a280b108f6 0x3a00cc35d0821))))) (q (q (q (q (w 0x25dc062804d002e 0x27c00a82850022 0x1400c8431001a 0x2c1a080750656) (w 0x26f41fa809f0012 0x18c400083e1018e 0x56c37b40098006 0x52005c34d010a)) (q (w 0x27c00580c10022 0x256c174880300da 0x29c0c9826704da 0x31c03d80050c62) (w 0xfd43e18313140e 0xc00480c307c2 0x240c11f40038002 0x8d4073400592ea))) (q (q (w 0x1c045801301c6 0xc02d8078800f 0x1de423581528013 0xafc04f841b0f1e) (w 0xfdc05584f30a2e 0x53c1eb8a0314ba 0x242005c0030012 0x280c142800b0952)) (q (w 0x13cc28b82bf013e 0xc00483f70156 0x8fc00281d88017 0x53c003800b01de) (w 0x160018a5d1406 0x145c03783c102f9 0x5340a584f3027a 0x168c1ab83d108ca)))) (q (w 0xc0048005029e 0xc1f080fe800b 0xad401e4003800a 0x27a401a820b13be) (w 0x80030262 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u126 (R u112 (R u106 Z2367 106) 112) 126)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2002418 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1124 7),(R u44 Z2174 44),Z3521⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u26 Z1386 26) 32),(R Z2537 u114 114),Z3839⟩,⟨(R Z631 u69 69),(R u32 Z1589 32),Z2810,Z3971⟩,⟨Z916,Z1886,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4085⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1168 32),(R u44 Z2243 44),Z3589⟩,⟨(R u26 Z424 26),(R (R Z1427 u90 90) u96 96),(R Z2645 u123 123),Z3884⟩,⟨(R u7 Z695 7),Z1693,Z2844,Z3995⟩,⟨(R Z973 u52 52),(R u7 Z1967 7),(R u126 (R u112 Z3302 112) 126),Z4131⟩⟩,⟨⟨(R u6 Z257 6),(R u121 Z1255 121),(R u112 Z2410 112),Z3670⟩,⟨Z506,(R u32 (R u26 Z1482 26) 32),(R Z2699 u114 114),Z3921⟩,⟨Z739,Z1777,Z2886,Z4018⟩,⟨(R Z1027 u5 5),(R u71 Z2004 71),Z3372,(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z302 71),Z1354,(R u112 (R (R Z2484 u108 108) u110 110) 112),Z3786⟩,⟨(R Z578 u108 108),Z1547,Z2757,Z3944⟩,⟨(R u65 Z834 65),Z1829,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4044⟩,⟨(R u6 Z1069 6),(R u121 (R u106 Z2093 106) 121),Z3427,(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1130 7),Z2185,Z3548⟩,⟨(R u1 Z376 1),(R u26 Z1390 26),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3859⟩,⟨(R u6 Z644 6),(R (R u32 Z1612 32) u64 64),Z2815,Z3977⟩,⟨Z926,Z1905,Z3246,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1186,Z2317,Z3614⟩,⟨(R u106 Z454 106),(R Z1451 u61 61),Z2680,Z3897⟩,⟨Z709,(R Z1715 u42 42),Z2849,Z4003⟩,⟨Z986,(R u7 Z1976 7),Z3318,Z4137⟩⟩,⟨⟨(R u70 Z272 70),(R u121 Z1261 121),(R u112 Z2414 112),Z3696⟩,⟨Z521,(R u126 Z1516 126),(R Z2722 u61 61),Z3929⟩,⟨(R u112 Z769 112),Z1789,Z2906,Z4026⟩,⟨Z1039,(R Z2033 u48 48),Z3380,Z1039⟩⟩,⟨⟨(R u71 Z310 71),(R Z1373 u123 123),(R u57 (R u50 Z2490 50) 57),Z3803⟩,⟨Z590,Z1571,(R u126 Z2781 126),Z3950⟩,⟨(R u50 Z858 50),Z1841,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4065⟩,⟨(R u70 Z1093 70),(R u121 Z2102 121),Z3469,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1148 71),(R (R Z2217 u108 108) u123 123),Z3568⟩,⟨(R u65 Z396 65),(R u32 Z1394 32),(R (R Z2615 u52 52) u59 59),Z3864⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),Z2823,Z3981⟩,⟨Z933,(R u70 Z1938 70),(R (R Z3263 u123 123) u125 125),Z4109⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1216,Z2382,Z3619⟩,⟨Z478,Z1459,Z2690,Z3905⟩,⟨(R u71 Z721 71),(R Z1742 u114 114),Z2857,Z4007⟩,⟨Z1000,(R u71 Z1991 71),Z3323,Z4155⟩⟩,⟨⟨(R u70 Z279 70),(R (R u26 Z1293 26) u58 58),Z2420,Z3757⟩,⟨Z527,(R u32 Z1535 32),Z2745,Z3933⟩,⟨Z792,Z1799,(R u57 Z2927 57),Z4031⟩,⟨Z1048,(R u112 Z2054 112),Z3386,Z1048⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u26 Z1377 26),(R u57 Z2499 57),Z3826⟩,⟨Z609,Z1576,(R u126 Z2788 126),Z3956⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1850 u108 108),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z4072⟩,⟨(R u70 Z1100 70),(R u121 Z2109 121),Z3501,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1155 71),(R Z2222 u123 123),Z3574⟩,⟨(R u65 Z409 65),Z1411,Z2636,Z3880⟩,⟨(R Z682 u110 110),(R u65 Z1676 65),Z2837,Z3987⟩,⟨Z942,(R u70 Z1950 70),Z3295,Z4126⟩⟩,⟨⟨Z189,(R u57 (R u26 Z1226 26) 57),Z2399,Z3645⟩,⟨Z493,(R Z1477 u125 125),(R Z2694 u114 114),Z3912⟩,⟨(R u71 Z729 71),Z1760,(R (R Z2881 u52 52) u64 64),Z4013⟩,⟨Z1004,(R u71 Z1999 71),Z3333,Z4161⟩⟩,⟨⟨(R u7 Z287 7),(R Z1344 u59 59),Z2434,Z3778⟩,⟨Z556,(R u32 Z1540 32),(R Z2751 u125 125),Z3940⟩,⟨(R u1 Z806 1),Z1812,(R u121 Z2943 121),Z4038⟩,⟨Z1057,(R u57 Z2078 57),Z3412,Z1057⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1381 32),(R u121 Z2528 121),Z3830⟩,⟨Z622,(R Z1582 u96 96),Z2806,Z3967⟩,⟨Z903,Z1869,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),Z4078⟩,⟨(R u7 Z1116 7),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3512,(R u7 Z1116 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1126 7),(R u44 Z2177 44),Z3522⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 (R u26 Z1387 26) 32),(R u50 Z2548 50),Z3841⟩,⟨Z633,(R u32 Z1608 32),Z2811,Z3972⟩,⟨Z919,Z1892,(R (R Z3236 u59 59) u64 64),Z4086⟩⟩,⟨⟨Z88,(R u32 Z1172 32),(R (R u44 (R Z2249 u42 42) 44) u48 48),Z3591⟩,⟨(R u26 Z433 26),Z1428,(R Z2646 u123 123),Z3885⟩,⟨(R u7 Z701 7),(R u50 Z1696 50),Z2845,Z3996⟩,⟨(R Z975 u52 52),(R u7 Z1968 7),(R u126 (R u112 Z3304 112) 126),Z4134⟩⟩,⟨⟨(R u6 Z261 6),(R u121 Z1257 121),(R u112 Z2411 112),Z3684⟩,⟨Z510,(R u26 Z1487 26),Z2700,Z3922⟩,⟨(R u32 Z745 32),Z1778,Z2891,Z4020⟩,⟨Z1034,Z2011,Z3373,Z1034⟩⟩,⟨⟨(R u71 Z303 71),(R Z1370 u123 123),(R u112 (R Z2486 u108 108) 112),Z3787⟩,⟨(R Z579 u108 108),Z1549,(R u50 Z2759 50),Z3945⟩,⟨Z840,Z1831,Z3096,Z4045⟩,⟨(R u70 Z1086 70),(R u121 (R u106 Z2096 106) 121),Z3443,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1139 71),(R Z2196 u59 59),Z3563⟩,⟨(R u1 Z379 1),(R u26 Z1391 26),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3860⟩,⟨(R u6 Z647 6),(R (R u32 Z1613 32) u64 64),Z2817,Z3978⟩,⟨Z928,(R u6 Z1909 6),(R (R Z3258 u123 123) u125 125),Z4104⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1196,(R (R Z2323 u110 110) u125 125),Z3615⟩,⟨(R u106 Z460 106),(R Z1454 u61 61),Z2681,Z3901⟩,⟨(R u71 Z714 71),(R u106 Z1721 106),Z2850,Z4004⟩,⟨Z992,(R u7 Z1978 7),Z3319,Z4139⟩⟩,⟨⟨(R u70 Z273 70),(R Z1263 u90 90),(R u112 Z2415 112),Z3719⟩,⟨Z522,(R u126 Z1517 126),(R Z2725 u61 61),Z3930⟩,⟨(R u112 Z772 112),Z1794,Z2909,Z4027⟩,⟨Z1041,(R u112 Z2042 112),Z3382,Z1041⟩⟩,⟨⟨(R u71 Z311 71),(R Z1374 u123 123),(R u57 (R u50 Z2493 50) 57),Z3805⟩,⟨Z599,Z1572,Z2782,Z3951⟩,⟨(R u50 (R u26 Z860 26) 50),(R Z1846 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4067⟩,⟨(R u70 Z1095 70),(R u121 Z2104 121),Z3470,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1150 71),(R (R Z2219 u108 108) u123 123),Z3569⟩,⟨(R u65 Z399 65),Z1395,(R (R Z2616 u52 52) u59 59),Z3866⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2833,Z3982⟩,⟨Z935,(R u70 Z1941 70),(R u126 Z3291 126),Z4110⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u26 Z1220 26) 57),Z2394,Z3620⟩,⟨Z481,Z1460,Z2691,Z3906⟩,⟨(R u71 Z723 71),Z1746,Z2859,Z4008⟩,⟨Z1001,(R u71 Z1993 71),Z3325,Z4157⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u26 Z1294 26) u58 58),Z2424,Z3763⟩,⟨Z528,(R u32 Z1536 32),(R Z2747 u125 125),Z3934⟩,⟨(R u1 Z795 1),(R u44 Z1801 44),(R u57 Z2928 57),Z4033⟩,⟨(R Z1051 u69 69),Z2060,Z3388,(R Z1051 u69 69)⟩⟩,⟨⟨Z315,(R u26 Z1378 26),(R u57 Z2502 57),Z3827⟩,⟨Z610,Z1578,(R u126 Z2793 126),Z3959⟩,⟨(R (R Z897 u90 90) u114 114),(R Z1851 u108 108),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4073⟩,⟨(R u70 Z1102 70),(R u106 Z2152 106),Z3505,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1156 71),(R u44 Z2231 44),Z3575⟩,⟨(R u65 Z412 65),Z1421,(R Z2641 u123 123),Z3881⟩,⟨(R u7 Z688 7),(R u65 Z1679 65),Z2840,Z3988⟩,⟨Z950,(R Z1952 u110 110),(R u112 Z3296 112),Z4127⟩⟩,⟨⟨Z190,(R u57 Z1229 57),Z2401,Z3661⟩,⟨Z496,(R Z1479 u125 125),(R Z2695 u114 114),Z3916⟩,⟨(R u71 Z730 71),Z1763,(R Z2883 u64 64),Z4014⟩,⟨Z1013,(R u71 Z2000 71),Z3335,Z4162⟩⟩,⟨⟨(R u7 Z295 7),(R Z1345 u59 59),(R u112 Z2481 112),Z3780⟩,⟨Z564,(R u32 Z1541 32),(R Z2752 u125 125),Z3941⟩,⟨(R u65 Z824 65),(R u44 Z1814 44),(R u121 Z2944 121),Z4039⟩,⟨(R u6 Z1060 6),(R u57 Z2080 57),Z3413,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1382 32),(R u121 Z2529 121),Z3833⟩,⟨Z625,(R Z1583 u96 96),Z2807,Z3968⟩,⟨Z907,(R Z1874 u5 5),Z3211,Z4080⟩,⟨(R u7 Z1118 7),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3515,(R u7 Z1118 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u7 Z1127 7),Z2181,Z3524⟩,⟨(R u1 Z370 1),(R u32 (R u26 Z1388 26) 32),(R u50 Z2551 50),Z3854⟩,⟨(R u6 Z635 6),(R (R u32 Z1609 32) u64 64),Z2813,Z3973⟩,⟨Z921,(R Z1900 u69 69),(R (R Z3237 u59 59) u61 61),Z4087⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1178 32),Z2276,Z3593⟩,⟨(R Z443 u42 42),Z1449,Z2678,Z3886⟩,⟨(R u7 Z704 7),(R u50 Z1699 50),Z2846,Z3997⟩,⟨(R Z976 u52 52),(R u7 Z1971 7),(R u112 Z3307 112),Z4135⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z1258 121),(R u112 Z2412 112),Z3689⟩,⟨Z516,(R u32 (R u26 Z1492 26) 32),Z2713,Z3927⟩,⟨(R u32 Z751 32),Z1780,Z2896,Z4022⟩,⟨Z1035,Z2014,Z3375,Z1035⟩⟩,⟨⟨(R u71 Z308 71),(R Z1371 u123 123),(R u112 (R (R Z2487 u108 108) u110 110) 112),Z3789⟩,⟨Z580,Z1552,(R u50 Z2760 50),Z3946⟩,⟨Z845,Z1837,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4047⟩,⟨(R u70 Z1089 70),(R u121 (R u106 Z2098 106) 121),Z3446,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1142 71),Z2209,Z3564⟩,⟨(R u1 Z383 1),(R u32 Z1392 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3861⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),Z2818,Z3979⟩,⟨Z929,(R u6 Z1912 6),(R (R Z3259 u123 123) u125 125),Z4107⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1210 u96 96),(R (R Z2325 u110 110) u125 125),Z3616⟩,⟨(R Z468 u90 90),Z1456,Z2682,Z3902⟩,⟨(R u71 Z717 71),(R u106 Z1724 106),Z2855,Z4005⟩,⟨Z998,Z1979,Z3320,Z4153⟩⟩,⟨⟨(R u70 Z277 70),(R (R u26 Z1291 26) u58 58),(R u112 Z2416 112),Z3726⟩,⟨Z524,(R (R Z1528 u90 90) u96 96),Z2730,Z3931⟩,⟨(R u112 Z778 112),Z1795,Z2910,Z4028⟩,⟨Z1043,(R u112 Z2048 112),Z3384,Z1043⟩⟩,⟨⟨(R u71 Z312 71),Z1375,(R u57 (R u50 Z2496 50) 57),Z3806⟩,⟨(R Z602 u5 5),Z1573,Z2783,Z3952⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1847 u108 108),(R (R Z3103 u108 108) u123 123),Z4068⟩,⟨(R u70 Z1097 70),(R u121 Z2106 121),Z3472,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1152 71),(R (R Z2220 u108 108) u123 123),Z3570⟩,⟨(R u65 Z402 65),Z1409,(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),Z2834,Z3985⟩,⟨Z937,(R u70 Z1944 70),(R u126 Z3292 126),Z4112⟩⟩,⟨⟨Z161,(R u57 (R u26 Z1223 26) 57),Z2396,Z3632⟩,⟨Z484,Z1462,Z2692,Z3910⟩,⟨(R u71 Z726 71),Z1751,Z2863,Z4009⟩,⟨Z1002,(R u71 Z1994 71),Z3328,Z4158⟩⟩,⟨⟨(R u7 Z285 7),(R (R u26 Z1295 26) u58 58),Z2425,Z3775⟩,⟨(R u44 Z540 44),(R u32 Z1537 32),(R Z2748 u125 125),Z3937⟩,⟨(R u1 Z798 1),Z1803,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4034⟩,⟨(R Z1053 u69 69),Z2064,Z3390,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u26 Z1379 26),(R u57 Z2505 57),Z3828⟩,⟨Z616,Z1579,(R u126 Z2794 126),Z3960⟩,⟨Z898,Z1860,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z4074⟩,⟨(R u70 Z1103 70),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3508,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1158,(R u44 Z2232 44),Z3577⟩,⟨Z417,(R (R Z1422 u90 90) u96 96),(R Z2642 u123 123),Z3882⟩,⟨(R u7 Z691 7),(R u65 Z1681 65),Z2841,Z3991⟩,⟨Z951,Z1958,(R u112 Z3298 112),Z4128⟩⟩,⟨⟨(R u6 Z255 6),(R u57 Z1231 57),(R Z2404 u48 48),Z3663⟩,⟨Z503,(R Z1480 u125 125),(R Z2696 u114 114),Z3919⟩,⟨(R u71 Z732 71),Z1768,(R (R Z2884 u52 52) u64 64),Z4015⟩,⟨Z1022,(R u71 Z2002 71),Z3339,Z4164⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1346 u59 59),(R u112 (R (R Z2482 u108 108) u110 110) 112),Z3783⟩,⟨Z565,(R u32 Z1543 32),Z2753,Z3942⟩,⟨(R u65 Z828 65),Z1826,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4042⟩,⟨(R u6 Z1063 6),(R u57 Z2081 57),Z3417,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1383,(R u121 Z2531 121),Z3835⟩,⟨(R Z627 u69 69),(R Z1584 u96 96),Z2808,Z3969⟩,⟨Z911,Z1880,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4081⟩,⟨(R u7 Z1120 7),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3517,(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u7 Z1129 7),Z2183,Z3545⟩,⟨(R u1 Z373 1),(R u26 Z1389 26),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3858⟩,⟨(R u6 Z638 6),(R (R u32 Z1610 32) u64 64),Z2814,Z3974⟩,⟨Z924,(R Z1901 u69 69),Z3245,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1181 32),Z2287,Z3613⟩,⟨(R u106 Z451 106),(R Z1450 u61 61),Z2679,Z3896⟩,⟨(R u7 Z706 7),(R u50 Z1705 50),Z2847,Z3998⟩,⟨(R Z977 u52 52),(R u7 Z1973 7),Z3317,Z4136⟩⟩,⟨⟨(R u70 Z271 70),(R u121 Z1260 121),(R u112 Z2413 112),Z3690⟩,⟨Z519,(R u32 (R u26 Z1493 26) 32),(R Z2721 u61 61),Z3928⟩,⟨(R Z761 u48 48),Z1786,Z2897,Z4023⟩,⟨Z1037,Z2017,Z3376,Z1037⟩⟩,⟨⟨(R u71 Z309 71),(R Z1372 u123 123),Z2488,Z3792⟩,⟨Z584,Z1553,(R u50 Z2766 50),Z3949⟩,⟨(R u50 (R u26 Z854 26) 50),Z1838,(R (R Z3100 u122 122) u123 123),Z4063⟩,⟨(R u70 Z1091 70),(R u121 (R u106 Z2100 106) 121),Z3465,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1144 71),Z2214,Z3566⟩,⟨Z391,(R u32 Z1393 32),Z2594,Z3862⟩,⟨(R u70 Z664 70),(R u1 Z1653 1),Z2820,Z3980⟩,⟨Z931,(R u6 Z1918 6),(R (R Z3260 u123 123) u125 125),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1213 u96 96),(R (R Z2327 u110 110) u125 125),Z3617⟩,⟨Z474,Z1457,Z2683,Z3904⟩,⟨(R u71 Z720 71),(R u106 Z1730 106),Z2856,Z4006⟩,⟨Z999,(R u71 Z1988 71),Z3321,Z4154⟩⟩,⟨⟨(R u70 Z278 70),(R (R u26 Z1292 26) u58 58),(R u112 Z2418 112),Z3756⟩,⟨Z526,Z1534,Z2742,Z3932⟩,⟨(R Z786 u96 96),Z1798,(R u57 Z2926 57),Z4029⟩,⟨Z1045,(R u112 Z2051 112),Z3385,Z1045⟩⟩,⟨⟨(R u71 Z313 71),(R u32 (R u26 Z1376 26) 32),(R u57 (R u50 Z2497 50) 57),Z3823⟩,⟨Z607,Z1575,(R u126 Z2787 126),Z3955⟩,⟨Z872,(R Z1849 u108 108),(R u126 Z3199 126),Z4071⟩,⟨(R u70 Z1099 70),(R u121 Z2107 121),Z3500,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1153 71),(R (R Z2221 u108 108) u123 123),Z3572⟩,⟨(R u65 Z405 65),Z1410,Z2623,Z3875⟩,⟨(R u70 Z676 70),(R u65 Z1675 65),Z2835,Z3986⟩,⟨Z939,(R u70 Z1947 70),(R u126 (R u112 Z3293 112) 126),Z4123⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1225 26) 57),Z2398,Z3642⟩,⟨Z490,(R Z1476 u125 125),Z2693,Z3911⟩,⟨(R u71 Z727 71),Z1754,(R (R Z2880 u52 52) u64 64),Z4010⟩,⟨Z1003,(R u71 Z1997 71),Z3331,Z4159⟩⟩,⟨⟨(R u7 Z286 7),Z1322,Z2427,Z3776⟩,⟨Z554,(R u32 Z1538 32),(R Z2750 u125 125),Z3938⟩,⟨(R u1 Z804 1),(R u44 Z1810 44),(R u121 Z2942 121),Z4036⟩,⟨(R Z1054 u69 69),(R u57 Z2076 57),Z3408,(R Z1054 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1380 32),(R u121 Z2525 121),Z3829⟩,⟨Z619,(R Z1581 u96 96),(R Z2802 u114 114),Z3962⟩,⟨Z900,Z1866,(R u126 (R (R Z3208 u110 110) u125 125) 126),Z4076⟩,⟨(R u7 Z1113 7),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3510,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1163,(R u44 Z2233 44),Z3579⟩,⟨Z421,(R (R Z1424 u90 90) u96 96),(R Z2644 u123 123),Z3883⟩,⟨(R u7 Z694 7),(R u65 Z1682 65),Z2843,Z3992⟩,⟨Z952,(R u7 Z1965 7),(R u126 Z3301 126),Z4129⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1235 57),(R u112 Z2409 112),Z3668⟩,⟨Z504,Z1481,(R Z2697 u114 114),Z3920⟩,⟨Z735,Z1775,(R (R Z2885 u52 52) u64 64),Z4017⟩,⟨(R Z1025 u5 5),(R u71 Z2003 71),Z3341,Z4166⟩⟩,⟨⟨(R u71 Z301 71),Z1351,(R u112 (R (R Z2483 u108 108) u110 110) 112),Z3784⟩,⟨(R Z575 u108 108),(R u32 Z1544 32),(R u50 Z2754 50),Z3943⟩,⟨(R u65 Z830 65),Z1828,Z3052,Z4043⟩,⟨(R u6 Z1065 6),(R u57 Z2083 57),Z3425,(R u6 Z1065 6)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1385,(R u121 Z2532 121),Z3837⟩,⟨(R Z628 u69 69),(R Z1585 u96 96),Z2809,Z3970⟩,⟨Z913,Z1883,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4084⟩,⟨(R u7 Z1122 7),Z2170,Z3519,(R u7 Z1122 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
