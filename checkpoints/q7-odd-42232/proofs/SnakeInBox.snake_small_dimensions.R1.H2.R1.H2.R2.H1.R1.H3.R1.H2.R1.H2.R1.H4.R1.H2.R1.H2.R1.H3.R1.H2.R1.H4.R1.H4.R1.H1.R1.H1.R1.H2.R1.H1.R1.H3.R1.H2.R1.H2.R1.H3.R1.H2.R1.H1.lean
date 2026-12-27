import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2475983 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17047437402) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 5302214727) (lf 3482023)) (node (lf 1712273) (lf 846777897163456660) (lf 122610379350171) (lf 3490121)) (node (lf 10404224882845128286226) (lf 499771) (lf 1612349146651181126) (lf 10201636888)) (node (lf 3020234789) (lf 98531217785703672605851654) (lf 140203773485287) (lf 2080913))) (node (node (lf 1351813) (lf 3288719403) (lf 16174948553) (lf 3424531)) (node (lf 1220629) (lf 855785096552431766) (lf 121510666272924) (lf 3391845)) (node (lf 10537361557) (lf 4228341807) (lf 132506789404873) (lf 15704563818)) (node (lf 56628540203047) (lf 12101424440460528091144) (lf 1657386792661942320) (lf 117659019165736))) (node (node (lf 368657) (lf 1450033) (lf 761939) (lf 3326247)) (node (lf 87421443301523) (lf 3825541145) (lf 140202699612367) (lf 3375473)) (node (lf 12819095707) (lf 3825606689) (lf 131407546245323) (lf 13422878792)) (node (lf 26940786663461) (lf 58829979639883) (lf 2039929) (lf 102266795671606))) (node (node (lf 647185) (lf 3691405331) (lf 122060220809366) (lf 3359031)) (node (lf 88520954929301) (lf 1116994424494424216) (lf 7181492323) (lf 3473785)) (node (lf 3422855203) (lf 14161633475) (lf 62129856929895) (lf 11274616849)) (node (lf 58827831877675) (lf 6241755205) (lf 140203706269886) (lf 117661166649416)))) (node (node (node (node (lf 1204359) (lf 17047535718) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 16040730831) (lf 3178765)) (node (lf 3422724115) (lf 1098981675319459988) (lf 999920078253867210) (lf 3342667)) (node (lf 120407194820755) (lf 499757) (lf 128108608643239) (lf 12214902838)) (node (lf 95119098552483) (lf 118211393167559) (lf 140203773485231) (lf 102264782405656))) (node (node (lf 319495) (lf 7449600047) (lf 745555) (lf 3277083)) (node (lf 3556974613) (lf 31339772813353) (lf 14967070935) (lf 3539301)) (node (lf 12684861589) (lf 105015911309487) (lf 128108608430249) (lf 2080773)) (node (lf 100616656707747) (lf 128106595147913) (lf 16175177961) (lf 136350717116456))) (node (node (lf 630829) (lf 7583703081) (lf 6241804309) (lf 3522857)) (node (lf 118208171548823) (lf 94300641405253634983526424) (lf 1827037) (lf 3482023)) (node (lf 14966841503) (lf 1441185969377509408) (lf 1071986469458690250) (lf 15435874311)) (node (lf 92919941079177) (lf 120410416455883) (lf 16712016057) (lf 126456051843126))) (node (node (lf 1695879) (lf 1482805) (lf 712777) (lf 3178809)) (node (lf 720660063086346376) (lf 11584834534455804051482) (lf 15772475619) (lf 3375485)) (node (lf 3422904355) (lf 565315) (lf 62129856897071) (lf 12215001142)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 17047683312) (lf 136352864600136)))) (node (node (node (node (lf 1597587) (lf 136355548954736) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 14966972615) (lf 3326221)) (node (lf 82814444134824463330082835) (lf 11437260579666835947558) (lf 999919527894007962) (lf 3342673)) (node (lf 981871590655615122) (lf 103916399665325) (lf 131407143526567) (lf 13422862408)) (node (lf 6641602578041397330052) (lf 127007486173379) (lf 9372026984762366017710) (lf 126454038577176))) (node (node (lf 1368199) (lf 16040468655) (lf 6107586627) (lf 3178789)) (node (lf 702645114753925252) (lf 3825655833) (lf 14967038159) (lf 3457383)) (node (lf 4228128799) (lf 140200551866527) (lf 1117024664621465800) (lf 11274616839)) (node (lf 127005875314855) (lf 1044949476249747652) (lf 679987) (lf 109963242962996))) (node (node (lf 1286277) (lf 1080961229026328720) (lf 565269) (lf 3309867)) (node (lf 118209782210711) (lf 101717107875993) (lf 1810593) (lf 3424627)) (node (lf 2214830105) (lf 5033746499) (lf 1071985919098699946) (lf 16107044871)) (node (lf 101716168319113) (lf 129206509461699) (lf 25502122044) (lf 17047142454))) (node (node (lf 927837191354318982) (lf 11363464596172608782372) (lf 991305) (lf 3350935)) (node (lf 828750302635262088) (lf 105015911211163) (lf 15772442787) (lf 3473789)) (node (lf 11476983971) (lf 918844288368394372) (lf 132507192090855) (lf 14362484822)) (node (lf 129204227498147) (lf 15906480325) (lf 3219847) (lf 128657222615126)))) (node (node (node (lf 303109) (lf 15906218149) (lf 1712209) (lf 3260687)) (node (lf 10403111059) (lf 105015642742935) (lf 761933) (lf 3359067)) (node (lf 6241394717) (lf 103916332482716) (lf 1044962122311188646) (lf 14630821978)) (node (lf 810742502202318980) (lf 8486430125394151096454) (lf 1974385) (lf 17046896664))) (node (node (lf 6198790635083801870468) (lf 12819226791) (lf 14430134419) (lf 3162407)) (node (lf 47832447000599) (lf 3825639465) (lf 17114587295) (lf 3457387)) (node (lf 10805829787) (lf 1144019321196232862) (lf 1925227) (lf 12214255623)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 1859795) (lf 128654940913716))) (node (node (lf 1679533) (lf 3557187619) (lf 12617996332616565440534) (lf 3391797)) (node (lf 7896026205551422750854) (lf 136901614280873) (lf 843875) (lf 3375481)) (node (lf 725166411895472272) (lf 15235326147) (lf 131957302050988) (lf 2080775)) (node (lf 8560118005452542083208) (lf 1053955576194228418) (lf 17114718431) (lf 128655343566906))) (node (node (lf 663569) (lf 103916265447589) (lf 1794139) (lf 3473729)) (node (lf 32437539397651) (lf 104466155389082) (lf 23891558436) (lf 1106053)) (node (lf 1351717) (lf 1630279) (lf 140203907735783) (lf 16107044881)) (node (lf 129205167055019) (lf 5436465227) (lf 3326211) (lf 126458467762266))))) (node (node (node (node (node (lf 1204357) (lf 128658296356966) (lf 1204357) (lf 1204357)) (lf 3288703019) (lf 7449731143) (lf 3514795)) (node (lf 1204243) (lf 1098981675520925860) (lf 121510733439131) (lf 3162443)) (node (lf 10404368998033204142098) (lf 4094124085) (lf 1612349146651181094) (lf 11275378728)) (node (lf 3557105701) (lf 113812943986883) (lf 131407411994831) (lf 92369177608216))) (node (node (lf 1613957) (lf 3288719399) (lf 8855378520966094717072) (lf 3522835)) (node (lf 1946329107) (lf 104465886920854) (lf 52232909938767) (lf 3424613)) (node (lf 12684861595) (lf 4228341791) (lf 132506789404841) (lf 16107217008)) (node (lf 88858040197222780681601030) (lf 128106595147973) (lf 1657386792661942320) (lf 119858042454056))) (node (node (lf 630801) (lf 7583703087) (lf 680005) (lf 3408169)) (node (lf 100615582834835) (lf 8120639529) (lf 140202699612319) (lf 3408241)) (node (lf 14966579355) (lf 1441185969646010416) (lf 130307900137643) (lf 14362001415)) (node (lf 10920688686960707141640) (lf 58829979607107) (lf 25233924152) (lf 109963377180726))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 118211594469526) (lf 3408183)) (node (lf 101715094462613) (lf 1531963) (lf 6913024067) (lf 3539321)) (node (lf 6644080675) (lf 8338874188302428700867) (lf 62129856929871) (lf 12080021521)) (node (lf 58827831894059) (lf 14027432139) (lf 2089209) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 131957099724906) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 13893198023) (lf 3195149)) (node (lf 1812127763) (lf 1499191) (lf 999920078253867162) (lf 3178833)) (node (lf 120409073901723) (lf 499741) (lf 131407277777095) (lf 12482723845)) (node (lf 99517145063587) (lf 127007486189767) (lf 140203773452495) (lf 109961363914776))) (node (node (lf 581639) (lf 11879702699) (lf 680003) (lf 3522845)) (node (lf 3557007381) (lf 31339772813337) (lf 14967070927) (lf 3359079)) (node (lf 14832607389) (lf 105015911309471) (lf 136905372803273) (lf 2080901)) (node (lf 127004935774371) (lf 128107132035269) (lf 8892402629997261095088) (lf 17047027752))) (node (node (lf 9887797121271134814212) (lf 91882494582086001678942224) (lf 5570600981) (lf 3162411)) (node (lf 118209782161559) (lf 101717107974313) (lf 1827025) (lf 3539313)) (node (lf 1318945) (lf 1441184869865881632) (lf 1071986469458690218) (lf 15436144742)) (node (lf 101716168335497) (lf 120410282221763) (lf 136905574121656) (lf 128655075131446))) (node (node (lf 1433759) (lf 33538930286643) (lf 991319) (lf 3359035)) (node (lf 828750302635278484) (lf 11584834534455803985946) (lf 15504007363) (lf 3391869)) (node (lf 11208532131) (lf 598085) (lf 61030076833871) (lf 12482723857)) (node (lf 102816082665643) (lf 14027432133) (lf 3162371) (lf 17047289928)))) (node (node (node (node (lf 1597603) (lf 17047617648) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 16040714439) (lf 3162383)) (node (lf 10134659219) (lf 11437260579666835947542) (lf 1810525) (lf 3424597)) (node (lf 1286173) (lf 103916399665309) (lf 131407143297191) (lf 14362001413)) (node (lf 774711505958748292) (lf 127008023044291) (lf 8855513644349823500462) (lf 128653061865496))) (node (node (lf 1630343) (lf 11745452199) (lf 6107586579) (lf 3227941)) (node (lf 810733704834072708) (lf 8120639543) (lf 17114587351) (lf 3359083)) (node (lf 6375596059) (lf 140200551833775) (lf 1117024664621465768) (lf 11275395112)) (node (lf 100617059360931) (lf 936859236700815496) (lf 203416228479026) (lf 117659824472116))) (node (node (lf 1417349) (lf 1080961229026295952) (lf 1531274456344330260) (lf 3244337)) (node (lf 6715326495144419672198) (lf 136901614297257) (lf 1712289) (lf 3473779)) (node (lf 10625473221738958618640) (lf 13356277955) (lf 132507057873101) (lf 16107233392)) (node (lf 6789194545579406164104) (lf 129207314800843) (lf 25502122044) (lf 109963645616186))) (node (node (lf 139273) (lf 11363464596172608782356) (lf 598041) (lf 3375425)) (node (lf 1269787) (lf 104466222637226) (lf 1053968771877191842) (lf 3539325)) (node (lf 15235080355) (lf 109964384813188) (lf 140203907735787) (lf 14630469649)) (node (lf 129205167038635) (lf 15906611405) (lf 3227907) (lf 131955757547606)))) (node (node (node (lf 565253) (lf 15906349229) (lf 12396576851988690042896) (lf 3293455)) (node (lf 14161207443) (lf 104465954168998) (lf 761885) (lf 3277151)) (node (lf 6241624093) (lf 103915929829532) (lf 1071984270166769830) (lf 15435874309)) (node (lf 1368103) (lf 8486466157489704943750) (lf 202317723713616) (lf 98967321215016))) (node (node (lf 7379382255801213173892) (lf 16040452263) (lf 14698569923) (lf 3211559)) (node (lf 30238650327059) (lf 3825639449) (lf 122610245099727) (lf 3211631)) (node (lf 10805829783) (lf 1144019320927797406) (lf 1630363545429098570) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 1663051) (lf 16376414418) (lf 131953475846196))) (node (node (lf 918828892453732484) (lf 3557187603) (lf 122609976631447) (lf 3424565)) (node (lf 1253401) (lf 136901614280857) (lf 876643) (lf 3408249)) (node (lf 1335331) (lf 13624729795) (lf 1080994218401956012) (lf 2080903)) (node (lf 8560118009301034123400) (lf 5167996997) (lf 17114718399) (lf 131953878499386))) (node (node (lf 1187977) (lf 103916265447573) (lf 12765570287955625001034) (lf 3522881)) (node (lf 50031738724379) (lf 1548349) (lf 195719646969892) (lf 1089553)) (node (lf 2751766563) (lf 56630687899719) (lf 132507192058063) (lf 16643981329)) (node (lf 129205167022243) (lf 5436465223) (lf 3350935) (lf 128657491050586))))) (node (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 3020251173) (lf 7449862223) (lf 3547567)) (node (lf 1543675923) (lf 1098981675520925844) (lf 122610245066907) (lf 3244363)) (node (lf 120407194837147) (lf 4094124077) (lf 1612345298024710182) (lf 12080021509)) (node (lf 3557138469) (lf 118210990497987) (lf 131407411994799) (lf 98966247473176))) (node (node (lf 73735) (lf 4228259887) (lf 1728595) (lf 3424537)) (node (lf 3556941843) (lf 1515577) (lf 52232909938719) (lf 3457381)) (node (lf 14832345243) (lf 4228309039) (lf 136904835915977) (lf 16643981317)) (node (lf 88859811084653856798556166) (lf 128107132035271) (lf 202317723467824) (lf 128654135607336))) (node (node (lf 368645) (lf 3288703017) (lf 679957) (lf 3424553)) (node (lf 118207768879251) (lf 8120639513) (lf 140202699579599) (lf 3441009)) (node (lf 12819095703) (lf 1441185969646010400) (lf 131407411962059) (lf 14362402902)) (node (lf 10920724719606218145800) (lf 12175256455500821782594) (lf 16712114409) (lf 117659958689846))) (node (node (lf 1302663) (lf 3959840787) (lf 122060220711062) (lf 3424567)) (node (lf 101715094462601) (lf 32439015923739) (lf 7181459523) (lf 3187075)) (node (lf 2886000675) (lf 1613893) (lf 62129856929839) (lf 12080783412)) (node (lf 58827831861283) (lf 13758980293) (lf 2089201) (lf 128656283091016)))) (node (node (node (node (lf 1597575) (lf 136355146301546) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 14966972619) (lf 3244301)) (node (lf 3422773267) (lf 34638307680295) (lf 999920078253801626) (lf 3211601)) (node (lf 120409073868947) (lf 4094074925) (lf 131407277777063) (lf 12483338298)) (node (lf 99517413499043) (lf 127008023060679) (lf 140203773452463) (lf 117657945423896))) (node (node (lf 1122439) (lf 11879702695) (lf 679955) (lf 3522847)) (node (lf 99516071190675) (lf 66524279136309) (lf 17114587355) (lf 3408231)) (node (lf 1302559) (lf 140200551866551) (lf 132506789159081) (lf 10200743943)) (node (lf 100617059377319) (lf 128106595131529) (lf 811091) (lf 100067638165556))) (node (node (lf 1286289) (lf 132503030849705) (lf 761925) (lf 3244331)) (node (lf 118208171532435) (lf 101717107974297) (lf 14966988961) (lf 3359091)) (node (lf 2214846493) (lf 5033730115) (lf 1071986469458493610) (lf 15704342535)) (node (lf 128105521160359) (lf 129207314784459) (lf 3113052) (lf 131953610063926))) (node (node (lf 1695903) (lf 31339638579237) (lf 712729) (lf 3391803)) (node (lf 828746454143238280) (lf 105016045559963) (lf 15504007331) (lf 3416479)) (node (lf 11476967587) (lf 630853) (lf 61030076833839) (lf 13422362641)) (node (lf 129204361732267) (lf 15906513101) (lf 3187075) (lf 119861129461846)))) (node (node (node (node (lf 873787397950718084) (lf 17047683192) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 16040845519) (lf 3211535)) (node (lf 10403094675) (lf 11437260579666835849238) (lf 761947) (lf 3424599)) (node (lf 2214830107) (lf 103916332548268) (lf 1071984270166999238) (lf 14362386518)) (node (lf 810740302977712260) (lf 127008023109831) (lf 9372026984762365821102) (lf 131951596797976))) (node (node (lf 1122313) (lf 12819226795) (lf 14698602707) (lf 3309861)) (node (lf 810733705035423876) (lf 66524279136297) (lf 14967038111) (lf 3391851)) (node (lf 6375596055) (lf 140200551833759) (lf 1080992019110232232) (lf 12080021511)) (node (lf 127005338427555) (lf 1044945627757707400) (lf 2007267) (lf 119858847760436))) (node (node (lf 1417373) (lf 3691421747) (lf 1761367) (lf 3277107)) (node (lf 7895918115861830975622) (lf 136901614297241) (lf 122060556337312) (lf 3539315)) (node (lf 10805829785) (lf 13624713411) (lf 132507057873069) (lf 16643981319)) (node (lf 8560118009301034123428) (lf 129207314768067) (lf 25502122044) (lf 117660227125306))) (node (node (lf 270353) (lf 11363446580124630417428) (lf 991257) (lf 3408193)) (node (lf 32437673631771) (lf 104466222637210) (lf 6644342821) (lf 3383707)) (node (lf 15235113123) (lf 112163408068740) (lf 132507192090831) (lf 15435874321)) (node (lf 102816082649251) (lf 8707854109071898132676) (lf 3260675) (lf 136353804124246)))) (node (node (node (lf 1122437) (lf 8707709976289488486564) (lf 14027448521) (lf 3326223)) (node (lf 14161240211) (lf 104465954168982) (lf 14832853197) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 1071983720075411622) (lf 15436128358)) (node (lf 56628540153895) (lf 1646665) (lf 202317723713584) (lf 100066832859176))) (node (node (lf 7379454313395251101828) (lf 16040583343) (lf 14698569875) (lf 3227943)) (node (lf 47832446984211) (lf 8120639541) (lf 140202699612375) (lf 3285391)) (node (lf 12819112095) (lf 4228358193) (lf 1630363545429098538) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 16712114357) (lf 136351522422836))) (node (node (lf 253969) (lf 3959873587) (lf 122609976533143) (lf 3473717)) (node (lf 2214797335) (lf 136901614182553) (lf 811075) (lf 3424633)) (node (lf 2617548835) (lf 14161600707) (lf 131957301805228) (lf 10200743953)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 17114587327) (lf 136351925076026))) (node (node (lf 1319057) (lf 134702859493557) (lf 12765570287955625000986) (lf 3547567)) (node (lf 50031738740763) (lf 4094124085) (lf 23891312676) (lf 1187973)) (node (lf 3020202019) (lf 56630687883331) (lf 132507192058031) (lf 16644186232)) (node (lf 837765199746654370) (lf 6376005711) (lf 3416479) (lf 131956025983066))))) (node (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14027448519) (lf 3383707)) (node (lf 1812111379) (lf 1098979476296204436) (lf 122610245001371) (lf 3293515)) (node (lf 120409073885339) (lf 499765) (lf 128108608643271) (lf 12080685108)) (node (lf 88253503491431971867082756) (lf 127007083520195) (lf 140203773485263) (lf 100065759117336))) (node (node (lf 188423) (lf 7449468967) (lf 712787) (lf 3244315)) (node (lf 29139004497941) (lf 3825655861) (lf 1576312102153994270) (lf 3506533)) (node (lf 12684894365) (lf 4228309023) (lf 136904835915945) (lf 16644087928)) (node (lf 96218610196643) (lf 114912455614601) (lf 16175194345) (lf 131952670539816))) (node (node (lf 368669) (lf 7583703085) (lf 6241804357) (lf 3457321)) (node (lf 100615985504407) (lf 66524279021593) (lf 140202699579551) (lf 3457393)) (node (lf 14966579351) (lf 1441185969645944864) (lf 129207851638955) (lf 14630838362)) (node (lf 10920724719606218129416) (lf 12175328513094859710530) (lf 136905641238713) (lf 119858981978166))) (node (node (lf 1433735) (lf 92484965266054652776169490) (lf 999917328870719638) (lf 3522871)) (node (lf 101715631349897) (lf 11584834534455804051498) (lf 7181459491) (lf 3219847)) (node (lf 3422871587) (lf 5167947843) (lf 62129856897103) (lf 12214255633)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 2040049) (lf 131954818023496)))) (node (node (node (node (lf 1335443) (lf 17047568490) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 16040714443) (lf 3293453)) (node (lf 5570256915) (lf 34638307581975) (lf 990912328639266970) (lf 3244369)) (node (lf 837756402579759250) (lf 4094074909) (lf 131407143526599) (lf 13422362629)) (node (lf 99517413531813) (lf 118211393151171) (lf 9372026984762366017742) (lf 119856968712216))) (node (node (lf 1237127) (lf 12819243183) (lf 6107619411) (lf 3277089)) (node (lf 99516339658901) (lf 3825655849) (lf 14967070879) (lf 3424615)) (node (lf 2214846491) (lf 140200551866543) (lf 136904835670185) (lf 10201653272)) (node (lf 127005338443943) (lf 128107132035209) (lf 811059) (lf 102266661453876))) (node (node (lf 1679505) (lf 132503030833321) (lf 761877) (lf 3260715)) (node (lf 118209782145171) (lf 136901614297269) (lf 1810641) (lf 3391859)) (node (lf 2214846489) (lf 5570601027) (lf 1062978719843958954) (lf 15704580202)) (node (lf 128104984289445) (lf 120410416439491) (lf 3113020) (lf 136351656640566))) (node (node (lf 1695919) (lf 33538661834789) (lf 8120885321) (lf 3522875)) (node (lf 828750302635278472) (lf 103916399583387) (lf 15772442819) (lf 3441021)) (node (lf 15235063971) (lf 112713432342723) (lf 13503516619794991923246) (lf 14362001425)) (node (lf 102815948431523) (lf 14832738501) (lf 3195139) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 8781650092566125297862) (lf 3244303)) (node (lf 14161191059) (lf 105015777091751) (lf 6241869853) (lf 3178841)) (node (lf 4093911069) (lf 103916332548252) (lf 1071984270166999206) (lf 14630469637)) (node (lf 810742502000967812) (lf 7896134315035445444742) (lf 9372026984762097385646) (lf 136349643374616))) (node (node (lf 110512261243017) (lf 16040452267) (lf 14430134467) (lf 3326245)) (node (lf 1237015) (lf 66524279136281) (lf 17114587343) (lf 3441003)) (node (lf 86441664369572614550798358) (lf 860289795624386718) (lf 1117024664621220008) (lf 12080701492)) (node (lf 127005875298467) (lf 1044949476249747592) (lf 2007251) (lf 126455917625396))) (node (node (lf 1679517) (lf 3959857203) (lf 5839052823) (lf 3375413)) (node (lf 7896026205551489900678) (lf 101716973658265) (lf 1859683) (lf 3252619)) (node (lf 10805813401) (lf 14161584323) (lf 131957302051020) (lf 16644104312)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 25502122044) (lf 126456320278586))) (node (node (lf 401425) (lf 11363464596172608667668) (lf 1549304248285069336) (lf 3440961)) (node (lf 50029859676187) (lf 103366643761306) (lf 23891558468) (lf 1089543)) (node (lf 1017906985415508131) (lf 112163609419908) (lf 132507192090799) (lf 15704342545)) (node (lf 129204361715875) (lf 1695823) (lf 3293443) (lf 17047404630)))) (node (node (node (lf 1220741) (lf 1433647) (lf 14027432137) (lf 3391763)) (node (lf 945840594210685075) (lf 101167352037526) (lf 14832853149) (lf 3375461)) (node (lf 10805813403) (lf 4228341815) (lf 136905372803303) (lf 15704342533)) (node (lf 56628540137507) (lf 5436416069) (lf 1657386792661942320) (lf 109962437656616))) (node (node (lf 237585) (lf 8781505959783715651750) (lf 981902380672499858) (lf 3309863)) (node (lf 47832447049751) (lf 66524279119913) (lf 122610245099679) (lf 3342703)) (node (lf 10671579287) (lf 4228325425) (lf 1630361895557480490) (lf 13422362631)) (node (lf 1384489) (lf 58829979623499) (lf 16645005492) (lf 17047126068))) (node (node (lf 385041) (lf 3691405347) (lf 122060220809414) (lf 3522869)) (node (lf 84626873552489231146975240) (lf 1116994424628641944) (lf 811043) (lf 3449251)) (node (lf 2885984291) (lf 15235342531) (lf 1957999) (lf 10201735192)) (node (lf 1400875) (lf 6241787981) (lf 140203773386943) (lf 17047175226))) (node (node (lf 1450129) (lf 103915996881045) (lf 12765561280206010400794) (lf 3342663)) (node (lf 50031738707987) (lf 4094124077) (lf 1892455) (lf 10200743941)) (node (lf 3557072931) (lf 56630687948871) (lf 140203907735759) (lf 2080785)) (node (lf 1053937981860438178) (lf 7449747535) (lf 3449251) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205e15982bd0f59 0x118a40cc2c30f39 0x6ac28c481b8196 0xd641aa8548903b) (w 0x1b3437a86d8903f 0x1bba410c5b30b86 0x20962e688238bfe 0x1852413c61500c5)) (q (w 0x403185ef0dce 0x20ae0cf81a11053 0x117a416c3cf06c5 0xc1c2e7482f871a) (w 0xf4c26084889063 0x184c372868a9067 0x20de37a8660906b 0x434586e50bd5))) (q (q (w 0x17ac37286089073 0x20f6000883b8096 0x140a2f5c5eb0001 0x17c4305483f8ac2) (w 0x185630a860b8096 0x16a420c23902ed 0x152c2a8821b07d2 0x40c2883a9087)) (q (w 0x2942f780009077 0x13a42dd48458be2 0x17f432c8272908f 0x212e05c82929093) (w 0x13dc352c6010d49 0x13da427c6e1109b 0x434245485186d2 0x1ac636486b090a7)))) (q (q (q (w 0x20ae05f80bd1055 0x1a8442ac6ed0db5 0x21661f4848e90af 0x1aca42dc23d00e1) (w 0x217637486b38dea 0x16ea42fc4db0a75 0x149c28c48618b7a 0x136c29e48638356)) (q (w 0x219e0fd855090cb 0x79a42dc41310b5 0x137400048698442 0x16ca2f8c5f10bde) (w 0x136427c486b8852 0x21be37a86aa90db 0x18a631486bd0c9d 0x149428c85b908c5))) (q (q (w 0xb3c14f464f871a 0x215642a865890e3 0x19aa301c6030d01 0x1b5c31e466b8c0e) (w 0x1a0636486e08c7b 0x119a439c4d909f5 0x1b7c3624875897a 0x21bc36c48778dba)) (q (w 0x1976352865c90f3 0x21ee26c827509f6 0x21f62de82d90b95 0x191a32fc6050cbd) (w 0x1bb437546818d02 0x1242440c6db10ff 0x191a441c4bb07a6 0xc042e848858c02))))) (q (q (q (q (w 0x2226297887c910f 0x222e2ff86dd0b85 0x223636e86df0ced 0x181c447c6d90b85) (w 0x224e2ff86dc9123 0x19ce33086f50ce5 0x1a8244ac38d08c9 0x12a423048978dda)) (q (w 0x196637686589133 0x145244dc23900e1 0xcb417a489d871a 0x22860d88516913f) (w 0x196a451c4d90a09 0x6443948a59046 0x1b7c32248a78036 0x192630286488c8b))) (q (q (w 0x223c30386ab1145 0x22a608682f8911f 0x2262455c8a70e35 0x17ec30e4899886a) (w 0xc042e745fb80c6 0x13841bd85008c3b 0x22b6437869e86f7 0xb6c457c5bd0b95)) (q (w 0x1a5636f86949163 0x1452459c6ef1061 0x6dc14f48b589d2 0x22e60cd851c916f) (w 0x12c445dc38908c9 0x22fe0d4829e917b 0x170a460c1a703b1 0x180632386010dc2)))) (q (q (q (w 0xdd2323c38b0a29 0x15f40dd48c387de 0x4c1c985150a32 0x15f40da8516918b) (w 0x23260d881da918f 0xc5618b80550629 0xc5e1aa83e506e9 0x20f2341c6e50d05)) (q (w 0x3ec07f83c3077e 0x7840f2847d08f6 0xefe21a888283c3 0x13dc441c8250d45) (w 0x233605482729197 0x17aa467c3070ba1 0xdac27b45eb8bda 0x1b7641286dc8bdb))) (q (q (w 0xd12304c6090095 0x1854031482585fa 0x17be37385ee8c2b 0x13da373c4db09ed) (w 0x234e26d88d186da 0xa4a46ac19d0a09 0x236605c88d7863e 0xa0a46dc55f0a05)) (q (w 0x208c35148dd859e 0x237e12e82929047 0x13e2470c8230b9d 0x1bbc2ffc5ff0d46) (w 0x1816302867a91c7 0x124233dc4f30b75 0x136c27c48e587b2 0x17f435084f891cf)))))) (q (q (q (q (q (w 0x6dc28c48e98db6 0x23b60db851c91d7 0x43a477c2d3053d 0x9242ce48f1887a) (w 0x23d604e811091e7 0x23de37086a50bd9 0x71247cc3790765 0x4427948fb8492)) (q (w 0x1b342d948fd801e 0x67c28146078c0e 0x11d43af46cd89b2 0x1abe36f86ae8ebf) (w 0x140a332c6df0cc9 0x60c43648ff833a 0x23f647e85ba9203 0x219a481c25504e1))) (q (q (w 0x1384280486789e2 0x222c37749058ac2 0x170a483c5d11117 0x1bd436049098dba) (w 0x235626c88d49217 0x24362fe86eb0b99 0x17f62fe86eb119d 0x14f2487c2bd0b85)) (q (w 0x434472485d90ba 0x185c03149118022 0x3c009843e8c2f 0x1b1e36486c6887f) (w 0x145a489c39308bd 0x13c25049158356 0xacc484404d809a 0x12863b48493009f)))) (q (q (q (w 0x128423080cb0ebd 0x13602684350992 0x1a84250c4d90bd9 0xbe22f6c6db0dda) (w 0x26447246a18a8e 0x19f4333475f8022 0x1bbc33282928ccf 0xa54448866091cb)) (q (w 0x13602687708cc3 0x1343be85e30f01 0x233c15388e4809b 0x151c248489184aa) (w 0x189636f86248a8f 0x1732351c6df0d45 0x243436148e391c6 0x1b7c34948e58b36))) (q (q (w 0x243612485a48d27 0x169248bc32d0545 0x22b427b4919848e 0xd541ec48ad8a02) (w 0x197632e82709237 0x184a426c84d0da5 0x136c40146138dca 0xd841ec491d89b2)) (q (w 0x24021b0c48b091a 0x21aa32ec1830cba 0x1f02426c36b109a 0x226a435c25704aa) (w 0x514230489b8062 0x1b3e36785b2923f 0x974490c31f0521 0x1f62492c2af1247))))) (q (q (q (q (w 0x4a405849278602 0x9c2494c2870506 0xcac47a485590aa 0x23d62dd82f305ee) (w 0xa8a475c4ed11d5 0x6c414d492b836e 0x155c02c8558925b 0xbcc09188428aaf)) (q (w 0x21fc361455985f2 0x24c62ce892f8b9e 0x1aaa499c4d90a05 0xbec2e746ab9216) (w 0xd9420c83b29217 0x9040cd81d2926b 0x24e625e85e0926f 0x118249dc38508bd))) (q (q (w 0xfb41d9493d886a 0x25060fd82f2927f 0x173a41ac83500c5 0xee2375c6ed0dd6) (w 0xdc0774943806e 0x251e0b882f2928b 0x2ca4a4c16d032d 0x22d24a5c0950242)) (q (w 0x17bc00048b5871a 0x24be497859a8bdf 0x1b6a4a6c2fb1261 0x1a7430746eb8dd6) (w 0x89c148460f8096 0x184c03142298452 0x154c2aa805a8c27 0x15560a182f48aa7)))) (q (q (q (w 0x196a35ac6ed0d69 0xdc078465b8dbe 0x25461c683b0929f 0x117a35cc6c90d71) (w 0xf4c20b46c9886a 0x13a42c1854892a7 0xe5428e495587a6 0x256602c831a92af)) (q (w 0xc5a105c20b04a1 0xf9448d43178046 0x252e00f894a9237 0x6520c8c0210321) (w 0x840c941958042 0x65e01081968327 0xdc21bbc02306ed 0x8c1ba43718046))) (q (q (w 0x6f601881bc86eb 0x9420ccc0210331 0x7c05a425180fe 0x36601780d8816b) (w 0x35a0ddc0310375 0xbc06a40d7805e 0x34e01780d281ab 0x21a242dc03310b5)) (q (w 0xb401d42038406 0xe601680388077 0x94a0acc07d02b1 0x7c059425380fe) (w 0x2c600f80b08167 0xf2211c0810845 0x8c1b9403d805a 0xe66019839886e7))))))) (q (q (q (q (q (q (w 0xe6a1cbc033072d 0x8c461439b8066 0x1fe03f820a90d3 0x218a105c20d1291) (w 0x1e420d486389da 0xe0601583808837 0x6920d1c0290345 0x640c341a58052)) (q (w 0x54e03a8152830f 0x231a125c0770495 0xb744a248c389da 0xdee2b0837a918f) (w 0x1d7a488c43d1221 0x9c415475f887a 0x20ae00688c4804f 0x2456c4d91159))) (q (q (w 0x17d400045f38be6 0x17de2fb80008beb 0x12a000c5f90001 0x184402545f98c1a) (w 0x183630c80628097 0x242031c61b00c5 0x188404846118c46 0x24630f80908c33)) (q (w 0x4da08ec62b0239 0x195413341378c5a 0x186e36985b284cf 0x16ca30fc6d10b65) (w 0x19f433745b38daa 0x184633e86108c43 0x4da08ec67d0239 0x1bd434c41378cfa)))) (q (q (q (w 0x18ae376866c8c47 0x1b3a048c6ed0121 0x1b7c30c462d8dda 0x187e36f861e8c33) (w 0x192a31cc6e50c71 0x1b5c319464b8dca 0x17ce36b85f28c67 0x18322fac6bd0be9)) (q (w 0x1a74343460d8d7a 0x17de34e85f68cab 0x1902031c69d00c5 0x19c431b46418ce2) (w 0x633880008c6f 0x52025c6710095 0x1a400a402f805e 0xb6016801480d3))) (q (q (w 0x52018c0310029 0x19400a40338066 0x19e033801480cb 0x52336c7470029) (w 0x1ccc00a466f8e7a 0x19f63a580148ce3 0x52343c72f0029 0x1d0400a46998e6e)) (q (w 0x1af63a780148d3b 0x52367c75b0029 0x1cec00a46d18eae 0x1b563a280148da7) (w 0x1c200ac7530029 0x2c03840098012 0x3600680708017 0xea038c6f900e1))))) (q (q (q (q (w 0x7401c403b803a 0xf600e803c8073 0x82a03fc22b00fd 0x74016420b8042) (w 0x1c637e8070805b 0x19ba115c7190cd9 0x1c0c338466d8e1a 0x19c638e867c8cdf)) (q (w 0x1a6233ec7010d0d 0x1c4434e46878e0e 0x1a7639086bc8d33 0x1b4235ec72b0d9d) (w 0x1c2436946cf8e4e 0x1b4e38a86d48da3 0x20aa00ac7230029 0x60443646d589d6))) (q (q (w 0xa4433983428daf 0x97418f82af033a 0x64610681908ce7 0x8462a482110aa1) (w 0x1b7e18f82af0685 0x64a372c5250b95 0x1bb61438285042e 0x15720c8c16d0321)) (q (w 0x147237ac5490422 0x43a37cc0330062 0x22942e746fd80ae 0x1c66067829c8e1b) (w 0xa0a01ec07b0079 0x145203dc5bb02de 0x51c06a472189d6 0x169c2d485488e5f)))) (q (q (q (w 0x1cce27885ba8b53 0x1cde010801f050d 0x1eac40488d50fa1 0x1cf6373869c8e77) (w 0x203a3a0c91d09ed 0x50c08747458dce 0x1d2e2b0853a8e8f 0x118a06bc14701ad)) (q (w 0x7f23a7c033005e 0x1bc20685510422 0x7ec2a9854a8ea7 0x1d6e0da851c8eaf) (w 0x20ae11b823b02ed 0x1e0a462c1430221 0x1e1a15bc2b7056a 0xade15b879d058e))) (q (q (w 0x32163c1fb0ab1 0x153246ac4c5098e 0xaf43cd41ed83da 0x17cc342479b8586) (w 0xe04000867e8d0b 0x14f21c0c02b0802 0x78631186b303c2 0x20f2200c2490ce5)) (q (w 0xafc2e140ff81fe 0x10c407e88288ce7 0x32c14e44318866 0x251612483428cff) (w 0x18524a4c0cb08c1 0x17aa3bac7750e92 0x13ea4adc42b085a 0x112e13a85ad0896)))))) (q (q (q (q (q (w 0x246a4aec5710a29 0x60c27e495f881a 0x34004803092c3 0x2596213861e92c7) (w 0x7c627881f10a95 0x139621584e50c3d 0x40e081862903d1 0x122a314c36b09f9)) (q (w 0x136c406496781e6 0x1cc03b81c692d3 0x25ae1c68462838f 0xc7c3e8496d8196) (w 0x25c621387f692df 0x17ba4b9c17103f9 0x17c2215c42b085a 0x148444e442d89be))) (q (q (w 0x25d621a89488be3 0x1b3a4bbc0cb01d9 0x2c33749798016 0x34005868692f7) (w 0x173a3b2c7650012 0x6cc14d4305860a 0x25fe0dc851c92fb 0x123a317c60d0c5d)) (q (w 0x10f42dd49818286 0x26064c084889307 0x26161a983a306e1 0x22723a3c747091d) (w 0xc0c2e749878a4a 0x229645282729313 0x54a4c5c87f0cc5 0x136440441538c5e)))) (q (q (q (w 0xd541f283708c5f 0x263e28f85ca931b 0x1a424c8c3cd0845 0x18b2348c41b0096) (w 0x16dc22f499389c2 0x1f9e23887e6932b 0x1b9a4cbc183038d 0x1dc2d1499986d6)) (q (w 0x1a9430d499b80f2 0x267e26d861e933b 0x268625a84b112c5 0x1a8c4d1c18311cd) (w 0x233615d88cc934b 0x1bca4d3c2430685 0x139c42246218c42 0x11ac3d044e589ca))) (q (q (w 0x57c10281e889cf 0x21162278272840b 0x145a4d4c42908f9 0x3401749ab8ae2) (w 0x138441f49ad8016 0x26be09f80d2907f 0xa6a4d8c58b0bc1 0x11342e649b3859e)) (q (w 0x18b24dbc4f7136b 0x173a4dcc4df04b2 0x13a44ae49bb861a 0x20ee0bf883a92bb) (w 0x26f626f82590c3d 0x124409583e700b5 0x13da4dfc5b70916 0xcb417949c1933a))))) (q (q (q (q (w 0x13e42d782709387 0x1a42138c6a30cb6 0x1734185830907be 0x5441a546918b9e) (w 0x26744d149c58616 0x225c361499d89b6 0x9c24e4c8f3138f 0x272e18382b90306)) (q (w 0x170a4e6c13909a9 0x10024e7c59b10ee 0xc1c32e44018602 0x83c17c49d184aa) (w 0x60c3d549d385ea 0x2126424866293ab 0x275e37786a309ed 0xe6a4ecc3530735))) (q (q (w 0xcda4edc35d080e 0x181c37449dd8282 0xdb41b4883c93bf 0x278e29785ca93c3) (w 0x145c28e8525072d 0x9c433b834293cb 0x1b7a4f3c1830492 0x1bbc2e746df8492)) (q (w 0x1c36386827293d3 0x25da4f5c2a50b95 0x21ea4f6c01f003a 0x8b4128487b8306) (w 0x7401081d903ba 0x137c2f549ef80a6 0x11ac38a49f189ba 0x27ce4f686d28e2b)))) (q (q (q (w 0x60c474c8e90b85 0x27de21083b893eb 0x1c024fcc5c30d9d 0x7c00e80dd01d2) (w 0x152a06ec14b016e 0x10642d249fb83f2 0x8a42ce49fd8482 0x45c1a142298486)) (q (w 0x3741a241178692 0xa04152890881bb 0xf124ffc01f0042 0x12642e643c5869a) (w 0x8c00e89f69403 0x21c08049f78a5a 0x25841f085cc8203 0x2816183870c9407))) (q (q (w 0x1c24503c255054e 0x149c2e54a098152 0x1c42c381fe9417 0xc7c4124071846e) (w 0x2fc1494825854e 0x283612a82a7064e 0x14001846b0d9d 0x12b44624a0f800e)) (q (w 0x7e419782f8918b 0x284e2f1872a9423 0x8f419d4a0f941e 0x285e119854a942b) (w 0xd1424a85fd0ce9 0x3a444c814b0456 0x7400380050006 0x21122fec307003e)))))))) (q (q (q (q (q (q (q (w 0xa4c44886630cb2 0x283c36985fd016e 0x1c1838a090e02 0x9541538003000a) (w 0x32407445fd8e12 0x211600f801d02aa 0x19b417980710bc1 0x14001831d063e)) (q (w 0x17f43848053000e 0x12cc5048701108a 0x1c0028a0f0da6 0x9a418d872b0006) (w 0xbe2029c05300a2 0xcbc179407183f2 0x9242f387228bfb 0xb6417d866f0686))) (q (q (w 0x1c8e2de82870512 0x1c00280030042 0x21160298707003e 0x8414482fb01b9) (w 0xa4c0298707003e 0x25ac36940dd8e12 0x11c4235871d0d32 0xc214862d09b2)) (q (w 0x1c52448c007000a 0x1b6c448822b1132 0x1c2414980b70b86 0xc00280070b6e) (w 0x211439340dd81ba 0x12542e840dd81ba 0x193c23987108457 0x67405c871d0da6)))) (q (q (q (w 0xb6416d866f0cfa 0xc01085bd050e 0x1c1c00f8007000a 0x66c14980b700a6) (w 0x224c4fc87090522 0x1400180dd0cee 0x1c8c39340b9800e 0x199c33b86e30b86)) (q (w 0xc01080b90cca 0x1c1c00f8007000a 0x16f439340b980a6 0x1c2415282b30e6e) (w 0x2e406ec0530e0e 0x157c46285e08173 0xbec19e82f50b3a 0x19b4395831d00a2))) (q (q (w 0x1c0028709063e 0x21fc36385cf0006 0x170c00a86db0dc2 0x37450986cf0bca) (w 0x1cac0018007000a 0x284c39340518172 0x37437788930b86 0x16f44ff86ce8173)) (q (w 0x2e42e882fb0512 0x14c383801f0042 0x193e0018007000a 0xc242fc88510be5) (w 0x170c36d88970b9e 0x8414485bd0d9e 0x1bec37b801f002e 0x97c13085af01ba))))) (q (q (q (q (w 0x193c05c84990936 0x14c383870900a2 0x242c0018005000e 0x1bac2e140178172) (w 0x14e43f867480a3 0x3761a180b98b9e 0x193e12483071261 0x2262333c2390379)) (q (w 0x8bc12846f78196 0x161c26085e08df7 0x122420a85488e13 0x842de82868e23) (w 0x8ec50b4021803e 0x29c13b4715837a 0x34415140a7861e 0xbf412b865c8e47))) (q (q (w 0x1cae44b89008cbb 0x27ea39bc13f01a9 0x1c02422c4e90b0a 0xc239846913e6) (w 0x214600b8007000a 0x22464fb852f13dd 0x19bc2e1872b0db5 0x11ac36989ed05a2)) (q (w 0x1b3c23a8701002e 0x1c00280031426 0x119426683b28e57 0x3a4395871d071a) (w 0x1a6438086d30196 0x1b3c238847508d6 0x1c00280031426 0x5c011801f003a)))) (q (q (q (w 0xae444887028047 0xaf439388510d32 0x140018023054a 0x25dc3694023800e) (w 0x1b3c23a846b0e02 0x1c00280030042 0x1c1c00b801f003a 0x11d433e401d8046)) (q (w 0x7416782cd0d9e 0x1400180230e0e 0xa72001c017000e 0x245c336400581a2) (w 0xbc12a82570da2 0x20f2003c0030062 0x20ea00bc18102f6 0x147200ec36d06d2))) (q (q (w 0x21542e1401f89d2 0x2742010c2ad04aa 0xc42140238552 0x16e001805a8553) (w 0x154a266c0031251 0xc2ac45538006 0x19f600186f88ab3 0x1d3a019c0030065)) (q (w 0xc01846f98006 0x1a600180688063 0x192017c003005d 0xc03340658006) (w 0xb1e00182c680cf 0x258a380c0030ead 0xc4d647038006 0x1c7600189a08e0f)))))) (q (q (q (q (q (w 0x1852001c003137d 0x25c2664727848e 0x15843dc4097850e 0xee44ed83b48e57) (w 0xa7c0a280d48e9f 0xa9c14847578536 0x26c397483b84aa 0x210e2af88b8907b)) (q (w 0x21462e188570dcd 0x215600d801909f9 0x2c004800d0da1 0x6bc28b48918ed2) (w 0x14642be871c9173 0x10dc1ac872108be 0x254443488c58026 0x1da4290838d0842))) (q (q (w 0x146c11685aa9253 0x12c420b49638afa 0x4ec23249778af6 0x25dc44884b509aa) (w 0xdd418b83f112c6 0xe344a88929118a 0x1da621085210ed2 0x23161f9812b00b5)) (q (w 0x9242e188770b39 0xb6416d80389253 0x258e293887c92a3 0x150410c88410ab1) (w 0x17ec35f454189e2 0xc44189805a9083 0x26860fd854e92ef 0xa724d6c0110161)))) (q (q (q (w 0xee2333c29f0cce 0x3624dfc3b713b2 0x3c607880ef0126 0x123a133c5f504cd) (w 0xd641ba45f5821a 0x1a94378883093a3 0x276e357850093b3 0xbda4f6c4950b99)) (q (w 0x53c1a249ef821a 0xa8c0e6829c829f 0x27ce1af839a839b 0x27de14380930999) (w 0x166a4fcc3d50911 0xd0a1fec3fd080a 0x10f442944058612 0x20c44e586ee90a7))) (q (q (w 0x282621d85ba93ff 0x1dc402684b309a9 0x1df4235808100fa 0x91c2ce404d8bc6) (w 0x206121872680fb 0x1742026c04d0f01 0x1dc618587278936 0xd123bec25504e5)) (q (w 0xd6c1cc41198232 0x1e0616185c28733 0xa0a507c16b0325 0x173c27c82fb02f2) (w 0xb5406a4a1389b6 0xe34290895c942f 0x2106420856e92bb 0x286626f815d09f1))))) (q (q (q (q (w 0x92a50dc52f0771 0x8961a2834b044a 0x21d2125c1a90535 0x7ec2a54875886a) (w 0x287e0b68192943b 0xc0430e80530dbd 0x1b7e18086de9443 0x288e05482ab04e5)) (q (w 0x199a512c3030e19 0x289e26689f7001e 0x28a606582cd053d 0x240a515c32d0535) (w 0x2c3814903854e 0x226e026889a8e07 0x24006800b0cf9 0x26439b4a2d809a))) (q (q (w 0x191e3238a2c8e6f 0x2c004800d0ce1 0x101c1dc4a2f809a 0x2644d74a31876a) (w 0xe662058398935f 0x7a4b9c23312e5 0x13c44d0401f8b02 0x1d6e276875a9343)) (q (w 0xe023a9c4150ea5 0xae432e435186a2 0x197638d87748703 0x7238dc2bf13e9) (w 0x6400b401d8032 0x6615c89e6802f 0x163e2c7806f0b21 0xa8a2c8c5390e81)))) (q (q (q (w 0x244488031005e 0x13426388d50016 0x1c0e02687028e83 0xdc0ed47758476) (w 0x27d60a2885a93cf 0xdd2519c22f03b5 0x28d61da83b707d6 0x2652424c8491095)) (q (w 0x5c40de484b8712 0x15624cac2d305f2 0x28de02685b503f2 0x1eda51cc1ad0535) (w 0x232a395c7bb0e56 0x136427b4a3b89b2 0x1340048706947b 0x290604c810e947f))) (q (q (w 0x12442448125021d 0x29160a283369487 0x235a523c9df0b99 0xf9c1ec4a49854e) (w 0x1ebc12e87ac9497 0x293e30e87ae949b 0x1efa528c87f0c39 0x19a529c5bd0bc6)) (q (w 0x41c086805b0a82 0x150602683d5079a 0x22b252ac16903d1 0xb744a748ad86d6) (w 0x296624f848a94af 0x296252dc145013d 0x11c43d84105820a 0x297623587b294b3))))))) (q (q (q (q (q (q (w 0xeca52fc4750f09 0x4cc0804a61806e 0x1b6a080c47f08f6 0x17dc31a4a6394a2) (w 0x4642eb4635830e 0x181436d887f0616 0x91c1a141198dc6 0x222c30e4a658612)) (q (w 0x29a61c4845e94cf 0x2902535c10705ed 0x16342f04a41827e 0xe5c00880d494db) (w 0xa8a537c06b00de 0x3e43084a71819e 0x3e630585ef0146 0x16a308c5270a2d))) (q (q (w 0x41602683cd020a 0x1534278823503f9 0x343364a738a92 0x19b6026800b0012) (w 0x153c2a4823703f9 0xb3c04986ec94eb 0x155253bc00f10e2 0x8dc2f045558292)) (q (w 0x290253cc32f05e6 0x124443a8489024a 0x27d428b4a7b886a 0x27d6026829f0a32) (w 0x25ee026800d12f5 0xa0253ec5250761 0x25da53fc21b0432 0xacc5334977809a)))) (q (q (q (w 0x35e22e80d69503 0x131400588d50d9d 0x22541c04d098e 0x13454184c7098a) (w 0x13400689789507 0x2a16168867e92f3 0x146a0cbc217032d 0x24006800b0066)) (q (w 0x146a543c04d0e06 0x1341544a898716 0x16e026805a8553 0xea42dc04d10b5) (w 0x13401c403b809a 0x154e02685528073 0x23522acc04d0ab1 0x13400648d5809a))) (q (q (w 0x260268008801b 0xb1a005c04d0015 0x13438042c7809a 0x1c1e02687068e03) (w 0xa38ec04d0e39 0x1344a84003809a 0x13602688c492a3 0xbca462c5b9105d)) (q (w 0x12dc4d84a8b83de 0x1784208851c9363 0x173a546c5b90b16 0x2a3e26d885d90ba) (w 0x152c10d83e90ab9 0x2082548c5b910ce 0x7dc005482189c2 0x2a4e43f888683ef))))) (q (q (q (q (w 0xc254ac33314d9 0x1e1a54bc7570352 0x172a3c3c2c50566 0x19c254cc52f05a6) (w 0x25ca54dc43b087a 0x16a4b9c5510422 0x122c2448107079a 0x11fe24a847e953b)) (q (w 0xa7a54fc8bd1135 0x5d40fe4aa18362 0x16aa551c54d0a92 0x412552c577049a) (w 0xcb42f04105895e 0x235421b8466954f 0x162c2c68a3e91ab 0x6e4199829a9553))) (q (q (w 0x2ab644088869557 0xba557c5290a35 0x1352558c4ed09d6 0x15c093812b0846) (w 0xb2c51c44238632 0x76410982509567 0x124c4b34ab583b6 0x119a4b3c88705d2)) (q (w 0x2a1c51685070b72 0x2400586d28a0f 0x162c4ab4ab7801a 0x2ae60db84ed0016) (w 0xe4c1ca80090065 0x2af612489309577 0x17e255fc2cb1259 0x15f451f4ac18c66)))) (q (q (q (w 0x160c51f4ac38af6 0x10e42334ac58b0a 0x8f40054467819e 0x1af2563c4150292) (w 0x1472564c009001a 0x1dd428c4acb8726 0x1c8e19a8722959b 0x1e2e23a84710f15)) (q (w 0x2aa45588acb005d 0x1c8e39182a314e2 0xca565c0d11551 0x31c1504acf8726) (w 0x162c5444ad1866a 0xccc0d68a709513 0x341c788d495a7 0x2b5e2948a8895ab))) (q (q (w 0xa82568c2d115a1 0x18841744ad9835a 0x262618189890c43 0x1472283c7070a0d) (w 0x1a42758ad50532 0x176c55c8abb0a0e 0xa8a283c333066a 0x24ac56788d50062)) (q (w 0x141c2f08a6d1596 0x17842898a708a0f 0xcd455d451388ce 0x3c23385130666) (w 0x11743ad45078a0e 0x1d040dc82a30e46 0x141c26285dd0bb2 0x144e4e489a28a0f)))))) (q (q (q (q (q (w 0x1c8e19a84b90bc1 0x2aba3a0c0c305c1 0xb0c4a248d5871a 0x3ee07d80fe928b) (w 0x11841ca80c9147d 0x16d414340ff88be 0x2aee2c085e0955f 0x20c256ac2650c0d)) (q (w 0x2b22445c2bd1116 0x12d42588ac98016 0x27e621d89f895b7 0x2b7623584a90fed) (w 0x2b7e49988790b85 0xcea3fcc4950ff1 0x4fc17c42398472 0x25dc5354ae1828a))) (q (q (w 0x2b8e1f9854894d7 0xa94156829f1121 0x2b961598850855b 0xdcc1f583a3082d) (w 0x176c18b8ae786ea 0x1ec2574c4c10026 0x1ecc3de8aeb88de 0x2bbe255848895db)) (q (w 0x1c6a578cae90bd1 0x1e9c40887bb09b6 0x163c20b47a79016 0x1494255880b9342) (w 0xc5c1b983eb0746 0x2bc4574801306ea 0x2bc627685ba95d3 0x20243df80230fa1)))) (q (q (q (w 0x1c6c3df40238f56 0x2b9a579c8150f56 0x4c57483170b4e 0x215c3a24ae78956) (w 0x1ee40c187a490af 0x2ba648e84fb0b22 0x123257ac4ab0919 0x43c57a4af78982)) (q (w 0x3c009837500ae 0x2b9e573806d062e 0x140a57ac3a308bd 0x225c5744af989c2) (w 0x2bf608f84d495f7 0x123257fc121021d 0xdca580c1490282 0x12b42464b038026))) (q (q (w 0x2c1e007810f160b 0x1b843d587811029 0x2c2648e84fb0d4a 0x24c256ecadd1029) (w 0x204c12485610602 0x1eac40487df101e 0x2b74297852b1617 0x12342a48b070eb6)) (q (w 0x3c005810f047a 0xdd418b8b0100ae 0x2b9c58183a30026 0x8f411a854a9607) (w 0x2c3623a8788960f 0xc5c02b87470911 0x3c58185b906ea 0x1e043d547478026))))) (q (q (q (q (w 0x2c2429685e89607 0x1a7c437883e961f 0x204c3e88745033a 0x2c463d58809101e) (w 0x2c3c589c52f0a56 0xca40bb875b02f2 0x2c44d823d065e 0x122408582f10b72)) (q (w 0x2c0a587c9a1091a 0x1f4258ac81510ae 0x2b9640a880f15ca 0x1e1c2e14b179342) (w 0x2c6e23687969633 0xcbc58b4b1d8fea 0x2c4c0a4800b0652 0x2c19783290eb6))) (q (q (w 0xe8c5878149158e 0xd9418b83731342 0x1d1e3a38ae70026 0x2b1e19783310015) (w 0x1222573c1f502ed 0x172403d4b0f895a 0x1efc4ec874480f7 0xe8c1a983729627)) (q (w 0x15c02c8318962f 0xeac1f58376963f 0xddc00886fc8757 0x2bec36d43eb86e6) (w 0x1f9257dc79b0b86 0x208c30e4b2188e2 0x10ec21e80669047 0x14ac2ee8b149647)))) (q (q (q (w 0x1ac1f583650a5a 0x14942978b0a964b 0x12b403583eb0bd2 0xc5c591848f0912) (w 0x2bfe04a8afe87d7 0x2c46292852f1621 0x123c2448b2507d5 0xfae18b87471646)) (q (w 0x2c963fb846b1029 0x3400486fd06e9 0x10ec21e80688dfb 0x2ca62608489164f) (w 0xc5c59486fd1609 0xfac18b8b010672 0x17142dd43398e8e 0x11ac23887e087d7))) (q (q (w 0xfac2548815160b 0x1a7c437837a9657 0x1d143fb88090fd6 0x2c22596c80f1026) (w 0x2c2629585210a5a 0x5e45848b1115c9 0x2cac1b7805b043a 0x1f3a572c35906ca)) (q (w 0x19a584c2bd054e 0x434176810715ca 0xca4591848f0912 0x1d1c1978235045e) (w 0x20fa572c339062e 0x25ec5178b2b833a 0x14ac292852f002a 0x1a7c437846b12f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a7443a8ab70e7a 0x340048a3f06e6 0xd941968b291122 0x1cf618b8b01162e) (w 0x1b3c517c46b156d 0x10ec21a8b27165f 0x2b22598c8530912 0xc5c5808b310956)) (q (w 0xd641f54b318e7a 0x2cc429583730876 0x2cce3a3833915ca 0x214c244843b0d79) (w 0xbc3334b35862e 0x123c2dd810d0b8e 0x171c21e86bc8b8f 0xdcc292852f09e6))) (q (q (w 0x12ac00644f3862e 0xc5c58084f30b8f 0x13ce39e8b31166a 0x171c1b28b1106e5) (w 0x2cc45998b3509e6 0xc5c58087470e7a 0x35219ccae50672 0xe3c01944f38132)) (q (w 0x2437c45c7819e 0x1a239ec4bb001a 0xcda572c91b06aa 0x11a43fb4b1180de) (w 0x171c3644b318fd6 0x165451645c788c2 0x2cd62558a2e9667 0x17d259bc09308c5)))) (q (q (q (w 0x2420685f5887a 0x214c5728488881b 0x1b3c23586d295cb 0x8f40f68a729673) (w 0x16e402c8a749677 0x1bf4006848f06ea 0x16453946fd862e 0x12243a9841513a2)) (q (w 0x2c0459d86fd164e 0x1bf63a38339062e 0x504032843d0915 0x1cf621a873c8ea7) (w 0x12342dc82f10a9d 0x207c0334a738912 0xbc42474a75847a 0x2cee2a4854d0b72))) (q (q (w 0x2cf629585250b2d 0x1a459e84a91671 0x177c20a800d06e6 0x17d45398a751676) (w 0xce43a383171602 0xacc2e143398dfa 0x1bf64bb82888bbf 0x12440928141021d)) (q (w 0x21a421d80110e8f 0x232a539c3170672 0x11ac3f84a75923a 0xce42648a729677) (w 0x50448d849094e7 0x29042484b3d80da 0x2d0651d8806967f 0x1ef25a1c4150019))))) (q (q (q (q (w 0x2d163d488110a26 0x2d1e23a846b0f19 0x1d1a5a4c49f00b5 0x1d1e21d801107aa) (w 0x152c2a783d30b2d 0x2d3658381f31697 0x1b225a7c8690671 0x213c2e14b51897a)) (q (w 0x13042c38952909f 0x254e0a48b3c8983 0x153a59ec52d06e1 0x162c53a4b5383e6) (w 0x2d56197800d082e 0x2d5e40684db1195 0x29d45aa85291629 0xd5424983650992))) (q (q (w 0xfbc1bb83ab06a6 0x2d3c21d89530672 0x5245a1495394e6 0x2c1c40f82f10922) (w 0xd641aa843b0a9e 0x29cc5a78953103f 0x2d0e255841692a7 0xddc292849314e9)) (q (w 0x254c19c83ef06ca 0xce65398b4f103e 0x207e4348317161d 0x26341b883ef0911) (w 0x254e18b848886e3 0x1eb23a2c8830e89 0xa8a441c2b31612 0x1c1e00487070e06)))) (q (q (q (w 0x263624689cd021d 0xa6c01781b3147d 0xb3441e49cd853a 0x2932539c2a30536) (w 0x2b74244486b90d6 0xba587c317149b 0x1d06151829b0e82 0x2d3e27881f70a95)) (q (w 0x246a587c869161d 0x207c5874b55881e 0x17845aa8488903f 0x6bc28e4b0f895a) (w 0xb442794b598b1a 0x13ce0d6829b0546 0x12b459247078e0e 0x15c21e8435131a))) (q (q (w 0x21a41ba83ab062e 0x8cc516481f903e 0x130c2ec801f0a96 0x2c9655d84e912aa) (w 0x13da0c4c18902ed 0x8dc2a74b5b8c5e 0x12bc4c64b5d8a92 0x2d7e049802e931b)) (q (w 0x2d86516875b0cf9 0x1f325b1c25d0f9d 0x2b040c34b65863e 0x204420087ce9583) (w 0x2d9e3ee87a9100e 0xa8a5b4c82b1645 0x2d1c58e4b6b8366 0x17845aa848c963b)))))) (q (q (q (q (q (w 0x1c0c5b5803096db 0xf4c5774b6f8546 0x2dc60fb817695df 0x1232388c3d30e21) (w 0x18743ef4b73827e 0x2dce0a38b7296eb 0xba4b7c96f0fbd 0x28fc1504b778132)) (q (w 0x12a424442a18e06 0xa940774b79886a 0x2df618387ae96f7 0x6744924b7f8602) (w 0x2e0616184e6924b 0x11ac3ea4b838b86 0x2ab65568b82970b 0xa2414182db0161))) (q (q (w 0x16ec0b786ec970f 0x207a5c4c2cf050e 0x10043e84b8b8bc6 0x1f7c40488130f56) (w 0x12ac21e89cc8803 0x2dcc520848d091e 0xce420085c9053a 0x15c18b88691716)) (q (w 0x1494297852b06ea 0x1efa40fc81f06e6 0x3521c0c7ab0702 0x2d742cb4b7396e6) (w 0x26840348b8b8a92 0x9244a682f2971b 0x2c4bd801503fe 0x1784536810b0abe)))) (q (q (q (w 0x12b44d8848d1576 0x2b9c005494d8bea 0x203c2b08abc9363 0x2b9e40488130f56) (w 0x2e3e37786af107d 0x13045ae89a1165d 0x2e4623587ee965f 0x1a7c4378933100e)) (q (w 0x9440e9819b09ee 0xb5c2af85b916d2 0x2ca42c9486f923a 0x2cbc437818b1646) (w 0x16e408585e102b2 0x12b4244848d09aa 0x2b22437cb790bea 0x1232597c9b1034e))) (q (q (w 0x29325c9c10b095e 0x163c5a18b2f0b72 0x21bc35e89a10316 0xeac2fa83650a66) (w 0xdd402c8057162e 0xc5c5c98373075a 0x2ce2437c81f0672 0x179458a4a4d9342)) (q (w 0x21bc1b9852d149a 0x207c18b85f516f2 0x6cc4d8486f86ca 0x23842c84b2f8016) (w 0xdd402c894c8b23 0x2e5629085e8929b 0x207c19c8317129a 0x21bc4a6c5290a42))))) (q (q (q (q (w 0x5c428e486f86e6 0x2e6617d8ae6972f 0x2d0c56481f505e6 0x2e4c35e89a10b1e) (w 0x2db25cdc5f50bc6 0x2e6a5b6c10b0986 0x21bc295852f0a4a 0xc5c1b983ab162e)) (q (w 0x26c2437c81f0672 0x21ba5cdc00b034e 0x12b4572486f90d2 0x2e7e0fd82f8973b) (w 0x2d0a5cdc5b91735 0x16e44a389b10b4e 0x19459945a79726 0xdca5d0c06700d2))) (q (q (w 0xab4410494d929a 0x1a454d80070d3a 0x1a1c018802f00ce 0x1e21e84250d9e) (w 0x82e105831b05e5 0x251c0e982a5109d 0x1642128c31b04a2 0xab63de880d060e)) (q (w 0x82c5cd806f04a2 0xd945b68007123a 0x29341ba805900ae 0x1e21a8317087a) (w 0x7d40d381cf047d 0x2e4c5a18ac91736 0x1c35e8b8d0b1e 0x21bc40f83390a66)))) (q (q (q (w 0xc5c1d5843d0b72 0x25341b983ad162e 0x10f421a8b38800f 0x73c18d85a6839f) (w 0x15c58b83170756 0x21bc1b9852d0332 0x207c003837500b2 0x14941b940078672)) (q (w 0x121440589b0839f 0x82e2dc82f5128e 0x82a128c5e3000d 0x207c19c8b930636) (w 0x15c58b83170756 0x164437852f0332 0xdcc29586bd06ea 0x94421e8007039e))) (q (q (w 0x73e0f78176800f 0x26c4105c1b50015 0x105428e425189da 0x24e41cb43ab8822) (w 0xce459285810746 0xc5c2fa43a392aa 0x12241f283748a57 0x42c17c45a7800e)) (q (w 0xf94083805a8d3b 0x2e72405c4890916 0x17d435e881f000e 0x1c40f8ae512be) (w 0x16462c8880c9043 0x213e0038339161d 0xbcc0fa84ab0015 0x2a6e25589b0949b))))))) (q (q (q (q (q (q (w 0x2bca587c84f0bd1 0x1c43783710a5a 0x2c3c4a6884f123a 0xbec57d859086e3) (w 0x5d454d484f86ca 0x213c17989470322 0x26044a688210672 0x207c003837112be)) (q (w 0x41c18d484f90de 0xdc44af848f1537 0x164437881f000e 0x2934587884f167a) (w 0x257c4c088210672 0xdc6003881f06e2 0x130c0868a110819 0x213e0a3809e9043))) (q (q (w 0x2bce24782ef0a9d 0x103257dc48705e9 0x16c09486bd109e 0x2e7c17c81f303f2) (w 0x2cd2094caf3090e 0x7e408686cf0df2 0xce417982f50aaa 0x169c1b88007103e)) (q (w 0xdc440f83391282 0x1be618b8af28aab 0x1b42350c4870d41 0x19bc15181830042) (w 0x1b3c3438031005e 0xbec37c86a10bea 0x26842438b9e8043 0x1c43780208d0f)))) (q (q (q (w 0x207c1b885a70d0e 0x1af2010c5550672 0x123c177854d0ae6 0x8459e83e50bea) (w 0x169c34380070aaa 0x8619c881f06e2 0x2bcc1f284ad0251 0x15342ec85968253)) (q (w 0x123c033806905de 0x155409486a10bea 0xce42d386870042 0xdc44a68007103e) (w 0x4a62fa86bc8043 0xce440f894115f6 0xbca177c0210bc6 0xce41778a9d03e6))) (q (q (w 0x4a2177c007103e 0xce440f8687062e 0x136447084f686e3 0xdc41d188210ce2) (w 0x1a1c17782fb06ca 0xbbe2d38339103e 0x257c4c08a4d0251 0x2a2c40541298bc6)) (q (w 0x207c19c812915ca 0x861778021000e 0x41c437895906e9 0x1c177895f091e) (w 0x1c4a9881f0042 0x1c445ae800c800f 0xeaa010c43b1302 0xacc40c41298376))))) (q (q (q (q (w 0xdc62df85ba85df 0x2b721d1c97705e5 0x8dc28e43ab895a 0xeac24443e58466) (w 0xeae00383550876 0x155637389610f49 0x15562aa86e70f71 0x16f458945738d46)) (q (w 0x178c1ac83650b76 0xd6401083ab0876 0x1bba003c00706aa 0x12bc00643558ae6) (w 0x10542ca43ab8956 0x169e0f782f88ae7 0xdda2ecc4c9000d 0xbc23246718a4a))) (q (q (w 0x8341d146878066 0x25dc5c343a38dfa 0x1b4624189d28d43 0x1ef237ccaad1709) (w 0x2d4c53a4711860e 0xc5c4e8849306ca 0x1c1f7849f00b6 0x1d142d48b8a9017)) (q (w 0xd94405810f00da 0x124400889d10926 0x10ec2ec849f062e 0x16a600383ef06ea) (w 0x224c2e18b7b1639 0x2d045c288870dde 0x202c520810f0272 0x124424f85a916a2)))) (q (q (q (w 0x26142ec849306ca 0x441bb83ad062e 0x1c1f783750876 0x43c2f185a8821f) (w 0xfbc5ca8376821f 0x12421d6c10f000e 0x16a621d800d0216 0x14a437c480b90d2)) (q (w 0x29ec1b28b5706ee 0x1c1f784931016 0x2d542c5850b14da 0x17641d68abb0bc2) (w 0x19c219cc339021e 0x43c19c800707de 0xcc1c785a8800f 0x124408681ef03d6))) (q (q (w 0x85c18d410f886a 0xeb62f9864c8673 0x1a21f7c3cf0019 0x15d42a443cf879e) (w 0x12745a445d987a6 0x1be62bb89fa8ce3 0xbd2405c00912f1 0x19c2001c9d30006)) (q (w 0x2066086885313a6 0x207e24983bb0911 0x122408383cb00b5 0x14ea410c43b0916) (w 0xe141b1484f903e 0x195632a865090df 0xf4c2a5823b0b2d 0x23864d081fb02ee)))))) (q (q (q (q (q (w 0xbe411f810b0015 0xcac194800a847f 0xf3e1e78b28929b 0x1f0a206c40d10a5) (w 0x95c173495388e2 0x5c438a49798606 0x124424f8a409303 0x11841cc89858912)) (q (w 0x2d2a4fdc4350d92 0x1c5638a89810366 0x1fca271c4e30a01 0x30c017498188d6) (w 0x29d61808abc949b 0xd82545c3bb0a75 0x1e721b0c06d095e 0x1e0a4a2c7cd128a))) (q (q (w 0x1f4a3c1c2c3058a 0xe1401947d388e2 0x47c0ac4aad819e 0x287a09cc139023f) (w 0xc3c3934159841a 0x9161228404841b 0x16a202c49d07e9 0xbd4179810703e6)) (q (w 0x287e235876e8e4f 0x25ea55ec3fb0a01 0x1dc1a4497b8012 0xf544374ae580ea) (w 0x66c14d486f89de 0x13c41634af39266 0x12fc0fc8008858f 0x43440c83bf05f2)))) (q (q (q (w 0x29ae535805a877f 0xf542ec86f90b51 0xf342a746f989de 0x296c004454f94d6) (w 0xf344d04a5b9032 0x1a1c062846095f7 0x13bc1ea8210961f 0x2c2bb8b4e9627)) (q (w 0xf622ecc4f10bb2 0x177c4a94b1780d2 0x2c96582878b0dee 0x18b2594c2d70f2d) (w 0x112e44b86590896 0x23c624488f10919 0x1af259ac23505e9 0x7cc37c81f113de))) (q (q (w 0x224c2968b0283e3 0x17341b586ef0fd6 0x42c17b46f98e8a 0x7cc2ba85771592) (w 0x127c338855303e2 0x1be637c881483e3 0x14b459cc4710fd5 0x2cf640a88931606)) (q (w 0x1be444381f10fbd 0x154c2ec41f18926 0x250417b8141020e 0x214c4fc86bd03f6) (w 0x17662268b148aa7 0x14b43f588f71649 0x1be426c85d9102a 0x1bbc0f885531012))))) (q (q (q (q (w 0x1bbc5ba41f1967a 0x1bbc48581f1167a 0x5b42a741f1967a 0x17aa0b7c19302de) (w 0x7c22a9c95b15aa 0x285437a41f195ba 0x7c60f885e88bb3 0x5da37cc2bd0f09)) (q (w 0x10f454b488789e2 0x92c35e48f78876 0x18cc0c349418e32 0x18b418485f902c2) (w 0x18ce43f85cf0ee2 0xb5c0578157129d 0x256e15e87b6929f 0x1a2487c90f14b9))) (q (q (w 0x7cc4f74a97821a 0x2b7626583b295ab 0x1364436801d09ed 0x2c96052801c962b) (w 0x15a449982230b39 0x7c2499c6b10d8e 0x12f45874b3d8bca 0x2d2e062802e9693)) (q (w 0x16e4086854713dd 0x13bc1ea80208a8f 0xcbc16380668043 0x247e25e891e93df) (w 0x10d4244839908bd 0x2d5605f8614969f 0x111e1f084470c65 0x1f3a319c3331015)))) (q (q (q (w 0x276c3774925924a 0x2d5e1f3849093b7 0x1925aec3c900b5 0x201a5b6c3311032) (w 0x3a458e4925924a 0x134423083a916f7 0x133c5208aff1686 0x7f4419849100aa)) (q (w 0x15242a685b909e2 0x161c037806d0a62 0x7f659e83d303e2 0x13445208aff16f5) (w 0x16e44198491093e 0x23c257fc06d07a6 0x2bfa5bdc05707e6 0x107426083a90712))) (q (q (w 0x7f45bd86f50a62 0xf4c2c38b3d00da 0x10d453441fd83e2 0x241401b88f88983) (w 0x260459d8b91163a 0x124c2e686ef0d5e 0x158430e87da91f3 0x1ad42e789270a76)) (q (w 0x298458e492790fe 0x23c2534c40b14c3 0x10740368af715fa 0x14cc47c8a6915ef) (w 0x10740fe8557000e 0x7c459e85310982 0x23e60a085e083fb 0x26ba534c3cd15c5)))))))) (q (q (q (q (q (q (q (w 0x122c26a8a4102ae 0x2d240c581d282af 0x170c58c82a51106 0xccc0ab84930dba) (w 0x28fc1d483a5045e 0x247c2308b511136 0x7c421a8af510de 0x1b7659e85310a66)) (q (w 0x1dac43684471479 0x173441884d9112e 0x225c453861d10fe 0x3ba223c6db10fe) (w 0x28fa453c13d028a 0x229c07780f10666 0xe6c18b8a6095c7 0x134426989f911e2))) (q (q (w 0xdc4a788a715c6 0x170c58e82a5121e 0x14c42f086dd088e 0x7f459e8533037e) (w 0x83c18c439b83e2 0x6fc223420f8552 0x3440648b188553 0xc6621a8461147e)) (q (w 0xa8615080c70399 0x177c223c46b0f89 0xa9418c8b1d0542 0x16242ed82a90b86) (w 0x7f459e85330736 0x1bdc3c8439b83e2 0x2a043e48b9108ea 0xaa615486dd8fae)))) (q (q (q (w 0x74c441818f0ce1 0xe94117833302ae 0x118418c889b0752 0x7c421a891f16a2) (w 0x23c20abc5c3054a 0x229c26886b91516 0xdc4a78ae30de2 0x243c58e85610c3a)) (q (w 0x55c4c08b851676 0x170c15281f1167a 0x5e444b886c82af 0xea428081d30d5a) (w 0x2acc078418f86f2 0x243c58e83af09a6 0x8ec0c78b5114c2 0x157c2c9823100d6))) (q (q (w 0x247436e81570bc2 0x14c415485c3054a 0x1c0f88b3d0a66 0x2cf436e839b0aae) (w 0xf4c37a415783fa 0x7f642785cc831f 0x1d2a154c3d30421 0xe245a8431989c2)) (q (w 0x12441f3848a8737 0x122204cc0990ebe 0x2bda082c671020a 0x161c1e982a90ce2) (w 0x1b40358592874b 0xebe58f83d88753 0x1eda1f3c2cd01a9 0xf8427b46dd89b2))))) (q (q (q (q (w 0x151459f81cc8e97 0x15160178460839b 0x4bc081475f90de 0x40e1a183450442) (w 0x11843af80cd147d 0xb2c15088f6819b 0x247c49c42a1886a 0x1d7e19985e0868b)) (q (w 0x1fca427c06d1621 0x1f2a437c7ef0ac2 0x193410248838566 0xc7404189790be6) (w 0x13c427785e10d9e 0x23de29c87550e4a 0x247e12185691261 0x16ea4a7c9650fe9))) (q (q (w 0xd14405821f11ee 0x5fc1b4894f0982 0x14c40f887bd04ae 0x21b4374866b09b2) (w 0x124c2e686ef0d46 0x237a1a2c807167a 0x2dc4fb87cf054a 0x11840668b4915a6)) (q (w 0x33636781f10982 0x3344a782630c69 0x20c338820106d2 0x13bc2f086cf063a) (w 0x1d5439281f109e2 0x136429981bf0a62 0x5e433283650fba 0x9a440386a310da)))) (q (q (q (w 0xd3c04783ac819b 0xb9c30f815f040a 0x1f3c12e831f05d2 0x16ea047c7550e4a) (w 0x2d043778345019a 0x2cf43ee84930b9a 0x18cc2f040cd82ae 0xc7c31043458e46)) (q (w 0xd3e12e83010c3a 0x122c07983450f9e 0x7c406683ad9066 0x23a066c1570fba) (w 0x19ac43689330602 0x1bc437483450d46 0x17345a0818f0dde 0x201c26c849314d2))) (q (q (w 0x16d440887dd0a72 0x1f740f880cd075a 0x187a066c157167a 0x1bbc1d6c34516c6) (w 0x10943ee861d074a 0x14c40f880cd0b72 0x55c40384d9167a 0x3d412d8988819b)) (q (w 0x17ec00081870646 0xf1434486370096 0xc641ee834d07f2 0x1ae40f2886d0b36) (w 0x247c12386a30d8e 0x1bbc378859110ba 0x1c9430e83011262 0x158426c877b0eaa)))))) (q (q (q (q (q (w 0x1b02025c80d100e 0x2ac592434d8d66 0x6fc23c804a874b 0x204406687dd0a66) (w 0x2bca066c157167a 0x1540e683710596 0x201c357855f020a 0x16242c3880b066a)) (q (w 0x95c3de41cd83e2 0x73421a82a1129e 0x21b427b808f066a 0x1ba448f86a30cd6) (w 0x204430e83010dde 0x136459e85330fba 0x161c4058539100e 0x55c06681f10b12))) (q (q (w 0x1f7440884790096 0x2cf429981bf02ae 0x23e4c288988097 0x68401380f9104d) (w 0x140428186cd06fe 0x2704358836d06d2 0x1364213861b0b66 0xf24478402784ba)) (q (w 0x3360368057093a 0x284a0abc36b15d1 0x12a0e6c89710fe 0x13bc5af41f18bce) (w 0x1ccc5c485bb0cce 0xc2150c2cf0b7a 0x127c059437182d6 0xdfe41184a08167)))) (q (q (q (w 0x24341b488390835 0x1b1c5ad88d104ca 0x1bbc37886a30c3e 0x1d6453a861d0ace) (w 0x56c40987ab0e52 0x109421e843b0d7a 0x10041fcc4d90542 0x7c429a839d0fbe)) (q (w 0x1aac47f44258096 0x178c21244c191e6 0xdfc3f544258096 0x140e29787df06ff) (w 0x24c2212c04b084a 0x178c2124531848e 0x7c458584258096 0x1fac1b58b2c8b23))) (q (q (w 0x7c402585910a5e 0x178c0254425884a 0x1faa212c4250b23 0x2d7c37645b386d6) (w 0x13c41d7807a8bf7 0xe142dd85c90bf6 0x118422f89850712 0x12c2de81f10a6a)) (q (w 0x14bc4fd407b886a 0x1ee212804b00f6 0x203a0f8c02f10e1 0x11b43cc43af8ac2) (w 0xfcc2ae44258fee 0xe061c087de87e7 0xe02025c5030095 0x1faa025c04b00f6))))) (q (q (q (q (w 0x204c1d7807b915a 0x12e2c8804a88db 0x2022281c5130fe1 0x21b2025c5910096) (w 0x289a2c8c8f3138e 0x140c3d045fb859e 0xb742e545038f66 0x188616788ae8c37)) (q (w 0x18ce04a81210161 0x10ec3ab83710999 0x19945244371887a 0x18d630f88b2899b) (w 0x18de30f86ef0c39 0x1002359c42710d6 0x12c2f186b310fa 0x1fda359c4d90bce))) (q (q (w 0x27a2359c6b30bc6 0xc0412b86c18c3e 0xe023abca530ddb 0x1d5a3f8c2d3059e) (w 0x178c3f885cb12e2 0x1ace02584d90d66 0x1d5e12e82b111b1 0x1acc411c5e31011)) (q (w 0x20ce2f187de8d67 0x13343df46b38d66 0x187443e825d0dde 0x122a200c4010fa2) (w 0xe9c33884d5023e 0x8d41c081db0312 0x16d42de81b3045e 0x172c3438ac9139a)))) (q (q (q (w 0x25d43f880cf01a2 0x179c02585e30802 0xe141c48461016e 0x208c359843508be) (w 0x47e41986b313f6 0x21220d9c84f0bc1 0x117a155c0a90556 0x2be21c0c461155a)) (q (w 0x209a0d0c56d0342 0x1dc1a543a78ace 0x86c026440180ea 0x116e22d883c809b) (w 0x2b6a1e2c3db0789 0x16e45b443db8966 0x15b62788700899b 0x27e2359c4ed11d9))) (q (q (w 0x16244f747018e8e 0x1fc612a8a488e8f 0x29da41cc2571449 0x12f453d483d8b7a) (w 0x1d4e0a487529093 0x15021d1c0590745 0x7ec54845418a86 0x21ae2de8b868a87)) (q (w 0x13ca2e3cb270b8d 0x16dc1b844f380d6 0x21f62de8b8886e3 0x296a456cb931319) (w 0x1e434848af821a 0x3e621580f88d23 0x1cf223fc42908fd 0x10dc489473d897e))))))) (q (q (q (q (q (q (w 0xdc621a837091b3 0x24a2155c2550555 0x61443648df8586 0x1fd421386c091db) (w 0x47c3ee82fd04ae 0x23c608f880709b2 0x1872224c44904e5 0x109c37648f78dd2)) (q (w 0x23fe46687988ddb 0x23c425686ed0fed 0x1bb647884ad0fbe 0x23c437684ad0c5d) (w 0x1bb61688ad88c5f 0x1efa3a7c74f0b75 0x1b02478c11f095a 0x1f44360c30104ba))) (q (q (w 0x22241fc8ae69227 0x12b4180837f073a 0x12b42f38913023e 0x1fdc26c8427023e) (w 0xdfe478811f095a 0xdfc08f84ad1011 0x47c25687de86ff 0x7ec032437f86fe)) (q (w 0x95452343f987aa 0x244e2778a0891e3 0x24a614e89950545 0x25961978589146d) (w 0x1d1c27783d50aa1 0x16a23a3c58903f2 0x14bc30d498987aa 0x130c4c48b6c8c37)))) (q (q (q (w 0x130e0858b9f00d6 0x1d1e3a3810d1421 0x16724c6c3310985 0x272448042438486) (w 0x270612a861e932b 0x138a4e4c10705f1 0x274c0ff44e386fa 0x28fc48b889093d3)) (q (w 0x1aac47948918e06 0x1f443d583af1656 0x7c2355c813101e 0x16f44c189130062) (w 0x15741f9885883e3 0x21661e6897687e7 0x1d1c0058ac70985 0x2b4060809e8987))) (q (q (w 0x151c42c84908183 0xbda2a3c10d0b72 0x1aac404427f84fe 0x245e13085f28d57) (w 0x17424c1c32d0495 0x226c14f48a5914a 0x12ec4a6866693df 0x25d406582d50cfe)) (q (w 0x22fe06588be8ccf 0xc6a1f9c21b07e5 0x85c0cc49758436 0xca41958ac88333) (w 0xd6c4d784909413 0x284621a845f08c2 0x1f2c3e685130f39 0xebc289479d8f5a))))) (q (q (q (q (w 0x204c3d6c7ab101e 0xca451c4a139012 0x12fc005873c944b 0xd6451a44bb8976) (w 0x5e42fd4359876a 0xebc28985910f7e 0x202440987ab101e 0x1244525848a8a27)) (q (w 0x2ad22fdc9af0b23 0xe242fd47038e06 0x10d422f84611422 0xb4c51284ba8bf7) (w 0x174239ec93d0977 0x21fc32c862d0892 0x24f60688a3e8893 0x12ec39e8a251096))) (q (q (w 0x18cc13f44bb85a6 0xb3c513887d02b2 0x153213fc4350cce 0xd7c364454d90b2) (w 0x1b2659a82f68ccf 0x35c004809f04f6 0xcc0868547097e 0x27e21a85bb0e66)) (q (w 0x35e12681ad03b5 0x32c16a89ef0cfd 0x9fe2de827e849b 0x18520cbc19705e5) (w 0x12fe38f874d0eee 0x185602b80550ab9 0xd844d980570635 0x2dcc03283f902e2)))) (q (q (q (w 0xbd406386711042 0x24a417c89d31032 0x1c7e085806b0656 0xd8626a83e306c1) (w 0xf8e035806d1311 0x42c40c8b9f00c9 0xa9c452473d87c6 0x264426a474d84aa)) (q (w 0x1dde09e806d1602 0x1d4c1fc854305ed 0x42c4298b010916 0xd845c9485987c6) (w 0x13417b43618216 0x1cda0f9cb4d03e6 0x21f64e68b6f05aa 0x206424883d31411))) (q (q (w 0x244c39986bd021a 0x24a450b829a9313 0x264617c81f502e2 0x27e4338804d16a5) (w 0x19c454e49ef87aa 0x284612a8a2293f3 0xb4c477889b0539 0xdfe317837e91df)) (q (w 0x7d40f5882100cd 0x41c19c4a1790a6 0x1dd417c82f303ae 0x75e035806f046e) (w 0x1a82410c6711041 0x56443546a18432 0xbd41798107021a 0x1341f4848c9447)))))) (q (q (q (q (q (w 0xce2026c97705da 0x12360c882ed9392 0x1bc4f780671362 0x12bc39e49c99032) (w 0x1c7e257871e944f 0x41c4ba871515cd 0x30c4c8817305f6 0xa7438f81bd128e)) (q (w 0x1c5654c82d50536 0x13540b986d10b75 0x4e40de89470636 0x35449482a3020e) (w 0x2b24255841d1032 0x35654c87150e3e 0x1af417989131731 0xa744be82330186))) (q (q (w 0x21f2368c2d50536 0x7e448982f9021a 0x144c38ac06b00de 0x2cc454c80d50da2) (w 0x144e30d802281ab 0x2d0a06ac0d51662 0x1b4620e838307de 0xb744df84d301e1)) (q (w 0x1092078c52f006e 0x26543d540d581aa 0x202440987bf09a7 0xf4c59388670abe) (w 0x1eb43df487d9312 0x12ac43e88091026 0x354194832b1592 0x3c23d6cb311532)))) (q (q (q (w 0xb74453833b00de 0xc1c155487d806e 0x1fdc3e887bf0f32 0x12bc09e8360914f) (w 0x35418e88a69253 0x21f4011497d8f5a 0x2cc406a87ad12fa 0x3544448b3081ab)) (q (w 0x19c42578a9c8f5b 0x21f65838b4d0676 0x165c42c81f30209 0xcec03684af0216) (w 0xf2c2ab8404820b 0x2b244e6871506de 0x30c07084d50956 0x107c50789f7050e))) (q (q (w 0x288c4bb8311093a 0x2cc4167829b053a 0x21c407084d48187 0xbdc142816b0906) (w 0x2e340fd804d0506 0x16e421e8371164e 0xb3c150891307a6 0x73436140e18956)) (q (w 0x1eac40783af11e6 0x107407088091026 0xb3c38f80c31412 0x30e3d680d51662) (w 0x2e32070c4e10a79 0x1af2010c5f50042 0x13042af82c71226 0x202440987ab09b2))))) (q (q (q (q (w 0x12743e883cd0bea 0x35451189770d56 0x2e4a0e6c0c30f5a 0xcec338843d07f2) (w 0x2c1c5a6887d0a9e 0x8d42a686c883e7 0x12ac2578ac9142a 0x13bc35e810d0a8e)) (q (w 0x15420f9c1f309e2 0x219c11a86bd09de 0x2e4c2fa8a150676 0x1a8211ac49d079a) (w 0x25dc2ae805515aa 0x73435581f3046a 0x179c06a87ad0186 0x35631982f68187))) (q (q (w 0x30e2e080c306fd 0x15442af807b1011 0xde439986bd0cce 0x4345a78671021e) (w 0x10d422f83990922 0x1ee06184a9023e 0x1ec0e6c46d1011 0x12a421a845f06f2)) (q (w 0x196447f407b8186 0x1b2414982fb0cc6 0x22bc1538255063a 0x1f441df810d018a) (w 0x1ccc4c486bd16be 0x2a6a0f9c0b7086a 0x8fc17982f9042a 0xca428980d2842b)))) (q (q (q (w 0x5cc5708a3f042a 0x23f401985bb02ea 0xe241c281f30b1e 0x118422f87bf00f6) (w 0x30c254811f086a 0x21ac0c6803280f7 0x19c42488977021a 0x2d3c1cc849d093e)) (q (w 0x12a408f843508be 0x1ccc2a386bc831b 0x222413f86ab0b76 0x1ec2dd835f031a) (w 0x47c21a845f0bce 0x1cba03dc0c30952 0x22a4151829b05aa 0xca451b81f90eea))) (q (q (w 0x134452b87368187 0xb4c383829d15de 0x1dd44e4418d8b6e 0x2b240fc8a3705e6) (w 0x25d45a941f38b6a 0xf4c24e86710e4e 0x252c0c681f315de 0x16dc2da8003020e)) (q (w 0x1ec38f8b310b7a 0xd9451d8808831b 0x204a0f9c52f0762 0x216c0f9880909a6) (w 0x124c24e86f50abe 0x282420e8aef07a6 0x16dc2da871f031a 0x636598807b14a6)))))))))) (q (q (q (q (q (w 0x7ce02c849d1539 0x25d419c88e10d79 0x2064083872713de 0x16dc0f985b50006) (w 0x9fe2a086c8847f 0x86e2ae821b0dea 0x8fc082887d047a 0x16dc2da818d03e6)) (q (w 0x1af2082c07b0b7a 0x1c1c279824b0da2 0x17141d8418d85a6 0xa8620e8b43062e) (w 0xc40c818d1425 0x4142c78b3114a6 0xec20c6c07b0e3e 0x122c24888690816))) (q (q (w 0x624338435f8b6e 0x1af420581a90912 0xd7c08682f10542 0x10742db85b50a5e) (w 0x1b44509807b1412 0x1c7c0c683291412 0x163c598807b14a6 0x25c431a4189820a)) (q (w 0x24740c487d104aa 0x41603d8a53020a 0x120424389750041 0x8617982f9020e) (w 0x8d443e8a150435 0x16d406181f90042 0x12ac56485bd0b6e 0xb4c5124021895e)))) (q (q (q (w 0x30c07884248187 0x12bc56480211426 0x294c59881050956 0x28fc477402180f6) (w 0x179c01040f18186 0x3c41c789408043 0x272c3cf40f185a6 0x1bbc35180f102ae)) (q (w 0xbcc11f82fb0ba6 0x43c24985bd14a6 0x12440858b4f0ce2 0x12a42db845f0732) (w 0x24740bc88e281e3 0xa642e3821102ee 0x16d40788a0910b6 0x19c4087849308c2))) (q (q (w 0xe64248810b169e 0x8425485b708be 0x8fa078c5e700f6 0x42c2da81cd0bb2) (w 0x3c42f385b70922 0x16f45a78399093a 0x16dc254845f06f2 0xbca078c02100f6)) (q (w 0x25345978191091a 0x16d41c084bb01a2 0xa082c5bd0b6e 0x1aaa001c10b028a) (w 0x163c0fa8215034e 0x28fc40c823f0a8a 0x12a42db84610006 0x1544ba827e821f))))) (q (q (q (w 0x7cc4fc8b4d0dea 0x14bc16e89e682af 0x8bc0ab85fb0046 0x16d40878239142a) (w 0x41422f83850b7a 0x16dc2308003147e 0x1ec25480f11096 0x47a001c5e70042)) (q (w 0x294c001862f0952 0xe2f185c100f6 0x861cb80310a31 0x8e28b84130a31) (w 0x1ee207840b0a29 0x149c1cb88630041 0x14643ba85148043 0x2d840b8869c81e3))) (q (q (w 0x1a7454341058a3a 0x43e28b81b502e2 0x2a08fcacd16c1 0x16520abc2c70b0a) (w 0x62628c85150476 0x340058033023d 0x47e40c873d108a 0x6363f584730f31)) (w 0x117a0c8c6290fc9 0xce412841a7959e 0x7361ca845e836b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,16711991515),(2,968378385838825631),(3,129758010237125),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,188186834760201105790816354310),(12,508940846780293161),(14,20855925909872747059740678),(15,1148547113099509926),(16,5050891987919620723791452446204050),(17,1044962122311262374),(19,18278974245651169895316520243914915844),(22,106663500726409),(23,106663500767378),(24,106663836401810),(25,109414427410578),(28,11275534473),(29,13423018121),(30,13423149193),(37,1049465171914481850),(38,71637046152928840081957045),(39,8120926263),(40,8120664120),(41,3121473),(45,13691617436),(49,14942214005766452543494),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,1058450378587496602),(61,1044962122311262411),(62,202317723713581),(63,16107577515),(64,2292105426830165765949484571869188),(71,8191340775257029558458),(72,126033542186047456325828627),(75,9002961468658854166680),(76,70730351788228314701947027),(79,2721010816037619318191317734558429406595293336),(83,11363446580123690835993),(88,85772108734610),(89,995415926252937362),(90,98966516727957),(92,2629692),(96,7748447749912076165267),(97,1121499123834806441),(102,999919527692705978),(105,819742003801809042),(106,846779545692602517),(107,72846340749794557503545480),(108,963870386419851410),(110,34088887451696),(112,1630363545429139498),(120,8560329705973794521246),(124,4828646271991684370489627065632068869174640644),(125,15121510078609214046209153087049875460),(127,8523395679382683369625),(128,7018411948854286449054533474811925),(129,3568263526443546791099684667418792828747341842),(130,323987199351478557092432730685778884321426),(135,4827787959671130974814731400339619),(139,1441185969377509405),(140,207262103044125),(142,130869614444426742494085140),(143,39216992816385878426639369114698105019),(148,571996610686834115616328450210),(155,130869688240410236721250326),(156,10805797016),(167,11806195463340117188633),(169,193132549993065123368197554182),(171,71032915225967507220488350),(172,11476992165),(183,584378731015118026148848926885),(195,10773132750418941878306),(196,628946084140271246017618886854),(198,17047290008),(199,72544330885527008173482188),(200,1603410123626987556),(201,94569275629730),(202,98967322140834),(203,7010605020107404255394),(204,103915929796773),(208,1612347497383387183),(209,10846928735012546469922),(210,10847144907794660253730),(211,8523395679382683271314),(217,9408911456362869244086),(218,571990564803267372365408092316),(221,819750800968704162),(222,1035923583082487970),(227,1333096278779002897),(230,1040453574143393999),(231,8338770589565932830883),(235,39715392435377576973860875248856277128),(240,4605253625518431244175993409098500064176816132),(246,8781713157803979694253),(248,75264303258659234206097570),(249,8670969634171383292091),(251,1058459173606678686),(254,940943845834904905365184143458),(257,1342104578082299938),(258,1342130966160039973),(261,1040444774828761246),(262,25501802525),(263,8781708649255677673628),(274,792373507637275007030577659936),(276,111232612894809131904811055),(277,25502113852),(289,202317723713583),(290,1441185969377484841),(293,855785096552456355),(294,9187446935889221238937),(296,8523323606392395554974),(297,131953275027624),(307,1338782651207984607975840436764676),(312,1896048432230342692),(340,8781708649257691111597),(341,3210012724991399206937),(342,9150639029328660070468),(347,819747501359702073),(355,1071985916682657955),(374,66195699237932102935986341),(375,100066833408057),(386,25501851693),(394,12685099188),(395,1663173),(396,1630365194696581194),(412,103915929772188),(418,77078171657471940755906680),(422,3023211),(423,3959873562),(424,30830375736082308503060484),(426,1716000112969580612),(428,1044959921610211464),(432,70730351792736860856647839),(441,13423386818),(442,13691822274),(443,13691846853),(445,13208377722364716834889),(459,963883583378350274),(461,1148538315932819657),(465,9002866894715946901652),(466,2545889393294543290374),(467,970579147049783329211019296774),(468,1080995317913796767),(469,122610244935854),(470,69955795906720327750618816109745946683),(471,1144042955796766823),(482,1486237360290619461),(487,9408830389920308936850),(493,14967038126),(497,8670969634170376511647),(498,1040455772025512107),(499,64684357468948181596430482),(501,136904835875026),(503,986399931912011934),(505,8855504628902889234586),(510,202317723590735),(512,175925887434769),(514,8707849605472270762180),(518,8117553783566612283539),(525,1513254010252525640),(529,72543740459097964609487020),(530,17047404696),(533,1769960285570908164),(534,1769969080590188548),(536,15121652085187000624538223610226065412),(543,119861130453155),(547,117659958976566),(548,15385025943226355720242),(549,15385025941027131113508),(557,122609707712663),(563,999917328065290387),(575,190221619118106),(592,23891599433),(607,579387977797812130688010534940),(609,9408897943914652590243),(614,1076480721626194084),(625,1612349146651091011),(626,8539867496350649926114057868328964),(627,117659019452456),(633,7896062248093947863195),(641,70730056464659653896028246),(643,1148544913002389558),(661,990912327766728851),(664,62129789435949),(673,72544330885518759822844067),(674,8191322758108666937490),(681,1022656044101540738214270124036),(682,1603410122285318212),(683,16108069098),(684,8781708649255744790698),(694,8892402629444485013660),(697,9372026984762365960366),(712,70730351788228314702299290),(723,855786745148760218),(724,67103463590368790980288686),(729,17047289925),(751,25233924151),(757,14351864145614343290884),(758,25300885577),(759,14499438098204019703812),(760,8892402627248079429833),(761,14647012050793696116740),(762,990912328102273171),(763,14942159955973048942596),(764,14610163604140780027908),(766,1148521271623278762),(767,28253634596),(768,19932323896),(769,3514697),(770,3547457),(771,227055728476210),(772,14315015698961427202052),(773,14499483139698522718212),(774,14794640053176776130566),(775,14942204997467551956996),(776,9187550532427431878822),(777,14351918195407746891782),(778,16108069021),(779,14610172612439680614406),(780,127242468005662085500534803),(781,1121530461124108441),(782,3113019),(783,231453774987314),(784,136904768413877),(785,3383643),(786,3449113),(788,23891353636),(789,3416379),(790,229254751731762),(791,8486488679885015285813),(793,10403119253),(795,53881573171250),(796,3186983),(798,3252519),(800,3350823),(802,3449129),(803,71939646596776409353797790),(804,3547433),(805,3186987),(807,62129789378601),(810,2711851),(812,3416373),(813,3449141),(814,569483248557709473859642834972),(815,3547445),(816,4464391319804625338390),(818,3449143),(821,3383611),(822,927843789497942074),(823,873790697559441448),(824,14832853164),(825,206716306628649),(829,9003065076740997529762),(830,8781690634857503539346),(831,968378385838825625),(832,3088681),(833,3187019),(834,12212041833064035303428),(835,999917327796682898),(840,1711412393856794628),(841,3449173),(842,3449175),(844,900826588974825544),(849,3449189),(850,3481957),(855,3449191),(856,3481959),(857,1071983718196240547),(858,3416427),(860,3481963),(862,139650997174418),(864,53881573171255),(867,3481969),(868,103366643802266),(870,1612349146650828835),(871,1116999371088609400),(873,963876983758012502),(874,72846340961481333518287016),(875,195719982325801),(878,126455917600820),(879,1441214007125401641),(882,1121530463137636536),(883,23891632196),(885,3088444),(886,7010587002960048496790),(890,8855509141299683492042),(891,120410953146521),(892,810731503931039768),(893,131954214576300),(894,9002929945110730014868),(896,8670969634170376544442),(897,594281344155407496812338331784),(900,1148547112294277310),(902,270246767524986900),(904,136351522422845),(908,968378385838825619),(909,66527030583337),(910,1004420926081917090),(912,1071984270166769859),(913,140203705950367),(915,8670956115124821655739),(917,8855491124149307170868),(921,134156190892195),(923,117658147291287),(925,13209012797537443446854),(926,8670969634170040967327),(928,614076899398386931573699428514),(930,139653680955460),(931,1148547112294113455),(933,195719647174733),(934,414364154758340628),(935,604184865355323427726319714440),(937,8117553787416043864223),(939,1396163717200535577),(941,1071983718196175011),(943,1148548761762848943),(946,927840490963058740),(948,8892371093252916822070),(952,3112989),(955,594282251440230172470602621087),(958,11363464596172743024660),(960,25233924137),(961,92369178271801),(963,100065759666233),(965,13423018105),(973,98967321780281),(974,72544183072858346055647286),(979,9150666053125447942256),(1001,109963646017594),(1011,131954818097264),(1016,1396148323769294870),(1020,126458467762269),(1029,1117005968963780728),(1035,100067638714425),(1036,999919526551707795),(1037,968389381894627481),(1038,8560329705973257412771),(1039,999919527893114955),(1040,999919526887252140),(1041,16711991398),(1042,1441184320042999840),(1043,14462598659850004201478),(1044,1582191371073917402547305542893572),(1045,1076484567500882083),(1046,68312389428000567644946627),(1047,1040453574143393993),(1048,3113013),(1049,16711630906),(1050,12433456811741953523718),(1051,3383607),(1052,32439351549972),(1053,1396149973036736550),(1054,9187302806956243468435),(1055,1612350796187099174),(1056,274854729019061305799199555590),(1057,1040455772024987687),(1058,1062978720179380399),(1059,134156191064274),(1060,9408825884121323061434),(1061,1103503968926556361),(1062,53882177265714),(1063,113812272791734),(1064,66527634686008),(1065,999920078253678739),(1066,2916357),(1067,207274989404228),(1069,131404995747998),(1070,495454789460000810),(1071,199018987479114),(1072,136904365981877),(1074,199018987479082),(1075,1071985917487964323),(1076,14832672962),(1078,23891599396),(1079,8855473100950074122326),(1081,195719982514212),(1082,1148538315932745878),(1083,3088753),(1084,3088743),(1085,31132348864501445294366740),(1087,3416445),(1088,3121529),(1089,1053942376483864633),(1090,3481897),(1091,1058439382061842595),(1092,136902688022697),(1093,991285),(1094,3088705),(1095,544992184458739750),(1096,9408767321931125080118),(1097,3449209),(1098,1040453574143320214),(1099,3416421),(1100,14698602646),(1101,113262516822174),(1102,8781695141208057897161),(1103,1148521271623344282),(1104,8781695141208057634985),(1105,196819494158374),(1106,3394471156330082484244),(1107,9371909859832348475454),(1108,986392784549527699),(1109,23892639749),(1110,66499000689568673231503506),(1111,549711573879893098299791671443),(1112,136904768397465),(1113,3440693),(1114,8781708652557031366857),(1115,1040432681274597526),(1116,8781695141208057569449),(1117,999917328669417622),(1118,118211393167510),(1119,7932928714643200041113),(1120,70124486727690471777525896),(1121,1085495069048692899),(1122,1040456323392266441),(1123,9187383865151929393302),(1124,70126220762173494508462216),(1125,6577422404),(1126,1387141674136125465),(1127,25502122037),(1128,23891558477),(1129,23891632205),(1130,8781690628810659405990),(1131,11437247068867953836054),(1132,127008492937411),(1133,1612420065151172646),(1134,9187577530382810521764),(1135,66528037683241),(1138,62129789698128),(1139,23891632164),(1140,66527030607908),(1141,1044962120432017571),(1142,195719982391341),(1144,441403346520563765),(1145,202317723713577),(1146,604183051523700996383073190044),(1147,3375163),(1148,1148548761762652315),(1149,10920981429183024775176),(1152,195719982391337),(1153,1387141674270367780),(1154,1612350796187099206),(1155,66526627987512),(1156,8120926264),(1157,3113149),(1158,202317723467817),(1159,206722548793465),(1160,70730351788226115544768659),(1162,8781695141208057520291),(1163,119988322814695694584037380),(1164,202317723467821),(1165,128656686538949),(1166,15705358435),(1167,62129319673903),(1168,11437247068867953836070),(1169,1396148323836420134),(1170,93700901641122298884218921),(1171,126039372185925046346989642),(1172,8634067138823434231967),(1173,1040435979809480854),(1174,1040435979876753577),(1175,62129789599804),(1176,62129789435952),(1177,233653805047855),(1178,905332385880088645),(1179,6789163017631221293095),(1180,1148548761561784510),(1181,999917328870744259),(1182,968387181864665239),(1183,8744680039376146169992),(1185,8560226109437798326425),(1186,792354167407191767778211627062),(1187,855787295844130979),(1188,999917328870596761),(1190,927846539149631651),(1191,15533275520426828382258),(1192,136901614280841),(1193,109963377582134),(1194,1062978720179642575),(1195,8781690634858913194150),(1196,112712626897052),(1197,1035926878462722105),(1198,1085496718316462281),(1199,128657827389637),(1200,195717633581097),(1201,136904701288617),(1202,1148552610925994159),(1203,7708093142835769588218806753779762),(1204,136355146301539),(1205,1040449725517078678),(1206,8523364151435908800665),(1207,139650460467263),(1208,17047404627),(1209,8781708649256550088871),(1210,130304812941468),(1211,112162871140533),(1212,1414164371814653994),(1213,927837192025522216),(1215,8781690634857772146863),(1216,131955757621360),(1217,9408681751889541669027),(1218,8191340772507713486999),(1219,9187550532427432255689),(1221,3121463),(1222,9408897943914652590239),(1223,1121530463808970936),(1225,1878059875398467634),(1227,1333096279584350225),(1228,23891632201),(1229,202317723713553),(1230,481930243662561321),(1231,231454378967090),(1232,1062978718233223331),(1233,195720250826793),(1234,231454378729513),(1235,11806425148020893351983),(1236,1558297154291458074),(1237,8892389116999288766630),(1238,107212853936277),(1239,100065961246871),(1240,68311909709049317496742046),(1241,1121500773102297254),(1242,3113029),(1243,25504284770),(1244,229253677752355),(1245,25501802541),(1246,231452701007907),(1247,70126184003807081819349128),(1248,1896069324696117301),(1249,1148521271623344298),(1250,1441182670305599513),(1251,3023205),(1255,544997684701429816),(1256,15235383493),(1257,104466155413658),(1258,139649251450917),(1259,25569280068),(1260,2924597),(1261,1715931938080702534),(1262,860289795624386715),(1263,209463542431794),(1264,170849024859902946555495235588),(1265,1121530461124231337),(1266,616566079173800140566827647142),(1267,70125113957525223174881433),(1268,70729171052472615656767642),(1269,136905574121529),(1270,3113051),(1272,1751954682080706564),(1273,1035952723227951303),(1274,70126220951329077441519782),(1275,9002839869818506772631),(1276,8670969634171383144620),(1277,8486502193434623279290),(1278,202324166713457),(1279,434217),(1280,3113037),(1281,1711563576638349353),(1282,30789882757140),(1283,3691421716),(1285,1121530463137497257),(1286,1396163716932083743),(1288,1387141674270367769),(1291,8191345281054136459435),(1292,23891075107),(1293,9187415407943923081352),(1294,8781713157805590405283),(1295,14362288145),(1296,62126366842921),(1297,75263712800702246753312936),(1298,842274297670394025),(1299,1058466321707524255),(1300,968374537346662553),(1301,1148520721666203814),(1302,8781690634858308944030),(1303,963883581633183865),(1304,1044948926493917320),(1305,70124745022643199228035208),(1306,1044945627757691016),(1308,855785096552505513),(1310,23891599428),(1311,113261375897751),(1312,102265051635863),(1313,67103463608383188885553298),(1314,860289795624386711),(1315,53882244448306),(1318,873798943896707223),(1319,208919693000756),(1320,3416123),(1321,16712114228),(1322,10994736877532027912235),(1323,9187383865151929393300),(1324,109963243364404),(1326,117659824758836),(1327,98966248038452),(1328,74961296959429793220690089),(1329,3088443),(1330,1441214007326736429),(1331,8120655928),(1333,8080592741425252499626),(1334,1148544913472209071),(1335,7896107292886314451095),(1336,968378385771577491),(1337,67405510600343111440179366),(1338,62129789427753),(1340,1148539963388158127),(1342,9187518994583979081924),(1343,1067454278904684692),(1344,8120655927),(1345,9408956492909435535480),(1346,968378385771602073),(1347,8781695141206715383966),(1348,9408884439712907468966),(1350,9408879925118163730598),(1351,60480320667690),(1353,27985150011),(1354,1148544913472151727),(1355,8080606256072827879579),(1356,1121530461124223145),(1359,7933005280234777591958),(1360,1040432681274646678),(1361,71939794188730202393526444),(1362,72846488553457668425375913),(1363,1148548761762881719),(1364,1148549312122437783),(1365,1148544910922014895),(1367,1022418282630906004),(1368,127008827957394),(1369,855784546662473897),(1371,963883581633183830),(1372,77077544364569200577241246),(1373,1148547113099706558),(1374,13208364209366475874383),(1375,1040435979809628329),(1376,1541591888941272553707278082113540),(1377,1085498917339250839),(1378,1076489519061254295),(1380,139651802579102),(1381,9408915964910835785879),(1383,1040449724778561682),(1384,9408663729243554046105),(1386,8670956106328527184019),(1387,9408879922918737649830),(1390,1004413231111372936),(1391,544996034964029478),(1392,102815747006615),(1393,631414105167812169922371592328),(1394,175926021652497),(1397,900818889641484340),(1398,1117010368755302452),(1399,1058466873409683663),(1400,134155922456739),(1404,1612349146919657510),(1405,8707921669113622519971),(1409,206725233049721),(1410,14362935417),(1412,136351656124469),(1414,102264782921786),(1415,8191322758108666937497),(1417,1071985918628880557),(1418,107598198213687355337998342),(1419,8633995072433504403602),(1420,206720401080441),(1421,136349643374679),(1422,16644751512),(1423,13758865594),(1424,128656283213930),(1425,120410684645538),(1427,120410684907682),(1428,9150418326008145838104),(1429,13208377722364716572713),(1432,17047404744),(1433,628946084140266739667870007454),(1435,968389381894348947),(1436,17047289977),(1437,128657222738026),(1442,74962256064002689373945963),(1443,14362542201),(1445,968380583385440407),(1448,140202431144134),(1450,118431225203044805401133884715480045895684),(1451,8191349784655307579546),(1452,9408879933363896836265),(1454,986402131472122012),(1455,106663500767381),(1456,589329282504779927391449628818),(1457,1116992771199557683),(1458,1080963973643755579),(1459,74962256289192570508345464),(1461,855784546259722390),(1464,71032730758513574441935006),(1466,25503449274),(1467,106663500800151),(1468,120960977658058),(1469,71637046152936537535758494),(1470,102266661478458),(1471,12483723325),(1472,117659019452473),(1473,206722548695161),(1474,117660227412026),(1479,1715933587616620582),(1480,126458199482470),(1483,8781690634857772048547),(1487,1058450378587398298),(1488,628946084140266739667064602770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475983,get4 s2475983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x846006800b0a89 0x29f210ac3911059 0xd6c019421b8716 0x1224245810b01e2) (w 0xc40198518846b 0x8e611e85948063 0x3c444d885b0a2d 0x10ec21e8030847f)) (q (w 0x10ec21e8ba084ff 0xbc65ab89108543 0xd7e207840b0d65 0xdbe1e9858310cd) (w 0xa5e28d82970b95 0x214a1b8c05712b1 0x289a178c10d05e2 0x25d4393437f8656))) (q (q (w 0xdfe1bf823f023e 0x1f4441d898b119d 0x1eaa1c0ca530336 0x231c00cc8130032) (w 0x294c1c08519072e 0x124c05a85bb05f6 0xc740a2813d15aa 0x289c0328753115e)) (q (w 0x1541bf806b07c6 0x9fc0f9886113f2 0x161437a40b58006 0x206401883d5001a) (w 0x226405a437f847e 0x7cc1bf8a27028a 0xfac05ac00304fe 0x24c417d8a2283e7)))) (q (q (q (w 0x2c8c32782490eca 0x10ec21e80650cde 0x1b4c234869886ff 0x7cc21d843d086a) (w 0x2d600180b50a4a 0x1cf408f821904a1 0x5dc0d58018823f 0x42c17b82fb042e)) (q (w 0x294c08f831d047e 0x7ec00189f915e2 0x1cf40ab411f816a 0x1ddc05980e882af) (w 0xc010803d114e 0x8609e8145063a 0x1efa01ec8c7114d 0x8401e80198032))) (q (q (w 0x51418e8013001e 0xf6001823f027a 0xf40268afb12ed 0xcac08582f705f6) (w 0x7ec08f8435047e 0xf600180b502ae 0x5dc026831102dd 0xbdc2a1850d0042)) (q (w 0x7ec009800f0216 0x14942938157129a 0x2d401e83eb086a 0x16145b040218006) (w 0x10d41cb80210016 0x4c01e852507d6 0x8600180b5001e 0x9543f2899d0f3d))))) (q (q (q (q (w 0x140c213879d08d2 0x16cc2aa403d9026 0xbec2e886ef0d46 0x6bc2ab8195043a) (w 0x1360f58861045a 0x75c0ea82dd0075 0xb54537403b8462 0xec01e82a30536)) (q (w 0x218419c85bb14a6 0xbcc00185170abe 0x19c40f5849f04fe 0x1ac11f804d0006) (w 0xe1c24986710b52 0x2b3c019823506b6 0xc13f818905e2 0xc15083eb0042))) (q (q (w 0x42c0da403d8042 0xf642448491093e 0x8fc179801306e2 0x42c00581f510c2) (w 0x642026c0130b22 0x1bbc35180b391ce 0xc1f5804c816b 0x75a026c03d0042)) (q (w 0x8c4415823903a2 0x3a60d586110b2a 0x1654087831d0031 0x3a40cc825100d6) (w 0x246c1dc40e985f6 0x127420f8251115a 0x25dc189827912a2 0xe5c2e5800f01d2)))) (q (q (q (w 0xf400980210312 0x1342db8003086a 0x47e11c82f281d3 0x55e0b5816d0a2e) (w 0x165417b81710a2d 0x55c128806b0216 0xf4010800301d2 0x5e405a85ce81d3)) (q (w 0xc07485250042 0x127449440b585f6 0x41418e801912ee 0x2d4128806b0b2a) (w 0x84293800f05f6 0xc0748525072e 0x13421a803d0026 0x5b408f851c8033))) (q (q (w 0x2e5c17b40b582d6 0x944035810b0b2a 0x14941cb8019016a 0x4c010800301d2) (w 0x179c0268435007a 0x2c9c33884888033 0xdbc1e985830552 0xf601b84248043)) (q (w 0x13640988f30f55 0xf61bb803d076d 0x102401e83550b99 0xe441b1851506ca) (w 0x12740868069034e 0x1ec24484910926 0x6459388610042 0x60c3cf403d8006)))))) (q (q (q (q (q (w 0x1a8c2aa80b306d6 0x124c059c5cd0dde 0x14942938a5310a6 0x8545d085bb0006) (w 0x8401e8557000e 0xc00c8b2710c2 0x2cc420e821a800f 0x4c03d848910d2)) (q (w 0xc00c81cd000e 0x1c0018af10b8a 0x135407380388043 0xe2c20e85cb146a) (w 0xcec17c84831662 0x8c0d581b702e2 0xc00c806f00da 0x10d42db80070026))) (q (q (w 0x10d459840078042 0xc01080070a4a 0x2cc3df40078bce 0x149c2928509107a) (w 0x124c207840b052e 0x206442984910676 0x1b40378069021a 0x13b427585b90b6a)) (q (w 0x66001800709d2 0x16e400c82f10d79 0x1c27484ed09d6 0x6625580078006) (w 0xe1c11b81970075 0x184411b88a90066 0x8fc0788861035e 0xc25780191666)))) (q (q (q (w 0x8dc28b4021800e 0x26643f5403b8466 0x1bbc351880f007b 0x8c411685168167) (w 0x16c26583f4816b 0xbec247821d020e 0x2cc2e685cf0926 0x840ca8557000e)) (q (w 0xd4c1c3835b016a 0x2ccc01d88a90066 0x12bc11f80f110c2 0x860018019000e) (w 0x12bc1d580090061 0x22a41ea80328063 0x842c281f90aa2 0x12bc078823f0062))) (q (q (w 0x860018019000e 0x173a018c9e905f1 0x2cc418403b8166 0x218405ac7bf0167) (w 0x39e00180210a4a 0x25ec00a855f0c9d 0xeac0048765145a 0xfcc36440e9895e)) (q (w 0x16140fc8551090e 0x39c0748105908a 0x149c4308019000e 0x55a010c0030042) (w 0x9440fa810505da 0x43a073c23f0016 0x42c0a48b9f0b2a 0x2ca073c0e700d6))))) (q (q (q (q (w 0x1494529800b020a 0x21840108af101ce 0x2ce00180070032 0x42c0a48b9f0169) (w 0x8407385250166 0x64003800310c2 0xdfc0f8833a8043 0x54293855f01d2)) (q (w 0x9fc5d0867d00ca 0x6400380031646 0x56010843d0876 0x8f429283970eb5) (w 0x2c0fa82f9047e 0x5c42ca89e48167 0x1ac0a482f9173e 0x10d424280150166))) (q (q (w 0x1c00180210876 0x105428a40158032 0x179c00a40198822 0x86461800a802b) (w 0xb2059c06b0061 0x2d61db83b10a56 0xf641dc895106e1 0x4342fa86c912be)) (q (w 0x2d42878033150e 0x13a427684eb0b96 0x16d426584c90956 0x2d60018007002a) (w 0x15cc11b88a900cd 0x19c11988a881cf 0x39e0738a870a36 0x39c44d82390a35)))) (q (q (q (w 0x12a425580b5072e 0x13a427684eb000e 0x1af205ac003002a 0xea073c4ed09d6) (w 0xc00a84e905f6 0x39c08680090d92 0xc05a8525002a 0xee2f380070956)) (q (w 0x118c2e580e50071 0x16e42da838d06b2 0x42c0a480b2816b 0x5427684e90076) (w 0x2662003c003000e 0x178c0034015938e 0x162c1c885148077 0x39e1978a6c8167))) (q (q (w 0x24b2074c2db0dc9 0x4160d882d313ea 0x22e2087c583031d 0x1ec248411f8b0a) (w 0x226c51941578032 0x1d320b7c84f066e 0xccc3814189860e 0x1cdc1514191866a)) (q (w 0xfbc1af8b16832b 0x162c0d941979486 0x164402b8a408333 0x1ef20d3c98507b2) (w 0x13b41e741b38306 0x13ac05941b580f6 0x122442981b48167 0x7360d38460836b))))))) (q (q (q (q (q (q (w 0xe540cc8467032d 0x1bb20cbc4bd00de 0x8642d541998666 0x1ea20e8c24f03ba) (w 0x1f3c49287571652 0x7ae1d488f883af 0x29920f8c2cd0539 0x1f22029c30500a6)) (q (w 0x202a0f9c7d7069e 0x135c2dd4215931a 0xcc408589d2842f 0x8b650b85fc8437) (w 0x8c6205835b0b21 0x8d658488170f79 0x201c26c89db0b99 0x93e01b89be8473))) (q (q (w 0x9463b189970ec1 0x35e168803701ad 0x270a13cc33316d5 0x8c4248429783fe) (w 0xaa60d88a888543 0x8fa0ebc1d70fb9 0x1ac0378abb09d2 0xbb60a285e0847f)) (q (w 0x5e1b4801711cd 0xbc62748527023d 0xa6e14d83e70545 0xa6c151843d0131) (w 0x69c13c80668133 0xc044b341a780de 0xc4e43f862b060b 0x117a182c25d0609)))) (q (q (q (w 0x69e52181a706b6 0x8c6248823108bd 0x8a19cc36b0fd1 0x2b5a1aac4ed0356) (w 0x31c0f8435f8362 0x23cc1a6886483e3 0x1f2a1a6c56503c6 0x41c5ae43639502)) (q (w 0x42c19882f486df 0xdde19a81f086e3 0xcb4384873d1121 0xcd4516437f8516) (w 0xe0655d858109d2 0x8421c3c1710375 0xa8443a42118012 0x51621a81450282))) (q (q (w 0x117a1c7c28b0a0d 0xe4621a8aa70826 0xe540cb83c91091 0xe5a0cbc06d086a) (w 0x2dec087435b86b6 0xe0419a83d312aa 0x1f12087c4e91576 0xe6623587d51502)) (q (w 0x97430e84db13bd 0x1fd43e787dd084e 0x16343af8399101a 0x8b21d4c4ad01ce) (w 0x17342e7849305f6 0xeae43f822d895a 0x1f141dfc5df0db6 0x17821e4c39908d6))))) (q (q (q (q (w 0x13321e5c32f095a 0x208424480670316 0xeec4bb8311093a 0x95429d87a90f7a) (w 0x1abc4a786b91656 0x8b453c86ef0de2 0x12b419788190796 0x20442b084e10f9e)) (q (w 0xf24403880d0bca 0x1b043ee43118752 0x201c21384e10622 0xf2440687f50f9e) (w 0x140c3f943118752 0x2d1440643c988d6 0xa6c27983c90797 0x1794035881905f2))) (q (q (w 0x8ec11b855f0666 0xa6e25683110ebe 0xccc035806f0131 0x266256875f0476) (w 0x21fc30e8b7d0b9d 0x1ef21e4c90f0db6 0xa6c04c83c90c5e 0x1f2204cc3a90622)) (q (w 0xa6e25680e7077e 0xa6c48283ab0d59 0xa6e04c8b5106f2 0xc4628088790bbd) (w 0xa6c40287cd09c2 0x2d441bc89390abe 0x12b40738099065e 0x2474188429b8bca)))) (q (q (q (w 0xde414d87cb1006 0x39c49c855f16a2 0xa6e04c84ad065e 0x12b43ed83050f99) (w 0x12b446c81cc860b 0x2d420e6c43500de 0x12b40f980f30542 0x124c5bc41f3886a)) (q (w 0x21fc49385cd0776 0x24141bc8b508623 0x7cc27083110d5a 0x21fc315830483e7) (w 0x2262182c7db16ca 0x198c46b8311816e 0x1f3412e82b3060a 0x1f62182c4350fb6))) (q (q (w 0x73418281f306c6 0x73604c85e50536 0x8ec51582a500a1 0x1d7c11b89c305f6) (w 0x29c40d381cd095a 0x734199875f0476 0x26421a806b095a 0x10d42568230834f)) (q (w 0x2d441bc8238839b 0x14ec1dd8b790926 0x1bc42af84e10d72 0x39c1168939100e) (w 0x69c40684ad065e 0xeec52140e78132 0x8ec4038a710632 0x1ae4199875f14da)))))) (q (q (q (q (q (w 0x18741a786f10f9e 0x73407980e70fba 0x10d40d3880d1022 0x1ac25685e50132) (w 0x173440f83188133 0x39e256887f0d6a 0x122a0d3c39516a1 0x7ce338848906de)) (q (w 0x8b62e782fb06e1 0x5541b0821b0ce1 0x2642568a2f168e 0x8c6348890c8437) (w 0xacc428844d1211 0x2a9c59d846b0f8a 0x8e610d84ad0b16 0x124c17d8947079d))) (q (q (w 0x12b440c85cd0b9e 0x170c44086908537 0x2e3c14d4361939e 0x1f141968a2b0336) (w 0x11c41b082a50566 0x1c4c3f7886f0fe6 0x86c1fb85e508d6 0x64210dcb3b0472)) (q (w 0x2afc1af80370a52 0xb0c3d987c50f42 0x170c15282bd0566 0x11c43f084750f1a) (w 0x9044f341918bca 0x23cc2ce84e70336 0x1fbc43782cd107e 0x64402583990792)))) (q (q (q (w 0x11d4238878d0fc2 0x1bc435788930d8e 0x1fcc18085cf0dde 0x1794256846b0faa) (w 0x1f8a0c8cb3b0436 0x1bbc3578471120a 0xe245bc84930b9a 0x86e5a883790816)) (q (w 0x1f9a11cc4ad0721 0xe240d385e50436 0x734085821116a2 0x6442568099086a) (w 0x84409f88988437 0x73421a84ad032e 0x12b41cd89fa832f 0x65c120c1eb0422))) (q (q (w 0x73421a85e5095a 0x65e0c880990436 0xe242e185ed0fc9 0x8e44018b511106) (w 0x12b40858211034e 0x2c8210dc1cd086a 0x90421a84ad105e 0x10d40e681970436)) (q (w 0x26425685e50322 0x65e25681fc8323 0xc4a0f9c4ad03e5 0x26643f441fd895a) (w 0x23cc3d485290437 0x1bc436386ef0d46 0x21940ef82f88473 0xcc408585e10abe))))) (q (q (q (q (w 0x8b437886b9095a 0x64404c880b101a 0x1f3c12e899e845b 0x187437787f5084e) (w 0x2332120c191101a 0x2afc3cb87bd04ae 0xa6e19a81b115a2 0x157c14d88f30f51)) (q (w 0x202c2568241068a 0x1bbc32d83010132 0x1f7430e86f10d8e 0x6442f28811045a) (w 0x164c27083ac8483 0x18743778241100e 0x1fd4213822d0fba 0x20342f28099095a))) (q (q (w 0x24ac3e7422d8322 0x21d43ee8acf069e 0x7ac09f81090216 0x8b40e6814501e6) (w 0x64440584ad0bca 0x11a43f441098132 0x7363fa8529028b 0x8a45aa422d8322)) (q (w 0x126c24c82450526 0x291c33b86c50cc6 0xabc213861f0c5a 0x91620c890c8483) (w 0x1d5439284db0481 0x179440883f70ef6 0x162c2f0831d101a 0x1f3c3d484ad0212)))) (q (q (q (w 0x1b0c2d242418322 0x1b9c1ce88970d22 0x17e42f983690a6e 0x173c50087710612) (w 0xfdc3bd87550e4a 0x1ea41248109101a 0xa6e0c885e51022 0x5e46980170dcd)) (q (w 0x1bcc3518605022e 0x98412f829b0dde 0x1ea415782490482 0x20343bd8755045a) (w 0xc743fa85e51022 0x12b4084858b0bc2 0x86a08bc1910f9e 0x274437783b10d46))) (q (q (w 0x133c15081570b9a 0x6d408680590926 0x203459386cf03e6 0x162c2f0884f0322) (w 0x55e08480b3095a 0x101453589770439 0x9543de855706e6 0x101c0b581710482)) (q (w 0x191c28b807b04a6 0x55c27683550a2a 0x213c3e781170166 0x1fd42f2806d0132) (w 0x4242c585e10322 0xd7c10d40b3895a 0x4bc08a8152822f 0x106c0a68834822b)))))))) (q (q (q (q (q (q (q (w 0x4be4cc801711a6 0xba417381e30229 0x24341a6812e822b 0x1bc436386ef0d46) (w 0xb0408a82650c3a 0x1ea41248343068e 0x1a8c3358605022e 0x187437786e90de6)) (q (w 0x2cc19687dd0602 0x12b42c585e1063a 0x4241fb877b0eaa 0x64440685e51022) (w 0x56c32582028167 0xc2459385a10c12 0x173c30e81970d22 0x126c24c837b01c2))) (q (q (w 0x1ab436186b70dde 0xfdc4c9861f148e 0x4562b084e1084e 0x1b1407082030b39) (w 0x241435686af0d6a 0x192c2f5837d0ac2 0x28043b883090c12 0x97c13087550b9e)) (q (w 0x2cc403811504ba 0x4242f288110fea 0x644392877b101a 0x138c34283c4822f) (w 0x1ae418c812f947a 0x1bbc37886a30d5e 0xfdc3aa8479022e 0x45412f82610ac2)))) (q (q (q (w 0x20443fa80b3100e 0x1dec40681090bca 0xf3a08bc1910e4a 0x1f74165840d1306) (w 0x173430e87bd0926 0x42403680991062 0x19540f340998322 0x28f4499807d078a)) (q (w 0xfdc23c82e30d8e 0x5a437783190d46 0x26437886b901c2 0x4542b081170f9e) (w 0x20443fa80b3100e 0x1dec40681090bca 0x4ba0a9c1910e4a 0x5a40a987dd04ca))) (q (q (w 0x1abc35c831901c2 0x26437786f10d46 0x15841fb875508f2 0x1fd40598807022a) (w 0x203408485e51022 0x45c3e787250ef6 0x77c07040998322 0x1f7417d86b51386)) (q (w 0x23cc53a89310d86 0x1f3c04c87a90492 0x2cc4038561022e 0x64440685e51022) (w 0x39c35689048133 0x2d440d38379100e 0x20342f288110212 0x26604c84350322))))) (q (q (q (q (w 0x240198875145d 0x130c4c6800d147e 0x2a043ea40b38e8e 0x111c04c80b308d6) (w 0x10d441787d281cf 0x254c0598a81095a 0x12b40738435105e 0xc144c040e78132)) (q (w 0x59404581028213 0x235c08c82e705d2 0xc0418f80531242 0x20dc36d862b170a) (w 0x170c37186050db2 0x9745c2408b8566 0x22e29c84470116 0x162433680c91619))) (q (q (w 0x2dc149831d1272 0x236c49c41158566 0x45e2d7831d051a 0x29940ce8ac110d9) (w 0x28043b88117052a 0x181408a825504be 0x225c43f86b1106e 0x1b6c37086d90dc6)) (q (w 0x1c2c3b587d70b86 0x22c44c80b70566 0x198a08ac0b308f2 0x97418f88d703fa) (w 0x2dc21a82b3022a 0x11e4059808b1132 0x3140c5802c822b 0x205c3c381db03aa)))) (q (q (q (w 0x124c549402d854a 0x4fc58c848b0db6 0x45e21a84ad0192 0x1b6c4a2802d0b85) (w 0x226c1178a510cea 0x28fc2c48939063a 0x4543e08301022e 0x10d444c898507aa)) (q (w 0x12b402584790116 0x39c08485e50166 0xb62f280990166 0x22e256874706fd) (w 0x2ce55d83330701 0x1e32073c5890ebd 0x11ac55b87b306ee 0x39c53382bd058a))) (q (q (w 0xb40458b85095a 0x344108408b8132 0x12b407384351132 0x264016808b0213) (w 0x12445898a96805b 0x12b44338b2713f2 0xcda045c3d30b0e 0x1b42568709021e)) (q (w 0x2e1208ac06f0116 0x45e04c802d0116 0x2c1408cc41d1285 0x3345c18b4706ea) (w 0x12b402587090e02 0x45408b8a630116 0x45604c802d0bca 0x23e2568435011d)))))) (q (q (q (q (q (w 0xb41e9808b022a 0x1d1c10a402d8132 0x17da08ac02d0132 0x8142298651010e) (w 0xb9c0b185ad09ba 0x19ac24984fd09ee 0x1ba424586a30d26 0x173c21a80f30dde)) (q (w 0x14a419c8397069e 0x14e4274823f16b2 0x87c18087550e4a 0x1ea425685e10e02) (w 0x162452886750dbe 0x204404c825d063e 0xb408a87dd0bca 0x45e01b8144810f))) (q (q (w 0x1ef43cb81d702de 0x1f743fa862f0eae 0xdc4fd412f8f9e 0xa94158816f0f2e) (w 0x4bc44c80b711ae 0x1b7c3d480870096 0x178452886630cea 0x264256806b0b12)) (q (w 0x1f3c12e85e51022 0x12e01681150fba 0x1ef2043c02d0399 0x20ec13f867d0182) (w 0x21c28b819b0356 0x202c3fa87570f2e 0x2aec4ee870109d2 0x1ea4331804b095a)))) (q (q (q (w 0x160452886750dbe 0x20443e78099063e 0xb408a87dd0bca 0x12b455d8a451132) (w 0x21e02581150132 0x1dec3aa8725004d 0x20442af8531100e 0x2b8a013c12d0602)) (q (w 0x75c3cb87f5022e 0x294409e86630eae 0x18bc3de80270bc2 0x202c3ee87cf0fea) (w 0x21c5b384ad0096 0x9e2f2802d022a 0x235c043c2b10f2d 0x7f405b80c90cc6))) (q (q (w 0x202c01384351132 0x1f3c18f825d0096 0x9e01681150fba 0x18bc3de81f11639) (w 0x39c08485db1016 0x12b401383450166 0x9e01681150132 0x1b419b85e5021d)) (q (w 0x161c256806f0bc2 0x12e04c80270116 0x804175865114a9 0x99433880f30bee) (w 0x584577849106d2 0x21b42dc84f70c3e 0x201c0c784d9123e 0x1ba4351866b0096))))) (q (q (q (q (w 0xc0430e84270dde 0x179404788110fea 0x17843ee80cd063a 0x9c2c383d30116) (w 0x14e401687250eaa 0x9e2f184ad0132 0x195c41b83110fe1 0x1c3ef82fd119a)) (q (w 0x1efc3e882550f32 0xc1c24a874c805b 0xb743cc80a91002 0xb643df82d30fa2) (w 0xaac01687f68097 0xb743cc87df05fa 0x25bc16c87bf0fa2 0xb6169804b000e))) (q (q (w 0x52c4cc8a570fd5 0x25e4412817f0206 0x19ac30287991206 0x29405586a30cb6) (w 0x1bcc1a780a10152 0x20c441c86ef0dd2 0x25bc40982a700a6 0x4143e883030bce)) (q (w 0x282c3ef85b514a6 0xb423c8003000e 0xbc41ed80fe800f 0x125423487450fee) (w 0x200416e8a0b0b6e 0x14e21488008097 0x3640c581a903b1 0xe2451a408b805e)))) (q (q (q (w 0x62c460800b0116 0x21a426a408b8026 0x1fb2047c41f0766 0x203204cc429084e) (w 0x2ce4088807107e 0x412060c4c508bd 0x3662da80cd8a4e 0xa7425a84b11135)) (q (w 0x3ce2db8949053e 0x286410381c11581 0x24f207fc86d0b3a 0xf6c230845f0712) (w 0x2a6406185b7084a 0x95c13b87df13aa 0x284446680a90fa2 0x30e32d82bb01b6))) (q (q (w 0x1eac29380070095 0x16cc250880912c2 0x1a8c2398799073a 0x12c23888148097) (w 0x40e24a87448097 0x2664b880270131 0x263a082c03b1001 0x15ac29d41098b7a)) (q (w 0x324561410f8782 0x118a08ac96b0be2 0x45e00c80f1028e 0x3240628021005d) (w 0x31404580328043 0xbe01b82d70192 0x1464417823b0e39 0xd6400983570e42))))))) (q (q (q (q (q (q (w 0x1a1a009c38d146a 0x242358ab707b6 0x26405800b001a 0x2e00485e31591) (w 0x3647289351195 0xce210852d076d 0x2a045c0371435 0x196034806700ca)) (q (w 0xcea033ca0b02b1 0xcd4005406980de 0x131c262800a825f 0x54e31186e8828b) (w 0xccc19a82a90015 0xbe1c2802e82af 0xca0b1c429148d 0x15e42f84033806e))) (q (q (w 0x5a6166867e82cb 0x24320b7c4e91355 0x15ec005418f87be 0x125440041918afa) (w 0x6c4291816e832f 0x6d623587f6834f 0x70621e843b00c9 0x1e2c3cb84730fd1)) (q (w 0x75658e838d039b 0x2c204bc5b7012d 0x86453f8097166e 0x6bc38e40b180aa) (w 0x51c2748ac50a3a 0x2c740ea846308be 0x6600c80f0835f 0x24fa078c2190325)))) (q (q (q (w 0x2c7c2ae41d787e2 0x33c16f80b10502 0x6bc2ab40b18126 0x754231800f0162) (w 0xfb41d840b1963a 0x6bc294855b07e2 0x754058821901e2 0x155a058c00f039a)) (q (w 0x75c4bb41af89d2 0xe416f80f10502 0x2c40d780190a52 0x3c0e6845f028e) (w 0x7542318093019e 0x72455740b1963a 0x28d428d80390396 0x6be29081910032))) (q (q (w 0x2aa43cc84751029 0x27dc0e581d791aa 0x28d401c80190b6a 0x73422f8463028e) (w 0x72e00881d5163a 0x75a0f1c4750f31 0x28d401c81cb0392 0x117c23181470022)) (q (w 0x7260ea8b1d039a 0x64c02c837515b9 0x44049800f0512 0x72e231803908be) (w 0x1b6c43f89b510ad 0x4a6094800a83af 0xf940eb8ac50a95 0x242c0e585b50252))))) (q (q (q (q (w 0x3c2e186db10fe 0x4404981af0162 0x33c15b845f028e 0x14a458e81d508c6) (w 0x24e40a81cd0392 0x1ffc406823913d9 0x157c2c281e31022 0x34c00c897f0a42)) (q (w 0x12cc049800b1562 0x117c0a384a90962 0x73458e81d508c6 0x1bc436388f28127) (w 0x10d4058c7ff13da 0x14a43d488110abe 0xb7c04b41298a42 0x4a428e86b302d6))) (q (q (w 0x10dc03285b90a52 0x6ac01c41298872 0x4a40a3ca350a32 0x10e421b80650b72) (w 0x143417680d28253 0x273c3ca40d3836e 0xdd41d9841908ea 0x2b2c09d82b7011e)) (q (w 0x34c28e855f1552 0x148409484b3112a 0x1940a385290072 0x24c2dc84370872) (w 0x17a40e681d5163a 0x10e403281470a42 0x7540e685b9086e 0x117a047c093163a)))) (q (q (q (w 0x24e2758393022e 0x34e198832f0015 0xbdc17981410675 0x3fe47680fe822f) (w 0x192038c32900e1 0xa12094c439086e 0x154206ac15901aa 0x118423285b90816)) (q (w 0x26bc00584c50b0e 0xbcc17b81170282 0xcec2628460822f 0x524230414180da) (w 0x25417a81410016 0x16ec277806516be 0x5640fd82890252 0x2562de82cf022e))) (q (q (w 0x16f404a80d50505 0x35631986c8812b 0x27c02c83d703d9 0x118c0c980f109de) (w 0x27e03787330b76 0x152c2a883e907ad 0x3c62dc8437086a 0x3541448285013e)) (q (w 0xbcc194823d135e 0x16f403781f90d92 0x160c4ab4095812a 0x35602587ea813f) (w 0x45e2f783670c15 0x2432034c06d00d1 0x166402687ab07fe 0x159c55e859a8283)))))) (q (q (q (q (q (w 0x15d42bb800a828f 0x12dc25c800a82b3 0x2bc166828482d7 0x64e2ff86c4815f) (w 0x2a0d7ca5311b9 0x21320dbc5870b12 0x54c23e41c989b2 0x1a603480f082a7)) (q (w 0x1fac078c04b1165 0x7562f187bf0397 0x75e06484b508c9 0x1a0f6c5e31025) (w 0x7ce2938007804e 0x7f616980d91415 0x24aa0f9c1f30005 0x932100cacf08ba))) (q (q (w 0x206c1ca89490292 0x52438c82008293 0x52616a89491036 0x32c0a488b70251) (w 0x314558414985aa 0x4061de8100818b 0x191a079c0cb01e5 0x47c100c00b0b06)) (q (w 0x84624a87a2840b 0x442007c00f0221 0x20c03240118022 0x26e04d80648107) (w 0x19204ec09d00c9 0x2b4032410d821a 0x1960678064815b 0x24a067c269035d)))) (q (q (q (w 0x10dc49d4093886e 0x43e270810e8223 0x51a0d7c14303d5 0x12407f414789b2) (w 0x13dc0bf81168093 0x112a07fc42d09f2 0x9d208bc5ad0b62 0x22520f5c25b014a)) (q (w 0xed210ac4b50192 0xe4292838d0026 0x6b438e40139112 0x8660948a291292) (w 0x45e0bf81171371 0x117a10dc0b708b1 0x8761c684350952 0x87e41982b30fb9))) (q (q (w 0x42116c3070455 0x3a117cb77027e 0x82117c22f027e 0x4a2010c393072a) (w 0x6211cc5b9103a 0x118c22f80c9018a 0x89c28040198472 0x230400440c58a0a)) (q (w 0x3bc05681550316 0xe2401b802f01da 0xd4422c4009870a 0x32604e867a805f) (w 0x1eaa076c569074d 0x28843d5422793fe 0x178c29381490fa2 0x20cc0ea88b103da))))) (q (q (q (q (w 0x86645f82188477 0x1fac40481c91001 0xc10c87d104ba 0x178c419823b0a6a) (w 0x7260ea88b105b6 0x136411dc4951195 0x8f640485b31002 0x8fe0e4803b0bc6)) (q (w 0x4a40fd8069058d 0x2a034c4e910c2 0x16142c1850b03ae 0x52445885e300d2) (w 0x16cc081880080d3 0x72401d823f00d2 0x173a034c1d50bc6 0x16f40744103867a))) (q (q (w 0x72629488a08293 0x75625184a50c2d 0x1d120ebc5291191 0xebc40485250b66) (w 0xec5ba41fb9026 0x125435288010de2 0x8fe3f5880f1332 0xebc404852503f6)) (q (w 0x158441141fb9026 0x178c40742418a4a 0x9060f68241049b 0x94e3f185610fc9) (w 0x7b441185e3075d 0x9d61cf890c84bb 0x232c2e686f10d8e 0x9d427b427f89b6)))) (q (q (q (w 0x1bbc37886a30d8e 0x27b42f187eb09b6 0x149c12687ab1002 0x7b412e85e30482) (w 0x90401381fa8483 0x2d605a889c83f7 0x145428b83950415 0x9fa105c5b90252)) (q (w 0xb43d587eb047e 0xb405a81ed049a 0x178c0fd825d0abe 0x294c2f181ca816b) (w 0x2d42af89870b96 0x172a0e5c1fb04ba 0x7ec05a81cb0b6a 0x55e0ab8abe816b))) (q (q (w 0x1f442f181fd044d 0x125408241cb8bc6 0x18843df410596ea 0x1f4412e81fb0396) (w 0x139430f41cb8bc6 0x209c39487590132 0x1bbc3868665141a 0x20c41838255054e)) (q (w 0x178c3fb877f0eb2 0x3a44e2879883fb 0x20c23487eb002e 0x1dfc3ac84ed09d6) (w 0x7f43df8a530fee 0x2d440785650ac6 0x92437786a304ba 0x7b43798605055e))))))))) (q (q (q (q (q (q (q (q (w 0xee200bc5e30396 0x23ec1b28419006a 0x136c46587eb0b4a 0x1bbc32285e308d2) (w 0x66c12486f10d8e 0x200424a80170a2e 0xabc36f88330076 0x97440781cb0fee)) (q (w 0x2d42af81fb03da 0x5e37986050bc6 0x1efc00b89630f55 0x15942b181cb03fa) (w 0x7b412e80b5101e 0x4142e640178bc6 0x5e2f18017006b 0x1a8c40789e30079))) (q (q (w 0xb642de80350dde 0x20e4798812807b 0x1b1c00b803d0099 0x1f4201ec0350de2) (w 0x87406a404d9382 0x1efa05ac7bf0006 0xc1c06140d58096 0x1f42074c7bf0f32)) (q (w 0x186c01680f311e2 0x3a426d89a30f56 0x14c24a80d50fd6 0x1bbc35180b51002) (w 0x203c01e87bf006a 0x24141bc800c80a7 0x136c02680d91012 0xdc40084950c36)))) (q (q (q (w 0x1abc00b852f000e 0x14c04c880f1026 0x1efc18380c30f32 0x89c01a86ef007a) (w 0x12c3f5803d0f7e 0xf43df80350dde 0xcac194800a800f 0x4c212400d85e6)) (q (w 0x4e11387bf0292 0x7a419180f505d5 0x1a3432586130c16 0x5ec1ee841b0d16) (w 0x21b436b84f70b4a 0x159c35186c70cd6 0x247c37786f10dd2 0x20cc180861d14ea))) (q (q (w 0x1c201ac24909b2 0x2b40de80030022 0x1e643e889b3058e 0xb04157831d050e) (w 0xc2c1a58347054a 0x182c0968113029a 0x106c345868d0c26 0x5042af856907ba)) (q (w 0x1b1c30280830b4a 0x1ca43ac86f10de6 0x92400388090efe 0x1d3a01ec7ab1026) (w 0x28c41da809513e6 0xa0c2e482db12a2 0xd9401e85cf05f6 0x21b436b84f702f2))))) (q (q (q (q (w 0x14e401a8a5309b2 0x1eac1ce8813000e 0x1efc3ac87290efe 0x4c40485e7044e) (w 0x1b0c0a082308027 0x4c35288970de2 0x204c3d5839d0e52 0x1a40c680138bce)) (q (w 0x4c59885990026 0x4c2f388128027 0xd624a87fa8027 0x137c01ec2630c0d) (w 0x13643b85a48097 0x25b2029c301120d 0x13a406640698252 0x2562f1877e8107))) (q (q (w 0x2663aa87251051 0x1ff205ac46b0fd9 0xc11e40cd8456 0x258c07887be8007) (w 0xe00980030fd6 0x4c00188890f7d 0x6240508a5681ab 0x20c10087d102aa)) (q (w 0x14bc24a800705e2 0x30c3cc861b0b6a 0x7cc400822b0dde 0x4c06a83070bce) (w 0x27f40ee40078006 0x21b41b281790116 0xb40038809147a 0x1b1c35188130a5e)))) (q (q (q (w 0x30c3cc80370de2 0x7cc400822b0dde 0x4c06a83070bce 0x2dc409440038006) (w 0x38c3b6896b042a 0x1704274808f08e2 0x1dbc04f846b0ede 0x944274828308d6)) (q (w 0x1cc0e2819b037e 0x1e0e3817900ee 0x5dc3b6821503ed 0x211c0948471012e) (w 0x13a4235876f013e 0x6fc128800704f6 0x1dc03981c50336 0x1002003c1c702f2))) (q (q (w 0xa2417d85c3111a 0x9440e38179000e 0x170c3708885037e 0x4e2f18002800f) (w 0x1e003802d8ef6 0x2bc01d806711e9 0x1d743b3876b019e 0x13a416082af0c3a)) (q (w 0xee2e782fb054a 0x21fc01d82b90ec5 0x147c3bc85a50d86 0xee003807700f2) (w 0x1c01d82c30ef5 0x167c1bc8842800f 0x192436183a10386 0x1a9c35488970c06)))))) (q (q (q (q (q (w 0x1de43b6836b12c2 0x294c28f85250306 0xee03b807300f2 0x1dec15f8601132d) (w 0x13a4003803b00cf 0x1dec238876c8107 0x22e00384e90076 0x170c4b682b50ecd)) (q (w 0x23c23588930ede 0x14843bc85a50d8a 0x1e404187630116 0xec3bd85b700ee) (w 0x5ba003c4e9000e 0x1b8444281c50336 0x1a040e3403b8b86 0x1342e140838b86))) (q (q (w 0x1cc003803a809b 0x1dc04a877b0586 0x1c2d28778800f 0x1e43c086e10d8e) (w 0x1e04a877b00ee 0x10a4316828d0691 0x28a43b3821d0ee6 0x11ac3b7807700ea)) (q (w 0x23c0cd84710eda 0x1b8c4428605038a 0x136c2e186db0dc2 0x1c25f807700e6) (w 0x10c02f803f00ba 0xb0c2e0804100c2 0x5c00a85a28077 0x1b94084876d0ef2)))) (q (q (q (w 0x12fc03b807905b6 0x10c02f803f00ba 0x1dec2de804100c2 0x266a00ac0070076) (w 0x712045c599002e 0xbec0678767051e 0xb0406f840115ca 0x189403b807300ea)) (q (w 0x1b2c30286c50c8a 0x1c2f387790116 0x1dec05080150eba 0x22c3bc40158076) (w 0x100433c86c70bce 0xa1c14482a505f6 0xec3bd85bd002a 0x2e42004015800e))) (q (q (w 0x1b1201dc3070572 0x1de400b85a1134a 0x12fc03b80790bce 0x17c01f805d000e) (w 0x1d8c02080610086 0x543b18067002a 0x1dc03c804c802b 0x5c0c9859e809b)) (q (w 0x1e44f5851f0ef2 0x136c00a817900ee 0xfc02e8007097e 0x104030804300be) (w 0x190c44b88e6802f 0xfc02e84bf038e 0x104030804300be 0x1c00a8179002e))))) (q (q (q (q (w 0x1c01d8a52800f 0x5e41618082800f 0x1e003877b002a 0x1dfa00ac3070801) (w 0x11d43bd40178bca 0x28a400a87628077 0x66c3718605143e 0x22140e2819d0ece)) (q (w 0x2543bd85c30dc2 0x1c32e807700e6 0x104030803f0086 0xea003c05d00be) (w 0xb0c003875d012a 0x287a003c0950ef6 0x1d743b387630432 0x1d8416282b3057a))) (q (q (w 0x862003c2a5000e 0x62c09440158596 0x13201dc9f708be 0x5c3bc4007800e) (w 0x245a003c02d000e 0x178c3ac401784be 0xfe2358755005b 0xa401582bd111d)) (q (w 0x1ce2020c02d0eaa 0xacc39687310432 0x1d5415282c50586 0x1d0c014802b111e) (w 0x1d540208735007e 0xb4445f402b805a 0x14a41c680188083 0x14a411c882e8087)))) (q (q (q (w 0x11c439f404d871a 0x1d24259804d00bb 0x1d0c01687550056 0x11c43aa405f807e) (w 0x34455c4061805a 0x20bc44a8a950252 0x18439f80678966 0xfc3a1802b0e92)) (q (w 0x1b8444288fa80c3 0x1d5415a8029004a 0x5943a885c3005a 0xac3a484b3118a) (w 0x1ce415a803f0e86 0x1d5402f873100c2 0xb43aa805d005a 0x125448440258eb2))) (q (q (w 0xae24a87fc8053 0x1b5423184ed1695 0x812016c115071a 0x1f7201fc52909d2) (w 0x239c406405d96c6 0x186012826680bf 0x182a039c0070c11 0x1c3074075800e)) (q (w 0x94003806280ef 0x94003860c80c7 0x1c012861280f3 0x9400386168107) (w 0x9400388268117 0x25e01285ea812b 0x10c205cc0250be5 0x17ba061c025000e))))))) (q (q (q (q (q (q (w 0x9400040cf804a 0x35601285f68003 0x7206cc0250855 0x78200ec025000e) (w 0x3e206fc025000e 0x27c2071c025000e 0x1c07d40e9804a 0x9458a40f1804a)) (q (w 0x941d240f3800e 0x942a940f5800e 0x94003808081f3 0x3ee0038ac08103) (w 0x416012800713c1 0x42600380251081 0x3fa024c0070091 0x3b207fc007004a))) (q (q (w 0x752076c025000e 0x262089c025000e 0x9400b4007800e 0x9650387b2802f) (w 0x2663d9842f0f69 0x90a08ac05d0c0d 0x66454141418ad2 0x2b7c40441498196)) (q (w 0xccc0974165902a 0xcb40ca889e825f 0x73c14c85a682df 0xc54093831b001e) (w 0x18f40d141278276 0x92406e413b8116 0x76410981da81bb 0xb44526829e82ef)))) (q (q (q (w 0x62615987cc82f7 0xc20c6c123045d 0x21720c9c06b0662 0x204440384e10ac2) (w 0xcb41634195901a 0x70e11983868333 0x212a0e2c0e909f5 0x277c46741c78962)) (q (w 0x73e4ff87a08397 0x2a450241d58f66 0x55406380ee83b7 0x216042829281df) (w 0x4a203dc07b06b5 0x19423141558082 0x148447580930252 0xc240394065871a))) (q (q (w 0x7761ff85cf0106 0x125438b84710461 0x24341ff86db10fe 0x170c37086c711e6) (w 0x12cc3f641e18586 0x65c23580351576 0xd62b385630ff2 0x19820cbc4b3154d)) (q (w 0x1ffa0f4c2c3033a 0xd2a0f6c01308ea 0x1ffa098c3430262 0x1d2028c01300a2) (w 0x31409d41f38932 0x652062c4d91146 0x86405a41958e22 0xb143e387b50f1e))))) (q (q (q (q (w 0x170c2ef82a5057a 0x181a0fbc0130ffe 0x7ee1b484f5002e 0x1fb4009846b0ffd) (w 0x8060c682f283fb 0x584130810509ed 0x225c10487170b5e 0x4c3ff85c30db6)) (q (w 0x63c50c81a4840b 0xc9c03a86410522 0x15bc08486bb0d7e 0x78407d418f8452) (w 0x97c27c874b01f7 0x1b6c44b818f0b5e 0x1b6441b86e10d8e 0x1bac184830b060e))) (q (q (w 0xacc48482b30bbe 0x14fc0af81e6831f 0x1cc3258683078a 0x1b9c26d856507c2) (w 0xa42104c5cd11ce 0x63a109ca1904be 0x1bac18583090412 0x21fc44b87171502)) (q (w 0x1ffc2ef86db0d6a 0x46c102418f8026 0x16bc48485cf09f2 0x1b6c43f88970566) (w 0x81600987ff0bbe 0x23cc48683ff031d 0x1ffc2ef86e10d8e 0x7742d242098026)))) (q (q (q (w 0xa4419e83270b3a 0x3ec4368209034a 0x8a444b80750c76 0x1b1c36c8837040a) (w 0xacc484811b0dc2 0x21fc41885cf0612 0x4c3ff85df0db6 0x242424c80fb8e2e)) (q (w 0x46e00987ff0566 0x7762ac81f902d5 0xc7419e80350bad 0xffc2d2811b0426) (w 0x21fc44b82b3031e 0x20dc37086c70db6 0x4c3ff85df0db2 0x16040ee8aba806b))) (q (q (w 0x40c109418f89d2 0x1b6c43f88970566 0x1ffc2ef86d9106e 0xf7c07d41038026) (w 0x40c2cd82b31212 0x1b8436380350b3a 0xd600987ff0bbe 0x1e8a04ac3270129)) (q (w 0x1ffc370878103ee 0xf742d240fb8026 0x144185833d00ea 0x5f4148832701da) (w 0x28f443686cd106e 0x1ac40cf825f0db2 0x46c2e186a50d8e 0xacc38b80fb006a)))))) (q (q (q (q (q (w 0x200201ac0130ffe 0x98c07c40518bca 0x3ee0f6878e81db 0xbe2081c4b31001) (w 0x36006811b831a 0x4c3ff81030169 0x14602887fc816b 0x1732081c1551291)) (q (w 0x170c36d887f03c2 0x1ffc02887a30586 0xd43e341558026 0x55408180fa806b) (w 0x14401a81fd016a 0x1460a18192806b 0x2d2a05ac123001d 0x1e434d40fb8222))) (q (q (w 0x44612d80b880f3 0x2bc44f822f0539 0x22ea057c2cd065a 0x5a409780cb098a) (w 0x21604480848287 0x2052044c4f11439 0x20cc3ee40038006 0x5c408d894682ab)) (q (w 0x4ae095831a8237 0x5a602a8123052d 0x5f620a840909a9 0xd20c6c4d90c6d) (w 0xb143cc4193804e 0x7760b58aba833f 0xbe20f6c16b0bc1 0x2b8405ac2f3016a)))) (q (q (q (w 0x7fc02a822e83ef 0x4c1e541f98062 0x3340f0821083fb 0x170c36d887f0ba2) (w 0x78601481fc819b 0x15416689ad0745 0x2a9c2af857903c2 0xd402a801100a2)) (q (w 0x24ac14e82a5004e 0xb340474051865a 0x7fc17981230636 0x24ac018809d00a2) (w 0x146009832d053a 0x2d417c85e5035d 0x1440de809d82e2 0x14619682a3004e))) (q (q (w 0x144405ac16b154d 0x1442dd8173037a 0x42028c32d0546 0x17940d780c902d2) (w 0x1440d881a90062 0x14619680270546 0xc601881f90401 0x4940b4c17d1361)) (q (w 0x5d40b6813f0272 0x2a9c013811b03ee 0xcb412582d108b6 0x4c547880c824b) (w 0x346068843e8273 0x7bc093812b02d2 0x46c0fb817502da 0x116c55382cb004e))))) (q (q (q (q (w 0x49e196824b05a2 0x49c44f8125045d 0x1c6c3dc4125804e 0x1b6c35a853d0f4a) (w 0x654093c91d0b86 0x4ae009855f0afe 0x2d20b4c0130559 0x48454686fd0256)) (q (w 0x4fc11789b100ae 0x16ec09281df02da 0x28ac15281f702ea 0xcb402880310236) (w 0x4ac0f64057804e 0xb8406389b1151a 0x16ec09281df02da 0x28ac15281f702ea))) (q (q (w 0xcb402880310236 0x1e2a05ac013004e 0x104c2048533076e 0x4c01c8a8d0afe) (w 0x484068800a8243 0x2d4166845b154e 0x7dc0ba85bb024a 0x144018811b1456)) (q (w 0x6ca05ac027065a 0x1a8c0a2805f14e6 0x173c2af86ef154e 0x46c05a87a90272) (w 0x5d42dd812503be 0x144013803103ee 0xcb402b82f505f6 0x11bc0ca40518026)))) (q (q (q (w 0x7845768253039e 0x39416887a70766 0xd7422d8a7312fe 0xd42dc809b06ae) (w 0x28ac15281f503be 0x2a9c2f284cb0466 0x1bc196800d046e 0x33202bc013004e)) (q (w 0x10bc316872b04de 0x75436d812711d2 0xd43a085c309d6 0x28ac15281f503be) (w 0xcb400685e50466 0x16ec10b802700de 0x17e009805100ae 0x28ac02f82d11639))) (q (q (w 0x1bc196800d0466 0x17e0098051004e 0x17c04dc2cd1639 0xcb400682331456) (w 0x4c028802700de 0x4c04d8a2a80bf 0x13ac5268b1a8137 0x17c3fa809b032a)) (q (w 0x77c2f280570b76 0xcb400681f50466 0x4c028802700de 0x3411b8aa70966) (w 0x144037832d004e 0x324091801080af 0x8cc0dc82f305f2 0x1ac02b82a304f2)))))))) (q (q (q (q (q (q (w 0x146196802700a2 0x8cc179827d0b7d 0xcb414e82a300a2 0x170c05940578026) (w 0x17e00986af1126 0x2b7c0ef853d1005 0x173c17d87111386 0x157c02f86b70dde)) (q (w 0x6f42f282cb03da 0xa7415282a30336 0x4c02b891d065a 0xcb41518027013a) (w 0xa8c0dc816a80af 0x2c202fc057065a 0x204402f8aa70abe 0x6c43d480270bca))) (q (q (w 0x4c19682a300ae 0xac46f821080d7 0x17c553855f1212 0x6c414e82a5004e) (w 0x15c19682a300d6 0x8dc0cb402b8bca 0xac196806f001a 0x16fc0284057804e)) (q (w 0x9f40b7405f8026 0x28ac02b805f059a 0x9c037800d0466 0x360158051065a) (w 0x4fc00584130181 0x9f40f6889f02de 0x28ac02885b7059a 0xac00680310236)))) (q (q (q (w 0x1442df8027065a 0x21c3e7400d8026 0x93a015c0130f0e 0x1ec28a40318a5a) (w 0x15e009853280a3 0x201a02fc0130a6d 0x4c3cb406b8026 0x1ee00987bc80df)) (q (w 0x1fa2043c0130fe9 0x4c408409b8026 0x2c600987ce813b 0x1c92059c0131019) (w 0x4c3d440b58026 0x32600985e88183 0x2c22066c0131639 0x4c38840d18026))) (q (q (w 0x46e009894e81cb 0xce2090c01314c1 0x4c0e641258026 0x23e009808e824f) (w 0x25a2004c0130011 0x4c003412b8026 0x176009805c800f 0x45209cc0130291)) (q (w 0x4c0b241158026 0x4e0098234827f 0x51606582d1053d 0x1e1400986f714b9) (w 0x115c09b4149858a 0x187c09d82e5094a 0x88c19f834103ca 0x217437786f307f6))))) (q (q (q (q (w 0x24bc2808af91262 0x1ee427087bb0b9e 0x1ebc0df828b0bca 0x1ab209bc7bf001a) (w 0x1ebc5bf813714a2 0xd404c87bf001a 0x1ecc4ad879b0026 0x1efc2f2872a826f)) (q (w 0x51209bc149026e 0x4a44a483db035a 0x4c09b80418082 0x4de16287850f36) (w 0x6dc19a80c70539 0xb143c28013054a 0xa7a063c7bf026e 0x3140cd84a50436))) (q (q (w 0xd941d983791146 0x1a543578a3d0096 0x293c37786e90d46 0x6fc1458037083a) (w 0x1ebc02080990f66 0x1c8c3b28aeb07ee 0x9c01a816b154e 0x1043d9895b054a)) (q (w 0x4c3cd82c50f0a 0x1bec4964099818e 0x14a40d881d702ee 0x32c55040c5806e) (w 0x4ee59080b2818f 0x2c20a2c8830165 0x62404e4149888e 0x31e16880c682cb)))) (q (q (q (w 0x47a0b6c0650ed1 0x14b406b411f89d2 0x27e274809e81af 0xa0abc52902ad) (w 0x6c082416f9606 0x9e01380ae8037 0x3fa016c0430059 0xb5c00440af90aa)) (q (w 0x11602280488013 0xd2024c4350069 0xf3401a40ff8382 0x5c61ea8034820b) (w 0xd20b9c3d30069 0x127c01a4175893a 0x5f6254803482ef 0xd20c4c4ab0069))) (q (q (w 0x41c01a410b8216 0x4360868034820f 0xd20cac4890069 0x11e40084035891e) (w 0x3e23c800e8023 0x112016c96d0059 0xf6c0814045808e 0xe240e3803a832f)) (q (w 0x30201dc3db0016 0x6a617780b1055e 0x6b621489df0455 0x6be3d9846b00f5) (w 0x1ec00980e70131 0x4de09b807a8363 0x98404280bb0121 0x79c07e83230866)))))) (q (q (q (q (w 0x192c04180970346 0x61c1e186310c72 0x217c432810f11e6 0x1b1c4998837008a) (w 0x1b640ae88970d6a 0x2b7c47486db0dc2 0x1c143dd872b0b86 0x1ee403d87b70dba)) (q (w 0x11609b81930bca 0x1ec041c0290325 0x2642ee8a38810b 0xa94009879b0362) (w 0x11603d8045010a 0x6bc259804d14b1 0x772022c07b008a 0x1e6c0414085823e))) (q (q (w 0x14a022c04500f6 0x14e3ca82c5092a 0x1ec05880130ef9 0xb6290802c8123) (w 0x9540aa800d0161 0x4a407d84608133 0x3f6234809a81f7 0x43e1db8413137d)) (q (w 0x16e0ba817700b5 0x1bbc37480ed0c3d 0xf601e80f881db 0x21a07cc469010d) (w 0x6240ca40fd81fa 0x16e02d80ff02e6 0x2f605f80bd000d 0x27c22f81ab0251)))) (q (q (q (w 0x2c3a04fc4b1072a 0x24e1ed81290126 0x152205fc4ed1229 0x432094c17109de) (w 0x41e08381290ada 0x252086c49502c5 0x35431f4095864a 0x4de16187aa8253)) (q (w 0x7640e9852d00fd 0x31616880c480ff 0x5620aec2c50df1 0x41401a81070216) (w 0x1e603c84a6806b 0x442082c321134d 0x2042d2410784b2 0x68a040c68b0836))) (w 0x314060410b82ce 0xaec06882b900de 0x18b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,2080888),(2,968378385838825631),(3,36270652577777240387076114),(4,70125630542933125896675481),(5,13825851550),(6,140203437547703),(7,734173611150237787),(8,878288799226093659),(9,12215287865),(10,968374537346687129),(11,1787965339641208836),(12,8560329699925943459993),(13,310772565826306066),(14,310777513829957650),(15,1148547113099509926),(16,72846340961481333786484887),(17,1044962122311262374),(18,963869282075598868),(19,77078023858320126713962649),(20,8120918072),(21,12215058489),(22,8892371093253520957593),(23,465523227511552004791115300514372415275012),(24,596756620066324459212292563097),(25,1085478024403820697),(26,596758434229871177646676074586),(28,11275534473),(29,4361215772298168071366047868059799),(30,124835942883497656208285700),(31,1058472919515340958),(32,118209782292633),(33,1040449724912836761),(34,17114234932),(36,14430134362),(37,227054654545955),(38,1040453574143320233),(39,8120926263),(40,71939646596776410226450632),(41,8855121769051915509819),(43,131957033582760),(45,1058459723429593178),(46,102266796179507),(47,131957033337000),(48,163425616602537183590800834564),(49,222656339492894),(50,1085494518219350199),(51,1148544913002537143),(52,8523364146486898344089),(53,15436021862),(55,10201530392),(56,1058448729051619482),(57,1747438439814627332),(58,1769956437951479812),(59,1823999633479925764),(60,427889248835059742),(61,12080578612),(62,202317723713581),(63,60755311607662697298296968),(64,7870486084240794602875788242157572),(65,17113751608),(66,9408897951063155916969),(67,14362280022),(68,1071986469458370723),(69,217708537167902),(71,15503630488),(72,11364014103501365280788),(73,8560329699924332789913),(74,215509514051639),(75,1751936541212688388),(76,9408893385879266435123),(77,13422755912),(78,16107110512),(79,1058472920455176361),(83,11363446580123690835993),(86,873797844385079445),(87,14500744152543062622226),(88,12214796342),(89,15704457322),(90,983045),(92,1787965338231652356),(94,297131906443057227474093228055),(95,1071984270166532259),(96,11275272232),(97,225330175238654026754770034692),(98,8855477597403479482421),(99,1040449723704877209),(100,2081008),(102,1753240),(103,1769950939722170372),(105,140201558532283),(106,1823994135250616324),(107,8892235967670164725913),(108,216059605172228),(110,508940846780317737),(111,68623626612401474180459877984203399172),(112,1630363545429139498),(113,71952436447019642151737616444111896580),(114,12080578621),(115,1148547112495407279),(116,213861655527428),(118,117582092817904701807222788),(119,828762947421675656),(120,225328059175747842285173432324),(121,1603338095749726226),(122,37936708231189),(124,14362280009),(125,999917328266444953),(126,14362935416),(127,14161297498),(128,57494830685014314590677266671169929237),(129,999917327058542745),(130,11806425146921314615343),(131,1787965339506991108),(132,4095654622004349616158),(133,10846928737761728200743),(134,6577414194),(135,72241878047169870420320392),(137,1783477685348655150),(138,15237848374478392541266),(139,229251932921891),(140,8560221605838170955929),(141,1896133098921017394),(142,130869614444426742494085140),(143,1058473471284469929),(144,7896143322784388907177),(146,13422755909),(147,1638552),(148,1328598176239861764),(149,15704457315),(151,140201558532279),(152,1441184869865881631),(155,139649252007993),(156,77077249216664020888789112),(157,15705112682),(159,1144040756571734054),(160,202317723656239),(161,9408807862024956977305),(162,128655075131449),(163,1657521483037859919),(164,14362787894),(167,11806195463340117188633),(169,14056842373115293614106),(170,12483231802),(171,9408879919618994905257),(174,98966248038457),(178,131953610063929),(180,1053968768722468932),(181,17114587310),(182,1085494518219350070),(183,25235013800),(189,7158160952250988773529),(190,14967038042),(195,10773132750418941878306),(198,56630352240690),(199,1148547113099444411),(200,132507192058014),(201,2089050),(203,968374536876925081),(204,9408911463508352622755),(207,139648178266169),(208,1612347497383387183),(210,10847144907794660253730),(211,1085496718316200105),(212,12215189561),(214,53882177159218),(218,17047404665),(219,140203773485214),(221,819750800968704162),(225,100067035119783),(226,14353170208199186464772),(228,8781690634857973473449),(229,441403346520547378),(232,596759038582046463027678879880),(237,30789882757145),(238,1148547113099444398),(241,17046896761),(244,4464575970687882436630),(245,1387139475112755219),(246,140203706007726),(248,855784546662342809),(249,1769965783800315908),(253,124836237959338093959225348),(257,1342104578082299938),(261,8781695141207319666846),(262,25501802525),(263,8781708649255677673628),(266,1040449724912754841),(271,102258474164279),(274,792373507637275007030577659936),(276,111232612894809131904811055),(277,25502113852),(278,25502113845),(285,6577414212),(290,202324166189097),(312,1896048432230342692),(375,100066833408057),(395,1663173),(396,1630365194696581194),(423,3959873562),(442,13691822274),(455,140203236450487),(510,202317723590735),(525,1513254010252525640),(529,72543740459097964609487020),(548,15385025943226355720242),(575,190221619118106),(751,25233924151),(770,3547457),(771,227055728476210),(778,16108069021),(780,127242468005662085500534803),(782,3113019),(785,3383643),(788,23891353636),(812,3416373),(813,3449141),(815,3547445),(818,3449143),(821,3383611),(825,206716306628649),(831,968378385838825625),(841,3449173),(842,3449175),(849,3449189),(850,3481957),(855,3449191),(856,3481959),(857,1071983718196240547),(860,3481963),(867,3481969),(870,1612349146650828835),(875,195719982325801),(878,126455917600820),(879,1441214007125401641),(902,270246767524986900),(909,66527030583337),(913,140203705950367),(925,13209012797537443446854),(939,1396163717200535577),(952,3112989),(961,92369178271801),(973,98967321780281),(1053,1396149973036736550),(1055,1612350796187099174),(1066,2916357),(1071,199018987479114),(1074,199018987479082),(1075,1071985917487964323),(1076,14832672962),(1078,23891599396),(1081,195719982514212),(1085,31132348864501445294366740),(1087,3416445),(1091,1058439382061842595),(1093,991285),(1097,3449209),(1099,3416421),(1106,3394471156330082484244),(1109,23892639749),(1113,3440693),(1114,8781708652557031366857),(1118,118211393167510),(1125,6577422404),(1128,23891558477),(1129,23891632205),(1138,62129789698128),(1139,23891632164),(1147,3375163),(1152,195719982391337),(1155,66526627987512),(1156,8120926264),(1158,202317723467817),(1164,202317723467821),(1167,62129319673903),(1169,1396148323836420134),(1177,233653805047855),(1179,6789163017631221293095),(1188,999917328870596761),(1193,109963377582134),(1198,1085496718316462281),(1202,1148552610925994159),(1209,8781708649256550088871),(1216,131955757621360),(1228,23891632201),(1232,1062978718233223331),(1236,1558297154291458074),(1243,25504284770),(1245,25501802541),(1246,231452701007907),(1259,25569280068),(1260,2924597),(1270,3113051),(1279,434217),(1281,1711563576638349353),(1283,3691421716),(1298,842274297670394025),(1300,968374537346662553),(1310,23891599428),(1315,53882244448306),(1318,873798943896707223),(1326,117659824758836),(1327,98966248038452),(1331,8120655928),(1338,62129789427753),(1346,968378385771602073),(1359,7933005280234777591958),(1361,71939794188730202393526444),(1362,72846488553457668425375913),(1365,1148544910922014895),(1369,855784546662473897),(1393,631414105167812169922371592328),(1404,1612349146919657510),(1410,14362935417),(1436,17047289977),(1437,128657222738026),(1472,117659019452473),(1474,117660227412026),(1480,126458199482470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x346024817d08bd 0x4460ae80410f35 0xae403780410181 0xca40cb41598576) (w 0xacc3e8415d950a 0x35e06b819682c7 0x3c424b81131351 0x3c61b4801b0172)) (q (w 0x1a61c686b300d1 0x91c17f81310101 0x2061b4801b012e 0x12dc0b5812f1565) (w 0x4c629488b4825f 0x49a0b3c21f0f81 0x432032c0cd00ca 0x1e4c068825509b6))) (q (q (w 0x49c23a838d02da 0x49a068ca5f019a 0x34606680d112ba 0x2a40328a070161) (w 0x196068807b00de 0x148401681910415 0x1ecc3d8802d842a 0x2a6032846b08e2)) (q (w 0x3460be804908c1 0x1f0c0108255021a 0x1e7c29180c70032 0xb409d84db0e36) (w 0x1940548471036a 0x47c05f80928033 0x712010c5710a46 0x280c0f580730036)))) (q (q (q (w 0x196408b89bb041a 0x19cc36d889710fe 0x113c48340938306 0x69c0a48025060e) (w 0x6438980930f42 0x9623580a9057a 0x8438780930f3d 0xaf42388025005a)) (q (w 0x179403280190152 0x27fc06040198006 0x662f280188043 0x32c06881110051) (w 0x1b744db402594be 0x170c36d887f112e 0x6452e80250026 0x2ac45240259116))) (q (q (w 0xc2032c30f0936 0x95c04c40938232 0x13644ec84f68133 0x6a054c07b00d6) (w 0x197c13b80a7061a 0x96c12c886d0d52 0x54430282248037 0x9bc00e85d50de6)) (q (w 0x1bc00d8183030a 0x1134228825b0b32 0x2d41b481070ca6 0x14b4049401b80d6) (w 0x11dc22a89ff0182 0x25c34b801b01b6 0x2d4054836506d2 0x96c12c8421073a))))) (q (q (q (q (w 0x6e00c802500f6 0x9403d81db00dd 0x1114303401d8036 0x60c439887b0d3e) (w 0x3fc01a409389b2 0x2a942af8aa30112 0x1ab402c83f10a02 0x5a4224886906ea)) (q (w 0x39418b8353035a 0xdc01983b906f2 0x7404980c10a5a 0x9403584d900f6) (w 0x7600d84210032 0x74221844d0395 0x6403584d900f6 0x72a00dc01b004a))) (q (q (w 0x181a00ec44f088a 0x9cc45286570882 0x7603d80e5003a 0x95405880410041) (w 0x49c2348087003a 0x136403d801b0136 0x6e012801900d6 0x1a9402d86f10455)) (q (w 0x13640b484fb1342 0x7441ba83f100d6 0x43c1c1840b06ca 0xdc01980310772) (w 0x304037852d02ba 0x9ac0aa82b90576 0x6403d825704da 0x6c00982a5004a)))) (q (q (q (w 0x46c459401d8842 0xaec060806f01ae 0x136403d801d0572 0x4c012801900d6) (w 0x56404340198036 0x4c00c809b08d2 0x66012807b0036 0x8b200dc88b0f7d)) (q (w 0xaf42e186db10fe 0x6e00d8193008a 0x76186818504e1 0x2bc1b680a508a5) (w 0x33a010c1f300ea 0x194229825b06d2 0x364010849b0156 0x9600d80028043))) (q (q (w 0xc609580990c0d 0xd60e4838f01f9 0x2e404a86270201 0x1374491883b00e6) (w 0x29408681a501d2 0x24412a82290156 0x27fc06080350162 0xc4274858101ca)) (q (w 0x2d44de80210c76 0x1a4c351842909fe 0x1bc436386650cb6 0x1bbc00e86e90c46) (w 0x940c984950b9a 0x6c03d8019013a 0x1bc06380f8803b 0x31415d80c10136)))))) (q (q (q (q (q (w 0x6c00c807b0572 0x47200ec01d0026 0x3cc003814d01ee 0x504386825b028e) (w 0x21b40bf80f501ca 0x1bcc35186af0d8e 0x17341b486ef0de2 0x1ac26c807b1196)) (q (w 0x8604e8193092a 0xaec03781390205 0x240413680c10236 0x173437786a310da) (w 0x64c24a806b09b2 0x7400180210026 0x4e00c801b00f6 0x14a401f83310109))) (q (q (w 0x6e099847a8033 0x173200ec32b0009 0x2522010c49502a6 0x79a012c04902fa) (w 0x158407081a10d9a 0x10613480128063 0x53a022ca670fbd 0x50c00940498646)) (q (w 0x116041804480b3 0x322029c0530fb5 0x23c009405b8326 0x4c01d88bc80cb) (w 0x1e42039c1270077 0x14b4004407b858a 0x254a004c0130066 0xacc0a440338566)))) (q (q (q (w 0x4c00a81b48107 0x1140cf804502c6 0x221a044c045026e 0x14140cd817b00fe) (w 0x107409083790706 0x5409780e70016 0x1fe009803701de 0xc6408583c30251)) (q (w 0xd9403f8b3b107e 0x28f448f826502f2 0x12c0c684d910da 0xa2c0df8045054a) (w 0x17944c081930852 0xc0404481571722 0x22ac0098015170a 0x1ba435186af0d72))) (q (q (w 0x2e1430e86ef0de2 0x4c0448157002a 0x560098015160a 0x246203fc5e50111) (w 0x18c434581870836 0x23441b4803d0123 0x21b426c8a3d028e 0xacc3e440938082)) (q (w 0x10a40ad81670126 0x20c02184b301f6 0x1a8c35786c710aa 0x27b437786f10dd2) (w 0x64c1ce807f02ca 0x11400a81bf0112 0x5602280150066 0x2e0402c82c30f3d))))) (q (q (q (q (w 0x11400a82ef08e2 0x3b404840158112 0x51c21483690096 0x1364468886d147a) (w 0x1abc36386ff0f12 0xe74162807b0d46 0x23c37786f10dd2 0x1fc02989ed024e)) (q (w 0x1e0c0df80890326 0x4c0208045002a 0x11ac00487f6802b 0x940da40099672) (w 0x2dc04a81e8804b 0x2344232840300ea 0x136436b8379027e 0x5f4404873b033a))) (q (q (w 0x1ac43fb8771005a 0x1b84235889710fe 0x1eac0b787d10db6 0x2401282ef0e52) (w 0x12545c08908804b 0x32c00e8a9e805b 0x4c1668a290cfe 0x2400a802d008b)) (q (w 0xbbc014402d804a 0x24012802d0097 0x4a004c5e51672 0xb34009402585ae) (w 0x14e1658012805b 0x4a03ac18b0025 0x104164407b8502 0x20e559801280ff)))) (q (q (q (w 0x4a044c1f10025 0x104030408f815a 0x1860ab80128083 0x16a009c0270025) (w 0xcb459c40278012 0x5401680450cfe 0x13e24a804e808b 0x6dc433405b8fa2)) (q (w 0x2be449b859c8123 0x4b404881450ac2 0x11fc01083bb00f2 0x291c1b48041011a) (w 0x13644998a3d028e 0x9400a82e30f92 0x1b1c357890902ca 0x215437486230de2))) (q (q (w 0x242e686ef0d46 0xacc03a815b0852 0x12cc22a803701f6 0x11424a890900b6) (w 0x177c3e14009804e 0x1bbc44984710012 0x11401384950b9a 0x2602280270096)) (q (w 0x2422010c495004d 0x11402180210066 0x9c022804b0012 0x4c09180108013) (w 0x7b4526896500e2 0xa7404481b70332 0x46016800d065a 0x9c0048015036a))))))) (q (q (q (q (q (q (w 0x2402787c48027 0x262358013004e 0x12cc04f80d30bc1 0x2403940138b02) (w 0x14c512801d0016 0x240f14015802a 0x540158908803b 0x2424a80cd0012)) (q (w 0xa200ac01d0326 0x64c00a80090f06 0xec0054009803a 0x7600480b4802b) (w 0x1872010c11511ed 0x49411d402793ae 0xae00480028053 0x64c00140338bca))) (q (q (w 0x840aa403b8012 0x272010c0090256 0x20a020c0330012 0xcd400240438666) (w 0x10c0298059002a 0x11c03f8080800b 0x18141fb80f10cd2 0x98c3638623007a)) (q (w 0x247c1b4836d04ca 0x1bc437486f30016 0x3bc1808027031a 0x4401b815513da) (w 0x1ac26c828b01b6 0x10c02981bf073a 0x64c0028087085e 0x24020801d0006)))) (q (q (q (w 0x240018005019a 0x1b1c12283b8800b 0x173446586f106ca 0x136402c8039092a) (w 0x15c001819300d6 0x2402080050182 0xf7407840158066 0x1b1c31186d7121a)) (q (w 0x247c13282630d46 0x63437786f10dd2 0x55430e8301004e 0x30403584d90022) (w 0x54043842f000a 0x7400480030326 0x1600a80cd0082 0x14008c0090051))) (q (q (w 0x1ac00184d90326 0x57c06140058012 0x19ac436814705ce 0x247c35186af0d8e) (w 0x63437786f10dd2 0x1874180831f069e 0x2c4035815500ba 0x740018193000a)) (q (w 0x11fa00ac0090082 0x6e24a84290036 0xf1c2b0807d0061 0x1a240a380070036) (w 0x1ae449986230ca2 0x35400086af0d8e 0xdb437786f10dd2 0x1734130825f06d2))))) (q (q (q (q (w 0xb8c24a810d1196 0xc26c8193002a 0x10400280b100d6 0x13fc000c01d0012) (w 0xa9401b8ae28007 0x1d5c491813d00de 0x21c036819b010a 0x14a4098803f0a2e)) (q (w 0x160427480350162 0x1600080090056 0x1ec10780550845 0x28404f80250966) (w 0x114c032808702f2 0x26c09284690c52 0x1a8c3498665000a 0x10a424a85cd0dde))) (q (q (w 0x16040c984e902aa 0x2400080330056 0x40158019000b 0x11a40098086800f) (w 0xac00280070136 0x3aa002c0090002 0x1acc0a58299011e 0x105c1e88347003e)) (q (w 0x5ac005831d0716 0x9240168aab03ba 0x160439180050182 0x1e02080090002) (w 0xb0402481050211 0xffc058800700de 0x181448686df0832 0x29d437886f30d8e)))) (q (q (q (w 0x30429c861d0602 0xc0aa802b000a 0x25ca003c0090082 0x1b7c058838f00a2) (w 0x145c30e86f30c0a 0x13a40aa800700be 0xac2c080050182 0xcc02080090002)) (q (w 0x4015818f000f 0xbdc30a800e8017 0x13a40e181bb0a96 0xcc419785810326) (w 0xcb40d480dd05f6 0x304005831d000e 0x24019802b000a 0x17a007c0410002))) (q (q (w 0x3c00f80230716 0xac003800b01a6 0x4019800509d2 0x1400480b2800b) (w 0x1740348064800f 0x302005c0090002 0x12cc026841b121a 0x3405881fb0d1e)) (q (w 0x10a42b1855f0016 0x26c37886c70dd2 0x43446588d31332 0x1bbc35188e70256) (w 0x2402084950b9a 0x1400e802b0002 0x302005c03b000e 0x99403080f10302)))))) (q (q (q (q (w 0x240b0815500ba 0xac000801d0076 0x44c017801a801f 0x7ec13080bd0116) (w 0x21c007800d0162 0x158c08681610016 0x188c34a84290aca 0x234c4cc809b0dd2)) (q (w 0x173437786a311ce 0x4ac24a88cb06d2 0x2401d801d0006 0x1c02080050056) (w 0x19c02e80e28007 0x106c03c868d026a 0x55406f83fd03ca 0x1ba4214839d08aa))) (q (q (w 0xda447283dd0de6 0x2194110812b1196 0x1b1c2ce82070d72 0x1a8c47380030de2) (w 0x2424a85cd0dde 0x1c0158001003a 0x2e002803b0082 0x2ec07b80a30c31)) (q (w 0x5c031807701aa 0x79c05886510c9a 0x57c1e082e3001a 0x217c11082070016) (w 0x1ae4473859d10ca 0xf741b486a30d8e 0x239446586ef0de2 0x4ac21484950b9a)))) (q (q (q (w 0x2400e803b0006 0x10400380050056 0xec002812b0022 0x184010400b8012) (w 0xc0aa8a750182 0x140058087085e 0x104004802b0002 0x7ec32640018076)) (q (w 0xb8c00682030162 0x1674432815f0002 0x1a8c36386b911ce 0x232c37786f10dd2) (w 0xc09584950b9a 0x740058087085e 0x104002802b0012 0x42000c03b000e))) (w 0x2401d80010256 0xa 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h32 h42 h44 h50 h52 h54 h58 h59 h61 h62 h63 h64 h89 h106 h112 h114 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475983 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4139 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1057,(R u7 Z1971 7),Z3335⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1316 u89 89),Z2306,Z3658⟩,⟨(R Z601 u5 5),(R u62 (R u32 Z1485 32) 62),(R (R Z2615 u52 52) u59 59),Z3904⟩,⟨(R u50 Z858 50),Z1769,Z2843,(R Z4014 u63 63)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1113 7),(R u112 Z2054 112),Z3405⟩,⟨Z421,(R Z1373 u123 123),(R (R Z2380 u106 106) u126 126),Z3776⟩,⟨(R u70 Z664 70),(R u32 Z1536 32),Z2679,Z3930⟩,⟨Z916,(R Z1822 u52 52),(R (R Z2883 u54 54) u64 64),Z4038⟩⟩,⟨⟨(R u6 Z256 6),Z1163,(R u44 (R u42 Z2118 42) 44),Z3506⟩,⟨Z501,(R u32 Z1392 32),Z2422,Z3826⟩,⟨(R u71 Z726 71),(R u32 Z1604 32),Z2729,Z3956⟩,⟨Z952,Z1866,Z3052,Z4063⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1232 57),(R (R Z2219 u108 108) u123 123),Z3572⟩,⟨Z554,(R Z1427 u96 96),(R u57 Z2499 57),Z3862⟩,⟨(R u1 Z800 1),(R u65 Z1684 65),Z2807,Z3981⟩,⟨Z1013,(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4157 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R u71 Z1994 71),Z3372⟩,⟨(R u1 Z376 1),(R Z1320 u89 89),(R Z2323 u125 125),Z3670⟩,⟨Z619,(R u62 (R u32 Z1496 32) 62),Z2624,Z3910⟩,⟨Z872,Z1777,Z2847,Z4018⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1130 7),(R u57 (R u42 Z2070 42) 57),Z3446⟩,⟨(R u42 Z437 42),Z1377,(R u112 Z2409 112),Z3783⟩,⟨(R u70 Z676 70),Z1571,Z2683,(R Z3937 u63 63)⟩,⟨Z926,Z1835,(R u128 Z2896 128),Z4045⟩⟩,⟨⟨(R u6 Z263 6),(R u32 Z1181 32),(R u42 Z2124 42),Z3515⟩,⟨Z507,Z1399,(R u128 (R u112 Z2464 112) 128),Z3830⟩,⟨(R u71 Z732 71),(R (R u32 Z1612 32) u64 64),(R Z2747 u125 125),Z3967⟩,⟨Z980,Z1880,(R u128 Z3096 128),Z4071⟩⟩,⟨⟨(R u71 Z310 71),Z1269,(R u44 (R u42 Z2225 42) 44),Z3581⟩,⟨(R Z575 u108 108),(R Z1451 u61 61),(R u121 Z2525 121),Z3873⟩,⟨(R u1 Z809 1),(R u50 (R u42 Z1701 42) 50),Z2813,Z3986⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),(R u128 (R (R Z3312 u96 96) u126 126) 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4162,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R u71 Z2002 71),Z3380⟩,⟨Z391,(R Z1344 u59 59),(R Z2328 u125 125),Z3696⟩,⟨(R Z628 u69 69),Z1512,Z2633,Z3916⟩,⟨Z892,Z1784,Z2854,Z4026⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1146 71),(R u57 Z2081 57),Z3488⟩,⟨(R Z469 u106 106),(R u32 Z1381 32),(R u112 Z2413 112),Z3789⟩,⟨(R u7 Z694 7),Z1576,(R Z2694 u114 114),Z3945⟩,⟨Z933,(R Z1846 u108 108),(R u57 Z2928 57),Z4051⟩⟩,⟨⟨(R u70 Z274 70),(R Z1213 u96 96),(R u44 (R u42 Z2132 42) 44),Z3524⟩,⟨Z519,Z1409,(R u128 (R u112 Z2477 112) 128),Z3837⟩,⟨(R u32 Z751 32),(R u1 Z1653 1),(R Z2752 u125 125),Z3971⟩,⟨Z991,Z1890,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z4076 u63 63)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1291 u58 58),(R u44 (R u42 Z2237 42) 44),Z3613⟩,⟨(R Z579 u108 108),Z1468,(R u121 Z2532 121),Z3877⟩,⟨(R u65 Z830 65),(R Z1742 u114 114),Z2833,Z3996⟩,⟨Z1037,(R u70 Z1950 70),Z3320,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1102 70),Z2011,Z3386⟩,⟨(R u65 Z405 65),Z1365,(R u62 (R u42 Z2346 42) 62),Z3733⟩,⟨(R u6 Z648 6),(R (R Z1531 u96 96) u126 126),(R Z2644 u123 123),Z3922⟩,⟨(R Z897 u114 114),Z1795,Z2859,(R Z4031 u63 63)⟩⟩,⟨⟨Z188,(R u71 Z1153 71),(R u121 Z2106 121),Z3498⟩,⟨Z484,(R u32 Z1386 32),(R u112 Z2418 112),Z3806⟩,⟨(R u71 Z714 71),(R Z1584 u96 96),Z2700,Z3949⟩,⟨Z942,(R Z1851 u108 108),(R u121 Z2942 121),Z4058⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1225 57),(R Z2196 u59 59),Z3564⟩,⟨Z526,Z1416,(R u57 (R u50 Z2490 50) 57),Z3858⟩,⟨(R Z786 u96 96),(R u65 Z1676 65),(R (R Z2801 u114 114) u126 126),(R Z3977 u63 63)⟩,⟨Z1001,(R Z1901 u69 69),(R u128 Z3245 128),Z4085⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1306,Z2276,Z3617⟩,⟨Z586,(R (R Z1480 u89 89) u125 125),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3898⟩,⟨Z845,Z1746,Z2837,Z4007⟩,⟨Z1045,(R u7 Z1962 7),Z3327,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1060 6),(R u7 Z1977 7),Z3337⟩,⟨Z368,(R Z1317 u89 89),Z2309,Z3661⟩,⟨(R Z602 u5 5),(R u62 Z1488 62),(R (R Z2616 u52 52) u59 59),Z3906⟩,⟨(R u50 Z860 50),Z1773,Z2844,Z4015⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1116 7),Z2060,Z3410⟩,⟨(R u42 Z428 42),(R (R Z1374 u89 89) u123 123),Z2393,Z3778⟩,⟨(R u70 Z667 70),(R u32 Z1537 32),Z2680,Z3932⟩,⟨Z919,Z1828,(R (R Z2884 u52 52) u64 64),Z4039⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1172 32),(R u44 (R u42 Z2119 42) 44),Z3509⟩,⟨Z503,(R u32 Z1393 32),Z2424,Z3827⟩,⟨(R u71 Z727 71),(R (R u32 Z1609 32) u64 64),Z2736,Z3959⟩,⟨(R Z974 u52 52),Z1869,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4065⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1234 57),(R (R Z2220 u108 108) u123 123),Z3574⟩,⟨Z556,Z1428,(R u57 Z2502 57),Z3864⟩,⟨(R u1 Z802 1),Z1687,Z2809,Z3983⟩,⟨Z1019,(R u70 Z1935 70),(R u128 (R u112 Z3296 112) 128),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),(R u71 Z1997 71),Z3373⟩,⟨(R u1 Z379 1),Z1322,(R Z2325 u125 125),Z3689⟩,⟨Z622,(R u62 (R u32 Z1497 32) 62),Z2626,Z3911⟩,⟨Z873,Z1778,Z2849,Z4020⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1139 71),(R u57 (R u42 Z2072 42) 57),Z3458⟩,⟨(R u42 Z440 42),Z1378,(R u112 Z2410 112),Z3784⟩,⟨(R u70 Z679 70),Z1572,Z2690,(R Z3938 u63 63)⟩,⟨Z928,Z1837,Z2908,(R Z4047 u63 63)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1186,(R u42 Z2126 42),Z3517⟩,⟨Z510,Z1403,(R u128 (R u112 Z2469 112) 128),Z3832⟩,⟨Z739,(R (R u32 Z1613 32) u64 64),(R Z2748 u125 125),Z3968⟩,⟨Z985,Z1883,(R (R Z3102 u108 108) u123 123),Z4072⟩⟩,⟨⟨(R u71 Z311 71),Z1270,(R u44 (R u42 Z2226 42) 44),Z3589⟩,⟨(R Z576 u108 108),(R Z1452 u61 61),(R u121 Z2528 121),Z3874⟩,⟨(R u65 Z821 65),(R u50 (R u42 Z1707 42) 50),Z2818,Z3987⟩,⟨Z1032,(R u70 Z1944 70),Z3317,(R Z4112 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4164 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R u71 Z2003 71),Z3382⟩,⟨(R u65 Z396 65),(R Z1345 u59 59),Z2329,Z3710⟩,⟨Z633,Z1513,Z2639,Z3919⟩,⟨(R Z894 u114 114),Z1786,Z2855,Z4027⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1148 71),(R u57 Z2083 57),Z3491⟩,⟨(R Z472 u106 106),(R u32 Z1382 32),(R u112 Z2414 112),Z3801⟩,⟨(R u7 Z701 7),Z1578,(R Z2695 u114 114),Z3946⟩,⟨Z935,(R Z1847 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4053⟩⟩,⟨⟨(R u70 Z275 70),(R Z1214 u96 96),(R (R u42 Z2142 42) u58 58),Z3547⟩,⟨Z521,Z1410,(R u128 (R u112 Z2481 112) 128),Z3839⟩,⟨(R Z761 u48 48),(R u65 Z1670 65),Z2782,Z3972⟩,⟨Z998,Z1892,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z4078⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1292 u58 58),(R u44 (R u42 Z2238 42) 44),Z3614⟩,⟨Z580,(R (R Z1476 u89 89) u125 125),(R Z2537 u114 114),Z3879⟩,⟨(R u65 Z834 65),(R (R Z1743 u106 106) u114 114),Z2834,Z3997⟩,⟨Z1039,(R u70 Z1951 70),Z3321,Z4128⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1103 70),(R Z2033 u48 48),Z3388⟩,⟨(R u65 Z409 65),(R (R Z1370 u89 89) u123 123),(R u62 (R u42 Z2348 42) 62),Z3754⟩,⟨(R u6 Z653 6),(R (R Z1533 u96 96) u126 126),(R Z2645 u123 123),Z3927⟩,⟨Z898,Z1798,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4032⟩⟩,⟨⟨Z189,(R u71 Z1155 71),(R u121 Z2107 121),Z3500⟩,⟨Z486,(R u32 Z1387 32),Z2419,Z3820⟩,⟨(R u71 Z717 71),(R Z1585 u96 96),(R (R Z2721 u54 54) u61 61),Z3950⟩,⟨Z945,Z1852,(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125),Z4059⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1226 57),Z2209,Z3566⟩,⟨Z527,Z1417,(R u57 (R u50 Z2493 50) 57),Z3859⟩,⟨Z792,(R u65 Z1679 65),(R Z2802 u114 114),(R Z3978 u63 63)⟩,⟨Z1002,(R u6 Z1912 6),(R u128 Z3246 128),Z4086⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1307,(R Z2297 u61 61),Z3619⟩,⟨Z590,Z1481,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3901⟩,⟨(R u50 Z849 50),Z1754,Z2838,Z4009⟩,⟨Z1048,(R u7 Z1965 7),Z3328,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1063 6),(R u7 Z1978 7),Z3339⟩,⟨(R u1 Z370 1),(R Z1318 u89 89),Z2315,Z3665⟩,⟨Z610,(R u62 Z1490 62),(R (R Z2618 u52 52) u59 59),Z3907⟩,⟨(R u50 Z863 50),Z1774,Z2845,Z4016⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1118 7),Z2064,Z3434⟩,⟨(R u42 Z431 42),Z1375,Z2395,Z3780⟩,⟨(R u70 Z668 70),(R u32 Z1539 32),Z2681,Z3933⟩,⟨Z921,Z1831,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4043⟩⟩,⟨⟨(R u6 Z259 6),(R u32 Z1174 32),(R u44 (R u42 Z2121 42) 44),Z3510⟩,⟨Z504,(R u32 Z1394 32),Z2425,Z3828⟩,⟨(R u71 Z729 71),(R (R u32 Z1610 32) u64 64),Z2738,Z3960⟩,⟨(R Z976 u52 52),(R Z1874 u5 5),(R u128 Z3089 128),Z4067⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z1235 57),(R (R Z2221 u108 108) u123 123),Z3575⟩,⟨Z561,Z1445,(R u57 Z2505 57),Z3866⟩,⟨(R u1 Z804 1),Z1693,Z2810,Z3984⟩,⟨Z1022,(R u70 Z1938 70),(R u128 (R u112 Z3298 112) 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u71 Z1999 71),Z3375⟩,⟨(R u1 Z385 1),Z1333,(R Z2326 u125 125),Z3690⟩,⟨Z625,(R u62 Z1499 62),Z2627,Z3912⟩,⟨Z876,Z1780,Z2850,Z4022⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1142 71),(R u57 (R u42 Z2074 42) 57),Z3467⟩,⟨Z450,Z1379,(R u112 Z2411 112),Z3786⟩,⟨Z686,Z1573,Z2692,Z3943⟩,⟨Z929,Z1841,(R u57 Z2926 57),Z4048⟩⟩,⟨⟨(R u70 Z271 70),Z1196,(R u44 (R u42 Z2128 42) 44),Z3521⟩,⟨Z513,Z1404,(R u112 Z2470 112),Z3833⟩,⟨(R u32 Z742 32),(R u1 Z1647 1),(R Z2750 u125 125),Z3969⟩,⟨Z986,Z1886,(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),Z4073⟩⟩,⟨⟨(R u71 Z312 71),Z1271,(R u44 (R u42 Z2227 42) 44),Z3591⟩,⟨(R Z577 u108 108),Z1457,(R u121 Z2529 121),Z3875⟩,⟨(R u65 Z824 65),(R u50 (R u42 Z1710 42) 50),Z2819,Z3991⟩,⟨Z1034,(R u70 Z1947 70),Z3318,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4166 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R u71 Z2004 71),Z3384⟩,⟨(R u65 Z399 65),(R Z1347 u59 59),(R u62 (R u42 Z2335 42) 62),Z3719⟩,⟨(R u6 Z635 6),(R (R Z1529 u96 96) u126 126),(R Z2641 u123 123),Z3920⟩,⟨(R Z895 u114 114),Z1789,Z2856,Z4028⟩⟩,⟨⟨Z141,(R u71 Z1150 71),(R u121 Z2102 121),Z3495⟩,⟨(R Z473 u106 106),Z1384,(R u112 Z2415 112),Z3803⟩,⟨(R u7 Z704 7),Z1579,(R Z2696 u114 114),Z3947⟩,⟨Z937,(R Z1849 u108 108),(R u121 Z2932 121),Z4054⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1220 57),Z2170,Z3559⟩,⟨Z522,Z1411,(R u112 (R Z2483 u108 108) 112),Z3841⟩,⟨(R u112 Z772 112),(R u65 Z1673 65),Z2783,Z3973⟩,⟨Z999,Z1895,(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62),Z4080⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1293 u58 58),(R u44 (R u42 Z2239 42) 44),Z3615⟩,⟨Z583,(R (R Z1477 u89 89) u125 125),(R u50 Z2551 50),Z3881⟩,⟨(R u65 Z837 65),(R (R Z1744 u106 106) u114 114),Z2835,Z4003⟩,⟨Z1041,Z1952,Z3323,Z4129⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1105,(R u112 Z2042 112),Z3390⟩,⟨(R u65 Z412 65),(R (R Z1371 u89 89) u123 123),(R u112 Z2357 112),Z3756⟩,⟨Z656,Z1534,(R Z2646 u123 123),Z3928⟩,⟨Z907,Z1799,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4033⟩⟩,⟨⟨Z190,(R u71 Z1156 71),(R u121 Z2109 121),Z3501⟩,⟨Z490,(R u32 Z1388 32),Z2420,Z3823⟩,⟨(R u71 Z720 71),(R u32 Z1589 32),(R (R Z2722 u54 54) u61 61),Z3952⟩,⟨Z947,Z1854,(R u121 Z2976 121),Z4060⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1229 57),Z2214,Z3568⟩,⟨(R u44 Z534 44),Z1421,(R u57 (R u50 Z2496 50) 57),Z3860⟩,⟨(R u1 Z795 1),(R u65 Z1681 65),(R (R Z2805 u114 114) u126 126),Z3979⟩,⟨Z1003,(R u6 Z1918 6),(R u128 Z3247 128),Z4087⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1308,(R Z2299 u61 61),Z3620⟩,⟨Z596,(R u32 Z1482 32),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3902⟩,⟨(R u50 Z852 50),Z1760,Z2839,Z4010⟩,⟨(R Z1051 u69 69),(R u7 Z1967 7),Z3331,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4155,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R u71 Z1991 71),Z3341⟩,⟨(R u1 Z373 1),(R Z1319 u89 89),Z2317,Z3668⟩,⟨Z616,(R u62 (R u32 Z1494 32) 62),Z2623,Z3908⟩,⟨Z866,Z1775,Z2846,Z4017⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1129 7),(R u57 (R u42 Z2067 42) 57),Z3445⟩,⟨Z433,(R u32 Z1376 32),(R (R Z2407 u48 48) u63 63),Z3782⟩,⟨(R u70 Z673 70),(R u32 Z1540 32),Z2682,Z3934⟩,⟨Z925,Z1832,(R u128 Z2890 128),Z4044⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1178 32),(R u42 Z2122 42),Z3512⟩,⟨Z506,Z1395,Z2427,Z3829⟩,⟨(R u71 Z730 71),(R (R u32 Z1611 32) u64 64),Z2745,Z3962⟩,⟨(R Z977 u52 52),(R Z1875 u5 5),Z3093,Z4068⟩⟩,⟨⟨(R u71 Z309 71),Z1237,(R Z2222 u123 123),Z3579⟩,⟨Z570,(R Z1450 u61 61),(R u57 Z2506 57),Z3868⟩,⟨(R u1 Z806 1),(R u50 Z1699 50),Z2812,Z3985⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),(R u128 (R u112 Z3307 112) 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4161 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R u71 Z2000 71),Z3378⟩,⟨(R u1 Z386 1),Z1339,(R Z2327 u125 125),Z3691⟩,⟨(R Z627 u69 69),(R u62 Z1500 62),Z2632,Z3915⟩,⟨Z882,Z1783,Z2853,Z4023⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1144 71),(R u57 Z2076 57),Z3472⟩,⟨Z459,(R u32 Z1380 32),(R u112 Z2412 112),Z3787⟩,⟨(R u7 Z688 7),Z1575,Z2693,Z3944⟩,⟨Z931,Z1844,(R u57 Z2927 57),Z4049⟩⟩,⟨⟨(R u70 Z273 70),Z1202,(R u44 (R u42 Z2130 42) 44),Z3522⟩,⟨Z516,Z1405,(R u128 (R u112 Z2475 112) 128),Z3835⟩,⟨(R u32 Z745 32),(R u1 Z1649 1),(R Z2751 u125 125),Z3970⟩,⟨Z990,Z1889,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),Z4074⟩⟩,⟨⟨(R u71 Z313 71),Z1274,(R u44 Z2231 44),Z3596⟩,⟨(R Z578 u108 108),Z1462,(R u121 Z2531 121),Z3876⟩,⟨(R u65 Z828 65),Z1720,(R Z2832 u63 63),Z3995⟩,⟨Z1035,(R u70 Z1949 70),Z3319,Z4126⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1100 70),Z2005,Z3385⟩,⟨(R u65 Z403 65),Z1353,(R u42 Z2336 42),Z3725⟩,⟨(R u6 Z647 6),(R (R Z1530 u96 96) u126 126),(R Z2642 u123 123),Z3921⟩,⟨(R Z896 u114 114),Z1794,Z2857,Z4029⟩⟩,⟨⟨Z187,(R u71 Z1152 71),(R u121 Z2104 121),Z3496⟩,⟨Z474,Z1385,(R u112 Z2416 112),Z3805⟩,⟨Z709,(R Z1581 u96 96),(R Z2699 u114 114),Z3948⟩,⟨Z939,(R Z1850 u108 108),(R u121 Z2933 121),Z4057⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1223 57),(R u44 Z2179 44),Z3563⟩,⟨Z525,Z1415,Z2488,Z3854⟩,⟨(R u112 Z778 112),(R u65 Z1675 65),(R (R Z2800 u114 114) u126 126),Z3974⟩,⟨Z1000,(R Z1900 u69 69),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),Z4084⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1295 u58 58),(R (R u44 Z2248 44) u48 48),Z3616⟩,⟨Z584,(R (R Z1479 u89 89) u125 125),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3897⟩,⟨(R Z840 u89 89),(R (R Z1745 u106 106) u114 114),Z2836,Z4005⟩,⟨Z1043,Z1958,Z3325,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1110,(R u112 Z2048 112),Z3403⟩,⟨(R Z417 u89 89),(R (R Z1372 u89 89) u123 123),(R u112 Z2359 112),Z3775⟩,⟨(R u70 Z661 70),(R u32 Z1535 32),Z2678,Z3929⟩,⟨Z913,(R u44 Z1810 44),(R (R Z2882 u52 52) u54 54),Z4036⟩⟩,⟨⟨(R u6 Z255 6),Z1158,(R Z2112 u106 106),Z3505⟩,⟨Z493,Z1390,Z2421,Z3825⟩,⟨(R u71 Z723 71),(R u32 Z1592 32),(R (R Z2725 u54 54) u61 61),Z3955⟩,⟨Z951,Z1860,(R (R (R Z2998 u106 106) u114 114) u126 126),(R Z4062 u63 63)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1231 57),(R (R Z2217 u108 108) u123 123),Z3570⟩,⟨Z548,(R Z1426 u96 96),(R u57 (R u50 Z2497 50) 57),Z3861⟩,⟨(R u1 Z798 1),(R u65 Z1682 65),Z2806,Z3980⟩,⟨Z1004,(R u6 Z1920 6),Z3257,(R Z4089 u63 63)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1312,(R Z2301 u61 61),Z3651⟩,⟨Z599,(R u32 Z1483 32),Z2594,Z3903⟩,⟨(R u50 Z854 50),Z1763,Z2840,(R Z4013 u63 63)⟩,⟨(R Z1053 u69 69),(R u7 Z1968 7),Z3333,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
