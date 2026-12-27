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
private def s2468245 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15704342535) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 128106595147973) (lf 7449927759)) (node (node (lf 270353) (lf 126456051843126) (lf 270353) (lf 270353)) (lf 797232803100295312) (lf 14027448521) (lf 3416479)) (node (lf 828750302635278484) (lf 8120639513) (lf 121510733439131) (lf 3391811)) (node (lf 2886000675) (lf 105015911309471) (lf 1612349146651181094) (lf 3539321))) (node (node (node (lf 565253) (lf 13422362641) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 120410416455883) (lf 202317723713584)) (node (node (lf 945840594210685075) (lf 136352864600136) (lf 945840594210685075) (lf 945840594210685075)) (lf 31339638579237) (lf 14430134467) (lf 3326223)) (node (lf 837756402579759250) (lf 1531963) (lf 761885) (lf 3359063)) (node (lf 88253503491431971867082756) (lf 13624713411) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 14027432139) (lf 2007251)) (node (lf 1237015) (lf 1499191) (lf 1761367) (lf 3424553)) (node (lf 14832345237) (lf 4094124085) (lf 122610245099727) (lf 3457381)) (node (lf 56628540137507) (lf 112713432342723) (lf 1630363545429098538) (lf 14362001413))) (node (node (node (lf 253969) (lf 128654135607336) (lf 253969) (lf 253969)) (lf 11745452199) (lf 6375989319) (lf 25502122044)) (node (lf 7896026202252887867526) (lf 3825655861) (lf 712729) (lf 3522869)) (node (lf 14966579355) (lf 103915929829532) (lf 7181492323) (lf 3375473)) (node (lf 8486322021408760414342) (lf 127007486189767) (lf 1080994218401956012) (lf 11274616839)))) (node (node (node (node (lf 1335429) (lf 16643981319) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 128106595131529) (lf 132507192090831)) (node (node (lf 1319057) (lf 109963645616186) (lf 1319057) (lf 1319057)) (lf 3691421747) (lf 16174948557) (lf 3547567)) (node (lf 1269787) (lf 136901614297269) (lf 122610245001371) (lf 3211591)) (node (lf 15235063971) (lf 105015575691422) (lf 128108608643271) (lf 3391869))) (node (node (node (lf 1613957) (lf 14630469649) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 120410416439491) (lf 202317723467824)) (node (node (lf 1946329107) (lf 131955757547606) (lf 1946329107) (lf 1946329107)) (lf 11363464596172608782356) (lf 981902380672499858) (lf 3277083)) (node (lf 2214830101) (lf 11584834534455804051498) (lf 1826911) (lf 3227993)) (node (lf 99517413531813) (lf 14161600707) (lf 128108608430249) (lf 1187973))) (node (node (node (lf 630801) (lf 119856968712216) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 14027432133) (lf 16645005492)) (node (lf 84023517438318590189256710) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 3195179)) (node (lf 4228128799) (lf 4094124077) (lf 1827025) (lf 3408231)) (node (lf 96218610196643) (lf 112163609419908) (lf 131407411962059) (lf 15435874309))) (node (node (node (lf 9961593105864873607174) (lf 102266661453876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 13893198023) (lf 25636487230)) (node (lf 18143619768329) (lf 3825655833) (lf 598041) (lf 3473719)) (node (lf 8191210140627843104918) (lf 516155) (lf 15504007331) (lf 3482023)) (node (lf 10920724719606218145828) (lf 127008023044291) (lf 62129856929895) (lf 12214255623)))) (node (node (node (node (lf 1597575) (lf 11274616849) (lf 1597575) (lf 1597575)) (lf 10994736874783114616866) (lf 1044949476249747592) (lf 131407411994831)) (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 712787) (lf 3244301)) (node (lf 10404368998033204142098) (lf 101716973658265) (lf 999920078253801626) (lf 3195211)) (node (lf 1017906985415508131) (lf 1441185969645944864) (lf 131407143526599) (lf 3506557))) (node (node (node (lf 319495) (lf 15704342545) (lf 319495) (lf 319495)) (lf 4094042157) (lf 981897982156300482) (lf 16175145169)) (node (node (lf 3556974613) (lf 131956025983066) (lf 3556974613) (lf 3556974613)) (lf 103916265447589) (lf 6241804357) (lf 3277089)) (node (lf 85837127663781805736280084) (lf 105016045559963) (lf 6376054863) (lf 3211615)) (node (lf 810742502000967812) (lf 8338874188302428700867) (lf 136904835670185) (lf 11275378728))) (node (node (node (lf 1417361) (lf 136349643374616) (lf 1417361) (lf 1417361)) (lf 3154468903) (lf 15906611405) (lf 16712114361)) (node (lf 100615985504407) (lf 105015777091735) (lf 122609976533143) (lf 3309873)) (node (lf 4228112407) (lf 499765) (lf 1810593) (lf 3359083)) (node (lf 127005338443943) (lf 56630687899719) (lf 1071986469458690218) (lf 16107044869))) (node (node (node (lf 1302663) (lf 126455917625396) (lf 1302663) (lf 1302663)) (lf 3288719401) (lf 16040714439) (lf 2040049)) (node (lf 84626873552489231146975240) (lf 66524279136281) (lf 1794139) (lf 3522875)) (node (lf 10625473221738958618640) (lf 516143) (lf 23891558468) (lf 3424627)) (node (lf 10920724719606218129416) (lf 8486466154191170060422) (lf 62129856897103) (lf 13422362631)))) (node (node (node (node (lf 873787397950718084) (lf 12214255633) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 12175256455500821782594) (lf 1080995317913600174)) (node (node (lf 14161191059) (lf 119860189937736) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 6107619411) (lf 3211535)) (node (lf 102815008776339) (lf 833265998702641304) (lf 761947) (lf 3211601)) (node (lf 3557072931) (lf 4765294659) (lf 1044962122311188646) (lf 3408255))) (node (node (node (lf 1368199) (lf 16643981329) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 5167996997) (lf 811059)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675520925860) (lf 761877) (lf 3211559)) (node (lf 14832345243) (lf 104466222637210) (lf 14967070927) (lf 3514795)) (node (lf 56627600613411) (lf 565315) (lf 1117020816129196200) (lf 12482723845))) (node (node (node (lf 1417373) (lf 109962437656616) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 7449747535) (lf 3113052)) (node (lf 118209782145171) (lf 101167352037526) (lf 122060220711062) (lf 3375413)) (node (lf 10805829783) (lf 4094074909) (lf 843875) (lf 3211631)) (node (lf 127005875298467) (lf 113812943986883) (lf 132507057873101) (lf 1105937))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 7583703081) (lf 62127843434569) (lf 3195139)) (node (lf 88520954929289) (lf 31339638497305) (lf 12765570287955625000986) (lf 3440961)) (node (lf 1335331) (lf 4228341791) (lf 23891312676) (lf 3408249)) (node (lf 128104447402121) (lf 44535120453701) (lf 7449960551) (lf 14630469639))))) (node (node (node (node (node (lf 548899) (lf 15704580202) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 114912455614601) (lf 7449927727)) (node (node (lf 401425) (lf 128655075131446) (lf 401425) (lf 401425)) (lf 1080961229026328720) (lf 132505178595529) (lf 3449251)) (node (lf 828746454143238280) (lf 66524279021593) (lf 121510733373595) (lf 3424579)) (node (lf 3422904355) (lf 105015844192430) (lf 1612345298024710182) (lf 3187075))) (node (node (node (lf 1122437) (lf 13422960712) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 129206509478091) (lf 1657386792661942320)) (node (node (lf 1220629) (lf 119861129461846) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 14430134419) (lf 3277077)) (node (lf 981871590655615122) (lf 34638710399027) (lf 14832853197) (lf 3424599)) (node (lf 95119098552483) (lf 14161584323) (lf 132506789404841) (lf 1105925))) (node (node (node (lf 7379454313395251101828) (lf 102264782405656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 13758980293) (lf 1859795)) (node (lf 30238650343447) (lf 34638307680295) (lf 6376054855) (lf 3457321)) (node (lf 14832607389) (lf 499771) (lf 122610245099679) (lf 3506533)) (node (lf 56628540203047) (lf 918844288368394372) (lf 1630361895557480490) (lf 14362386518))) (node (node (node (lf 385041) (lf 131952670539816) (lf 385041) (lf 385041)) (lf 12819226795) (lf 7449731143) (lf 25502122044)) (node (lf 7896026205551489900678) (lf 31339772813337) (lf 8120885321) (lf 3359031)) (node (lf 12819095703) (lf 1564735) (lf 6913024035) (lf 3408241)) (node (lf 8486322024707362447494) (lf 127008023060679) (lf 130307833036972) (lf 11275395112)))) (node (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 1044949476249747652) (lf 132507192090799)) (node (node (lf 1450129) (lf 117660227125306) (lf 1450129) (lf 1450129)) (lf 3959857203) (lf 16174948553) (lf 3383707)) (node (lf 50029725442067) (lf 101717107875993) (lf 120410684874907) (lf 3227975)) (node (lf 11476983971) (lf 4228358193) (lf 128108608643239) (lf 3416479))) (node (node (node (lf 1105927) (lf 14630920282) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 129206509461699) (lf 16175194345)) (node (node (lf 3556941843) (lf 136353804124246) (lf 3556941843) (lf 3556941843)) (lf 11363446580124630417428) (lf 761939) (lf 3490077)) (node (lf 4093911069) (lf 11584834534455804051482) (lf 6376087639) (lf 3359067)) (node (lf 6641602578041397330052) (lf 15235342531) (lf 136905372803273) (lf 10200743941))) (node (node (node (lf 368669) (lf 126454038577176) (lf 368669) (lf 368669)) (lf 1433647) (lf 15906513101) (lf 2039929)) (node (lf 87421443301523) (lf 11437260579666835849238) (lf 122609976631495) (lf 3309867)) (node (lf 6375612447) (lf 4094124061) (lf 14966988961) (lf 3424615)) (node (lf 100616656707747) (lf 1630279) (lf 131407411765419) (lf 15436128358))) (node (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 14966972619) (lf 25636356158)) (node (lf 2214797335) (lf 8120639543) (lf 991257) (lf 3522871)) (node (lf 1318945) (lf 4228309039) (lf 15772442819) (lf 3539313)) (node (lf 10920688686960707141640) (lf 127008023109831) (lf 7584211051) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 11275477032) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 1044949476249731208) (lf 131407411994799)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 3691405347) (lf 745555) (lf 3293453)) (node (lf 120407194837147) (lf 136901614280873) (lf 990912328639266970) (lf 3293515)) (node (lf 1351717) (lf 1441185969377509408) (lf 131407143297191) (lf 3539325))) (node (node (node (lf 581639) (lf 15704662122) (lf 581639) (lf 581639)) (lf 4094009381) (lf 1053955576194228418) (lf 16175145137)) (node (node (lf 3557007381) (lf 136354072559706) (lf 3557007381) (lf 3557007381)) (lf 103916265447573) (lf 6241804309) (lf 3178789)) (node (lf 10805813403) (lf 103916399583387) (lf 6376054815) (lf 3277151)) (node (lf 810742502202318980) (lf 1613893) (lf 1117024664621465800) (lf 12080021509))) (node (node (node (lf 1679505) (lf 98967321215016) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 8707854109071898132676) (lf 136905641238713)) (node (lf 118208171548823) (lf 105015642742935) (lf 122060220809414) (lf 3162419)) (node (lf 6375596055) (lf 499757) (lf 1712289) (lf 3391851)) (node (lf 127005875314855) (lf 56630687883331) (lf 1071986469458493610) (lf 16107217008))) (node (node (node (lf 1433735) (lf 128654940913716) (lf 1433735) (lf 1433735)) (lf 7583703087) (lf 16040845519) (lf 2031856)) (node (lf 88520954929301) (lf 3825639465) (lf 51133398278171) (lf 3350935)) (node (lf 10805829785) (lf 516127) (lf 23891558436) (lf 3473779)) (node (lf 92919941079177) (lf 8486466157489772093574) (lf 62129856897071) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 12215001142) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 12175328513094859710530) (lf 1080995317645164718)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 6107586627) (lf 3244303)) (node (lf 120407194820755) (lf 1116994424628740264) (lf 6241869901) (lf 3342673)) (node (lf 3020234789) (lf 5033730115) (lf 1071984270166769830) (lf 3441023))) (node (node (node (lf 1630343) (lf 16644186232) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 5436448837) (lf 679987)) (node (node (lf 702645114753925252) (lf 131957099724906) (lf 702645114753925252) (lf 702645114753925252)) (lf 1098981675520925844) (lf 565269) (lf 3227943)) (node (lf 10805813397) (lf 103366643761306) (lf 14967070879) (lf 3375461)) (node (lf 30239724216359) (lf 5167980613) (lf 1117024664621220008) (lf 12483338298))) (node (node (node (lf 1679517) (lf 117659019165736) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 5302214727) (lf 3113020)) (node (lf 118209782210711) (lf 855785096552431766) (lf 999917328870719638) (lf 3391797)) (node (lf 12819112095) (lf 103916399665325) (lf 876643) (lf 3285391)) (node (lf 127005875364007) (lf 118210990497987) (lf 132507057873069) (lf 1187975))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 62127843418185) (lf 3219847)) (node (lf 101715094462601) (lf 66524279119913) (lf 12765561280206010400794) (lf 3473729)) (node (lf 2617548835) (lf 4228309039) (lf 1892455) (lf 3424633)) (node (lf 128104984289445) (lf 5436416071) (lf 61030076833839) (lf 14630838362))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 128106595147913) (lf 110620845065368920025317422)) (node (node (lf 663569) (lf 131953610063926) (lf 663569) (lf 663569)) (lf 1080961229026295952) (lf 14027432137) (lf 3482023)) (node (lf 828750302635278472) (lf 101717107974313) (lf 122610245066955) (lf 3457347)) (node (lf 11208532131) (lf 105015844192414) (lf 1612349146650951718) (lf 3219847))) (node (node (node (lf 1220741) (lf 14362001425) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 120410282221763) (lf 1657386792661942320)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 29140480991253) (lf 14698569923) (lf 3227927)) (node (lf 2214830107) (lf 33539064487979) (lf 14832853149) (lf 3490135)) (node (lf 99517145063587) (lf 15235326147) (lf 136904835915977) (lf 1089543))) (node (node (node (lf 237585) (lf 109961363914776) (lf 237585) (lf 237585)) (lf 15906218149) (lf 14832738507) (lf 16376414418)) (node (lf 47832447000599) (lf 34638307581975) (lf 6376054807) (lf 3522857)) (node (lf 1302559) (lf 33539064504349) (lf 1004422578034032798) (lf 3539301)) (node (lf 88858040197222780681601030) (lf 109964384813188) (lf 131407546245323) (lf 14630469637))) (node (node (node (lf 647185) (lf 136350717116456) (lf 647185) (lf 647185)) (lf 16040452267) (lf 7449862223) (lf 7449862207)) (node (lf 7896026205551422750854) (lf 66524279136309) (lf 8120885273) (lf 3408183)) (node (lf 14966579351) (lf 4228341815) (lf 15772475619) (lf 3441009)) (node (lf 1384489) (lf 118211393151171) (lf 131957301805228) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 10200743953) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 936859236700815496) (lf 132507192058063)) (node (node (lf 1712273) (lf 119859250413626) (lf 1712273) (lf 1712273)) (lf 3557187619) (lf 8855378520966094717072) (lf 3178765)) (node (lf 50031738707987) (lf 136901614297257) (lf 999920078253867210) (lf 3490121)) (node (lf 15235080355) (lf 1441185969646010416) (lf 131407277777095) (lf 3441021))) (node (node (node (lf 73735) (lf 15435874321) (lf 73735) (lf 73735)) (lf 3020251173) (lf 129207314800843) (lf 16175177961)) (node (node (lf 29139004497941) (lf 126458467762266) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 680005) (lf 3522845)) (node (lf 6241394717) (lf 11584834534455803985946) (lf 6376087631) (lf 3391835)) (node (lf 774711505958748292) (lf 14161633475) (lf 136905372803241) (lf 10201636888))) (node (node (node (lf 9887797121271134814212) (lf 128653061865496) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 14832738501) (lf 25233924152)) (node (lf 100615582834835) (lf 11437260579116744491030) (lf 122609976631447) (lf 3326251)) (node (lf 4228112411) (lf 4094074925) (lf 1826977) (lf 3457383)) (node (lf 127004935774371) (lf 56629748359235) (lf 129207851638955) (lf 15704342533))) (node (node (node (lf 1433745) (lf 117659824472116) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 16040714443) (lf 210014103650366)) (node (lf 2214797333) (lf 31339772715033) (lf 8120770585) (lf 3359035)) (node (lf 2214846489) (lf 4228309023) (lf 15772442787) (lf 3359091)) (node (lf 10920724715757726105608) (lf 7896134315035445444742) (lf 62129856929839) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 12080021521) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1663051) (lf 1080995317913796814)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 680003) (lf 3326221)) (node (lf 120407060603027) (lf 136901614280857) (lf 999919527894007962) (lf 3342667)) (node (lf 2751766563) (lf 1441184869865881632) (lf 1071984270166999238) (lf 3359103))) (node (node (node (lf 1122439) (lf 16107044881) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 83417800140907063963435012) (lf 128658296356966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996881045) (lf 5570600981) (lf 3227941)) (node (lf 10537361557) (lf 105015911211163) (lf 12913148743045081579550) (lf 3318163)) (node (lf 1368103) (lf 4899512387) (lf 1117024664621465768) (lf 12080685108))) (node (node (node (lf 1286277) (lf 100066832859176) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 1695823) (lf 16712016057)) (node (lf 118209782161559) (lf 104465954168998) (lf 122060220809366) (lf 3195187)) (node (lf 6375858207) (lf 499741) (lf 122060556337312) (lf 3441003)) (node (lf 100617059360931) (lf 56630687948871) (lf 1062978719843958954) (lf 16643981317))) (node (node (node (lf 1695879) (lf 131953475846196) (lf 1695879) (lf 1695879)) (lf 3288703017) (lf 8781650092566125297862) (lf 3162371)) (node (lf 84122774184073) (lf 3825639449) (lf 52232909905995) (lf 3375425)) (node (lf 10805813401) (lf 4228341815) (lf 195719646969892) (lf 3252619)) (node (lf 128104447402149) (lf 8486466157489704943750) (lf 7584211023) (lf 14362001415)))) (node (node (node (node (lf 172037) (lf 12482723857) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 12175328519692063703115) (lf 1974385)) (node (node (lf 14161207443) (lf 128656283091016) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 6107586579) (lf 3260687)) (node (lf 120409073901723) (lf 1116994424628641944) (lf 6241869853) (lf 3375445)) (node (lf 3557105701) (lf 97322144410151951708749891) (lf 1071983720075411622) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 92369177608216) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 6241787981) (lf 203416228479026)) (node (node (lf 810733704834072708) (lf 136355146301546) (lf 810733704834072708) (lf 810733704834072708)) (lf 1098979476296204436) (lf 6241689621) (lf 3375401)) (node (lf 12684894365) (lf 104466155389082) (lf 14967038159) (lf 3391845)) (node (lf 56628003282983) (lf 598085) (lf 1925227) (lf 13422362629))) (node (node (node (lf 1679533) (lf 119858042454056) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 6375989323) (lf 25502122044)) (node (lf 6715326495144419672198) (lf 104465886920854) (lf 712777) (lf 3424565)) (node (lf 10671579287) (lf 103916399665309) (lf 811075) (lf 3309935)) (node (lf 6715398561535624495238) (lf 127007083520195) (lf 131957302051020) (lf 10200743943))) (node (node (node (lf 927837191354318982) (lf 117659958689846) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 12396576851988690042896) (lf 3227907)) (node (lf 101715631349897) (lf 3825541145) (lf 122610379350171) (lf 3522881)) (node (lf 2885984291) (lf 4228309023) (lf 61029808365607) (lf 3449251)) (node (lf 101716168319113) (lf 5436416069) (lf 7449960527) (lf 15435874311))))) (node (node (node (node (node (lf 1204357) (lf 16107233392) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 128107132035269) (lf 132507192090855)) (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (lf 1080961228892078224) (lf 132505178579145) (lf 3514795)) (node (lf 828750302635262088) (lf 101717107974297) (lf 122610245066907) (lf 3490115)) (node (lf 11476967587) (lf 105015844126878) (lf 13208364209366475784230) (lf 3375485))) (node (node (node (lf 1351813) (lf 14362484822) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 129207314784459) (lf 1657386792661942320)) (node (node (lf 1677893651) (lf 128657222615126) (lf 1677893651) (lf 1677893651)) (lf 11363464596172608782372) (lf 14698569875) (lf 3424537)) (node (lf 1946378261) (lf 34638576115755) (lf 121510666272924) (lf 3178841)) (node (lf 99517413499043) (lf 13624729795) (lf 136904835915945) (lf 1089553))) (node (node (node (lf 368657) (lf 117657945423896) (lf 368657) (lf 368657)) (lf 15906349229) (lf 15906480331) (lf 16712114357)) (node (lf 47832447049751) (lf 11437260579666835947558) (lf 52232641372183) (lf 3162411)) (node (lf 2214846491) (lf 4094124085) (lf 1827037) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 112163408068740) (lf 130307900137643) (lf 14630821978))) (node (node (node (lf 385055) (lf 100067638165556) (lf 385055) (lf 385055)) (lf 12819226791) (lf 16040730831) (lf 25636487262)) (node (lf 1253401) (lf 3825655849) (lf 991305) (lf 3424567)) (node (lf 14966841503) (lf 4228341791) (lf 15504007363) (lf 3457393)) (node (lf 26940786663461) (lf 127007486173379) (lf 1957999) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 10201735192) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 1044945627757707400) (lf 132507192058031)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 1728595) (lf 3195149)) (node (lf 10404224882845128286226) (lf 136901614297241) (lf 999920078253867162) (lf 3162443)) (node (lf 15235113123) (lf 1441185969646010400) (lf 128108608413863) (lf 3473789))) (node (node (node (lf 188423) (lf 15436226662) (lf 188423) (lf 188423)) (lf 3288703013) (lf 129207314768067) (lf 132507057856689)) (node (node (lf 1946361877) (lf 128657491050586) (lf 1946361877) (lf 1946361877)) (lf 11363464596172608667668) (lf 679957) (lf 3178785)) (node (lf 6241624093) (lf 11584825526706189451290) (lf 6376087583) (lf 3490139)) (node (lf 810740302977712260) (lf 15235375299) (lf 132506789159081) (lf 11274616837))) (node (node (node (lf 1286289) (lf 131951596797976) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 15906480325) (lf 16712114409)) (node (lf 118207768879251) (lf 105015777091751) (lf 118211661586583) (lf 3244337)) (node (lf 6375596059) (lf 4094074909) (lf 1810641) (lf 3506535)) (node (lf 100617059377319) (lf 56630151028807) (lf 1071986469458690250) (lf 15704563818))) (node (node (node (lf 1695889) (lf 119858847760436) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 14966972615) (lf 210014103650366)) (node (lf 3825410069) (lf 66524279136297) (lf 1549304248285069336) (lf 3391803)) (node (lf 2214830105) (lf 516151) (lf 1053968771877191842) (lf 3391859)) (node (lf 10920724719606218145800) (lf 8486430125394151096454) (lf 7584211047) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 12080783412) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 50032947060803) (lf 1080995317913796782)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 679955) (lf 3162383)) (node (lf 120409073885339) (lf 136901614182553) (lf 1810525) (lf 3178833)) (node (lf 3020202019) (lf 1597507) (lf 1071984270166999206) (lf 3383707))) (node (node (node (lf 1237127) (lf 16107315312) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 5436448843) (lf 811091)) (node (node (lf 99516071190675) (lf 131956831289446) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 761925) (lf 3309861)) (node (lf 12684861595) (lf 104466222637226) (lf 14967070935) (lf 3342687)) (node (lf 30239321546787) (lf 5167947843) (lf 1080992019110232232) (lf 12214902838))) (node (node (node (lf 1417349) (lf 102265856147496) (lf 1417349) (lf 1417349)) (lf 7449468967) (lf 6376005711) (lf 136905574121656)) (node (lf 118208171532435) (lf 104465954168982) (lf 118211594469526) (lf 3227955)) (node (lf 10805829787) (lf 4094074925) (lf 1859683) (lf 3457387)) (node (lf 127005338427555) (lf 98530627489893313900199942) (lf 1071985919098699946) (lf 16644087928))) (node (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (lf 7583703085) (lf 1712209) (lf 3187075)) (node (lf 101715094462613) (lf 8120639541) (lf 12765570287955625001034) (lf 3408193)) (node (lf 725166411895472272) (lf 4228341807) (lf 195719646969892) (lf 3375481)) (node (lf 101716168335497) (lf 1646665) (lf 7584210991) (lf 14362402902)))) (node (node (node (node (lf 303109) (lf 12483436602) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 113813212455107) (lf 202317723713616)) (node (node (lf 14161240211) (lf 131954818023496) (lf 14161240211) (lf 14161240211)) (lf 33538930286643) (lf 14698602707) (lf 3293455)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 761933) (lf 3424597)) (node (lf 3557138469) (lf 13356277955) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 6198790635083801870468) (lf 98966247473176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 6241755205) (lf 2007267)) (node (node (lf 810733705035423876) (lf 136355548954736) (lf 810733705035423876) (lf 810733705035423876)) (lf 1098981675319459988) (lf 1531274456344330260) (lf 3408169)) (node (lf 12684861589) (lf 1548349) (lf 14967038111) (lf 3424613)) (node (lf 56628540153895) (lf 630853) (lf 1630363545429098570) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 126455112319016) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040468655) (lf 7449731147) (lf 25502122044)) (node (lf 7895918115861830975622) (lf 1515577) (lf 991319) (lf 3473717)) (node (lf 12819095707) (lf 103916332482716) (lf 811043) (lf 3342703)) (node (lf 8486285992611741450374) (lf 118211393167559) (lf 131957302050988) (lf 10201653272))) (node (node (node (lf 139273) (lf 119858981978166) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 14027448525) (lf 3350935)) (node (lf 720660063086346376) (lf 8120639529) (lf 121510733439179) (lf 3547567)) (node (lf 3422855203) (lf 105015911309487) (lf 1612349146651181126) (lf 3473785)) (node (lf 128104447385737) (lf 12101424440460528091144) (lf 7449960495) (lf 15436144742))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230617582f710cd 0x81a461c2ff10a9 0x35426b48c5807a 0x23260e68598918f) (w 0x232e1d283a10b9d 0x1964466c6830f19 0x234634c8068919f 0x1a433c87850d31)) (q (w 0x10a41d848d3800a 0x235e1f184d291ab 0x19a246cc3510cb5 0x1e0c38b48db86ea) (w 0x1e5c37148dd8d2e 0x2386163877711bf 0x13433a87830d19 0x2cc472c00511c7))) (q (q (w 0x15ac2b6801891cf 0x15ac21785d491d3 0x19d633a800491d7 0x1a3a476c6770156) (w 0x1a64347c04d0cf6 0x23be13381908d33 0x175c123844700bd 0x67c47148f18ba2)) (q (w 0x19e400248e3800a 0x23d62b2864491e7 0x23de34086db0551 0x1d0247cc0c50591) (w 0x1dfc2b888fb8d0a 0x23fe1dc857091fb 0x1d32480c11f0a1d 0x1e2c3bc49038ed2)))) (q (q (q (w 0x144a483c73d120b 0x15a400c4909888e 0x2436135807c9217 0x1e1c3a8c7970ea1) (w 0x156c46c85bf121f 0x244e2ad85be9223 0x170248ac6470c89 0x88c2eb49178ab6)) (q (w 0x2436238890c9233 0x19ec33c855d0009 0x24762ac85729237 0x1d1a48fc3bd0ae9) (w 0xd1c15349218f2e 0x190c26b49238516 0x24961f185a50b32 0x1b6a493c30905b1))) (q (q (w 0x1dd43854905920a 0x24a63be879a8e17 0x1a1c386492b8e46 0x1bb634586ec8d0f) (w 0x1dfa35dc7750d75 0x15642ba470d8ed2 0x24be4908776925b 0x1ddc498c7970f29)) (q (w 0x15d447d86de9267 0x195a36fc5590556 0xb6249ac6470626 0x1a243704937860a) (w 0x24e62f385968dc3 0x1352386c70d0d85 0x14a4335493b8a52 0x24fe29f84d4927b))))) (q (q (q (q (w 0x1de44a0c78b0f11 0x25161f484da9287 0x251e2a0842d0a29 0x19724a4c6850d85) (w 0xc2416b494b8686 0x1a2c3b08620929b 0x24cc335494f8f2a 0x19ac23286689267)) (q (w 0x254e2d8893492a3 0x2556341877b0c99 0x255e3bd877d0df1 0x1a2c4acc7770c99) (w 0x19a44aec79512b7 0x25864ae866a92bf 0x1bd24b1c6830ef5 0x13624b2c6e30f2e))) (q (q (w 0x24a4334496787c6 0x25ae3c5873c92d3 0x199a4b6c53709a9 0x1e2c36d495d92ba) (w 0x25be22c86668db7 0x1f24b8c6db0ded 0xf8c2ca497384ce 0x25de0e9859692eb)) (q (w 0x25e62ac85ef0b01 0x15fa4bdc5590b05 0x25fe2f7897d8ab2 0x24b24c0c8cd0db9) (w 0x19724c1c021003e 0x24c439d49859302 0x1b063be86c0930f 0x1b124c4c6010ccd)))) (q (q (q (w 0x1d1c4bd46c58d12 0xcf24acc9590d16 0x260c3e4498b823e 0x25b624f896c931b) (w 0x1a824c7c9870ccd 0x1cdc350c0690cfe 0x25be22b896e8e6f 0x15fa4c8c3430cb5)) (q (w 0x114a4c9c56107a2 0x1a143ce499588fe 0x1cea3a0c7410cd2 0x191c32b49979242) (w 0x1c824cdc3151333 0x1df439147218f2e 0x26761b7866a8e47 0x1e1a4cfc78d11b1))) (q (q (w 0x268e32c89a19262 0xdbc33449a58cd6 0x26a62a68104934f 0x16724d5c1d905b1) (w 0xf7c26c49ad836a 0x72c16c49af8a7a 0x26ce0e482069363 0x19324dac5e70ccd)) (q (w 0x1a1636186850efe 0xf1a361c3e10b29 0x183c0ee49b7889a 0x5c1f485950b32) (w 0x26ee0eb85969373 0x127c29349bd8c1e 0x27060e98208937f 0x270e1d08443078d)))))) (q (q (q (q (q (w 0x1d72387c7830e1d 0x1a4302869f0e6a 0x251e24f89468ebb 0x15c44e2c8cf0e7d) (w 0x272605882a8938f 0x19d24e5c3510cb9 0xef42b846758cee 0x1dee467877a8cef)) (q (w 0x2472346c68d0099 0xa2c40f48cf8326 0x273e14482c8939b 0x1b3420c867f0e29) (w 0x1a6634c80688cff 0x19ee33d83b911e5 0x15c233cc7850cf1 0x25a437346cd8ab6))) (q (q (w 0xefc2b848f3858e 0x160a4e9c55b13a3 0xd9416449d5837e 0x15c24ecc0c513af) (w 0x17e42c049db8776 0x21c186820a93bb 0xc2415c49df8116 0x2336466873e93c3)) (q (w 0x196a4f1c1e70c41 0x1cfc2b949e5919a 0x27a63c689e78d06 0x1bf24f5c5f90afd) (w 0x10cc28a46898d12 0x27b62ad85728dfb 0x1de4340873d0ae5 0x27c60ec859893df)))) (q (q (q (w 0xb624f9c1d90b39 0xd8c33549f5861a 0x27e62f5866693ef 0x18824fdc5e70c69) (w 0x27c09149fd84f2 0x2806270880e93ff 0x209a501c4dd1045 0x9e40f74a0589be)) (q (w 0x28260ce82ae940f 0x4144074a0b86a2 0x22404382df0602 0x1ea42b3890a941b) (w 0x542b7490b8fb6 0x1db431e4a0f8026 0x7042c0476d8d16 0x36405d4a118ab2))) (q (q (w 0x284e02787a901aa 0x173a50ac4eb101d 0x1df43a54a178aca 0x208a50dc79b1433) (w 0x1df43734a1d89d2 0xb1c50fc79b0dcf 0x1042510c36f133a 0x23404383e30b4a)) (q (w 0x1a0c3cd86669447 0xce440f46838e96 0x289e0ce891c944b 0xa9a514ca0f0c89) (w 0x15b448c4a2b8512 0x28b60ce82a69233 0x21c06a830f0209 0x25543c64a2f8112))))) (q (q (q (q (w 0x1932518c65d12ab 0x2684333477b8ef6 0x268432e4a338cb2 0x28de30d85ce946b) (w 0x1a2e34587870cb1 0x1e5451cc7970ec1 0x27562ac89d48f2b 0x28ee34087890cb1)) (q (w 0x272a345c68b0e8d 0x1932340c6810f12 0xd1c32e4a3d85ee 0x26164c282a6947f) (w 0x15c2487c90f0b81 0x47c37e4a418766 0x1d342bf46fd802a 0x1a6c034474d8ed2))) (q (q (w 0x4c00b84a88d37 0x290e1b486688953 0x28923b3c7690ecd 0x15fa512c36306d2) (w 0x7342cb4a458bde 0x199c4948770948f 0x14c29349298c7a 0x29144174527809e)) (q (w 0x1dea522c5571216 0x292640d851705d6 0x292426a80d51429 0x2926293849f0a8e) (w 0x1cf4525c5590ced 0x23a4113473d8f16 0x15944194a4d831e 0x293e2f785eb105e)))) (q (q (q (w 0x206a528c5cd0679 0x1baa529c80f01aa 0x1b9c16446eb8dfe 0x256c3714a558f1a) (w 0x1f6c52646e38596 0x256e03680510f52 0x25fa524ca49104d 0x2914322468b8d16)) (q (w 0x272c3c6877d0e96 0xeac0c4856e948b 0xaf4322890b11d2 0x1f6c52288170612) (w 0x204a474c3cb0f52 0xabc505819313be 0x272c3c6877d0dba 0x205c1a880b105ea))) (q (q (w 0x20dc474864f0c8e 0x19c406c8a13101e 0x145c26a84d3145e 0x20ec293849f0a8e) (w 0x2952474c8271492 0x277e14489cb05c2 0x20dc24f8a4f0c89 0x29164d186689417)) (q (w 0x277c40b86471416 0x206c28b867106de 0x127c26a80c111d2 0x209c524883b0a4e) (w 0x173428a45278a8e 0x1d363a6879c91d3 0x1cfa353c77d0d4d 0x27a432c49df8efa))))))) (q (q (q (q (q (q (w 0x187c51d876293d3 0x149c2d28a029417 0x1c7e3be871e9477 0xf1a524c4dd0a4d) (w 0x208c208841307ba 0x21c3d480531492 0x1a2a51dca3b011a 0x20dc293851707a2)) (q (w 0x15c2524ca3b105e 0x10343be83b30e7e 0x1a2c32c83cb0f1a 0x20dc52488230ab2) (w 0x23404385170ce2 0x18a239fca3b105e 0x137c2934a3b84f2 0x15fc4cb85709493))) (q (q (w 0x29361d08432932f 0x22d234bc7830d2d 0x10ca52bc5590ab6 0x29662878511075a) (w 0x296e145828910f1 0x18f24b9c03912e5 0xd94163476f8ede 0x297e1738a5d8522)) (q (w 0x2ea530c3431121 0x298e15e82b9027e 0xa9a532c167070d 0xe044864905920a) (w 0xcec1c089fe94cf 0xe324ffc645066e 0x1d2a534c27906d2 0x16162c2874b92d2)))) (q (q (q (w 0x25a631c874d0cd1 0x19aa4f8c56913e1 0x29b61be8a6b8a66 0xe0e1c280770705) (w 0xcaa1c2c1d905b9 0xb52537c29106ea 0x27c5144a7183a6 0x177402e85de813f)) (q (w 0xcdc09b88f08bbb 0x25043b145df867a 0x1602539c6210cb6 0x17642e74a758ab2) (w 0x1d1e51c874694ef 0x191251cc33f0cb5 0x127c26a4a79893e 0x29f6225840c94f7))) (q (q (w 0x1a253fc223066d 0x17e433348dd91ba 0x1e2c3c4865a9503 0x196a541c33f0f13) (w 0xf42094a859342 0x2a2601e8104950f 0x237623e85f711b9 0x6c2545c18b066d)) (q (w 0x4d405e4a8d830e 0x88419b4a8f812e 0x2a4e1e584d89523 0x1de233cc6790009) (w 0x1cd43494a958f12 0x95c1634693809a 0x108c2e74a9784b2 0x1a5e34b80688847))))) (q (q (q (q (w 0x2a662ec85db00bd 0x1d4a54dc1610671 0x1df436e47538f16 0x41a54ec2a70dbb) (w 0x14a42aa4a9f807a 0x2a8e1f1840a9543 0x134a3abc7690ead 0x10b423a4aa5893e)) (q (w 0x2aa601e8410954f 0x10b42b286110b9d 0xfe61fc861e9557 0x16723cac7950cd1) (w 0x1741b04aad87d6 0x270e01489c2955f 0x2a3a526c4431499 0x9c0d54a8f804a))) (q (q (w 0x6be01381ae8357 0x6c20d6c0270359 0xa41e441b1804e 0xf0e01483c28793) (w 0x77a1e3c029078d 0xe40f041df8072 0x6ce01381b283c3 0x2fa141c08b0505)) (q (w 0xdc07240bf804a 0x77601c81dc81cb 0x3820f1c03903c5 0xdc07140e1806e) (w 0x37e01b80de81c7 0x243206ec03701b9 0xd4020490d8076 0xfe01a803e8083)))) (q (q (q (w 0xa1a0bbc08902ed 0x22c14242878116 0x22e0458280850b 0x2ea05ec0250179) (w 0x23424640bb804a 0x10e01a80428503 0xfba1e2c0290789 0xec1f943ef8076)) (q (w 0xfc601d83f087e7 0xfd21f6c03b07d9 0xa44db43f58076 0x26de11b8a8c891b) (w 0x11f205ac01d0169 0xcc1eb447d810a 0x71601881c487af 0x6820e3c031038d))) (q (q (w 0x2040b841a1803e 0x9ee041827a82e3 0x26f2064c02f0191 0xc5c54449bd8ad2) (w 0x299e01d8a669513 0x1bf22f4c5e91325 0x444dc46fd894e 0x265e2ac89969327)) (q (w 0x132002c67d0009 0x1a54026467d8d22 0x1a4634e8068809b 0x4c2034c69f00d1) (w 0x1ab409846958d56 0x1a7636b829a8263 0xa6a34fc6d30535 0x1c1c1ce429b8daa)))))) (q (q (q (q (q (w 0x1ab6381839c8d57 0xe72369c7010739 0x1dcc31e439d8e0a 0x18f63b8863c8dab) (w 0x1c921cec7690739 0x1ce439746d78e72 0x1a5639c86948e03 0x1bc2355c7390d55)) (q (w 0x1bfc09846f18dfe 0x1bfe3cb872a8263 0x1cb2377c78b0ddd 0x1e2c36947038f16) (w 0x1c163c5876e8da7 0x18f2356c77d0d59 0x1e0c363463d8efa 0x1a7e3c1869e8d8f))) (q (q (w 0x1c42364c7850d91 0x1e1414d47078f0a 0x1a963ba86a48537 0x1ca235ac7750d69) (w 0x1dd400247118eea 0x1a763ba869c800b 0x1c4a348c75b0d21 0x1cd403447138e6a)) (q (w 0x136379804c80d3 0x6201bc0370031 0x1e8c00c407580ea 0xae01580188de7) (w 0x6201ac0350031 0xec00c40398072 0x1c603880188077 0x62039c0730031)))) (q (q (q (w 0x1f6c00c47258fb2 0x1cae3fd80188e53 0x62396c7ef0031 0x1ffc00c472f8fc6) (w 0x1ce63ef80188e6b 0x623adc7e70031 0x200c00c47698fe6 0x1dc640580188edf)) (q (w 0x623b9c7eb0031 0x201c00c47758fee 0x36006807c8033 0x1f2007c00f00f9) (w 0x8c02040118022 0xfe011803e8083 0x26da021c0230085 0x6c379407d804e))) (q (q (w 0xae3d2802a8de7 0x1c9201ac0230069 0x1ea439447258f4e 0x1cae3e3872a8e53) (w 0x1cba396c7bb0e59 0x1f2c39a472f8f62 0x1ce63d687388e6b 0x1da23adc7b50eb5)) (q (w 0x1f3c3b747698f7e 0x1dc63eb87708edf 0x1dd23b9c7b70ee5 0x1f4c00c47758f86) (w 0x1df62b389928033 0xe323c1c19b1239 0x6fc163878592ca 0x1e2e148836505ce))))) (q (q (q (q (w 0x175a0d5c2370355 0xec211dc5cf0476 0xb9c1c64797885e 0xbcc51647a386ca) (w 0x169432b47a98516 0xaec12181ac8f77 0x67449147c7857a 0x20fc18788668f9f)) (q (w 0x6ae0c381aa8fb3 0x1f6e2e7823b0bc9 0x1f7e01d80390b39 0x196a3f1c05b0241) (w 0x36416b47e79302 0x15ac2b680188fd7 0x1f3e3e788668fdf 0x1fce17e82e71081))) (q (q (w 0x1fcc42a82e91079 0x10e04380428fef 0x1fee32281890571 0x37a3ffc5670b29) (w 0x18b42e7480382ca 0x15b432248078c56 0x9c01282bc9017 0x264e1ba866a92cb)) (q (w 0x15c24dbc99d10f1 0x58409049b994ae 0x22144fc8882945b 0xda43354a8d9326) (w 0x27724dbc9b71563 0x11bc1fa49dd8ac2 0x213c51d883c9567 0x210c4c98840956b)))) (q (q (q (w 0x38e0b280e2956f 0x2ae601d803709ad 0x11ac2eb823b0449 0x2a642e74abb80f6) (w 0x88c54c85d0957b 0x2b060eb859c957f 0x2b0e13282690321 0xbc617882ef1079)) (q (w 0xbc442a83031081 0x2b1611185de85e3 0x2b1e1b283430719 0x2b2655c83ab09ad) (w 0xb1a565c2150ba5 0xd043d44acd8522 0x214c17288548f53 0xbbc17d8866959f))) (q (q (w 0x2b463268acf959e 0x2b4e17f82f710a5 0x1e6256ac5591149 0x1a9434d4ad78e0a) (w 0x2b6614587048d4b 0x1caa3c5c2790f15 0x20ac008800d001e 0x2b6e17d864c9057)) (q (w 0x2b761bc83770d31 0x24a256fc47107d9 0x1e82494c5610bf2 0x1c3c3464ae18d12) (w 0x2b960df89dc95c7 0x2572573c0d505ad 0x35426a4ae98bf2 0x20b43fe869895d7)))))))) (q (q (q (q (q (q (q (w 0xde61bc866a95db 0x2582577cad30c99 0x2bce1b48af185fe 0x19d224ec49d0009) (w 0x15d257ac495092e 0x12d61558637096a 0x293257bc6070b29 0x6742bc4af988d6)) (q (w 0x44006803895f7 0x2bfe248863c95fb 0x2c062b682190ba1 0x15e2581c55b114d) (w 0x1a940644b05877a 0x143a064c2c9152e 0x156c45e46a58212 0x1fc04181f0960f))) (q (q (w 0x7641f58afc83e3 0x2c2e1f184d69613 0x30449d4b0d81aa 0x1b943cc82c90cd6) (w 0x2c3e0c582249277 0x2c4624a84970cf1 0x25d248dc55f1235 0x17ac43a4b138b42)) (q (w 0x17bc4384b1590e6 0x127c5754b1790ea 0x2c6e05982ac9633 0x40a58ec0ab0559) (w 0x17e445c4b1f81aa 0x2c8e00787709643 0x19aa592c00f0e5d 0x3c3ad4b279342)))) (q (q (q (w 0x205e40b800d0022 0x23860df88e10c99 0x275a594c3490cb5 0x75416a4b2b8522) (w 0xc40ce81ec965b 0x76c2ce41ed805a 0x1ac634886b0965f 0x187a598c1610a25)) (q (w 0x129c3224b3388f6 0x2cc6598850c966b 0x2cde1cf84010785 0x18f259cca2d0a25) (w 0x16944ba4b3b8ab2 0x2cfe1a3865a967b 0x18041e7874d1311 0x1d364c082a8879f))) (q (q (w 0x28fa5a0c2f91391 0xd1c54249819302 0x67458e891a9687 0x2d16542866a963b) (w 0xf0a358c6b102e1 0x16025a3c3a10886 0x24722b1c5630372 0x195a4f1c97913c6)) (q (w 0x109c1404b498b3e 0x2d36570866a9697 0x1a325a7c3bf15f5 0xd1458d48ed91da) (w 0x13438d43458516 0x1584382471b88fa 0x2d462f586689637 0x7c25a9c64109a5))))) (q (q (q (q (w 0xef43664b55833a 0xddc2fb866896af 0x214041862686ef 0x1b5647d86d496b3) (w 0x2d6e366898713f1 0x2d7629f853d15f9 0x14d25afc19d13d9 0x2d860a987378e6e)) (q (w 0x27225b1c9df16bd 0x1bc43c949c985ea 0x1e1c37f84f68de3 0x2d9e29888aa96cb) (w 0x2da604280830c51 0x25bc1de871908f9 0xd1c3c44b6b8d1e 0x2c7658e88d096db))) (q (q (w 0x1b742bc84bb0559 0x67432d878d13be 0x216a5b7c3470516 0x8b41084b7189be) (w 0x246c31e4b7382fa 0xd1405581110926 0x1aa43658b73055a 0x53c348806911a2)) (q (w 0x1b7437683290656 0x17ac59f878d0f0e 0x19ac1bb866912a2 0x20441a3828b1686) (w 0x218c1b487e10f5e 0x124c27c411196de 0x2d0e2968666868b 0x26225b9c6070b2d)))) (q (q (q (w 0x4401b4b758a5a 0xc341034b77801e 0x5544684b7983a6 0x1dba5bec46116f7) (w 0x3725bfc5670ad2 0x1d1c3104b8182ba 0x17bc12a824d12f2 0x1d944ef8a4a8e8f)) (q (w 0x1a3c5be4b8396b2 0xeec097874716fb 0x196432d86690466 0x24c448e85711306) (w 0x1d8c3b089df1282 0xcc2f785590eca 0xeec1fd861e8777 0xeee2f78b830bde))) (q (q (w 0x277c3b383f90ae1 0xeec333879b0f3a 0x6821ddc5ef0ab2 0x4bc34986b711b2) (w 0x2d64119817b087e 0x25e44f186590cb6 0x1d9c48e85711306 0x1e744ef8a191282)) (q (w 0x17bc2ac879b0f32 0x118421d847c87f3 0x196421e847c87f7 0xfec2b888fb0f1e) (w 0x2d6430f86970e2e 0x19a43a381550ab2 0x199c23083bb0066 0x2df21ddc5ef07f2)))))) (q (q (q (q (q (w 0xc2416a43fb8066 0x1d1e25b86588d6f 0x277c4a087618ae2 0x15641dd87650ec6) (w 0x4bc1198b6a8777 0x247432d8b590c3e 0x10fc4b589410eca 0x1a2c3a48a190042)) (q (w 0xfe41dd857f132e 0x1c121ddc5590bde 0x196a1fcc55f051a 0x159457b468b86ae) (w 0x238e0cc88e292f3 0x278e2af828d0c79 0x14540a1844500bd 0x15c257bc6410a1e))) (q (q (w 0xe0406f4b6b8daa 0xc2449382d5012a 0x2e0e31c82a696fb 0x2e164ef86dd0ae6) (w 0xd541a9843d0e35 0xe5238dc65b0cb2 0x2d7a5c3c35502de 0x1d8a36ac55b0daa)) (q (w 0x2e2e4fe8b8992d6 0x2e362ad85eb0ae2 0xdbc1448a5511b1 0x2e3e0ce8b8494ab) (w 0x83a5c8c35105e6 0x15520c0c2510302 0x8e419e425182ae 0x23dc3724b938672)))) (q (q (q (w 0x2e5638286e491ef 0x1e345cbc9df0ae1 0x2e6e1cf83f49733 0x234a5cec48b0821) (w 0x1e1a5cfc3d307aa 0xee44724ba18eda 0x2e960598ba3877e 0x165c2ce85a507d9)) (q (w 0x2ea61dd8734974f 0x196a3d1c2790f45 0x1f9c1544bab8f1a 0x2eb60b585548fcf) (w 0x625d7c2df0cad 0x8c58f4ba99752 0x17bc5394bb1804a 0x2ed65c8872e9767))) (q (q (w 0xa0a36fc19d0dbd 0x9c103820b04b6 0x19d25dbc0570046 0x24ea5dcc55d0abe) (w 0x137c3e14bbb8f12 0x1ccc26f85348f87 0x2ec43ba47338d22 0x6744f7864c977b)) (q (w 0x2efe245841293df 0xb1a5e0c64d0ee1 0x3fc3d64bc386de 0x304012802301d6) (w 0x8842e840eb82d6 0xdec54b8668978b 0x2f264a088d8978f 0x9ce1398a970c41))))) (q (q (q (q (w 0x4ae1c9812b0719 0xcf2075c0eb071d 0x172e08e85150b96 0x9c15b82df0ef5) (w 0xe6c20c4bcb804a 0x2f3e28f8658979b 0x16bc0148023177d 0x2f4621f8658977f)) (q (w 0x54c3354bd395f6 0xdf61be82c917ab 0x245a5ebc5fd0d2d 0x16945d44bd98bd6) (w 0x2f7636e899e97b7 0xb845efc3510fcd 0x2c43db8be18512 0x2f963c689ca97c7))) (q (q (w 0x2f9e33589510e6d 0x3925f4c5a70cad 0x1c081810702b2 0x1cb25f5c0250046) (w 0xb240b183650672 0x1c06080e502ba 0xa24170800b0012 0x1dc2396c7b70982)) (q (w 0x2c004800709be 0x2fbe1a8838c97db 0x6ec16386e70df2 0xa24170836b04e2) (w 0x2fac18b872f0f6e 0x2f8c3d68bed0982 0xdae0058009000e 0x14642958b271395)))) (q (q (q (w 0xb1c0f38bee964f 0x1b743738689054e 0xb843cd87a117df 0x2fc61a8836f0512) (w 0x5ac1c78bc90ded 0x94011872d01fe 0x1edc1b7835105c2 0x1c12396cbe30f5a)) (q (w 0x6c37286db163a 0x1cb43d387a506a2 0xd845f8895114da 0xa7402b805506de) (w 0x1cbc24887b70512 0x2fb42608beb062e 0x240038be30f5a 0xe2202ac36b0016))) (q (q (w 0x1aec0e3405784d6 0x1cb613085d086d7 0x322536cbc90dc9 0x19a44a8837d011e) (w 0x1bd436e89310552 0x3fc0b5838f0df2 0xdbc53682c90182 0x1e9c3d280250046)) (q (w 0x1543db828905c2 0x1561a88be30f5a 0x15fa340c6810ded 0x88419e4b1d88c2) (w 0x8be117838c97c7 0xe3413c86710fa5 0xafc189833f0e5e 0x9c3e9c647057a))))))) (q (q (q (q (q (q (w 0x940058009000e 0x3aa5f5c0550f6a 0x9401382bf067e 0x1edc16480550f6a) (w 0x1da4585877481d7 0x156427384df0f96 0x2400384930e0a 0x25b43e14bed8016)) (q (w 0x19343bc8bed0e56 0x19043db82c90182 0x3ac00380090016 0x3ac5f587d681d7) (w 0x1cae28c865c81d7 0x1dd449284e90f7d 0x1ce40df80c50f96 0xaf418983150e5e))) (q (q (w 0x2400380270c8e 0x1543da80250016 0xb1c0da82c90182 0x1be44b18bc10f6e) (w 0x2c004800701d6 0x19343e987d6818b 0x1b9c37586f90f02 0x240038027018a)) (q (w 0x1543da80250016 0x259432387d6818b 0x1ed43db82df05d6 0x31606280eb80aa) (w 0x3123dfc36f0f6d 0x2faa062c7b706de 0x1a2432687d70f7e 0x3ac3c6879312c6)))) (q (q (q (w 0x191c5e587708f7f 0x1efc32e833f057e 0x1543da8025004e 0x1f0e003800b0012) (w 0xd4c33e88ff0009 0x19343bc896b0cb6 0x9c15f86470ee2 0x1e9c3d280250036)) (q (w 0xa4c14a863901d6 0x1f0c3df851f0a42 0x1543da87b7018a 0x28e400380090016) (w 0x2a54326401b8f7e 0xa5424b870480ab 0x3ae1478704818b 0x196c3d2c9410ded))) (q (q (w 0x29ca3dbc38d0f4f 0x1d223dfc27906a2 0x155c2c083371506 0x1f4e13381de8f87) (w 0xa0a492c0d512d9 0x52c335496584ba 0x11cc2e741498292 0x169c5bc4a838a1a)) (q (w 0x6c011802716f3 0x9c32382bc9783 0x14ac3354027804a 0x2fae1b986989797) (w 0x1f2c3c68bc11769 0x2400383bb11b2 0x25625dac0190016 0x6d44ac4bc18796))))) (q (q (q (q (w 0x2fce2fc866897db 0x1cb60ef82690e59 0xaba5fac3bb0031 0x19aa056c359015a) (w 0x25ac5134bf78a5e 0x2fee2a184d497f3 0x196a5fec15d01bd 0x184c5e24bff86a6)) (q (w 0x26044914c018aca 0x1c3388bb49247 0x1eb24c0c00b0012 0x1c27484dd177a) (w 0x2ed600d800b0012 0x2ede5df85b1176d 0x1cbc3268bf90ef1 0x137c3ba8bb10616))) (q (q (w 0x1dc427587ad0036 0x2c00480071302 0x13642a5840c9763 0x3fc5d887cb07c6) (w 0x1da43d6877501aa 0x1dc427384eb09be 0x2c00480071302 0x6c01480250046)) (q (w 0xbcc5db87b08053 0xbdc3eb8bb50ed2 0x24003802905be 0x2c7c3ba40298016) (w 0x1dc427584df0f5a 0x2c0048007004e 0x1ed400d80250046 0x13ac39c40238052)))) (q (q (q (w 0x8c18483070ee2 0x2400380290f6a 0xb5a003c01b0016 0xa34155400981b6) (w 0x654472400b8332 0xee4471401b8336 0x1f7c39a4023877e 0x2dea012c5e70bde)) (q (w 0x2414326402788ae 0x92014c2e50512 0x4dc0904025800e 0x1eb629586668a97) (w 0x23c23d8c4e30ed1 0x1c02f47b5800e 0x1f2e0038a6280bf 0x177a3ebc0071531))) (q (q (w 0x1c56445df800e 0x1f7e00387de91c7 0x2ae201dc0070075 0x1c01c48e5800e) (w 0x1d600380748073 0x1c201bc007006d 0x1c55e4071800e 0x1ce003807291e3)) (q (w 0x2afa482c0071589 0x1c57e4981800e 0x2a660038b0894c7 0x2d7255cc00716ed) (w 0x1c57b4abd800e 0xaf404c87ca800f 0xb640b180de957f 0xb841634ac585aa)))))) (q (q (q (q (q (w 0x3439c4ac98512 0x2bde407800f0022 0x26b257ec09d1005 0x241c36649ad8bce) (w 0x76401d49078c9a 0x2c262cb859507ba 0x2c7e010801f0af1 0x3c00680110ee5)) (q (w 0x7442cb4b5d9036 0x1b745c1857496ef 0x183c55e4b7b93be 0xe943ff84d30b32) (w 0x12345d8c0170942 0x16841f1848b1546 0x96c31a4bb59036 0x11d25dbc60f0b36))) (q (q (w 0x13625dec60d0a7a 0x2d7429f855502b2 0x270c2278bb7177a 0x2a8c5da8bb1078e) (w 0x122c2d0881b07c6 0x2ec6099812082b3 0x12725dac1330245 0x50c02f449b8936)) (q (w 0x1c043cf449d88a2 0xd8c084866f068a 0xfa337c3370676 0x24d2380c313062a) (w 0x23bc2ef479f8b4e 0x17162b685c5048a 0x17a477c24700bd 0x23ba5dbc35b06ba)))) (q (q (q (w 0x23be15e82b9027e 0x2ea5dec2230ba9 0x1f4c16b4bbf802a 0x2b944484bf985b2) (w 0xd0c43c4ae590f2 0x10445cd84129807 0x2340448aa09737 0x27de4fb82dc9543)) (q (w 0x41c082809501c9 0x27604e8644980b 0x301e24c8ad71795 0x199a604c11f0a25) (w 0x25fc4174a4f949e 0x104c20685890796 0xf1a4bfc08d010e 0x1e745274c0b874a))) (q (q (w 0x1cfc550897f1206 0x293a4bfc0531816 0x23404485550a52 0x15c439d89310e7e) (w 0x25fc4118557077a 0x25fc338883692ff 0x293e3d2838e92ff 0x2a8647d878f11b1)) (q (w 0x20ea606c5190cb1 0x27da607c97f09ce 0x6fc3bb881b1262 0x204c0ef864d12b2) (w 0xf2c26885af141a 0x20dc605840d0826 0x15942b6882f0776 0x234043806d00a6))))) (q (q (q (q (w 0x20ec26f88270a52 0x2734494405392fe 0x205c1b0882f0676 0x3fc05b8b0b151e) (w 0x1bc0098227019e 0x1b40358051009e 0x209c3218089010e 0x20cc4bf883b09be)) (q (w 0xcfc337881e9253 0x1e644a0865d1296 0x256c41785f90cce 0x13ac40789291216) (w 0x20ec41984930a32 0x1bc29b882b12fe 0x209c294806d00d6 0x14c4bf883b09be))) (q (q (w 0x14c607882280a7 0x19be28d865880a7 0x23404480530aa9 0x20ce08f833a80a7) (w 0x25fc41d8a4900a5 0x242e0b6838e80a7 0x1f2a494c3ab07dd 0x209a4adc2bd012a)) (q (w 0xbac506830114a6 0x1e6c4b1864d09be 0x155429b8a0492ff 0x14324e6c08d0112) (w 0xdbc47c49f7885e 0x28362f58a42940b 0x115e22b84650c3d 0x2872524c3530719)))) (q (q (q (w 0x20dc1dd882f1446 0x209c50a883b0ce2 0xeec417480f901e 0xdc43018668905f) (w 0x24062538900942b 0x1e3250ec0b1055d 0x2812511c8d91722 0x2c41a8828911ee)) (q (w 0x12943224a5385d2 0x203e500880e981f 0xb2a500c18b0679 0x42419c4c1185d6) (w 0x252c1a2833f103e 0xe2441585190e56 0x1ac0378a2f0a6e 0x203c2aa852900da))) (q (q (w 0x304e044873f011a 0xc5432387bb1405 0x305618786569407 0x41c08280950179) (w 0x305e0448087009e 0x206c4098bf11339 0x205c60b830f062e 0x204e036806b00de)) (q (w 0x304e38189411825 0x304c4138a03105d 0x19c441b866b0f32 0x2342aa85291026) (w 0x20be044880f0e7e 0x129419e818b0e51 0xb542a286450a0e 0xda440d881f145e))))))))) (q (q (q (q (q (q (q (q (w 0x2dc417836306de 0x204c18a8647020e 0x1bc39f85550a52 0x234044808700d6) (w 0x12fa029c80f00a6 0x1e6c206871f0766 0x206c273899d1046 0x4140518a1309a2)) (q (w 0x2340448087020e 0x151629484df104e 0x1ca6029897f1075 0x3fc1b08a8f1449) (w 0x19ac40d80d5060e 0x124c2a28729133a 0x155441585290a32 0x137c4138527139a))) (q (q (w 0x1ac028804f00de 0x234044808700da 0x13e029883b101e 0xd54028c5210cb9) (w 0x1ae091833880a7 0x1b61a882890551 0x257a037c12d071d 0xfba043c36f05d6)) (q (w 0x1e544fe4089874e 0x1602293c5eb011b 0xdbc2ac81bf0e96 0x1ca617f864c8a8b) (w 0xae239fc1850359 0x196c2b9833f0326 0xc3c06f47958ab6 0x204e1b9866a901f)))) (q (q (q (w 0x1a3a118c23104f5 0x28d4334481b86a6 0xf8c2d08978903f 0x19a412a8a749047) (w 0x5ec2b948278c06 0x6143e5482f8abe 0x93413d48378026 0xb52126c38f072a)) (q (w 0x88c2e8483b8396 0x25e60c381ac92bf 0xd0c4c887a50f45 0x24e60da893892ff) (w 0xaf24e6c36f1591 0xd0c3d14a038622 0x2c417182a89427 0x28be1a387e6944b))) (q (q (w 0x1f2c4ad801317f1 0x35418382d89827 0x28ae1708a2a982f 0x25ca531c00f14c5) (w 0x3c3ef4973809e 0x3066027800d0022 0x30625fec09b17f9 0x4439a46c38d86)) (q (w 0x306e027800f001a 0x2e025bfc56516fd 0x11a40444b818136 0x2c3e1308b0e8113) (w 0x2b025dec56d1779 0x2140134ac18ad2 0x238e32188e2804f 0x2aea4f5c56113d5))))) (q (q (q (q (w 0x1f245764abb88e6 0x27be17d89ee95db 0x2e7a52ac2e114a9 0x7c0114b9f8066) (w 0x6e00f801a8047 0x7e30a807b0c2d 0x1856027813500bd 0x281230bc5bd1371)) (q (w 0x2e4442f49b985d2 0xe401b82dc940b 0x298e0278a62983b 0x298a60fc0db09a9) (w 0xf41044c2184d2 0x30960b1890c9847 0x103c2088449078d 0x23de47b88f8984f))) (q (q (w 0x77a47cc3df16a5 0x30a6186833d0316 0x177a615c13f06c1 0x30b6027863f0442) (w 0x271a617c1cf05a9 0x15642b84c31877a 0x13c0068ab89867 0x21c4525886a986b)) (q (w 0x30de04d81209497 0x30e617082f310a9 0x215a3e7c7cf10a9 0x2e8432c4c3b833a) (w 0x275e17089d6987b 0x10ca61fc3e316a5 0xa444334c41888a 0xf444cb4c4390d2)))) (q (q (q (w 0x1232623c3bd188b 0x20fa624c411073e 0x19c443a4c4b89c2 0x313e43883bb189b) (w 0xc944344c518c8e 0xcfc31e8c53866e 0x21cc5ec865b0ab6 0x9ac307861310ea)) (q (w 0x21bc29d881704ca 0x25043a986590a32 0x3144333879b0f32 0x191c24885e708e6) (w 0x25cc19b4c518a52 0x21a42cb85390a76 0x83419285a510de 0x2f64435833f0a32))) (q (q (w 0x1d4c5ab865b0cb2 0x1e644ef863d1282 0x18fc2ad89f90f36 0x165a192c6470a52) (w 0x2f6631f82610c9e 0x315631f81d70321 0x142419d899110d1 0x196c19f8bd90bae)) (q (w 0x14e429d88170c7e 0x2ac44344bd98c8e 0x24c43358363185a 0x14ec40b8bd90f0e) (w 0x2f6632385290a72 0x12fc09384e10169 0x1c1c20d80010772 0x1a4446884350d46)))))) (q (q (q (q (q (w 0x17d420a814d0fb6 0x199c27b84f904b2 0x1c7c49886ff0cd6 0x146432c878d0f0e) (w 0xc944398bd910de 0x20543f2863f10ea 0x191c62885290922 0x96422f875c816b)) (q (w 0x1bfc335866709ee 0x19c405a41279262 0xc962fc8544816b 0x2ac221ac9411321) (w 0x1a8e4c8845f9342 0x2d632380b5189d 0x47c02f85c500e5 0x13c2178427022e))) (q (q (w 0xcfc1068c528ebb 0x25043a9865b0b86 0x156c3cd87990c7a 0x17e44cb4bd98c8e) (w 0x19ac0a884c8989f 0x8a402f41518a66 0x314e0c1821098a3 0xcda47fc9df11fd)) (q (w 0x17441358ac30486 0x17c3ad821f0eba 0x10b4213842f102e 0x47c08b811d0c7e) (w 0xe2c3124c57809e 0x19a44fc85310e36 0x196c4358b3d10da 0x1e3c3ce876316ae)))) (q (q (q (w 0x1d543ab875313be 0x17ac40a87b30c7e 0x14344374c598c8e 0x191c32085170a32) (w 0xdbc4bb886698b7 0x17ac33489fd10a6 0x24c431f864f0c8e 0x19643c787870ece)) (q (w 0x3164489841518b6 0x14dc43649778bd6 0x316628c80b510de 0x21ac62ec3bd138e) (w 0x317e323855b0b4a 0x3176323855b18b9 0x2cf4630c0b510d9 0x191c31f8c5d10d6))) (q (q (w 0xeec438497792ee 0x25dc632c64718c7 0x102c1d989c692ef 0x1864236846718b6) (w 0x156c31f859904d2 0x25dc30e801f0b4a 0x31441074c678b7a 0x143436481370a46)) (q (w 0x21bc4688337067a 0xc9c295853110d2 0x199c0a884150306 0x24c448989170cd2) (w 0x1e3c3c387230eae 0x190432c8c3d0f1a 0x179c2ad88150fca 0x13c323849112ee))))) (q (q (q (q (w 0x196c40d88d0826f 0x199c3c781550a62 0x244c5ec87570cd2 0x147c2908c5b082a) (w 0x92c132826b026e 0x319c1e584710c32 0x1f9461f886d0922 0x7c2f388150f66)) (q (w 0x191c2de89770c3a 0x54620a8912826f 0x1cec4e3875118b6 0x4dc43583bd16ae) (w 0x25dc2f386470ab6 0x143c0af8816826f 0x316c437846d0497 0x191c32085170a32))) (q (q (w 0xf8c630432784d6 0x9a462e859910d6 0x11cc00f861918be 0x18fc30e8977026e) (w 0x21b209bc5bd0c8e 0x206e32380b50a7e 0x165a48bc64718b1 0x14f440b497783b6)) (q (w 0x191c05a881b10da 0x191c09b8c4c816b 0x206e274883e826f 0x81a4cbc3bd132d) (w 0x26844c84bd9839a 0x21a462cca4318a3 0x317e10685c098bb 0x30b4630c36910d1)))) (q (q (q (w 0x24c43358363016a 0x4dc43986590f0e 0x245e32389170a52 0xb5a045c2350115) (w 0x21d2633c16502ce 0x182c634c8710776 0x26844ce4c6b8c26 0x31ac05a4c6d8cb2)) (q (w 0x191c09b8873122e 0x245e1938a32816b 0x143c4c8811d10d1 0x14643cc886f1282) (w 0x1904636899d0a2e 0x1c2637c647016a 0x10bc0ae811b070a 0x146462d886f0a1e))) (q (q (w 0x4dc43986410a2e 0x29c2638c0b50c8e 0x27f44298c73861a 0x31c432c878f0ece) (w 0x245c32383bb10e2 0x184440b8c6f10ce 0x179c05a83bb10e2 0x191c09b887318d6)) (q (w 0x312e625886c922f 0x316c43784690495 0x191c32085170a32 0x165413389a5016a) (w 0x245c31f864f0b2e 0x2ec2125c36318ca 0x25b42aa815d0136 0xa04327859507da))))))) (q (q (q (q (q (q (w 0x2696320850f0c7e 0x315c5d8c6a310d1 0x146462d886f0a1e 0x4dc43986410a2e) (w 0x2ec2637c647016a 0x32c0384bb18c8e 0xfa441f881718eb 0x13545a984e907d6)) (q (w 0x30b43208b3d10d6 0x319405a8bb1120a 0x245c323813710e6 0x31de027863f0496) (w 0x46441f817302d1 0x205c03884e10182 0xf2c1f083dd0992 0x137443585a50b2a))) (q (q (w 0x241463b886d0922 0x1e343918bb1185a 0x31941258c6f0cb2 0x4dc439863f122e) (w 0x4660278647016a 0x19a41df88dd1475 0x5a40518363097e 0x1f94320811b0142)) (q (w 0x1e3438f80b5102a 0x1e1c498878f0ece 0x191c42981730cb2 0x2f432881008497) (w 0x174421385e500b2 0x92c01d818b0bae 0x187409b88731512 0x5cc1ee859707ee)))) (q (q (q (w 0x16942ca83e1102e 0x191c1dd88710c7e 0xdd414882cc8497 0x219c48282cd90d2) (w 0x58c06580d10076 0x4dc43988170496 0x6d432c878d0dce 0x16541ee83e10b2e)) (q (w 0xeec438863f0b4a 0x219a065c04f0c8e 0x99c0ed85df059a 0x165c0da80cb04c2) (w 0x1b9c09b88730c7e 0x21c42d286590f1a 0x32e02786470776 0xd8c63086410b95))) (q (q (w 0x31ac3088669102e 0x21c443780cb0bce 0xeec29585310a66 0x124405a813710e6) (w 0x131432c87871262 0x191c270883f0232 0x32e32384dd10d6 0x31c44338c5111b5)) (q (w 0x179c6358327102e 0x143c62b8869085a 0x4dc43986410a2e 0x2d462d851910de) (w 0x23fc002424b8c8e 0x1a6c31c82970532 0x24c437683770656 0xda41a1878d0f0e))))) (q (q (q (q (w 0x20543d987e51322 0x14cc29888690212 0x19042878c570232 0x21bc09b887318b6) (w 0x32c05a85170a32 0x10bc4d240cb8c8e 0x316c437842d084e 0x4dc43985170a32)) (q (w 0x315208cc0b50c8e 0xfa455c88e5043e 0x20fc06780d307d6 0x13a40c984d516a6) (w 0x19643c689df160a 0x2d409b88730c82 0x13c32380cb10da 0x21bc62b850e859b))) (q (q (w 0x145c28c8c5b0232 0x18fc59e886b059a 0x2d409b88730c82 0x191c065886d0c3a) (w 0xb34435411998ca 0x21b405a8c3f0496 0x318c08c86470196 0xc5c54f40b58c8e)) (q (w 0x46614c867a8197 0x28209bc5250a1d 0x44c09b424b82c6 0x191c05a8c4c8227) (w 0x4de06b8070816b 0x21b2166c4e710d5 0x13ac41f432789be 0xd5403786628b97)))) (q (q (q (w 0x1e0434487791282 0xd4c13b838c80df 0x198e4aa899084ef 0x21ca33dc5af1845) (w 0x45c19d48dd8bf2 0x245e0ae8c3691ff 0x26961f6801501bd 0x165a59ec07700f6)) (q (w 0x44c02f4bb18b4e 0x892089c04f084e 0x173c2e9856d04c6 0x173c1328224986f) (w 0x286c53a4c3f8baa 0xc2404a87c6989b 0x2a6a62ac013124e 0x30942cb4a9b82ce))) (q (q (w 0x309602782d90b32 0x2c9602780111649 0x1cba62bc5a50815 0x264262dc5670ad2) (w 0x91415b47a58f4a 0x13c5db4c61848e 0x318e1758662976f 0x2c8a071c4d101c5)) (q (w 0x2b9a591c04f0022 0x90c0d84c658616 0x3c01d859a98d7 0x13c531800d0022) (w 0x18341f0859a98df 0x13c3da4c718b42 0x17e027805e8f6b 0x102486c04f1219)))))) (q (q (q (q (q (w 0x13c01f4041809e 0x1f5e02787d6807f 0x299a2efc04f0bbd 0x13c0084a67809e) (w 0x36027800c8023 0x23c2007c04f001d 0x13c48248f1809e 0x26060278980920b)) (q (w 0x2ae254cc04f1531 0x13c55e4ab9809e 0x1e0278006957b 0x1c02477c04f11dd) (w 0x13c24e4701809e 0x13e02785c4893b 0x322e2c64311ad 0x2b3a63bc6090c16))) (q (q (w 0xcda567c2df057a 0x6dc5e14c79842e 0x8ba63dc2e70526 0x243c32d422f8466) (w 0x111c2f2490f8ab6 0x190c48c85d1048e 0x87e10f800e98fb 0x2b7e2cb8adf0b31)) (q (w 0x246a63fc1a50571 0x1a0c4ee4c81821a 0x2f243cc46838bf2 0x2132642c6691907) (w 0xbac4204c878602 0xc3432b4c898602 0x25c41534c8b8b62 0x129c39a42a7871a)))) (q (q (q (w 0x8ec5874971894a 0x3212646c6430bae 0x17a2bec36f0afa 0x143c2868117084e) (w 0x18cc3168248991f 0x324e28c84fa9923 0xb6264ac9af12e5 0x2e415d4c9783a6)) (q (w 0x2f5e2ff8bd69933 0x174c2e7818f0449 0x326e13e8634844b 0x14ec0894c9d8c16) (w 0x11d44e1840c8227 0x250c4a54c9f8902 0x32862d4859a9287 0x328e2cb81db0d85))) (q (q (w 0xda652c0590359 0x1552653c5690ace 0x4f40a182818502 0x16c09d82808287) (w 0x32a61828c2e8503 0x824103823d0505 0x11d422483b09957 0x190c26d441f883e)) (q (w 0x32b66378c190b12 0x1dd2657c305192d 0x32c6008800d001e 0xea09ec13d02ed) (w 0x32ce1f483eb001a 0x29c265ac27914e5 0x317c19b4cb7860a 0x32e635a867c98bf))))) (q (q (q (q (w 0x32ee306860f1869 0x32f630986111869 0x136a65fcca70b39 0x3a660c0d90946) (w 0x330e239816704d6 0x1662662c3e90b39 0xe046564cc79842 0x32b61f58a6706fe)) (q (w 0x2112664c351071d 0xda665c4eb09ce 0xea666cca7198a 0x73c16d4ccf87d2) (w 0x334e378832a99a3 0x328266acb8b16bd 0x34c61a4ca187c6 0x336631f82bc99af))) (q (q (w 0x236266dc2990ed9 0x2f624aac2f712aa 0x182c61a4bd9834a 0x17ec2c04cdd8c12) (w 0x12944fb45fb837a 0x29d4497864c93ef 0x337e28c88ac925f 0xcf2670c2670711)) (q (w 0x23fa671c16302ba 0x11442e748ff976e 0x17ac5bf873499cb 0x11d2012c0250bde) (w 0xf1c1e284490802 0x238614488e099cf 0x1432674c6cd114d 0x261c2b84ceb8a72)))) (q (q (q (w 0x15e2677c66b19db 0x11d2678c79b13be 0x14e4679cbbd003e 0xf1422484010b4a) (w 0x19cc00b83c71386 0x22dc1e8889e99eb 0x33e62b4864499ef 0x22ec4548cf7189d)) (q (w 0xc4c15c4c4f916e 0x31fe1898c7e99f7 0x339a67ec1bf0d05 0x5c67a89c30c56) (w 0x2c8445e4ce78a72 0x2fcc4c386169643 0x22f267ac8bd1172 0x6744304cff8d9a))) (q (q (w 0x34062ba861710e6 0x14e42884d0394ae 0x5c1e3805b0242 0x339c03c89c30026) (w 0x341620084d299cf 0x22a2683c4911115 0x4ec05e4d098922 0x21aa05ec103020a)) (q (w 0x21c443688730bd2 0x17a64b58d028277 0x224a685c1350241 0x98c0c84d0d8776) (w 0x1442687c00f12e6 0x343c688c16702be 0x344e00b83c49a1f 0x345639d89310cd5)))))))) (q (q (q (q (q (q (q (w 0x15d268bc4df19e9 0xd8c52b85291a2a 0x14442e78ac10326 0x4c007812104d6) (w 0x270c688805b1a1e 0x100400b83b3078e 0x1742687cce71a26 0x210a689c26b04c6)) (q (w 0x2ce42864d1989d6 0x190c1e389c300b6 0x2ce600b80131a1e 0x1dfc68b872910b5) (w 0x33d452b857511f6 0x343c2d786729a1f 0x22dc5c688b49a2f 0xeec5f988ba9a37))) (q (q (w 0x346e68d885e9a3b 0x15d439d89311a3a 0x345c2d885ab14ae 0x9ac0c88ac10326) (w 0x190c24f800f12e6 0x1444286811d066a 0x193268bcbbd06c6 0x13844284d1d9912)) (q (w 0x295c6774d1f9156 0x3c56085291a43 0x100468b81671986 0xecc4e183c5177a) (w 0x2ce4673801706c6 0x339e10e81909673 0x19543fd4d1784ce 0x10041cf83c49a47)))) (q (q (q (w 0x16c02e835e9a4b 0x101c22483c89a4f 0xf2400a87e28893 0x17a43bc4d29878a) (w 0x22722f4cad30c9a 0xeec45f4d2b89ce 0x129425380729a5b 0x37c68581069a5f)) (q (w 0x193416f82d90136 0x14dc2a6879b12c6 0x33d429483830cd6 0xecc2d085ab06c6) (w 0x1dc694840904ce 0x34ce2d28d209a63 0x14a41b183b30ce6 0x144c28680771a52))) (q (q (w 0x32fa694c9c31a5e 0x14a469084d70136 0x342e04b8d0a997f 0x144c2868d311a51) (w 0x34a64e18b391a5e 0x4400687e3078d 0x129425380748fc7 0x270c68883869a63)) (q (w 0x193c3224d299a52 0x258c3268cfe9a6b 0x33fe68a866b0f36 0xb7c0218c050fed) (w 0x137c27388969a2b 0x34542d18cf51a6f 0x34d429b854d19fe 0x137c5834d158a52))))) (q (q (q (q (w 0x19ac3cd89df19d2 0x16746904d3999de 0x32fc69c4d218a52 0xecc6904cbf8a52) (w 0x221a690c3a51a4a 0x1ca69cc2f705c2 0x144c286811f1a42 0xd8c13582671a5e)) (q (w 0x348669489c31672 0x1dc469dc4df1961 0x1434252849f1a62 0x34fe4e18d3d9202) (w 0x16bc67f82ff1649 0x440068b23078a 0xecc69f85290a72 0xb6416f89069a83))) (q (q (w 0xdc3b880390ede 0x241e480850d094a 0x343b78b5b0031 0x350e29485390022) (w 0xd8c1d98d41120e 0x2c92483c9c31a22 0xf1467f85af05de 0x440068b2316ba)) (q (w 0xecc69f85290a72 0x34fc6a18d3c9a7f 0x34441b183b3120e 0xe9469a49079386) (w 0x241c2d583c5094a 0x34f659c8d291a42 0x12945edcbdb0789 0x34fe4e189010a1a)))) (q (q (q (w 0x47c329803717f1 0x426a0c5130c8a 0x3400c4d438a72 0xecc69983c49a8b) (w 0x34f469f8d430a52 0x344459c8363120e 0x241e6908d291386 0x37a690c3110575)) (q (w 0xf9401d4d298136 0x344724d3381b2 0x21c269ec5410022 0x30ec43448dd91ba) (w 0x29341d080749877 0x158456b8bf29a7f 0x2b5e50d89ea8ac3 0x351e4548cf70991))) (q (q (w 0x3526445811110d9 0x34ce26a8d331549 0x34ea6a5c6191831 0x2b9442b4d4d8a72) (w 0x25426b4ae5911e 0x30262538c089a9f 0x1432235c00d08d6 0x1dd269fc9011a7e)) (q (w 0x2fca6a8c77109be 0x2b2c61b4d539436 0x17461f4d5584d6 0x4428983c70c86) (w 0x30da6abc9c30fc6 0x2aec2398c0b00ba 0x35546ab8d310a1a 0x22e255dc9c31a22)))))) (q (q (q (q (q (w 0x2aec4834c379a5a 0x129c2874abb9672 0x34f2696c15f00e2 0xcd42ea4d3d893e) (w 0x355628685110c86 0x355e13588cb00e5 0x174c32183350a25 0x169430d4d598b9e)) (q (w 0x14dc6a84d5b8b56 0x441e280751ab6 0x35546ab8d5908e6 0x2ce44e18d111812) (w 0x1932483cabb120e 0x2fc443a4abb85d6 0x48259cc88510c6 0x5428a813902be))) (q (q (w 0x270c483848d094a 0x355e52b89c68273 0x2daa6acc4df114d 0x151c09c4b6b8522) (w 0x293428a4139920e 0x1c26adc07902be 0x35760b1815f0142 0xaf26afc4730021)) (q (w 0x137c4234d61860e 0x6440394d6389d6 0x4ee09d88749acb 0x2ea6b3c3050579) (w 0x35a615f82b9060e 0x30d26b5c52500bd 0x10b430d4d6d82c6 0x86c6b7c5d10baa)))) (q (q (q (w 0x12344834d719a26 0x23f647e864c9ae7 0x22d443088e11105 0x356e0b38d5a91c3) (w 0x241a6bac5af0785 0x64c6874d778a8e 0x23ac3228b531922 0x149419a833100be)) (q (w 0xd8c1d98d770a2a 0xe7c2d783a5094a 0x168409c8d730742 0x3246483844d0792) (w 0x19a26bbc21b0ba9 0x9242f3819319e2 0xdfc0088285193e 0x27142bc428586c6))) (q (q (w 0xe2412e82490326 0xcc419a85a9050a 0x17c6ab84a50a2a 0x145c1d985470a4a) (w 0x1024648839f0742 0x356c483844d0792 0xa1609c8d73094a 0xcd428a81671abd)) (q (w 0x12942ea8d131196 0xa14465c3a50742 0x11d2142c1391ae6 0x145c6ab44758a72) (w 0x11341d983c90b4a 0x35cc4658285120e 0x17e445d41398272 0x17ac45a4285916e))))) (q (q (q (q (w 0x482142c2850bde 0xda444848cb801a 0x22541b48cf4920f 0xf0c226850c9923) (w 0xd0c53743c3968e 0x1f3e37786db0f9e 0x123464fc9c30a19 0x356e366888299e3)) (q (w 0x356c1ba86cd1121 0x25ac498866b06eb 0x219a6afc7790eee 0xb726b9c2eb1a72) (w 0x2ae60068ab914c6 0xdd26bcc1db05b9 0x33fc326877912d6 0x264c4c386cc9af7))) (q (q (w 0x35f644a88bd110e 0x241c3bc896b0c2d 0x2b4a483ccff0c9a 0x35fe48382df056e) (w 0x342c00981ad1a4e 0x17402d8529145a 0x14e452683c70a26 0x36061d9848d0a76)) (q (w 0x22e430b85f9131d 0xecc2948d81117a 0x33c41e285a10b5e 0x19142c582dc931f) (w 0x360e0b08d0a9b03 0x361628882510241 0xb5401b81d51869 0xb7c4834d8785ae)))) (q (q (q (w 0x14ec29c8d871922 0xdd468749078a52 0xae43cd819313be 0x2b4416f8d27136e) (w 0x221a568cd5f1af6 0x241c568889516d6 0x295c02d8d850a52 0xb541838afc920f)) (q (w 0x16bc4834ad185ba 0xf1422489c30b42 0x127c253848d078e 0xecc4c78641091e) (w 0x296c62149078272 0x6b468582be931f 0x270c02e8d270a26 0x2c3c16e4a5b878e))) (q (q (w 0x28b448b8c770ba6 0x174286851302c2 0x5861e389c300b6 0x2d1c2dc8607142d) (w 0x14346c18512942f 0x241c09c8160961f 0x18f43e78d0682c3 0x40c3cd87990fee)) (q (w 0x296c18d898f136e 0x245c2ab856d09ae 0x2c3c2e785290212 0x270c02d850d0a26) (w 0x5842008409078e 0x24ba18dc907142e 0x2c8c5ae82ff037e 0x31dc3048b251836))))))) (q (q (q (q (q (q (w 0x168418d85e70c16 0x5860b08907142e 0x58418dc9c31661 0x18fc4e185ce82c3) (w 0xb742a28b5c8803 0x308466e8b251836 0x179c3058c770c12 0x16840b0831b0802)) (q (w 0x5864838139142e 0x12340b085af0789 0x15b410f85d082c3 0x190c4e188068637) (w 0x21e20b0c90702c2 0x2b3c6bd440186de 0x4c6c081ad1afa 0x2c3c2948a2d122e))) (q (q (w 0x16c02e850d0a26 0xecc24683c71386 0x1f3e0b081390b6a 0x241e1428ced0ccd) (w 0x1434289809f1459 0xf144e1805b0b52 0x261c1ba409f878e 0x261e1dd888486eb)) (q (w 0x27e3e7848d013d 0x35ec16f810305e1 0x14e44658d791afa 0x2c3c59889170a52) (w 0x270c02d850d0a26 0x16d409c83b3078e 0x16ee0b085bb0812 0xb5416e830b1a51)))) (q (q (q (w 0xdd433347cf839e 0x32a452b828519de 0xf1432487e30b52 0x1f3c55c43758766) (w 0x29341ba85128fc7 0x33c4294853b0a72 0x4e404f848d0b76 0x137c674409f82c2)) (q (w 0x1e6c56889df1afa 0x179c56186670366 0x352c6978ac103ae 0x3614294853b0a72) (w 0x129c24f86430b6a 0x3614294890686eb 0x1741ba85a914ae 0x11244e18d2500b6))) (q (q (w 0x129c24683c7078a 0x58409c83b3013e 0x2cc410f8c3e813f 0xf1c4e1805d0baa) (w 0xdd62b28aab091a 0x6422ddc1a30321 0x85610a80730392 0x3460d800f17e9)) (q (w 0x1ddc49886669197 0x223c4c98880942f 0x22144c9889294b7 0x285c4988a5b0bde) (w 0x9842ce4a178eee 0xdd61ba809e94b7 0x2aae2e782650ba9 0x193416f81031ac5))))) (q (q (q (q (w 0x2c3c48b87cf142e 0xf1c4e1805b0a26 0x30dc46584090a52 0x14dc1ba85b30b6a) (w 0x123409c8cf10a72 0x101c128416182c2 0x58429d83c30a1e 0x11cc2884161891a)) (q (w 0x3612128c121043e 0x94612883758a76 0x1742e785d5187e 0xf1c22489c300b6) (w 0x58432184a7091a 0x2d6c442409f813e 0x25401b41619106 0x306456087de880f))) (q (q (w 0x16ce14887048813 0x361a50bc291110d 0x32e40d04ab9860a 0x2d1e0ea82dc959f) (w 0xcbc19582530421 0xcbe6b18d1e8423 0xb745318b470071 0x30846b2861a968f)) (q (w 0x10b46754b6b8ba2 0x310e10f819097eb 0x224a541c42d1505 0x5742884c7793f2) (w 0xda44474cb982ca 0x33ae0ea8a6299d3 0x33b6448811110e5 0x33be449811110e9)))) (q (q (q (w 0x2242678c4a7168d 0x2222546ca8d18ee 0x14dc2864c7786d2 0xd444344d0f893e) (w 0x272c4344d1f8686 0x297a694c65d0686 0xbfc5b84a5f837e 0x222a6b1c64d1abf)) (q (w 0x250c6b14d6589be 0x252c4d08a429287 0x117e22f894a9af7 0xafc15c83150175) (w 0x19140c487c69afb 0x21c26c0c309057a 0x2c3a3d4c85f0f52 0x360e6be82bf094e))) (q (q (w 0x28de5558a83146d 0x21a444885ef19a9 0x362642b888f1126 0x21c4429878b10cd) (w 0x3624088834310ea 0x14e413688ca8f17 0x17541ba8d85003e 0x6b40c381850026)) (q (w 0x349c14386471b06 0x270c1e3805d00b6 0x6240d64d85891a 0x349c6c286471b06) (w 0x270c224848d0272 0x16ac1e3805d00b6 0x27c1e285a50b62 0x356c46d8ae49b07)))))) (q (q (q (q (q (w 0x1e1c4ef8a191262 0x129c6c34ae58f1a 0x245c28885130a72 0x361632a82d71972) (w 0x30fc2ea84a704a1 0x1e2a128ca370b9e 0x1e6c4db478b9b0a 0x143424885290c7a)) (q (w 0x343c2ab86431a92 0x36143c5898f04a2 0x270c224848d0272 0x16ac1e3805d00b6) (w 0x27c1e285a50b62 0x76c16a409f9b06 0x1b323c5c65504a3 0x17bc2a24a3793be))) (q (q (w 0x32e665c80de987f 0x35262e78aab0c35 0x22926c1cbbd00ea 0x3a6c2c89b09c6) (w 0x17ac4424ce799ce 0x362e69782269b13 0x232a6c6c4df1149 0x14426c7cce70392)) (q (w 0x5826c8c11d0a76 0x143465f852906de 0x724321833d1572 0x11d44658d8f043a) (w 0x2ea45de81a5003e 0x112460483b30b6a 0x4e44e18d911a4a 0x2ef46a84161813e)))) (q (q (q (w 0x64423a8cea9573 0x364428883330c56 0x141c5008ad0997f 0x221a500cd0f197e) (w 0x32fe67a8ad186de 0x216c453832510f9 0x209c34c4325914a 0x32fc26f832499d7)) (q (w 0x35a45008c1c864b 0x30246878641064a 0x339c0ea83249403 0x143429c8d51001e) (w 0x36446878c091402 0x112455c805b1a4a 0x343c0b083c50b5e 0x4e44e18c09078e))) (q (q (w 0xc92500c3b3013e 0x61c19b82b105aa 0x32e260ec1ad0e7e 0xc946c382dd060e) (w 0x15bc286818d0a72 0x2ae460e8a010c86 0x343c6c881610b5e 0x4e44e18c090766)) (q (w 0xf1c02e809f078a 0x3c0ea8ce682c3 0x28064f28616864b 0x58455cc5a10ce5) (w 0x62c2ce4161878a 0x16043c48748983b 0xa1468d826d036a 0x87419b833f050e))))) (q (q (q (q (w 0x295c00f84751196 0x30246c88ba9177a 0x5842d585b10b4a 0xf142248d2500ba) (w 0x4e44e183b3078e 0x7246734161813e 0x12340b04581801e 0x1e26111833c82c3)) (q (w 0x17022c0c6430b01 0x18ac23a4cbf8ea6 0x36443218a8b19ce 0x35a61b788809a37) (w 0x352a6c7c36f1109 0x364e039807500e2 0x28026cacab90789 0x365e43b88bd06a2))) (q (q (w 0x8740e481fb04d9 0x364423a88cb0b02 0x16d45d48d83003e 0x129c321809f0272) (w 0x365469289c30892 0x129c24f8d508393 0x7ec1b08d1a83f7 0x16c69289c30892)) (q (w 0x5841e285af0366 0x27c0e483c700ba 0x16941e241c98272 0x141c6798ce683f7) (w 0xd8432183391516 0x112404f81391b22 0x6cc02d8d251386 0xf1c02e81610b62)))) (q (q (q (w 0x7ec1e285ab1752 0x6420e4c4a70392 0x75c0074449842e 0x16d62b48ce70b03) (w 0x1672679c4eb1099 0x253a68dc46f08e6 0x30224a7c9f90bd6 0x110c1e34d259386)) (q (w 0xcf26a8c1c90a1a 0xb6c3b94d99823a 0xdc01c82df05ca 0x36761b788829b37) (w 0x143c221811700bd 0x366c5744d9f8a1a 0x1dc43ad87350ede 0x34fc2948af91812))) (q (q (w 0x72404f81610272 0x280445e4ae99b2a 0x368e14286669b43 0xcdc10e8539001d) (w 0x369e29c8ce69b4b 0x22f445c85f91221 0x16bc20a85e910ee 0x5841d983c30a1a)) (q (w 0xf0e3398d950392 0xecc19f85e91b41 0x6ac0c78da69b53 0x4e46d483371516) (w 0x2be45988d9515d2 0x58404f81c90786 0x36a608b83609b4f 0x7241e18af90a26)))))))))) (q (q (q (q (w 0x35d402e8161013e 0x4e46d286731b4e 0xf0c57c8b3115d2 0x2821e1c1c9013e) (w 0xccc2ea4ae982ca 0x142419c4da78a26 0x366c2f7895c9b57 0x1dc43ad87350032)) (q (w 0x36b4574846a9b5b 0x86c110805f027e 0x14243c48529067a 0x23946a64ae99b4e) (w 0x2a6c110811f0ee2 0x27c09c83370672 0x29fc6a883c30392 0x2a6e1e1809f0272))) (q (q (w 0x29426a6c9c31b4d 0xa43b94a518a12 0xdc39782dd033a 0x30243b8875b0072) (w 0xa619f8d4d14a2 0x35365de85090f11 0x35340e481610051 0x4e404f83c31aa2)) (q (w 0x179c4ae40299536 0x1d6c1998d9b0ba6 0x110c60485130ee2 0x58454d80291aea) (w 0x35446a685290392 0xa609c809f0786 0x110e6d3844315d1 0x1d4199861b0ba5)))) (q (q (q (w 0x2944604851300e6 0x35340148a9b0886 0x27c0b081391aa2 0xa61e18d950392) (w 0xf0e01485ab0789 0x36ac221cc0917b5 0x4e404f8a7f0052 0x86c19b4a9b8786)) (q (w 0x27c09c8a9b191e 0x15945d44a9b8392 0x7244e18c091b4e 0x2a6c09c809f1a9a) (w 0x1dca1e1cd510786 0x1cd43978d4119fa 0x16b4604856f0ede 0x2cc42948da50b3e))) (q (w 0x2be42214a9b95f2 0x2be45988a9b1b4a 0x34fc63c8d9e8887 0x72404f81390886) (w 0x2132014c3c30052 0x221c8a709c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,9039904515644164767898),(4,968378385838825631),(5,1387139475112747028),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,188186834760201105790816354310),(15,131957436268774),(17,20855925909872747059740678),(18,873787397950546031),(19,14462675240287337824262),(20,71335220530913797725503676),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,11275534473),(32,13423018121),(33,13423149193),(38,15089778950057228369924),(39,586854610503392973041473765539),(40,25501859869),(41,3112989),(42,8120664120),(43,131404458803358),(47,13691617436),(52,14942214005766452543494),(53,65893467778524844538429586),(54,1387139475247112212),(55,207262103044125),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,12080996517),(67,8121073719),(68,126457461932231),(69,97318457401512),(70,62129789452329),(78,134155586429075),(79,8707912661913830965434),(86,11363446580123690835993),(90,16712114228),(93,85772108734610),(94,6789212551180748734600),(95,98966516727957),(98,229254751510547),(100,28317832031714857941190544562782150670487830790150),(101,9187383865151929393300),(110,819742003801809042),(111,963857191877664914),(112,963870386017198226),(113,1004412130525642903),(114,963870386419851410),(117,1878054926186618899),(136,131952670105653),(137,8670956118424228823199),(140,118779507693559906176122884),(147,562165081495519316631958159016609311752198),(149,1441185969377509405),(152,130869614444426742494085140),(155,968380583385489559),(156,1062977619862528191),(157,886437612311621326649788104756),(158,103914654646424),(161,72543740459100164370964637),(164,25635856415),(168,199025228628075),(172,8892371093252916822070),(176,8707912661913830965429),(184,1297054836638056472),(187,88521290514584),(192,1342104577746755623),(208,10773132750418941878306),(213,98967523492005),(214,94569275629730),(215,98967322140834),(216,98967590576290),(217,98967590600869),(226,10846928735012546469922),(227,10847144907794660253730),(228,71335220530913798665052354),(238,819750800968704162),(239,1035923583082487970),(240,1035927981128999074),(241,1035927981531660455),(246,1333096279584350215),(248,1333096278779002897),(253,1121524415823651010),(264,6369414459848786694579663816376346),(266,581900129931061881404153692306),(271,1058459173606678686),(274,71939794188730202393526444),(279,1441185969377484837),(280,11216124833512066236456),(285,1071985919098699949),(293,7748492785908349829267),(294,792373507637275007030577659936),(296,1040435979876753583),(313,111232612894809131904811055),(315,1441214007326736429),(317,11216124826914795126824),(320,72543740522151658665517205),(321,131953275027628),(322,131957100691567),(323,131953275011240),(333,118779101842672837326028818),(339,18740564065546316900859940),(358,109963243364404),(376,819747501359702073),(397,8781713157804248031390),(402,68311909709058663345578142),(403,117659824758836),(407,16644751512),(418,1558297154291458074),(437,14647174186978827886626),(442,544759813648946585956085104786),(443,210014304690223),(444,210013029621791),(446,14094708618988599263263),(449,12819316918),(450,1040435979809480854),(462,128451984265228652957433923),(477,925799),(481,71335294376437438951760066),(482,13423386818),(483,13691822274),(484,13691846853),(487,463924643997802569),(491,12027664488512367419458),(502,963883583378350274),(503,1035941177416278210),(504,1035945575462789314),(505,1035945575865450695),(506,1035945575865442498),(508,229253677752355),(509,1927017100693637863179502787624964),(512,102266795712570),(515,106663500767381),(516,589329282504779927391449628818),(527,589327771199949475862355165379),(529,8781713157805590569165),(538,3416123),(545,128657222991978),(548,8338770589565932830883),(555,202317723590735),(559,6308986939),(565,67405731997299143102152851),(570,8781636581767243186374),(574,1513254010252525640),(582,14832672962),(589,14647124667723489001476),(590,130306960498860),(596,119861130453155),(602,107605761513880960587153444),(659,62129588125737),(674,60480052191273),(677,851282594758877330),(688,481941790480908338),(689,1612349146650714147),(702,463925191136157735),(704,1040444774828761246),(706,495452588557713446),(729,1878054926186668087),(730,8523323606392395554974),(733,8338707537522083545251),(738,1040456323392266441),(741,98966248038452),(750,16108069098),(751,8781708649255744790698),(756,8634112153377687150660),(765,13208350698567593484329),(778,112161730027669),(779,195728505659460),(798,231453774987314),(817,8120655928),(823,25502113869),(826,14351864145614343290884),(827,23891558473),(828,14499438098204019703812),(829,72845197051658138817970329),(830,14610163604140780027908),(831,11031558322930829582402),(832,21542699061),(833,58830785069094),(834,19932323896),(835,3514697),(836,3547457),(837,25501802541),(838,14315015698961427202052),(839,14499483139698522718212),(840,14794640053176776130566),(841,14942204997467551956996),(842,129660688624812113319378964),(843,14351918195407746891782),(844,1582216129875072045039775274549252),(845,14610172612439680614406),(846,119988027662287466500734994),(847,117570176023058208151322642),(848,15089787958356128956422),(849,770107),(850,999920078253867035),(851,3449113),(853,129660910084843282132140099),(854,127243058445614023782727747),(856,193132549993065123368197554182),(858,3252517),(859,1121500773102297254),(861,3252519),(864,3449129),(865,71939646596776409353797790),(866,3547433),(867,3186987),(868,3219755),(870,23891632196),(873,126034132625999394608021571),(874,481930243662561321),(875,3514711),(877,3416373),(878,3449141),(879,31132348864501445294366740),(880,3547445),(881,4464391319804625338390),(883,3449143),(885,3547447),(886,3383611),(887,3416379),(888,3121467),(889,106663500726277),(894,70730351788226115544768659),(895,3383643),(896,136901614280841),(897,3416411),(898,229254751731762),(899,3219787),(901,3252551),(902,3088681),(903,3187019),(904,3252569),(905,3318091),(909,14019890330474861690884),(911,3449173),(912,3383639),(913,3449175),(914,106663500726289),(916,25233924137),(917,25502113852),(918,71335294362929935181734050),(919,873790697559441448),(921,299610204816043113297922359302),(922,1035934577795940454),(923,235235811468354868127023104006),(924,873787398353469464),(926,27985240137),(927,94569275646117),(928,23958765630),(931,3113029),(933,24092983358),(934,14056689230934203318292),(936,3383659),(937,3416427),(939,3481963),(941,873797294629208116),(942,586854611093760847591421329563),(944,25504284770),(947,3481969),(948,900826588974825544),(950,227055728476210),(951,1053948976305422442),(952,1116999371088609400),(953,873798394140835894),(954,963876983758012502),(957,8120926264),(958,72846340961481333518287016),(961,195719982325801),(962,1400653572999675952),(964,1058450378587398298),(965,9187528014426879221935),(970,14021128911639371227243),(971,71032730817084561135534275),(975,136904701288617),(977,11806425146921314607145),(978,2629691),(979,2629692),(980,11364230276286700634171),(982,210014103625815),(984,7379571416881771257943),(986,8781708649255677542556),(987,34088887451696),(989,1121530463137636536),(991,62129789378601),(993,68613550868144811483652134),(995,9002839869818775290004),(997,9002839869818506772626),(999,64684541936385620895318171),(1001,1035932928931324066),(1003,132507057873052),(1004,9187311813598091051032),(1005,8855509141299683492042),(1007,8781690634857503539346),(1009,64685132263725575039074459),(1011,270246767524986900),(1013,968378385838825619),(1015,1080993118420090992),(1017,100065759141929),(1019,100066833662009),(1021,9002956967258451517603),(1023,1071984270166769859),(1025,1004420374849577106),(1027,1085496718450770122),(1029,134156190892195),(1031,75263528310740760795472018),(1033,25636356127),(1035,927840490963058740),(1037,98966247645236),(1039,60479314051132),(1041,1085496718316462281),(1043,210030746722351),(1045,981897980142665818),(1047,23891075107),(1049,986391685037899923),(1051,9002839869818708189336),(1053,855785096552456355),(1120,100067638714425),(1121,819747499278802998),(1122,70125113957521374682841241),(1123,968389381894627481),(1124,8560329705973257412771),(1125,8855473096557598195870),(1126,3121509),(1127,23892107367),(1128,14462598659850004201478),(1129,1582191371073917402547305542893572),(1130,68312389428000567644946627),(1131,1040453574143393993),(1132,3113013),(1133,210014103363639),(1134,1053968768722395188),(1135,3383607),(1136,4746653354684885597598337445855285),(1137,1022435323785953426),(1138,968389381626019986),(1139,12629004730225485405573400152579817476),(1140,71032767724088456044175514),(1141,1062978719374139562),(1142,12629004730225485405604926999238852612),(1143,9003078573244483543204),(1144,8892402629447102578844),(1145,4058562950183015301158),(1146,134156191064274),(1147,1764723158218520291320311362822164),(1148,1103503968926556361),(1149,3481957),(1150,66527030706232),(1151,8080592741425252483229),(1152,999920078253678739),(1153,3481959),(1154,8781708649255744790691),(1155,8855491124143804104772),(1156,8744747603266966757530),(1157,11806195463340117188633),(1158,131404995747998),(1159,60480320667690),(1160,60480320782389),(1161,199018987479114),(1162,136904365981877),(1163,102265051635863),(1164,1071985917487964323),(1165,1769969080590188548),(1166,23891599396),(1167,195719647010852),(1168,3383655),(1169,414363605069635620),(1170,120410953146521),(1171,1121496924677259414),(1172,1035952722691031239),(1173,3137879),(1174,195719982514212),(1175,544996034964029478),(1176,3383679),(1177,25300811838),(1178,136904768397481),(1179,824258248953872534),(1180,1044962122310475815),(1181,125736218285663139643449394),(1182,25637412926),(1183,118211594150038),(1184,3416445),(1185,963862687354945595),(1186,8523395679382683541654),(1187,1058466323385409690),(1188,3481897),(1189,25502122043),(1190,1121500773102297238),(1191,62129588387888),(1192,25636233278),(1193,136902688022697),(1194,991285),(1195,3088705),(1196,544992184458739750),(1197,9002839869818506772631),(1198,66527836225592),(1199,8781713157805590405283),(1200,66526762221624),(1201,3449209),(1202,131954214576300),(1203,1040453574143320214),(1204,495452588557713459),(1205,3416421),(1206,14698602646),(1207,25636249679),(1208,1035948324979753062),(1209,113262516822174),(1210,8781695141208057897161),(1211,8781695141208057634991),(1212,94569476980901),(1213,196819494158374),(1214,196819964190790),(1215,62126366842921),(1216,72846562340430663319314588),(1217,23891599365),(1218,3394471156330082484260),(1219,131953609990198),(1220,210013633888335),(1221,986392784549527699),(1222,23892639749),(1223,102266796671027),(1224,3113019),(1225,210013029621815),(1226,8707854108522142318788),(1227,60480052338758),(1228,136904768422069),(1229,136904768397465),(1230,25636356151),(1231,3440693),(1232,3137917),(1233,3137628),(1234,64685132308770366667554967),(1235,25636487223),(1236,1004403882242261128),(1237,1040432681274597526),(1238,1040455772024987687),(1239,118211393167510),(1240,828762948092846230),(1241,70124486727690471777525896),(1242,25637544030),(1243,210019204644958),(1244,1396163716932059161),(1245,8781695141208057569443),(1246,1085495069048692899),(1247,995413729310507164),(1248,70126220762173494508462216),(1249,1663173),(1250,2924636),(1251,6577422404),(1252,1387141674136125465),(1253,25502122037),(1254,170427993727014),(1255,11437260579666835972118),(1256,23891558477),(1257,23891632205),(1258,1612345296145539113),(1259,11437247068318063804438),(1260,93694961019345754533543961),(1261,195719647043657),(1262,196819762864166),(1263,3449189),(1264,9187577530382810521764),(1265,231452701007907),(1266,2924604),(1267,28253634596),(1268,6577422372),(1269,196819762864198),(1270,23891632164),(1271,66527030583337),(1272,1044962120432017571),(1273,8781690634857772146851),(1274,1121496923871953046),(1275,1058467972988494019),(1276,210014305083486),(1277,8892393620597372223599),(1278,202317723713577),(1279,604183051523700996383073190044),(1280,126451018399804),(1281,9002826352422554902676),(1282,1896141898235297845),(1283,10920981429183024775176),(1284,11363464596172608708628),(1285,62129789698128),(1286,210014305083451),(1287,128658297348243),(1288,1612349146650828835),(1289,1441214007125401641),(1290,25636429871),(1291,1116992771199557683),(1292,3449191),(1293,3137895),(1294,11363464596172608667673),(1295,3137847),(1296,423369154989801510),(1297,434217),(1298,11363464595622852968473),(1299,195719982391337),(1300,1099006967375610003),(1301,1387141674270367780),(1302,1004404981955256466),(1303,265743167897616404),(1304,66526627987512),(1305,7382745180),(1306,25703448636),(1307,28253708356),(1308,3113149),(1309,202317723467817),(1310,25233924149),(1311,208913383776309),(1312,23892369506),(1313,25636487227),(1314,7382728766),(1315,8781695141208057520291),(1316,1441185969377509421),(1317,1603407924604338228),(1318,128656686538949),(1319,1715905546915610656),(1320,71032767728592055201939643),(1321,47832447229977),(1322,3691421718),(1323,15705358435),(1324,70730351792736862132076698),(1325,8781690634857772081323),(1326,1396148323836420134),(1327,1396172513293557801),(1328,128655343566909),(1329,113261375971486),(1330,122608365813934),(1331,1076469725167837367),(1332,11806425146921314615337),(1333,210012559884319),(1334,2547765),(1335,1414163272303042586),(1336,1040435979876753577),(1337,62129789435952),(1338,196819964190758),(1339,8892402629447102603466),(1340,134155586986199),(1341,122060489285782),(1342,8744680039376146169992),(1343,1058450378654703779),(1344,210013902397534),(1345,71335294344912241560273103),(1346,3137596),(1347,8560226109437798326425),(1348,9187383865151929393302),(1349,855787295844130979),(1350,14094393464880010543198),(1351,12080865429),(1352,1058450378654703791),(1353,122060220317767),(1354,3088444),(1355,11437481256048577101871),(1356,69823399079013472785457310),(1358,15532428756830967447588),(1359,7416419872882147139732),(1360,2924597),(1361,8560329699926614810820),(1362,122060489285830),(1363,71939757236704607144108230),(1364,8560226109437932544153),(1365,1062978719843958959),(1366,8781690634858913194150),(1367,112712626897052),(1368,25636356155),(1369,1035950524204638402),(1370,13577884594529976844312),(1371,14094150241910547791896),(1372,136355080102089),(1373,25233924151),(1374,1004420926081917090),(1375,9002961468658854166680),(1376,1071983718196175011),(1377,1076484567500882083),(1378,7896035226495579521170),(1379,1441184320110125104),(1380,1396149973036736550),(1381,8781713157803979694253),(1382,11437260581316170539046),(1383,1541591888941272553707278082113540),(1384,136351656640575),(1385,98967321780281),(1386,126458199302230),(1387,210563658211398),(1388,1878054926186668085),(1389,206716306628649),(1390,1582216135013560243774555336785924),(1391,70126220951341722899071142),(1392,3137857),(1393,12212086874558538317828),(1394,943381040582247268783770943556),(1395,968378385838825625),(1397,999917328870596761),(1398,569483248557709473859642834972),(1399,206720266993785),(1400,66526762221609),(1401,66526762197033),(1402,1751945887061426180),(1403,927837191354384408),(1404,128657827389637),(1405,195717633581097),(1406,1004420378809008279),(1407,231453775028274),(1408,1071986469458256035),(1409,128657222557782),(1410,23891353636),(1411,136355146301539),(1412,71939646596776409353871506),(1413,1040449725517078678),(1414,8523364151435908800665),(1415,8117553796212875280533),(1416,1769960285570908164),(1417,8892402627248079429833),(1418,1080992565509873716),(1419,1080990366486618164),(1420,999919528229396633),(1421,1878059875398467634),(1422,13208364209366475989071),(1423,2916357),(1424,1117021365884354671),(1425,9150512897751291936888),(1426,7600842277073078861864),(1427,50033618042933),(1428,25501851693),(1429,1396148323836420118),(1430,855785096552505507),(1431,8781690634857772146863),(1432,990912328639266975),(1433,1657386792661917769),(1434,134155586986131),(1435,128106796474565),(1436,14131286924439724556400),(1437,231454110531634),(1438,7896107292886314451095),(1439,25501851701),(1440,11363464594523139940377),(1441,210014103625807),(1442,6308741180),(1443,62266837902638546922160274),(1444,1121530463808970936),(1445,72544220132995625156960456),(1446,21542715454),(1447,195718237560873),(1448,210014305083454),(1449,134705074331846),(1450,1333096279584350225),(1451,23891632201),(1452,202317723713553),(1453,62129588387908),(1454,927841590474686518),(1455,195720250826793),(1456,235235811468354868126553341958),(1457,231454378729513),(1458,14056842373115293614154),(1459,1117010363385897039),(1460,24696987665),(1461,326710289236912357531213850573547314069650),(1462,27984879669),(1463,3959857193),(1464,117659019452456),(1465,8892389116999288766630),(1466,210013633863759),(1467,8781695141208057569449),(1468,9187518980837935972488),(1469,15532464787827211018276),(1470,616558823995375301376735379605),(1471,127008827916394),(1472,100065961246871),(1473,11363640238757300838436),(1474,1896048432230342692),(1475,1441182670305599513),(1476,3023205),(1477,196270409760809),(1478,62129588174889),(1479,1896048432230342697),(1480,28253265961),(1481,104466155413658),(1482,170980635459634),(1483,28253634628),(1484,25569280068),(1485,70126184003807081819349128),(1486,1085495067035615368),(1487,2089303612203088261587729672962052),(1488,209463542431794),(1489,170849024859902946555495235588),(1490,1399617497595567998504921670402052),(1491,616566079173800140566827647142),(1492,1080990367426560146),(1493,3440700),(1494,122060556337185),(1495,136905574121529),(1496,9187550532427431878822),(1497,62129319673904),(1498,981873240057274514),(1499,112162871140533),(1500,1751954682080706564),(1501,64987510716053442156486706),(1502,1062978718233223331),(1503,107212853936277),(1504,896282853212880934),(1505,1396146674501828646),(1506,8781713157805590405295),(1507,14094708618988599263279),(1508,3416117),(1509,210012828524606),(1510,12175256455500821782597),(1511,3113037),(1512,25501999173),(1513,1711563576638349353),(1514,210010881908759),(1515,14352066847730554765318),(1516,70126220762172394527023240),(1518,2531381),(1519,30789882757140),(1520,3691421716),(1521,1058450378587496602),(1522,28186476597),(1523,945813394018091088325082480646),(1524,1121530463137497257),(1525,1582216135013080628428638888443908),(1526,752167665137139768),(1527,8783325722634815649308041483272233),(1528,210560168140841),(1529,210013902397502),(1530,1058466873409683663),(1531,210012828319775),(1532,8486331036854419472534),(1533,986406529988288662),(1534,117658147291287),(1535,3113005),(1536,1062978720179380399),(1537,102266795696182),(1538,64684320570944889677881480),(1539,441402797100351538),(1540,990912328102273171),(1541,15235383493),(1542,3113051),(1543,134155586986179),(1544,11437526295343385591830),(1545,604184259195119492702319968408),(1546,1121530463204597913),(1547,968374537346662553),(1548,8781690634858308944030),(1549,1035941175671111782),(1550,8781690634857772048547),(1551,999917328870596767),(1552,131405465313438),(1553,70125113957525223174881433),(1554,70126220951329077441519782),(1555,1044945627757691016),(1556,5050889501158213557734320394002586),(1557,103915929829525),(1558,9039976582034362949807),(1559,855785096552505513),(1560,6577422409),(1561,23891599428),(1562,113261375897751),(1563,136355549855864),(1564,100066832883765),(1565,837768498012176421),(1566,53882244448306),(1567,62129319632937),(1568,1053963822665654466),(1569,71032730758513574441935006),(1570,495452589698654276),(1571,60480052453449),(1572,8560284660081580613768),(1573,117659825012788),(1574,210563859537958),(1575,72544183289049822014603332),(1576,3137595),(1577,10994736877532027912235),(1578,75264635106376885273411731),(1579,9187518994583979081924),(1580,901179),(1581,1040456319767822376),(1582,102266661879860),(1583,109414797284651491606224994),(1584,1067454278904684692),(1585,8120655927),(1586,968378385771602073),(1587,122607896027295),(1588,131956831846452),(1589,103915929772194),(1590,6308986935),(1591,8781695141206715383966),(1592,1085494517682479270),(1593,1121523313560445097),(1594,873787398823288983),(1595,109963645616191),(1597,170427993628707),(1598,594283158614169680468738654371),(1599,9187577530382676205731),(1600,118780614642323914401824772),(1601,3137589),(1602,7382482997),(1603,1053925883809447993),(1604,100065759666233),(1605,1121530461124223145),(1606,8781708641010212880551),(1607,71032583247640519694049452),(1608,9150639029329062723652),(1609,1558295504352788506),(1610,7933005280234777591958),(1611,1040432681274646678),(1612,9002857885867424587929),(1613,72846562344937562890952873),(1614,72846488553457668425375913),(1615,999920078253867205),(1616,8781690628810659405990),(1617,71939646596776409353871518),(1618,92370051023005),(1619,127008827957394),(1620,855784546662473897),(1621,72544109294885952004866184),(1622,571995401465830571959456817302),(1623,1040432131384615062),(1624,963883581633183830),(1625,8523364145386782736542),(1626,62129789435945),(1627,1040435979809628329),(1628,66499000716590270525923474),(1629,1085498917339250839),(1630,1076489519061254295),(1631,1878061524934475818),(1632,999917328065290387),(1633,131406606360739),(1634,8781690634858913095846),(1635,72241878051680066983215262),(1636,1441185969377550368),(1637,13423018105),(1638,71939609631197679930499218),(1639,1040449724778561682),(1640,7010591510958125162646),(1641,14056698240332883968026),(1642,508967238213476393),(1643,968387181260513431),(1644,1022418282630906004),(1645,1860040527677186067),(1646,1085498917607686295),(1647,126458467762269),(1648,105015575634078),(1649,102815747006615),(1650,8781708649257825312970),(1651,68311909709049317496742046),(1652,126456320278591),(1653,520010941697286677950813439790964336017412),(1654,8855491099960051826794),(1655,1080966177231274096),(1656,542281515644913593256714158230),(1657,128653061988458),(1658,9150639029324633112638),(1659,8855473093253559672903),(1660,134155922456739),(1661,9187577530382676205732),(1663,9150638954554352713784),(1664,107603032057855374235811908),(1665,13135135749249923612740),(1666,8597182655677521797317),(1667,117660227100730),(1668,131955757547603),(1669,102265185853589),(1670,131953878425658),(1671,120960977658058),(1672,990912328102305951),(1673,1062978719843868847),(1674,2687558339436727840950409804762710907944468542),(1675,8338788611661627687075),(1676,102264782921786),(1677,1040455773703495846),(1678,206720401080441),(1679,12483723325),(1680,9002857884217351807124),(1681,75264635331572810902839459),(1682,990912327766728851),(1683,13758865594),(1684,208919693000796),(1685,128656283213930),(1686,67103500542399335240056991),(1687,120410684645538),(1688,120410684907682),(1689,67103463630905586478407842),(1690,136904835875026),(1691,14362935417),(1692,136351656124469),(1693,963883581633183865),(1694,8228234263402032414878),(1697,1004423126514516126),(1698,72543150109230114912059504),(1699,6937178365188859002608141187301398),(1700,72544257098552912828285130),(1701,72544183293560019114901662),(1703,968389381894348947),(1705,197369518678078),(1706,584378731125947130271543845051),(1707,128658296242244),(1708,128657222738026),(1709,1603410122418716726),(1710,7748506314299954946196),(1711,117659019452473),(1712,9002835366218879410324),(1713,206722548695161),(1714,117660227412026),(1715,9002835366219215044756),(1716,126456051843135),(1717,121510733381804),(1718,113262516879511),(1719,594282554151345461890183970986),(1720,4868362683607822023804388231307437),(1721,1116992775226597433),(1723,8707921672961711890605),(1724,1040435979809579158),(1725,7382728763),(1726,75264635128894883141746834),(1727,337598992569867395060855004180791035674692),(1728,75264635227975175596474516),(1729,4868362683607822023795042583797906),(1730,1035945575462150246),(1731,62266837902639098355761298),(1732,1080963973577007158),(1733,8634062630824485150882),(1734,126458199482470),(1735,131953610063935),(1736,990912328102273183),(1737,72544183293560018309496978),(1739,9150639029328660070468),(1740,986392784549527711),(1742,128655075131455),(1744,9150639029324633112636),(1745,1720507014756221022),(1748,8080525187430774833307)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2468245,get4 s2468245 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2468245 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c0b08aaf078d 0x7241e18af90a26 0x72464f809f0052 0x2a0c55580108053) (w 0x220a04fc4a51662 0x7264988161933a 0x25743bb8d690bf2 0x36846b9864d19fe)) (q (w 0x2a0e0ee8d1a8787 0x1de44b5836f1ab5 0x230a54dccff0c9a 0x2a6e54d88c385d6) (w 0x2aae02f82131a85 0x2aac1e085371a6d 0x1d442e04ae9866e 0x22e430b85f90e76))) (q (q (w 0x295c1d98ae9117a 0x2ba609c8337041a 0x14e400881cf04d9 0x368429485e90786) (w 0xcfc319862b0272 0x280469543c38766 0x36841e18bb70782 0xecc574833f0666)) (q (w 0x192432243c3822e 0x296c1134ae9894a 0x4e419b8aab00ba 0x45c1d2839f002e) (w 0x2b4252dc3c30c56 0x9b40ed8d151536 0x296c19985390022 0x18cc1e185a10b46)))) (q (q (q (w 0x14a409c83b30c56 0x27c2528b310a26 0xf0e01483a1074a 0x19ac0b089f91b1d) (w 0x22f45ad88be94b7 0x2ba45db83369537 0xe9409c805f0426 0x34da555c5390022)) (q (w 0x2aac1e08a9b1a1e 0x2cc429483b30786 0x27c2528513022e 0xf0e01483a1074a) (w 0x257433585f91ad1 0x2a6e32687771262 0x2aae13082650b39 0x54516805b0791))) (q (q (w 0xf0c25283a10a26 0x35fc6484ae98052 0x2ba42d085af035a 0x2c3c29480170766) (w 0x28b402c8b310a96 0x27c2528513002a 0xa41e183a1074a 0x18c42aa43c38ce6)) (q (w 0x12941e1850c8a97 0x2d021e1c0290742 0x13a44234a2d8dba 0x13844224ae9912e) (w 0xf0a574cae909ba 0x2bec4304b0f8ce2 0xeec6c74b5b8d9a 0x2d6c366887297b7))))) (q (q (q (q (w 0x1e6c63cc9df16b7 0x368c3c58a5a993f 0xecc3228647193e 0x14e40088529074a) (w 0x1e2e25283a11662 0x1e2c2d38a57120d 0xf0c58785290766 0xe841d2809f0272)) (q (w 0x138442743c38052 0x31e43c6478b9152 0x14e429d8010920f 0x2cc62398618961f) (w 0x14325cbca57172d 0xa425283a10786 0x226a1d0c5470053 0x16ac1e443c389ce))) (q (q (w 0x67417c892298f3 0x218c4498875109e 0x33f62d283c8993f 0x33fe01d803709b1) (w 0x21ca68ac4df1179 0x2edc6be4d1b9396 0x35062808b929a7f 0x21da4a1c9431ac9)) (q (w 0x17a46cb4d4386a2 0xecc6bb8d568bd3 0x17c4e18c0b0a2e 0x3536014844d0a4a) (w 0x19cc2d789431921 0x250c4038d489287 0x353409084d300f2 0x302c59b85170766)))) (q (q (q (w 0x270c28a80150792 0xf1c25283a10a4a 0x1962403c029089a 0x195416d828515ca) (w 0x1e403b8d4903be 0x145429289170242 0xe8428b81390766 0x5c00a8c0b1386)) (q (w 0x16c463c83c7094a 0xa422683c9100e 0x28dc3c641219a9a 0x113455c83c88273) (w 0x14521d0c1210052 0x201e2528011023a 0xe84014844d19f9 0x27ac45e40298242))) (q (q (w 0xf9440341219172 0x47c10b82130076 0xd821d0c49f0a2a 0x267c46e444d8486) (w 0x98c11348dd8cd2 0x23724a1c3390676 0x2bbc3bb89631262 0x28de214801091bb)) (q (w 0x2b9621686090b9d 0x2a4259bc5231ad5 0x182c5e24a919a26 0x343d88cb0978b) (w 0x2c8a3d8c00f0022 0x1c19c4c79801a 0x2e4c59b40079726 0x1432648c11f1202)))))) (q (q (q (q (q (w 0x109402f4cfd882a 0x1294287850d022e 0x33fc03987b09a93 0x47402f84250842) (w 0x2404287850d022e 0xf6c1d847b1966e 0x1744134861a9a9b 0x2ef41118191085a)) (q (w 0x344c0b38c789aa3 0x238647088729aaf 0x3a6adc37d0191 0x35ae19e826d023a) (w 0x2b4c54d8d9d11c1 0xe041bf800e91c3 0x11ae23589009537 0x35d628483b100e5))) (q (q (w 0x35a26bfc2850cd1 0x19ac3338d8f0bde 0x366e273887a9b2b 0x22aa6cfc16f0d31) (w 0xa2c1944da189ba 0x62c3964da5868e 0x21ac172887a9b4f 0x245a6d5c64d09ce)) (q (w 0x36b628685150a4a 0x127c55284d50112 0x35ba6d8c5371b5f 0x1cb63968da703aa) (w 0x32d26b7c0cd006d 0x14ec52c4da78686 0xc0441e4a5980f2 0x31644494db385fe)))) (q (q (q (w 0x36de27388889b6b 0x36e645b89dd1175 0xea6ddc5371ab1 0x83a6dec0d907b6) (w 0x244c2e084610cfe 0xe6421f823302f6 0x27744f586590cb6 0x340441389ed0cca)) (q (w 0x23841b48d9d1ad2 0x25044b588dd14ae 0x1dfc48187790ea6 0x5ee57787771262) (w 0x14321ccc3b30bd1 0x54632c851702a2 0xaba2f4c8d910e1 0x34041a8819d097a))) (q (q (w 0x295c43988611a36 0xc7c07d840c897b 0x6d41e582d505ba 0x122c1cc89dd13d6) (w 0x240c46e83630b72 0x17a4278817b0efe 0x2b4c4b586db097a 0x5ee57787791282)) (q (w 0x5463a9894102a1 0x1cda18fc5f90a6e 0x15fc334846102aa 0x24c43bf890312ba) (w 0x16fa1ccc64d0eee 0xa6e14d80010832 0x55c099c13302ed 0xa6e383829a82ef))))) (q (q (q (q (w 0x1c1414d83230cb5 0x1d4c4a080311622 0xcfc62f881c8647 0x20404183951486) (w 0xa74278832311a2 0x274c1b187530062 0x6e40df81bd0bf2 0x554230896b1306)) (q (w 0x17e4497895d17e6 0x27ac3bc87810d12 0x1ddc498877f1206 0x190467e43238c9a) (w 0x19643ca89130a2e 0x12f64b589410ea6 0xc8e52b82ff0645 0x8cc21f812f07f5))) (q (q (w 0x196c4f5882717e6 0x24c44f686170cb2 0x1ddc4b589411206 0x216a1fdc7790efe) (w 0x27ac1e584c3154a 0x193416f84bd0e92 0x20443d785f907f6 0x2b8c5e645e98a52)) (q (w 0x10fc119812f08b6 0x27b430b865b1226 0x25043cd89df1466 0x19fe33387990ea6) (w 0x215441e8c171ac5 0x6d44b182eb0602 0x199c4ae86830f36 0x5ec2fc83230bd2)))) (q (q (q (w 0xc8e22e8bcc82f7 0x170c2ff8343041d 0x1b2c38a83231226 0x10fc0978693009a) (w 0x196432d8233032a 0x25043a989ed0c2e 0x11763e4882d12d6 0x22044258b191b19)) (q (w 0x14a432682ef0606 0x17a422e87788bd3 0x185a22eca5709e2 0x1d1e4b589410e8e) (w 0x22044258ae71b19 0xb7c177830306c6 0x1de43cc864d0cd6 0x5ec42f845d0e8e))) (q (q (w 0x199468a839882f7 0x2d821ccc8011062 0x6fc2c182cb098e 0x220c4928cf288bb) (w 0x6e41eb8582898f 0x131c45347478006 0x2544468845d0a66 0x13c402983990d1e)) (q (w 0x25043e688011062 0x209c3bb88df0f06 0x25ac4e8877f1206 0x137c58c88a68733) (w 0xbbc1818883109a 0x218429483990607 0x2184181864c8733 0x24c41cc44c78a52))))))) (q (q (q (q (q (q (w 0x295c26387790eee 0x2faa1ccc17b116a 0x1e0c4e884c780a6 0x20c43bc896b1282) (w 0x180c4c487cd1002 0xc0a46ec66b0cce 0x2372181c64d1b76 0xc0e18187771262)) (q (w 0xc0a11bc23712f1 0xe6443088b514ae 0xd64028417b82f6 0x9d613a8a4880a3) (w 0xc0e40a82fb16a9 0x15fc01884610e65 0x209c332815514ea 0x1ddc498877f1206))) (q (q (w 0x24942e543998ab2 0x23764b1899f10ce 0x1d1c57a80eb0009 0x1a3433e83b90e12) (w 0x67402885750d1e 0x260c3bf89031282 0x1de44b589d10f06 0x117446e40eb8ab2)) (q (w 0x137c075886d15a6 0x240c41388df07ee 0xe644a885590efe 0x3ae3bb893109e2) (w 0x237601980310b05 0x15643bf890301d6 0x3ae3bf89490606 0x25044b58bd11865)))) (q (q (q (w 0x2cdc4fb87248607 0x29fc19c821b023e 0xe5440e833f066e 0x20c040836306d2) (w 0x24be291845291c3 0x15ca4bcc5d9084e 0x41eb858303ce 0x1d1c57a87050d3e)) (q (w 0x1a3c34683430e12 0xfdc0298393071e 0x156446e89831282 0x17a000c96b0f06) (w 0x117400041e78436 0x1a243bb88df09e2 0x1dfc48188dd0f02 0x52417f87790ab2))) (q (q (w 0xe644a884df0e66 0x209c2ac88dd09e2 0x1ddc498877f1206 0xe4a000c7790606) (w 0x1176041808111c2 0x180c53a469f85fe 0x1a7c00041bd837a 0x1e0434480eb053a)) (q (w 0x1ca42dc852902f6 0x36418d8cfe8003 0x2a9426a83df07b6 0x15ac3cb40eb893e) (w 0x337431680ea8d3f 0xe4a075c96d01b6 0x1b44468827b0296 0xe64349868f12a2))))) (q (q (q (q (w 0xc0c4a0805317fe 0x209c3c086890ef2 0x1ddc498877f1206 0x1874278814b8c9a) (w 0x9ee40887e10f5e 0x2dc407582eb10a9 0x16e4000852904f6 0x2744347400182f6)) (q (w 0xdf43ac863904f7 0x1de44b587370c0a 0xe663bb88df1262 0x14d431c827b0e61) (w 0x25441cc8067152e 0x3ac4408d690cd2 0x14c5ff8d8d0982 0x14a42de861d09e2))) (q (q (w 0x25ac3e487fd105a 0x237c49887791282 0xa44bc40678eee 0xbfc03343998bb2) (w 0x16e4000885f0bd2 0xc0c263400182f6 0x14d633580679282 0x260c3bb89311312)) (q (w 0x156446e877912d6 0x19343bf8903037a 0x19343bc896b0f06 0xcdc08b81e68bd3) (w 0x1c265db81e78672 0x5ec000845d0bd1 0x117632687810d12 0x17a4398c4df1049)))) (q (q (q (w 0xbfc000845d0a6e 0x24c45ff853488bb 0x1ddc30086031282 0x14d6326895d0ef2) (w 0x215441e892516e1 0x1ebc29a82eb0602 0x422e88110fc2 0x14d60068b2488bb)) (q (w 0x19ac1b18a3903cd 0x1ddc44789411262 0x17a63948af30ef2 0x17a4243c4870731) (w 0x16e4000845d10be 0x20c1c9400182f6 0x10bc6a6417b8102 0x140c5de445d8ad6))) (q (q (w 0x23ac419833b0ee2 0x2c8a2f4cb370436 0x88c5e2833b023a 0x35543b8842d0ada) (w 0x1c242f4890113ee 0xee435645e9976e 0xa5c20e8679173e 0x23443b687070532)) (q (w 0x3ac45585330922 0x1b9c4e88a5f110e 0x1e1c232860313be 0x13c432e8d7b0f1a) (w 0x156441c88090faa 0x22541a185290b7a 0xcb4629832a8d5b 0x1a3c36588d1029e)))))) (q (q (q (q (q (w 0x25ac37787830d26 0x1e0c4668bfe8e67 0x22ac07588868e8f 0x2344372853314be) (w 0x254433486030e66 0x16f441c88090faa 0x1d661a183690a52 0x221c39980eb16cd)) (q (w 0x1b9c50c8a5f037a 0x1a3c3ac879b0f32 0xd0c35685210a3e 0x1f542f4889506d2) (w 0x1d1c2de88391012 0x1dc2243c4870a52 0x8842b6856b1066 0x14ec29c8c791aae))) (q (q (w 0xe645db87090bd2 0xdfc63c45e98916 0x14dc07546ad8702 0x17a4351889481d7) (w 0x22e42dc8865090e 0xf542bf44878002 0x2f7451543d58c02 0xdc426345e9910e)) (q (w 0x2744466865c898f 0xa3c47347338a3e 0x278c31e82af0772 0x15644cf86dd16f6) (w 0x1f5445584910e66 0x3ac2ac88391012 0x350c17987470bd2 0x21dc0ce88b90b72)))) (q (q (q (w 0x3ae243800110ca 0x32243c56d1209 0x251c19e85430442 0x4822dcc11f1922) (w 0x54455287490796 0x22e445e85f9093e 0x158c14d88d08bd3 0x286431e87530bf6)) (q (w 0x2fcc1df879b0f32 0x156441c880919ea 0xa6e45c88bd0bf2 0x1d541aa89df04f5) (w 0x1d2213dc5c1121e 0x83c2b181831636 0xdc446886c904f6 0x14c429984910536))) (q (q (w 0x156441c88090faa 0x22f42fc85450e8e 0x17a445541839172 0x14a427883210306) (w 0x60c5508a268307 0x22e42fc8c59112a 0x4820c1c865117a 0x1f5433f86671436)) (q (w 0x22e445e85f91072 0x13c407581830243 0x922000c62d0002 0xe22075c21b0352) (w 0x34b401b8039126e 0x240419d822304c6 0x17c59b811713ee 0x60e3848bb701d6))))) (q (q (q (q (w 0x22429484d31a6d 0x1c9417b814a84f7 0x52e3ad802b0de6 0x17442e9864304f5) (w 0x88c0a5427b8436 0x240464786430ba2 0x60c13d8b3713ee 0x18c431586330732)) (q (w 0x16bc0f2861d09e2 0x3aa0a5c5290002 0x25e2075c35b04fe 0x2494665427b8912) (w 0x52c1e1429b9b56 0x17a0a5c0010b5e 0x2f14403439991fe 0x12262b5842f15ca))) (q (q (w 0xe661cc84270ba9 0x92e648824b0019 0xa413d86330305 0x52e316814a8307) (w 0x13522e0c14f0e6d 0x34da2f4ccff019e 0x17ee00085af1b62 0x182c18d414b8296)) (q (w 0xfec44d4631801e 0x34ac58f86771042 0x280a1fdc77912d6 0x6945a984d901e6) (w 0x24943d880891ae6 0x2cdc24f8d0f0a96 0x16bc3268d371996 0xfee52b83fa8a97)))) (q (q (q (w 0x332c4928abb1b35 0x42d783fb1a6e 0x176c075414b8296 0x4294818281d7) (w 0x18ac58041838c5a 0x122428b89010ee2 0x34e4144893a87f7 0x22ac492888715a2)) (q (w 0x228427484dd10a2 0x1374455849f10ee 0x22841fd89cb1282 0xfee43b80010b5e) (w 0x1dc4111862b0ba1 0x2cdc64789010c86 0x18b41fd84898912 0x60e0a585290306))) (q (q (w 0x14a44508daf1b41 0x52c0c180010b5e 0x248412a89dc8307 0x11840aa873b0e6e) (w 0x265c67a8617188a 0x17e441c8809077a 0x22840c188b9117a 0x42d784f10296)) (q (w 0xd8c13d87088297 0x25ac4988a410cd6 0x5562ac87790eee 0x55469b85370a95) (w 0x4075814b0b5e 0x17ec00085af0786 0x2504345806682ab 0x19e41087f10f7a)))))))) (q (q (q (q (q (q (q (w 0x21aa0c1c29b1a6d 0x262433584e700ce 0x1ddc4818931104e 0x16bc0c187790efe) (w 0x42d781550786 0x14dc24440678296 0x22820aac4dd1156 0x5520c1c5af0e7a)) (q (w 0x19ac1b187090bb2 0x228407581830f32 0x12ac22f41558b5e 0x264c14887990e0a) (w 0x21444558925110e 0x16bc45084e909ba 0x5562ac8155112a 0xa3c00283cd0da5))) (q (q (w 0x1c3c57a841d0e0a 0x1440cc868d0cfa 0x250448f89d10d16 0x60e1de855912d6) (w 0x2144455892515a1 0x19ac45084e909ba 0x55443b81830f32 0x22e44508559079e)) (q (w 0x19c3ea88091072 0x52c00085af09e2 0x17e469540678b7a 0xc7c69541558cce) (w 0xf0c24f81550f32 0x19c0a580010b5e 0x199c33f8ad682ab 0x208444e81838bf2)))) (q (q (q (w 0x20940c142558f7a 0x9320c1c8a70f82 0x138c0c1412d825a 0x19c0aa8d8504aa) (w 0x13c400085af0296 0x13c40a580670242 0x19e00980ba8003 0x25ac36d84b50e09)) (q (w 0x52e13183388243 0x19d20aac3d30da5 0x22a20c1caf519b6 0x15c3ed42558776) (w 0x6000867284f7 0x2ea214dc2f7107d 0x2a7a18fc7eb1076 0xf3618880b902ea))) (q (q (w 0xf3e210842507e9 0xf4e52189a710f1 0x10321fac21b1065 0x2ac01143fb8a92) (w 0x1226067803688c3 0xb2a25ac4a50d3d 0x23a441944e391be 0x27a2a5c643023e)) (q (w 0xcaa04fc56b085e 0x22426945fb8522 0x2e7a30bc49f0a1a 0x297c44340c7818e) (w 0x111622285148c57 0x223c44083430bf5 0x18ae31588b88bf7 0x2212316c42719c9))))) (q (q (q (q (w 0x13522d9cd090b66 0x58c082463399ae 0x8e41af467782b6 0x2aec5ae42398f6a) (w 0x1a7e26f887c8cff 0x8ea369c42d0fb5 0x44c2864709885a 0xec403a4113966e)) (q (w 0x10ca399c47108da 0x1564438473d9a4e 0x1d6621f85708eab 0x117622e803709a9) (w 0x135422e80d71869 0x221452f886281af 0x2bfc455445d916e 0x26441b28cd28ee3))) (q (q (w 0x1f6a1b2c2910686 0x13fe32184ff0c5a 0x2272230c0b308c1 0x137444d462d8bf2) (w 0x1e5e1de8d028f07 0x2fcc0da83630d6d 0x12f43a4879913ba 0x25043ca47b18bf2)) (q (w 0x19c400048dd92d6 0x2fe42b5840691c3 0x191c4058d810c8a 0x137444448e78612) (w 0x23fe0c2803891d3 0x2292482ca1f0595 0x22ea490cdaf09ba 0x1ec618483bb0f62)))) (q (q (q (w 0xaf2492c4dd113d 0x297a49bc1930146 0x218c44285b30dca 0x18f408c85708b67) (w 0x14cc3c688d113be 0x1a8c4c886030c02 0x1f4440288351b6a 0x5e41dd85591152)) (q (w 0x123c25384a51752 0xeec2d9411991ce 0x34342ac811902f3 0x22a208cc00111c2) (w 0x24961dd85b3924a 0x408c85b111c2 0x447087b08233 0x343408c8a5702f2))) (q (q (w 0xef462747b191c2 0x1ec42d883bb113e 0x46608c88e10002 0xa1c11e823f057d) (w 0x17242e6838304da 0x36b406b81e1080e 0x191c473880b0c8a 0xf6c1ef84d51a0a)) (q (w 0x16dc24f800109a6 0x7d46858d6681af 0xfbc493851500f2 0x2ea466080d90112) (w 0x16c447086450ad6 0x4323849f1016 0xa1e20387c683c3 0xa1c2b6873d1a45)))))) (q (q (q (q (q (w 0xf7c1ed86450caa 0x16dc26a84d31b5a 0x127c000864711c2 0x17242d88dae8b93) (w 0x249a08cc1190002 0x3c6a245c9806e 0x1cf61dd8cee8b9b 0x179208cc8e10232)) (q (w 0x1544080445188a2 0x251e1dd8d088f63 0xeec44f8cf7132d 0x36bc492497984aa) (w 0x408c85b111c2 0x227c14289968233 0x3405e49258776 0x1e145644983986a))) (q (q (w 0x264e66a88a68f0b 0x35e47081e101ad 0x28ec1c884771759 0x1e4c27f87670d12) (w 0x9e44c885e70f1e 0x239c674834318b2 0x22dc000888f10be 0x1e0a0f0c11911c2)) (q (w 0x22940f089978b62 0x35e08c800101ae 0x78645b897f10bd 0x223c06b8881132e) (w 0x25fe08c800111c2 0x16c44bf8daf1149 0x223c470800103c2 0x35e08c80d71102)))) (q (q (q (w 0x35c1428da710bd 0x46444788e1116e 0x11e456e866883c3 0x2ccc30f812f0692) (w 0x1d8c3cc8a01138e 0xc4c44d84bd077a 0x1f2452b81e10b62 0x22d4142882d0ffa)) (q (w 0x223c47088b701ae 0x226a06bc0010232 0x408885b11242 0x21c408c888f11c2) (w 0x253a000c11901ae 0x27f442940d784f2 0x21b44c9885a8233 0xd2618b865683c3))) (q (q (w 0x2ea23cc3091331 0x1f2a25ec097026a 0x129c2528ac511fe 0x2ac456c87988f97) (w 0xb8449d48e18922 0x1c1437289b89243 0x2c43f3494f8522 0x1b9c4eb47e785ea)) (q (w 0x18f44cf497f933e 0xa445ca8a5e9327 0x253e248894e932f 0x266644584e11085) (w 0x263c31e878d1321 0x24d40bc49b98922 0x156433880011372 0x2eaa0bcc67104aa))))) (q (q (q (q (w 0xd0c14589b98c7a 0x1cf24ebc0b513a7 0x275a4eec30d0612 0x5e44ee8657128e) (w 0x5e633880010ab2 0x251e14882e913b1 0x275e1a1828b0fcd 0xc2449a87cb11cd)) (q (w 0xa144eb8871016a 0x24c44a388811486 0x196c3c687870dce 0x5e4452884b0686) (w 0x104a4a3c6710002 0x195a4ecc54f1892 0xf44ec850f0c82 0x284c084885f062e))) (q (q (w 0x1e4c344888106ca 0x27643524a019322 0xa2c674803d0656 0x190432380b50f52) (w 0x1bb4500830f0cae 0x26443c687870dba 0x251c0bc88b70686 0x2292352c6710002)) (q (w 0x5e635281790f06 0x5e4352cd0d111d 0x240c4ea41798ce2 0x2cac4a986e910c6) (w 0x1ba64eb82e910ea 0x195a3d4c29112fd 0x21d44a3c0b5062a 0x2214374884f0f52)))) (q (q (q (w 0x4cc28746e98776 0x16ec2018b370aaa 0x974131873d0412 0x361c31f864703aa) (w 0x36c32b8cff1196 0x1ba458c89dd01b2 0x3041e586710002 0x134c1ed83df09aa)) (q (w 0x1702000c179093e 0x36542fd837712a2 0x33a445b882d0ffa 0xa1405a880a8267) (w 0x212c39a8c5913ae 0x1bb40998b1901b2 0x44c887871262 0x130433884f107b6))) (q (q (w 0x5e424f84d509a6 0x19c435281791b5e 0xb84174883e8003 0x2c417188f68267) (w 0x13546de84d282f3 0x17061d7856e85c7 0xe522f8c5f111a1 0x12721cac0810106)) (q (w 0x133457e449d848e 0x55e0ab8bb4899b 0xc8a2fdc4391799 0x15b44c043238872) (w 0x1cf60ed8a988dd3 0x27ca3d4c64719f5 0x15ec14248f78ad2 0x26061458a2e92ff))))))) (q (q (q (q (q (q (w 0x33c24eac64718a9 0x59c69649d9894a 0x13e111804e93bb 0xa022e3c5c70eb9) (w 0x88c63e41418282 0x1d7600888ca8503 0x34ca465c6471af9 0x1dc3e749f39a62)) (q (w 0x1f2e32087ca8f9f 0x1e12500c6471b01 0x36441ba478585c2 0x92e08f824a86eb) (w 0x31fa38dc0850e35 0x18744bf4a038c8e 0x286e2498c9292ff 0x1f2a50fc5431a79))) (q (q (w 0xa240bc47cb893e 0x28be2f58da682f3 0x26e23f3c3510fcd 0xd0414588ab0922) (w 0x2aa24dcc001112a 0x15644dc4a498916 0x21ea4dcc0011172 0x3c3b44a5f89ba)) (q (w 0xaa254cc00d0022 0x1e1c4c84a9f8966 0x274e24889d29553 0xab433e817d0009) (w 0x12542598b290652 0x18f44a086ef092e 0x2ac43cd87990dba 0xda41a0851f0a42)))) (q (q (q (w 0x20943e087f508be 0x26e4294828b13a6 0xd063388d0c855b 0x238444742ad855a) (w 0x26e429482ad114a 0x12562be8bc2855b 0x223a24bc5290d45 0x26e415684970ab2)) (q (w 0x23861858cd0855b 0x24dcc5ab0cad 0xd044474497892e 0x1c224bc4970683) (w 0x1e624e9c42f0446 0x15ac6074ac582a2 0x264e144899295af 0xd8c56cc5e7090d))) (q (q (w 0xb72571c66b0cce 0x201a572c2d71852 0x16c41a44af3885e 0x283e5078b3495eb) (w 0xe4a513cb8b144d 0x12544c94afd8d12 0xcf224ac28905c2 0x2e4c1134aff822e)) (q (w 0x2b5c01c85c8844f 0x24222e4c647166a 0x2eda228c5e508a2 0x16c46554909884e) (w 0x242428a43138626 0x2c0608f86430a96 0xcea336c2850cd9 0xa540024b1b856a))))) (q (q (q (q (w 0x1d363a6865c9647 0x2c9601b803905b1 0x2fe2599c97305b1 0xc3c57385411536) (w 0x26c258ccb1901aa 0x91c22849b181aa 0x2d86123836088a3 0x36525b3c25f0411)) (q (w 0x90c0d94a35946a 0xdfc1c0875c8367 0xe9c5c0851496e3 0x2e2e24f84d309aa) (w 0x21524e7c2e1139d 0x219c441888519aa 0xb841738852975b 0x22d42a28860976b))) (q (q (w 0x22dc4fe885e978b 0x2f466a989ea979b 0x287a5eec37f185d 0x15062a08543001e) (w 0xe9620783a5184d 0x21cc45d8a2710c1 0x25f45e64a1f916a 0x143a4beca190ece)) (q (w 0x2e04513c5151882 0x303e5318caa97d7 0x30a649389731299 0x1f9a22ec45d1125) (w 0xf7c5f54c2f8512 0x127c26984d51716 0xc345ee85409717 0x197253dca7b0a83)))) (q (q (q (w 0x250436d8705153e 0xdbc170893b153f 0x30d25f5c28906a2 0x29ec5ee88f901b6) (w 0x135a2a0c30d0a82 0x12f458d4a7b819e 0xc246098a01046e 0x21ea500c49f1632)) (q (w 0x226c31688590a8a 0x174e48485d28c5b 0xcea484c3ab1549 0x284159814b8296) (w 0x2c042a180e3001a 0x1914405803b023e 0x16b41a440e3893e 0x9f40e782088a87))) (q (q (w 0xc3c5998ae684fb 0x191c5004b1981aa 0x2c6e63583369403 0x1f3440088310d31) (w 0x16c02c85e48d33 0x1adc02d83609667 0x1c44e9818b14b2 0x34459b8d491972)) (q (w 0xcf45c98c910672 0x47403b838115ca 0x15542208a589883 0x1dc03c8af28883) (w 0x32443c4807095e7 0x1d32622caf3023a 0x2202624c28905c2 0x31245254987930e)))))) (q (q (q (q (q (w 0x313e32e878d13be 0x1e46888b4b0aa9 0x28c6274b4b82b6 0x20cc12580b7067e) (w 0x2cdc405821b1752 0x186c5a5851709fe 0x31044c3807900ee 0xcea5a5cc4515e6)) (q (w 0x27744e98c558502 0x4744808d110a1e 0x2edc05f4c5f95e6 0x86c5d488330496) (w 0x148c2928b371016 0x31145a58c5f09fe 0x1e403b861b15e6 0x4742208d90817f))) (q (q (w 0x13fe14289a68883 0x292a4d3c7871262 0x1e6c4ef863d0512 0x61c1b188cb0cd2) (w 0x16c03883390676 0x143c52c8425091e 0xcfc28b89011b22 0xa144d3865b0cb2)) (q (w 0x4744c380bf14ae 0x127419d40bf9882 0x2d1a5a5cd710436 0x1ce2635c789006e) (w 0x267c4b48535145a 0xf44186830f06a2 0x1dd45928025102e 0x17243b480190e6a)))) (q (q (q (w 0x31ac1b18a9b06fe 0x28b60a4838e8e73 0x2d1c635c30f17f9 0xf444b44b479b0e) (w 0x643ba897f0ac2 0x123c4b8876f0ed2 0x236409d4561894a 0x1e6c3cc8a191282)) (q (w 0x25a614286690277 0x324428a842d16e1 0x2b5c4058ba9023e 0x1f2c2db8c1492e3) (w 0x2d8435b83090396 0x29fc08b850b1b06 0x129c5d486430f12 0x250446c8a4a92ff))) (q (q (w 0x31f63cd879913be 0x280c2db4c7f8cd2 0x1f2c32d8c15067e 0x324e3cc83091282) (w 0x175c2f3866918fe 0x25fc1b18b71085a 0x190c2538ba90446 0x11d24bfcad712e2)) (q (w 0x217a2a7c7e30a9e 0x1d9c2a789fd12f2 0x145c2d986590f1e 0xeac1d785150a1a) (w 0x31ac16a43af850a 0x63c0c6833d05ba 0x7c05f83af1752 0xebe322897f1452))))) (q (q (q (q (w 0x1fec2868a370add 0x196c32c833f0a2e 0x19a418487991282 0xebc1b1837f12d2) (w 0x25fc14280bf0c8a 0x1d9c30f8db8875f 0x1e343c781b51432 0xcfc121865b0892)) (q (w 0x11fc02f8217066e 0x45c5a3847508ee 0x129c32182850a22 0xb5223bc4a507e2) (w 0x8740c58ae5101e 0x140423b447f867a 0x11de253847f0a16 0xd8c4b48c930cd1))) (q (q (w 0x12942538ba908ee 0x25fc00f8285075e 0x1ccc1f943af817e 0x148c1e487db096a) (w 0x2ea42b5842f13ee 0x1b9c4e78a4a88ef 0x30432e878d13be 0xcfc62780a30142)) (q (w 0xd8c28b854b1602 0x47c64889010c8a 0x35a2050c80b08ee 0x24c4334854b97b6) (w 0x179c19f865b0f0e 0x52a2a7c48714fe 0xe242eb82810a16 0x2ea4111854f00ae)))) (q (q (q (w 0x28432184a5094e 0x6242e040a1930e 0x143408b88cb0c8a 0x2e5a0c4c9010a1e) (w 0x1584501862d077a 0x25a46bf879b0312 0xcfc28b89010a96 0x2844d3865b0cb2)) (q (w 0x28605f83af130e 0x27dc59b849d1aed 0x15f42c240bf885e 0xf44248836f1326) (w 0x6439a87750bde 0x6263ad87730ed2 0x35421d7cb37191d 0x3c0278a910486))) (q (q (w 0x14345fa8c8f08ee 0xeec427404f9202 0xa24512454f9096 0x15be12a88a48ac3) (w 0x11da2bec54f09c2 0x2cdc1fa8a7f1a82 0x16ce2f38a448b0b 0x1ce22e0c3630da6)) (q (w 0x191459a8ad70a0e 0x18b6050853b0a72 0x365209dc13b1b45 0x137444e46d3950a) (w 0x15b46048ba88e67 0x2b5c5b8862d14a2 0xb5a316c0a10a72 0x1cd618689f512e6))))))))) (q (q (q (q (q (q (q (q (w 0x277c4a087950e65 0x4ec3cd87990612 0x14a4316856f1b46 0x31f46ca462d8142) (w 0x1ea419f86d28e73 0x195c60285b703fe 0x153c18a853b0a9a 0x18b439c856f09c2)) (q (w 0x2e4a316c0a10a52 0xcfc0a5475b96e2 0x2cdc3ae875b146a 0x14a4316851709fa) (w 0x125c050853b0a72 0x81408b844c8143 0x994610833d066e 0x6c2316c07700f6))) (q (q (w 0x297c43e475b848a 0x1ea626e886c8f2b 0x2d823fdc2451a7d 0x277c3cb497f822e) (w 0x47c11b88ca93eb 0x280e19c8337022e 0xcc424e84470a21 0x362c2894331976e)) (q (w 0x282512c21d0666 0x2bfc22640a18ce2 0x339c528c1ab1497 0x1ec05f80731523) (w 0x10cc5124aff9922 0x14ec6224a25966e 0xf3e1e7840a972f 0x1e3a5edc53b1881)))) (q (q (q (w 0xf2c32d878d12fa 0xa407c840d050a 0x14045b085550e5a 0x120419f8645022e) (w 0x33423f818d0a72 0x2f6c0ef8a631516 0x305418782d505ae 0x350432240f99916)) (q (w 0x2a2c1b08555031a 0xb7408b817703be 0x120464880df15ca 0x3e45ed875d0a72) (w 0x1efc42f40f99916 0xd863e188b710e2 0x34bc56b8645050a 0x6d413080cd1752))) (q (q (w 0xc3c16a82d7165a 0x1cb6405807288ff 0x2b5c19e811f168d 0x1f0e03b807b0442) (w 0x19140da826106c1 0x1ec64589d905ba 0x283c06f436180ee 0x11fc3e1828506c2)) (q (w 0x28464580f900ee 0x2a9c28b85b281f3 0x14e45d483d913ee 0x29440c843618902) (w 0xd8453f82230ada 0x2e5c3ae85391922 0x1d9c144811886c3 0x1e6c3ce8b390c7a))))) (q (q (q (q (w 0x11fe52b82851afe 0x152c2b7849106c2 0x2844c38af503c6 0x148c0f345b381f2) (w 0x14e42b589f7017e 0x1e244bf8bbc92fb 0x32444be8ba914fe 0x2e5c3ae8539085a)) (q (w 0x296452683ce92fb 0x5a42a885530a22 0x14ec08e8c9101c2 0x28dc23a43cf80f2) (w 0x207a4bfc48107b2 0x155428b82850a96 0x155209ec33f027a 0xcdc0bb8217166e))) (q (q (w 0x25fc5d4813d0672 0x1d7429c84811922 0x3e44be801f079e 0x46209ec0a10b66) (w 0x1e7459c876714a6 0x15bc1b08d7f050a 0x16c40f1854f0a96 0x2842d98987027a)) (q (w 0x154c602413d81f2 0x16c401e83171736 0x15b4561848683c7 0x32444fb807314a2) (w 0x3504475872c86c3 0x8841b08b37093a 0xd8611083371922 0xeec5a2835110e1)))) (q (q (q (w 0xf3e2a58d951672 0xf3c294836108fd 0x78c2a5856f0922 0x1ec07c80a1130e) (w 0x31a207cc13d00ee 0x261c2a7854b02f2 0x3e42be413d8ade 0xd4408c887481f3)) (q (w 0x1e744a087670cb6 0x179c08cc6690f32 0x25c42168d311232 0xd86142811882f3) (w 0xd8c3ae853902f2 0x322c07c837f0702 0x1ec0f141798142 0xf418b86770712))) (q (q (w 0xf3e4d18d7e83c7 0x110629d815b0881 0x5e409e835118d1 0x15640ce885e827b) (w 0x1e3436e863d1456 0x2c5c46c828906a2 0x261c2b784910232 0x5e409e81e306c6)) (q (w 0x28207cc0a101f2 0x323a09ec0f912a6 0x35c41c48b370a76 0x2d2c08941799a26) (w 0x14ec08e861b18be 0x24ba089c38900f2 0x1f0c1e084250bba 0x155429c875d1b0e)))))) (q (q (q (q (q (w 0x256c15e80cd01e6 0xd6c29184850e7e 0xb5416b8a03176e 0x15520f1c0a10612) (w 0x614280892701e6 0xcc415c833b0576 0x1f2c6988d830446 0x2b5c2168643094e)) (q (w 0xcc629c830911ce 0x23fc5be80f3124d 0xae415d846b0aaa 0x196c32c833f0a2e) (w 0xc246bf87991282 0x1204198801f12fe 0xd8c1bf8b710a72 0x3e40508bdb03c6))) (q (q (w 0x27c6c140a1827a 0x2b64334409f9812 0x1e1c6a489311752 0x152c369865b0a52) (w 0x3ce29184271812 0x261c07989a70cb5 0x280c19f8bb706b6 0x3ce050813d01f2)) (q (w 0x2cdc25389d31b21 0x35c40bc83990712 0x174c0a541e39a26 0x14ec3ae805704c6) (w 0x2ea408f8b010a72 0x78e0f1856d0ad6 0x98c5d4856b0bad 0x302402b83891232)))) (q (q (q (w 0xcc629184271b22 0x179402c83f50ff5 0x78e0f18331176e 0x2f341dd854510c5) (w 0xa146bf879d0ece 0x3cc1b181e3130e 0x19c407c813d0142 0x3ce25e833a8143)) (q (w 0x31fa050c0a1092d 0x24242eb85e70a96 0xe8440589711752 0x145408f8617166e) (w 0x424f84d30112 0x2c9207cc0a10a6e 0x29e4186883b0756 0x78e2a583ce827b))) (q (q (w 0x19643c689251409 0x145408f8c69027a 0x145c07c81e30112 0x127c26983cb0c2e) (w 0x4f605085370002 0x3e409e8363079d 0x28429b86170a2e 0x4f62b0854e81f3)) (q (w 0xb2419f86e50db6 0xb8414483630296 0x16e408f80cf0496 0x25c45d48407130e) (w 0x92e060849f1016 0xcdc19e823f1b51 0x2bd41b0423f9ad6 0x8fc1b1837f01ba))))) (q (q (q (q (w 0x63c0c68ce3186a 0x7c514803b0c8a 0x3e41ef83db0496 0x127c26a84d318d2) (w 0x3e605085370002 0x47c46581a70075 0x149459b8515176e 0x134c30b80890a46)) (q (w 0x63e29b8001093e 0x19144058b011751 0x13fc5628bc4847f 0x28044c3823f050a) (w 0x19141d5818f12a6 0x127c269867101f2 0x28605085370002 0x10b42c28b610ba9))) (q (q (w 0x149429185170b82 0x2daa07ccb370436 0x32445b0844d017e 0x86c07c8b710b0a) (w 0x2f6c0278525166e 0x28432386410c7e 0x3e461085ba831f 0x13c1118487166e)) (q (w 0x8fe6488b9708ee 0x91c25a88330429 0xf2411085e5048a 0x8fc198811302f2) (w 0x3e46108a90842b 0x11dc0278a7f090e 0x622027cc91172e 0x91c25a8d171066)))) (q (q (q (w 0xf2411085e5048a 0x13c198811302f2 0x3e44fb404f842a 0x63c02783f107e6) (w 0x28432386410c7e 0x107c1e483b0809f 0x1f8c41d8ba90852 0x284320863f061a)) (q (w 0x27d44bc889a81f3 0x161c3c14189850a 0x3e416a83cb036a 0x47450c8189061a) (w 0x1c64889870f1a 0x25a41b1836f11b2 0x7c52b856f050a 0x28432380b5009e))) (q (q (w 0xb541878802809f 0x884610898b05ba 0x4ec07cc37f185a 0x14e429d875d0e72) (w 0x284323804f0a52 0x15440658bfc809f 0xc343f182d717ea 0x308457f413b8c82)) (q (w 0x1d741108c2d066e 0x2d846bb41898c7e 0x10b42918b3703ce 0x2a3c09d818917ea) (w 0x190431f8007022e 0x2845ed804f0c8e 0x104401e857c8277 0x179c48681190b62))))))) (q (q (q (q (q (q (w 0x2fd421685230fb6 0x4ec1b18b710902 0x191c320863f17b6 0x323a08cc04f0142) (w 0x2ea209dc05d0a46 0x2fc5b0844d1aa2 0x1c648811703ce 0x2fe320813b0c7e)) (q (w 0x1f6c0c4c5c70295 0x9ac0c7c5e5048e 0x4ec05f811302f2 0x191c320863f0232) (w 0x25fc5d441138142 0xc343f187cf1076 0x10544888a1e8233 0xec20f3c2850a1a))) (q (q (w 0x1e346c389df1482 0x140c2be8659061e 0x190431f81e70a2e 0x2f6c52b8647016a) (w 0x2f3210acc91000e 0x28643b381b50b0e 0xc3c3c6878f05aa 0xf2c11fc57d0cb2)) (q (w 0x19040f382150a2e 0x2d4142864714ae 0x270c327840a83cf 0x8fa10ac48108ea) (w 0xf2c234850d0a2e 0x46414281e7042a 0x13c32080071922 0x2f6c0898a57003e)))) (q (q (q (w 0x11a420541198142 0x19042878515091a 0x14342dd8b3683cf 0x8545d484690396) (w 0x16c40f3811f066a 0x2dc424086410c7e 0x2dc44bf83610142 0x2f6c08c836306fe)) (q (w 0x7c02780a10c8e 0x1e6c6bf401f8226 0x15bc248863d0a96 0x7c4c3828914ae) (w 0x7e05080b50226 0x13f42848b61013d 0x13e19b833d022e 0xcc40bc8057031d))) (q (q (w 0x18fc07c8221009e 0x14e43ae86470c82 0xc345ee404f8a76 0x13c6418da2813f) (w 0x28405a801f0a52 0x27c61a8734803f 0x7e338801e809f 0xc3402783e5063d)) (q (w 0x1e5c5c8885881f3 0x197c3c689df01f2 0x2d419b80bf067e 0x2cdc1d085170c8e) (w 0x22428a811d0c2e 0x3e629b864109a6 0x64452b819313d1 0x243416989f30476))))) (q (q (q (q (w 0x135431f80f916e2 0x185c59b83a10a2e 0x134c0448515023a 0x28400f85370c82) (w 0x9ec05f40f98ce2 0x145408e863f03c6 0x148c07c86710c82 0x191c30b80890a2e)) (q (w 0x284320853709a6 0x294419b40f9803e 0x36c54d83250356 0x190431f82e30a82) (w 0x58c00341138c8e 0x295c5f54007823a 0x261c29b8641017e 0x1645b08188817f))) (q (q (w 0x4ec1d78d710fb6 0x16c418b8c228233 0x97408c8b8b06c2 0x2fc1b18ce100ae) (w 0x44c32380b50c7e 0x190426a8007186a 0x28429b80f911f2 0x2003c671003e)) (q (w 0x2d400382ad0a6e 0x1662000c64b0142 0x1652003c59708e2 0x165200fc46d08d2) (w 0x3662050c5991842 0x2fe2ce84090316 0x75c0c58d9918dd 0x331c20440f98b2e)))) (q (q (q (w 0x121c309800e8227 0x165413486188233 0xec08941798b32 0x31146008011001e) (w 0x2c1444e41139922 0x218413c87848313 0x63e43988bb1b3a 0x16d20f1cccf09a5)) (q (w 0xfac26941e7889a 0x8ee1f388d4842b 0xea11fc3e118ad 0x143c08e80a1074e) (w 0xec2cc42478a1a 0x99c2ce40398072 0x63e0c788828497 0x186213dcd891759))) (q (q (w 0x24342cb42ad84d6 0xe218fc0a112e6 0x364a192c4a5094e 0x1bf2198c4a5094e) (w 0x11a447b4361888a 0x184448c439988da 0xb3c32b43a1885a 0x16c55742cf8b36)) (q (w 0x47c1b089008757 0x1ed42f3881e86c3 0xfd41e0c517067e 0x2e5c03889dd06c6) (w 0xebc02c821b15e6 0x1f6a1f2c001064a 0xe421780110c26 0x4ec1f2831f1922)))))) (q (q (q (q (q (w 0x34d409dc001064a 0x29cc19f8a0287cb 0x34bc3df8279102e 0x129425380710e5e) (w 0x1dd426e876887e3 0xf9425284a7093e 0x4ee000813b0b4a 0x311408982450b69)) (q (w 0x143c1e0833a8227 0x44c1b1831f023a 0x88c00083af00b2 0x311408c41138276) (w 0xc7c08e8c548233 0x19a21d7c2230232 0x179c1b183c1950a 0xcec19f83af07cb))) (q (q (w 0x88c089831f023a 0x44e000813b0232 0xcec19f83e50501 0x34d408c8223023a) (w 0x466000813b0226 0x46400786130811 0x169469a849f07da 0x4ec00980170226)) (q (w 0x1b5442c41138002 0x2eb426e8289113a 0xf046c781e10922 0x4ee3328a5a8233) (w 0x78644f85eb1139 0x1e344ef8b5b077a 0x191405a81190cba 0x17740d78249067e)))) (q (q (q (w 0x245412d81db03a2 0xc5c02041db8426 0x80e12f862d0406 0xb7416a830f1679) (w 0x191405a82030232 0x179c48a833f089a 0x21aa140c0010b2e 0xf9643983af96ae)) (q (w 0x14941928281066d 0x76c0008b370426 0x2cdc4038077063e 0x91c1d383dd0a2e) (w 0x5e41b08ccf0076 0x34d40898001064a 0x76e08980010662 0x1454292811d03cd))) (q (q (w 0x5c1d584330a1a 0x87448a831f066e 0x5c513811d001e 0x6264f6818883cf) (w 0x79a109c78d13be 0x76c08980011a6a 0xab40fe862c83cf 0x2ec430c825f1586)) (q (w 0x2b2413d4247839a 0x1e34373818f831e 0x6d41e0865b162a 0x3e42cb8b0906c6) (w 0x6cc2da80770c32 0x5e41f68013048e 0x104a123c33f002e 0x12142da8375149a))))) (q (q (q (q (w 0xd7415887010a46 0x195c0098247176e 0x5c089817907da 0x1904000849f03b6) (w 0xab419b424783ce 0x6140c3859704f7 0xcec0c585968503 0x16d403b811d0c32)) (q (w 0x44c00082470502 0x84c32d424783b6 0x91c2d281130326 0x2c52158c33f0002) (w 0x11020c7c3c1031e 0x1b9c0c78bb70a46 0xd8c0da865b0f1a 0x186405f859d11ee))) (q (q (w 0xcfc15885b500ee 0xfb408985a70026 0x5c00082470b4a 0x2fe0f3849f03b6) (w 0x6140c3827b0b39 0x186460e833a84f7 0x9ec2da8077023a 0x91c2d283ed017e)) (q (w 0x76c00b81130002 0x174205fc1e7093e 0x2fa089c21b0bb6 0x2cdc28640bf8ce2) (w 0x10b430887091a62 0x1fa403441db8742 0x1064024836f06e6 0x94c10786cb0e26)))) (q (q (q (w 0x243c2bb8199103e 0x1d5c22189130ab6 0x19743c6878f13be 0x18f20f3c1d3007a) (w 0x91e4ef8577054a 0xf24208835103cd 0x195a0f3c3b3016a 0x79c1e4841103ee)) (q (w 0x16542f382290a2e 0x79c483865883cf 0xec42ca83b308ce 0x1d40f1839707ce) (w 0x145c2918b37023e 0x1c00f850d0a2a 0x76c22a832109e2 0x405f8d31122a))) (q (q (w 0xef40ce885883c7 0x1e344ef8b5b0312 0x240428b81e78cb2 0x42d285a7016a) (w 0xa411d8d930c8a 0x24540ed81e30bba 0x78e00080bf1a62 0x63a114c481047d)) (q (w 0x1e1c37389310276 0xcfc08c86590f1a 0x145c2468a8b0452 0x7340ec850d0712) (w 0x1e4003801f036a 0x245400b81db00f6 0x8540f18cf9016a 0x33e43278001017e)))))))) (q (q (q (q (q (q (w 0xfa08cc1e30002 0x195c613855501fa 0x2eb207ec3e10902 0x24c409d83c106de) (w 0x1b9c0c7865b0f0e 0x4ee19f865b0f1a 0xf1409d8995176d 0x2a2c28085dd01fa)) (q (w 0x7640c58389067a 0x1c00f81b5039a 0x2fc0ed807b00f2 0x19040f180170002) (w 0x76422440fd8232 0x350419d83890486 0x63e59b8501042e 0x4ee0da813b1515))) (q (q (w 0x45c285899500bd 0x85e19b8339042e 0x1444234846d0b39 0x85c0d981910666) (w 0x7ec2d383890276 0x76c07e85dd002e 0x1ec0f18119031e 0x4ee00080bf00f2)) (q (w 0x85e0ec865505a9 0x277c64189ed10e5 0x2362114c6690f36 0x64c1148b150426) (w 0x85c1b183350322 0x4ec0ec83990a22 0x63c07e85a503b6 0x1e403d81e30232)))) (q (q (q (w 0x265209dc001017e 0x69c30a42138842 0xc2428882b90576 0x2edc50183890732) (w 0x17740c7813b0426 0x1e407e85a703f6 0x405f81db00f6 0x46432081e3002e)) (q (w 0x79c58a40bf8ce2 0x16942c589d5148a 0x11b423482cf0b4e 0x14541b183890a2e) (w 0x1d408f8c911202 0x190c31f807900f6 0x2fc2b285690ace 0x27f429a40fd8002))) (q (q (w 0x31bc0a885a70ec6 0x1c400c8619004a 0x3f41b08b7f00e6 0x15942b485670c86) (w 0x2fe3388001017e 0x2c6c10140fd8a72 0x262c01d83dd04ca 0x24540e88bb104ca)) (q (w 0x3f46a5831f0142 0x46605f80010a76 0x4ee13082650b2d 0x5463c3893114b5) (w 0x63e12f825b0b2d 0x45c02f854908a5 0x145c19f85130492 0x14a40a886590cb6))))) (q (q (q (q (w 0x35e20d3c5dd017e 0x6bc0d38251101e 0xe7c1d3818f0232 0x352c09d898b0076) (w 0xc7c0508537122a 0x407e80bf0a76 0x2c3c00680388233 0x10bc01d418f8a76)) (q (w 0x184c11085d71316 0x28418f818f0232 0x407e80bf0a76 0x63e113833c8233) (w 0x92a0d3c1510cb5 0x35d419e41af855a 0x2fc55581af1316 0x42ee802901fa))) (q (q (w 0x54446c40298232 0x214c1b7852682a3 0x54443a887310ce 0x194c1bf82d4835f) (w 0xa42c781af0c8a 0x245407e85291a96 0x14ec00081190b4e 0x179c3df4029817e)) (q (w 0x205c60c85350032 0x76e29d8b0f001a 0x175c28484510295 0x78e60086130442) (w 0x3f405f802903b6 0x408c85a7122a 0x78c52582808053 0xc7c00785b5043a)))) (q (q (q (w 0x1e2430c80f88233 0x46403b811d02ce 0xcdc54d815081f3 0x16d410e81e30366) (w 0x169c05a8529001e 0x24540148cf901f2 0x46600080bf01fa 0x59c6338789035d)) (q (w 0x169c3298119023a 0x24540148cf901f2 0x3f405f85290002 0xfc42e483888053) (w 0x642d385e703b6 0xc946c987df00e2 0x3f405f80011a5e 0x3e601484a7094a))) (q (q (w 0x9ac2d283ed1581 0x3c10e833d063e 0x62c30c8ba68233 0x1dc0b3833d0f12) (w 0x127c28380f90232 0x2fc0008029094a 0x11cc2ca402981fa 0x19c401440f988de)) (q (w 0x3f64de800e8053 0xd208cc077031d 0x546208840b1a4a 0x10cc20987010755) (w 0x47c604814b15f2 0x5442c8803b18de 0x15942b485670cae 0x18fc2a485470a72)))))) (q (q (q (q (w 0x54600080bf0052 0x2cc4132898b00e5 0x1cc130898a831f 0x63e0c78c6f0b36) (w 0x63c4b982ad0b35 0x14dc29c815107da 0x15942b48567017e 0x620a8c0010052)) (q (w 0x159c5bf8c5b01ae 0xcfc0d340d78ad2 0x401485650a52 0x47c006814b017e) (w 0x169c014852901ae 0x2fc29c800102a2 0x262c5c98a24831f 0x344ea837f0756))) (q (q (w 0x47c006814b023e 0x14a429c818f01ae 0x169c2b28567017e 0x401481510b16) (w 0x54637389ce81af 0xfa06bc67101ad 0xe9426b865701f6 0x63e321863f07c6)) (q (w 0x35c08e81670231 0x2fc01485690aca 0x2e245ab40298002 0x35e18a87ba817f) (w 0x21a208cc6130bad 0x224c42b889119aa 0x17ac39988a6834f 0xc346128a70835f)))) (q (q (q (w 0x184c5bb41b383a6 0x3e400f851483b7 0x303c6108b6683c7 0x7ee1a88c4883cf) (w 0x1d32101c2f31079 0x166a109c28906a2 0x16c48b421d83a2 0x89e6d68433144e)) (q (w 0x8a643d87a310b1 0x18d208dc11b144d 0x8ee13f820b048a 0x8fe13f81a90415) (w 0x26ea121c30705ad 0xe9c51342498c7e 0x18fc621424b88d2 0x34e4460887684a7))) (w 0x4b7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711991515),(2,14647012050793696116740),(3,1044962122311262374),(4,968378385838825631),(5,1387139475112747028),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,188186834760201105790816354310),(15,1044962122311262411),(17,20855925909872747059740678),(18,873787397950546031),(19,14462675240287337824262),(20,16711901371),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,8560329705972988919954),(29,109414427410578),(31,11275534473),(32,13423018121),(33,13423149193),(38,15089778950057228369924),(39,9187406393047214530718),(40,25501802525),(41,3112989),(42,8120664120),(43,131404458803358),(47,13691617436),(51,89620667891861),(52,14942214005766452543494),(53,65893467778524844538429586),(54,1387139475247112212),(55,207262103044125),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,12080996517),(67,8121073719),(68,126457461932231),(69,97318457401512),(70,62129789452329),(78,134155586429075),(79,1121499123834806441),(80,8560329705973794521246),(86,11363446580123690835993),(90,16712114228),(93,85772108734610),(94,6789212551180748734600),(95,24764047433),(98,229254751510547),(99,17115575191170419564760689313000325124),(100,28317832031714857941190544562782150670487830790150),(101,9187383865151929393300),(107,9187577554023518478489),(110,819742003801809042),(111,963857191877664914),(112,963870386017198226),(113,2721010816037619318191317734558429406595293336),(114,963870386419851410),(117,8892389092256921264297),(121,846779545692602517),(124,1044962122311393487),(126,8892375605648972603550),(136,131952670105653),(137,8892402629447102455981),(140,8671010170415783207082),(141,579423041849166354041235824787),(144,15385025941027131113508),(147,562165081495519316631958159016609311752198),(149,1441185969377509405),(150,6491123774565774360724352868352029),(152,130869614444426742494085140),(153,98966247514167),(155,968380583385489559),(156,25569353796),(157,1044962122311000235),(158,93096143583393308243058741),(160,8855437067760981745813),(161,72543740459100164370964637),(164,25635856415),(165,103366643802266),(168,1896049531674861590),(170,1032473126219815922666714988611),(171,119857573224594),(172,8892371093252916822070),(176,1720503712730660958),(184,1297054836638056472),(187,10805797016),(188,72544183298066368863781062),(189,175926021652497),(192,1342104577746755623),(193,1022656044101540738214270124036),(196,195728774856740),(199,75264192600717190279798952),(208,10773132750418941878306),(211,72544183090872744565129274),(213,98967523492005),(214,94569275629730),(215,1053959973971566703),(216,98967590576290),(217,9187523510829667770537),(222,196819493969961),(226,10846928735012546469922),(227,10847144907794660253730),(228,1860115301179146334),(237,8671014676765800259753),(238,819750800968704162),(239,1035923583082487970),(240,1080992566852051016),(241,70126220951344472349335706),(243,594283460734921598935651041416),(246,1333096279584350215),(248,1333096278779002897),(253,50581226299412),(257,756688304107593752),(264,6369414459848786694579663816376346),(265,414361955735085076),(266,1040453574143393999),(267,9187528014426879221923),(270,8781695141206178521257),(271,1058459173606678686),(274,71939794188730202393526444),(275,579423041849166354041236045975),(276,792342078148995617089089142843),(279,1441185969377484837),(280,11216124833512066236456),(283,11476992165),(284,8781708649255677673628),(285,596759038582046463027678879880),(287,72846340749793457857699976),(289,855784546662293654),(291,15532599907911465345045),(292,9039976580387846873251),(293,70730351788228314501013658),(294,792373507637275007030577659936),(296,1040435979876753583),(297,74055377348943474150629534),(298,131955757473878),(301,136351657132089),(313,111232612894809131904811055),(314,1441185969377484841),(315,1441214007326736429),(318,72846340749794557503545480),(321,131953275027628),(322,131957100691567),(323,73751633161954827477205143),(333,810731503931039768),(339,18740564065546316900859940),(342,1080995317913600191),(358,109963243364404),(369,8191322758109136871586),(376,819747501359702073),(385,27985240141),(393,616566682529702619482894418056),(397,8781713157804248031390),(399,8560329705973794463902),(401,1486240109874995269),(403,117659824758836),(407,16644751512),(416,136904634220602),(418,1558297154291458074),(420,1121530463204483225),(434,3959873562),(437,14647174186978827886626),(443,210014304690223),(444,210013029621791),(446,14094708618988599263263),(449,12819316918),(450,1040435979809480854),(458,175925887434769),(462,128451984265228652957433923),(466,1044959921610211464),(469,13758865588),(471,1603391430587146292),(477,925799),(480,7382483004),(481,126457259958374),(483,13691822274),(486,905323042246467737),(487,1080992568865161278),(489,210019204644974),(490,1612345298024849487),(491,12027664488512367419458),(498,1603410123627593780),(502,963883583378350274),(503,1035941177416278210),(508,229253677752355),(509,1004413231111372936),(512,102266795712570),(515,106663500767381),(516,589329282504779927391449628818),(529,8781713157805590569165),(538,3416123),(550,103915929772188),(555,202317723590735),(558,93700606493219322716291184),(559,6308986939),(560,2545889393294543290374),(572,136904768413877),(574,1513254010252525640),(579,1071985916682657955),(580,968380583385440407),(582,14832672962),(586,1396172514837061685),(589,14647124667723489001476),(596,119861130453155),(606,10403119253),(611,940858006714560344362946969604),(614,122609707712663),(625,15237289858851003482134),(659,62129588125737),(666,927837192025522216),(673,1121530463808463001),(674,60480052191273),(679,131956831617048),(688,1387141674270367769),(689,1612349146650714147),(695,131956832125014),(704,1040444774828761246),(730,8523323606392395554974),(733,8338707537522083545251),(738,1040456323392266441),(741,98966248038452),(742,8855365003568129228912),(750,16108069098),(751,8781708649255744790698),(756,8191322758108666937497),(760,970579147049783329211019296774),(765,1486237360290619461),(789,93700901641122298884218921),(792,8892393622246505341086),(793,8191322758109472342169),(798,231453774987314),(817,8120655928),(822,14094393464882962612286),(823,25502113869),(826,14351864145614343290884),(827,860288694569083016),(828,14499438098204019703812),(829,72845197051658138817970329),(830,14610163604140780027908),(831,13872879385020057501817),(832,21542699061),(833,58830785069094),(834,19932323896),(835,3514697),(836,3547457),(837,25501802541),(838,14315015698961427202052),(839,14499483139698522718212),(840,14794640053176776130566),(841,14942204997467551956996),(842,129660688624812113319378964),(843,14351918195407746891782),(844,579387977797812130688010534940),(845,14610172612439680614406),(846,119988027662287466500734994),(847,117659958976566),(848,15089787958356128956422),(849,770107),(850,131956831895610),(851,3449113),(853,129660910084843282132140099),(854,9150512907099087233144),(856,193132549993065123368197554182),(858,3252517),(859,1121500773102297254),(861,3252519),(864,3449129),(865,71939646596776409353797790),(866,3547433),(867,3186987),(868,3219755),(870,23891632196),(875,3514711),(877,3416373),(878,3449141),(879,31132348864501445294366740),(880,3547445),(881,4464391319804625338390),(883,3449143),(884,8892402629444485013660),(885,3547447),(886,3383611),(887,3416379),(888,3121467),(889,106663500726277),(895,3383643),(897,3416411),(898,229254751731762),(899,3219787),(901,3252551),(902,3088681),(903,3187019),(904,3252569),(909,1711412393856794628),(911,3449173),(912,3383639),(913,3449175),(914,106663500726289),(916,25233924137),(917,25502113852),(920,14362288145),(923,235235811468354868127023104006),(926,8523364145387386757278),(928,23958765630),(931,6912581673),(933,24092983358),(934,3394471156330082484244),(936,3383659),(937,3416427),(938,126455917600820),(940,195719647174733),(941,130304208838818),(942,1080990368231964830),(944,25504284770),(947,3481969),(950,227055728476210),(951,1053948976305422442),(952,15533275520426828382258),(953,873798394140835894),(957,8120926264),(958,72846340961481333518287016),(961,126457259802711),(964,1058450378587398298),(965,131955757875312),(970,117661167435830),(975,136904701288617),(978,2629691),(979,2629692),(980,117659824365620),(982,210014103625815),(984,995396682987520148),(986,8781708649255677542556),(987,34088887451696),(989,1121530463137636536),(995,9002839869818775290004),(1001,1035932928931324066),(1003,132507057873052),(1004,9187311813598091051032),(1005,8855509141299683492042),(1011,3557179417),(1013,968378385838825619),(1015,1080993118420090992),(1017,100065759141929),(1019,100066833662009),(1023,1071984270166769859),(1029,134156190892195),(1033,25636356127),(1035,927840490963058740),(1037,98966247645236),(1039,60479314051132),(1041,1085496718316462281),(1043,210030746722351),(1045,981897980142665818),(1047,23891075107),(1051,9002839869818708189336),(1053,855785096552456355),(1121,100066833408057),(1122,70125113957521374682841241),(1123,968389381894627481),(1124,8560329705973257412771),(1125,9187325324954111803538),(1126,3121509),(1127,23892107367),(1128,14462598659850004201478),(1129,1582191371073917402547305542893572),(1131,1040453574143393993),(1132,3113013),(1133,210014103363639),(1134,1878135197381599339),(1135,3383607),(1136,7010587002960048496790),(1137,1022435323785953426),(1138,968389381626019986),(1139,75264303276668684913254568),(1140,109963645739066),(1142,12629004730225485405604926999238852612),(1143,9003078573244483543204),(1144,8892402629447102578844),(1145,4058562950183015301158),(1146,134156191064274),(1147,1071983718196240547),(1148,1103503968926556361),(1149,3481957),(1150,66527030706232),(1151,106663836426386),(1153,3481959),(1154,14130485214428430385174),(1157,11806195463340117188633),(1158,131404995747998),(1161,199018987479114),(1162,136904365981877),(1164,1071985917487964323),(1165,1769969080590188548),(1166,23891599396),(1167,195719647010852),(1168,125736218285663139576324146),(1169,414363605069635620),(1171,1121496924677259414),(1172,1035952722691031239),(1173,3137879),(1174,195719982514212),(1176,3383679),(1177,25300811838),(1178,136904768397481),(1179,1098979476295163925),(1180,1044962122310475815),(1181,125736218285663139643449394),(1182,25637412926),(1183,118211594150038),(1184,3416445),(1185,8633923006041897058458),(1186,8523395679382683541654),(1187,1121523862712033332),(1188,3481897),(1189,25502122043),(1190,1121500773102297238),(1191,441400596197990425),(1192,25636233278),(1193,136902688022697),(1194,991285),(1195,3088705),(1196,544992184458739750),(1197,9002839869818506772631),(1198,66527836225592),(1199,8781713157805590405283),(1200,66526762221624),(1201,3449209),(1202,131954214576300),(1203,1040453574143320214),(1205,3416421),(1206,14698602646),(1207,25636249679),(1209,113262516822174),(1210,8781695141208057897161),(1211,8781695141208057634991),(1213,196819494158374),(1216,32439351549972),(1217,62266468922716128655122568),(1218,3394471156330082484260),(1219,131956831862838),(1220,210013633888335),(1222,23892639749),(1223,102266796671027),(1224,3113019),(1225,53881573138485),(1227,3800470677031586553897),(1228,117660227665978),(1229,136904768397465),(1230,25636356151),(1231,3440693),(1232,3137917),(1233,3137628),(1234,64685132308770366667554967),(1236,1004403882242261128),(1237,1040432681274597526),(1238,1040455772024987687),(1239,118211393167510),(1240,7932928714643200041113),(1241,70124486727690471777525896),(1242,25637544030),(1243,210019204644958),(1244,1121530463808725176),(1247,995413729310507164),(1248,70126220762173494508462216),(1249,1663173),(1250,2924636),(1251,6577422404),(1252,1387141674136125465),(1253,25502122037),(1254,170427993727014),(1255,1396149973036736534),(1256,23891558477),(1259,3959857177),(1261,195719647043657),(1263,3449189),(1264,9187577530382810521764),(1265,231452701007907),(1266,2924604),(1267,28253634596),(1269,196819762864198),(1270,23891632164),(1271,66527030583337),(1272,1044962120432017571),(1276,210014305083486),(1277,8892393620597372223599),(1278,202317723713577),(1279,604183051523700996383073190044),(1283,10920981429183024775176),(1284,11363464596172608708628),(1285,62129789698128),(1286,210014305083451),(1288,1612349146650828835),(1289,1441214007125401641),(1290,25636429871),(1291,1116992771199557683),(1292,3449191),(1293,190221619118106),(1294,11363464596172608667673),(1296,423369154989801510),(1297,434217),(1302,14094753658283743445023),(1303,62129588101161),(1304,66526627987512),(1305,7382745180),(1306,8855473083356747104316),(1308,3113149),(1309,202317723467817),(1310,25233924149),(1311,208913383776309),(1313,25636487227),(1314,7382728766),(1315,8781695141208057520291),(1316,8892375589155761365145),(1319,1715905546915610656),(1322,3691421718),(1323,15705358435),(1325,1720507014755827806),(1326,1396148323836420134),(1327,109963377303606),(1328,128655343566909),(1329,113261375971486),(1330,122608365813934),(1331,1076469725167837367),(1332,11806425146921314615337),(1333,210012559884319),(1334,2547765),(1335,1414163272303042586),(1336,1040435979876753577),(1337,62129789435952),(1338,196819964190758),(1339,8892402629447102603466),(1340,134155586986199),(1341,968389381894381715),(1342,8744680039376146169992),(1344,210013902397534),(1345,571996610686834115616328450210),(1347,8560226109437798326425),(1348,9187383865151929393302),(1349,855787295844130979),(1350,14094393464880010543198),(1351,12080865429),(1353,122060220317767),(1354,3088444),(1355,11437481256048577101871),(1356,927851486079336520),(1357,927846539149631651),(1358,15532428756830967447588),(1359,15385025943226355720242),(1360,2924597),(1361,8560329699926614810820),(1362,122060489285830),(1364,3375163),(1365,1040455772025512107),(1366,8781690634858913194150),(1368,25636356155),(1369,1035950524204638402),(1370,13577884594529976844312),(1371,14094150241910547791896),(1372,136355080102089),(1373,25233924151),(1374,1004420926081917090),(1375,9002961468658854166680),(1376,1071983718196175011),(1377,1076484567500882083),(1379,1441184320110125104),(1380,1396149973036736550),(1381,8781713157803979694253),(1382,11437260581316170539046),(1383,1541591888941272553707278082113540),(1384,136351656640575),(1385,98967321780281),(1386,126458199302230),(1388,1058450378587398255),(1389,206716306628649),(1390,1582216135013560243774555336785924),(1391,70126220951341722899071142),(1392,3137857),(1393,1720504262822486110),(1395,968378385838825625),(1396,14362935448),(1397,999917328870596761),(1398,569483248557709473859642834972),(1399,206720266993785),(1400,66526762221609),(1402,1121530461124108441),(1403,927837191354384408),(1405,195717633581097),(1406,1950092727270375456),(1409,128657222557782),(1410,23891353636),(1411,136355146301539),(1413,1040449725517078678),(1414,8523364151435908800665),(1416,1769960285570908164),(1417,8892402627248079429833),(1418,1080992565509873716),(1420,9187446935889221238937),(1422,13208364209366475989071),(1423,2916357),(1424,1117021365884354671),(1425,119988322814695694584037380),(1427,50033618042933),(1428,25501851693),(1429,1396148323836420118),(1431,8781690634857772146863),(1433,16108069021),(1434,134155586986131),(1436,14131286924439724556400),(1437,231454110531634),(1439,25501851701),(1440,11363464594523139940377),(1441,210014103625807),(1442,6308741180),(1444,1121530463808970936),(1446,21542715454),(1447,195718237560873),(1448,210014305083454),(1449,134705074331846),(1450,1333096279584350225),(1451,23891632201),(1452,202317723713553),(1454,927841590474686518),(1455,195720250826793),(1456,130304812941468),(1457,231454378729513),(1458,14056842373115293614154),(1460,24696987665),(1462,27984879669),(1463,3959857193),(1465,8892389116999288766630),(1466,210013633863759),(1468,9187518980837935972488),(1469,15532464787827211018276),(1472,100065961246871),(1473,11363640238757300838436),(1474,1896048432230342692),(1475,1441182670305599513),(1478,62129588174889),(1479,1896048432230342697),(1480,28253265961),(1481,104466155413658),(1482,170980635459634),(1484,25569280068),(1485,70126184003807081819349128),(1486,1085495067035615368),(1487,2089303612203088261587729672962052),(1488,209463542431794),(1489,170849024859902946555495235588),(1490,1399617497595567998504921670402052),(1493,3440700),(1495,136905574121529),(1496,9187550532427431878822),(1497,62129319673904),(1498,98967321255991),(1499,112162871140533),(1500,1751954682080706564),(1501,64987510716053442156486706),(1502,1062978718233223331),(1503,107212853936277),(1504,896282853212880934),(1505,1396146674501828646),(1507,14094708618988599263279),(1508,3416117),(1509,210012828524606),(1511,3113037),(1512,58830784872510),(1513,1711563576638349353),(1514,210010881908759),(1515,14352066847730554765318),(1516,70126220762172394527023240),(1518,842274297670394025),(1519,30789882757140),(1520,3691421716),(1521,1058450378587496602),(1522,28186476597),(1523,945813394018091088325082480646),(1524,1121530463137497257),(1526,752167665137139768),(1527,8783325722634815649308041483272233),(1528,210560168140841),(1529,210013902397502),(1531,210012828319775),(1532,8486331036854419472534),(1533,986406529988288662),(1535,3113005),(1536,1062978720179380399),(1537,102266795696182),(1538,64684320570944889677881480),(1539,441402797100351538),(1541,15235383493),(1542,3113051),(1544,11437526295343385591830),(1545,604184259195119492702319968408),(1546,1121530463204597913),(1547,968374537346662553),(1549,1035941175671111782),(1551,999917328870596767),(1552,131405465313438),(1554,70126220951329077441519782),(1555,1044945627757691016),(1556,9187406390848056967318),(1557,103915929829525),(1558,9039976582034362949807),(1559,3691421721),(1560,6577422409),(1561,23891599428),(1562,113261375897751),(1563,136355549855864),(1564,100066832883765),(1565,837768498012176421),(1566,53882244448306),(1567,62129319632937),(1569,71032730758513574441935006),(1571,60480052453449),(1572,414364154758340628),(1573,117659825012788),(1574,210563859537958),(1576,3137595),(1577,10994736877532027912235),(1580,901179),(1582,102266661879860),(1584,1067454278904684692),(1585,8120655927),(1586,968378385771602073),(1588,131956831846452),(1590,6308986935),(1592,1085494517682479270),(1593,1121523313560445097),(1594,873787398823288983),(1595,109963645616191),(1596,1117005968963780728),(1597,170427993628707),(1600,118780614642323914401824772),(1601,3137589),(1602,7382482997),(1603,1053925883809447993),(1604,100065759666233),(1605,1121530461124223145),(1606,8781708641010212880551),(1610,7933005280234777591958),(1611,1040432681274646678),(1612,9002857885867424587929),(1613,72846562344937562890952873),(1614,72846488553457668425375913),(1615,72542412176413472540459100),(1616,8781690628810659405990),(1617,71939646596776409353871518),(1618,92370051023005),(1619,127008827957394),(1620,855784546662473897),(1621,72544109294885952004866184),(1622,571995401465830571959456817302),(1623,1040432131384615062),(1624,963883581633183830),(1625,8523364145386782736542),(1626,62129789435945),(1627,1040435979809628329),(1629,1085498917339250839),(1630,1076489519061254295),(1631,1878061524934475818),(1633,131406606360739),(1634,8781690634858913095846),(1636,1441185969377550368),(1637,13423018105),(1638,71939609631197679930499218),(1639,1040449724778561682),(1644,1022418282630906004),(1647,126458467762269),(1648,105015575634078),(1652,126456320278591),(1653,520010941697286677950813439790964336017412),(1654,8855491099960051826794),(1655,1080966177231274096),(1660,134155922456739),(1663,999917327796682898),(1667,117660227100730),(1668,131955757547603),(1669,102265185853589),(1670,131953878425658),(1676,102264782921786),(1678,206720401080441),(1679,12483723325),(1680,9002857884217351807124),(1683,13758865594),(1684,208919693000796),(1685,128656283213930),(1688,120410684907682),(1690,136904835875026),(1691,14362935417),(1692,136351656124469),(1693,963883581633183865),(1697,136351522422845),(1699,6937178365188859002608141187301398),(1703,968389381894348947),(1708,128657222738026),(1709,34896808357880741114732749617498081083988220444678),(1710,7748506314299954946196),(1711,117659019452473),(1712,9002835366218879410324),(1714,117660227412026),(1718,113262516879511),(1719,873798943896707223),(1725,7382728763),(1727,1720507014756220990),(1734,126458199482470),(1735,131953610063935),(1738,1720507014487392350),(1739,9150639029328660070468),(1741,109963377582134),(1742,128655075131455),(1743,12961514535936590303655315639092953092),(1745,1720507014756221022),(1746,1414164371814653994),(1747,62129789427753),(1750,8191340772507713486999),(1753,92369178271801),(1755,109963646017594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2468245 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204212fc03d1735 0x9f213dc81516aa 0x1452140c30b007a 0x72c16e424b8496) (w 0x8762d4821c8563 0x2bd40e8863f1761 0x15942d381da859f 0xcc61de88a0864b)) (q (w 0x1e2b481cd000d 0x1fd2199c20f0b85 0x344121433589be 0x18fc2b487c68487) (w 0xdd61d383ec86c3 0x21f21ccca8f0201 0xe8626f888b18c6 0xe4a1d3c34310d1))) (q (q (w 0xec613c81bb0d62 0x1dba1e2c71b1475 0xf26008800d001e 0x21942d48b571141) (w 0x1d9c3c689df13fa 0x49435843e78f1e 0x442e64125828e 0xfb62408a86828f)) (q (w 0x2d5a1f8c2e910a1 0x1e34430885913be 0x244a1f9c9911b4e 0x2fbc3c943f58bd6) (w 0xd441b789cb133e 0x9e4340838c8833 0x33c666441f86a2 0x6940e58206884b)))) (q (q (q (w 0x39601b80e50853 0x3c07283df184d 0x39600b81a51366 0x10ce24984911145) (w 0xe341c782711b3d 0x11062d381b284e3 0x14f44b944438c7e 0x2bac16c82d70a7e)) (q (w 0x101402144458c82 0x128447f82b8880b 0x2f606a80bc8893 0x363c43a89cf1109) (w 0x2e4c615833888a3 0x21ac4c0888888a7 0x119e1b7887e88ab 0x322200c3690801))) (q (q (w 0x73456f40c98dce 0x190c25284a70072 0x11ae6388c348073 0x26da237c6471691) (w 0x48a23ac7871262 0xe24545833d06ba 0x138442044778316 0x12165c28baa88ff)) (q (w 0x125e32c88cd15f5 0x2c2c58980d31975 0x12d63d28ac6893b 0x2d3c155855d11d9) (w 0x1b7431e834d069e 0x1e6c15381b713be 0xdbc4ce82891442 0x6de1798279033a))))) (q (q (q (q (w 0x3e4050816509ad 0x2d4c31f8641054f 0x13440b280a0869b 0x33c07e8036869f) (w 0x39401d403781a6 0xf418880d3019e 0x235c1348abc81cb 0x5c1d187ff0b32)) (q (w 0x5e1f18c27074a 0x3401d80351739 0x2a62134c00f0022 0x9a663c826909ce) (w 0x179c2fc88f10791 0xf26245840c874b 0xb7c17782d90ee5 0x298c00683a512ba))) (q (q (w 0x16c61a8011001e 0x306c1e389c30a6a 0x16842d783c90a52 0x32c454c88e319fe) (w 0x30d413484df09ce 0x44006803b006a 0x31e2134cc79001e 0xb6433f43a59a76)) (q (w 0x25743cd82df12c6 0x33fc29480250cce 0x31e41348019074a 0x3c0068c3514c6) (w 0x146452242698022 0xb645ae802506de 0x127c4158c3514c6 0x44006800f11ca)))) (q (q (q (w 0x19542a48410804b 0x9a467f803b006a 0xe96008800d001e 0x2d7440b81b70a69) (w 0x2bdc58c8315062e 0xac1d28a9909d2 0x123c29487250de6 0x9a44728cff004a)) (q (w 0x96008800d001e 0x9a40128671028d 0xae2d58b9c804b 0xec26e8c271531) (w 0x340128cb1006a 0x1afa0a3c00f0022 0x6fc2ac81e90242 0x51c2d28c1b033a))) (q (q (w 0x205c29a828904f2 0xc3c18a831716ba 0x642708af705be 0x32c426e8a990056) (w 0xd401d8269004a 0x51e007800d0022 0xdbc4ce8ae10725 0x9e441582e70a56)) (q (w 0x35c5ae80010a6a 0x5ac61486470626 0x640a381051306 0x138454c8af70056) (w 0x298c0128cb109ba 0x3401d8035186a 0x36134800f0022 0x3e24585af0821)))))) (q (q (q (q (q (w 0xa0a008c2350409 0x2f3c34740258482 0xd65ab88828057 0x250a01dc6770711) (w 0x238c2b580d30246 0x320a3c4a10c8a 0x1c603a807300e2 0x48c0a583890671)) (q (w 0x1d65f4823680e7 0xaea0dbc4a109a9 0xef442241e98612 0x90603d8388846b) (w 0x842189c4e91111 0x4363648679021a 0x84633382590cd5 0x1e6a072c3db01c9))) (q (q (w 0x2e41af42599676 0xe962498c3c86bf 0x23ca007c03d001d 0xf262f38599036a) (w 0x2dca278c30715cd 0x10f451d44fd8aca 0x1d7c18186050cb2 0x250446886a10d1e)) (q (w 0x140655e84da89ff 0x140e307860d0019 0x141e0e985a309f9 0x14263bb89311519) (w 0x129625384a500e1 0x332c42884e91141 0x14d619783e30a2b 0x2ea2a0c641157d)))) (q (q (q (w 0x91463085411a9e 0x74455e405980b2 0x5942b28cbd0b3a 0xcbc29a84d709a6) (w 0x28607c80a08177 0x29f207cc2450359 0x349c2f24547889e 0x36418e8059056e)) (q (w 0x2ec2ee4059812a 0x14d426b801300b2 0x112c2054059865e 0x2ec2d485e1089e) (w 0x14d402c824501f2 0x177202cc0130a2a 0x151c5db40bb8aca 0xfc18e80f9056e))) (q (q (w 0x16405d80a10b52 0x4c28a84d302ca 0x14d426b809501b2 0x7cc66c4059865e) (w 0x309c2cd803f03ee 0x2ee2d085030142 0x99419e84011689 0x3284239800d055a)) (q (w 0xafc0fb8245867e 0x26c06c852912b6 0x159431f80950176 0x594613803f0142) (w 0xcbc28a84d309ae 0xaea0fbc0150a6a 0x7dc0fe81f3048a 0x309c31f8565007e))))) (q (q (q (q (w 0x26c06c85290142 0x59400a80950176 0xcbc28a84d309ae 0xf1c1fd41f38a6a) (w 0x4c15f81ad00ba 0xfc2698015012a 0x2a0c00641f789ae 0x142465e85d083fb)) (q (w 0x18fc0fe8aab0296 0x1de44a08a3903ee 0x26c00985290c9a 0x5404a80bb00b2) (w 0x36417884d302ca 0x16a4197853509ae 0x225204dc51503e6 0x1b9c45e8b2b1802))) (q (q (w 0x3034519878d0bd6 0x14f400688bf0a32 0x22cc443886505da 0x14a4060809b10a2) (w 0x25405d805901b2 0x134c26b8165002a 0x7cc2d48535065e 0xf9c60640598a2a)) (q (w 0x257445f88b3117a 0x184c156825105be 0x28459785a10bce 0x1640068ca701ba) (w 0x14a40b285370a7a 0xcbc29a84d709a6 0x73401f40598a2a 0x1c455c8c270b32)))) (q (q (q (w 0x145432184a10946 0x16602c832f0a6a 0x134a04ac5eb1099 0x134a04dc4d7069e) (w 0x2ee2b383e9054e 0x15a40eb8ac30b2d 0x7ce6bd889482cb 0x460d180110b75)) (q (w 0x68e655807703cd 0x114a0f3c2230675 0x55c19c41f7951e 0x41e0fb81070756) (w 0x1c8c6a385ef0f05 0x232c19f865b0f1a 0x15bc3ed805b020e 0x77c64581f903ea))) (q (q (w 0x34d42ef83ad04c2 0x33421980710ad6 0xb5416b8ae70182 0x199c57183630bce) (w 0x305433880010cd6 0x16c1d5806a820f 0x34038842b0fb6 0xb5c61680cd01a2)) (q (w 0x199c57183630bce 0x18fc32380010cd6 0x16e3388da3020e 0x53c116810d11a1) (w 0x25445a8832b0652 0xc5c5f4406b86ee 0xcdc0af8388820f 0xa9425f410d8676))))))) (q (q (q (q (q (q (w 0x277c38f863d123e 0x227c1dd889a82af 0x1e403d838682bf 0x8b61bf8be283fb) (w 0x1c2122c3511439 0xaea128c4a30942 0xe22079c23701e6 0x59c26a42a580f2)) (q (w 0x25c19c82a5001a 0x19142b58071080e 0x8dc11182bf04a2 0x25e3238309021a) (w 0x191c04b80f30571 0x3ce25e814a812f 0x38c02e84311595 0x135c0d680f90ad6))) (q (q (w 0x38e03d880b0c8a 0x17442eb84470861 0x190c250849f01f3 0xafc15d80e3035b) (w 0xdfc1358b8101e6 0x1ec110814b066e 0x2ab204bc0970c8e 0x11b42ea40e38c22)) (q (w 0x2b32079c6430ba2 0x1a3a152c291172a 0x31b2153c679076e 0x21b429582b78a32) (w 0x902176c86f10ce 0x14c015424180f2 0xae37c878d04ee 0x16a418684430cad)))) (q (q (q (w 0xc765b2865885e3 0xd3e304860b0019 0xaea1d6c3151931 0xf9e05b83b7860e) (w 0x21821dbc0b9076d 0xfee4318857141a 0x20f2205c3bb10bd 0x1d92215c85909d2)) (q (w 0x2d44f0443193ce 0x235c239809a888f 0x22b2225c5a507c6 0x2122229c8a50a56) (w 0x21ea236c89909d2 0x222a239c84109d2 0x124c456450991d2 0x2cbc1ba81188a6b))) (q (q (w 0x13621bac56504c6 0x6b22a3c3eb01ba 0x248a2a5c251043e 0x212441f88430a32) (w 0xbd417e88528aa3 0x15f4101883e8afb 0x272414583128407 0x13a4435458586a2)) (q (w 0x153c274815e8b0f 0x11022c8c6710b17 0x32d442945b38c86 0x32141d3c875074e) (w 0x179c1c28cad06c6 0x19c44f88597099e 0x16cc12881d90c86 0x9ac00645b98b22))))) (q (q (q (q (w 0xb6426780db11ee 0x9440ec81fd0caa 0x85e10b82508b77 0x288c439852710e9) (w 0x2a6c07185c18856 0x167c10b83630b76 0x16440ec85b30b72 0x151a10bc2510c86)) (q (w 0xd4440f454780f2 0x1e2420083a70a32 0x16e623685e70c32 0x10ac677852719d9) (w 0x62c19e81ad0802 0x1dc0b185b90b3a 0x190c26c80dd1702 0x128c2a3849f04a2))) (q (q (w 0x170206ec5a70b3e 0x21a219ec47306de 0x107c13c8473096a 0x127c23682030a32) (w 0x12d62748858883f 0x146464f841f0855 0xcf40d682230802 0x169c23680dd0b1a)) (q (w 0x151c128849f0b3e 0x21aa06ec4a3042e 0x277c36e8585160a 0x107e694878d0aa2) (w 0x107a236c7e710dd 0x263c2a8846d0a32 0xeac0a1844c883f 0x50c086841e8287)))) (q (q (q (w 0xa0c1028193030e 0x128c2a3849f064a 0x10400882df0ce2 0x195c18c81cd0c86) (w 0x94410b864101ba 0x50c19b841e8023 0x186409d81650326 0x7345d88011055a)) (q (w 0x19c432b82df0632 0x1904321854701ba 0x85c24f84a304a2 0x16b42c540118b22) (w 0x50e33885b681bb 0x330c30983850679 0x128412886430812 0x3426684cb0946))) (q (q (w 0x16dc008853d0a7e 0x169c06e41658ce2 0x2842c540dd82ca 0x132c29f80dd0ce2) (w 0x213a008c6430022 0x19045f440dd89d2 0x6b612081ac82cb 0x81614482f30831)) (q (w 0x2f6251830f0179 0x146410bc3bd092d 0x24c42fa8d5a8507 0x1e1c055881f0dce) (w 0x1cac3a6836f0f1a 0x1464338835110c6 0x204442e82891872 0x130451188550fc2)))))) (q (q (q (q (q (w 0x10c05e80e7093e 0x17dc35842ad8022 0x19a41c9812b0a5e 0x24c4344899d12a2) (w 0xcf61b787870f26 0x1f9440a88670cb2 0x19c443a82790a32 0x219c437885305ce)) (q (w 0x2f4073849f055a 0x322156c0110086 0x14b4297878d0156 0x2f8414482e1103e) (w 0xd4451a88d906de 0x1ff44d8888119be 0xc5c43888ad105a 0x13041568543020e))) (q (q (w 0x39c24f82510c82 0x96433440c98022 0x31a414485ef06de 0x324247861d0af6) (w 0xc5c4d8898684b3 0xd445d9440984a2 0x2f442a827910ce 0x187412c84090086)) (q (w 0x966064857b0022 0xc3c05e89b10085 0x2f9205ec01104a2 0xd441de819d16f6) (w 0x30e424f887f0a32 0x219c442854310aa 0x2f4008864110f6 0x15644c9440984b2)))) (q (q (q (w 0x1024156854310ea 0x44247864104b2 0xfa43ff40118192 0x159c2b4807084b3) (w 0x10261868be8855b 0x220cc03510f5 0x110c5f4441f8f3e 0x1e408d444d861a)) (q (w 0x317208dc4a7002a 0xbd422a446d962a 0x210a22ac0b109d2 0x125e427809518b2) (w 0x107c014846d08aa 0x263c3f3846c88ab 0xa422a82f1092e 0xbc6338841f0002))) (q (q (w 0x2de44e0823d0361 0x107e22589748363 0x2fa405a8c8307a5 0xbc418b80010052) (w 0x112c2218c148897 0x112e17880010b4e 0x115624f80d317f5 0xe62236c5e70895)) (q (w 0x18fc0bc824b02ba 0x5cc29d879f17d2 0x1e422a80390ce2 0xbc418b80010b4e) (w 0x36b468587b08073 0x18fc00f81e30a1a 0x34c418b853917d2 0x41a003c5a7000e))))) (q (q (q (q (w 0x1c006401f8c7e 0xa400082f10072 0x74400f8bb0800f 0x42368007003f) (w 0x14ec08d400785e2 0x16540e683dd00e2 0x1eec31f86c30b2e 0x179c16785a7062e)) (q (w 0x417880070896 0x210417a8866800f 0xc340d840398266 0x27942bc411b8b4e) (w 0x27c4128841e8267 0xe120aec3e3031e 0x2c620d8cccf09a2 0x231c1f58aeb02ce))) (q (q (w 0x59c3f581b082cf 0x59e1878aeb118e 0x3540b389ab04a1 0x4e46064167861e) (w 0x127c458854b1176 0x13641f5858d02e6 0x10c32b81050a9a 0x1eec44f83bd020e)) (q (w 0x23743cc41398c82 0x32445d836f0cd2 0x22142bd85e7197a 0x15ec06441b18c82) (w 0xdbc152889283a3 0x6d444282e708ee 0x4fc3da88bb0ab6 0x62c0e88449057a)))) (q (q (q (w 0x6c42ce8ac1030a 0x1eec09c80d3099e 0x128c247864302ce 0x41c4318251093e) (w 0xf244ba41398c82 0xdbc06485a507c6 0x21d414486430af6 0x4e416f8315110a)) (q (w 0xd4454e40c982ce 0x4fe0ce8139933e 0x6c6156858914f5 0xb840e8c3511775) (w 0x21d414480c906de 0x24520f1c167110a 0x78c4cd80c90362 0x78e0678ca68193))) (q (q (w 0x92e3c688d910e9 0xa9605a80d710e9 0x2ce422884c50cd5 0x169457a8c151b1e) (w 0xa9414e824b0dce 0x32445484dd113e 0x2e0c25d8246855b 0x218c179819d055e)) (q (w 0x2d12167c6dd06a2 0x110c6c78451098a 0x92c37382ad059e 0x227c152829d06a2) (w 0x3244548d0909ba 0x4c0668bf88193 0xcac092838e819b 0x180430186ef0df2)))))))) (q (q (q (q (q (q (q (w 0x6fc47986e50dce 0x221422e829105ce 0x218c45b8835100a 0x19da125c89306d2) (w 0x299461484d9080a 0xb5c4d78bf903aa 0x266c12580d5182e 0xc541a180c901ce)) (q (w 0x756449811110ea 0x92e295851908bd 0x75644981d51152 0x754152c0011161) (w 0x26bc54d41d58192 0xc3c06a84f117f2 0x42548d34855b 0xc3c16c8bf9031a))) (q (q (w 0x88c4678190831b 0x277c46e88bb0fde 0x191c45b879b0f32 0xb4c56c8a74859f) (w 0x286445b82cf036a 0x1e6446e88bb0f36 0x12043ae42cf8c8e 0xe8c091840d045a)) (q (w 0x1f1c00c80b901ea 0x22ec1e588e7059e 0x1e6439188dd0992 0x334295805b0f36) (w 0x63406880c10c8e 0x11e400088b10932 0x75415688a9061e 0x2e9415740198192)))) (q (q (q (w 0x1b744f18b7b051e 0x1cac28c878d130a 0x1d1c00088b10926 0x21d41a882f3033a) (w 0x20d440287d10032 0x6643180c9116e 0x3361738289027d 0x286416580c712f5)) (q (w 0x1e6c14982950dce 0x31e2ac8bcb180e 0x14bc34b872709dd 0x43207ac519146a) (w 0x2dc11b807300ee 0xcfc15d82b9075a 0x445880c701ea 0x33405a8875062a))) (q (q (w 0x1f442a286010c06 0x192c0738835100a 0x6fc17381d507ee 0x218c06488b7110a) (w 0x2b2200cc0191b1e 0x1464152407394da 0x32400040c78192 0x5ac367824c81eb)) (q (w 0x18f434480cb0936 0x1e4c051819f0332 0x272c62489850f1a 0x1f441a8828905c2) (w 0x22c400c81e5100a 0x32445b855901ea 0x2d457a40c7818e 0x22a2063c019018e))))) (q (q (q (q (w 0x16c294852b15d6 0x18f4498828b1a1a 0x124c395878d0f0e 0x41a885591162) (w 0x22146458641016a 0x22dc00c8317018e 0x2f457540198192 0x2c9c33588a90a52)) (q (w 0x1e1c498829d0032 0x1e343738495110a 0x124c45b85191396 0x2f606480011162) (w 0x304454852b1a8d 0x2f41b182d715ce 0x1c8c24a8885061e 0x22dc4e5878d0dce))) (q (q (w 0x22c428c84930032 0x16a05ec0c90002 0xf4429584c91256 0x224c06080d51152) (w 0xd8c1b48d8f129a 0x124c00c889f116e 0xc5406480011162 0x2baa02dc0bd10ea)) (q (w 0xcfc29e83e70892 0x25041c0872b1632 0x19ac22f87991126 0x13c460b83150a32) (w 0x445884dd1152 0x31e0648019113e 0x62c5e885d71175 0xf2c04483ef08e2)))) (q (q (q (w 0x6dc26c864304a2 0x305c063852915d6 0x2f443a80b501aa 0x227c02d84dd1152) (w 0x31e06488b70032 0xf0447780f30509 0x11dc2248d27067e 0x128400088ff0316)) (q (w 0x1ec03c84a304a2 0x3ce0d285b68197 0xae207ac6430322 0x61c11182bd06be) (w 0xc5406580f50432 0x3cc56140cb84a2 0x1364069800d0a96 0x128412880cb07de))) (q (q (w 0x1fbc32240cb8c86 0x14a406584d5019e 0x22a405e8875016a 0x16c06383cf09ba) (w 0x227c00088b10a32 0x1c2067c0c90032 0xcec0f3821b028e 0xaec1d68109016e)) (q (w 0xcfc4498703068a 0x365451a845f0f32 0x22a406383cf019e 0x21d418a805b09ba) (w 0x6444f80bd016a 0x32400088b10a32 0x16e06a84448033 0x644cd80bd10e9)))))) (q (q (q (q (q (w 0x196425885708033 0x184436140bd8c6e 0x45403840c7801a 0x1fac41d80708193) (w 0x2cd44058070819f 0x3d600c878a81e7 0x21f208acc0d10b9 0x222209fc52b06de)) (q (w 0x27407041478452 0x213c6178884813b 0x219a070c01910ea 0x64427418786de) (w 0x63623f887c8317 0x6de17480b10425 0x7f41c3826b0a95 0x84e28c885c83ab))) (q (q (w 0x48a06fc01301bd 0x5409140138026 0x26604c8070802b 0x1c208fc11f00e1) (w 0x36403840b7816e 0x36614e844680e3 0x2ea091c25105c5 0xbd412240bb8942)) (q (w 0x8a612885008433 0xec2122c2fd04e1 0x1bc46d2427185ce 0xb3e2c48928854b) (w 0xb5e2b38569080d 0x15cc2b88199054d 0x18ec09042a79236 0x2ac15541218c6e)))) (q (q (q (w 0x2fb416e42ab851e 0x223c221885685bb 0x19c405a8d0d1446 0xdc433442e390f2) (w 0x29aa178c5f705d3 0xc0c675430d86e6 0x131c5eb866886bf 0xe160298bcf0d1a)) (q (w 0xe6629f80d312cd 0x16941f18017081d 0x2af200bc953007e 0x94460b8aeb039e) (w 0xeb60cd8b048747 0x93e232824f0d2d 0xfe21d8c4e11115 0x222a090c1990242))) (q (q (w 0x13a442143c989ba 0x21e42008072879f 0x215c18b88c487a3 0x165c2f3866917e2) (w 0x18f40c988430aae 0x4e43f384b3036a 0xb845f08073133e 0xd0443c8401131e)) (q (w 0xb8c60a407390d2 0x14dc26941398582 0x8621f3c3e3093e 0x21a436e83f99876) (w 0x210c1718c8b133e 0x21a403982c10272 0x69a09cc8e900e7 0x6cc2cb85e7197a))))) (q (q (q (q (w 0x36c2b481d901fa 0x267a07ec34100e2 0x3f443c840102a2 0x14dc4b682150182) (w 0x2ec0088519111a 0xd0403981391116 0x288c434407390d2 0xd0403985a710ae)) (q (w 0x3f62b28a7880e7 0x2e3428c8891111a 0x215c33888930c8e 0xef41a080730f3e) (w 0xec209cc5091112 0x210c28c888d07ce 0x1cc323813901ae 0xcfc1c840738682))) (q (q (w 0x249c0b180de8273 0x37e18481d905aa 0x5461b6816d0725 0x24ea079c56501e5) (w 0xb041a081650802 0x69e18b82e10512 0x9cc35c81c707a1 0x69c68382471236)) (q (w 0x11840cc86e70ece 0x1e3c4a088570156 0x288c0fd89850f1a 0x1fb468f82e111b2) (w 0xd042bd87b9103a 0xb04338889300e6 0x21a20d3c289053a 0x26640d3c1a7128e)))) (q (q (q (w 0x21a400b83128367 0x210c0398341036e 0x9c20d3c1a70366 0x115c5e1812b09d2) (w 0x1d9c498868906fa 0x1e4c31c8c6d0dce 0x271c3c6878f0f0e 0x1cc40e87ed0cb2)) (q (w 0xb9c2d28889077a 0x69c2d3885704f2 0x100433888930682 0x59c1e4412b8582) (w 0xf3c09588790682 0xc3c3dd41a79112 0x11e41fc88688367 0x6cc42185a51916))) (q (q (w 0xd040958879034e 0x1cc32c878d0dba 0xd32039c12b05c6 0xd44395412b87c6) (w 0x6ce2978812834f 0x6de172828906f9 0x2c72138cc2505a9 0x22ba171c9890c02)) (q (w 0xfac01b4313981a 0x2324128403787d2 0x78c05043418c86 0xd0426b84d301a6) (w 0x78e1a084d68143 0x9f410e84030c69 0x58c006850304ba 0x31c42d08a71192e))))))) (q (q (q (q (q (q (w 0x120c208421d83a6 0x140c4b9859a869b 0x14f429f800c8763 0xb4c2b3859c8793) (w 0x2c4a1e7c8f700e2 0xa403943d18b8a 0x1016527865c87f3 0x15fa203c3731459)) (q (w 0x307a12bc58304ae 0x35bc081440d8a7e 0x2924209839f016e 0x103e01e84290916) (w 0x5cc0d289b304d1 0x3940818105016e 0x3961ed83df007a 0x9a642c8a2310d5))) (q (q (w 0x215418a8a230fb1 0x28fa214c0e7062e 0x12c62942a5854a 0x1b24195832d02e2) (w 0x15f40928a2f0d5e 0xe341c8869711a2 0xda413c830d0bea 0x1a241bb8d1f074e)) (q (w 0x1e1c3c989310dda 0x21b442988150fca 0x26440398cef0222 0x80c534404b80e6) (w 0x31a442981671a3e 0x1e4c344832110ea 0x5c4509886682e3 0x1e4c344887510a6)))) (q (q (q (w 0x5c4577887682e3 0xb320b8c78d12c6 0x2642166c86f07ce 0x14644a5417182e2) (w 0x2646528bbe865b 0x191c48a87c70a82 0xcb619688ac8133 0x1ca1d3c26b1ad9)) (q (w 0x111619f8347066e 0x1352223c5f30be1 0xdbc0e844499352 0x149c43941d18512) (w 0x21c4429818711ea 0xb7c21483bb03a2 0x195c60a80190692 0x6c432243498022))) (q (q (w 0x10a600883490b6e 0x742225c11102e1 0x1e6433641d185c2 0x243413185d7086a) (w 0xb3c00682db06c6 0x224294853d03f2 0x3544638aeb0892 0x440e88987081a)) (q (w 0x10a42d38c69062e 0x13a0e8c0730692 0x7e62068aeb0a7a 0x10a42d38bc918d1) (w 0xb841b7893b0692 0x7440fc89870512 0x10a42d38c690022 0x1e941c641d18692))))) (q (q (q (q (w 0x13642c6854a83f3 0x1124082854d02e6 0x2cac0da80c101c6 0x7e2167c2911786) (w 0xfea0fcc4010686 0x1e1c3738931059e 0x9e442a89910f1a 0x169c039801903f2)) (q (w 0x32042b841f982ce 0x17dc4ef88d10e6e 0x31643c6814f0bea 0x26441b283bd0d46) (w 0x21643d788110fc2 0x49419542cf85ce 0x1a242b883910c72 0x17d42fb89df0dda))) (q (q (w 0x29cc3c687870f26 0x1fa413c8991077a 0x21ec42a8c031032 0x39c26081f9059e) (w 0x169c02180730032 0x266c18a81670802 0x190c0d841f983a2 0x6c60e8899b03f2)) (q (w 0xf042f78cdf1861 0xe8a0fcc3690686 0x1bb403542cf9362 0x1e1c51a81331262) (w 0x337c1de855f0aba 0x1f2441688ad065a 0x7e41e085ef0ffa 0x640af83690686)))) (q (q (q (w 0xb3c4c382910002 0x74418a899b0b6e 0x271a035c0730362 0x32c32241338a32) (w 0x271c14285290aae 0xef466f8a4518da 0xa44cd80190776 0xb3c4c3815f06de)) (q (w 0x7444cd83150b6e 0x6b424340cb80d6 0x159448a82510446 0x9e4173833c835b) (w 0x218445788311002 0x29145a885e7035a 0x19643c3893106de 0x27f42f381ac8363))) (q (q (w 0x6c443d8855006a 0x1e343c789df0ece 0x2320d8c0290cb2 0x149c45781ad0bce) (w 0x6c4109851908ce 0x1ac00c80e70052 0x59c0e8899b0b4e 0x288c42f406b8196)) (q (w 0x50c32b408d8776 0x21d2065c319016a 0x2d432b85ab187e 0x219c43883190196) (w 0x2d43dd40cb90a6 0xc64065883f0b0e 0xf9c276886a8197 0x21b40658877107e)))))) (q (q (q (q (q (w 0x139443b414390de 0x50e0658143107e 0x1bac3c0872910a5 0x21b20b3c0cb10ee) (w 0xe2c32d41ad89ca 0x7464b385868363 0x43c28d841709f5 0x2344354868f0cf2)) (q (w 0x18ec14a81bb0d22 0x74406082c90596 0x254403782750a52 0x31ec4c8899d0366) (w 0x1a24272886d030e 0x1e044a087031262 0x59c39487790eee 0x20543d987e50286))) (q (q (w 0x20fc4338bb510a6 0xb2a087c0cb10ee 0x59e0df814386de 0xb1c31c8a930b05) (w 0x59c06081bf06de 0x1dfc481877711be 0x59c294899c82cf 0x21dc0d687771262)) (q (w 0x219c41f8bb51a3a 0x32c43b810f10e2 0x22c31a40cb90a6 0x191c06b408b8276) (w 0x10045718a5a821f 0x2d0a0b3cbcb0a56 0x6b60d9869717ae 0x3f20ddc5a91381)))) (q (q (q (w 0x169414240fd8c8e 0x7e61fe889c83a3 0x246c20d810b09f5 0x1a6435088d10e2a) (w 0x20c43e688010366 0x1a62109c55d0c6e 0x66c109851d0366 0x11ec0fc85710af2)) (q (w 0x1d9c49886ff1476 0x1e343c7878713be 0x17dc18988bb113a 0x22ec43088af0bea) (w 0x7442d385eb03f3 0x29434a4213850a 0xd5428e816f0216 0xed434d868d000a))) (q (q (w 0x6cc0d681950336 0x24c44f686cd13b6 0x1e343c3879113be 0x22c42ff85fd181a) (w 0x20d40c5889f10c6 0x156c10988050fa2 0xa140e885a703f2 0x42e274889c814b)) (q (w 0x6bc03586470895 0xa4039810b109a 0x2940e885a71176 0x13a40c540a5850a) (w 0x2942f581d1113e 0x22c42f588ae814b 0xdcc0b68cc88217 0xb2c07483928337))))) (q (q (q (q (w 0x1b043738689140e 0x113444140e98f26 0xa1443080b117c2 0x2c5451180950bd6) (w 0xac0a888d0835f 0x74617e82790df2 0x14ac44e8017114d 0x147c0858c6d09d2)) (q (w 0x9dc03986990052 0x9e40a88a13170e 0x17d404a8d9d05fa 0x17ac0d788830bee) (w 0x2cac1fc4151850a 0x7e629780c3115e 0x5840fc8bff0d31 0x25044988053179e))) (q (q (w 0x1b9c0a886f70dea 0x17dc4418d9d03a2 0x20c43e688010bea 0x11e42f5809505fa) (w 0x218204ac0a5035e 0xa140d780950f3e 0x14ac0e440958bd6 0x1c189810b0f0e)) (q (w 0x17ac14288a7089a 0x73409b893e82a3 0xfac2cb800d02c3 0x594050863f003e) (w 0xc5c0a882590cae 0x25414280a50bce 0x266c5118b14803f 0x7c4308095014a)))) (q (q (q (w 0x13a40f0401f8bd6 0x62c00c8285002e 0x13844544095803e 0x25600f818b012a) (w 0x8640ce844d10c5 0x42c395878d0dba 0x275c1a888930052 0x25458a828501c2)) (q (w 0x160200fc01f0316 0x9442ca859707d6 0x138442440958c86 0x42e1b78c84814b) (w 0xcdc1c0837f0019 0x596069893e82a3 0x26618480df0131 0x174206fc5e70ffd))) (q (q (w 0x129448a408b8116 0x4fe09f8466835f 0x246a0e4c9a11819 0x2464e384bf0122) (w 0x24421c83b90835 0x17d40a688d10e0e 0x1c7c333866b0422 0x19643c389310f1a)) (q (w 0x1e1c37f814d89f2 0x337c32c41e1863a 0xeec22941f98776 0x1adc1b18a448427) (w 0xc2409182ad106e 0x48e6bd80730c8e 0x10dc50d85350121 0x234438b847d077e))))))))) (q (q (q (q (q (q (q (q (w 0x27f451d85f70d2e 0x1e1c38f87670dfe 0x14b40fc878d0f1e 0x1f2441687fd0a5e) (w 0xeec66f885f115a 0x1012048c00107ee 0x274212cc16f06aa 0xdc43a542ad938a)) (q (w 0x48a0dec1bd0c06 0x1a3412c8d8f0cca 0x95415681bd0d2e 0x14ac297852d0a32) (w 0x22dc3a3855905fa 0x20d4431818b1162 0x14a404888050fa2 0x190c3da40918002))) (q (q (w 0xc2460988e7046e 0x25c19f835d146a 0x28cc2f3801f01ea 0x22c428c845f00e6) (w 0x48e00086470032 0x20b43fe81e103f1 0x14d466f88ad0f92 0x7e20c5c5eb0bde)) (q (w 0x62c33387991282 0x24600080910246 0xa40398c5107a5 0x1d9c4fe81148247) (w 0x62e3cc879d1282 0x4fe333813f0cd1 0x169423c81230316 0x48e048810f002e)))) (q (q (q (w 0x77420a82210231 0x14640b389b7063a 0x165c05285650a56 0x3a40e840a58aca) (w 0x21f413c836f181a 0x1fd442d88471146 0xf12074c7c1104a 0x1d9c60681150f8a)) (q (w 0x2943cc879d1282 0x165c0da87f701d2 0x11e41fb84330aca 0x24408780170b4a) (w 0x17d42fb801f0bce 0x154c0b440a58246 0x270c28585050826 0x2740eb8c8d018e))) (q (q (w 0xa40d78383122a 0x7c2b28597014a 0x169423c81230bce 0x191c0878017007e) (w 0x43c00b878b0122 0x11d432c40178122 0x21bc5b7888c807f 0x944206409190ba)) (q (w 0x170c2f6820e813b 0x1b2c002839b1226 0x2962ad86930cfa 0x157c074c2970ed9) (w 0x466244896c822b 0x2b9a091c3431461 0x28c20b3cc170fa6 0x159422041698a3a))))) (q (q (q (q (w 0x234a0e8c0070317 0x228a0ebc8090faa 0x86c19d41dd89be 0x25ec23183d683c3) (w 0x9420dcc5630372 0x208458583991886 0x159402c84e701ee 0x38c26f88250c96)) (q (w 0x159415c84df104a 0x7bc0da81e504f6 0x7c40c9808300fe 0x20841cc821e81ef) (w 0x94427385410322 0x137c41280e311ea 0x9ec07b82b30aca 0x1fc0f781b503ca))) (q (q (w 0x3de0f881930106 0xcfc32689570729 0x7c40c980f7057e 0x1dfc4a481e504f6) (w 0x1d945b440f78c9a 0x167c41a827b0d82 0x6460f280f71072 0xcfc1b789e11031)) (q (w 0x7c432d83930326 0x1dac36089410d12 0x64431487650ec6 0x3dc41c859f106a) (w 0x3de0418081010a 0xedc014807513fd 0x203440c881d01b2 0x159417e82e71322)))) (q (q (q (w 0x1d632d833f05be 0x250403a82f31029 0x167c41a86290ec6 0x1d607b8083010a) (w 0x3dc03a82ff1071 0x188c1e589ac80eb 0x1b143b183ff03d6 0x1d0c3a2896b0d0e)) (q (w 0x20d441083bd15f6 0x2d42cf85a5033a 0x3de041807f010a 0x20e417d868516a9) (w 0x159403a80f70323 0x20e4273882083f3 0x86e03a856501ee 0x193458682ef1031))) (q (q (w 0x16426f8963104a 0x168441a86290eca 0x2140fc88150436 0x3dc41c86410106) (w 0x13f203ac56500ea 0x1dfc4a481ef036a 0x24e40f740f78c9a 0x1bec360876716b2)) (q (w 0x1594041807f0df2 0x1c340f841f980ea 0x1fc0f5421b8c9a 0xe520f5c19d0106) (w 0xd444a486fb05e6 0x1d427e81b503d6 0x2e443b241eb902a 0x7ac41a8629102a)))))) (q (q (q (q (q (w 0xce20f5c083010a 0x20640f48c15097a 0xd0c1b1836f103a 0x7e41ca817b067e) (w 0x19c441a864700ea 0x191c03a8baf03d6 0x1d407b41eb83d6 0x7ac41c82ff00fe)) (q (w 0x18a441a40758106 0x1ca43bf876700ea 0x7ac41c8083010a 0x1c14161839280eb) (w 0x20641f388290926 0x20940418081182e 0x6d4273882109be 0x252434481ef00b2))) (q (q (w 0x19343bc877f0f02 0x1a64041807f0ab6 0x18c022806100ea 0x192c02380650092) (w 0x2fc31340f785fe 0x11bc4108835003e 0x20c04283150f76 0x18c02280610d32)) (q (w 0x191c02380650092 0x2fe03a80f71072 0x7ae30e801f16b1 0x36440c82c503dd) (w 0x3c41ca817b067e 0x20c03f808105fa 0x1a243b286c10d4e 0x19c441a81eb0ed6)))) (q (q (q (w 0x28c05f880d00ea 0x20d205fc0f71072 0x1bec3b3867103d6 0xafc16f833f072a) (w 0x20e432380bf057a 0xe5205fc07501ee 0xd4417980d98f4e 0x18945b1876481ef)) (q (w 0x2143388835003e 0x18403a86990106 0x1940248063008a 0x64405f8815008e) (w 0x188a05fc0bf102a 0x167c41a801f0862 0x64c0418085175e 0x1d434c855b017e))) (q (q (w 0x124031804500c2 0x27b2042c04700ca 0x1a640f886bf12d6 0x124031804500c2) (w 0x64c042804700ca 0x2d203ac075017e 0x86a03ac07501ee 0x20e405f819305fe)) (q (w 0x1374412407580ea 0x26e460b8821010b 0x30405180f1101a 0x20641848927057a) (w 0x7bc0c981b5037e 0x20c03f808103e2 0x114024807515da 0x184031804700ca))))) (q (q (q (q (w 0x1b0435380b5102a 0x542051c0f70df2 0x6140ef807b04c2 0x206203dc9e10d6e) (w 0xd8c40e807b06de 0xe540bd833f0686 0x205403a81e50146 0x305a03dc0f7016a)) (q (w 0x13744128167030a 0x1d40f2833f13c2 0x206417e880d05be 0x13c404240a385ce) (w 0x1e4c344839106c6 0x441480a30e56 0x203440c89b91042 0x1ec16f82fd05ce))) (q (q (w 0x20407b8815016a 0xe5203dc0750106 0xeec576408586a2 0x194022804900ea) (w 0x20d40308063008e 0x13ac41c407b80f6 0x305c04288148147 0x6d43c086890e62)) (q (w 0x25240f781bf1032 0x1ec41c864d0efe 0x1d4576808300fe 0x11c03280450092) (w 0x28a03ac06100c6 0x1d603a880d00f6 0x1d203fc4eb1019 0x1d603d883905fe)))) (q (q (q (w 0x206440a82cf0e61 0xc0417582f7101a 0x1ee16f80751022 0x942042c305059d) (w 0x28e4ad84d3034a 0x23841b18b4d02f5 0x2bac294853d001a 0x3544d88251013a)) (q (w 0x1ec03a88110616 0xe4a03fc73100fe 0x1ec041808106de 0x259a03fc07f1032) (w 0x1a2403f40818182 0x1ee03d864d0f02 0x20641a882e101b1 0x169c49a8815089a))) (q (q (w 0x1ec41c80751022 0x19c41dd883480eb 0x114024807515da 0x184031804700ca) (w 0x1742022c07b1072 0x2a22023c07d0eb6 0x165c0e68c7502e6 0x169c1928565018e)) (q (w 0x181c2c981a28093 0xf41ee83e10092 0x592024c3170b4e 0xa41e940618c82) (w 0x1966418063827e 0x179c308800d00c2 0x1846594075816a 0x1ee46c80b480c3))))))) (q (q (q (q (q (q (w 0x1e3437389cd0f29 0x73405a806100f6 0x12403a8597036a 0x110c2b283250b4e) (w 0x169c0b084fc8093 0x186192800d0c82 0x4dc0e686511955 0x340208061127e)) (q (w 0x169c1f483eb083e 0x1243208565064a 0x1b9c4e6818c80c3 0x165c0da88d90f1a) (w 0x12403080650bce 0x110c05a85650b4e 0x1e644a0807a8093 0x16542f3844300c6))) (q (q (w 0x26c2b285a70092 0x169c02485950c22 0x432024c6410aca 0x18603b807902a2) (w 0x7f41c3826b06e9 0x1de1498b2280eb 0x1fe424c852b0991 0x25ec3a786d70002)) (q (w 0x15ec018802f0066 0x8e203dc4df1012 0x201203ec7b50446 0x256203fc6710776) (w 0x2024018803305ee 0xb3c3f4408380fe 0xbfc17587dd0fc2 0x256440482df0602)))) (q (q (q (w 0x1ec3fa80310066 0x1fc40480830fca 0x1fe18589b080f7 0x281c1b784e30d79) (w 0x266c23c87f30fd2 0xb40178a230fca 0x29543f240838062 0xbc226879f0fd2)) (q (w 0x1f7204dc07b0ffa 0x169403587f109d2 0x1f845118083016a 0x1ff433888050136) (w 0x13743fa408380f6 0x281c3f0409b8106 0x11e446c87e4813b 0x1ff404d87f10b4a))) (q (q (w 0x236205fc78700f6 0x27440240c78f0e 0x35c33889530fee 0xb406387e5016a) (w 0x1ff404d87f10062 0x27605f86bd00f6 0x113405fc6710221 0x1f943f689cd0fd2)) (q (w 0x1f743fc810f0052 0x124426484e10a56 0x237c018802f0066 0x26c3f8809d0e42) (w 0x20c3fa807b0ffa 0x16a41f180a08067 0x16a41a088d68107 0x139c3f8409b87c6))))) (q (q (q (q (w 0x237c0178142813b 0x136a017c0310eee 0x23dc1e78251127a 0x281c1f588050a06) (w 0xd8c1bf8381001a 0x1ec3fe8031005a 0x31c2788058818f 0x24c4019807b0ffa)) (q (w 0x1fa43bf89490eee 0xf4404e402f805e 0x19a433585e70a52 0x20245038369100a) (w 0x24c403d87fd0066 0xc43bf89490eee 0xb601787ed005a 0x252401681ed0fc9))) (q (q (w 0xcc404864d0efe 0xcd4019880905fe 0x328a016c0331012 0x20c19a402f8a06) (w 0x1ec3fe84e70fe2 0xb43f080331012 0xb427587dc805b 0x852016c0331012)) (q (w 0x27e40a640318a7a 0x19643c389310dfe 0xb428c8493063a 0x14643bd4033808a) (w 0x135c2b4848880f7 0x27624e83e30efa 0x221a063ca171129 0x35e44a8865132e)))) (q (q (q (w 0x22e206cc62f04d9 0x35e45c855901ae 0x21ac42c820510f5 0x216c102887c81e3) (w 0xeec43140f790da 0x114346410d90be 0x4de022868e821f 0x13209fc0450cf9)) (q (w 0x114349404d808a 0xb402280688287 0xb402286a080d3 0x1140168696829b) (w 0xb4022869a82a3 0xb402288d082c3 0x636016867482f7 0x19e2002c02d0009))) (q (q (w 0xb456e4191805a 0xb448d41a3808a 0x7ae0168b10839b 0x9a0f6c045173d) (w 0x1140114027805a 0x11400d4023805a 0x114093401b805a 0x1145eb4127805a)) (q (w 0xb45dc41ef805a 0xb402284c683e3 0x114016873683f3 0x60e0168182840b) (w 0x49210dc045159d 0x912092c02d008a 0x2e8a110c02d008a 0x13fa11cc02d008a)))))) (q (q (q (q (q (w 0xaa122c02d008a 0x1141c2402b808a 0xb41af4255805a 0xb4127426b808a) (w 0xb4153424f808a 0x114223426d808a 0x1140d6427b805a 0x1145f341ad805a)) (q (w 0xb405242a7805a 0x1140eb40a5808a 0xb60168076808b 0x15bc29582131161) (w 0x75e5f0886c80ef 0x52a109c0c70ed9 0x4941c742b3976e 0xafe1b18bd0857b))) (q (q (w 0x3fa127c24f021d 0x71207fc17318ea 0x19a20e2c1610d76 0x19c445842c3989a) (w 0xa9a165c3bb058b 0x31cc27082f106c6 0xbd42b0819b10fe 0xd4416588ad1092)) (q (w 0x1e1c498878d0dba 0x22c446c87930d12 0x7c1e0419b8ce2 0x195c226804908ce) (w 0x169c1a8819b062e 0x66e33882cb115a 0x22b40cd879f10dd 0x33e408d419b8596)))) (q (q (q (w 0xb6e2fa817a8237 0x66c42e8aa116bd 0x31405242e1915e 0xc240ca875910fe) (w 0x1d4c46e89ed0cb2 0xd4c1aa89df1282 0x27f453987650ec6 0x22c400f8279171a)) (q (w 0x66c42e87c50ce2 0x2d4457855b0642 0x2da052c2e110de 0x12f409a8013002a) (w 0xae411b833b00c2 0x137445140138576 0x19c400b806b1132 0x22b200ac6470336))) (q (q (w 0x150432285650596 0x191c00982b5002a 0x22c2030c19b014a 0x1ed42f38671196a) (w 0x1843e3856d0446 0x2174009833f06ba 0x1860cd80a50c8e 0xb14062c2790f6d)) (q (w 0x119c16f885d067e 0x4d603083090336 0x4d404b84e11145 0x66c03083151092) (w 0x288c42e4061814a 0x186030886f0336 0x5a04bc4e91131 0x24404b861d0336))))) (q (q (q (q (w 0x212204bc0610336 0x66c0488097002a 0x1f200ac2c500c2 0x16bc20740618ada) (w 0x81c11e820880fb 0x25e1f0834c8123 0xb62052c1430da1 0x77a09ac30b1ade)) (q (w 0xf9c0004185830a 0x66e0f88574832b 0x5ea0e8c1d10001 0x23e20efc1b30422) (w 0x13d41fa41f18a7a 0x1ca103c7510eda 0x1d041d742098222 0x16cc08d421190e6))) (q (q (w 0x8de0ce82188237 0xca11ec01f1465 0x2c442242b58f7a 0x2e3c41e42c590d6) (w 0xb865d089ca8597 0x76010801d097d 0xbbe4a98671002d 0x64427823710c5)) (q (w 0x272c3c686dd011a 0x5428c8c69046f 0x308217dc2ef0052 0x166418c86110732) (w 0x15940ae865712ea 0xbbc17d85a507c6 0x309c07d89ae85f7 0x195c05d81790632)))) (q (q (q (w 0x16941f1815d031e 0x234511886281f7 0xbbc17d80fb18d2 0x5428c823681f7) (w 0x57607d80b50052 0x3ec0ae85a50255 0x302c1d5814a81f7 0x14fc3228aa3001a)) (q (w 0xd045c085490a7a 0x4ac0f1809b089a 0x16c417783e30106 0x2bd409e89868257) (w 0xdbc490413d9916 0x1034027415d8512 0x19040f8815d130e 0x1e344a086dd027a))) (q (q (w 0x4ac63489cb06a2 0xa400a851901f6 0x216a027c67105de 0xb2c2708219033a) (w 0x272c1a8878d0dba 0x5e4a9801681f7 0x7407b852b0065 0x124c32c878d0e3e)) (q (w 0x288c42d40f78a32 0x2ccc5b0412b90da 0x105408485cf0672 0x13e41b185e70aca) (w 0x2f2c3d6823d09ee 0x24c437f812b0a56 0x146424986590f0e 0x21d2095c029002a)))))))) (q (q (q (q (q (q (w 0x4aa07dc20301f6 0x5e60278671002e 0x31a4046801901f5 0xa400a851902f2) (w 0x2360278671002e 0x26742a7818b1081 0x146429584e1047a 0x11342b0887c81f7)) (q (w 0xd4407d856f108e 0x31a420482ec81f7 0x3ec00a4179816a 0x12400f806281f7) (w 0x941054063889a 0x10544da80470b9e 0x8f457184f7013e 0x18fc03180771b2a))) (q (q (w 0x3ec18b8af5007a 0x1b7449886ff02f2 0x16c432c878d0f0e 0x5428c8493011a) (w 0x13c33880170052 0x644eb884e804b 0x25440928cc8808f 0xe4420837706ca)) (q (w 0x275c2a7844d06d2 0x11c5e487990dee 0x403b8ab0808f 0x1e640238af500c6) (w 0x940398bc90412 0x29744334047802e 0x214c2cb81d1036a 0x1b9c0628565002a)))) (q (q (q (w 0xb7c2f3801f0a56 0x195c62c86a30f1a 0x21b42d2899106d2 0x11c05a8c6910ea) (w 0x5c01280731a3e 0x219c1a0893a808f 0xf8c1b48039131e 0x31a408385b10812)) (q (w 0x250403980b502e2 0x5c0128d1f0e56 0x13e0238195002a 0x113429489c9156d) (w 0x1cc145809b0106 0xc5c02d8986811b 0x2724320854f02ba 0x1b744a0808d027a))) (q (q (w 0x1cac3c389310f1a 0x65400a80171a3e 0x1cc027828b008e 0x1cc0278111004a) (w 0x1240034017804a 0x19c400b40258002 0x7ec270887c802f 0x2c9a023c5190162)) (q (w 0x11c423884106de 0x6cc0bd40479896 0x24c4015895105e2 0x11ca015c71d0e3e) (w 0x5c027c01102ba 0x277c1f286591282 0x23600b86590f1a 0x1c03981110195))))) (q (q (q (q (w 0x23428c80150052 0x2fc065408d8ce2 0x54014800700e6 0x192046c08d008e) (w 0x5c338806b003e 0x7c1084065811a 0x1940c38671002e 0x21ac03587a880cb)) (q (w 0x2ec2046c671002e 0x206a04dc5e7036a 0x23600b886b011a 0x23640238941009d) (w 0x2f7a023c017002a 0x27e420804f8162 0xb1c46d809b0221 0x2f243728799013e))) (q (q (w 0x1594039898f0802 0xe402380010052 0x26dc00080768073 0x2f2418b879917d2) (w 0x23401c806b0412 0x3652023c01700ca 0xc5c4988be900ee 0x5446c80f70f0e)) (q (w 0xe403580470052 0x234032801701c2 0x4ac02540398ce2 0x1ac60a85b7008f) (w 0x19600b80390ce2 0x10240af84dd0add 0x5c338806b00ca 0x46c2c540658072)))) (q (q (q (w 0x5c03280410072 0x1de3c681a68073 0x194046c0170b15 0x20fc10b883c8137) (w 0x146401c806509d2 0x5c01c8269002a 0x27e00f83f280cb 0x14dc55283e901e6)) (q (w 0x1cc0258cef0022 0xe404d80650052 0x2d2008c671002e 0xa40398011167e) (w 0x5c5a084b48073 0xa403983470516 0x1e3436e8011016a 0x8d457d404b8072))) (q (q (w 0x277c025883d00cb 0x2d400b80390f1a 0xd5c11c40398022 0x2c15782ab015a) (w 0x19405882f9097e 0x1b7400e842b033a 0x3032005c9df0e3e 0x124c28c800b0f1a)) (q (w 0x2d400b8039002a 0x124425400b8022 0x91c2ad8559109a 0x2c41de8c0d0f1a) (w 0x124c05a8017058a 0x440058025002a 0x12fc38f80768073 0x124c05a8017046a)))))) (q (q (q (w 0x2c01280150a32 0x81a01cc0390022 0x21ec519855b0512 0x124226801f113a) (w 0x13a4338889f02be 0x5c01c8c0d0f0e 0x9400a8519016a 0xd2005c0110016)) (q (w 0x42c43d403582ba 0x113400f8063006a 0x2d432080170092 0x24c43c689df1282) (w 0x543388c0d0f0e 0x220201cc011004a 0x55c56a805b02ba 0xe40af83bd09ba))) (q (q (w 0xeec606878d1282 0x5400c84930a32 0x5c0128671062e 0x2c00880b50c82) (w 0x57c1418014804b 0x2d400b80010816 0x2c00c80250022 0xc3c02d80468073)) (w 0xe400580250022 0x93 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711991515),(2,1787965338231652356),(3,136904902926505),(4,968378385838825631),(5,16711581848),(6,13825851550),(7,1085478024403820697),(8,16712106164),(9,73752518623688063653945512),(10,16711893082),(11,2040009),(12,136905305038960),(13,2804202359321729925138),(14,186923151409157),(15,136905305702511),(17,310777513829957650),(18,16711581865),(19,1765463286167887918),(20,16711901371),(21,12581188415059747340292),(22,1787965339641208836),(23,72846340961487381234901150),(24,127008023134415),(25,62128715948036),(26,1030073715717426706589510344757),(27,72846340961481333786484887),(28,136905305669812),(29,7047484998555721212040),(31,102266795966556),(32,13423018121),(33,13423149193),(34,614054530138126393590352691218),(35,9187559539625881403560),(36,136905305284788),(38,1842014031989407748),(39,30789882757145),(40,25501802525),(41,3112989),(42,8120664120),(43,131404458803358),(44,136354945474712),(45,1103500118555287705),(47,13691617436),(48,1071985916615352476),(51,89620667891861),(52,222656339492894),(53,9187577558972260483225),(54,1387139475247112212),(55,207262103044125),(56,968380584794800279),(57,16711630906),(58,581901641826318762526434058398),(61,8120918072),(62,72845197051661987913998489),(63,968374536541331609),(64,1040453574143320087),(65,1040449724912836761),(66,968374537346687129),(67,8121073719),(68,126457461932231),(69,4888650045274046785122026651254952),(70,136905305669784),(72,8560118007651766681736),(74,8781695141207319666846),(75,8892375605649040023688),(76,616563963369094313989039784088),(78,4888635188481680117181805581631641),(79,75264487762118321952923707),(80,8560329699925943459993),(81,4949457653655518835986540228968599),(82,1373639670742876164),(86,11363446580123690835993),(90,16712114228),(91,873797844385079445),(93,127558852731075),(94,25504284755),(98,508940846780317737),(99,1116994974384062515),(100,986394981894955163),(102,3691421737),(103,7932973754488771240105),(107,74961887156150512749838418),(108,596759038766626497054127767718),(110,131951596798025),(111,1044962120432115823),(113,8671010170416655884454),(114,5030612050871021973307913957351577),(116,1860040527677186083),(117,8892389092256921264297),(120,7379517383583323619400),(122,136905305538672),(124,71939757254718455763452074),(126,9187537021628080382133),(127,7158066371160383324296),(134,131956831748136),(135,1747438439814627332),(137,8892402629447102455981),(138,227054654545955),(140,986406528914571417),(143,986394983572717723),(144,229251932921891),(145,66526627979320),(146,351306061917151256),(147,8376912496917237589239450678476830),(150,6491123774565774360724352868352029),(152,130869614444426742494085140),(153,6577414212),(154,7158160952250988773529),(155,1769956437951479812),(156,1441255788768526368),(157,1044962122311000235),(159,1783467236833591300),(160,8855437067760981745813),(161,1823999633479925764),(163,792342078296632650312870068284),(164,25635856415),(165,103366643802266),(166,224855362748446),(168,213860246470686),(170,1032473126219815922666714988611),(172,8892371093252916822070),(176,217708537167902),(178,118211594150041),(179,569517404623305290145739325593),(180,544985586717884445),(187,10805797016),(189,215509513912350),(192,1342104577746755623),(193,124835942883488859645296644),(194,1035923583082487973),(196,195728774856740),(198,1751936541212688388),(200,1769950939722170372),(205,14353170208199186464772),(208,10773132750418941878306),(209,23576857671343687828996100),(213,98967523492005),(214,1752110268949422126),(215,1121520566727516322),(216,25501884465),(217,25636331551),(219,14094708654722727190559),(220,886463599383047497444481114147),(221,69822882502625414641688712),(222,6912598057),(226,23576045938032805247467550),(227,10847144907794660253730),(228,3137627),(230,216060678782980),(232,136903895998633),(234,8670938104574669963422),(235,963869282075598868),(237,8671014676765800259753),(238,119861129715802),(239,1765621066959118414),(240,1058449279075852442),(243,1058449279075770522),(244,9187577530382810521748),(245,216059605172228),(246,255041944849009797557095907332),(247,213862461562910),(248,134704604504265),(249,1116994970223231068),(251,104466155470997),(252,14019876818575864201220),(254,13893099706),(258,3505286745255513014302),(260,1121528261094211637),(265,124830741298040616528920658),(266,1040453574143393999),(269,188182603630526434778720468996),(270,72846488535426225875116201),(271,1058459173606678686),(272,53170702047531346281834648604441255940),(274,71939794188730202393526444),(275,579423041849166354041236045975),(276,7932991760090046677142),(278,1058448729051619482),(279,1441185969377484837),(280,11216124833512066236456),(284,2545848859249099292676),(285,596759038582046463027678879880),(287,72846340749793457857699976),(288,13893099702),(289,855784546662342809),(290,567652134763541396056477119118361571328004),(292,9039976580387846873251),(293,6107619387),(294,792373507637275007030577659936),(295,274851403513696068247367155716),(296,14430134434),(297,74055377348943474150629534),(298,115466435780621149478830084),(299,1612345298024710191),(300,414365254336880665),(301,136351657132089),(303,574473699359187614264108327065),(308,109963243749448),(309,8458710699115421833409484225216516),(310,118790096097632769001275396),(312,8560329705972318003366),(313,111232612894809131904811055),(314,1441185969377484841),(315,1441214007326736429),(317,1765473183786131486),(318,72846340749794557503545480),(320,72846340826355751168843929),(322,131957100691567),(323,73751633161954827477205143),(333,810731503931039768),(338,414365254538403882),(339,14093717843563721900062),(341,1387139475112755219),(342,6577422413),(344,855784545857069206),(345,918837140468916378),(346,900782054190047304),(347,6308978743),(350,792305201483792373111385710616),(351,105010541944902),(353,60480052248614),(358,8523364134937864912948),(359,7932928714644005396633),(363,127008827957397),(365,1765473183785664542),(366,57430728615632334966276152),(368,441403346520547378),(369,1720571877149917263),(372,25636487215),(376,25636511791),(385,27985240141),(390,25636298783),(397,8781713157804248031390),(399,8560329705973794463902),(401,1486240109874995269),(403,117659824758836),(407,16644751512),(408,136352864600133),(409,7342970121127700349940783689072674),(418,1558297154291458074),(423,132507192090782),(432,8523418180336443785364),(434,3959873562),(437,14647174186978827886626),(444,210013029621791),(446,14094708618988599263263),(449,12819316918),(460,1040449724912754841),(462,128451984265228652957433923),(464,117660227911801),(466,53882244522034),(467,131405465510039),(470,195717969059881),(472,72846340961476385917362334),(481,126457259958374),(482,114861530175977665505599492),(483,13691822274),(484,14967038126),(486,905323042246467737),(487,71939609631215274062962839),(488,8892402627247810994377),(489,210019204644974),(490,1612345298024849487),(502,8560221605838170955929),(503,1035941177416278210),(504,1116976278525124663),(512,12483739711),(514,414365254605537312),(515,1720550983542964255),(518,118211594346655),(524,1603410123627610166),(529,8781713157805590569165),(530,71939609631197679930515607),(537,14631485523),(546,1121500772228898869),(559,6308986939),(563,119858981978175),(565,72846303932862655343345815),(574,1513254010252525640),(578,32989107363876),(580,968380583385440407),(582,14832672962),(586,1396172514837061685),(594,14698569890),(632,968378385771700377),(638,1085496718383702182),(641,132507192058014),(643,1085496718316200105),(650,16644636824),(672,950360688592978072),(674,60480052191273),(679,131956831617048),(695,131956832125014),(709,131956832010392),(730,8523323606392395554974),(741,98966248038452),(756,8191322758108666937497),(765,1486237360290619461),(789,93700901641122298884218921),(792,8892393622246505341086),(793,8191322758109472342169),(798,231453774987314),(817,8120655928),(823,25502113869),(827,860288694569083016),(829,72845197051658138817970329),(833,58830785069094),(836,3547457),(837,25501802541),(846,119988027662287466500734994),(847,117659958976566),(849,770107),(850,131956831895610),(853,129660910084843282132140099),(854,9150512907099087233144),(858,3252517),(859,1121500773102297254),(865,71939646596776409353797790),(867,3186987),(870,23891632196),(877,3416373),(878,3449141),(879,31132348864501445294366740),(880,3547445),(881,4464391319804625338390),(883,3449143),(884,8892402629444485013660),(886,3383611),(887,3416379),(895,3383643),(897,3416411),(899,3219787),(901,3252551),(903,3187019),(904,3252569),(911,3449173),(916,25233924137),(917,25502113852),(926,8523364145387386757278),(931,6912581673),(934,3394471156330082484244),(937,3416427),(938,126455917600820),(940,195719647174733),(944,25504284770),(947,3481969),(950,227055728476210),(952,15533275520426828382258),(957,8120926264),(975,136904701288617),(982,210014103625815),(995,9002839869818775290004),(1003,132507057873052),(1039,60479314051132),(1041,1085496718316462281),(1043,210030746722351),(1047,23891075107),(1053,855785096552456355),(1121,100066833408057),(1131,1040453574143393993),(1132,3113013),(1133,210014103363639),(1135,3383607),(1146,134156191064274),(1147,1071983718196240547),(1149,3481957),(1150,66527030706232),(1153,3481959),(1154,14130485214428430385174),(1157,11806195463340117188633),(1158,131404995747998),(1161,199018987479114),(1164,1071985917487964323),(1166,23891599396),(1174,195719982514212),(1176,3383679),(1177,25300811838),(1179,1098979476295163925),(1181,125736218285663139643449394),(1184,3416445),(1186,8523395679382683541654),(1189,25502122043),(1191,441400596197990425),(1192,25636233278),(1194,991285),(1197,9002839869818506772631),(1199,8781713157805590405283),(1200,66526762221624),(1202,131954214576300),(1205,3416421),(1206,14698602646),(1207,25636249679),(1209,113262516822174),(1211,8781695141208057634991),(1213,196819494158374),(1219,131956831862838),(1222,23892639749),(1224,3113019),(1225,53881573138485),(1230,25636356151),(1231,3440693),(1233,3137628),(1234,64685132308770366667554967),(1239,118211393167510),(1243,210019204644958),(1247,995413729310507164),(1249,1663173),(1251,6577422404),(1255,1396149973036736534),(1263,3449189),(1266,2924604),(1269,196819762864198),(1270,23891632164),(1271,66527030583337),(1272,1044962120432017571),(1277,8892393620597372223599),(1278,202317723713577),(1284,11363464596172608708628),(1285,62129789698128),(1288,1612349146650828835),(1289,1441214007125401641),(1290,25636429871),(1292,3449191),(1297,434217),(1304,66526627987512),(1305,7382745180),(1309,202317723467817),(1310,25233924149),(1313,25636487227),(1314,7382728766),(1315,8781695141208057520291),(1323,15705358435),(1327,109963377303606),(1328,128655343566909),(1330,122608365813934),(1331,1076469725167837367),(1335,1414163272303042586),(1336,1040435979876753577),(1339,8892402629447102603466),(1344,210013902397534),(1354,3088444),(1355,11437481256048577101871),(1357,927846539149631651),(1359,15385025943226355720242),(1360,2924597),(1364,3375163),(1368,25636356155),(1369,1035950524204638402),(1370,13577884594529976844312),(1373,25233924151),(1384,136351656640575),(1385,98967321780281),(1389,206716306628649),(1395,968378385838825625),(1396,14362935448),(1397,999917328870596761),(1400,66526762221609),(1406,1950092727270375456),(1409,128657222557782),(1410,23891353636),(1411,136355146301539),(1414,8523364151435908800665),(1423,2916357),(1424,1117021365884354671),(1428,25501851693),(1429,1396148323836420118),(1451,23891632201),(1462,27984879669),(1466,210013633863759),(1472,100065961246871),(1475,1441182670305599513),(1484,25569280068),(1485,70126184003807081819349128),(1488,209463542431794),(1499,112162871140533),(1502,1062978718233223331),(1504,896282853212880934),(1507,14094708618988599263279),(1508,3416117),(1509,210012828524606),(1512,58830784872510),(1513,1711563576638349353),(1514,210010881908759),(1516,70126220762172394527023240),(1518,842274297670394025),(1520,3691421716),(1524,1121530463137497257),(1529,210013902397502),(1531,210012828319775),(1535,3113005),(1537,102266795696182),(1538,64684320570944889677881480),(1542,3113051),(1544,11437526295343385591830),(1547,968374537346662553),(1554,70126220951329077441519782),(1558,9039976582034362949807),(1561,23891599428),(1563,136355549855864),(1566,53882244448306),(1571,60480052453449),(1580,901179),(1584,1067454278904684692),(1585,8120655927),(1586,968378385771602073),(1588,131956831846452),(1590,6308986935),(1592,1085494517682479270),(1594,873787398823288983),(1595,109963645616191),(1603,1053925883809447993),(1604,100065759666233),(1610,7933005280234777591958),(1611,1040432681274646678),(1613,72846562344937562890952873),(1614,72846488553457668425375913),(1620,855784546662473897),(1623,1040432131384615062),(1627,1040435979809628329),(1631,1878061524934475818),(1634,8781690634858913095846),(1644,1022418282630906004),(1648,105015575634078),(1652,126456320278591),(1676,102264782921786),(1678,206720401080441),(1679,12483723325),(1680,9002857884217351807124),(1683,13758865594),(1685,128656283213930),(1691,14362935417),(1692,136351656124469),(1697,136351522422845),(1708,128657222738026),(1710,7748506314299954946196),(1711,117659019452473),(1712,9002835366218879410324),(1714,117660227412026),(1719,873798943896707223),(1727,1720507014756220990),(1734,126458199482470),(1739,9150639029328660070468),(1741,109963377582134),(1745,1720507014756221022),(1753,92369178271801),(1755,109963646017594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2468245 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e01c8025008d 0x3c4025c9df0069 0x3e428c878d1282 0xa4131801511b2) (w 0x33841c18389198a 0x2d433b824100ae 0xe402380490086 0x18fc320800b004a)) (q (w 0x12a02bc0170022 0x196c134878d1282 0x190401a404b8c26 0x9a40238049016a) (w 0x25040088017004a 0xd632d878d13be 0x15c01a8c2d0411 0xe402480470096))) (q (q (w 0x4432080b5004a 0x2d402b8445002e 0x347c01a40638022 0x940d585b504a6) (w 0xc4006806304c2 0x2c02381650072 0xa92032c0110c82 0x5403984010a32)) (q (w 0x1094081896d03ee 0x834130826500ca 0x10c05a805700c6 0x340248017004a) (w 0x11c0b280390062 0x15e00886410016 0xd4124811901f1 0xc7c09d84450096)))) (q (q (q (w 0x3402b86530176 0x12402381650062 0x190431f80170072 0x940058011016a) (w 0x5cc06881048017 0x2e338800a8023 0x3d2012c01715d1 0x7fc01d40358ce2)) (q (w 0x4c15c814b0672 0x1cac1a2833f0212 0x4e28c89410e06 0x2f2c26e836f10f5) (w 0x14ac01f80130f32 0x191c18a8657002e 0x4e00a85190016 0x1425f808f0591))) (q (q (w 0x157401586e702c2 0x17d429786390abe 0x271c173878d0bee 0x216c6068a4518da) (w 0x1f045f4836f077a 0x4c2b7887d112e 0x5c00a84330a32 0x2c32383150ce2)) (q (w 0xd0c17380c48027 0x2c12015c87d10b6 0x51c359822b0342 0x5441948a130722) (w 0x277c37681150d12 0x14c429985f7024a 0xd943c687870f26 0xd0c4c886a318b2))))) (q (q (q (q (w 0xa7400b82910922 0x1cc200802b0016 0x10040158a5f0052 0x40148be900e6) (w 0x9407383150026 0x2c3238017006a 0x6bc0ec86b6804b 0x7c62c402b80ea)) (q (w 0x4404c40358ce2 0xae02183090056 0xd201cc1c91795 0x9400580730056) (w 0xa40e880170002 0xd60128039002a 0x744039802b013d 0x2c00b80010052))) (q (q (w 0xad2015c0250ce2 0xee00b852b09ba 0x5401484dd18ed 0xd600b80350076) (w 0x5c01a801915d1 0x24dc25f40358ce2 0x1e344ef871f160a 0x542198c0d0a32)) (q (w 0x22a444b802b077a 0x5c0128309006a 0x96338800b0c8e 0x5ec08780a90399) (w 0x27f423d845902a2 0x2ad417881b3075a 0x1d9c498883d097e 0x1e1c3cf89df0e3e)))) (q (q (q (w 0x1eac2a7878d0f1e 0x2c2748c0d138e 0xef428c84930ce2 0xca015c67101ba) (w 0x3b40e68393004e 0x7425f89c7014e 0xbf413c85190926 0x4dc1b98276804f)) (q (w 0x11f438b871902a2 0x17dc2fa8027077e 0xbf44fe8a3b170e 0x211444f885904f2) (w 0x162c3cf801d0056 0x19c400584930a32 0x1c7c3b38689002e 0x30343c6878f0f26))) (q (q (w 0x19c4012806b003b 0x9e0058647002e 0xb7c1848b2b0831 0x1b9c0c4819312b6) (w 0x2c323801713be 0x504033402b8182 0xcfc601807103d2 0x1e343cd865b11b6)) (q (w 0x3f41f4801f0056 0x127c03984d3042a 0x4014896d0a6e 0x940358027002a) (w 0x19c40058647002e 0x9e338808c804b 0xc44b68537044d 0x159c2b2864315d2)))))) (q (q (q (q (q (w 0x9c00e80150052 0x225a00ec017004a 0x1e1c1fe89310f5a 0x14646068a0b138e) (w 0x640128557002a 0x191c00b867100d6 0xd82013c01d0016 0xa62b48567016e)) (q (w 0x940138001000e 0x7c005801d062a 0x7d409a40078ce2 0x42db8cd90026) (w 0x15b42b58565016e 0x640358657000e 0x19c4012801d062a 0x600b800b0c8e))) (q (q (w 0x1e0d98b7502a1 0x135a005c07f04a1 0x27c405d825100e2 0x43a009c3e30b42) (w 0x116432d815106a6 0x1f1427383c4802f 0x11643bc89410a32 0x1dfc3b389fd1476)) (q (w 0x1b8a00cc2ff0c9a 0x22ca00ec2ff037e 0x22ca00fc01509d6 0x4da012c01500aa) (w 0x95c0e240278a3e 0x3092015c55912f6 0xb3c0ee403185a6 0xc0443f886f1092)))) (q (q (q (w 0x193455d82df05ee 0x21fa019c0151166 0xbfc175885d059e 0xd600a88b305be) (w 0xee00a88b30c9a 0x1b9c03684af0929 0x22ca01fc99f0dba 0x22ca023c01509be)) (q (w 0x228a024c015147a 0x2db43bc4047808e 0x8e42b840498092 0x1f1431c817f052a) (w 0x19343bc896b0466 0x86a025c0151166 0x5f410740578032 0x1b1c38785fb0b86))) (q (q (w 0x156c2f6843f021e 0x18e32c89ed0d9a 0x1964178293058d 0xdf4122836b02c1) (w 0x15ca033c2eb058e 0x19403386390096 0xd4c03182f108ce 0xbac1608a9506aa)) (q (w 0x25044b587c518c6 0x1dfc3b387790ea6 0x2aec3bb88df1262 0x12a031c0151166) (w 0x1dec32d8573025e 0x25044b582eb0c72 0x544598abb0ef2 0x28ec22c80628097))))) (q (q (q (q (w 0x2aec3bf876713fa 0x18a2033c0151166 0xe2c1b68621002e 0x247403381c7058e) (w 0x25ac09b86b900ae 0x1ddc46f804b04e6 0x1dec097877f0ece 0x236432d835305d6)) (q (w 0x22cc55d87791282 0x147c00bc7c5002a 0x5445982eb0ef6 0x15e2fa80628097) (w 0x25ac17581b100c9 0x1ddc46f87791282 0x18e00a88b31576 0xbac3bd843d002d))) (q (q (w 0x15c31080630c3e 0x22cc55d877f0ece 0xcc42e4017802a 0x54459877f0e52) (w 0x4dc21d862880af 0x9ec01283550716 0x237c0cb82c706da 0x1ddc619891d1422)) (q (w 0x1d9c48181c10526 0x5c025864d11f6 0x22cc17587c500ae 0xbdc4594017802a) (w 0x9aa012c86f002a 0x772025c55905c6 0x22cc1808849006a 0x8a2012c025002a)))) (q (q (q (w 0x212201ac8f7079e 0x7c424405789d6 0x18e1448bc6803f 0xca033c2e30409) (w 0x2172019c5291266 0x54459803315e2 0x22ca019c3630a52 0x15a035c01512c2)) (q (w 0x14a4035846709e2 0xcc00a88b3004a 0xcc46c886e8067 0x22cc32687791282) (w 0x22cc0ee8025002a 0x2044e74033802a 0x267c01f86e7115a 0x139c451889906de))) (q (q (w 0x22cc175803309be 0xc4433d403f802a 0x3044137885d036a 0x5240a98393003a) (w 0xf444568a15054e 0xdbc334899d0bce 0x237c49882eb0066 0xec3c086890eee)) (q (w 0x137c45184eb1092 0x5445984e71132 0xee458803f10de 0x22b454d83cb05b9) (w 0x4c12889af09b2 0x212444c8aeb01aa 0x137c27584e71146 0xcc4598049111a))))))) (q (q (q (q (q (q (w 0x54458803b10fe 0x2f04456403f804a 0x35400981b509b2 0x228c4248899182e) (w 0x22cc26f84eb09ce 0x22c401d887f0066 0xfc4378025002a 0x2e0058aea804b)) (q (w 0x1de44a080190cb1 0x9442e82ff0c9a 0x21fa00ac0151166 0x2c00f4017802e) (w 0x5c0238033002a 0xa3c0024015804a 0x9444a280b6800b 0x257a00bc1d90f8e))) (q (q (w 0x1cc44a40198ada 0x965ba81de803f 0x1d7a019c42300bd 0x46cb403b829a) (w 0x32241f88886807f 0x16bc12f40478002 0x15e00080d68093 0x2142035c0011171)) (q (w 0x443b406d8002 0x1d600088aa80e7 0x192203bc0011141 0x445f40818002) (w 0x23e0008886811b 0x1f5204cc0011179 0x4432409b8002 0x29e0008672813f)))) (q (q (q (w 0x30da054c001065d 0x469c40b58002 0x3060008d42817f 0x1dc2062c00115a1) (w 0x431540cb8002 0x35e00086ac81a3 0x145206ec0010661 0x402c40e18002)) (q (w 0x3c600081f280b3 0x2c1a072c00101c9 0x402240f38002 0x31e00080c6808b) (w 0x96a07ac0010425 0x459040f78002 0x35418582d88003 0x94457583c9039e))) (q (q (w 0x2594538407f80fe 0x2460e981bb0122 0x325c048827d08d5 0x144400a40f98b52) (w 0xf42d4809081f7 0x3f606a8c968123 0x440e9803d01f1 0x321c04c40f9807a)) (q (w 0x41e69580988207 0x23a085cdb7003d 0xc2c07e41118d3e 0x466009815881fb) (w 0xa0208dc56503b5 0x159407141258b5e 0x4ae2b38cc481c7 0x8e204bc5a1012d))))) (q (q (q (q (w 0xc1c03e40218042 0x4d6183816680fb 0x9b204ec0830139 0xb94031413b963e) (w 0x39618880e480c7 0x5209ec0030371 0x129400a4141893e 0x52e2138014828f)) (q (w 0x520a8c42f0029 0x10b400a41538842 0x566291801482af 0x520aec5250029) (w 0x14e400a415f8a6e 0x59e29d801482cb 0x5208ec11d0029 0x32400a4117822e))) (q (q (w 0x47e08f80148193 0x520b8c50f0029 0x144c00a41798a1a 0xc61688030802b) (w 0x2a04ecb0d0139 0x5742aa400b8792 0x99c278417d82ea 0x7c4051417f982e)) (q (w 0x28e1e4800d07be 0x141c10e8c610bc5 0x7641384187860a 0x349c0c341898ad2) (w 0x3414382bb06fe 0x58c31f856705ae 0xb6416a8c710062 0x27a018c5a10312)))) (q (q (q (w 0x61e461808f05ce 0x62e2498ba10e55 0xc1c6b78c970051 0x5a014c5690ace) (w 0x5fc60b80d514ca 0x27200bc30709e2 0x10540bc409d8b42 0x4260848170831f)) (q (w 0x12fa0c9c4dd00ed 0x2e6a094c71f0252 0x17a0cac41108e2 0xfba0cbc15902ba) (w 0x60a0d3c4d90752 0x137403a40e981d2 0x6ae29f85548307 0x5e20d7c11f02e1))) (q (q (w 0x5940bc41b18296 0x65c0a3815782ae 0x17c08b8170836b 0x28401b84d48373) (w 0x4260848a6e8377 0xb6a0e0c3c90c65 0x2ec2f441c58bee 0x291a05dc3c904a2)) (q (w 0x70c16141c78ad2 0x173a0e1c37b0c06 0x47a0e6c1510ad6 0x47e08b81cd0dd2) (w 0x17520e8c5190749 0x9741c341db8296 0x20ec16c820102c6 0x2420e5c1a50396)))))) (q (q (q (q (q (w 0xc0414d40918616 0x47c08e834e83bb 0x77e0a58015023f 0x6ba002c28d0009) (w 0xb40b041af828e 0x7a60a0817883c7 0x3201dc03b0c09 0xd407141f1845a)) (q (w 0xdfc06b861107d6 0x35e0a088d6806b 0xbcc0368091013d 0xe3a05fc2f5017e) (w 0x134a071c3930462 0x13da0f9c14102be 0x2b4a0fac52d08b6 0x27a0fbc1dd00fe))) (q (q (w 0xbd4179806d00fe 0x31941bf800a83f7 0x4740b3817083ff 0x59e04481f2823b) (w 0x2a101c07d1a6d 0x314334400b824a 0x81e2458048824b 0x6160bf8185182d)) (q (w 0x4e054801301c1 0x74206bc15f01ad 0x21340f982890ab6 0x38427583e30232) (w 0x38208cc5cb0152 0x46605481191046 0x2c40098be1011d 0x4e08c807300da)))) (q (q (q (w 0x168404e85030129 0x21b443580958732 0x27600984df09ce 0x1352058c30b01f1) (w 0xa9a08cc15f0282 0x6dc031836f03a2 0x24c405881110512 0x23643c687870dce)) (q (w 0x34dc58189ef10b6 0x74408c406389be 0x21ec01b8289036f 0x21642d180fd0142) (w 0x254083855b13de 0x4c04e84e700c6 0x7640a388f480c7 0x2ea104c5a109fa))) (q (q (w 0x181c2d1811b038e 0x43c010819a8177 0x1a2c0288bd30556 0x25ac4a086db0242) (w 0x1460ce8adb0ef2 0x75c1a884b91461 0x14442d85070222 0x27417b80630f82)) (q (w 0x14442c411b89be 0x46c04a80bb0f7a 0x18c04e82f709ce 0xbcc04f40518026) (w 0x2822031c2df01f2 0x277c36e85770976 0x18c060865b0f1a 0x2c404f819d01e6))))) (q (q (q (q (w 0x18e02880730026 0x30439581270f0d 0x146429586c3028a 0x1594303820912ee) (w 0x187404080630b7a 0x1dc2d084910af6 0x18e028807509ba 0x27a040c0f31325)) (q (w 0xf1a04ec08f019a 0x104c1ee89c314ee 0x181c04e803d001e 0x18c04780810aca) (w 0x137403b85a10916 0x1cc00980750922 0x288c04f406380a2 0x274058c0fd0103))) (q (q (w 0xdc07981b6813b 0x2742d180a10176 0x18c058808f0512 0x4e02880730026) (w 0x35408c81f700f5 0x12dc2b840518b96 0x25ac3aa876080c7 0x3dc32687791282)) (q (w 0x2554009832700a2 0x15540bb817080a3 0x2760a0815f0916 0x28608b87d7023d) (w 0xd6429080b30e99 0x33628f82ac8163 0x15c208bc3ed0091 0x1cc03585591542)))) (q (q (q (w 0x2b41ab80208237 0x24743a286e1055e 0x932010c28f051a 0x19843c9816f0d12) (w 0x6740cf82a30046 0xa3c30e806d0042 0x1436784b70976 0x16035809b0772)) (q (w 0x288c04f85af022d 0x1407384ef0982 0xecc1dc818d0e4e 0x122c1fb809b0236) (w 0x144039828f051a 0x13c03640058026 0x86002805100e6 0x1b7c39d84af0ed9))) (q (q (w 0x8e2ac819d125a 0x89400c814703bd 0x113c2bf8c9d0bce 0x12341e3874900ba) (w 0xe7c0c5803f153e 0x104c1e580c11386 0x27c2d7803d001e 0x156403980210046)) (q (w 0x122c009805100d6 0x12dc1704019800a 0x15640398019095a 0x14028801300d6) (w 0x12e425782e0800b 0x1b64255876c8033 0x30400c82a90e9a 0x1fc040401980e6)))))))) (q (q (q (q (q (q (q (w 0x1d400c8289011e 0x1403b80e109ba 0x4c035855900e6 0x1e3c395400580a2) (w 0x15d45de88fb036a 0x660358559007e 0x62010c9e50aed 0xecc11d83c7089e)) (q (w 0x104c0ca83d908d2 0x7fc01e800f0092 0xbd404f806d0b5e 0xa8414f801f05e6) (w 0x14400980730516 0x122c00280f705be 0x2c065899e8033 0xbcc17a809f00da))) (q (q (w 0x1ac2ac80730032 0x1407b80510026 0x13740fd80748017 0x1407b800b00ee) (w 0x21b2002c05100e6 0x1dec28c84df059a 0x3e407e8d368017 0xb7c07b81dd15a6)) (q (w 0x31a2005c9550016 0x2e002800b12aa 0x4e0058bc900e5 0x5ec0e2896f0c3d) (w 0xefc05584be8033 0x8e01381370276 0x12fc14783b90321 0x8c29080b30162)))) (q (q (q (w 0x101c00c402383d6 0x277c38f802305e2 0x12143c68199033e 0x1d8c3cc80c111b2) (w 0x1cc04d80130dee 0x4e0058005011a 0x1dc03680fd0305 0xbcc05f82f5013e)) (q (w 0x3dc005800500e6 0x1400580b50026 0x122c2d0808a800b 0x6b2005c6070aca) (w 0x4e0d981ef05d2 0x1c087835502d1 0x8e32687771262 0xc0c13581a317ed))) (q (q (w 0x2504594855905c6 0x9c1a58168804f 0x24c43bf89030ef2 0x15ca013c64d0eee) (w 0x28c201fc65b0466 0x1a41aa86d1025a 0x156417188270096 0x1bc05280e28093)) (q (w 0x1a24024814906e6 0x25ac4a0803f0f02 0x209c3bc83030ab2 0x1ddc498877f1206) (w 0x60465f40498c9a 0x13e54086830f32 0x474050815703e1 0xce089803280a3))))) (q (q (q (q (w 0x1c202ec66f021d 0x54426d80db0c62 0x57c0ab81790112 0x145c0c740738282) (w 0x25043a986590b7e 0x103406d81a68103 0x942045c0790a7e 0x103406d83810562)) (q (w 0x2960e48666811b 0x6c2004c3810011 0x14cc1bc40ab8282 0x4740ab800c815b) (w 0x5040af8aea8163 0x65c05581b88167 0x12055c14102be 0x187402440b5853a))) (q (q (w 0x2fe352888f0f72 0xee408780bd01d1 0x1ddc32d8c330696 0x25ac2ac8941007e) (w 0x346205ec64d0ef2 0x263418180230166 0x1de44b58941007e 0x240c3bb8931104e)) (q (w 0x8e2ac864d0efe 0xf7c1ed831b00e1 0x10340f98119069e 0x2f401140c18282) (w 0x1de44b58303131a 0x93c1c640238c9a 0x2ca45588a43080e 0x147c4a089310d12)))) (q (q (q (w 0x1de43bb878100de 0x2f61a1864d0246 0x3a63e4888f19d2 0x5743eb40238046) (w 0x30605980c1013a 0x240c4988bd50095 0x1de43bf877700de 0x2fc3268747003a)) (q (w 0x100444787b910f2 0x25ac4c680bc803b 0x74200864d0ef2 0x101c153401d8046) (w 0x1ba011c34306d2 0x8c056804b06d2 0xfc4138d65004e 0x240c4988689131a))) (q (q (w 0x1ddc3c0896b1282 0x156432687790efe 0x242a00ec0e9003a 0x2d5c444402386ce) (w 0x74c1828030804f 0x326c0064031800a 0x2dc07f406f8a06 0x2f6404b83dd00de)) (q (w 0x1684188803d001e 0x178a037c0050916 0xf411f8413089e 0x25e002848b0622) (w 0x1502056c6631ac9 0x2f60028147034a 0x1ec05680d70039 0x25cc05b8d5c803b)))))) (q (q (q (q (q (w 0x142788c1703b2 0x25044c8810a815b 0x7600e864d0ef2 0x168c070815f0375) (w 0xd0c01340bf8282 0x25ac4a0865b14c2 0x1040e58070804f 0x74c65780fd0256)) (q (w 0x12038c005060a 0x182431a40d780b2 0x28c4d740e98906 0x3e607080f7800a) (w 0x32a207fc3011095 0x28c1e58103057e 0x103408c81f30182 0x50404282df01c2))) (q (q (w 0x7404280ff000a 0x75406740a3800a 0x1364269839701b6 0xac0bd83cb0322) (w 0x14a429781031432 0x17e43c68299052e 0x62c22f86030c02 0x156428c881f0cba)) (q (w 0x1eac42183690686 0x79416082df0602 0x21407f80a3003a 0x80c015c005003a) (w 0xae01580a9000a 0x6aa051c0851a6d 0x349c0458403137e 0x19dc26a84d90172)))) (q (q (q (w 0xae41e4838702b6 0x13c406a805b1ac2 0x22e002818502fe 0x357a05cc52902f9) (w 0xb7c0158db30116 0x16bc072402b803a 0x366a06dc005001e 0x230c06d80e585d6)) (q (w 0x40e00e80ff808e 0xe82085c2eb0221 0xe9a015c02b0206 0x32dc657807103fa) (w 0x2b2038c0050062 0x944056c0d5128a 0x305c0fe8a6503b2 0x36cc081cae702fe))) (q (q (w 0xac00e82df00e2 0xa44d24071800a 0x7f461281630762 0xc40e98cb7195e) (w 0x1c46af80050b46 0xc600e82df0056 0x1405b8c750201 0x1bc3eb809680e3)) (q (w 0x1be00285a3079a 0x179c0dd81c704a1 0x1e644db83d30a52 0x1bc2d180bb004e) (w 0x42c00e88c3008e 0x9e00e80310056 0x3ea015c4eb0a9d 0xc60ac816502a6))))) (q (q (q (q (w 0x9c04284df0add 0x24469b4085800a 0x216013808501fa 0x21401382eb130d) (w 0x20c0724091803a 0x42c048801d010a 0x153a041c01d010a 0x20c01380590602)) (q (w 0x43202cc005003a 0x1646af408385fe 0x29940564085803a 0x2b9c0bf864103fa) (w 0xb7c0418085002e 0x1644618db3004e 0x1200bc005003a 0x3fc085401d8206))) (q (q (w 0x2edc2ec81da804f 0x28411181e70ada 0x2cc1014059800a 0xc41034085800a) (w 0x17c03780ab0142 0xc4401e823f079a 0x23f2018c0050b5e 0x104c1d980db0216)) (q (w 0x295c2d7803d0916 0x57c0f4409180de 0x5c0188090815b 0x52c1594031810a) (w 0x560a380150162 0x3ac0508059032e 0x2043bc4091800a 0xf0c083864d0bf2)))) (q (q (q (w 0x34dc0af8141004e 0x24600b809114ae 0x6ea058c0bf1a6d 0x2fe2d1815f0282) (w 0x21401880b10121 0x5ac1378afc8063 0x15541b786350f02 0x2acc08881950c9a)) (q (w 0x1bc03e80db0216 0x104c227800f073e 0x8fc1e6805f0916 0x142d78311007a) (w 0x104c007839f091a 0x17e2d7848b007a 0x122042c0a30009 0x1de44b583c3131a))) (q (q (w 0x4c02e40918c9a 0x19640838b1f0a3a 0x24c45ff80910176 0x1de43bb896b1282) (w 0x187469b80270c9a 0xc402f808503ca 0xbc1c08242804f 0x1942ff83328063)) (q (w 0xdbc4ce80870646 0x1340a187150d96 0x2c7c3668759007e 0x196409780170642) (w 0xa4018404d8ab6 0x51c02840318b42 0xdcc12a405180b2 0x196c1718bf306a6))))))) (q (q (q (q (q (q (w 0x145c0288a571ab2 0x19644c68d8d002e 0x25ac4a089031262 0x19343bc877f0eee) (w 0xc6018800480a3 0x9c0598d5f00a2 0x295c0314051802e 0x28402c801480bb)) (q (w 0x1428b805d002b 0x1de44b589410cb2 0x16646180170c9a 0x18d43eb804d1ab1) (w 0x5ac1c7839304de 0x14a42f3855502fa 0x237c344899d0cd2 0x25ac4a087531262))) (q (q (w 0x19343bc87770f02 0x1dec28b836f0916 0x16404a85a10222 0x13601380511186) (w 0x12a00ac0150009 0x357c3bd404b8366 0x2464a40518a32 0xc1c60b8ae701aa)) (q (w 0x5c0288059800a 0x1ea02ec04d004e 0x9c026805d1186 0x1340598d36809b) (w 0x76439e822880bb 0xf0c2fc810680bf 0x224486881f1232 0xf2415c84d9067e)))) (q (q (q (w 0x614004805b06c6 0x4d457380d502fe 0x14183801700a2 0x3540bf805e80a3) (w 0xc1c69b8011182e 0x10c28c8051000a 0x46026802700ba 0x5408384b70d99)) (q (w 0x1de44b580170a2e 0x250432c88c30c9a 0x1ec461864d0ef2 0x9c02680111186) (w 0x560cb80148023 0x12013c3110009 0xc14002404d860e 0x1760d2800480a3))) (q (q (w 0x1202fc1a90009 0x2d40d0406386b6 0x21615c800480cb 0x12043c0b50d39) (w 0xf3400240919a42 0x2c627880048147 0x1205ac0b70009 0x4d4002407d80fa)) (q (w 0xa60148004816f 0x12072c17f0009 0x61400240eb8396 0x4600880a6800b) (w 0x2f74004800d01f2 0x212a004c01700a2 0x263400884eb0092 0x11c68e877912d6))))) (q (q (q (q (w 0x794008861d0012 0x4405480110056 0x2ac03181e08013 0x1ea00bc0170142) (w 0x12600480111b66 0xac00880a9002e 0x36cc3bd40178022 0x384054809d0a2e)) (q (w 0x22d2015c0090022 0xaa009c04b0026 0x6445d402b8092 0xc8c1b983711226) (w 0xa146d18d7f0026 0x1d6409b810f0e1e 0x24c44c6803f0ae2 0x25043a987671206))) (q (q (w 0x1de43bf877712d6 0x1543bd864d025e 0x5c52b802b0106 0x2600880d70012) (w 0x18c05081e10029 0x3dc0064011802a 0x4e004809a801b 0x5600480011465)) (q (w 0x5e004800118b1 0xe7c4e1848d02f1 0x16bc007803d0826 0x1bbc08440198916) (w 0x26dc22f87990a2e 0x24047801f0686 0xfe0b380ac8057 0x814376814f14dd)))) (q (q (q (w 0x3c44a586010f0e 0x70c015803f0a2e 0x62c0a0815f0032 0x130403f808f018e) (w 0x7c1a1806b0ab2 0x1f40c9403f8012 0x3d455440498012 0xfc03a84910092)) (q (w 0x2400f806b0ab2 0x194077822e807f 0x1ad41dc8021097e 0x1c7c3448161008a) (w 0x1e4c30086030a5e 0xa5c078845f0f1a 0x1464249872b0532 0xda41a185590316))) (q (q (w 0x7a010c009003e 0x1f5a024c0090d46 0x1cc0b881510192 0x12e060815f015a) (w 0x73c0678145070d 0x180c10081cd040a 0x17c13f85e70c02 0x145c0cb80f10bb6)) (q (w 0x10407580490096 0x7c00b84c10182 0x7940368021017a 0x24028803f00d6) (w 0x176c13f89fa8083 0x12628b819701e2 0x10601f80410151 0x122c04e85af0091)))))) (q (q (q (q (q (w 0x2e0426d40498012 0x57c05681710112 0x5b4102404b8282 0x145c07884050c02) (w 0xac02481c30096 0xd0c260815f0282 0x794036802106d2 0x23c00f801700d6)) (q (w 0x2401f8041008e 0x844a780748043 0xfc0368041011e 0x2400f806b0ab2) (w 0xae026808a8043 0x1bbc37c82bd14dd 0x151437286e70c02 0xd0c047818701a2))) (q (q (w 0x1ac04f81bd06d2 0x10740aa403f8012 0x24b41ea82990036 0x12dc4ef8a190196) (w 0x16f4558879b0f32 0x1c3c03a8491002e 0x3343a38521021e 0x4c004806b0ab2)) (q (w 0x14cc298817a8037 0x148409b801b0083 0x33403a81bd0e8e 0x24009806b0ab2) (w 0x10741dc839c8037 0x1c5414c81ed008a 0x1e1c0a680cb022a 0x1804299878d0f1e)))) (q (q (q (w 0x6c078845f1296 0x6f400f80170b7a 0x12440358559019a 0x6e009800900ea) (w 0xfc01580750496 0x8404f801f01ce 0x2e644c8402b8012 0x5c2ac80c101ba)) (q (w 0x5e004806b003e 0x180429786890441 0x1cac078845f0f26 0x156406680170a32) (w 0x1d1c00f83690686 0x1b40358021013e 0x5e00480130056 0x29bc01184f3054d))) (q (q (w 0x1bbc37c879b1296 0x15c37286e71282 0x130400b808f01a2 0x6f400f83690686) (w 0xac03682fd00d6 0x5e0048021013e 0x5c010801b013d 0x5c03a824b0012)) (q (w 0x1e6200bc009003e 0x2640008bf30102 0x1ac0af81410022 0x374099401b8012) (w 0x6c06d80090ab2 0x1ac2ac807f018a 0x6a010c009002e 0x1ac2ac80b3018a))))) (q (q (q (q (w 0x262011c009002e 0x5d41e5806117a2 0x13641b18a67010a 0x10c02d83c9020a) (w 0x35405880b7000a 0x1ac02c804d01ca 0x1c4427740058012 0xfdc15b852f02c2)) (q (w 0xae00480e70982 0xd543c681290809 0x14bc0bd813700a6 0x180401580dd056e) (w 0x23c0c380c50a8a 0x8c2498519000a 0x27c3a381bd019a 0x5c03585590042))) (q (q (w 0x2a02002c0090026 0x2043a4879900ce 0x264000837306e2 0x57c0a080110036) (w 0x130400b806b0ab2 0x2f74006401b8012 0x38a006c051011a 0x1c7c34484bf01da)) (q (w 0xb43c687930772 0x1a436881d1181a 0x4c28c849302c2 0xadc297852d0386) (w 0x340478047018a 0x794036855901c2 0x5c035861d0012 0x36004801b000a)))) (q (q (q (w 0x286438181f50afd 0x2dd4300879b0f32 0x24c09e80868043 0x5bc057813109d2) (w 0x1c2c50c863d06aa 0x5843c68793026e 0x15641b981f902f6 0x1a011c0130e8e)) (q (w 0x8c12c810f1346 0x33417e81bd0e8e 0x156424985190042 0x30c48240238026) (w 0x4dc087817b000e 0x8c1b781bf04b2 0x124c28c80cd0042 0x27c3a381bd05fa))) (q (q (w 0x14036801b001a 0xc8403585590982 0x160048013002e 0x1741c8833f0109) (w 0x9bc344816b0c82 0x1e846028019035e 0x11c41cf848d0c6a 0x314092807902ca)) (q (w 0x3c01e83ed012e 0x122c013807d040e 0x462380770b5e 0x5c008800500ea) (w 0x4da003c00900d6 0x36009851f0a42 0x1e00280070151 0x50c3658041009d))))))))) (q (q (q (q (q (w 0x660098521001a 0x1e3450c84c313d5 0x33400c80150cb2 0x1c04f8747037a) (w 0x156400880990002 0x1d400b832100d6 0x4e2000c009000a 0x5ac13780910d12)) (q (w 0x3a405a863f0f42 0x1ba4019899d180a 0x1e41f6839f0fae 0xf4051808f018a) (w 0x9c03e8207001e 0x1dc2d78015002e 0x4295851909ba 0x2a4004800500ea))) (q (q (w 0x14ac05280050bce 0x2400280750002 0x106c0018086800f 0x1bfc1a284f70126) (w 0x1c1c3c687870196 0x2f2c012816103f2 0x1264035899d061a 0x2428c80750a56)) (q (w 0x33401081c90026 0x1c04f8747037a 0x14ac28c80150b7a 0x1403a80010932) (w 0x1ac2ac80170642 0xe0c06c40018012 0x140c008831b043e 0x105435540038002)))) (q (q (q (w 0x4fc28b802d015a 0x9d402986590c76 0x25ac344878f1276 0x3343a1874511f6) (w 0xc04c80f30d9a 0xdc24481c10b1e 0xf2c1f583e901a6 0x61c04f81f30232)) (q (w 0x2fc06e808f018a 0x404a80b30282 0x37a001c0090026 0x5cc0388c5907ba) (w 0xc40c4802f003e 0x42d0804d0052 0x2e435140058012 0x44005801f0fae))) (q (q (w 0x24000806f0916 0x17fc006817a800f 0x4944a8830d04ea 0x1cec3a289310d12) (w 0x15c400480c500ea 0x240798099138e 0x17f429981e28017 0x29146368c3d0bfe)) (q (w 0x124400583b9096e 0x264062808f00ea 0x1c004801301e6 0x1bc04f8005030e) (w 0x64c00480030002 0x35c004800300ea 0xd400e40038002 0x1e004804d0162))))) (q (q (q (w 0x16000800501ad 0x2d5c04c800701ad 0x432c878d13be 0xc00280770a32) (w 0x1403b81830012 0x18e42b840058012 0x2ec01d8187152e 0x23c2bd861d0b7a)) (q (w 0x404a80dd000a 0x1b3404c40078012 0x1e344ef86e7000e 0x1964522852d0a5e) (w 0x146404a80dd18da 0x406b808f0006 0x60048005018a 0x314000803900e9))) (q (w 0x29c00480050006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468245 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3969,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,Z1828,(R u63 Z2823 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4071,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1210 u96 96),(R u112 Z2042 112),Z3331⟩,⟨(R Z576 u108 108),(R u32 Z1394 32),Z2309,Z3623⟩,⟨(R u1 Z804 1),Z1572,(R (R Z2616 u52 52) u59 59),Z3864⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3991,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1880,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z417 u89 89),Z4110,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1271,(R u121 Z2104 121),Z3390⟩,⟨(R Z627 u69 69),Z1428,(R u62 (R u42 Z2348 42) 62),Z3716⟩,⟨Z866,(R u65 Z1673 65),Z2679,Z3886⟩⟩,⟨⟨⟨Z189,Z4017,Z189,Z189⟩,(R u70 Z1099 70),(R u70 Z1935 70),(R u121 Z2933 121)⟩,⟨Z474,Z1322,Z2170,Z3510⟩,⟨(R u70 Z677 70),(R u32 Z1482 32),Z2419,Z3780⟩,⟨Z913,Z1720,(R (R Z2722 u54 54) u61 61),Z3919⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4043,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨Z524,(R u32 Z1376 32),(R u44 (R u42 Z2227 42) 44),Z3570⟩,⟨(R u71 Z727 71),(R (R Z1533 u96 96) u126 126),(R u57 Z2499 57),Z3826⟩,⟨Z948,Z1778,(R Z2802 u114 114),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,Z1841,Z2835⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4078,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1220 57),(R u112 Z2051 112),Z3339⟩,⟨Z580,Z1405,Z2317,Z3644⟩,⟨(R u65 Z828 65),(R (R Z1585 u96 96) u127 127),Z2623,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3997,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,Z1889,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R u42 Z428 42),Z4128,(R u42 Z428 42),(R u42 Z428 42)⟩,(R Z1292 u58 58),(R Z2112 u106 106),Z3446⟩,⟨(R u6 Z644 6),(R Z1450 u61 61),Z2382,Z3727⟩,⟨Z882,(R u65 Z1681 65),Z2683,Z3902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4023,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R u70 Z1944 70),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩,⟨Z496,(R Z1345 u59 59),(R Z2196 u59 59),Z3519⟩,⟨(R u7 Z694 7),(R u62 Z1490 62),(R u128 (R u112 Z2469 112) 128),Z3786⟩,⟨Z925,(R (R Z1745 u106 106) u114 114),Z2738,Z3927⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4049,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u71 Z1997 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z532,(R u32 Z1381 32),(R u44 (R u42 Z2238 42) 44),Z3577⟩,⟨Z735,(R u63 (R u32 Z1538 32) 63),(R u121 Z2529 121),Z3830⟩,⟨(R Z973 u52 52),Z1786,Z2807,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1027 u5 5),(R Z1850 u108 108),Z2844⟩,⟨⟨(R u1 Z373 1),Z4085,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R u57 (R u42 Z2067 42) 57),Z3375⟩,⟨(R Z602 u5 5),Z1415,(R Z2326 u125 125),Z3663⟩,⟨(R Z840 u89 89),(R (R u32 Z1611 32) u64 64),Z2632,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R u128 Z2902 128)⟩,⟨⟨(R u42 Z437 42),Z4136,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1306,(R u42 Z2122 42),Z3472⟩,⟨Z656,Z1457,(R u63 Z2399 63),Z3752⟩,⟨(R Z896 u114 114),Z1687,Z2693,Z3906⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4029,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1122 7),(R u70 Z1951 70),(R u128 Z3091 128)⟩,⟨Z506,Z1354,Z2214,Z3550⟩,⟨(R u7 Z703 7),(R u62 (R u32 Z1494 32) 62),(R u128 (R u112 Z2477 112) 128),Z3801⟩,⟨Z931,Z1754,(R Z2748 u125 125),Z3931⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4057,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1168 32),(R u71 Z2003 71),(R u128 (R u112 Z3307 112) 128)⟩,⟨Z548,Z1385,Z2276,Z3596⟩,⟨(R Z761 u48 48),(R u63 (R u32 Z1543 32) 63),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3837⟩,⟨(R Z977 u52 52),Z1796,Z2812,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R Z1874 u5 5),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z403 65),Z4104,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1235 57),(R u57 Z2076 57),Z3384⟩,⟨Z618,(R Z1422 u96 96),(R u62 (R u42 Z2335 42) 62),Z3690⟩,⟨(R u50 Z854 50),(R u1 Z1644 1),(R Z2644 u123 123),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,(R Z1317 u89 89),(R u44 (R u42 Z2130 42) 44),Z3500⟩,⟨(R u70 Z668 70),(R (R Z1477 u89 89) u125 125),(R u112 Z2410 112),Z3763⟩,⟨Z902,(R u50 (R u42 Z1701 42) 50),(R Z2697 u114 114),Z3911⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4036,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R u7 Z1968 7),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨Z516,(R (R Z1372 u89 89) u123 123),(R (R Z2221 u108 108) u123 123),Z3563⟩,⟨(R u71 Z717 71),(R u62 Z1500 62),(R u57 (R u50 Z2490 50) 57),Z3820⟩,⟨Z939,Z1773,Z2782,Z3941⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4063,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1181 32),Z2017,Z3319⟩,⟨Z558,Z1389,(R Z2299 u61 61),Z3616⟩,⟨Z792,(R u63 Z1550 63),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3859⟩,⟨Z987,Z1800,(R u63 Z2817 63),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3970,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,Z1832,(R u63 Z2824 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4072,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1213 u96 96),Z2043,Z3333⟩,⟨(R Z577 u108 108),Z1395,Z2311,Z3625⟩,⟨(R u1 Z809 1),(R (R Z1582 u96 96) u127 127),(R (R Z2618 u52 52) u59 59),Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3992,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1881,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨Z421,Z4123,Z421,Z421⟩,Z1274,(R u121 Z2106 121),Z3417⟩,⟨(R Z628 u69 69),Z1429,(R u112 Z2357 112),Z3719⟩,⟨Z872,(R u65 Z1675 65),Z2680,Z3896⟩⟩,⟨⟨⟨Z190,Z4018,Z190,Z190⟩,(R u70 Z1100 70),(R u70 Z1938 70),(R u121 Z2942 121)⟩,⟨Z480,Z1333,(R u44 Z2175 44),Z3512⟩,⟨(R u70 Z679 70),(R u62 (R u32 Z1485 32) 62),Z2421,Z3782⟩,⟨Z916,(R Z1742 u114 114),(R (R Z2725 u54 54) u61 61),Z3920⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4044,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨Z525,Z1378,(R u44 Z2231 44),Z3572⟩,⟨(R u71 Z729 71),Z1534,(R u57 Z2503 57),Z3827⟩,⟨Z949,Z1780,(R (R Z2804 u114 114) u126 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,(R Z1846 u108 108),Z2836⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4080,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1223 57),(R u112 Z2054 112),Z3341⟩,⟨Z587,Z1409,Z2320,Z3645⟩,⟨(R u65 Z830 65),(R u32 Z1589 32),Z2624,Z3875⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u6 Z1060 6),Z1890,(R u128 Z2890 128)⟩,⟨⟨(R u42 Z431 42),Z4129,(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1293 u58 58),(R u44 (R u42 Z2118 42) 44),Z3456⟩,⟨(R u6 Z647 6),(R Z1451 u61 61),(R u63 Z2394 63),Z3733⟩,⟨Z892,(R u65 Z1682 65),Z2690,Z3903⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4026,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,(R u70 Z1947 70),Z3052⟩,⟨Z501,(R Z1347 u59 59),Z2207,Z3524⟩,⟨(R u7 Z695 7),(R u62 Z1491 62),(R u112 Z2470 112),Z3787⟩,⟨Z926,Z1746,Z2742,Z3928⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4051,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),(R u71 Z1999 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u44 Z534 44),(R u32 Z1382 32),(R u44 (R u42 Z2239 42) 44),Z3579⟩,⟨Z739,(R u32 Z1539 32),(R u121 Z2531 121),Z3832⟩,⟨(R Z974 u52 52),Z1789,(R u63 Z2808 63),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R Z1851 u108 108),Z2845⟩,⟨⟨(R u1 Z385 1),Z4086,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1231 57),(R u57 (R u42 Z2070 42) 57),Z3378⟩,⟨Z610,Z1416,(R Z2327 u125 125),Z3668⟩,⟨Z845,(R (R u32 Z1612 32) u64 64),Z2639,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R Z1901 u69 69),(R u128 Z2903 128)⟩,⟨⟨(R u42 Z440 42),Z4137,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1307,(R u42 Z2124 42),Z3488⟩,⟨(R u70 Z661 70),Z1462,(R u63 Z2401 63),Z3754⟩,⟨(R Z897 u114 114),Z1693,(R Z2694 u114 114),Z3907⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4032,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),Z1952,Z3093⟩,⟨Z507,Z1365,(R (R Z2217 u108 108) u123 123),Z3553⟩,⟨(R u7 Z704 7),(R u62 (R u32 Z1496 32) 62),(R u128 (R u112 Z2481 112) 128),Z3803⟩,⟨Z933,Z1760,(R Z2750 u125 125),Z3932⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4058,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1172 32),(R u71 Z2004 71),(R u128 (R (R (R Z3312 u96 96) u126 126) u127 127) 128)⟩,⟨Z554,(R u32 Z1386 32),Z2283,Z3613⟩,⟨(R u112 Z772 112),(R u63 (R u32 Z1544 32) 63),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3839⟩,⟨Z980,Z1797,Z2813,Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z3986,Z35,Z35⟩,Z1039,(R Z1875 u5 5),(R Z2857 u127 127)⟩,⟨⟨(R u65 Z405 65),Z4107,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1237,(R u57 Z2081 57),Z3385⟩,⟨Z619,(R Z1423 u96 96),(R u62 Z2337 62),Z3696⟩,⟨(R u50 Z858 50),(R u1 Z1647 1),(R Z2645 u123 123),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R u57 Z2928 57)⟩,⟨⟨(R Z469 u106 106),Z4158,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1318 u89 89),(R u44 (R u42 Z2132 42) 44),Z3501⟩,⟨(R u70 Z670 70),(R (R Z1479 u89 89) u125 125),(R u112 Z2412 112),Z3775⟩,⟨Z903,(R u50 Z1705 50),(R Z2699 u114 114),Z3912⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4038,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨Z519,(R Z1373 u123 123),(R Z2222 u123 123),Z3564⟩,⟨(R u71 Z720 71),Z1512,(R u57 (R u50 Z2493 50) 57),Z3823⟩,⟨Z942,Z1774,Z2783,Z3942⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,Z2023,Z3320⟩,⟨Z561,Z1390,(R Z2301 u61 61),Z3617⟩,⟨(R u1 Z795 1),(R u63 Z1552 63),Z2594,Z3860⟩,⟨Z990,(R u44 Z1804 44),Z2819,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z1835,Z2829⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4073,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1214 u96 96),(R u112 Z2048 112),Z3335⟩,⟨(R Z578 u108 108),Z1403,Z2313,Z3627⟩,⟨(R u65 Z821 65),(R (R Z1583 u96 96) u127 127),(R (R Z2619 u52 52) u59 59),Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3995,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1883,(R (R Z2883 u54 54) u64 64)⟩,⟨⟨Z422,Z4126,Z422,Z422⟩,Z1277,(R u121 Z2107 121),Z3425⟩,⟨(R u6 Z635 6),Z1433,(R u112 Z2359 112),Z3722⟩,⟨Z873,(R u65 Z1676 65),Z2681,Z3897⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4020,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),(R u70 Z1940 70),(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125)⟩,⟨Z484,Z1339,(R u44 Z2177 44),Z3515⟩,⟨Z686,Z1487,(R Z2434 u127 127),Z3783⟩,⟨Z919,(R (R Z1743 u106 106) u114 114),Z2729,Z3921⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4045,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R u63 Z3231 63)⟩,⟨Z526,Z1379,(R u44 Z2233 44),Z3574⟩,⟨(R u71 Z730 71),(R u32 Z1535 32),(R u121 Z2525 121),Z3828⟩,⟨Z951,Z1783,(R (R Z2805 u114 114) u126 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R Z1847 u108 108),Z2838⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4081,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1225 57),Z2060,Z3372⟩,⟨Z599,Z1410,(R Z2323 u125 125),Z3658⟩,⟨(R u65 Z834 65),(R (R u32 Z1609 32) u64 64),Z2626,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),Z1892,(R u128 Z2896 128)⟩,⟨⟨Z433,Z4134,Z433,Z433⟩,(R Z1294 u58 58),(R u44 (R u42 Z2119 42) 44),Z3458⟩,⟨(R u6 Z648 6),(R Z1452 u61 61),(R u63 Z2396 63),Z3735⟩,⟨(R Z894 u114 114),(R u65 Z1684 65),Z2691,Z3904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4027,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),(R u70 Z1949 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z503,(R Z1348 u59 59),Z2209,Z3525⟩,⟨(R u7 Z700 7),(R u32 Z1492 32),(R u128 (R u112 Z2471 112) 128),Z3789⟩,⟨Z928,Z1749,Z2745,Z3929⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4053,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,(R u71 Z2000 71),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u44 Z540 44),Z1383,(R u44 Z2243 44),Z3589⟩,⟨(R u32 Z745 32),(R u32 Z1540 32),(R u121 Z2532 121),Z3833⟩,⟨(R Z975 u52 52),Z1794,Z2810,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z1852,(R Z2853 u127 127)⟩,⟨⟨(R u65 Z396 65),Z4087,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1232 57),(R u57 (R u42 Z2072 42) 57),Z3380⟩,⟨Z613,Z1417,(R Z2328 u125 125),Z3670⟩,⟨(R u50 Z849 50),(R (R u32 Z1613 32) u64 64),(R Z2641 u123 123),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1905,Z2908⟩,⟨⟨Z442,Z4153,Z442,Z442⟩,Z1312,(R u42 Z2126 42),Z3491⟩,⟨(R u70 Z664 70),Z1468,(R Z2404 u48 48),Z3756⟩,⟨Z898,(R u50 Z1696 50),(R Z2695 u114 114),Z3908⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4033,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),Z1958,(R u128 Z3096 128)⟩,⟨Z510,(R (R Z1370 u89 89) u123 123),(R (R Z2219 u108 108) u123 123),Z3555⟩,⟨(R u7 Z706 7),(R u62 (R u32 Z1497 32) 62),(R u112 (R Z2483 u108 108) 112),Z3805⟩,⟨Z935,Z1763,(R Z2751 u125 125),Z3933⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4059,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1174 32),Z2005,Z3317⟩,⟨Z555,(R u32 Z1387 32),Z2287,Z3614⟩,⟨(R u112 Z778 112),(R u63 Z1547 63),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3854⟩,⟨Z981,Z1798,(R u63 Z2814 63),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3987,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,(R Z1876 u5 5),Z2859⟩,⟨⟨(R u65 Z409 65),Z4108,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1269,(R u57 Z2083 57),Z3386⟩,⟨Z622,(R Z1426 u96 96),(R u62 Z2339 62),Z3707⟩,⟨(R u50 Z860 50),Z1661,(R Z2646 u123 123),Z3884⟩⟩,⟨⟨⟨Z187,Z4015,Z187,Z187⟩,(R u70 Z1095 70),(R u6 Z1920 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z472 u106 106),Z4159,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1319 u89 89),(R u42 Z2135 42),Z3508⟩,⟨(R u70 Z673 70),(R (R Z1480 u89 89) u125 125),(R u112 Z2413 112),Z3776⟩,⟨Z905,(R u50 (R u42 Z1707 42) 50),Z2700,Z3915⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4039,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u7 Z1973 7),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z521,(R (R Z1374 u89 89) u123 123),(R u44 (R u42 Z2225 42) 44),Z3566⟩,⟨(R u71 Z723 71),Z1513,(R u57 (R u50 Z2496 50) 57),Z3824⟩,⟨Z945,Z1775,(R (R Z2800 u114 114) u126 126),Z3943⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4067,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,(R Z2033 u48 48),Z3321⟩,⟨Z570,(R u32 Z1392 32),Z2306,Z3619⟩,⟨(R u1 Z798 1),(R u63 Z1553 63),Z2607,Z3861⟩,⟨Z991,(R u44 Z1810 44),(R u63 Z2820 63),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1837,Z2833⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4074,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1215 u96 96),Z2049,Z3337⟩,⟨(R Z579 u108 108),Z1404,Z2315,Z3629⟩,⟨(R u65 Z824 65),(R (R Z1584 u96 96) u127 127),(R Z2620 u59 59),Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3996,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1886,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u42 Z425 42),Z4127,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1291 u58 58),(R u121 Z2109 121),Z3434⟩,⟨(R u6 Z638 6),Z1439,(R (R Z2380 u106 106) u126 126),Z3725⟩,⟨Z876,(R u65 Z1679 65),Z2682,Z3901⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4022,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R u70 Z1941 70),(R u121 Z2976 121)⟩,⟨Z493,(R Z1344 u59 59),Z2188,Z3517⟩,⟨(R u7 Z688 7),(R u62 Z1488 62),(R u128 (R u112 Z2464 112) 128),Z3784⟩,⟨Z921,(R (R Z1744 u106 106) u114 114),Z2736,Z3922⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4048,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),(R u71 Z1994 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z527,(R u32 Z1380 32),(R u44 (R u42 Z2237 42) 44),Z3575⟩,⟨(R u71 Z732 71),(R u32 Z1537 32),(R u121 Z2528 121),Z3829⟩,⟨Z952,Z1784,Z2806,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),(R Z1849 u108 108),Z2839⟩,⟨⟨(R u1 Z370 1),Z4084,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),Z2064,Z3373⟩,⟨(R Z601 u5 5),Z1411,(R Z2325 u125 125),Z3661⟩,⟨(R u65 Z837 65),(R (R u32 Z1610 32) u64 64),Z2630,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),Z1895,Z2898⟩,⟨⟨(R u42 Z434 42),Z4135,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1295 u58 58),(R u44 (R u42 Z2121 42) 44),Z3469⟩,⟨(R u6 Z653 6),(R Z1453 u61 61),(R u63 Z2398 63),Z3739⟩,⟨(R Z895 u114 114),(R u65 Z1685 65),Z2692,Z3905⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4028,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),(R u70 Z1950 70),(R u128 Z3089 128)⟩,⟨Z504,Z1353,Z2211,Z3547⟩,⟨(R u7 Z701 7),(R u32 Z1493 32),(R u128 (R u112 Z2475 112) 128),Z3791⟩,⟨Z929,Z1752,(R Z2747 u125 125),Z3930⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4054,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u71 Z2002 71),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u44 Z543 44),Z1384,(R (R u44 Z2248 44) u48 48),Z3591⟩,⟨(R u32 Z751 32),(R u63 (R u32 Z1541 32) 63),(R Z2537 u114 114),Z3835⟩,⟨(R Z976 u52 52),Z1795,(R u63 Z2811 63),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,Z1857,(R Z2854 u127 127)⟩,⟨⟨(R u65 Z399 65),Z4103,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),(R u57 (R u42 Z2074 42) 57),Z3382⟩,⟨Z616,Z1421,Z2329,Z3689⟩,⟨(R u50 Z852 50),Z1640,(R Z2642 u123 123),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R u6 Z1909 6),(R u57 Z2926 57)⟩,⟨⟨Z450,Z4154,Z450,Z450⟩,(R Z1316 u89 89),(R u44 (R u42 Z2128 42) 44),Z3495⟩,⟨(R u70 Z667 70),(R (R Z1476 u89 89) u125 125),(R u112 Z2409 112),Z3757⟩,⟨Z900,(R u50 Z1699 50),(R Z2696 u114 114),Z3910⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4034,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1129 7),(R u7 Z1967 7),(R (R Z3102 u108 108) u123 123)⟩,⟨Z513,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u108 108) u123 123),Z3557⟩,⟨(R u71 Z714 71),(R u62 Z1499 62),Z2488,Z3806⟩,⟨Z937,Z1768,(R Z2752 u125 125),Z3934⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4060,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1178 32),Z2011,Z3318⟩,⟨Z556,(R u32 Z1388 32),(R Z2297 u61 61),Z3615⟩,⟨(R Z786 u96 96),(R u63 Z1549 63),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3858⟩,⟨Z985,Z1799,(R u63 Z2815 63),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3988,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,Z1879,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4109,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1270,(R u121 Z2102 121),Z3388⟩,⟨Z625,(R Z1427 u96 96),(R u62 (R u42 Z2346 42) 62),Z3710⟩,⟨(R u50 Z863 50),(R u65 Z1670 65),Z2678,Z3885⟩⟩,⟨⟨⟨Z188,Z4016,Z188,Z188⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R u121 Z2932 121)⟩,⟨⟨(R Z473 u106 106),Z4162,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1320 u89 89),(R (R u42 Z2142 42) u58 58),Z3509⟩,⟨(R u70 Z676 70),Z1481,(R u112 Z2415 112),Z3778⟩,⟨Z907,(R u50 (R u42 Z1710 42) 50),(R (R Z2721 u54 54) u61 61),Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4042,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1146 71),(R u7 Z1974 7),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩,⟨Z522,Z1375,(R u44 (R u42 Z2226 42) 44),Z3568⟩,⟨(R u71 Z726 71),(R (R Z1531 u96 96) u126 126),(R u57 (R u50 Z2497 50) 57),Z3825⟩,⟨Z947,Z1777,(R (R Z2801 u114 114) u126 126),Z3944⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4068,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,(R u112 Z2039 112),Z3328⟩,⟨(R Z575 u108 108),(R u32 Z1393 32),Z2307,Z3620⟩,⟨(R u1 Z800 1),Z1571,(R (R Z2615 u52 52) u59 59),Z3862⟩,⟨Z993,(R Z1822 u52 52),(R u63 Z2821 63),Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
