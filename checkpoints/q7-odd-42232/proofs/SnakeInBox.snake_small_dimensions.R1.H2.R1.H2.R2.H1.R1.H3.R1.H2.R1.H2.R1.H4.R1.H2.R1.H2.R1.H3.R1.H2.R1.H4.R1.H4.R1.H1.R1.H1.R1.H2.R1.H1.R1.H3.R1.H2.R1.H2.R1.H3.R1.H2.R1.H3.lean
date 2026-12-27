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
private def s2474933 : Store4 := (node (node (node (node (node (lf 548883) (lf 16040583343) (lf 12765570287955625000986) (lf 3359083)) (node (lf 270353) (lf 1414164371881811994) (lf 130857454854342) (lf 17046683653)) (node (lf 981886983818403986) (lf 630853) (lf 9372026984762366017710) (lf 131951596797976)) (node (lf 96218610196643) (lf 1695823) (lf 3244315) (lf 136355146301546))) (node (node (lf 1122437) (lf 1532087) (lf 69825364451415) (lf 3473779)) (node (lf 1269907) (lf 499757) (lf 1080992019110232232) (lf 14362402902)) (node (lf 6375612447) (lf 118211393151171) (lf 24831082578) (lf 109963242962996)) (node (lf 10920724719606218145800) (lf 1712209) (lf 3457321) (lf 10920724719606218145800))) (node (node (lf 7379454313395251101828) (lf 1396149973036613654) (lf 122610245099679) (lf 3506557)) (node (lf 47832447049751) (lf 69823216705591) (lf 1957999) (lf 11275477032)) (node (lf 2214830105) (lf 128107132035209) (lf 17114587327) (lf 139650191573046)) (node (lf 129204227498147) (lf 6241804357) (lf 3391803) (lf 129204227498147))) (node (node (lf 918828892453732484) (lf 8120639541) (lf 7181492323) (lf 12482723845)) (node (lf 828746454143238280) (lf 1441185969646010400) (lf 110620845065368920025317422) (lf 15704662122)) (node (lf 3557138469) (lf 129207314768067) (lf 3482023) (lf 119861129461846)) (node (lf 3288719403) (lf 14430027926) (lf 3375445) (lf 3288719403)))) (node (node (node (lf 1335429) (lf 7583703087) (lf 999920078253801626) (lf 3211631)) (node (lf 1319057) (lf 12685107355) (lf 130857387475110) (lf 10201653272)) (node (lf 6241624093) (lf 112163408068740) (lf 1974385) (lf 100066832859176)) (node (lf 127005338443943) (lf 5302214727) (lf 3178789) (lf 139654620758136))) (node (node (lf 73735) (lf 1532051) (lf 69825364418591) (lf 3408249)) (node (lf 1946329107) (lf 103916399665325) (lf 1630363545429098538) (lf 15436144742)) (node (lf 6375858207) (lf 7896134315035445444742) (lf 3113052) (lf 128654940913716)) (node (lf 6789194545579406164104) (lf 132505178595529) (lf 3260715) (lf 6789194545579406164104))) (node (node (lf 368645) (lf 855785096552431766) (lf 140202699579551) (lf 3408255)) (node (lf 118208171548823) (lf 140200551866551) (lf 62129856929839) (lf 12215001142)) (node (lf 725166411895472272) (lf 1044949476249731208) (lf 2089201) (lf 126456320278586)) (node (lf 129205167022243) (lf 761877) (lf 3408193) (lf 129205167022243))) (node (node (lf 9961593105864873607174) (lf 8120639513) (lf 23891558468) (lf 14362001413)) (node (lf 32437673631771) (lf 5033730115) (lf 132507192090831) (lf 16644186232)) (node (lf 774711505958748292) (lf 5167996997) (lf 3195149) (lf 136353804124246)) (node (lf 4228243499) (lf 991319) (lf 3277151) (lf 4228243499)))) (node (node (node (lf 1597575) (lf 91882494582086001678942224) (lf 761947) (lf 3408241)) (node (lf 1812111379) (lf 855787295844155546) (lf 136904835915977) (lf 12080701492)) (node (lf 12684861595) (lf 56630687948871) (lf 1657386792661942320) (lf 119858042454056)) (node (lf 127005875364007) (lf 16040730831) (lf 3326245) (lf 127005875364007))) (node (node (lf 1122439) (lf 1387139475112755220) (lf 17114587355) (lf 3539321)) (node (lf 99516071190675) (lf 4228341815) (lf 129758144315562) (lf 16107233392)) (node (lf 12819095707) (lf 1646665) (lf 2089087) (lf 102266795671606)) (node (lf 8560118009301034107016) (lf 745555) (lf 3391797) (lf 8560118009301034107016))) (node (node (lf 1286289) (lf 31339772813337) (lf 1810641) (lf 1187973)) (node (lf 118209782210711) (lf 140200551833759) (lf 69826572574799) (lf 13422960712)) (node (lf 2886000675) (lf 58829979607107) (lf 3187075) (lf 139650460008506)) (node (lf 3288703013) (lf 1761367) (lf 3547567) (lf 3288703013))) (node (node (lf 1302663) (lf 136901614297257) (lf 23891312676) (lf 15435874309)) (node (lf 50031738707987) (lf 13624729795) (lf 140203773485287) (lf 98966247473176)) (node (lf 56627600613411) (lf 13758980293) (lf 3162383) (lf 131956025983066)) (node (lf 11879702695) (lf 991305) (lf 3375461) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 1499317) (lf 14832853197) (lf 3539313)) (node (lf 10134659219) (lf 33539064504349) (lf 132506789159081) (lf 12483354682)) (node (lf 14832607389) (lf 127007083520195) (lf 132507057856689) (lf 136350717116456)) (node (lf 26940786663461) (lf 14966972615) (lf 3326247) (lf 26940786663461))) (node (node (lf 1122313) (lf 1499191) (lf 14967038111) (lf 3391869)) (node (lf 30238650343447) (lf 4228309023) (lf 131957302051020) (lf 17046757502)) (node (lf 14966841503) (lf 128106595147973) (lf 210015244501054) (lf 126456051843126)) (node (lf 10994520702001000833058) (lf 6107586627) (lf 3408183) (lf 10994520702001000833058))) (node (node (lf 1417349) (lf 8120639543) (lf 843875) (lf 11275378728)) (node (lf 1253401) (lf 1144019321196232862) (lf 69826438324303) (lf 14630920282)) (node (lf 3020202019) (lf 120410282221763) (lf 3293443) (lf 128656283091016)) (node (lf 11879686309) (lf 12617996332616565440534) (lf 3342667) (lf 11879686309))) (node (node (lf 1695903) (lf 136901614280857) (lf 1612349146651181094) (lf 16107044869)) (node (lf 120407194820755) (lf 5167947843) (lf 140203773485231) (lf 117657945423896)) (node (lf 56628540137507) (lf 14832738501) (lf 3293455) (lf 131956831289446)) (node (lf 12819226795) (lf 1794139) (lf 3359079) (lf 12819226795))))) (node (node (node (node (lf 548899) (lf 8781505959783715651750) (lf 12765561280206010400794) (lf 3391851)) (node (lf 401425) (lf 11584834534455803985946) (lf 130857454854310) (lf 17046741118)) (node (lf 2214830107) (lf 112713432342723) (lf 8855513644349823500462) (lf 136349643374616)) (node (lf 100616656707747) (lf 5436465227) (lf 3277083) (lf 139653681234026))) (node (node (lf 1220741) (lf 1499299) (lf 69825364451407) (lf 3539315)) (node (lf 1220629) (lf 499741) (lf 1117020816129196200) (lf 14630469639)) (node (lf 4228112411) (lf 127007486173379) (lf 25233924152) (lf 117659824472116)) (node (lf 10920724719606218129416) (lf 62127843418185) (lf 3162411) (lf 10920724719606218129416))) (node (node (lf 237585) (lf 12416639127) (lf 140202699612367) (lf 3539325)) (node (lf 87421443301523) (lf 69823216705583) (lf 62129856929895) (lf 12080021521)) (node (lf 10625473221738958618640) (lf 936859236700815496) (lf 140203773386943) (lf 109963645616186)) (node (lf 129205167038635) (lf 6241804309) (lf 3522875) (lf 129205167038635))) (node (node (lf 253969) (lf 66524279119913) (lf 6913024035) (lf 12483338298)) (node (lf 828750302635278472) (lf 1441185969645944864) (lf 110621361574202983892762670) (lf 16107044881)) (node (lf 88253503491431971867082756) (lf 1053955576194228418) (lf 3547567) (lf 126458199326806)) (node (lf 3288719399) (lf 122060220711062) (lf 3424597) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 120960977551514) (lf 3285391)) (node (lf 1450129) (lf 103916399583387) (lf 136905372803303) (lf 11274616839)) (node (lf 85837127663781805736280084) (lf 112163609419908) (lf 202317723713616) (lf 102265856147496)) (node (lf 127005875314855) (lf 6375989323) (lf 3195173) (lf 127005875314855))) (node (node (lf 188423) (lf 1482805) (lf 12913148743045081579550) (lf 3424633)) (node (lf 3556941843) (lf 103916399665309) (lf 1630361895557480490) (lf 15704342535)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 3113020) (lf 131953475846196)) (node (lf 8560118009301034123428) (lf 16174948553) (lf 3309867) (lf 8560118009301034123428))) (node (node (lf 368669) (lf 1515577) (lf 1827037) (lf 3441023)) (node (lf 118209782161559) (lf 140200551866543) (lf 69826572574823) (lf 12482723857)) (node (lf 2617548835) (lf 1663051) (lf 2040049) (lf 128655343566906)) (node (lf 837765199746654370) (lf 565269) (lf 3440961) (lf 837765199746654370))) (node (node (lf 1302673) (lf 66524279021593) (lf 23891558436) (lf 14362386518)) (node (lf 32437539397651) (lf 5570601027) (lf 132507192090799) (lf 17046683665)) (node (lf 810740302977712260) (lf 5436448837) (lf 3244301) (lf 139652339056726)) (node (lf 4228243495) (lf 712729) (lf 3318163) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 6241869853) (lf 3441009)) (node (lf 1812127763) (lf 1548349) (lf 136904835915945) (lf 12214255623)) (node (lf 14832345243) (lf 98530627489893313900199942) (lf 202317723467824) (lf 126455112319016)) (node (lf 6715398561535624495238) (lf 13893198023) (lf 3162407) (lf 6715398561535624495238))) (node (node (lf 1237127) (lf 1387141674136010772) (lf 14967070879) (lf 3187075)) (node (lf 99516339658901) (lf 4228341791) (lf 130857655943338) (lf 16643981319)) (node (lf 14966579355) (lf 44535120453701) (lf 69826438225983) (lf 109963377180726)) (node (lf 1400875) (lf 680003) (lf 3424565) (lf 1400875))) (node (node (lf 1417361) (lf 66524279136309) (lf 1810593) (lf 10200743941)) (node (lf 6715326495144419672198) (lf 860289795624386718) (lf 69826572574767) (lf 14362001425)) (node (lf 1400995) (lf 12175256455500821782594) (lf 3195139) (lf 117661166649416)) (node (lf 4094009381) (lf 6376054855) (lf 3211591) (lf 4094009381))) (node (node (lf 1433735) (lf 136901614297241) (lf 1892455) (lf 15436128358)) (node (lf 10404224882845128286226) (lf 111063963566275) (lf 131407411994831) (lf 100065759117336)) (node (lf 30239724216359) (lf 14832738507) (lf 3211535) (lf 136354072559706)) (node (lf 12819243183) (lf 598041) (lf 3391845) (lf 12819243183)))) (node (node (node (lf 172037) (lf 1532085) (lf 14832853149) (lf 3359091)) (node (lf 10403094675) (lf 4094124085) (lf 136904835670185) (lf 13422362631)) (node (lf 1302559) (lf 118211393167559) (lf 16175145137) (lf 139649252048936)) (node (lf 10920724719606218145828) (lf 16040714439) (lf 3375401) (lf 10920724719606218145828))) (node (node (lf 110512261243017) (lf 1396149973103861798) (lf 17114587343) (lf 3416479)) (node (lf 47832447000599) (lf 8523341879) (lf 131957302050988) (lf 10200743953)) (node (lf 8191210140627843104918) (lf 128107132035271) (lf 1720444884026638398) (lf 128655075131446)) (node (lf 10994736874783114616866) (lf 6107586579) (lf 3424567) (lf 10994736874783114616866))) (node (node (lf 1417373) (lf 66524279136297) (lf 876643) (lf 12080021509)) (node (lf 2214797333) (lf 1144019320927797406) (lf 69826438324271) (lf 15435874321)) (node (lf 3557072931) (lf 129207314784459) (lf 3350935) (lf 131954818023496)) (node (lf 15906349229) (lf 122609976533143) (lf 3178833) (lf 15906349229))) (node (node (lf 1695919) (lf 136901614182553) (lf 1612345298024710182) (lf 16107217008)) (node (lf 120409073901723) (lf 565315) (lf 140203773452495) (lf 119856968712216)) (node (lf 56628540203047) (lf 15906480325) (lf 3326223) (lf 136354877866086)) (node (lf 16040452267) (lf 51133398278171) (lf 3408231) (lf 16040452267))))) (node (node (node (node (lf 9518817198302440767492) (lf 1450033) (lf 122060556427466) (lf 3441003)) (node (lf 663569) (lf 1414163272302936090) (lf 127558852591782) (lf 1187975)) (node (lf 4093911069) (lf 918844288368394372) (lf 9372026984762365821102) (lf 139648178307096)) (node (lf 127004935774371) (lf 6376005711) (lf 3490077) (lf 136355548954736))) (node (node (lf 1351813) (lf 1499283) (lf 69825364451359) (lf 3252619)) (node (lf 15944596496403) (lf 4094074925) (lf 1925227) (lf 14630838362)) (node (lf 6375596059) (lf 127008023044291) (lf 16712016057) (lf 119858847760436)) (node (lf 101716168335497) (lf 12396576851988690042896) (lf 3195179) (lf 101716168335497))) (node (node (lf 368657) (lf 12819292311) (lf 140202699612319) (lf 3359103)) (node (lf 118207768879251) (lf 69823216672815) (lf 69826572574827) (lf 12080783412)) (node (lf 10805829785) (lf 1044945627757707400) (lf 140203706269886) (lf 117660227125306)) (node (lf 129204361715875) (lf 5570600981) (lf 3350935) (lf 129204361715875))) (node (node (lf 385041) (lf 3825541145) (lf 7181459523) (lf 13422362629)) (node (lf 828750302635262088) (lf 1441185969377509408) (lf 132507192090855) (lf 16107315312)) (node (lf 99517145063587) (lf 1679437) (lf 3383707) (lf 128657222615126)) (node (lf 4228259887) (lf 122060220711062) (lf 3359063) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 7583703085) (lf 122060489179290) (lf 3342703)) (node (lf 1712273) (lf 12819325083) (lf 132506789404873) (lf 11275395112)) (node (lf 10805813403) (lf 1630279) (lf 202317723713584) (lf 109962437656616)) (node (lf 127005338427555) (lf 6375989319) (lf 3227941) (lf 127005338427555))) (node (node (lf 319495) (lf 1387141674337476644) (lf 14967070935) (lf 3449251)) (node (lf 3556974613) (lf 103916332482716) (lf 130857723322570) (lf 15704580202)) (node (lf 12819112095) (lf 8486466157489772093574) (lf 25502122044) (lf 136351522422836)) (node (lf 8560118005452542083208) (lf 8855378520966094717072) (lf 3309873) (lf 8560118005452542083208))) (node (node (lf 630829) (lf 3825655861) (lf 1827025) (lf 3473791)) (node (lf 118208171532435) (lf 140200551866527) (lf 62129856897103) (lf 12483436602)) (node (lf 2885984291) (lf 50033081294923) (lf 17047683312) (lf 131953878499386)) (node (lf 3288703019) (lf 6241689621) (lf 3473729) (lf 3288703019))) (node (node (lf 1433745) (lf 136901614297269) (lf 195719646969892) (lf 14630469637)) (node (lf 50029725442067) (lf 13356277955) (lf 132507192058063) (lf 17046839422)) (node (lf 810742502000967812) (lf 6241787981) (lf 3293453) (lf 126458467762266)) (node (lf 7449468967) (lf 8120885321) (lf 3342687) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 132503030833321) (lf 761933) (lf 3457393)) (node (lf 5570256915) (lf 4094124085) (lf 128108608430249) (lf 12214919222)) (node (lf 10805813397) (lf 113812943986883) (lf 16175194345) (lf 128654135607336)) (node (lf 8486285992611741450374) (lf 14966972619) (lf 3211559) (lf 8486285992611741450374))) (node (node (lf 1368199) (lf 11363464596172608667668) (lf 14967038159) (lf 3219847)) (node (lf 810733704834072708) (lf 8523341883) (lf 132507057873101) (lf 16644104312)) (node (lf 12819095703) (lf 5436416071) (lf 210015244632158) (lf 117659958689846)) (node (lf 58827831894059) (lf 679955) (lf 3473717) (lf 58827831894059))) (node (node (lf 1679505) (lf 3825655849) (lf 1712289) (lf 10201636888)) (node (lf 7896026202252887867526) (lf 1144019321196298414) (lf 69826438324327) (lf 14362484822)) (node (lf 1351717) (lf 12175328513094859710530) (lf 3219847) (lf 119860189937736)) (node (lf 12684992683) (lf 6376054807) (lf 3162443) (lf 12684992683))) (node (node (lf 1695879) (lf 101716973658265) (lf 61029808365607) (lf 15704342533)) (node (lf 10404368998033204142098) (lf 1613893) (lf 131407411994799) (lf 102264782405656)) (node (lf 56628003282983) (lf 15906480331) (lf 3244303) (lf 139652607492186)) (node (lf 16040468655) (lf 991257) (lf 3424613) (lf 16040468655)))) (node (node (node (lf 303109) (lf 1482915) (lf 121510666272924) (lf 3391859)) (node (lf 10403111059) (lf 4094124077) (lf 1117024664621465800) (lf 13422878792)) (node (lf 2214846491) (lf 127007486189767) (lf 8892402629997261095088) (lf 100067638165556)) (node (lf 10920688686960707141640) (lf 16040845519) (lf 3408169) (lf 10920688686960707141640))) (node (node (lf 6198790635083801870468) (lf 1396149973103861782) (lf 17114587295) (lf 3441021)) (node (lf 30238650327059) (lf 8523341871) (lf 130307833036972) (lf 10201735192)) (node (lf 1318945) (lf 128106595147913) (lf 17114718431) (lf 131953610063926)) (node (lf 102816082665643) (lf 761939) (lf 3473719) (lf 102816082665643))) (node (node (lf 1679517) (lf 3825639465) (lf 811075) (lf 12080685108)) (node (lf 720660063086346376) (lf 4228358193) (lf 69826438291535) (lf 15436226662)) (node (lf 3020234789) (lf 120410416439491) (lf 3416479) (lf 136352864600136)) (node (lf 8707709976289488486564) (lf 14899929286) (lf 3211601) (lf 8707709976289488486564))) (node (node (lf 927837191354318982) (lf 1531963) (lf 131407277777095) (lf 16643981317)) (node (lf 120409073868947) (lf 5167980613) (lf 140203773452463) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 15906611405) (lf 3391763) (lf 139653412798566)) (node (lf 12819226791) (lf 52232909905947) (lf 3424615) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 3288719401) (lf 122060556427418) (lf 3457387)) (node (lf 1187977) (lf 1414164371814563866) (lf 1071984270166769830) (lf 10200743943)) (node (lf 6241394717) (lf 109964384813188) (lf 9372026984762097385646) (lf 98967321215016)) (node (lf 100617059377319) (lf 7449747535) (lf 3277089) (lf 139654083887216))) (node (node (lf 1613957) (lf 1532067) (lf 69825364418639) (lf 3375481)) (node (lf 1677893651) (lf 4094074909) (lf 1630363545429098570) (lf 15435874311)) (node (lf 6375596055) (lf 127008023109831) (lf 16712007864) (lf 126455917625396)) (node (lf 128104447402121) (lf 14027448521) (lf 3244331) (lf 128104447402121))) (node (node (lf 630801) (lf 105015642742935) (lf 140202699579599) (lf 3383707)) (node (lf 100615985504407) (lf 69823216672799) (lf 62129856929871) (lf 12214255633)) (node (lf 10805813401) (lf 1044949476249747592) (lf 2089209) (lf 119859250413626)) (node (lf 129205167055019) (lf 761925) (lf 3375425) (lf 129205167055019))) (node (node (lf 647185) (lf 8120639529) (lf 7181459491) (lf 13422862408)) (node (lf 1269787) (lf 1441184869865881632) (lf 140203907735787) (lf 16643981329)) (node (lf 99517413531813) (lf 5436448843) (lf 3178765) (lf 131955757547606)) (node (lf 7449485359) (lf 712777) (lf 3359067) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 7583703081) (lf 1810525) (lf 3375473)) (node (lf 1543675923) (lf 12550758555) (lf 132506789404841) (lf 12080021511)) (node (lf 10537361557) (lf 56630687899719) (lf 1657386792661942320) (lf 117659019165736)) (node (lf 127005875298467) (lf 7449862223) (lf 3309861) (lf 127005875298467))) (node (node (lf 581639) (lf 1387141674337476628) (lf 14967070927) (lf 3473785)) (node (lf 3557007381) (lf 1564735) (lf 130857723322538) (lf 16107044871)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 25502122044) (lf 139650057355316)) (node (lf 8560118009301034123400) (lf 712787) (lf 3375413) (lf 8560118009301034123400))) (node (node (lf 9887797121271134814212) (lf 31339772813353) (lf 1826977) (lf 3539327)) (node (lf 118209782145171) (lf 140200551833775) (lf 62129856897071) (lf 13422362641)) (node (lf 6644080675) (lf 58829979639883) (lf 3162371) (lf 136351925076026)) (node (lf 3020251173) (lf 1531274456344330260) (lf 3522881) (lf 3020251173))) (node (node (lf 1695889) (lf 101717107875993) (lf 195719646969892) (lf 14630821978)) (node (lf 50031738740763) (lf 13624713411) (lf 132507192058031) (lf 92369177608216)) (node (lf 1368103) (lf 6241755205) (lf 3326221) (lf 128657491050586)) (node (lf 7449600047) (lf 5839069209) (lf 3514795) (lf 7449600047)))) (node (node (node (lf 1597603) (lf 1080961229026328720) (lf 761885) (lf 3482023)) (node (lf 10109185061857406386195) (lf 499771) (lf 136905372803273) (lf 12482723847)) (node (lf 12684894365) (lf 118210990497987) (lf 16175177961) (lf 131952670539816)) (node (lf 1384489) (lf 16040714443) (lf 3227943) (lf 1384489))) (node (node (lf 1630343) (lf 846777897163456660) (lf 17114587351) (lf 3375485)) (node (lf 1237015) (lf 4228309039) (lf 132507057873069) (lf 17046683655)) (node (lf 14966579351) (lf 5436416069) (lf 210015244632126) (lf 119858981978166)) (node (lf 58827831861283) (lf 6107619411) (lf 3359031) (lf 58827831861283))) (node (node (lf 1286277) (lf 3825655833) (lf 122060556337312) (lf 11274616837)) (node (lf 7896026205551422750854) (lf 1144019321196298398) (lf 61030076833871) (lf 14630469649)) (node (lf 2751766563) (lf 120410416455883) (lf 3227907) (lf 126457259802696)) (node (lf 15906218155) (lf 52232641372183) (lf 3195211) (lf 15906218155))) (node (node (lf 1433759) (lf 136901614280873) (lf 1612349146651181126) (lf 15704563818)) (node (lf 120409073885339) (lf 4899512387) (lf 140203773485263) (lf 109961363914776)) (node (lf 56628540153895) (lf 14027432133) (lf 3260687) (lf 128658296356966)) (node (lf 11745452199) (lf 8120770585) (lf 3457381) (lf 11745452199)))) (node (node (node (lf 565253) (lf 1482899) (lf 1826911) (lf 3424627)) (node (lf 1237139) (lf 499765) (lf 1117024664621465768) (lf 14362001415)) (node (lf 4228128799) (lf 127008023060679) (lf 811091) (lf 102266661453876)) (node (lf 10920724715757726105608) (lf 8781650092566125297862) (lf 3424553) (lf 10920724715757726105608))) (node (node (lf 7379382255801213173892) (lf 11437260579666835849238) (lf 140202699612375) (lf 3473789)) (node (lf 47832446984211) (lf 8523341855) (lf 131957301805228) (lf 11274616849)) (node (lf 2214846489) (lf 128106595131529) (lf 17114718399) (lf 136351656640566)) (node (lf 102815948431523) (lf 679957) (lf 3359035) (lf 102815948431523))) (node (node (lf 1679533) (lf 3825639449) (lf 811043) (lf 12214902838)) (node (lf 828750302635278484) (lf 1441185969646010416) (lf 69826438291503) (lf 15704342545)) (node (lf 3557105701) (lf 129207314800843) (lf 3449251) (lf 139651399532616)) (node (lf 1433647) (lf 14899929238) (lf 3342673) (lf 1433647))) (node (node (lf 139273) (lf 1414164371881812010) (lf 128108608413863) (lf 16644087928)) (node (lf 837756402579759250) (lf 598085) (lf 9372026984762366017742) (lf 128653061865496)) (node (lf 88859811084653856798556166) (lf 8707854109071898132676) (lf 3522835) (lf 131957099724906)) (node (lf 16040452263) (lf 12765570287955625001034) (lf 3457383) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2e12c82610e39 0x6b23c6c2670e11 0x62c242478f8076 0x1e4e06583e08f23) (w 0x18f23cac2ef0959 0x1e6629487978abe 0x15ca3cdc57300d1 0x1403485530c6a)) (q (w 0xbca3cec17902f6 0xc7c1ee479f86ba 0x1e8e14f852a8f43 0x10123d2c2c10a6d) (w 0x1ea61af87a78886 0x159a3d5c6470b6d 0x1eb6027854f0c66 0x153c00247af800a))) (q (q (w 0x1ec626184788a9f 0x15a602785550ad1 0xdd403045738ae6 0x76e25784b303b6) (w 0xdd611382290031 0x1eb600281610f59 0x155405585530009 0x15742d8822e8f67)) (q (w 0x1ede05d823c8f6b 0x11a42fbc5610bed 0x1eee07e84068f73 0x1e722ffc6170bfd) (w 0x18a205fc0c1017e 0x101a3cec5f30c76 0x80403e47bd8512 0x18dc32386008f7f)))) (q (q (q (w 0x1f0622d84a68c03 0x12ca3e1c45b0951 0xe6c3df41c98392 0x154c22e80048f7f) (w 0xec429045558aaa 0x1f1e22c846a8f8b 0x17e23e4c2ff08d9 0x11ec2d787cb8c8e)) (q (w 0x93c0bb82310f9b 0x1f4614d822c8f9f 0x16a62c1860b0b51 0x192a3e9c31f0909) (w 0x15942df47d58c5a 0x165e31285968b7f 0x17cc3ebc45908d9 0xf923ecc6290aba))) (q (q (w 0x18b430947db887e 0x1f2c31347dd8c56 0x1f8632386448fbf 0x149a3f1c5f70b69) (w 0x130424147e584ee 0x1fa620f83de8fcf 0x18a43f5c63b0c71 0x15862b085a08fdb)) (q (w 0x14da2d0c2970a59 0x1f923f7c539071e 0x18ac29147f18936 0x189c29147f38abe) (w 0x19143fbc5650feb 0x18aa3fdc5390ff3 0x191c2e3455f8abe 0xc7c1f147fd8b6e))))) (q (q (q (q (w 0x200626585368fff 0x17ca3eac7d50a6d 0x10b41ef48038c76 0x201e3fc8534900b) (w 0x14d22d8c63b0b61 0x7f403e4809870e 0x202e18f848083fb 0x11e2406c18b0905)) (q (w 0x11ea407c4590996 0x116423b481188b2 0x1e5c2d948138996 0x7c00e87d6902b) (w 0x205e40a852c8faf 0x167a40cc7e10be1 0x137429a459f8c5a 0x15942fc88109037))) (q (q (w 0x156c2bd47f58fea 0x15ee2f6855b80d2 0x14aa2f6c3851011 0xc3c23b4809852e) (w 0x1f2c2f8481188c2 0x207e13c8526903b 0x14e22f2c6470bc9 0x18f43d148218576)) (q (w 0x20963f086369047 0x113c07148278a52 0x6060c081ac889f 0x1202414c4c10a69) (w 0xde4184482b863a 0x13bc0c68482905b 0x20be0c581ae831b 0xc2204fc09f01a5)))) (q (q (q (w 0x1752418c2ef06e2 0x1e642fa45d58c66 0x8ba41ac4691067 0xa7c2964837815a) (w 0x153e2a8854e9073 0x18aa2a8c2ff08d1 0x159c027462b8f32 0x15ce2b980688acf)) (q (w 0x11a22a9c6350aa5 0x1f542dd479988b6 0xc04234483b8476 0x20fe0bb847a907b) (w 0x2ec420c2b10479 0x211617e84689087 0x17d2423c4d508f1 0x66428647978f2e))) (q (q (w 0x212e3cb852a9093 0x173a426c4d508ed 0xd8c20645638ac6 0x213e22d846a8b9f) (w 0x18a42ae85f308d5 0x21460c784848abb 0x14d2429c18f0911 0x130428e4855898a)) (q (w 0x2166107850c90af 0x216e31785f70aa1 0x1b4242ec3eb0d79 0xc341a1485f87ce) (w 0x218e10781a090c3 0x1af2432c15f0469 0x21c125826901c6 0x186c29048678112)))))) (q (q (q (q (q (w 0x5e423c461b8aca 0xfd435e486988b2 0x8b43f187c890d7 0x18b42fe486d82be) (w 0x1b42438c64b10df 0x18b42dd487387e6 0x208411d864b0b77 0x12441a348758576)) (q (w 0x21de0468087063e 0x21e636682210d91 0x11da43dc15f0f8d 0x8b243ec4c308c2) (w 0x9cc071487f82be 0x220604480870196 0x14b43f9c7f30c79 0x221631585229107))) (q (q (w 0x221e29488250a69 0x14a2444c8250a59 0x183a2b2c5650c6e 0x1916322888b8c8e) (w 0x17e241fc459107d 0x98429145658aca 0x205e40b822c911b 0x11a2300c6010951)) (q (w 0x3f42e7488f85ea 0x15d403445cf802a 0x224615a85368aeb 0x18521bac3750395) (w 0xc941ee46158c2e 0xaec15a88789127 0x22560c2848290f3 0x107244bc6150b99)))) (q (q (q (w 0x221220ec05100aa 0x2266364840f04b2 0x22641ef80cb10d5 0x11642a848998896) (w 0x18a431d85f31137 0x28605080fe8be7 0x227635e80cb0d91 0x12bc1b0815306e9)) (q (w 0x16ec11e4153895a 0x1fdc2db43758c7a 0x226436a45b7847e 0x15962b288128fef) (w 0x18f431685b3045d 0x2b412f88139072 0x8643624899853e 0x103c44086bd1132))) (q (q (w 0x220636a87f70dd2 0x226641c824d06e9 0x131437084bf02a5 0x194434280550982) (w 0x14e372806d00a6 0x14c0a9c8270a6d 0x152c2a386ed0576 0x107444086c9081e)) (q (w 0x17d2029c7f70dd2 0x124442f441d8c5a 0x18b42f1468580a6 0x1b861f380528bc7) (w 0xd1c1a483190611 0x194402a86e10da2 0x156342808d010e 0x14c207830f0ac9))))) (q (q (q (q (w 0x15436e86ed0dca 0xbd42fa84688ca3 0xc3431e83430c5a 0x1b4422c85650a52) (w 0x152c37686e50ca2 0x234043840f0a8e 0x144a02ac0550dba 0x207423445f5841e)) (q (w 0xbbc1b1465188ee 0x1b463f1822c8d0b 0x15c2370c7b90c41 0x116c3bb45718c66) (w 0x1b4443d47b988b2 0x1b843e246d182be 0x7f23e2c2ff0dc3 0x4d41ef41fd806a))) (q (q (w 0x187630e85208fc7 0x9543fbc2b10475 0x220614b874a903b 0x227e10782b505bd) (w 0xb522fec7d50bf9 0xa0216ac2d700ee 0x17c25d42d78582 0x1fac30844b98972)) (q (w 0x11e225dc50d0a56 0x12d425647d588b2 0x17e644585f89143 0xf72445c43f0a89) (w 0x18e429548a3862e 0x209429546398c76 0x229e01d8348914b 0x18a22a9c5530009)))) (q (q (q (w 0x17ac2b648a98c72 0x7b411d456d809e 0x15c403441ed83de 0x12d425b80608ae3) (w 0x180e31d8602896b 0x8b42d9c62d0b65 0x22b601d80e49157 0xe7a303c6170c0d)) (q (w 0x13cc256461786be 0xccc28548af86be 0x191632285368667 0x20c2458c3270911) (w 0xdc43424831804e 0x5ae012816a8d0b 0x5b20b4c02502d1 0x9c185416d804a))) (q (q (w 0xc1601383048617 0x652184c0270611 0x22c10b4195806a 0x35e01980d68117) (w 0x3520c9c0350325 0xcc06940d58066 0x85e01b87be81a7 0xf201fc031007d)) (q (w 0x2240a4403d8062 0x2d601180b48293 0x1021d6c08d0759 0x9c18340418062) (w 0xcae01b832a860f 0xca2196c0370659 0xdc1974329806e 0x27e019809e865f))))))) (q (q (q (q (q (q (w 0xe923dfc0271059 0xbc18943a5810a 0x5f6016817c8627 0x58a0bfc02d02fd) (w 0x2040a14163803a 0x84604182108287 0x2fa408c4c31021 0x116432840bf8056)) (q (w 0x155e2ab80048ca3 0x13a002c5590009 0x15bc02745598ad6 0x15ae2bb8068809f) (w 0x25a034c57900d1 0x15f404b456f8afe 0x42e2c2810a812f 0x14822bbc6210a41))) (q (q (w 0x188c29045798c3e 0x42e2f7810a8a43 0x15ba2bec5d10b85 0x191c2f3456f8ba2) (w 0x161631d85c08aff 0x187204bc63b012d 0x18b42bc45c18c76 0x164e31985928af3)) (q (w 0x162a2d1c6330b45 0x18d42d2458b8c6a 0x170e31a85d68b4b 0x155a2c6c6250b19) (w 0x182c2b545578c4a 0x162f580048ad7 0x1662034c5eb00d1 0x17142c845998b8a)))) (q (q (q (w 0x13e2e2804e8b23 0x62019c0330031 0xc400c407580ea 0xd601a80188063) (w 0x6201bc0370031 0x1cc00c407180e2 0x1716352801880e7 0x622e8c6990031)) (q (w 0x1aa400c45d78d1a 0x17ae34480188bcf 0x622f7c6910031 0x1ab400c460b8d3a) (w 0x187e35c80188c3b 0x62310c6b50031 0x1a8400c46238d2a 0x6635880188c4b))) (q (q (w 0x1f2006c00d00f9 0x4403e400f801e 0xfe010803e8023 0x10201ec0210079) (w 0x8401840418042 0x1f633785c48063 0x175a2e2c6630ba1 0x19cc2f345d18cb2)) (q (w 0x179e32a85ea8baf 0x182a2f5c65d0bdd 0x19dc30e45ef8cce 0x1876341861e8c17) (w 0x188a30fc67f0c41 0x19ac31246218cbe 0x6633d80188c47 0xb7a312c15d0f8d))))) (q (q (q (q (w 0x9540bb823b0ffa 0x75c259462d8562 0xd8417941d7895a 0xac412a82de8c67) (w 0x18ee24885268c6b 0x1c72323c15f0fa1 0x12fa337c6f104e6 0x122233bc4ad03ae)) (q (w 0x8da33dc037006a 0x3fa012c0250046 0x2054295467f80ba 0x191e323871c8d13) (w 0x1a3613282550de5 0x1a3438482570ddd 0x10604380408d23 0x1a5628a85170959))) (q (q (w 0x1cc234cc2c10a71 0x1ee4234469d9042 0x1a963cc87828d43 0x129a354c13301fd) (w 0xad429c46ad8986 0x211a34ec69d0d63 0x17d437746b588c2 0x1a6437946b98e02)) (q (w 0xcc1f047d18dea 0x123424047fd806e 0x12cc0eb81ca902b 0x12b20e5c07b072a) (w 0x1124008482d896a 0x94c3844847888e 0x98c38e48b38e0e 0x22ce29188b304b6)))) (q (q (q (w 0x22d613382610e0d 0x65245bc5c10c91 0x83c31648b98446 0x34007807c8c5b) (w 0x148a36cc6d90022 0xb0411e48bb84c6 0x22fe2b1864e917b 0x1ad2460c5d50acd)) (q (w 0x83c16f48c382ee 0x231e26a8806918b 0x15ca464c0cb07bd 0x148a465c6db0d4e) (w 0x99c3fd48cd916a 0xeec2ab48cf856a 0xecc1da854e91a3 0x147c1e2846c91a7))) (q (q (w 0x139424043c58462 0xe561ca868491ab 0xd246bc15f08e1 0x15e246cc011001a) (w 0x70425748db875e 0xecc23285788383 0x237622d876488cb 0x16a607a85a90375)) (q (w 0x101a46fc2ff08e1 0x116c3c048e181ce 0x1fc04181a291c7 0x239618f83e08347) (w 0x1daa473c2b10e81 0x2dc3f448e9875e 0x16e4324823d0a72 0xecc1da85528fd3)))))) (q (q (q (q (q (w 0x155622f855491d7 0x1caa476c48d1015 0x1c9a477c729098a 0x8ca478c72b0996) (w 0x13543bd48f3815e 0x23de007861e91eb 0x14e247cc00f0ba1 0x3c2f548fb904a)) (q (w 0x23f6362800d0022 0x67a47fc29d0a55 0x67e014802d02be 0x102a2c3c56b0b0d) (w 0xc12480c4050266 0x14aa481c2ed0672 0xa6c45249058536 0x24264528538920f))) (q (q (w 0xc120a1c5870285 0x11e22c3c2ef06e2 0x1f1a231c46302e2 0x149a424c80f1092) (w 0x22fc29c490b8916 0xa6614c88f2921b 0x177e1d2804f0bbd 0x14da479c4610b81)) (q (w 0xfc43ad490f898a 0x68e0af81a29223 0x14da489c2ff0f31 0x1442161c2c309a6) (w 0x15da288c0850106 0x116c2bc49158bee 0x1e6440c8854922f 0x10e421a88d89233)))) (q (q (q (w 0x24760af884e9237 0x49c2bdc57b0855 0x20de12f8836923f 0xffa2bec57d0c85) (w 0x1eca490c6370afe 0x1da2232c46508ce 0x20c2894467884e 0x17741d247b3810a)) (q (w 0x248e2b485ed05fe 0x8ca492c29b0c71 0x10742d984710796 0xa6c0af852b0c7a) (w 0x24a61f4870e924f 0x24ae0a681cf0375 0x3d41d885550af1 0x24ac11982990156))) (q (q (w 0x1a43cd85830b56 0x9fc14081250ad6 0x18f431b85b30b7e 0x14dc3f784c5120a) (w 0xa6c48385390586 0xad434586570d7e 0x1002034c9270e2e 0x108c29a40f58762)) (q (w 0xfdc1f787688533 0x160e272848287df 0x241e00780110065 0x6b23d8c4610f61) (w 0x1e6a496c18b04e2 0x24c61c6892f8252 0x1432499c12f01a5 0x7ac0f2880f0bf2))))) (q (q (q (q (w 0x107444d41e58996 0x24c22fcc5110c26 0x4240f289318ad2 0x14ac29b81d305fa) (w 0x1f1c23487d70a52 0x183c20e87eb0fc2 0x132c22c86130c22 0xcd428542fd805e)) (q (w 0x132c2fc84cb05fa 0x1854199846885fb 0x14d4325864d083a 0xbf6265845905fa) (w 0x15b42c787a302c5 0x74c0a5836f0212 0x2124294852b0a22 0x1f1c23487d7101e))) (q (q (w 0x107443787eb0c2a 0x116432586490c9a 0xdac1d243338996 0xdb41d24335871a) (w 0x11a42fb863f0a52 0x142c2b885db066a 0x79409484590a22 0xe3417e802f0a6e)) (q (w 0x79626583330a6a 0x14a217ec02f1261 0x163e2348335878e 0x184c308841d0fd6) (w 0x248a0f2c45903ca 0x1444285810903a6 0x1fac30987c70a56 0x21bc00f836f1006)))) (q (q (q (w 0x11dc32885650bf6 0x1164265833303ca 0xcce22f85c083cb 0x1eb22b2c2a50a55) (w 0x117c2bc45f982b6 0x1eb648a84688c1f 0xa8c150836d0bbd 0xb9a2efc52b0a52)) (q (w 0x1842407c2a30282 0x131423488591006 0xdd43d1484988b6 0x57c45549158576) (w 0x24c614f825d1247 0x24d628587dd0a45 0x18b205dc0bb06e9 0xa7c3684375852e))) (q (q (w 0x1ed63da85b88c5b 0x11a249bc5c10b71 0x24ee31e8939883a 0xd1a49ec2ed065d) (w 0x186c31b493f8756 0x86c41c85ea9283 0x2400385a10b8a 0xbec3d749438016)) (q (w 0xab401247af8602 0x15c10d8279128b 0x126c293494780b2 0x188410c865c9293) (w 0x25361f585e69297 0xb7a4a7c4211041 0x57c10788ab0b96 0x254e0f285d692a3)))))))) (q (q (q (q (q (q (q (w 0x97432c89558926 0x1a0c293854b0032 0x1c004800b0a8e 0x86c4a249578496) (w 0x15c12589570cba 0xfac335494580b2 0x18d6107863492af 0x251e4ab89470ca9)) (q (w 0x884331895500d1 0x1a0c0a2801901ae 0x39407085270a96 0x17ac01180210a8e) (w 0x24003800b128e 0x6415d89508047 0x25142a3854b0d06 0x9ec2e882730cbe))) (q (q (w 0x251c2f58023053e 0x8e00480070016 0x8ba4a2c63d0a55 0x8c4a646898d12) (w 0x2c00480070cd6 0x19ae14f822e8047 0x9ec2e8829f10fd 0x19ac05686550a4e)) (q (w 0x21fe0058009000e 0x251e33382ff11ad 0x1c13d83f30bcd 0x1964293800b0012) (w 0x21fc2da85f7128e 0x24cc40245b58cce 0x104403e842d080e 0x16cc31e8943081e)))) (q (q (q (w 0x9ec138829f045e 0x8c0058009000e 0x90c22683de80fb 0x17440af87cf0c42) (w 0x2c004800700fa 0x8b203ec4590046 0x57c14f81770f9a 0x9ec13985d10cbe)) (q (w 0x116403e80ad0caa 0x149c186831f0bae 0x1c2da83450692 0x9c010800b0012) (w 0x92c29340218046 0x62010c021004f 0x24c42e8407d92a6 0x1e8c339863d0926))) (q (q (w 0x152c341801903ca 0x2c00480070a8e 0x117c2a740218042 0x18e43f4424388ba) (w 0x1a0c31cc2970b6b 0xac412580230a8e 0x86432f821b0cc6 0xab2011c0210cba)) (q (w 0x9410d805900ae 0x86010865d0046 0x15ac2f483e90855 0x962ae85228047) (w 0x148c30f405782be 0x2c00480070042 0x10ae15d823a80b3 0x14da2aec1c7095d))))) (q (q (q (q (w 0x252a2b5c2c503da 0x8430f826104b2 0x17a60058009000e 0x202431e855f00b1) (w 0x1fac3d145e98bd2 0x94c02c86290cab 0x86c2f580210c3e 0x17a42e282210cbe)) (q (w 0x1e003800b0012 0x2610481ed0a19 0x2e172810505bd 0x14a2010c2e906a5) (w 0x2440794059882a 0x4161b7852881e7 0x49c29c42e991ae 0x15c21a9c2c7047a))) (q (q (w 0x64c24445e989b2 0x1f6248807c8cb3 0x93432ec29f0d11 0x14e43f7857a8cbf) (w 0x199e24985268cc7 0x93415c80c10479 0x1a0e14f82de8ce7 0x104421088fb1071)) (q (w 0x1f3e0cc86828f9b 0x16ec2b1822d0476 0x934325864f0b66 0x5fa327c29f0576) (w 0x19542dc45978b2e 0x23ee208852c90ff 0x17224a1c8a90a45 0x252e29589478fd6)))) (q (q (q (w 0xa7c25d494d85be 0x32c4024953841e 0x47c090853892ab 0x13dc2218544823f) (w 0x10141ce84ac92af 0x24b6249892c92b3 0x15ca4adc4210a71 0x135429b495d857e)) (q (w 0x25860f2801892bf 0x14aa368c2950da1 0xbec2fc49638542 0x19ec2eb45f98602) (w 0x24ba4b2c4c10996 0x1c4b2492f870a 0x259e08880fe92cb 0x18b24b4c3ed0bdd))) (q (q (w 0x1c0ed462d849e 0x186003806083b7 0x19ea25ac0070969 0x1c01b467b800e) (w 0x1ff600387fc806f 0x1d201ac0070069 0x1c0194075800e 0x1c600380708067)) (q (w 0x1ca416c0071059 0x1c46c4073800e 0x241e003890691b3 0x1ca2003c0071235) (w 0x93411d491b8986 0x4400685e692d7 0x1e622f3c6bd001e 0x11c24b6c5230f3a)))))) (q (q (q (q (q (w 0x18824b7c01f003a 0x1b24007800d0022 0x25ce0c4848292e3 0x1f921dcc3b911a1) (w 0x8a431048d18926 0x156c3064975844e 0xaa4155806092ef 0x1d44461874a8557)) (q (w 0xa5c39848c38e62 0x25ee10d821912f3 0x24f61a3893d0691 0x394071809901ad) (w 0x25fe07e840a92fb 0x26062a381e50dd9 0x1e8a4c1c94705c1 0x11da4c2c5f70c7e))) (q (q (w 0x1044294498790de 0x262e09f82e09313 0x1b524c6c79d08d9 0x9644338269113a) (w 0x192c2af852307d2 0x22761b0840490cf 0x142a4c7c2bb0f6d 0xb7a1c2c385071e)) (q (w 0x21dc43949918542 0x152c37289810dba 0x1af436a886b0dd2 0x1b764c086dc8d7b) (w 0x21ae15e84df0a6d 0x14da439c0ad0469 0x18f243bc4d3058a 0x263a4c0c7a31262)))) (q (q (q (w 0x95c056829f0f6a 0x1af642e86bc9327 0x1b54029843708ad 0x1ba41f4808d0112) (w 0x22e4124485d8a8e 0x265612c823e9173 0x1684362821b0d99 0x10b436c84111072)) (q (w 0x115c036806b00de 0x1b160448055011a 0x1b3613c863b10bd 0x2d242fc2730a4d) (w 0x14407280e30132 0x2082028c089010e 0x9ec36486c10c9e 0x1bc47e805104e6))) (q (q (w 0x1b12028c06d00d6 0x1b3436e406b8fd6 0x14e4324806b0daa 0x107c028854b0dca) (w 0x1bb402a808d08ae 0x1ae04486bd10ba 0x1ac15d82190d91 0x15422b841f00a2)) (q (w 0x1bb435e808d0112 0x219c374405190ba 0x21e429c405580a2 0x14c22b841f00aa) (w 0x1ba4046808907d2 0x14642e86ed00a2 0xa8c029c4170a59 0x1ae08382e080ab))))) (q (q (q (q (w 0x2162036c2f10655 0x11e2037c4c50c8a 0xaec22c81770bfa 0x2261338522810f) (w 0x14da046c2bf0a71 0x123446a40999112 0x7ac3ea40e5863e 0x138a083c4df0a6e)) (q (w 0x52c235432b92ee 0x251c31a464588be 0x1f9a35ec2971012 0xaec4b546c182de) (w 0x1b2614b86348d8b 0x1b360568251045d 0x8b236ac29b0d11 0xb0411d46dd849a))) (q (q (w 0x1ba600788d88dcb 0x19ea0fec05103f9 0x1440068011001e 0x175a3f3c82b0ddb) (w 0x144007800d0022 0x217604e89329057 0x1222036c39300d9 0x214497486789e2)) (q (w 0x2136230884c90f3 0x1b420e5c39d0395 0x19c446546d184ba 0x15e13180569197) (w 0x17e246ac24d1229 0x9744a845f9803a 0x13fc03d850091b3 0x140625286a089ff)))) (q (q (q (w 0x1ba2350c257131d 0x3441ef46e980a2 0x24be0ff86e8922b 0x6ba499c03b035d) (w 0xddc184495183e6 0x1eda1a2c345068e 0xbfc41a43778f6a 0x1cac48d87268f6b)) (q (w 0x246e22c88348f6f 0x241a4bbc45908d1 0x1c82483c051001a 0x3fa4c7c7271136) (w 0x44c07f4997813a 0xb4a4ccc40d080a 0x191c384499b826a 0x26760af870a8c8f))) (q (q (w 0x21024cfc9410a51 0xdcc1b149a1849a 0x269618786509347 0x269e1a382ed0f7d) (w 0x1c7a4d4c3eb0de1 0x1fac40449ab9012 0x26be41286b0935b 0x135432849b19012)) (q (w 0xd2c3e0430f861e 0x26d61f986f09367 0x6b2328c2ff0ca1 0x209440449b7830a) (w 0x79439349b99122 0x1cbc0f2872a9377 0x209441049bd8e4e 0x26a439149bf8a52))))))) (q (q (q (q (q (q (w 0x30e06180709353 0x1c2120c2c10481 0xfc439040cd819a 0x270e1f487229383) (w 0xd0a4e2c3f50de1 0x49407943438076 0x18a2079c40307fe 0x1ac29743ff935a)) (q (w 0x158c31487eb0546 0x83416f406b8c62 0x1fcc40449c78542 0x24ce24c89329393) (w 0xf724e5c4d50e51 0x4bc4cb49cd8636 0x273e27e8544932f 0x274611482270bd5))) (q (q (w 0x15ba3e9c4950fa5 0x15a42a980a901d6 0x15be249848281d7 0x3c00680110b89) (w 0x21c43ea45c580a2 0x12040ff819293a7 0x44c4cb4193890a 0x275620687db080a)) (q (w 0x23e6028801111f1 0xaaa4ebc9471011 0x9644e442ab80a2 0x276e15d878693b3) (w 0x111c00788470c3d 0x324eec0510892 0x1444ee8449088e 0x14400888f693bb)))) (q (q (q (w 0x121e18e848691ef 0x1820edc05103b5 0x14410b406180a2 0xfe028803e842f) (w 0x12d201ec0510079 0x14442344b580a2 0x460288010908f 0x3a006c0510019)) (q (w 0x144416400f80a2 0x1e0288006905b 0x116c028c6010a55 0x7160e2800e8c03) (w 0x15524efc7eb0b41 0x31c09d49e181e2 0x19224f1c14505a2 0x1bca4f2c5370caa))) (q (q (w 0x149a4f3c26904b2 0x27924f4c49b04e2 0x1824f2c2bb08ea 0x101c20280f706b6) (w 0x146c28b81dc93d7 0x27be208840293db 0x14722f4c4db0bd1 0xb242a2451d8426)) (q (w 0x211e42383e493e3 0x27ce27d84fd120d 0x115a4fac7ed0b41 0x17408b8119075a) (w 0x7640454117855a 0x2382045c1af035a 0x4662d08281081e 0x44006800f0c45))))) (q (q (q (q (w 0x3c27d88b0875b 0x3401b418f831e 0x12ea458c325064e 0x16342ac48e1841e) (w 0x13b427789068b1b 0x13d4279890693ef 0x27ee06783e493f3 0x27f600680110c39)) (q (w 0xb824ffc3250911 0xfc437b4a01853e 0x3444f94a0387ea 0x2816192803693e7) (w 0x211a243c4fb090d 0x121a423c0110642 0xc643c84487892a 0x61c1244791892a))) (q (q (w 0x28261118070940f 0x24142bec57d0501 0x91c244429b8536 0x22c43768075108e) (w 0xb3c168853f031e 0x88c50283e4831f 0x8940c7854513e6 0x88c5028488831f)) (q (w 0x14f437682250322 0x63e0c78449088e 0x646168843d0a89 0x241a123c2671189) (w 0x59c11b44478192 0x14fe27885448893 0x1fce13087f30f45 0x241a423c165136d)))) (q (q (q (w 0x27f2458c4e909d6 0x10b43b54905801e 0x1f7c29149b787d2 0x10443b649f38faa) (w 0x4bc04e80d693fb 0x1841ad882c813b 0x282e12c896c905b 0x2836396871d0e52)) (q (w 0x14e4507c81908d1 0x1cbc31687409423 0x1e02316c71b0efa 0x263429148f591ea) (w 0x1e763ce86a4931b 0x257c509c8190a01 0x1e0250ac7810ef6 0x57c38a4a178f32))) (q (q (w 0x286623685010e52 0xce41ee4a1b8f72 0x287e1d78744943b 0x2d2510c3af0ecd) (w 0x45607080e3022a 0x1c8c39488110e41 0x200c50d4a238e4e 0x289608780fe9437)) (q (w 0x102a513c1e50e99 0x1022009c01301fe 0x4c514c1390262 0x102621884088027) (w 0x18bc29c85230f11 0x28ae2f885f70fc2 0x12ea516ca150f11 0x1e1c10784c3052e)))))) (q (q (q (q (q (w 0x1c6c3be87510f06 0x20c402e8012945f 0x1bd2009c0170612 0x22438d4a3187ea) (w 0x17c43e587b09467 0x1e1c3a086a502ee 0x1ec638d877d0f06 0x1c4c3bc88490eed)) (q (w 0x1e763ce8a329093 0x1e243c18a0b0e81 0x28d64f385229417 0x28de3b483eb0e05) (w 0x107c3dc8a110f61 0x4e11380129473 0x1e0c3a0825312d9 0x14e440c884e9477))) (q (q (w 0x1a9240cc7890f02 0x28444c2c72f130a 0xc2c00a867e9423 0x286c3144a3d860e) (w 0x28b450dc8b50a46 0x29061f88758947f 0x2022521c1e50f09 0x86451f4a458f2e)) (q (w 0x125c157854105aa 0x28f417a848d0932 0x25ec508454180ee 0x14e432487eb0a56) (w 0x126c3dc8a2f0472 0xbd416a854d0922 0x1dc51e841f055e 0x20c420584050862)))) (q (q (q (w 0x26e04d8a2492f7 0x28463c48a3b0e5d 0x102c202854112f5 0x19fc18445419062) (w 0x102433fc011001a 0x28a416c88310f4e 0x285a16cc5411062 0x14e4325855f0a46)) (q (w 0x1d4a204ca2b0d4a 0x20422a0c3e907e2 0x1df43af85f10f96 0x1e0c3c386a50ed6) (w 0x984126873e8f4f 0x20c4146840a9023 0xfa41d642d985b2 0xc1c03e861c92f7))) (q (q (w 0x285e217801080fb 0x236232cc4930cb1 0xc3c3bd4a25853e 0xc3e3c0875d0ed2) (w 0x1c7a4e5c9cb0e4d 0x28141f0499d933a 0x1a1417780749457 0x28fe03d82d29477)) (q (w 0x291e23088b712bd 0x1daa524c8711099 0x1cba525c75f07ce 0x141437648ef91de) (w 0x293e217897a949b 0x230e3a488c30e15 0x28ee3dd8a3b0809 0x188e30f83e90c45))))) (q (q (q (q (w 0x102a528c2010959 0x101233fc8310cfe 0x28a4528867f0396 0x290c3bd41cb9062) (w 0x72c16c467f8f12 0x10fc52741cb8026 0x1ca521c00d11ee 0x141a3cac2010f2a)) (q (w 0x188a527c4970922 0xc1c03a8a4f085a 0x12b42a1839d0022 0x28a44bf84050f2a) (w 0x72c16c80131062 0x72e12c85228027 0x1cf438b864f0e55 0x44c09880fe85b3))) (q (q (w 0x1efc00a8113881a 0x20d22a1c8310026 0xfa43b246238f72 0x4c22585428f2b) (w 0x246e48d877a8a87 0x28a61fa83e90df1 0x290a511ca230e55 0x87c3fe4a4380e6)) (q (w 0x106c0304a4f843a 0x541b0811294a3 0x294e3df80128227 0x1ff252ac43f07b9) (w 0xc1252bc229044e 0x112c00943058932 0x4c146840c8027 0x4e2a18a5305de)))) (q (q (q (w 0x20d2146c1c30961 0x7722a1c78108b6 0xe7a529c1f903e6 0x13543bf439f885e) (w 0x13143bb4a598ef2 0x1d2a52cca590996 0xad45164a5b856a 0x1e6439d4a2d8e9e)) (q (w 0x1a9641986a494bb 0x297e12c88110e39 0x14023cec79d0f11 0x148c52d86291006) (w 0x8dc45a4a5b8812 0x26a52dca5b0496 0x26dc3c4409b8266 0x102c09980a0936f))) (q (q (w 0xc24418805d080a 0x128c27284ac8267 0x26c2054a618b0e 0x1efc099409b880a) (w 0x298e0e284ae8267 0x1a12532c2bb0e61 0x283c29a4685872e 0x20445064a0f94b2)) (q (w 0x299e0f2873c941b 0x219c25781f70dd9 0x14fc45784450a7a 0x219e1128a088a7b) (w 0x20ac00789611209 0x7ec2584961801a 0xac439e44b1895a 0x16362c681629413))))))))) (q (q (q (q (q (q (q (q (w 0x1cfa221c4431485 0x1c643bd878506ea 0x7a40dd4a438e9e 0x28da0f4c2850502) (w 0x44405042859452 0x446130872e8143 0x1d424acc35f12b1 0xad43a44a379012)) (q (w 0x239e473875094d3 0x29ae3a680690e55 0x38a536c42d0809 0xa7c38f4a6f8496) (w 0x1c7a539c29714e3 0x29d629682971072 0x24a240ec1771039 0x1d1253bc52304ce))) (q (q (w 0x27d453b4a7987d2 0x1684412889093eb 0x26be4d785a094f7 0x1e1c38d83750e81) (w 0x230a1bac7510efa 0x21bc3f08a5d0f4a 0x230e31e8637083a 0x1b4638d86d10e5d)) (q (w 0x1cc03a807112c1 0x12b4258850694bb 0x139e273882c8a0f 0x29f63ab83ed0ec5) (w 0x1cfa53fc3e90ec5 0x86c0994a818576 0x2a1642585009507 0x28ea543c48d0a99)))) (q (q (q (w 0xaec39c4a898862 0x2a364ed873c9517 0x1cc03a80711499 0x1e0414f8a84951f) (w 0x89c2214a918e5a 0x2a4e1138a8e8887 0x6430589190c39 0x2a5e1fa86fe952b)) (q (w 0x107c22182271529 0x20c44bf8901080a 0x2632221c13305ea 0x174422d815f04c6) (w 0xbd430f85eb0c16 0x2a0c247897f044e 0x4cc221848d0b0e 0x26364b288068887))) (q (q (w 0x13c419c888b0651 0xca645780130a7a 0x17444b28263100d 0x187c2f580190c3a) (w 0xce4418897e8673 0x14f624a83068673 0x259620283710611 0x259420f853d0671)) (q (w 0x110c19481331506 0x12342478a608653 0xce411383288673 0x1882194c1330886) (w 0xd412582530492 0xaec39d43398066 0x14f654481328887 0xce429e88c70c39))))) (q (q (q (q (w 0x187c2f585d70c16 0x28ec20f839512fe 0xca40998a830026 0x14f65428780872b) (w 0x1e0a305ca590a69 0x89c1ca4621950a 0x57c3ec43958266 0x17ac2eb85d1119a)) (q (w 0xce44c645d18c3e 0x274430f80190c3a 0x17423ecc41f0452 0x4cc54182f50452) (w 0x20a448243298652 0x189c3f084e7105a 0x1cc03a83390a46 0x25fc480861f0bd6))) (q (q (w 0xc1402e805f06e2 0x2a0c00982270652 0x259420f83950266 0x2a0c21887d8860b) (w 0x4c0998965044e 0x125c1834305860a 0x8a452e4307860a 0x1f2194c5870922)) (q (w 0x89c182832912fe 0xc142a383070266 0x2564258801080fb 0x208439d41339202) (w 0x2a2c26a87e1060b 0x148c20488070c4e 0xc1e310853d14be 0x1e32194c1f10911)))) (q (q (q (w 0x6f450b433984b2 0xc0c03089ed06e3 0xe5600b84a302d6 0x14d2204c29f1395) (w 0x290454284091426 0x26dc20f842d061e 0x86c17a83950932 0x440c38202861f)) (q (w 0x107c50d8307085e 0x146c28a80130a7a 0x2902183c2f50526 0xc1c1558303150a) (w 0xc3c149828b0a7a 0x772145c0f705ea 0x5c0b5806106e2 0x200c3cc8a408557))) (q (q (w 0x14d2183c8b30c52 0xa9c3f085670bd2 0x21b42f882c7054a 0x116c127884f1032) (w 0x1d7438c873f02be 0x1acc373872d0f02 0x26dc11083070cfa 0x107c17a82ab06ca)) (q (w 0x123428d80f70436 0x102c144828b091e 0x1f417781331202 0x182c1108a10849f) (w 0x86c3dc89390c96 0xbbc099841f05ea 0x2a32145c24f00fa 0xaae29c830510aa)))))) (q (q (q (q (q (w 0x107c45986270fc2 0x1e143278854860f 0x1cb43c087190e7e 0x1e12183c41f060e) (w 0xc1a187c7811232 0x12543ce821b0442 0xc3a183c2f50616 0x8841558a0d0ff2)) (q (w 0x29b42a04365930a 0xd9410c8a0b061e 0x93c14583070606 0xbbc099841f05ea) (w 0x1c72127c43100fa 0xa5c310428b8576 0x17418543038ea2 0xbbc20580150d52))) (q (q (w 0x28b2183c07d049e 0x1264181816914b6 0x5c17a8307091a 0x24044b3809b083e) (w 0x102c00a86a900b6 0x1f412782ef0266 0xbbc20284310a9a 0xfcc37c409b80fa)) (q (w 0xfac37b41698ea6 0x102a0b4c16907ce 0x152c04d424f947a 0x1e6446b8714860f) (w 0xca60fa8328861f 0x28e41b2c1e51519 0x1ca21b8c7b11092 0x1074187c30f0f32)))) (q (q (q (w 0x2612204c64b072b 0x88410d84090556 0x12c62a382f5083e 0x124c3dc8a0f1495) (w 0x107c17a84b10936 0x26c2a3842d060e 0x12c603e82ef0266 0x139e3b383eb0e01)) (q (w 0x421cac3950c79 0x93a28dc42f0866 0x864204424f80ee 0x107c1b883030c16) (w 0xbd4127849b0922 0x4cc04d851b05de 0x12c4183807d05de 0xbbc202809b0a8e))) (q (q (w 0x26e225807d80fa 0xc2a099c3f10ead 0x1244185424f892e 0xdc01983e285df) (w 0xc1e1f487808607 0x29e21b8c8390e51 0xad447343e393ea 0x112e14f872c8813)) (q (w 0x103c17a828d0c45 0xde420d80611062 0xf8c516428d80fa 0x12c62a686a50932) (w 0x1e425886950a0d 0xbd414680ff07ba 0x541858903081e 0x26c20d8831081a))))) (q (q (q (q (w 0x12c603e83790612 0x157c2918a6f0509 0x246c53c85a10c7a 0xa344cb80ff0256) (w 0x103420d84b114aa 0x240c04d840f05ea 0x54185833f1062 0xcfe03e83790612)) (q (w 0x92452c88c30a51 0x141c0ca85250d4a 0x265c07f807900ee 0x4c17a840d0836) (w 0x54418809b081e 0x126c1278309002e 0x1f41bc830b067e 0x65619f8547051a))) (q (q (w 0x1f41bc8a870615 0x3ec206424f832a 0xcfe3df828d8022 0x150c185849507c5) (w 0x103c19f89d505ea 0x11f44e7807d06f2 0x14fc2a2868509f6 0x4c0ca809b049e)) (q (w 0x1f41bc82ee8027 0x1e02009c1950026 0xa3203ec77b109a 0x6fc0de80370642) (w 0x169a04dc40d01fa 0xd7400841958aae 0xd7c27484ac837f 0xbbe20c8a50849f)))) (q (q (q (w 0x25d2190c4eb0ab9 0x25a41d6433f8442 0xde60078011001a 0x10121f1c00d11ed) (w 0x18223ec40f0696 0x101c20280f706b2 0xc0c03983788963 0x3ec030835906ae)) (q (w 0x1eec203840501ee 0x11f4253435985de 0x141e18b82f286f3 0x14da2a1ca810f11) (w 0x132c545455d94b2 0x161e29c8535151a 0x15ca2d3c3f10e65 0xf9c3b445d18282))) (q (q (w 0x1c8412987328bd7 0x265a305c52307e2 0x1886202840d0836 0x188e1ee83df00da) (w 0xfa43b34685885a 0x1aa614b88e08d2b 0x101a3c6c34b094d 0x91c38447b18866)) (q (w 0xfc43a142478e7a 0x1fe621687948fb3 0x14a420789b30809 0x20a63d187269033) (w 0xa7c0af83cd0469 0x1ca438a83711432 0xf043cc42358f72 0x1fac40188f30a52))))))) (q (q (q (q (q (q (w 0x200c2d882351052 0x233431487eb116a 0x180c3f58818846b 0xf3626a842d06e3) (w 0x14dc1c681290af5 0x18bc2ff880708ee 0x206629186270fc2 0x436095810d0291)) (q (w 0x4ae01688eb0b81 0x1e6c0a4c2190d8d 0x5dc0ba802d0256 0xe3440187d702e2) (w 0x27cc403895f0252 0x17fc426862909aa 0x148c31387e10c5e 0xbf2095c7b904ce))) (q (q (w 0x257c0e9836f0212 0x14a4295884d020e 0x17fc3f0884f0a02 0x18bc31388030fd6) (w 0xf7438742fd8c52 0x17ec426830d07a6 0xf4e20f84d506e2 0x4241c488c10041)) (q (w 0x14ac3e0836f03a6 0x1074443884f0a02 0x192430187eb0c96 0x86438443898a6a) (w 0x4ac1e9880704b2 0x29fa095c23509aa 0x9ac39c86fd1192 0xf4e20f852304b6)))) (q (q (q (w 0x200c3f583350a01 0x96c10c8738866b 0x1c4c19a86290a46 0x2062095c2350256) (w 0x1aac36f8533060e 0x8fc1eb891e846b 0x2a5a183c17708f6 0x11ea19ac73b12aa)) (q (w 0xe00181710626 0xc1c21483350ec9 0x8d42b487ef0f36 0x1aac36f83f900aa) (w 0x1eac31287eb0cea 0x18bc2ff81070c4e 0x1d920b8c803107a 0x1cec37f83e91192))) (q (q (w 0x5c411ac25b04d6 0x148a0b8c715083e 0x96e20f8715046a 0x18a431387e102e1) (w 0x4ac3bb87b904b6 0x96e02a895c82e3 0x200c3f58625107a 0x19d435586df0c52)) (q (w 0x14e429a84df1036 0x148c3fc823484d7 0x189c3f0826a846b 0x1c543bb87b9046a) (w 0x14a095c12b02e2 0x82c4c84053854e 0x1b0c13181a282e3 0xb41c680228417))))) (q (q (q (q (w 0x14cc09487d508ee 0x1f8431785ff020e 0x2712011c4590c4e 0x157c411871d12aa) (w 0x98e46985c0846b 0x15a42b385d30006 0x17fc3f580530007 0x20f431287d70c5e)) (q (w 0x9ae22c86291006 0x1c8c45a83070469 0x1eac19883e904d6 0x116431785ff020e) (w 0x1f841fc80230fde 0xb423d42358c4e 0x17fc11a826b805e 0x158410584590c5e))) (q (q (w 0x4144bb42358c5e 0xa082c7eb1006 0x1f5c3f5833100aa 0x200c312845904d6) (w 0xfa4314862f0bfe 0x1f841fc80230fde 0xe31481050c4e 0x1fc0d081770291)) (q (w 0xc4e13383078106 0x5d60ba84df0fa9 0x158411a83130005 0xe04484a30c5e) (w 0xc5c0678a630605 0x145c1ee83df0636 0x8d640280d11162 0x1e6c108812105c9)))) (q (q (q (w 0x15b42b487ef0b5a 0x1fac02a89630046 0x18c42b18629020a 0x1f8431785ff020e) (w 0x14241fc85230c4e 0x8e35f868b0cae 0x24a411a82590e11 0x128c001841f0046)) (q (w 0x20f42b440038256 0x1f841a9857a8047 0x1fbc0f686270f56 0x8d439c8a8b0a6e) (w 0x107c1fc8a7f07a2 0x1eac3f086a70db6 0x1c4c1e982670c4e 0xe09584a30006))) (q (q (w 0x4863f5810504b5 0x1f8440d812b8a72 0x18a440187d70c4e 0x17fc0ba845904d6) (w 0x200c31285230c5e 0x82a108c5230c52 0x15840018211060e 0x1b4a105c5230c5e)) (q (w 0x99c105421187d2 0x1f844b1812a8417 0x189c26e84df0fd6 0x4ae29188070c52) (w 0x1c2437789551251 0x195c095825904d2 0xc10586bf0d16 0x82e00688f88257)))))) (q (q (q (q (q (w 0x1f8429c82211515 0x22446786270e92 0xe001812b0e26 0x4ae040808305c9) (w 0x186a12dc3610a0d 0x1cfc11a8769075e 0x18f431b85bb103a 0xa5c20f84590a5a)) (q (w 0x494140426b8e9e 0x161431285690f36 0x1e5c4b143139006 0x8d439f43358c4a) (w 0x16e4214881d0ed2 0x14dc26f83130f36 0x1b9c359867d0fde 0xf4e14b82b5083e))) (q (q (w 0x1cfc189823508cd 0x16ec437881d02ea 0x15a41e9864b0c92 0xa5c1358417082a) (w 0x19f410d874f056a 0x107c19a86e70d66 0x86c4d8874e846b 0x1dec2518719046a)) (q (w 0x22ac41142358006 0x57c225825d04d7 0x8d400187190e5a 0x17ec186807c846b) (w 0x1e0426a837107ba 0x291c3c043138ef6 0x107401143718ef6 0x12a430086050546)))) (q (q (q (w 0x118c47985fa8047 0x1e6c2d280230372 0x10a41d78371057a 0x1b9c359867d084e) (w 0x1e0426a833508b2 0xc4c3b440238ef6 0x1d3c20f827d0046 0x1e043bd84d51372)) (q (w 0x21c403e40238e32 0x1b9c33e83890a6a 0x1f63bd878109aa 0xc1fc82350046) (w 0x70c0b381dc8007 0x70e0e184ae8047 0x70c11ac2ef13d5 0x8a0e1c41f0a2a))) (q (q (w 0x280a011c2a9042a 0xa32154c60b12aa 0x93e1b0824f0642 0x15ea0e1c5170385) (w 0x3141ef4313824a 0xd840eb43218606 0x1264342854086e3 0x70e0e183d38006)) (q (w 0x1d5a1ebc07506c5 0x25bc2a886cf05fa 0xbf631488031482 0xd6624c822706b1) (w 0x169a17ec7b905f9 0x150450189550396 0xc24c82fd08c7 0x12dc01141c38386))))) (q (q (q (q (w 0x187c28a81c08047 0x706127840f0f76 0x1cfc2a188110fd1 0xf9c381876912aa) (w 0x1fac396875d07e6 0xc24c81c11072 0x86c28b82350e5a 0x17aa0e0c1c3083e)) (q (w 0x126420f875d0c46 0x7060e181c10006 0x15ec3e581eb0d69 0x26941c681290be2) (w 0xbfc3288a150a02 0x1e0426a86e70d66 0x70c3ae81c10ef6 0x4a6001849907f2))) (q (q (w 0x12642a0842d06b1 0x8e1e980030046 0x19943f585650241 0x1502090c6cf0d36) (w 0x48439041c18552 0x41c40d853907e2 0x18bc31385ff0fc2 0x4cc24c81c10c52)) (q (w 0x4a400184990046 0x41e13a87028047 0x19242e083bd135d 0x1da44aa873f0d32) (w 0x1d741f983e70e06 0x116410d874f0932 0x56c13185668243 0x1f2441e856500a6)))) (q (q (q (w 0x70622c88030fd6 0x1c0c3b489550a85 0x14e43ae83f307ce 0x48439681c10c92) (w 0x1acc373877b0eba 0xc24c80230cfa 0x135452040238252 0xf3452041218a6a)) (q (w 0x126409981210c92 0x48601181290006 0x135429a83891491 0x199436787590267) (w 0x19a436981328383 0x29f40e083ed0eca 0x126409480230242 0x8c03e83f90006))) (q (q (w 0x1702001c3f90252 0x8e40185b1078a 0x1d7c2af84991465 0x1a9429482ff0c7a) (w 0x486113861c80fb 0x106c25a824f0452 0x1f603e87888253 0x28cc24c83f10ebd)) (q (w 0x4ce00187890abe 0x1f42d081290ea1 0x22740904129881e 0xf1c3ce41218f76) (w 0x1d7c42d84628383 0x11640e087890932 0x484001877d00fa 0xc099863d0252)))))))) (q (q (q (q (q (q (q (w 0x4cc31e8a3680fb 0xc4db807d0006 0x1f60f287668007 0x1532090c8a3149d) (w 0x98437840038006 0x2cc0a388ac8253 0x98439340b384ea 0x70644689c28267)) (q (w 0x17e20e1c0fd00e9 0x78c28641eb8156 0x17fc30a84cf0faa 0x93e2a4800283c7) (w 0xca131c43f0641 0x1eac11f42a9818a 0xd66113807285fb 0xf721c4c43f0fc5))) (q (q (w 0x15ca1c6c40500da 0xf042e040c18182 0xf1616783e28783 0x18f21e6c81d0e7d) (w 0xdcc20643d3930e 0x1d2414b828086e7 0x119e114807088c7 0x12b21e6c3cd0ef5)) (q (w 0x11ee1af800309ee 0x19dc1bec37d0809 0xd7c27b824f08f6 0xec430447b8006) (w 0x1e5453f828510fa 0x14a431e886f0d2a 0x20243a644a3881e 0x14ac44084a70986)))) (q (q (q (w 0xa12254c7eb0c06 0x10141c983438686 0x12e4009849f0946 0x12744e683a708f6) (w 0x4c42a2447b849e 0x128e51085c08263 0x2172223c44707bd 0x101c22b8997028e)) (q (w 0x98c0b281a8828f 0x148c51a824b14be 0xb3c0a3840f0c56 0x241c19e833b03e6) (w 0xe241ef8a5503fa 0x127c0018a1d04b6 0x25da131c24f093a 0x14a422c88030782))) (q (q (w 0x38a1e0c6290fd6 0x241a09ac12d026a 0x4d4071897d059e 0xcbc4188342895b) (w 0x114c22a889d080a 0xa14125803b095a 0x151413183c10a46 0x11ec127849f093a)) (q (w 0x75415642638006 0x32451a41d583b6 0xab61ef890701a2 0x72c197c3e90e69) (w 0xf0415681c10432 0xc23d826309f2 0xfd44aa86fc84c7 0x1d244ec873914fe))))) (q (q (q (q (w 0xbba280c3c109ab 0x51c0d48a5f02ce 0xcf419d81f3059e 0x29541ef82ad03fa) (w 0x148c12580030712 0x181c3c68404828f 0xec256863f08a6 0x1e5414284c31012)) (q (w 0x93c0a3869514f2 0x51e291824b0006 0x17ec0aa88030f8d 0xc3419e84770352) (w 0x115410c897c8353 0xd0c0e082850682 0x1dc0ff81a914aa 0x1514260850303ea))) (q (q (w 0x92c3dc84d5028e 0x127c24e85010a46 0x12e40098003049e 0x11ec12784d504c6) (w 0x6a61af8676828f 0x75a131c3790a51 0x118435641d786be 0xcee18d8a54855b)) (q (w 0xcf603c80770a05 0xe6c1cb82f300e9 0xd0e22c87268683 0xb840f0811d0b51) (w 0x3fc20641e185be 0x3fe03c801506ba 0x28fa1aec2cf0a89 0x130c3b3437980f2)))) (q (q (q (w 0x96439d43898ec6 0x1cf440e871688f7 0x133c25d44d58ef2 0x226439f42098412) (w 0xf7c15780b7048a 0x1da2122c0031116 0x1cb4122850191b6 0x103c294863d08b2)) (q (w 0x2540ca42458ef6 0x15e40a6892b05d6 0x1cfc158828104fe 0x86404ac6b30cfa) (w 0x129422c82970412 0x1e1420e87c70e9e 0x18dc2df82450ef6 0x103c294891b0c7a))) (q (q (w 0x15120cac147049e 0x15f20c8c191078a 0x91614b88090562 0x101c07381910e7e) (w 0x1d3c00181950f52 0x3a414d4191828e 0x13c2ad81630566 0xe0c01085d90b22)) (q (w 0x1f1c28582ad06d6 0x107430a8607036e 0x14f40288209041a 0xa5c25d863d0c7e) (w 0x1b9c359867d1012 0x1e043bd84c308b2 0x14605781ea809f 0x127c0cb83f9009d)))))) (q (q (q (q (q (w 0x93c3c281910e9e 0x96c4334191828e 0x223c3bd84590a02 0xf8c3bd8459083a) (w 0x25400184f909ee 0x10742df87c708d2 0xa5c31e86370412 0x12743a787851012)) (q (w 0x12943bd8459049e 0xfe402781470322 0x65c0a3874f0f0a 0x2012001c24f093e) (w 0x3ac3cd404f8c42 0x21a4188817b017e 0xc0417d847708f2 0x15dc29087ad0bfe))) (q (q (w 0x101204ac459075e 0x1cba05fc41906ae 0xf9c3ab40eb9396 0x34e00a80d2828f) (w 0x1d0a0c8c54b0005 0xf9c3b1419587ce 0xf9c3ad41b78c46 0x128c2dc881c83d7)) (q (w 0x226a127c7170e7a 0x794127425b948a 0x93e22c821906ea 0x93c14dca270ea1) (w 0x93e00185470322 0x1d7a0f5c1eb0ecd 0x7ac12dc1e504b6 0x93c24d81910536)))) (q (q (q (w 0x83425d424f8006 0xc2a3824e841b 0x1d7c17f87a6849f 0xc462a3800285d7) (w 0x1d7a1c1c1210941 0x6441c143c585fe 0xe0c24d86228707 0x1e0a127c24f0006)) (q (w 0xcb21c1ca590986 0x22e207fc63301fe 0x188433b824903fe 0x89452e811306c2) (w 0x11e60c884190446 0xdd424ec1e514d5 0x14940c8824f08f2 0xfac38244798006))) (q (q (w 0x89452e449f8ed6 0x200447444a38446 0x18dc3f085791442 0x128a281ca750c7a) (w 0x644311841b01fe 0x3fe00184790936 0x116412d8a21133d 0x145622980de8a0f)) (q (w 0xa6c12d8a8d0a05 0xc24d862308b2 0x3fc0c8824f081e 0x127451740ff88f2) (w 0x188c283829a84b7 0x93c001825b0936 0x3fe07f840f0322 0x1b4212dca6b0f0d))))) (q (q (q (q (w 0x96e12d829b03ca 0x1d7c47482ff0f59 0xe340f5845903ca 0x64412d41eb8322) (w 0xc2c07f424f849e 0x93c24d81eb0832 0x296432840ff8006 0x1d7a0f5c7870eb6)) (q (w 0x7941c1824f8ca2 0xc4407f41eb83d6 0x241c006811481ff 0x96e24d8146822b) (w 0x11e63bc86bd0e25 0x1d2410c873904b6 0x96e07f80030322 0x126c12d86230ec5))) (q (q (w 0x1d240c8800308f2 0x96e07f82190e72 0x1a424d81b70ead 0x3fc3a481910006) (w 0x96c39380ff0efa 0x1c1a001c31101fe 0x9ec29340ff90b2 0x6de13685268323)) (q (w 0xebc12dc8b70d61 0xc4612687e884db 0x11e62e085b90d41 0x127612f80ad0d11) (w 0x208c281c5bb1341 0x145e2bc88228a0f 0x11e2290c9371039 0xfac37a4479875e)))) (q (q (q (w 0x18f440445258e8a 0x14f61d785338af2 0x151c3b5455188b2 0x15b62a5855100fa) (w 0x210a2bbc5791289 0xa5c24e457d84ae 0x164410c87268b23 0x18f42dd857d0e72)) (q (w 0x1d8c37e82970a56 0x269c1a445a98ada 0x1c4c01d840708a2 0x1ce412286c901ce) (w 0x217c40486430ac6 0xc2d4856d0ef2 0x51c3b144518a96 0xa6a0a3c4510ada))) (q (q (w 0x51c14dc7490a8e 0x17fc41f41478a96 0x22f43f885bd0e2e 0x11462c882570e56) (w 0x1c04283881f0e55 0x11463c3873d08a2 0x1f9431e85030e5d 0x7941ba87411012)) (q (w 0xc2a384a308a2 0xf7c05b830d0a96 0xdd60a383dd062e 0x118c16187ef0625) (w 0x1de436d86a70b0e 0x1c9a189c77d14d2 0x1bf42eb8591043a 0x151c18988c9019e))))))) (q (q (q (q (q (q (w 0x202431b87e10b7e 0x152c1fc831706ea 0x51c1ef83dd07a2 0x152c14d81470c46) (w 0xa6e1bc8544828f 0xc4e12682570de1 0x946056825106ed 0xb9a1bac4cd0f35)) (q (w 0x282173c0810106 0xda401040a18512 0xdde13e84088043 0x2272204c43d13c5) (w 0x11cc1c141138226 0x114621f89d48707 0x2582231c0170325 0x14c415544a38022))) (q (q (w 0x140e04285de8557 0x27ba1c1c5090705 0x8a454945078762 0x127614f849c8adb) (w 0x15da2d4c1610f8d 0x1d3c14a8769075e 0x51c3bd8459028e 0x16f61f387328b5b)) (q (w 0x34008800f0bdd 0x175e41286988ba7 0x8cc2ac814d0aad 0xecc1e188ff04fe) (w 0x15e43f58585076a 0x1ac432586490b66 0xad414a8415082e 0x1dac334869f135e)))) (q (q (q (w 0x10c420f853d0da6 0x152c51342338b5a 0x10c411983b38ea2 0x9b43be42338b5a) (w 0x107c11987630e92 0x10aa119c5ad0862 0x26c43be426d93ca 0xed6218841f08b2)) (q (w 0x8cc1da84590e91 0x9bc50342338b5a 0x116412d8788876b 0x1da41d7877b083e) (w 0x8cc2d684310e9e 0x1dac2a5807c8467 0x96e0a384310aa2 0x10c43be841f1361))) (q (q (w 0x1d2212dc25b028e 0x96c0a384310766 0xd641b084b284b7 0xa321e1c4f9038e) (w 0x126c0c8455186c2 0x11142a884668ab3 0xf0a222c22700ee 0x9b428b43c38452)) (q (w 0x4419f426d849a 0x9dc24d808a867f 0xf0c222800e8117 0x14ee52c853a8b5b) (w 0x8f22efc8890b0d 0x95438345eb849a 0x268c20345ef849a 0x13543a645f1881a))))) (q (q (q (q (w 0x84c0c381ae89ab 0x1aac36f8572830f 0x1e42a842138cea 0x89c038455180ee) (w 0x204a2b9c5510452 0x299c39c45f9849a 0x3ec3d846018e82 0x14a420784068c17)) (q (w 0x18ae08f82e08c3b 0x21bc3f587a31445 0x296429b864b0c92 0x1fac3d1898e8ca3) (w 0x1a163258649083a 0xd0419646ad8a6e 0x106418586770c66 0x8a452e8361113a))) (q (q (w 0xd94545432d844e 0xd0410d86508683 0xbae110832d05d6 0xcb637e81e50e01) (w 0xfac1b2c07d0ec5 0xf9c3ac4633865a 0x86c34285868ca3 0xbac20f82211496)) (q (w 0xf9c39142eb84b6 0xbae2a582ea8d0b 0x26a235ac4330ae5 0x13040a946d18f46) (w 0x227430b878d881e 0xe9c2178a5d062a 0x1ad42518229044e 0x1ee445b855c8c2f)))) (q (q (q (w 0xd941d786170f3b 0xbac2ac862d0682 0x2ec29447a78442 0x18041b2832d0682) (w 0x103c293824b093e 0x2ee2178221113a 0x2ec3d4c22714b9 0x1e9c35a84a30452)) (q (w 0x4ec22987b08177 0x10cc07d822901aa 0xc540df839e81ab 0x128c11487a9074e) (w 0x88405d84ff01aa 0x3fa05dc2eb0f4e 0x193416c86151326 0xd9430b855d14b2))) (q (q (w 0x126c316832d0682 0xbac3d386010176 0x11544be40bb8442 0x126c01d827b127a) (w 0x22743c684b281ab 0x8a41138a5d06c2 0xa7c393413b838e 0x161c16c81e51212)) (q (w 0x4ec3ce43158682 0xd941d78315083e 0xbac06a862d0682 0x2ec03b807b0442) (w 0x4ee4dd872a8177 0x1804196834104a2 0x18cc24f431586ca 0x3fc39540bb8176)))))) (q (q (q (q (q (w 0x1fac30a852b053e 0x3fe29b86490c9a 0x4d416d807b01a9 0xd6206ac03b04f6) (w 0x209c2ae41358452 0x1c1414f825085b7 0xd663b587410e5e 0xd6418a829f0275)) (q (w 0x4ee11080bb055e 0x1b7422c815f0e25 0xa7c31e85b30af2 0xebc07f88f10f46) (w 0xabc300862d06ca 0x2ec110813b01aa 0x96c2a5821b05d6 0x3561a086ac8177))) (q (q (w 0x130406a824f0ef9 0x26c18682210966 0xf74036838d05de 0x26e05d842d028e) (w 0x1df206ac34105b5 0x26c11080d503d6 0xf74186838d081e 0x26e05d842d028e)) (q (w 0xc5c1148227006d 0x10b40a383dd0136 0x51c2a5821b0176 0x27aa04dc0bb085a) (w 0x26a02fc05f0832 0xe6c242409b8a8e 0xe4c24040bb8906 0x24bc24040d5872e)))) (q (q (q (w 0x141432c40ff890a 0x51e18c84628277 0x121424081ff0a09 0x1d7c1f9870483d7) (w 0x96e19383dc849f 0xb6e008800f0605 0xda175c3230f3d 0x101c07d80ff05e2)) (q (w 0xdc2424303880a 0x85c2414035806a 0x1c6a18ac0ff03fa 0xdcc2e74341918a) (w 0xe5c1c9885286b3 0x3f41ac87ba86e7 0x1e1c46c871a86b3 0x4427a8676871b))) (q (q (w 0x1ad4114803506c2 0x119a1cbc09b00be 0xd8433b439f8aa2 0x254c00c44538cf6) (w 0x13d447e80110416 0xe7c11484530982 0xe5c249805f0436 0x229429b405f8136)) (q (w 0x1cba1c6c38d072f 0x17a1c6c38d072e 0x13143ac405f844e 0x1d7c229c75b073f) (w 0x77222ac30f05fe 0x62425c816b0142 0x6f403b821b03e2 0x28603b80a08313))))) (q (q (q (q (w 0xa2a231c27b0a29 0x26431e85b3045a 0x1c8204cc49f0a5a 0x107414f87291226) (w 0x92c04c85290c7a 0x274231803f035e 0x774110815502d6 0x6f4207821b0142)) (q (w 0x120c0fa84c105de 0x2d40c484b90136 0x106c177828d081a 0xdc18182f10632) (w 0x7ac10d8359140a 0x1e0a04cc05f0136 0x11541c687c10886 0x18f431f841d0c0e))) (q (q (w 0x1034207834b0a5a 0xa4c11082890f7a 0x86c02f84910926 0x294c148409d8136) (w 0xbc4177813b037a 0x5ac25c840d080e 0xd6454784930436 0x77417883288143)) (q (w 0x1d7a05ac4b1080a 0x143418782ff073e 0x18fc30a863d083a 0x954341413b8a52) (w 0x2a3439587170e7a 0x190c10285630276 0x103c177852903ba 0x3ec1478a4d016a)))) (q (q (q (w 0x124404e82210142 0x124c10d816b0972 0x17c1ac8a8f0132 0x17e2a582270136) (w 0x13cc0eb82ef0809 0x216438d409986be 0x694293409d8f0e 0x14a2050c30b068e)) (q (w 0xbd41c880a1072a 0x1d419182f30902 0x1034207841901fa 0x26405d80d5080a) (w 0x28604d805f0436 0x12e400982eb0ad9 0x26c02f80990142 0x10bc009c54b044e))) (q (q (w 0x19243f586d080bf 0x149c13d849f0556 0x4c10d842d083e 0x7dc0fd84828133) (w 0x2d6489875e8143 0x10743f082ab0f06 0x120a09dc63d0c6e 0x2620c4c1f503e2)) (q (w 0x11341bf40998442 0x102c0ee80f700c2 0x14a4295840f0526 0x12e4009841f0276) (w 0x62404c816b0442 0xdc176831905e2 0x86c52680a10452 0x17c009843301fe)))))))))) (q (q (q (q (w 0x3401a40998136 0xda01ac4330a36 0x71c259822906c2 0x3fc01a809909ea) (w 0x26c02f80130866 0x26609d87a2806b 0x1c7438382bb00dd 0x264395872f0e52)) (q (w 0x124c10d841f0442 0x4c04d80350922 0x6426089528133 0x3447e86ed0416) (w 0x4d2050c4330a36 0x13d40e384b306c2 0x17c00980990142 0x26c01a84930436))) (q (q (w 0xe742404013844e 0x152c00940358732 0x17e0c6800e8027 0x4a04cc5bb0bd5) (w 0xc8c24040a18a8e 0xb2c4e740f789f6 0x4ee13c863a826b 0x5ae26286510ec9)) (q (w 0x25ca0c4c4f30351 0x354206418d89ea 0x7f44a840d5806a 0x17e20d2c37905a6) (w 0x97437741bd853e 0x6fc1b983d6838f 0xa7c40941bf9332 0x77627d829a83af)))) (q (q (w 0xd8c2f8805d132d 0x18d4386405d8c42 0x1741ef41eb8e66 0x7744fd81be80bb) (w 0x6fe21f807b064e 0x6c20eec2cf0769 0x1c620b3c21502ce 0x1cfc1e6857d020e)) (w 0x4c619e8130820f 0x6c647f8947138d 0x7c63a482450e71 0xfac44507c5))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1049465171914481850),(2,14942159955973048942596),(3,1004420926081917090),(4,13578199816260880359471),(5,1441185969377509405),(6,113261375897747),(7,113261375938718),(8,113262785314974),(9,139654688628923),(12,1080970574069645424),(16,1486237360290619461),(17,1878054924441788452),(18,66527030607908),(19,16712007737),(24,106663500726409),(25,106663500767378),(26,127558852796623),(27,109414427410578),(30,11275534473),(31,13423018121),(32,13423149193),(39,999919528229552314),(40,2545889393294543290374),(41,25501802525),(42,3112989),(43,66527030583337),(44,3113037),(46,70730351788231063481368762),(47,8892375605648972603550),(48,13691617436),(52,1080956278068961333),(53,207262103044125),(54,126457461932231),(55,572019282264178729),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,1080981566836760662),(67,572017632728244265),(68,25233924137),(69,616566682529702619482894418056),(70,210015244501023),(74,18278974245651169895316520243914915844),(75,15384953866938338148371),(76,1896049531674861590),(77,16711991515),(78,13577947684508252749934),(79,100066162573463),(80,16711901371),(89,905323042246467737),(90,1603421118743429227),(93,127558852665510),(95,122060489220301),(96,118431225203044805401133884715480045895684),(97,873787398823288983),(102,968380583385489559),(105,878301993499820183),(106,1044962121841500314),(107,963870386419851410),(114,1085496718316462281),(117,9371999958213174616116),(121,7018411948854286449054533474811925),(122,1558297154291458074),(123,1148545463832142019),(127,1044962120969011358),(130,27985240141),(131,6288161064911564122943093981503547),(133,129660688624812113319378964),(134,10805797016),(136,1144013269855313977),(137,8670969634170376544442),(138,62266468922716128655122568),(139,72543740459097964609487020),(140,114859538418587579156234299),(143,210015244001311),(144,122060220735669),(148,810731503931039768),(149,175926021652497),(152,77077876491556762013655195),(153,1035926878462722105),(154,1148544913472184495),(157,1121523314298626201),(161,193132549993065123368197554182),(163,8560329692229160845480),(164,12147146769),(169,69826371092542),(177,10773132750418941878306),(179,72846340749793457857699976),(180,14362935448),(181,8634040106776013971567),(182,98967590576290),(184,1441185969377484841),(186,1612358492499599401),(190,10846928735012546469922),(191,10847144907794660253730),(192,70124486727690471777525896),(195,72846340749794557503545480),(196,8855495628301308387532),(198,1058473471284469929),(199,140203236450487),(200,136904768299161),(201,8560329690579020873890),(202,109963645739066),(207,1333096279584350215),(209,1333096279584350225),(210,574461911299320603914576052360),(212,8855509141299213754572),(216,508940846713208877),(219,136904768413877),(222,50581226299412),(223,5172593874693108241112054520823966),(224,206722548793465),(225,8080606256072827879579),(226,1058459173606678686),(227,756688304107593752),(228,1071985917487964323),(229,25233924151),(234,1071985916615540892),(235,50581293408276),(237,1071985916615409820),(238,9408663732542290206870),(240,3568263526443546791099684667418792828747341842),(241,233653805047855),(242,8523751527),(244,777516413555760094552778883098),(245,792342078148995617089089142843),(246,1396176911138742319),(248,1035930181091246106),(250,631424382107316163431516979320),(254,113262516822174),(260,62129319673903),(261,927837192025522216),(262,62129789435949),(264,14362288145),(265,579387977797812130688010534940),(267,131404995747998),(281,8486488679885015285813),(282,1058467972921122988),(288,11437553315291882373142),(289,1751954682080706564),(290,3959873562),(291,792354167407191767778211627062),(295,139651399745662),(296,3210012724991399206937),(301,127008492937423),(305,114861309306018658494799970),(309,32989107363876),(310,11437553339482950262837),(322,16644751512),(332,1720444884026613839),(340,968380583385440407),(342,1630365194696581194),(353,1720444884227678255),(362,139650796044470),(363,11585127268431583174682),(364,115763502485010223566151792),(365,8191322755908301471890),(371,175925887434769),(372,1711563576638349353),(382,15237289858851003482134),(386,14094366414690983952478),(387,10921287699797215879185),(388,13691822274),(392,15348659413069381165109),(393,98966247514167),(394,1044962120968954014),(400,999917327796682905),(405,2555858464789129534723152861593606),(406,1080990364607701016),(407,117659958976566),(409,27985068067),(410,6912581673),(412,100066833408057),(413,1148538315932819657),(415,927844339253755958),(416,792358398130862429334059581496),(417,126455917600820),(418,1044945627757691016),(425,14094708658021329199135),(430,1148548761762848943),(434,1080990368768450646),(440,1071985918628880557),(442,970579147049783329211019296774),(443,139650191056955),(444,113812272791734),(446,1067475172176011466),(449,1144042955796766823),(450,202317723590735),(452,8855473100950074122326),(459,69826370846780),(466,1513254010252525640),(470,963883581633183830),(473,1144051207032856634),(474,7010587002960048496790),(476,14647124667723489001476),(480,3088487),(481,1148547112294113455),(482,139651399532613),(486,93700901641122298884218921),(489,1715931938080702534),(497,1117005968963780728),(503,136353803739161),(511,3088443),(516,1148518520964989081),(526,3449189),(533,1396185707231764518),(545,1053942376886517823),(546,9408897943914652590239),(547,999917328602087577),(548,6936804533563641110676),(549,136351522422845),(551,1004403882242261128),(552,9408825884121323061434),(553,8855491107653075984456),(562,1042464293988116446056898674692),(572,572011034584735769),(573,1053942376483864633),(574,122060488286283),(579,9408879922918737649830),(590,434201),(591,139652339269758),(596,126039372185925046346989642),(598,631414105167812169922371592328),(602,132507057873052),(605,62129789435952),(618,93700606493219322716291184),(627,131955757875312),(640,1896151796927103074),(641,1711412393856794628),(643,190221619118106),(648,202317723713553),(651,6577340469),(654,72846562344937562890952873),(656,3800470677031586553897),(658,117660227665978),(665,6577340475),(669,115461271264321231934701630),(670,6577381435),(671,1148547113099706558),(672,14362935417),(673,1144050657008746559),(679,14351864145614343290884),(681,14499438098204019703812),(682,1769969080590188548),(683,14647012050793696116740),(684,136902687924377),(685,15089787958356128956422),(687,3449209),(688,3481897),(689,3547457),(690,25501802541),(691,14315015698961427202052),(692,14499483139698522718212),(693,14094708658021329199151),(695,1121527164602491046),(696,14351918195407746891782),(697,1058467972921122975),(698,14610172612439680614406),(699,6577340476),(700,28253634642),(701,235235811468354868127023104006),(702,1396163717200535577),(703,3383643),(705,1085496718383702182),(706,3416379),(707,115461787800176897257627742),(709,3219749),(710,1541591888941272553707278082113540),(711,25504284770),(712,3959857177),(713,3186983),(715,14647174186978827886626),(716,3350823),(719,3449129),(720,25502122043),(721,3186987),(722,3219755),(723,109963377582134),(724,195719982391341),(726,9408897943914652590243),(728,3416373),(729,3449141),(730,7932671942936670699575),(731,4464391319804625338390),(733,3449143),(734,109963377303606),(735,3383611),(736,27985199186),(737,3219787),(738,927843789497942074),(744,12961514535936590303655315639092953092),(745,927851486079336520),(746,3187019),(747,1715941283325239351),(751,628946083992472056263110000700),(753,3449173),(754,3383639),(755,927837191354384408),(756,117572721930475793989894150),(757,1396149973036736534),(758,210015244394575),(759,98967321255991),(760,8634076146023695663258),(761,25300885577),(762,202317723467817),(763,3481957),(764,414364154758340628),(766,197370860912702),(767,3481959),(768,1144046262183968822),(769,3416427),(771,3481963),(773,120960977428639),(775,28253503523),(778,3481969),(781,27716763730),(782,208922109239450),(783,1116999371088609400),(784,999919527357005975),(785,8486502193434623279290),(786,195719982325801),(789,115464222261395501860978719),(790,9371981917426386534526),(796,7932671942936603590711),(797,136904701452472),(802,23891075107),(803,93094003535909572592468022),(807,1724948479962685481),(810,3416117),(814,3758530580),(815,3691421716),(817,7748194932568920649095976520384518),(819,136904701313193),(821,169328549208084),(823,9187311813598091051032),(825,1396163716932083743),(829,1071983717927633042),(831,1144050660901961848),(834,117659824365620),(836,32989107363860),(838,100065759141929),(840,100066833662009),(842,131955757621360),(844,1720444882952609847),(846,1720477324451766366),(848,1396185709312139289),(850,1144042956669026372),(852,62129789427753),(856,210015244501051),(860,13577884594529976844312),(862,62126366842921),(864,127558851878951),(866,1396185707164639270),(868,1441214007125401641),(870,1387141674270367769),(874,32439351549972),(876,981897980142665818),(880,6577414212),(882,11437553315291949621286),(884,113261375971486),(886,1071983718733037726),(965,100067638714425),(967,70125113957521374682841241),(968,1040442027928903849),(969,118210789040281),(970,128657222738026),(971,3121509),(972,23891632196),(973,14462598659850004201478),(976,127008492937417),(977,3113013),(978,1720444884026351671),(981,3383607),(983,170849024859902946555495235588),(985,24696987665),(986,6577422409),(987,8855491124149307170868),(988,15705358435),(991,14832672962),(992,199018987479114),(993,199018987479082),(994,6577414217),(995,23891599396),(998,572007186294095925),(999,96716353217666192903561253),(1000,115459278781731209726378008),(1001,1040449724912836774),(1004,109963646017594),(1005,1148538315932745878),(1006,3088753),(1007,3088743),(1008,3383679),(1010,136904768397481),(1011,8781695141206379839646),(1012,15348659413069381173303),(1013,3416445),(1014,3121529),(1015,210015244378174),(1016,136902688022697),(1017,991285),(1018,544992184458739750),(1019,1396148323836420134),(1021,572023679438274616),(1022,118210520432786),(1023,1040453574143320214),(1025,3416421),(1026,14698602646),(1028,3113019),(1029,1071984270166909129),(1030,1071984270166646953),(1031,1441182670305599513),(1032,136351656124469),(1033,414364154825449492),(1034,1085498367583789254),(1035,414364154825449508),(1039,136904768397465),(1040,210015244501047),(1041,3440693),(1042,3137917),(1044,208922645790822),(1045,1035941175671111782),(1047,70126220762173494508462216),(1048,1663173),(1049,2924636),(1050,6577422404),(1051,169328817643545),(1052,25502122037),(1053,4685968424769855873062),(1054,23891558477),(1056,1396148323836420118),(1058,195719647043657),(1059,70126220762172394527023240),(1061,2924604),(1063,23891632164),(1064,1044962120432017571),(1066,1720444884228071518),(1067,8892393620597372223599),(1068,202317723713577),(1070,100065961246871),(1071,136904768413849),(1073,10920981429183024775176),(1074,11363464596172608708628),(1076,1612349146650828835),(1077,210015244574767),(1079,3449191),(1081,11363464596172608667673),(1082,572008833481105446),(1083,1720444884227645487),(1084,14462675240287337824262),(1085,195719982391337),(1086,1612350796187099206),(1087,2547765),(1089,66526627987512),(1090,8120926264),(1093,1148548761561784510),(1094,25233924149),(1096,210015244632123),(1097,127008492937411),(1098,1071984270166532259),(1099,3023169),(1101,23891599433),(1103,96718751551104803404185641),(1104,1085498367852257482),(1107,8560226109437798326425),(1108,3088444),(1109,1896048432230342692),(1111,1062978720179642575),(1114,98967321780281),(1117,206716306628649),(1118,11437553315291949621270),(1119,3137857),(1124,122060220588185),(1125,569483248557709473859642834972),(1128,136904701288617),(1130,69822679785494),(1131,195717633581097),(1134,128657222557782),(1135,23891353636),(1136,62129789435945),(1137,136355146301539),(1138,127008023060630),(1139,1144016572148334655),(1140,139652339056723),(1141,1769960285570908164),(1142,1085498367583903945),(1143,9372026982009962094644),(1146,9150639029325103300719),(1149,25502113852),(1150,927840490963058740),(1151,25501851693),(1154,1144027566728003710),(1155,113261375897751),(1157,136905372786872),(1158,176480139853886),(1159,1720444884228071486),(1160,131954818097264),(1161,23891632201),(1162,122060220588191),(1163,28253708370),(1166,195720250826793),(1168,14056842373115293614154),(1169,1896048432230342697),(1170,27984879669),(1171,3959857193),(1173,1342130966160039973),(1174,9187518980837935972488),(1176,28253265961),(1177,72845197051658138817970329),(1178,544997684701429816),(1181,25569280068),(1183,1085495067035615368),(1184,25569280082),(1185,8120664120),(1188,136902688047273),(1189,2629692),(1190,34088887451696),(1191,1720444882751512631),(1194,120410953146521),(1195,1148547112294277310),(1197,1720444882751512638),(1201,3113005),(1205,1396149973036736550),(1206,66527634686008),(1207,2916357),(1208,927841590474686518),(1211,23891599428),(1212,102266795696182),(1213,963883581633183865),(1216,434217),(1217,1715905546915610656),(1220,3113051),(1221,11806195463340117188633),(1226,11437526295343385591830),(1228,8191340768108593004690),(1229,860289795624386711),(1230,837768498012176421),(1231,6577422418),(1232,1396148323769294870),(1236,117659825012788),(1237,208919693000756),(1238,3416123),(1239,69825297350715),(1240,8523595835),(1242,98966247645236),(1244,8523726907),(1246,1144046262183952436),(1247,69825297350711),(1248,109963243364404),(1249,117659824758836),(1250,98966248038452),(1251,1441214007326736429),(1252,8120655928),(1255,1148544913472209071),(1257,210563859537958),(1259,2629691),(1260,8120655927),(1261,1144046254264148023),(1262,9408956492909435535480),(1263,27985150011),(1264,118780614642323914401824772),(1267,100065759666233),(1268,136902688039081),(1272,1148548761762881719),(1273,544996034964029478),(1275,1085498917339250839),(1276,1076489519061254295),(1278,126458467762269),(1279,1071983719337189542),(1280,1441185969377550368),(1281,13423018105),(1282,1040449724778561682),(1284,1080963973643755579),(1295,117660227100730),(1298,62126568153129),(1300,14362542201),(1301,1040449722295435410),(1304,102264782921786),(1306,206720401080441),(1307,208924256452734),(1312,128656283213930),(1313,74962256289192570508345464),(1315,572015983461023806),(1317,139652339662974),(1322,140202431144134),(1323,14429995195),(1324,1080992568865448047),(1329,8781713157804248031390),(1330,837769594772381754),(1332,1035930177400258623),(1333,8855274923878597517424),(1334,120960977658058),(1336,102266661478458),(1337,12483723325),(1339,206722548695161),(1340,117660227412026),(1341,69826371092539),(1350,1144046258962169919),(1352,9150639029328660070468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474933,get4 s2474933 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474933 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7de1c982f10be1 0x7ee408878b0e59 0x1dec22c83d30a51 0x1b0c0d186be844f) (w 0x9bc01d81868347 0x8a60fb840c830f 0x14fa083c1070e9d 0xa2603b807b062a)) (q (w 0x462145c22300e5 0x1fac2c28119852e 0xa2c17883dc851b 0x7dc1ee428b9332) (w 0xbfc3ae41f7881a 0x2ee0c280ba851f 0x121a148c3e90d3d 0x276439d42938316))) (q (q (w 0x255c2b9833e8537 0x1bb2155c2390592 0xb4629f84f105a2 0xf7216dc00d05b5) (w 0x1142175c9f10736 0x1e419381bf06ae 0x22bc1be8188837f 0x1cd20c4c2d106be)) (q (w 0xbbe1f4874513b2 0x2024179c45b1281 0x1e043b4874f075e 0x4d427e835d05de) (w 0x86c39143038862 0x72c31487eb0f46 0xc2e17783e90e6a 0x86c28088230e59)))) (q (q (q (w 0xc2c3c0877b08c2 0x14cc3a7430f8606 0x1dec1d78461061e 0xc0c18587810ed2) (w 0x14aa187c2210617 0x18a43f5880914e2 0x8cc39641c18382 0xc2c18782190382)) (q (w 0x157c0e541c18606 0x1ce410d88290c7a 0x1e2a181c431026a 0x17fc31785230436) (w 0x2954186830310fa 0x1f7c0e543038382 0x1cf4230830b88ee 0x222c26083030ef2))) (q (q (w 0x7041658a55061a 0xc0e2a48431026a 0x1cec3bb87b90615 0x130452a830d0606) (w 0x10c416581351116 0xa5c38f43038382 0x10c408c874c8617 0x10c4449805c8233)) (q (w 0x8a452a405d80f6 0x7c621881f101ce 0x14a41a5840f14d9 0x2952114c7eb0952) (w 0x8a42fd887d061a 0x4620f8c1f108c2 0x1d3450487eb0b0a 0x8a605b88048233))))) (q (q (q (q (w 0x96408c85b91082 0x1d2a08cc74d0e7a 0x17408c81f10536 0x1760e085490606) (w 0x174112828b0442 0x1760e080770862 0x7c6295821b0895 0x89a0fbc43103ed)) (q (w 0x29b42078a55061a 0x118430384a70696 0x222c3bd863f0982 0x10c4165813503e2) (w 0x4d60e0805d0f02 0x894156834b1331 0x181c16789cf0ef6 0x2024122863f0e7e))) (q (q (w 0x7dc07381350e9e 0x70402e87810f0a 0x17603b84310a92 0x180c294847d0559) (w 0xb9209ac4310fd6 0x5ce10781730286 0x18720e0c32714a9 0x22120f8c0fb0862)) (q (w 0x182c207821b0f16 0x25ec07d8a290812 0x140c2fa422780ba 0x25b41e388848517) (w 0x1e541f4873504b2 0x89c21884fb13e2 0x148c3f685028537 0x88439a42ad926a)))) (q (q (q (w 0x1d9c1f882ad04b2 0x15241f486690712 0x1e5414d82270702 0x1c8c10c8734844f) (w 0x157c291826104b2 0x1d1414b852b0c7a 0x1d5a113c22707d2 0x18f443783f110fa)) (q (w 0xc6c536840f0a52 0xa6e52a830d0726 0x2442156c43105d5 0xc6c0e085490536) (w 0x7dc07d82db14aa 0xa6e113843100ba 0x6fc16d812f1009 0x188a0dfc1f70862))) (q (q (w 0x4c416d84310676 0x152421881bf05d7 0x89c02e829b03ee 0x148c2f98758837f) (w 0x1ddc52a847b0636 0x3ec16d81c1055a 0x290214dc1f70862 0xa6c17584310f42)) (q (w 0x152411381f7037e 0x98a0dfc05d0862 0x10c414642278862 0xa36489875c84c7) (w 0xf8c3c082f303e1 0x1da41d781bf00ba 0xebc48b41f1837e 0x1e04404863d0ed2)))))) (q (q (q (q (q (w 0x6fc0f8874f037e 0x914111873e83e3 0x3ec3ed874f140a 0x39c098812f01f2) (w 0x10c42a481f103ee 0x17602e81bf07c6 0x125407cc3e70eb9 0x4c60df80fb8ed2)) (q (w 0x5c411e80090181 0x184c2dc8417082a 0x15e42e0899f0b96 0x19f422d8255075e) (w 0x1e141c086e70d66 0x151415787810a92 0x1c64218805d09f6 0x4c4060c1bf0e7e))) (q (q (w 0x352098c1bf0ed2 0xde40df861f01fa 0x3dc21884fb0a8a 0x2ec06040d580ba) (w 0x6fc3b4813101aa 0xa4c14640bb80ba 0x47408181428183 0xa0413f81b501ab)) (q (w 0x83c16f82e304ca 0x16fc2b180c10e32 0x18f431b8643083a 0xb243a782971012) (w 0x13ec2a282af0176 0xe0437386b30862 0x1e042a4878500ba 0x18f411340bb837e)))) (q (q (q (w 0x11841d785790c0a 0x1da405d877b0986 0x6fc3c085490f0a 0x4d42fd887c8177) (w 0x29540e0830d0ef6 0x1e042a4878500ba 0x25ea02ec0bb037e 0x241c00680370fb6)) (q (w 0xf0c2d684450022 0xfa44ec87448177 0x306197805d0176 0x276421887a10fb1) (w 0x3043d085a70176 0x1a52060c05d0862 0x24c0f040f78232 0x1ac13f828102a2))) (q (q (w 0xac40d887f71082 0x18a42c28a79052e 0x18c42b186270f56 0x129419782590a46) (w 0x17140648a308127 0x8f4157888b09f2 0x189c3d58259016e 0x24c40282590a46)) (q (w 0x16e207ec0bb07f2 0x3f4158884104c6 0x24c40280b704b2 0xc207ec3f90176) (w 0x6bc0d580c502ca 0x40e125878b13ce 0x101c314840f13bd 0x10c4064812f146a))))) (q (q (q (q (w 0x91c08185228233 0x7cc4d685c90c52 0x13e444582af03fa 0x1cc414b8119120e) (w 0x2014310836101fa 0x10c400183f90126 0x30407b85490176 0x24e2a4805d0176)) (q (w 0x2ee21883c30555 0x30629f82cf05a1 0x1c8a07bc4f906b9 0x272413083e90432) (w 0x17404980bb14f2 0x201406882da8177 0x2ec068c43101ee 0x70a049c05d0126))) (q (q (w 0x72411a840d06e2 0x2ee1af84f70862 0x10c44ab818905a5 0x1ee03d80bb00f2) (w 0x17404980bb14f1 0x15041d388a681fb 0x2fc53b8a290612 0x10c400189570226)) (q (w 0x1ec07e83ff0176 0x1ee02e80930a92 0x2ec03d8431009d 0x13e02e809306be) (w 0x13c02e83c303e9 0x16ac048800480f7 0x147c22e892b079e 0x11c4234827f029e)))) (q (q (q (w 0x10742f185bf081e 0x39c31e8637080e 0x125414782450a56 0x1acc33e84a50512) (w 0x1c6421881df052e 0xac44d685c90d92 0x1d3c2a4878500ba 0x3e2002c04f00f6)) (q (w 0x41c0d280938076 0x8cc2be872d0e06 0x2ee39f874f0ed2 0x694381803b0c45) (w 0x2dc420824b04ae 0x1400180bb100a 0x16e42e486c90e32 0x1dc27c8545135a))) (q (q (w 0x15243c2805d0862 0x13c03d874f0e7e 0x1602780fa8007 0x25ac33d821f0e59) (w 0x14241816f030a 0x16e4218853f0226 0x26b42e486c90e32 0x1cfc02e82b109e2)) (q (w 0x1ec3a785490f0a 0x14fc4cd8805009e 0xc03d805d0862 0x1acc33e8094800b) (w 0x1304106877b0dce 0x1de08d82970f0a 0x1c0c3b480930959 0x4b42dc857d020e))))))) (q (q (q (q (q (q (w 0x1cb403b8545135a 0x1d3c39f87690466 0x290c218800307c6 0x1524027807b000a) (w 0x1de12b8702800b 0x2dc06485b91082 0xf8c002880504c6 0x1d3c39f82b10006)) (q (w 0x1cb2001c04f00f6 0x30406882330432 0x1ec02e84310006 0x15240d44003809e) (w 0x17400184f7017e 0x10aa001c5470862 0x16ec2b1822d0f9e 0x20e441186430b66))) (q (q (w 0x2682002c29f0576 0x20dc2d787ab0452 0x1c140098751052a 0x17e2027c72f0e82) (w 0x2b43ba829f0822 0x9c43a0827b0e0a 0x1daa02ec2770e5e 0x1d4414a8251009e)) (q (w 0x1cbc3a0827b0e0a 0x17400988e704ee 0x199c04d404f84e2 0x9ec333405d809e) (w 0x5940c181ac80f7 0x1daa049c03301ae 0xc6c1a2409586ca 0x5940c0800f0126)))) (q (q (q (w 0xebc3b04093802e 0x81c2e840bb8762 0x163205fc2df05c2 0x143432281d10332) (w 0x16cc41b40c18f8e 0x235c03d871a81a3 0xcc41e2889b0efa 0x35e20e83f30e0a)) (q (w 0x35e06b83f10f11 0x2a3439585eb0e79 0x3ee09b83dc81f3 0x299207ec2bb0e6d) (w 0x2ea081c8e706ee 0x1dd2083c8e90006 0x1f8434e41138142 0x1fac3f441198c6e))) (q (q (w 0x14a43cb88d68237 0x3d41c58354823b 0x600080910a0e 0x3d61a784d7094d) (w 0x27da097c39b068d 0x4c647288ed0192 0x87404f8a0501f5 0x4dc1f0409f8432)) (q (w 0x3fa07dc03501fe 0xca09ac3db026e 0xce06480c500be 0x3240628093006d) (w 0x1a02fc03b04ea 0x120424287a103fe 0x1e18f8345002e 0x341f487fd0759))))) (q (q (q (q (w 0x5e1f1800f0022 0x44006800f0ff9 0x31624b893e8127 0xdc1f383450ba5) (w 0x3404983ad0062 0x16720a1c00f0022 0x5dc22c819b0046 0x50c248882b02be)) (q (w 0x25c447e820b041e 0x92c139827904f6 0x31400c83eb0bce 0x24c1d683e70ba6) (w 0x440188037002e 0xb920a1c00f001a 0x108415d8821117e 0x83c36c890504aa))) (q (q (w 0x25c404d85470416 0x4f410c808b0276 0x640a180e3022a 0xfac2e985e7018a) (w 0x1ba404983ad07ce 0x3401b8031120e 0x3600b800f0022 0x3e1d58499068d)) (q (w 0x32008c0590ad1 0x6603a807300e2 0x7a2018c3f30e85 0xde2d2855301e2) (w 0x1c629a81ef0a71 0x11d40bc83b90c35 0x17a039c7ab0482 0xec44cf405f862e)))) (q (q (q (w 0x3e01d800e80eb 0x14a4045c36d0be9 0x15a4306810509c2 0x24e3f5879b0ab6) (w 0x31627784ed0019 0x160a082c4110ee9 0x175a08ac18b091e 0x28aa09ec5290842)) (q (w 0xfcc3ae4143843a 0x50a0a7ca030e06 0xd407f409f813e 0xa1410f809e806b) (w 0x1c1426286fe813f 0xf8409a83dc81ff 0xc9407d83dc826b 0x1e2453d874e81f7))) (q (q (w 0x73c01b879a8287 0x243c140827f024a 0x3201bc2c30fde 0x1d5a0a8c2cd0596) (w 0x3020b8c75b03ca 0xa7c43940c18b52 0x62606b875e8307 0x6662a982f90ad1)) (q (w 0x1c8c2108411137d 0x66e392872f0e3a 0x18f44e380550021 0x248429440118b96) (w 0x13a4275800c834b 0x10ec21e800c8353 0x87410f80188357 0x1e841ce8134835b)))))) (q (q (q (q (q (w 0x1db209ac491063e 0x1cca0d7c7630842 0x1d120d8c6f307e6 0xec43b641b5832a) (w 0x87c5028192837f 0x6143e941938432 0x13dc27c800c830b 0x70e22c87c48383)) (q (w 0x72612f82650e0d 0x71e0e481c70de1 0x5c20e7c32d0e09 0x238438341d187e6) (w 0x1c020efc72b0616 0x97400241e187e6 0x7a62a3877c800b 0x208a08ec2ff0239))) (q (q (w 0x7c63af81ef81ae 0x199a0f9c5470f0d 0xc02e41f584e2 0x64e10e819280bb) (w 0x24b441781d902d9 0x4d609a880a82db 0xc4c379825f0e39 0x124c138816c83b3)) (q (w 0x7de425847082db 0x1e4c11282231409 0x208c14f88aa83fb 0x16d2103c15f03ff) (w 0x276c126820b853e 0x7f439e872b0f0e 0x95408d8528841b 0x1d3208dc8d10e2e)))) (q (q (q (w 0x10443b880130c72 0x1cf44ed82550236 0x234438b878703fa 0x1caa009c547041a) (w 0x1caa08dc63d0f46 0xf5429c420d8276 0x217c54682d901f2 0x46c2dd84910ab2)) (q (w 0xf9c3ad820d0456 0x151c3c380130ece 0xa0406a82e08027 0x137426f85850b96) (w 0x5dc41d85b90b76 0x1abc39e84d504aa 0xad438b87790dc6 0x4c06c82190e9a))) (q (q (w 0x1d34034872b052e 0x46e11080f983e6 0x1caa103c255040d 0x1cf407c82070436) (w 0x25aa07cc11b0e2e 0xd34079411b90fe 0x3e62ac80f881e7 0x14e43b3841f1191)) (q (w 0x1cf431b87e10f9a 0x20e431e85bb04da 0x1dc41d887790822 0x8363c380130136) (w 0x83415a82210e99 0x18f42dd826d0e7a 0x10441d887791072 0x1e1c009809b0ee2))))) (q (q (q (q (w 0x83410c872a841b 0x29ec0398636843b 0x137c2ba40738b42 0x86c3a68a7b00e6) (w 0x108c21283df016e 0x1b8c3578679083e 0xf9c3b3820d0e56 0x87439e87790f0e)) (q (w 0x1d6c04d87710822 0x1d32039c01301f2 0x1cac03989af0436 0x26c3b88411041a) (w 0x4e2a387870026 0x1ce00684f30fcd 0x3e611282230031 0x139a039c18d00e5))) (q (q (w 0x7ac3a1420d8026 0x1c9436a874683d7 0x1cac24e8700843b 0x4c380421f8026) (w 0x95c05681d6844b 0x5600a810083af 0x62058c0b10031 0x1e4407c4019819e)) (q (w 0x3d623080f4819f 0x177a080c25f0305 0x13406041838a62 0x2fe13280be8183) (w 0x27e20b9c25502e5 0x56c0cc4137826e 0x6662aa846b08d2 0x8c2011c51f0045)))) (q (q (q (w 0xaf429b42278156 0x1244003422989a6 0x237a003c7f1007a 0x79c2b8403d82ba) (w 0xfac3a241e7871e 0x56c0118332845b 0x1d242a383b28047 0x8ce1f387448463)) (q (w 0x46a11ac3f30de9 0x1e3a120c7310206 0x14dc327870b04f6 0x55437a84830982) (w 0x46c0ff849d02de 0x8c43988103049a 0x1d1c00187510e3e 0x10b41ee411b8822))) (q (q (w 0x267408041ff863e 0x208c38f85b3048f 0x46c42f86f513d2 0x208a08dc1950e3e) (w 0x3e439881030132 0x10443a38805016e 0x46c3a2854701f6 0x1c7a04cc71f0462)) (q (w 0x264249870b1302 0xc940d640998462 0x1d1c08dc42d07ba 0x8c404c81b50822) (w 0x1d1c0ff822c832b 0x65409d86f50822 0xb9204cc2310132 0x1fa20cac2b9027e)))))))) (q (q (q (q (q (q (q (w 0x8e42a387510206 0x5fc12041b5849a 0x15542a380090b2a 0x18540da8a1f0af2) (w 0x1fac055815b0b76 0x6f440b863d0c7e 0x29cc12687a31302 0x8c423986610d2e)) (q (w 0x8e42a5874d0132 0x207c38f41b58456 0x8b629281b5836a 0x75c38f80070061) (w 0x8b437a80990462 0xfcc0b94031836a 0xd4c1c2842b0016 0x16ec30a87e10ac6))) (q (q (w 0x18fc31b8643137e 0x1b2c34b85290c7a 0x95424887430132 0xc4249870b041e) (w 0x1d442a5874d0462 0x2e11c85470206 0x1cc411881fd0465 0xc63a182350016)) (q (w 0x1c7a0b9c2730c75 0x12444f481b7048e 0x1cc401881730dea 0x18f42d982310016) (w 0x23ea005c0990a52 0x10940464031853e 0x2661298352811b 0xca0dac9890edd)))) (q (q (q (w 0xd2019c325064e 0x75e1f083dd0192 0x32116c3a9068d 0x2a118c4350872) (w 0x260c29642338142 0x90615f862a846b 0x5a123c4391229 0x2c40a281650302)) (q (w 0xec02f80e101c6 0x1c8200bc3170636 0x19ba02fc70d1302 0x9ec38482791302) (w 0x35414040e181b2 0xb7c17181c902cb 0x77c15a820f09a2 0x16fc2b182c314e6))) (q (q (w 0x1a3c31b86430fc2 0x29ac03487070d86 0x60600588090016 0x7f453981c7113d) (w 0x1cac29889bd0e0e 0x726321856304fa 0x1c1c0e486c90e39 0x72632185630e56)) (q (w 0x77e39281ff1381 0x1bea0e4c1c91011 0x10442d04251815a 0x133c1ba42578eda) (w 0x9c622783de84c7 0x158c32387e90681 0x18f432187eb0b66 0x2c0818a731012))))) (q (q (q (q (w 0x295a139c24b0026 0xaec105427d81f6 0x1be03787288417 0x794105827d0e4d) (w 0xa3613e862c8513 0x92c146828901c1 0x217c009819104e6 0x21d2139c5470a4e)) (q (w 0x27e4244828982de 0xf741f0841f0872 0xa361258a57064a 0x1be105806f0e0d) (w 0x1284009828d0576 0x1c6a146c24b04e6 0x151c39782939302 0xa5414680e0852b))) (q (q (w 0x38613984a103fa 0xa3638489810e39 0x224c244841f0511 0x1bc52b89f9064a) (w 0x32414685ef0576 0x4c14a80e104e2 0x9cc25081fd0082 0x38603481c880df)) (q (w 0x3843978a250e35 0x151c037800b0206 0x9cc25081fd0026 0x202406b863c80df) (w 0x93410540e18ebe 0x622070c00b01c2 0x26b431e86490a76 0x85c0fc84b31012)))) (q (q (q (w 0x69c0068249055e 0x9c4036841f086a 0x91c06587931192 0x26f413d80e10c02) (w 0x151c139806f0926 0x19544de40e18016 0x9cc03784930a8e 0x180412682bb0fd2)) (q (w 0x124c4de80e10442 0x7c42a3827300de 0x151c0378493137a 0x275c16f406f84e6) (w 0x22f405b827081c3 0x40c14b80e08313 0x18f42dd818881c3 0x38410787091012))) (q (q (w 0x124c00580130a8e 0x278423440e183fa 0x134c20e879b0af6 0x26e431e812509a2) (w 0x202412282ff1362 0x1c3432b86bf0d16 0x594171418984aa 0x134426985bf0ac6)) (q (w 0x202425d86370c86 0x25e43638693041e 0xf4407081890e12 0x104005801301b2) (w 0x151c0fe81030926 0x106037881f04f2 0x1043a086bd0e35 0x4c2a3849303fa)))))) (q (q (q (q (q (w 0x106005806f103e 0xe5c26589fd0f69 0xda070c2b5052e 0x60c0fb87e10b7e) (w 0xbfc22f845d0c6e 0x1b6c3b6825713fa 0xe5c26586a70ce2 0x5c415a829701c2)) (q (w 0x1bc10c809b0026 0x1dd201bc00b0082 0x3863af877d0386 0x151c020809b006e) (w 0xdc10d806e806f 0x7944c08712806f 0x1be16e852a8083 0xa620b2c4951019))) (q (q (w 0x60e04685710bd2 0xf741f0843901a5 0x12441e286a481a7 0x6263c383830efa) (w 0x1dd431f80a1146d 0x1e0c48984110bee 0x12440c481a78ebe 0x6263c383830efa)) (q (w 0x124452c84c303d1 0x7c62a387828387 0x7cc2488a590386 0x7ca0e1c49114b2) (w 0x151c1c141f794b2 0x7f452c81e883fb 0xcdc2fa41e983ee 0x14a431f861503ef)))) (q (q (q (w 0x11a20fec45b106a 0x18fc20e861503ee 0x1d620fbc45b0c7a 0x3b4201420b866e) (w 0x1e6c2ec855506aa 0x1aac04682130ab6 0x117428f86df0cea 0x104c0468212842f)) (q (w 0x11a4238815d042e 0x15fc2fa83a30416 0x18dc20e86150fc2 0x1e0c3ac863d0c7e) (w 0x134c0da877f0a8e 0x1c543b7878309a2 0x1d7a0dac5470efe 0x1dd44c4854703ee))) (q (q (w 0x124c0da84c50e36 0x7de0f485470386 0x50407680a50215 0x159c2ab82a30826) (w 0x55c0ae82f70aea 0x1e64422808d0306 0x190420e87e1109e 0x13644c4863d0c6e)) (q (w 0x1c5c3b8878709b6 0x19e437182250eb6 0x6d422d81f70d5e 0x7a42a381c30926) (w 0x3b61f98758814b 0x3b437f803702d5 0xc0e1877f0f06 0xfcc11240ed814a))))) (q (q (q (q (w 0x3b426281c30eb6 0x29605280030312 0x3b63b884c50edd 0x2b432f81f50e75) (w 0x3fc2628a590e2a 0x14c447789810a62 0x440ca879a8217 0x506132820f0b96)) (q (w 0x10843ac80070ec9 0x105407689bf07e6 0x271c00582130142 0x83c0ca86c9101e) (w 0x14c407f844304ca 0x42c39d84d309a2 0x8ca076ca59098a 0x109405c876f117a))) (q (q (w 0x2e44b182128173 0x1f8402a8059060a 0x3b42e485c70fd6 0x1cec22181410b76) (w 0x19d435584d109a6 0x14c407f82650dbe 0x29408581b7098a 0x154468871480ab)) (q (w 0x1562628a590216 0x16602a80a50321 0x29440f898111dd 0x16438a80550a62) (w 0xfcc2294055898a 0x8940098a59000e 0xfac3b3405980aa 0x87c02a822500b2)))) (q (q (q (w 0x1660f9805580aa 0x7f205cc05503e1 0x13c38d875f034e 0x202c02c80550172) (w 0x151c05281e90982 0xa4a027c0a50a4e 0x151c3a0854703ea 0x28dc20881128173)) (q (w 0x2e40db872e81db 0x1543a081e9014a 0x11942bc40b98a8e 0x1e6c34086b7020e) (w 0x18f434485bb0ce6 0x1adc3d1829f049a 0x3fe2a3876b0dd6 0xbd41d080390691))) (q (q (w 0x20d43af851310c6 0x167c2a383e708b6 0x83c31f86150c7a 0x1dd4208848302de) (w 0x954364800b0142 0x7a43c180b90ed6 0x13c26080a500b2 0x190c2b1854700aa)) (q (w 0xe4468871a8073 0x131c05c80ff0e5e 0x7a402787830992 0xe62a3805500b2) (w 0xe4027c0ed0a51 0x2d201cc0550a8e 0x18f420e87831292 0xe404e8277009e))))))) (q (q (q (q (q (q (w 0x156027863f0c2a 0x34202cc0d70e5d 0x2763978705053e 0x27448e85590e35) (w 0x18f420e80590ebe 0x1e0c02a872f009e 0x3442ac8704809f 0x4ec003849e80ab)) (q (w 0xa0a003c2930e5e 0x15a40dd82b301d2 0x176c2ee85a30ae2 0x144c0ab836b074a) (w 0x16fc3e3862508d2 0x18dc266841d0c2a 0x1aa4104863d0c7e 0x116400582971012))) (q (q (w 0x13c252821b041e 0x1bac38d83310f0e 0xa4c39786b70d02 0x1e003877d0a96) (w 0x14240038037049e 0x1e1a003c0071496 0x6b2003c0070a96 0x1dba027c219028e)) (q (w 0x20944c440598822 0xf3c0488554813b 0xbec1aa4091906a 0x1e6c2e1809106d2) (w 0x14e403884d10246 0x1f8431e85e30a6a 0x1c620085290c6e 0x2960d286370afe)))) (q (q (q (w 0x2d60f289fd0a51 0x1a05cc1e5035d 0x6fc04840d183ca 0xe9418083670a0e) (w 0x134c2b8879b0bb6 0x18542bf88590bea 0x18f431f86370bc6 0x1a9c2128423016a)) (q (w 0x1c4c3b686710db6 0x26c19880d113fa 0x20cc41e4091800e 0x137c15e85fc81a3) (w 0x48403e40d782ea 0x2443b887790842 0x1f6003809b083e 0x10444d7821b0015))) (q (q (w 0x246003809b0ee2 0x1b6c35380a50169 0x6fc4fe876d0ce2 0x2d2052c4c50996) (w 0x29429a86490fd6 0x1c04d807d0122 0x1f4248804e80fb 0x24608c852880fb)) (q (w 0x1c4439289270e8d 0x2d622f861a814b 0x220a074c7dd0a25 0xfa43b040ed852e) (w 0x38604d80e081ff 0x1d7c46881ef0e5d 0x1cba070c00701c2 0x41e00380e10fe2))))) (q (q (q (q (w 0x1dd447d80550c79 0x1c083829f00ba 0x4dc1f0400781c2 0x1b4c192848907ba) (w 0x65c0d181ad07d2 0x20c03f81a102de 0x156291862f0ac2 0x68c2cf86130f65)) (q (w 0x154373848b0dc6 0xaec0a4405d832e 0x18642b182e501c3 0x1742a380070a26) (w 0x154373848b0dc6 0x1560418081010a 0x1b0a02ec2550291 0x154083c05d04ba))) (q (q (w 0x6840b7858280ab 0x42e291862f0ac2 0x185428886c10341 0x1fc2e585cd0b3e) (w 0x672089c0550106 0x4660af808300fe 0x15842e6825d05cd 0x160c0b78119053e)) (q (w 0x148a08cc6c300aa 0x24c430940e981d2 0x46437185130d86 0x4aa08cc083010a) (w 0x151c375811301c2 0x9c08c854b0dc6 0x154085402780aa 0x9c373826700fe)))) (q (q (q (w 0x144c37140558106 0x224317861500aa 0x9c3738083010a 0x1b5c1d885c0804f) (w 0x1b3c1f486d303fe 0x116c291862907e2 0x10c03180270426 0x114033804700ca)) (q (w 0x252c173405584ce 0x22614f825d00ff 0x386041808501d1 0x15f4369832501a5) (w 0x1aec0d686130b76 0x86c36582190d8e 0x64c1f786ce81a7 0xfdc36740e9809e))) (q (q (w 0x1b9c0cb80e9091a 0x3a407086e281d3 0x3a635d81070dce 0x1b8c01c80d30a1d) (w 0x20c04280e90a96 0x225c1724085804e 0x20c04082b10a22 0x9e448586e30072)) (q (w 0x1b1c04280550dce 0x9c10d82190d96 0x2243614027820e 0xc1c4654027804e) (w 0x19c0218047004e 0x1b0c0318065008a 0x9e04485cb0b3e 0xb9c14b821b0d95)))))) (q (q (q (q (q (w 0x17404486c3004e 0x1baa013c0890d86 0xfd435d40398a92 0x1b1c10c86c280ab) (w 0x4aa02ec25904c2 0x341da82af121a 0x107c21b84350dd6 0x1afc06582471192)) (q (w 0x84402a805d004e 0xb9415d803880ab 0x1b1c02e80830102 0x2dc3ff403980aa) (w 0x20602e80e080ab 0x148c31885630071 0xe604086e300ba 0x1b1c14f824d00fd))) (q (q (w 0x124c3f286c303ea 0xe437380270d7e 0x1bac0f286e2804f 0x9c46585470a96) (w 0x1140338043008e 0xe4373806300ca 0x152c0f286ae804f 0x1fd201cc5470d6e)) (q (w 0x1acc016802f04c2 0x86434940438072 0x1fd43598259008b 0x10c347802d005e) (w 0x166a01cc0390d66 0x1a4c43182bb05fa 0x1a3c40f81b70d1a 0xb4014802b1302)))) (q (q (q (w 0x1a4c46a868e8087 0x1a9c01581f511a2 0xfcc34340478072 0x10c24880370d36) (w 0x1adc35780470d16 0xe435385470a96 0x10c1f3869e8087 0x176431868a808f)) (q (w 0x12440db87a30d1d 0xe435380470d36 0x18dc3d140638c6e 0x1a4402e86ae80cb) (w 0x1a3c09d854b0fe2 0x1a6c016802900ca 0x166c01c86a7008e 0x152c034402980c6))) (q (q (w 0x1a5c362869303ea 0x1a8c09d80a10d1e 0xf641f584210d0e 0xb4015802f075e) (w 0x1a6c01485e50f56 0x1adc01c86a7008e 0xa6021869f0a8e 0xbe01483e90d65)) (q (w 0x10e24a831f03ad 0x10dc3d083f10d35 0xa435980390d4e 0x8fa017c02f0d3e) (w 0xbc35b802b0576 0x11401686270f56 0xac0cf868e8057 0x1acc291862f0ac2))))) (q (q (q (q (w 0xa435982670052 0x1a6c02182908057 0x1acc01c86a707e2 0xae015868b0052) (w 0x1acc01583f50d0d 0x215403840298052 0x14a431b87e10afe 0xa420883b1034a)) (q (w 0x1044442402b804e 0xbe24a8072805b 0x1d3c38c85210e7d 0x11628c82028073) (w 0x1dec22c80390ef5 0x1c3c00287348073 0x9c2b340058e46 0x1760138568808f))) (q (q (w 0x18e01480270ab5 0x19601380290ae1 0x19e01480270ae9 0x1c601480270f35) (w 0x155a039c0290a9d 0xa42aa407f8052 0x20e01488ea8103 0x90a042c02910f1)) (q (w 0xa42bd40898052 0xa402840b7804e 0x9c2c64051804e 0xa401380d481a7) (w 0xa401380be81ab 0xa401387ae817f 0x9c014832a81c3 0xa4013809281d3)))) (q (q (q (w 0x4601380108127 0x79a060c0270181 0x662083c0270052 0x98a085c0270052) (w 0x198a089c029004e 0x1dc2013c029004e 0xa604a84210172 0x1c9205cc65f0e45)) (q (w 0x4ba08cc723076e 0x7744ee41218722 0x35417041238196 0x4be13a84488257) (w 0x372083c107008d 0x14da061c1450186 0x152c3b840dd93a6 0x151c00381e5026f))) (q (q (w 0x87411087368277 0x1bec128825f0d9a 0x18f42d9829f0456 0x1db424981910f46) (w 0x234439241418276 0x4ee09d876d0282 0x1c20a0c22302d9 0xf9c3b0414789a2)) (q (w 0x152c03e80370eaa 0x83c4a641498276 0x4ec4c0871082af 0x1d520aec21b0e4a) (w 0x4ec03e416b87e6 0x4ec052816b0a12 0x52437d416b82ba 0x57409d80a502d6))))))))) (q (q (q (q (q (q (q (q (w 0x8b2052c547026e 0x7fc04d4137863a 0x526044846c8277 0x1bba0aec1f50135) (w 0x250441c416b9246 0x7c00d83ce82db 0x1fc42a5807c8037 0x124409a41758a8e)) (q (w 0x1044c08716826b 0x151c0038135137a 0x126c13e413582ea 0x180436681ce8307) (w 0xc420c4c9e90ab2 0x16cc0c441918576 0x26f441c829f0c7a 0x10442a381350306))) (q (q (w 0x152c0ba80a1014a 0x4040af870e826b 0x18f42d9816b07d6 0x1f2080c839053e) (w 0x1084015407d8fe2 0x18f42f1801b000a 0x1620883b10a52 0x284052801302e6)) (q (w 0x1c09a854b00fa 0x404395416b8a8e 0x8840024101838e 0x294208816b0202) (w 0x4d42a5807d0142 0x4020b5c547000e 0x5ac4de80410026 0x1f405080a50822)))) (q (q (q (w 0x151c00381350a96 0xcb40fa86f28083 0x1c21083eb1042 0x1b3439a41018a8e) (w 0x40404a86f903ea 0x66a080c547053e 0x5ae2a389bd03ea 0x5ac2ac81010149)) (q (w 0x18f431b85b30fc2 0x29420880410a52 0x4d42a5807d0142 0x1a400340418a8e) (w 0x164438041018016 0x35450040138026 0x1bcc16182450fde 0xcb40fa82b503b2))) (q (q (w 0x17242a380070b22 0x156400986550c92 0x1f4020800b0202 0x1b9438e40138a8e) (w 0x1c1c241815d02de 0x10842dd8157014a 0x26c431e824b0982 0x202415a85271372)) (q (w 0x26f439587230922 0x2c0038a730026 0x4e2a3807d0082 0xad40ec87e90e39) (w 0x7244de807b03ea 0x1c47d87eb0016 0x151c03e804114e6 0x1ee009813b014a))))) (q (q (q (q (w 0x7d420f88370fa1 0x151c00387a10086 0x1f8431e85b30312 0x1f453988fb0c6e) (w 0x4c09d80a50a8e 0x1ec034804100f6 0x151c020800b000e 0xfac39a40138a96)) (q (w 0x10620880ad037a 0x1be437982bb0f99 0x1c2020c9a90082 0x443f78229011a) (w 0x462f085e30fc2 0x1a1203dc1910361 0x152c0098721006e 0x13040b7856e80fb))) (q (q (w 0x1c8403e89b4826b 0x1fac03d407d8026 0x1c05287a30082 0x1972020c0130a8e) (w 0x1a203dc6f3015a 0x1ec11d87a5026a 0x40c32a85b90c92 0x10404d80a10016)) (q (w 0x1062a3800703b2 0x199c34e809b0051 0x40432a827b0c92 0x10401b8547000e) (w 0x161a034c01300fa 0x9ec3f086670052 0x2943d180050c6e 0x10401b80690142)))) (q (q (q (w 0x4c2a38007043e 0x602002c54b00fa 0x152c2a380070442 0xf9c1b24029800a) (w 0xdc01481f502e2 0x4c2a380070a96 0x7441964029800a 0x151c00381410083)) (q (w 0x4c014803f000a 0x1bc408e86ee800b 0x1044002802907e6 0x4c002805f014a) (w 0xa405081808053 0x152c2a38007000a 0x51406380e2800b 0xfe00981688053))) (q (q (w 0x24202fc54b0419 0x151c00384210436 0x1a60528411000a 0xf3c03dc08f0479) (w 0x442dd806700fe 0x1344212845f08ba 0x20d412a863d09a6 0x1c3c4c48153137e)) (q (w 0x19a433382bb05fe 0x1a404a87350ea6 0x1c05280bb0822 0x9e42a3854b0026) (w 0x9540ab4011800a 0x1a639a870f052e 0x16240e6816311bd 0x9fc36482e303d6)))))) (q (q (q (q (q (w 0x16fc05a856300ca 0x10a426980d5083a 0x18f431b8643084e 0x20244d889b9048a) (w 0x4c00383af052e 0x40c03480050456 0x16f42a380a10016 0x199c005810300d2)) (q (w 0x9e4008809b0142 0x151c02f803f01b2 0x256a008c0050026 0x864002403f813a) (w 0x2a404040118022 0xe1c0328071008e 0x23401e88590746 0x1bbc1e786b90452))) (q (q (w 0x10742f186150fc2 0x18f431f863711a2 0x262441a8653039e 0x142a3800707e6) (w 0xbfc20883b10a96 0xaa01ec54b03c2 0x36c04082e5010a 0x6c1e78835014e)) (q (w 0x99410784110762 0x17415f89c68057 0xe942ed85dd00ca 0x134c268802b0602) (w 0x99442c85f5101e 0x1bdc3ad870d041e 0x104468801b007a 0x151c00383b10822)))) (q (q (q (w 0x158c009854b000a 0x18fc32185e30c2a 0x4401b89890c7a 0x26a009c0130a96) (w 0x4400980a50236 0x641f04005800a 0xc7c246885101f6 0x19415080468023)) (q (w 0xa2a009c3870a56 0x1fac208866d07e2 0x21642fa83870c52 0x99c291862f0c2a) (w 0x14fc21b87608037 0x27f408283e900b2 0xae26684d1098e 0xde13381770b6d))) (q (q (w 0xf605283f50ee5 0x10605289430ee5 0x1c9202cc41500b9 0x72c13087370432) (w 0x17e05287730a46 0x964034c2190e6d 0x148c03ec0a50ee6 0x9b2042c0a50ee6)) (q (w 0x16cc2dd866b077e 0xfa43b9408d9046 0x22343b9408f814a 0x23c3b04091814a) (w 0x2444928628811f 0x22c322817e8123 0xae402e85990476 0x138c07486090c1a))))) (q (q (q (q (w 0x6c069408b8012 0x18a4401808a8037 0x189c3d5862f0c2a 0x72c45482a10546) (w 0x22e12c888504b2 0x84255814d0371 0xdbc02385a30baa 0x213c3cc845b0992)) (q (w 0x191411d40218a52 0x24c2cb8066812b 0x25412c823b06a6 0x84045822901fa) (w 0x8e445482a30542 0x200c33689d904b2 0x185431486030fd6 0x189c3d587e10c5e))) (q (q (w 0x8605287730396 0x185442c85f5070e 0x2943b981cb0c5e 0x1434009851280cf) (w 0x5fc11d82dd0572 0x165400d87c700ce 0x1eac004880300ba 0x42431786150c4e)) (q (w 0x14ac1508259110a 0x72c31487eb0f46 0x4e33680a50ee6 0x1dcc12c8885082a) (w 0xac297401b814a 0x6c04a82af05ba 0x96401083870a26 0x185431487eb1006)))) (q (q (q (w 0x72c31387ab0c5e 0x252010c0a50ee6 0x1fac401825900de 0x72c31387ab0c52) (w 0x4a015c0a50ee6 0x142c12c888506da 0x1854010850d0056 0x2943b981cb0c5e)) (q (w 0x8615c80708027 0x144a015c62f00bd 0xa8c16e805d06d6 0x8ec15c81130082) (w 0x1f1c43487ab02b2 0x17fc0bc862712ee 0x6c29185f70c2a 0x964336802b0026))) (q (q (w 0x1dd2009c0a50ee6 0x9843b9401b8a92 0xae03e8725014a 0x3201ec03d0df5) (w 0x1061008139073a 0x17e05287fb0ee5 0x107c02f821901f9 0x17e21b87750056)) (q (w 0x1fac02f87a30e49 0x2943b985230c52 0x2943b980ff0056 0x1db402a85ea8057) (w 0xaec411808d0b76 0xfc43b087550036 0x9643b8802b07d2 0x24ca02ac0a50ee6))))))) (q (q (q (q (q (q (w 0x814388816f04ea 0x49c1728037132a 0x1db44358027023e 0x14dc41084c111da) (w 0x1eac3f082590576 0x21431885630c4e 0xfa43b083f50df6 0x2943b983f10eaa)) (q (w 0x1dc402a87250036 0x24411087468037 0x1a201bc01b0e6e 0x6e01b87250036) (w 0xf2009c0130e6d 0x4c047802b1192 0x1c3c440138036 0x2e005874e800f))) (q (q (w 0x183200dc0030025 0x6ac29f402b80c6 0xf60028a90806f 0x1cfa02ac3fb0501) (w 0x17e00289e700ee 0x1dea01cc0050071 0x143814063800a 0x1a6002872c80cf)) (q (w 0x1d72037c0050ed1 0x143c24077800a 0x216002873e80fb 0x19f2045c0050f01) (w 0x1438c408d800a 0x246002854c811f 0x19fa049c0050509 0x144084095800a)))) (q (q (q (w 0x276002844a8137 0x1402050c0050a85 0x141e640a5800a 0x2a6002828e814f) (w 0x27a05dc005029d 0x140a1409f800a 0x5e002801681ab 0x48a06dc00511c5)) (q (w 0x140fd40e3800a 0x1600288f481d3 0x1bc407489551385 0x11842bb40fd84d2) (w 0x4641108a730e52 0x3fe07e813301d2 0x29ec2c28055148d 0xabc38f8a730c92))) (q (q (w 0x3ac1da82210a6a 0x107c21b82310222 0x4c07f80cb1192 0x22d4074872901fa) (w 0x15613486f10266 0x80407c82f10965 0x1e4c11883b503f2 0x26f2075c0cb1192)) (q (w 0x43c06f40fd8932 0x102411080f9002a 0xc0e080c7028a 0x9a437880e90496) (w 0x48447e401580aa 0x1c8401d80fd0052 0x1c8c125801507da 0x9a4378805501d6))))) (q (q (q (q (w 0x15e200ac0e9116a 0x4644d5863d0686 0xc0d589f101d6 0x22d413486f100aa) (w 0x4a001c01501d2 0x1041f24015881a 0x92407c832513fe 0x22a014c0cb0316)) (q (w 0x1f6400540419482 0x37e1978084818f 0x61a014c26f0051 0x123409b40fd8932) (w 0x7600e80d281ff 0x200fc01f01c1 0x25bc08540018822 0x386129856a81a7))) (q (q (w 0x30200bc275002d 0xd6c00940498092 0x4061b080128183 0x4a081c4190025) (w 0x10b400941058836 0x42e22080128213 0x4a087c4070025 0x12c0244013880a)) (q (w 0x12e11888c88093 0xce40428255011d 0xec44a088fa8223 0x1c8c1f480688227) (w 0x3a407b80028233 0x154034400380d2 0x1ec05e809681ef 0x6e407782b30776)))) (q (q (q (w 0x168c032807302fa 0x58c1a885890b26 0x1f043e180f510b2 0x18540f187ab0092) (w 0x189c0a588030c06 0x27cc01286290c5e 0x196c39587b70a46 0x1ca403487270686)) (q (w 0x9607b801b0a92 0x1a4024c02d0035 0x1c7c1db853280cb 0xc21b82210e46) (w 0xd0c00d806501d2 0x1e844e04003804a 0x1a40018119086e 0x960c680368007))) (q (q (w 0xde03480e9045d 0x1da032c0e7021d 0x414030407387ce 0xf9c03740618206) (w 0x25e039806e80f7 0xf7a05ec43504b5 0x72073c1d70066 0x11a4238845f03a6)) (q (w 0x19603282d6803b 0x15e2077c231088d 0x9c07883fd0102 0x51a078c12500e2) (w 0x3ec19040f589a6 0x5ec06e40f78462 0x1d206ec2c509be 0xadc01040758822)))))) (q (q (q (q (q (w 0x3ee13481288043 0x9f2015c02b09c1 0x33c0474103892a 0x26e04d811984ba) (w 0x22d208dc10907b9 0x23a08ec0fb01d6 0x97c12e806701d6 0x47e036811a81d7)) (q (w 0x11a2025c0fd0095 0x125440540818102 0x334080801481fb 0x6143ff802f10ba) (w 0xc7c0858034802b 0x2ea00ac015092a 0x1e82008c0930022 0x116c03a40358212))) (q (q (w 0xfd418f86ff0236 0x2ea066c0930176 0x24e04980cd01ca 0x2b4008865f0109) (w 0x46049806900ce 0xfc439181310e41 0xf7a049c01107d2 0x1d401340ad8212)) (q (w 0x37c04c80e10576 0x18dc2dd87e1019e 0x15c38787a30c7a 0xfa42a0876b11ba) (w 0x2ee03a80ac8133 0x1c3424781d70066 0x4c4020845b00ae 0x4404983f10132)))) (q (q (q (w 0x205418c80f88083 0x225407b405789ca 0x266272848f031a 0x89c023801f0291) (w 0x8c2b2805305d2 0x18a440187eb0b62 0x220a00fc15f1176 0x37c05c829f0792)) (q (w 0x19a400f870f022a 0xfa404982610082 0x199400f870c8047 0xfc401181310132) (w 0x44020809304c2 0xf2c432401f8a92 0x18f420e85b308de 0x36c08c809d0a56))) (q (q (w 0x1a4067808f02be 0xf9c03b8057003e 0x145a011c01f00de 0x81c047404181b6) (w 0x22841844053810a 0x3c1a483191062 0x10427280530076 0x1dc24683ab0046)) (q (w 0x4403783af07ce 0x23a011c01f00d2 0x10602980291302 0x26401980db0175) (w 0x8c020848f03ae 0x4600f80690022 0x7e20880551109 0x2b400f811d0059))))) (q (q (q (q (w 0x163a00fc9c50196 0x18a43f588030686 0x270c00f80e90a46 0x43a00fc7f30022) (w 0x4241d58457021a 0x105c05788128047 0x10540684041854e 0xf241df816c80a7)) (q (w 0x16bc1de861a80ab 0x27402a822f1026 0x44031845900d2 0x2944114055803e) (w 0x97c04780670096 0x18c22c806904ba 0x154074801f0022 0x1bc075803c8097))) (q (q (w 0x12c03b80a907ce 0x7c034805501d2 0x77c39140118022 0x7e442841107d2) (w 0x22d406780290a81 0x1fcc00f80e901f6 0xf63f989bc803f 0x148c31487eb0061)) (q (w 0xf400d800304c2 0x1a2001c011003e 0x142a00fc0030caa 0xc603880f50bda) (w 0xf615281611155 0x34c18080ab079d 0x20c020805900ba 0x8a412080308083)))) (q (q (q (w 0x58420e85e30082 0x1e8c135863d02b6 0x17243088649013a 0x1f4034808d003e) (w 0x7e00180070022 0x25a025c0db0c35 0x3ca02ac165031e 0x11c03f80210b02)) (q (w 0x22422e87f712d6 0x2bc055807502fe 0x15404280370012 0x13c404e8981011e) (w 0x183c02085950096 0x10741d88473011a 0x18542dd85b30bc6 0xf431b857f0c7e))) (q (q (w 0x6c20885290c7a 0x1a4008807d003e 0xa403d40098006 0x97c047807700ce) (w 0xc034825d0136 0x1a22004c00901d2 0x10743e38051013a 0x1a441a85290c7a)) (q (w 0x6c208806308b2 0x19c07188c8803f 0x21ec04780a504be 0x1164294863d083a) (w 0x3a400d841100c6 0x1a40048095003e 0x12ca001c0110006 0xb3401240098202)))))))) (q (q (q (q (q (q (w 0x2322008c495005e 0x8ac001401f8212 0xde1e085228043 0xc6c18b8a630031) (w 0x91c08d80ad0352 0x90408382de8033 0x158c47f86b11122 0x1ac20a87eb0fc2)) (q (w 0x3b431486270c62 0x1d2453482970a46 0x1df201ec0370ce2 0x12d201bc03d006e) (w 0x7c00c8023020a 0xf6159898a8033 0xda020c2190005 0x147400640378092))) (q (q (w 0x2c4061400d818a 0x211c07f8319001a 0x123413a803b001e 0x12f2006c0030756) (w 0xec0b3834906f6 0x11e00183ab04ea 0xda024c9c914f1 0xb60168049006a)) (q (w 0x31a00ac0430029 0x148c31487eb1012 0x424073402d805a 0xde04f8002806b) (w 0x44a024c2690df9 0x5a025c29708b2 0x5e001800f0932 0x5c028c2590b4d)))) (q (q (q (w 0x5e016805f0672 0xbba02bc25901bd 0x11a00bc041002e 0x123c059800d096a) (w 0x964300400d8006 0x11e0168041002e 0xb4020804300a1 0xb40208057008e)) (q (w 0x27c13481ce808f 0xc0168047002e 0x5c10c8338802f 0x186a00bc003005a) (w 0x96439c404788b2 0x15c02183b1008e 0x5c00d89890c6e 0x104028802d0082))) (q (q (w 0x10419c4043805a 0x2502021c02d0086 0x27c02484590762 0x10c00b801b1312) (w 0x4a00bc003005a 0x86c001402d8212 0xd200bc0170087 0x9d40014035891e)) (q (w 0x12611b8002808f 0xa028c02102c5 0x2cc0014057908e 0x1a6058800280b3) (w 0xa027c04f0005 0x8400e4003825e 0x2f40a88544803b 0x14e2010c4f1086e))))) (q (q (q (q (w 0x232035c425058e 0x144dc407b802e 0x4a002c017000e 0xd2417688310f7e) (w 0xeac24c800f0076 0x103c2c28064801f 0xa5c34e89af0c92 0x4e00b80850016)) (q (w 0xb5a032c11f0059 0x18dc05b85bf024a 0x103c06a85a109ba 0x3c06e801300ca) (w 0x10404281130212 0x18c22c800707a2 0x3e00b800b052e 0x1164007853d00dd))) (q (q (w 0x3e00b800b00c6 0x12e00b804b0015 0x35425b821510ad 0x8c24c840f00c2) (w 0xf92011c0170756 0xb4087806d10ba 0x4fc05b402d8212 0x103c06a823509ba)) (q (w 0x4c01180dd005a 0xad414b83d10212 0x18c033804b000e 0x17c042800b000a) (w 0x4e00b800f0082 0x214009847900dd 0x1c00780670082 0x3e00b806308b2)))) (q (q (q (w 0x16142e5812b05ad 0x21c2dc85bb09ba 0xa5c0428111014e 0x18c04780d7056a) (w 0x2943254013802e 0x18c22c80070d62 0x109c0384023802e 0x105c02e80230852)) (q (w 0x14c03780d7066a 0x1ec0318459000e 0x29431e4023802e 0x116400580230b42) (w 0x4a011c01700c6 0x2c00380d90082 0x2022009c017001e 0x116400c80a91276))) (q (q (w 0x5c031800b000a 0x10942b180be800b 0x3544d7864309ba 0x14c002841111f6) (w 0x2c15a829708b2 0x18c007808f066a 0x1ec0098067000e 0xfec0134005802e)) (q (w 0x192c2d082d7007a 0x16ec3f585850b96 0x21405380390b72 0xad414b83d1000a) (w 0x1c03180d70016 0x23c009806704ca 0x23a002c017001e 0x5c002800f0046)))))) (q (q (q (q (w 0x3e05486e0800b 0x162a480430009 0x298c0e282d50089 0x14062801b0086) (w 0x1e6440187e88027 0x3bc23f80130116 0xc9406480330552 0x44408d80ad064e)) (q (w 0xd405480850142 0x1c0028131003e 0x13a009c0170036 0x1cc002848d001a) (w 0xdc00b801300de 0x4440f6400d800a 0x142425280990056 0x14020808508e6))) (q (q (w 0x1e640454013802e 0x18f420e85bb0026 0x14a40a98423084a 0x104409880a9137e) (w 0x1401b8085001a 0x5c02080a1000e 0x1401f806e800b 0x10400680070142)) (q (w 0x1f2002c549002e 0x3a006c005002e 0x1d400d400f802e 0x5c031809508b2) (w 0xc25f4013800a 0x12bc02b80c100d2 0x164259800903b6 0x19c0d9803b008e)))) (q (q (q (w 0x16ec2df86a104fe 0x26e431e86370982 0x12540058809052e 0x33c00a806f010a) (w 0x10c00b8013000a 0x5c06780070142 0x5c03940038026 0x1fac00e852a8013)) (q (w 0x105c3258649083a 0x65c0a987a5082a 0x49405b40158582 0x134400489b1048a) (w 0x214054801509a6 0xc003800b0082 0xe021800d002e 0xf9c0378029006d))) (q (q (w 0x5c00980cf00ee 0xa1c14e81ba8013 0x3d407885a505ae 0x1a6405a806b0fde) (w 0xb0409e88770f4a 0x1f842df8009010a 0x10444c4863d0c6e 0x1c252800b0762)) (w 0x5c006807b0006 0x13 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,104584258725185665296932883),(1,139653748695130),(2,241),(3,17046683768),(4,139653748834473),(5,12483231802),(6,112),(7,13422575707),(8,9408897950511386812585),(9,230),(11,121),(13,2089050),(16,1148547113099649211),(18,9408897951063155916969),(23,1058472919515340958),(24,118488825292100462663024670),(27,1892504),(32,183),(33,187),(35,12416524441),(36,103366442385556),(40,1315075283132653602),(42,9408911461309060817016),(51,10201530392),(53,1720444882751250463),(55,14362280022),(58,802907),(59,13422755912),(61,5),(64,1770110371189899268),(66,12214796342),(71,11275272232),(72,2081008),(84,13422755909),(94,15503909071),(109,15704457315),(126,1071983719337238697),(129,1040449724912984233),(139,72543740459097964609487020),(234,1071985916615540892),(526,3449189),(598,631414105167812169922371592328),(689,3547457),(702,1396163717200535577),(703,3383643),(709,3219749),(733,3449143),(737,3219787),(753,3449173),(778,3481969),(868,1441214007125401641),(1008,3383679),(1019,1396148323836420134),(1028,3113019),(1083,1720444884227645487),(1135,23891353636),(1191,1720444882751512631),(1220,3113051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474933 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x2144a7810300dd 0x18dc3f080090082 0x4c00380031312 0x1340004009802e) (w 0x162c2e1808100a2 0x3c01883cf08be 0x2403b80a911be 0x1f842bf887700d6)) (q (w 0x18dc20e85e30c2a 0x10444c4863d0c7e 0xc02080850762 0x1ec0038197094a) (w 0x12b2000c017001a 0x4b4033824b0076 0x5bc012857d0fee 0xbc241806f00f2))) (q (q (w 0x154042849501fa 0x4c00b800109e2 0x75402d81168007 0x2f402384370092) (w 0xdc03781550146 0x2a41f388df079e 0x178c2dd800300ee 0x1044294863d083a)) (q (w 0x13c400d800b0762 0x5c00980050002 0x4c00080110007 0xf9c010806e800f) (w 0x4001800700ee 0x242000c0170026 0x1040424003800a 0x202432185630d92)))) (q (w 0x340058001011e 0xa000c043002e 0x36c03a40038036 0x80170006) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  intro h32 h42 h44 h50 h52 h54 h58 h59 h61 h62 h64 h89 h106 h112 h114 h123 h125 h128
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474933 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1156 71),(R Z2299 u61 61),Z3801⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1451 u25 25) u61 61),(R (R Z2641 u113 113) u123 123),Z3937⟩,⟨(R Z631 u69 69),(R u50 (R u42 Z1710 42) 50),Z2854,Z4028⟩,⟨Z925,Z1958,Z3445,Z4159⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 (R u89 Z1255 89) 121),Z2394,Z3839⟩,⟨(R u89 (R u65 Z411 65) 89),(R u62 (R u32 Z1496 32) 62),(R Z2696 u114 114),Z3960⟩,⟨(R u7 Z695 7),Z1783,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4051⟩,⟨(R Z976 u52 52),Z2011,Z3512,(R Z976 u52 52)⟩⟩,⟨⟨Z190,(R (R Z1348 u25 25) u59 59),Z2421,Z3878⟩,⟨Z493,Z1547,Z2806,Z3982⟩,⟨(R u32 Z751 32),Z1844,(R u128 Z3247 128),Z4076⟩,⟨Z1037,(R u42 Z2122 42),Z3591,Z1037⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1388 32),(R u57 Z2499 57),Z3911⟩,⟨(R Z577 u108 108),(R (R u32 Z1610 32) u64 64),Z2829,Z4006⟩,⟨(R u50 Z863 50),Z1895,Z3335,Z4123⟩,⟨(R u7 Z1113 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3707,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1172 32),(R Z2326 u125 125),Z3820⟩,⟨(R u71 (R u70 Z343 70) 71),(R u89 Z1460 89),(R (R Z2646 u113 113) u123 123),Z3944⟩,⟨(R u6 Z653 6),(R (R Z1744 u106 106) u114 114),Z2859,Z4033⟩,⟨Z931,(R u7 Z1971 7),Z3488,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 (R u89 Z1261 89) 121),Z2401,Z3859⟩,⟨(R u42 Z428 42),Z1512,(R (R Z2722 u54 54) u61 61),Z3968⟩,⟨(R u7 Z706 7),Z1794,(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),Z4058⟩,⟨Z998,Z2043,Z3522,Z998⟩⟩,⟨⟨(R u6 Z259 6),(R Z1373 u123 123),Z2427,Z3882⟩,⟨Z507,Z1573,Z2810,Z3986⟩,⟨(R Z786 u96 96),(R Z1851 u108 108),(R u128 (R u112 Z3298 112) 128),Z4084⟩,⟨Z1048,(R u44 (R u42 Z2130 42) 44),Z3615,Z1048⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 Z1394 32),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3919⟩,⟨Z583,(R u1 Z1647 1),Z2835,Z4010⟩,⟨(R Z894 u114 114),(R u6 Z1912 6),Z3373,Z4129⟩,⟨(R u7 Z1124 7),(R u44 (R u42 Z2226 42) 44),Z3754,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1186,(R u62 (R u42 Z2335 42) 62),Z3827⟩,⟨(R u1 Z373 1),(R Z1478 u125 125),Z2681,Z3948⟩,⟨(R u70 Z667 70),Z1763,(R (R Z2884 u52 52) u64 64),Z4039⟩,⟨Z942,(R u71 Z1994 71),Z3496,Z942⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1293 u25 25) u58 58),(R u112 Z2411 112),Z3864⟩,⟨Z450,(R u32 Z1535 32),(R (R Z2751 u113 113) u125 125),Z3972⟩,⟨(R u71 Z726 71),Z1799,Z3211,Z4063⟩,⟨Z1003,(R u57 (R u42 Z2070 42) 57),Z3564,Z1003⟩⟩,⟨⟨(R u70 Z271 70),Z1378,(R u128 (R u112 Z2475 112) 128),Z3902⟩,⟨Z519,Z1579,Z2814,Z3992⟩,⟨(R u1 Z804 1),Z1869,Z3318,Z4089⟩,⟨(R u6 Z1069 6),Z2170,Z3620,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z308 71),Z1410,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3927⟩,⟨Z599,(R u65 Z1679 65),Z2843,Z4016⟩,⟨Z902,(R u70 Z1938 70),Z3382,Z4136⟩,⟨(R u71 Z1142 71),(R u44 (R u42 Z2237 42) 44),Z3775,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u89 Z1246 89) 121),(R u112 Z2357 112),Z3832⟩,⟨(R u65 Z396 65),Z1487,Z2692,Z3952⟩,⟨(R u70 Z679 70),Z1775,Z2898,Z4045⟩,⟨Z952,(R u71 Z2002 71),Z3506,Z952⟩⟩,⟨⟨Z141,Z1322,(R u112 Z2415 112),Z3874⟩,⟨Z480,(R u32 Z1540 32),(R (R Z2800 u114 114) u126 126),Z3978⟩,⟨(R u71 Z732 71),Z1828,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4071⟩,⟨(R Z1025 u5 5),(R u57 Z2081 57),Z3574,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1382 32),(R u57 (R u50 Z2490 50) 57),Z3906⟩,⟨Z527,(R Z1584 u96 96),Z2820,Z3998⟩,⟨(R u50 Z852 50),Z1883,Z3325,Z4108⟩,⟨(R u70 Z1095 70),(R Z2196 u59 59),Z3670,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1417,(R (R Z2616 u52 52) u59 59),Z3931⟩,⟨Z619,(R u50 Z1699 50),Z2847,Z4022⟩,⟨Z913,(R u70 Z1949 70),Z3388,Z4154⟩,⟨(R u71 Z1150 71),Z2276,Z3784,(R u71 Z1150 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1158,(R Z2301 u61 61),Z3803⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1452 u61 61),(R (R Z2642 u113 113) u123 123),Z3938⟩,⟨(R u6 Z635 6),Z1720,Z2855,Z4029⟩,⟨Z926,(R u7 Z1962 7),Z3446,Z4161⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u89 Z1257 89) 121),Z2396,Z3841⟩,⟨Z421,(R u62 (R u32 Z1497 32) 62),(R Z2697 u114 114),Z3961⟩,⟨(R u7 Z700 7),Z1784,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4053⟩,⟨(R Z977 u52 52),Z2023,Z3517,(R Z977 u52 52)⟩⟩,⟨⟨(R u6 Z255 6),(R u89 Z1351 89),Z2422,Z3879⟩,⟨Z501,Z1549,Z2807,Z3983⟩,⟨(R Z761 u48 48),(R Z1847 u108 108),Z3257,Z4078⟩,⟨Z1039,(R u42 Z2124 42),Z3596,Z1039⟩⟩,⟨⟨(R u7 Z285 7),Z1390,(R u57 Z2503 57),Z3912⟩,⟨(R Z578 u108 108),(R (R u32 Z1611 32) u64 64),Z2832,Z4007⟩,⟨Z866,(R Z1901 u69 69),Z3339,Z4126⟩,⟨(R u7 Z1116 7),(R (R Z2221 u108 108) u123 123),Z3710,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1174 32),(R (R Z2327 u105 105) u125 125),Z3823⟩,⟨(R u71 (R u70 Z344 70) 71),Z1462,Z2678,Z3945⟩,⟨Z656,(R (R Z1745 u106 106) u114 114),(R (R (R Z2880 u52 52) u54 54) u64 64),Z4034⟩,⟨Z933,(R u7 Z1973 7),Z3489,Z933⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1269,(R Z2404 u48 48),Z3860⟩,⟨(R u42 Z431 42),Z1513,(R (R Z2725 u54 54) u61 61),Z3969⟩,⟨(R u71 Z714 71),Z1795,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),Z4059⟩,⟨Z999,(R u112 Z2054 112),Z3524,Z999⟩⟩,⟨⟨(R u6 Z261 6),Z1375,(R u128 (R u112 Z2464 112) 128),Z3883⟩,⟨Z510,Z1575,Z2811,Z3987⟩,⟨(R u1 Z795 1),Z1852,(R u128 (R u112 Z3307 112) 128),Z4085⟩,⟨(R Z1051 u69 69),(R u44 (R u42 Z2132 42) 44),Z3616,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z301 71),Z1395,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3920⟩,⟨Z586,(R u1 Z1649 1),Z2836,Z4013⟩,⟨(R Z895 u114 114),(R u6 Z1918 6),Z3375,Z4131⟩,⟨(R u7 Z1127 7),(R u44 (R u42 Z2227 42) 44),Z3756,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R u62 Z2339 62),Z3828⟩,⟨(R u1 Z379 1),Z1481,Z2682,Z3949⟩,⟨(R u70 Z668 70),Z1768,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4042⟩,⟨Z945,(R u71 Z1997 71),Z3498,Z945⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1294 u25 25) u58 58),(R u112 Z2412 112),Z3866⟩,⟨Z459,(R u32 Z1537 32),(R (R Z2752 u113 113) u125 125),Z3973⟩,⟨(R u71 Z727 71),Z1800,Z3231,Z4065⟩,⟨Z1004,(R u57 (R u42 Z2072 42) 57),Z3566,Z1004⟩⟩,⟨⟨(R u70 Z272 70),Z1379,(R u128 (R u112 Z2477 112) 128),Z3903⟩,⟨Z521,(R Z1581 u96 96),Z2815,Z3995⟩,⟨(R u89 (R u65 Z835 65) 89),(R Z1874 u5 5),Z3319,Z4103⟩,⟨(R u6 Z1074 6),(R u44 Z2175 44),Z3644,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z309 71),Z1411,Z2594,Z3928⟩,⟨(R Z601 u5 5),(R (R Z1687 u105 105) u113 113),Z2844,Z4017⟩,⟨Z903,(R u70 Z1940 70),Z3384,Z4137⟩,⟨(R u71 Z1144 71),(R u44 (R u42 Z2238 42) 44),Z3776,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 (R u89 Z1249 89) 121),(R u112 Z2359 112),Z3833⟩,⟨(R u65 Z399 65),(R u62 Z1488 62),Z2693,Z3955⟩,⟨Z686,Z1777,(R u128 Z2903 128),Z4047⟩,⟨(R Z973 u52 52),(R u71 Z2003 71),Z3508,(R Z973 u52 52)⟩⟩,⟨⟨Z187,(R (R Z1344 u25 25) u59 59),(R u112 Z2416 112),Z3875⟩,⟨Z484,(R u32 Z1541 32),(R (R Z2801 u114 114) u126 126),Z3979⟩,⟨Z735,Z1831,(R (R Z3236 u59 59) u64 64),Z4072⟩,⟨(R Z1027 u5 5),(R u57 Z2083 57),Z3575,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z277 70),Z1384,(R u57 (R u50 Z2493 50) 57),Z3907⟩,⟨(R u44 Z540 44),(R Z1585 u96 96),Z2821,Z4003⟩,⟨(R u50 Z854 50),Z1886,Z3328,Z4109⟩,⟨(R u70 Z1103 70),Z2214,Z3689,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1421,(R (R Z2618 u52 52) u59 59),Z3932⟩,⟨Z622,(R u50 (R u42 Z1701 42) 50),Z2849,Z4023⟩,⟨Z916,(R u70 Z1950 70),Z3390,Z4155⟩,⟨(R u71 Z1152 71),Z2283,Z3786,(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1163,(R (R Z2323 u105 105) u125 125),Z3805⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1453 u25 25) u61 61),(R (R Z2644 u113 113) u123 123),Z3942⟩,⟨(R u6 Z647 6),(R Z1742 u114 114),Z2856,Z4031⟩,⟨Z928,(R u7 Z1967 7),Z3456,Z4162⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 (R u89 Z1258 89) 121),Z2398,Z3854⟩,⟨Z422,(R u62 Z1499 62),Z2700,Z3962⟩,⟨(R u7 Z701 7),Z1786,(R u128 Z3096 128),Z4054⟩,⟨Z985,(R Z2033 u48 48),Z3519,Z985⟩⟩,⟨⟨(R u6 Z256 6),(R u89 Z1360 89),Z2424,Z3880⟩,⟨Z504,Z1552,Z2808,Z3984⟩,⟨(R u112 Z772 112),(R Z1849 u108 108),(R (R Z3263 u123 123) u125 125),Z4080⟩,⟨Z1043,(R u42 Z2126 42),Z3613,Z1043⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1392 32),(R u57 Z2505 57),Z3915⟩,⟨(R Z579 u108 108),(R (R u32 Z1612 32) u64 64),Z2833,Z4008⟩,⟨Z873,Z1905,Z3341,Z4127⟩,⟨(R u7 Z1118 7),(R (R Z2222 u105 105) u123 123),Z3716,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1178 32),(R (R Z2328 u105 105) u125 125),Z3825⟩,⟨(R u71 (R u70 Z345 70) 71),(R u89 Z1466 89),Z2679,Z3946⟩,⟨(R u70 Z661 70),Z1746,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4036⟩,⟨Z937,(R u7 Z1976 7),Z3491,Z937⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1291 u25 25) u58 58),(R u112 Z2409 112),Z3861⟩,⟨(R u42 Z437 42),(R (R Z1531 u96 96) u126 126),(R (R Z2747 u113 113) u125 125),Z3970⟩,⟨(R u71 Z720 71),Z1797,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4060⟩,⟨Z1001,Z2060,Z3550,Z1001⟩⟩,⟨⟨(R u6 Z263 6),(R u32 Z1376 32),(R u128 (R u112 Z2469 112) 128),Z3884⟩,⟨Z513,Z1576,Z2812,Z3988⟩,⟨(R u1 Z798 1),Z1854,(R u128 (R (R Z3312 u96 96) u126 126) 128),Z4086⟩,⟨(R u6 Z1060 6),(R u42 Z2135 42),Z3617,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z302 71),Z1405,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3921⟩,⟨Z587,(R u65 Z1670 65),Z2838,Z4014⟩,⟨(R Z896 u114 114),(R u6 Z1920 6),Z3378,Z4134⟩,⟨(R u7 Z1129 7),(R u44 Z2231 44),Z3757,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,(R u62 (R u42 Z2346 42) 62),Z3829⟩,⟨(R u1 Z386 1),(R u32 Z1482 32),Z2683,Z3950⟩,⟨(R u70 Z670 70),Z1773,(R u128 Z2890 128),Z4043⟩,⟨Z947,(R u71 Z1999 71),Z3500,Z947⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1295 u58 58),(R u112 Z2413 112),Z3868⟩,⟨(R Z472 u106 106),(R u32 Z1538 32),Z2782,Z3974⟩,⟨(R u71 Z729 71),(R u44 Z1804 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4067⟩,⟨Z1019,(R u57 (R u42 Z2074 42) 57),Z3568,Z1019⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1380 32),(R u128 (R u112 Z2481 112) 128),Z3904⟩,⟨Z524,(R Z1582 u96 96),Z2817,Z3996⟩,⟨Z845,(R Z1875 u5 5),Z3320,Z4104⟩,⟨(R u70 Z1091 70),(R u44 Z2177 44),Z3661,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z310 71),Z1415,Z2607,Z3929⟩,⟨(R Z602 u5 5),Z1693,Z2845,Z4018⟩,⟨Z905,(R u70 Z1941 70),Z3385,Z4139⟩,⟨(R u71 Z1146 71),(R u44 (R u42 Z2239 42) 44),Z3778,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 (R u89 Z1251 89) 121),(R (R Z2380 u106 106) u126 126),Z3835⟩,⟨(R u65 Z405 65),(R u62 Z1490 62),(R Z2694 u114 114),Z3956⟩,⟨(R u7 Z688 7),Z1778,Z2908,Z4048⟩,⟨(R Z974 u52 52),(R u71 Z2004 71),Z3509,(R Z974 u52 52)⟩⟩,⟨⟨Z188,(R (R Z1345 u25 25) u59 59),(R u112 Z2418 112),Z3876⟩,⟨Z486,(R u32 Z1543 32),(R (R Z2804 u114 114) u126 126),Z3980⟩,⟨Z739,Z1835,(R u128 Z3245 128),Z4073⟩,⟨Z1032,(R u44 (R u42 Z2118 42) 44),Z3577,Z1032⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1386 32),(R u57 (R u50 Z2496 50) 57),Z3908⟩,⟨(R Z575 u108 108),(R u32 Z1589 32),Z2823,Z4004⟩,⟨(R u50 Z858 50),Z1889,Z3331,Z4110⟩,⟨Z1105,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3690,Z1105⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1428,Z2626,Z3933⟩,⟨Z625,(R u50 Z1705 50),Z2850,Z4026⟩,⟨Z919,(R u70 Z1951 70),Z3403,Z4157⟩,⟨(R u71 Z1153 71),Z2289,Z3787,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1168 32),(R (R Z2325 u105 105) u125 125),Z3806⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1454 u25 25) u61 61),(R Z2645 u123 123),Z3943⟩,⟨(R u6 Z648 6),(R (R Z1743 u106 106) u114 114),Z2857,Z4032⟩,⟨Z929,(R u7 Z1968 7),Z3472,Z4164⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 (R u89 Z1260 89) 121),Z2399,Z3858⟩,⟨(R u42 Z425 42),(R u62 Z1500 62),(R (R Z2721 u54 54) u61 61),Z3967⟩,⟨(R u7 Z704 7),Z1789,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4057⟩,⟨Z987,(R u112 Z2042 112),Z3521,Z987⟩⟩,⟨⟨(R u6 Z257 6),Z1365,Z2425,Z3881⟩,⟨Z506,Z1553,Z2809,Z3985⟩,⟨(R u112 Z778 112),(R Z1850 u108 108),(R u128 (R u112 Z3296 112) 128),Z4081⟩,⟨Z1045,(R u44 (R u42 Z2128 42) 44),Z3614,Z1045⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1393 32),(R u57 Z2506 57),Z3916⟩,⟨Z580,(R (R u32 Z1613 32) u64 64),Z2834,Z4009⟩,⟨Z882,(R u6 Z1909 6),Z3372,Z4128⟩,⟨(R u7 Z1120 7),(R u44 (R u42 Z2225 42) 44),Z3733,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1181 32),Z2329,Z3826⟩,⟨(R u1 Z370 1),(R u89 Z1471 89),Z2680,Z3947⟩,⟨(R u70 Z664 70),Z1754,(R (R Z2883 u54 54) u64 64),Z4038⟩,⟨Z939,(R u7 Z1978 7),Z3495,Z939⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1292 u25 25) u58 58),(R u112 Z2410 112),Z3862⟩,⟨(R u42 Z440 42),Z1534,(R (R Z2748 u113 113) u125 125),Z3971⟩,⟨(R u71 Z723 71),Z1798,(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),Z4062⟩,⟨Z1002,(R u57 (R u42 Z2067 42) 57),Z3563,Z1002⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1377,(R u128 (R u112 Z2471 112) 128),Z3886⟩,⟨Z516,Z1578,Z2813,Z3991⟩,⟨(R u1 Z802 1),Z1866,Z3317,Z4087⟩,⟨(R u6 Z1063 6),(R (R u42 Z2142 42) u58 58),Z3619,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z303 71),Z1409,(R (R (R u50 Z2566 50) u54 54) u58 58),Z3922⟩,⟨Z596,(R u65 Z1673 65),Z2839,Z4015⟩,⟨Z898,(R u6 Z1923 6),Z3380,Z4135⟩,⟨(R u7 Z1130 7),(R u44 Z2232 44),Z3763,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1213 u96 96),(R u62 (R u42 Z2348 42) 62),Z3830⟩,⟨(R Z391 u25 25),(R u62 (R u32 Z1485 32) 62),Z2690,Z3951⟩,⟨(R u70 Z673 70),Z1774,(R u128 Z2896 128),Z4044⟩,⟨Z951,(R u71 Z2000 71),Z3501,Z951⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1321 u122 122),(R u112 Z2414 112),Z3873⟩,⟨Z474,(R u32 Z1539 32),Z2783,Z3977⟩,⟨(R u71 Z730 71),(R u44 Z1810 44),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4068⟩,⟨Z1022,(R u57 Z2076 57),Z3572,Z1022⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1381 32),(R u112 (R Z2483 u108 108) 112),Z3905⟩,⟨Z526,(R Z1583 u96 96),Z2818,Z3997⟩,⟨(R u50 Z849 50),Z1880,Z3321,Z4107⟩,⟨(R u70 Z1093 70),Z2188,Z3663,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1416,(R (R Z2615 u52 52) u59 59),Z3930⟩,⟨Z616,(R u50 Z1696 50),Z2846,Z4020⟩,⟨Z907,(R u70 Z1944 70),Z3386,Z4153⟩,⟨(R u71 Z1148 71),(R u44 Z2243 44),Z3780,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 (R u89 Z1252 89) 121),Z2382,Z3837⟩,⟨(R u89 (R u65 Z408 65) 89),(R u62 (R u32 Z1494 32) 62),(R Z2695 u114 114),Z3959⟩,⟨(R u7 Z694 7),Z1780,(R u57 Z2926 57),Z4049⟩,⟨(R Z975 u52 52),Z2005,Z3510,(R Z975 u52 52)⟩⟩,⟨⟨Z189,(R Z1347 u59 59),Z2420,Z3877⟩,⟨Z490,(R u32 Z1544 32),(R (R Z2805 u114 114) u126 126),Z3981⟩,⟨(R u32 Z745 32),Z1841,(R u128 Z3246 128),Z4074⟩,⟨Z1035,(R u44 (R u42 Z2121 42) 44),Z3589,Z1035⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1387 32),(R u57 (R u50 Z2497 50) 57),Z3910⟩,⟨(R Z576 u108 108),(R (R u32 Z1609 32) u64 64),Z2824,Z4005⟩,⟨(R u50 Z860 50),Z1892,Z3333,Z4112⟩,⟨Z1110,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3696,Z1110⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1450 u25 25) u61 61),Z2630,Z3934⟩,⟨(R Z627 u69 69),(R u50 (R u42 Z1707 42) 50),Z2853,Z4027⟩,⟨Z921,Z1952,Z3410,Z4158⟩,⟨(R u71 Z1155 71),(R Z2297 u61 61),Z3789,(R u71 Z1155 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
