import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s1047691 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449600047) (lf 990910679573217476) (lf 17249067249)) (node (lf 29138736029715) (lf 101716973658265) (lf 6376087583) (lf 3211601)) (node (lf 4093878293) (lf 4228358177) (lf 7449960491) (lf 15435874311)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 62129789829200) (lf 116560715481146))) (node (node (lf 188423) (lf 7583703081) (lf 999917878962077846) (lf 3195149)) (node (lf 1237015) (lf 103916399583387) (lf 6376104017) (lf 1089543)) (node (lf 2080595991) (lf 5704818755) (lf 7315742765) (lf 14362001425)) (node (lf 26391030841352) (lf 13758980293) (lf 8892402629997261095088) (lf 119860995244116))) (node (node (lf 630813) (lf 103916265447603) (lf 1794139) (lf 3277079)) (node (lf 963857191877664902) (lf 4094074909) (lf 1892455) (lf 14228168788)) (node (lf 2214846489) (lf 47834057990211) (lf 62129856929839) (lf 139648178307096)) (node (lf 129205167038635) (lf 14027448519) (lf 136904768684216) (lf 131956831289446))) (node (node (lf 1433759) (lf 105015777091763) (lf 6241869901) (lf 3309867)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 132506789404841) (lf 10201653272)) (node (lf 3020234789) (lf 360328107062231048) (lf 132507192058063) (lf 117659824472116)) (node (lf 15906218155) (lf 132505178595529) (lf 15839494332) (lf 15906218155)))) (node (node (node (lf 1097860) (lf 16040468655) (lf 990910679573102740) (lf 3162371)) (node (lf 46731190542357) (lf 833265998702641304) (lf 8523604047) (lf 3318163)) (node (lf 10537361557) (lf 4161241136) (lf 130307900334283) (lf 16107233392)) (node (lf 127005338443943) (lf 119860593524939) (lf 62129655382064) (lf 128655343566906))) (node (node (lf 1237127) (lf 797232803100295312) (lf 119311441764505) (lf 3326221)) (node (lf 47830836387863) (lf 855787295844221098) (lf 6308986960) (lf 10200743941)) (node (lf 10805829787) (lf 5704884293) (lf 16175177963) (lf 16643981329)) (node (lf 128104447385737) (lf 14832771277) (lf 1859795) (lf 136353669906516))) (node (node (lf 1417349) (lf 6936804533563976614036) (lf 121510733439179) (lf 3277083)) (node (lf 18143619768329) (lf 12685107381) (lf 6912786470) (lf 15435874309)) (node (lf 270361) (lf 98531217785703672605851654) (lf 69826572574799) (lf 109962437656616)) (node (lf 1417261) (lf 14966972619) (lf 1040443) (lf 136355146301546))) (node (node (lf 139273) (lf 105015642742935) (lf 12839352759550854397980) (lf 3277117)) (node (lf 17044376608787) (lf 69823216705591) (lf 136905372803273) (lf 12080701492)) (node (lf 99517413531813) (lf 128107668906183) (lf 131407411994831) (lf 136351522422836)) (node (lf 12684992677) (lf 1080978823360086160) (lf 8523604031) (lf 12684992677)))) (node (node (node (lf 303109) (lf 12819226791) (lf 6308945942) (lf 3227907)) (node (lf 83418980732527781374738436) (lf 1116994424494424216) (lf 140202699612375) (lf 3285391)) (node (lf 12684861589) (lf 4026925088) (lf 1071986469458690250) (lf 17046757502)) (node (lf 1035927981531652230) (lf 7315497035) (lf 132507192074449) (lf 116561655005256))) (node (node (lf 40134926082057) (lf 12550856883) (lf 136903762026697) (lf 3260687)) (node (lf 47832447049751) (lf 855786745484361882) (lf 6174670880) (lf 12080021509)) (node (lf 10671579287) (lf 116561655931012) (lf 15906726061) (lf 100065759117336)) (node (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 2039929) (lf 128657222615126))) (node (node (lf 1679533) (lf 846776247694688404) (lf 120410684874907) (lf 3309861)) (node (lf 119307817394327) (lf 12685058205) (lf 1071984270166999238) (lf 16107217008)) (node (lf 2886000675) (lf 127008023060679) (lf 61030076833839) (lf 126455112319016)) (node (lf 4094042157) (lf 16040845519) (lf 1702429935492874298) (lf 139654620758136))) (node (node (lf 1319057) (lf 855785096552431766) (lf 14832853197) (lf 3162439)) (node (lf 10404369013426501156891) (lf 140200551866543) (lf 1117024664621465800) (lf 12483354682)) (node (lf 30239321546787) (lf 128107668971721) (lf 140203773452495) (lf 116560447045686)) (node (lf 1433647) (lf 1744981) (lf 141304358887615) (lf 1433647)))) (node (node (node (lf 1351813) (lf 62125695688745) (lf 122610110881943) (lf 3227913)) (node (lf 117110136348821) (lf 105016045559979) (lf 140202699579599) (lf 3195259)) (node (lf 1302559) (lf 1613893) (lf 1071985919098699946) (lf 12214255633)) (node (lf 26940786663433) (lf 6241755205) (lf 141303419347153) (lf 128656283091016))) (node (node (lf 110512261243017) (lf 4026966052) (lf 1117012018962530504) (lf 3227925)) (node (lf 118208171548823) (lf 4094124061) (lf 884804) (lf 12483338298)) (node (lf 14966579351) (lf 56629748359235) (lf 1957999) (lf 117657945423896)) (node (lf 10994520702001000833058) (lf 6375989319) (lf 136904835801273) (lf 128657491050586))) (node (node (lf 9961593105864873607174) (lf 4161200166) (lf 990912328639266970) (lf 3227943)) (node (lf 119309428007061) (lf 4228341807) (lf 1071984270166769830) (lf 17046741118)) (node (lf 29140078338083) (lf 1035945575865442438) (lf 132507192090855) (lf 100067638165556)) (node (lf 7315365933) (lf 5436448841) (lf 15906611389) (lf 7315365933))) (node (node (lf 1812111379) (lf 136901614297269) (lf 995415378645057692) (lf 3162443)) (node (lf 119857371906203) (lf 860289795624386718) (lf 1117024664621220008) (lf 14228185172)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 9372026984762097385646) (lf 128655075131446)) (node (lf 7449485359) (lf 5704810516) (lf 140754602934462) (lf 7449485359))))) (node (node (node (node (lf 548883) (lf 11879702699) (lf 990910679573217428) (lf 141304358969585)) (node (lf 46731190509587) (lf 136901614280873) (lf 6376054863) (lf 3342673)) (node (lf 6241361941) (lf 4228259873) (lf 495455339819909162) (lf 15436144742)) (node (lf 88858040197222780681601030) (lf 12175328519692063703115) (lf 62129789829168) (lf 117660227125306))) (node (node (lf 319495) (lf 91882494582086001678942224) (lf 999917328870719638) (lf 3244301)) (node (lf 30238247673875) (lf 105015911276715) (lf 6376103969) (lf 1106053)) (node (lf 6375596055) (lf 46734412161093) (lf 7584194637) (lf 15435874321)) (node (lf 26391030824968) (lf 14832738507) (lf 9445818464107209818288) (lf 126458065109076))) (node (node (lf 630829) (lf 101716973740181) (lf 423388948615217178) (lf 3162395)) (node (lf 963870386419851398) (lf 11658617006051033448476) (lf 61029808136231) (lf 14362001413)) (node (lf 270367) (lf 56630687883331) (lf 69826572574823) (lf 98967321215016)) (node (lf 129205167055019) (lf 14966989007) (lf 1153058409375531192) (lf 136354877866086))) (node (node (lf 1695903) (lf 101717107957927) (lf 6241869853) (lf 3178801)) (node (lf 7969822190145161576584) (lf 8523341879) (lf 136904835915977) (lf 11274616839)) (node (lf 3557105701) (lf 40136872591368) (lf 140203907735759) (lf 126455917625396)) (node (lf 11879686309) (lf 132505178579145) (lf 2089087) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 11745452199) (lf 1761367) (lf 3187075)) (node (lf 46732801155093) (lf 1116994424628740264) (lf 8523603999) (lf 3178861)) (node (lf 12684861595) (lf 4161241120) (lf 130307900137643) (lf 16643981319)) (node (lf 127005875314855) (lf 128656686547147) (lf 132507192107241) (lf 131953878499386))) (node (node (lf 1368199) (lf 1080961229026328720) (lf 136903762043081) (lf 3162383)) (node (lf 47832447000599) (lf 855787295844221082) (lf 6308986912) (lf 10201636888)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 132507057873101) (lf 17046683665)) (node (lf 128105521225897) (lf 15906513101) (lf 1859763) (lf 139652204838996))) (node (node (lf 1679493) (lf 846777897163571364) (lf 121510733439131) (lf 3178789)) (node (lf 17593863946260) (lf 12685107373) (lf 131407277777123) (lf 15436128358)) (node (lf 88521290514576) (lf 98531217821735768159698950) (lf 69826572574767) (lf 116559507521576)) (node (lf 3288703019) (lf 16040714443) (lf 876635) (lf 139653681234026))) (node (node (lf 270353) (lf 855785096552530086) (lf 121510733455565) (lf 3350935)) (node (lf 32437673631771) (lf 105015911309487) (lf 136905372803241) (lf 12214255623)) (node (lf 94569275629700) (lf 128106595147913) (lf 131407411994799) (lf 139650057355316)) (node (lf 15906218149) (lf 14430150867) (lf 69826438225983) (lf 15906218149)))) (node (node (node (lf 565253) (lf 16040583343) (lf 5839044630) (lf 3260675)) (node (lf 99516339658901) (lf 1531963) (lf 122610245099679) (lf 3309935)) (node (lf 14832345237) (lf 4765294659) (lf 1071986469458690218) (lf 10200743953)) (node (lf 1384489) (lf 5436448837) (lf 141303419363505) (lf 117661166649416))) (node (node (lf 79790579942186610048679940) (lf 102266796671155) (lf 119311307448473) (lf 3293455)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 15772475619) (lf 12080685108)) (node (lf 12819095707) (lf 116561924366468) (lf 16175177933) (lf 102264782405656)) (node (lf 8560118009301034123400) (lf 1695823) (lf 141303956185305) (lf 131955757547606))) (node (node (lf 918828892453732484) (lf 846777897163456660) (lf 999920078253867210) (lf 3326245)) (node (lf 101715094462601) (lf 851282596235411612) (lf 1071984270166999206) (lf 16643981317)) (node (lf 23092294615075) (lf 127008023109831) (lf 69826438291535) (lf 128654135607336)) (node (lf 7315267629) (lf 1712209) (lf 17248919773) (lf 7315267629))) (node (node (lf 1450129) (lf 855784546461073558) (lf 14832853149) (lf 3227975)) (node (lf 120409073885339) (lf 140200551866527) (lf 1117024664621465768) (lf 13422362631)) (node (lf 56627600613411) (lf 8560262142083443769540) (lf 140203773452463) (lf 117659958689846)) (node (lf 3288719403) (lf 51132995510293) (lf 141304358756543) (lf 3288719403)))) (node (node (node (lf 1613957) (lf 7583703087) (lf 999917878962176198) (lf 3260681)) (node (lf 810733705035423876) (lf 105016045559963) (lf 140202699579551) (lf 3219847)) (node (lf 2214846487) (lf 4899512387) (lf 1941613) (lf 12482723857)) (node (lf 26940786647049) (lf 7315497029) (lf 141303419347121) (lf 131954818023496))) (node (node (lf 6198790635083801870468) (lf 4026966036) (lf 977398781112287384) (lf 3277077)) (node (lf 118209782161559) (lf 33539064504365) (lf 884772) (lf 13422362629)) (node (lf 14966841503) (lf 47834058006599) (lf 62129856929895) (lf 126454038577176)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 140754200363224) (lf 136354072559706))) (node (node (lf 1302663) (lf 4161200150) (lf 999919527894007962) (lf 3309863)) (node (lf 119309428072601) (lf 4228341791) (lf 1071983720075411622) (lf 1105937)) (node (lf 3020202019) (lf 1646665) (lf 140203907735787) (lf 102266661453876)) (node (lf 11879686315) (lf 7583965261) (lf 17181802716) (lf 11879686315))) (node (node (lf 1812127763) (lf 101717107875993) (lf 1826911) (lf 3195211)) (node (lf 1286173) (lf 1144019321196232862) (lf 1925227) (lf 14362001415)) (node (lf 30239724199971) (lf 8560262142083443769480) (lf 1974385) (lf 131953610063926)) (node (lf 3154468903) (lf 50583239688212) (lf 1153061708313116862) (lf 3154468903))))) (node (node (node (node (lf 548899) (lf 11879702695) (lf 972894631594852500) (lf 17249018097)) (node (lf 46732801122323) (lf 136901614280857) (lf 8523604055) (lf 3277149)) (node (lf 6241624093) (lf 4094042145) (lf 131407546245323) (lf 15704342535)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 508967238280806448) (lf 119859250413626))) (node (node (lf 581639) (lf 132503030849705) (lf 119311441764553) (lf 3260685)) (node (lf 47830433718291) (lf 105015911276699) (lf 6376005665) (lf 1089553)) (node (lf 6375858207) (lf 5167980613) (lf 7584194605) (lf 15704342545)) (node (lf 128105521160359) (lf 15906480331) (lf 9445818464106941382832) (lf 128657088397396))) (node (node (lf 9887797121271134814212) (lf 103915996995733) (lf 122610379350219) (lf 3195163)) (node (lf 1253401) (lf 103916399665325) (lf 7382818886) (lf 14362386518)) (node (lf 2214830105) (lf 56630687948871) (lf 62129856897103) (lf 100066832859176)) (node (lf 102266259734699) (lf 16040730831) (lf 1040491) (lf 139653412798566))) (node (node (lf 1695919) (lf 105015777091751) (lf 6241820749) (lf 3211569)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 136904835915945) (lf 11275395112)) (node (lf 3557138469) (lf 43985364631560) (lf 140203907735727) (lf 128654940913716)) (node (lf 12685025453) (lf 941365585509941392) (lf 8523735135) (lf 12685025453)))) (node (node (node (lf 73733) (lf 12819226795) (lf 52232641372183) (lf 3195139)) (node (lf 46732801187861) (lf 1116994424628740248) (lf 69825364418591) (lf 3309933)) (node (lf 14832345243) (lf 34088887386144) (lf 131407411765419) (lf 16644104312)) (node (lf 127005875364007) (lf 1679437) (lf 132507192107217) (lf 136351925076026))) (node (node (lf 1630343) (lf 12282405043) (lf 119311441666201) (lf 3211535)) (node (lf 47830836371475) (lf 855787295844155546) (lf 51683221176352) (lf 11274616837)) (node (lf 12819112095) (lf 117111747322053) (lf 132507057873069) (lf 92369177608216)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 1728691) (lf 119861129461846))) (node (node (lf 1417373) (lf 846777897163571348) (lf 121510733373595) (lf 3195173)) (node (lf 17593863946248) (lf 12685107357) (lf 128108608643271) (lf 15704342533)) (node (lf 2617548835) (lf 118211393167559) (lf 69826438324327) (lf 117659019165736)) (node (lf 3020251173) (lf 14966972615) (lf 876603) (lf 136355548954736))) (node (node (lf 401425) (lf 855785096552530070) (lf 14832853205) (lf 3178821)) (node (lf 10404224882845128286226) (lf 105015911309471) (lf 132506789159081) (lf 12214919222)) (node (lf 98967590576260) (lf 128107668906181) (lf 140203773485263) (lf 102266795671606)) (node (lf 15906349229) (lf 14698586323) (lf 69826371108926) (lf 15906349229)))) (node (node (node (lf 1122437) (lf 1450033) (lf 51682885550102) (lf 3178761)) (node (lf 117108525703317) (lf 279256166205571098) (lf 140202699612367) (lf 3252619)) (node (lf 14832607389) (lf 5033730115) (lf 1071986469458493610) (lf 11274616849)) (node (lf 26940786663461) (lf 6241787981) (lf 141303419347177) (lf 119860189937736))) (node (node (lf 79791760533807327459983364) (lf 1482805) (lf 136903762026649) (lf 3178773)) (node (lf 84023517438318590189256710) (lf 4094124085) (lf 15705358563) (lf 12214902838)) (node (lf 14966579355) (lf 1630279) (lf 16175177901) (lf 109961363914776)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 141303956185273) (lf 136353804124246))) (node (node (lf 385055) (lf 1499191) (lf 999920078253867162) (lf 3162407)) (node (lf 119309428007063) (lf 1564735) (lf 8781695141208057757862) (lf 16644087928)) (node (lf 1351717) (lf 963883583378350214) (lf 69826438291503) (lf 131952670539816)) (node (lf 4094009381) (lf 5436465225) (lf 17248919741) (lf 4094009381))) (node (node (lf 1712273) (lf 101717107974313) (lf 14832804045) (lf 3260743)) (node (lf 120409073901723) (lf 140200551833775) (lf 1080992019110232232) (lf 13422878792)) (node (lf 30239724216359) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 119858981978166)) (node (lf 3288719399) (lf 6174711876) (lf 140754603065566) (lf 3288719399)))) (node (node (node (lf 1105927) (lf 3288703017) (lf 999917878962176150) (lf 3326217)) (node (lf 954848893111279748) (lf 103916399648939) (lf 1004422578034032798) (lf 3277179)) (node (lf 4228128799) (lf 46734412128323) (lf 7584194667) (lf 13422362641)) (node (lf 26391030841380) (lf 7315628109) (lf 141303419314385) (lf 139651399532616))) (node (node (lf 7379382255801213173892) (lf 3557064724) (lf 1117012018962530456) (lf 3211543)) (node (lf 118209782210711) (lf 33539064504349) (lf 557092) (lf 13422862408)) (node (lf 8191210140627843104918) (lf 56630151028807) (lf 69826572574827) (lf 128653061865496)) (node (lf 10994736881380318609451) (lf 7449862223) (lf 140754200363192) (lf 139652607492186))) (node (node (lf 1433735) (lf 3691298838) (lf 1810525) (lf 3162411)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 136905372803303) (lf 1187975)) (node (lf 3557072931) (lf 44535120437257) (lf 132507192090799) (lf 109963242962996)) (node (lf 11611234469) (lf 7583965257) (lf 17181802684) (lf 11611234469))) (node (node (lf 14295127719955) (lf 136901614297257) (lf 6376087639) (lf 3293515)) (node (lf 2214830101) (lf 1144019320927797406) (lf 61030211084363) (lf 14362402902)) (node (lf 56628003266595) (lf 8560262142083443753096) (lf 62129856946257) (lf 139650191573046)) (node (lf 4228243495) (lf 121510599237781) (lf 140203706269886) (lf 4228243495))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 990909030104334484) (lf 141304291852528)) (node (lf 29139004497941) (lf 136901614182553) (lf 6376054815) (lf 3342685)) (node (lf 10805813403) (lf 34088887386144) (lf 131407546245291) (lf 15704580202)) (node (lf 100617059377319) (lf 129207314800843) (lf 62129789599792) (lf 126456320278586))) (node (node (lf 1122439) (lf 132503030833321) (lf 136903762043093) (lf 3293453)) (node (lf 30238650343447) (lf 105015911211163) (lf 6241787937) (lf 1187973)) (node (lf 3468267126628559306774) (lf 5704851525) (lf 13429734148749316948012) (lf 16107044881)) (node (lf 128105521160357) (lf 14027432133) (lf 9445818463007429755056) (lf 131955623329876))) (node (node (lf 1286277) (lf 103916265447573) (lf 122610379350171) (lf 3244315)) (node (lf 18143619768341) (lf 103916399665309) (lf 7382818854) (lf 14630821978)) (node (lf 270365) (lf 98530627489893313900199942) (lf 62129856897071) (lf 102265856147496)) (node (lf 128654538801323) (lf 13893198023) (lf 1040475) (lf 131957099724906))) (node (node (lf 927837191354318982) (lf 105015642841239) (lf 6241820701) (lf 3244337)) (node (lf 1269787) (lf 8523341855) (lf 128108608430249) (lf 12080021511)) (node (lf 88253503491431971867082756) (lf 43985364615176) (lf 140203773485287) (lf 131953475846196)) (node (lf 15906250925) (lf 1080978823360118928) (lf 8523735103) (lf 15906250925)))) (node (node (node (lf 172037) (lf 16040452267) (lf 6308945990) (lf 3219847)) (node (lf 83417800140907063963435012) (lf 1116994424628641944) (lf 122610245099727) (lf 3342701)) (node (lf 12684894365) (lf 4161142816) (lf 129207851638955) (lf 17046683655)) (node (lf 1035923583082487942) (lf 5167996997) (lf 141303419363561) (lf 139650460008506))) (node (node (lf 1122313) (lf 12550840499) (lf 136903762043033) (lf 3244303)) (node (lf 47832446984211) (lf 846779546229620890) (lf 6308888608) (lf 11275378728)) (node (lf 14966595743) (lf 112163609419908) (lf 15906726093) (lf 98966247473176)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 15168323762) (lf 126458199326806))) (node (node (lf 1679517) (lf 828761849185206420) (lf 122610245001371) (lf 3227941)) (node (lf 17593863929864) (lf 12685058221) (lf 131407277777063) (lf 15704563818)) (node (lf 2885984291) (lf 127007486189767) (lf 61030076833871) (lf 119858042454056)) (node (lf 3288703013) (lf 16040714439) (lf 745531) (lf 139654083887216))) (node (node (lf 663569) (lf 828762948696850582) (lf 121510733455517) (lf 3342661)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 136904835670185) (lf 12482723847)) (node (lf 1368103) (lf 128106595131529) (lf 140203773485231) (lf 109963377180726)) (node (lf 8707709976289488486564) (lf 14698602707) (lf 141304358887647) (lf 8707709976289488486564)))) (node (node (node (lf 1220741) (lf 3288719401) (lf 122610110881991) (lf 3211529)) (node (lf 117110136316053) (lf 105016045559987) (lf 140202699612319) (lf 3187075)) (node (lf 8117414157133615939732) (lf 40686628405315) (lf 1062978719843958954) (lf 12080021521)) (node (lf 22542605918217) (lf 7315529805) (lf 132507057856721) (lf 126457259802696))) (node (node (lf 79791760605864921497911300) (lf 33538661720085) (lf 136903761928345) (lf 3195157)) (node (lf 100615985504407) (lf 4094124077) (lf 7315431461) (lf 12482723845)) (node (lf 12819095703) (lf 47833655337027) (lf 1080994218401956012) (lf 116558433779736)) (node (lf 1400875) (lf 5302214727) (lf 141303956054201) (lf 139652339056726))) (node (node (lf 647215) (lf 34638307581975) (lf 999920078253801626) (lf 3211559)) (node (lf 119307280490633) (lf 4228341815) (lf 1044962122311188646) (lf 17046683653)) (node (lf 2751766563) (lf 1035941177416278150) (lf 110621361578709332567638062) (lf 139649252048936)) (node (lf 7315234853) (lf 7583965263) (lf 17248788669) (lf 7315234853))) (node (node (lf 1543675923) (lf 101717107974297) (lf 14832803997) (lf 3342663)) (node (lf 102265185861787) (lf 140200551833759) (lf 1117020816129196200) (lf 14227767303)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 126456051843126)) (node (lf 4228259887) (lf 6174711828) (lf 140754603065534) (lf 4228259887)))) (node (node (node (lf 73735) (lf 7583703085) (lf 972895731106496662) (lf 3178765)) (node (lf 954862087519248516) (lf 103916399648923) (lf 1144036915261587614) (lf 3309947)) (node (lf 6375612447) (lf 5167947843) (lf 7315742797) (lf 14227767313)) (node (lf 22542538801160) (lf 14027432139) (lf 9445818464107210014896) (lf 117661971955796))) (node (node (lf 368669) (lf 32988905898004) (lf 1117012018962432152) (lf 3227927)) (node (lf 819742003801809030) (lf 4094074925) (lf 7248314404) (lf 14227767301)) (node (lf 1318945) (lf 56630687899719) (lf 62129856929871) (lf 131951596797976)) (node (lf 129204361732267) (lf 14027448523) (lf 140754200232120) (lf 128658296356966))) (node (node (lf 1695879) (lf 34088551759894) (lf 6241869909) (lf 3195179)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 132506789404873) (lf 10200743943)) (node (lf 29140078370853) (lf 43985364631620) (lf 140203907735783) (lf 116560312827956)) (node (lf 12684992683) (lf 101553901283135817486237712) (lf 17181671612) (lf 12684992683))) (node (node (lf 1220629) (lf 136901614297241) (lf 8523604059) (lf 3342667)) (node (lf 6241394717) (lf 4228358193) (lf 7449960523) (lf 14630838362)) (node (lf 56628540137507) (lf 1663051) (lf 62129722499121) (lf 109963645616186)) (node (lf 7449468967) (lf 121510330671253) (lf 17249067257) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b23e9c62d00b1 0x1c02c860d0d36 0x1f5e0bf81810fab 0x1f66298852f00a5) (w 0x12ea3edc5ff0be9 0x1a5c30f47dd82aa 0x1c3efc0450c12 0x182630480068fc3)) (q (w 0x18823f1c53b098d 0x18b4307c0450c1e 0x18b62ff85f88c43 0x14a3f2c2cd0fb1) (w 0x5943ef47e788e2 0xcfc26247df800e 0x1fae04283f68fd3 0x17d23f6c4b30b5d))) (q (q (w 0x2ac20847ef8ba6 0x1fce0bc82588fe3 0x96a3fac32707e9 0x2bc3eb47f78156) (w 0x18042fa47f98162 0x19a3fec5630ff7 0x11523ffc2f305e2 0x176a400c5ad053e)) (q (w 0x5e42634803874a 0x201e30185f4900b 0x942404c21300cd 0xf3c033480b82aa) (w 0xf3c404480d8ae6 0xfac213841c9013 0xe8e1d18802901f 0x9ba401c3270979)))) (q (q (q (w 0x107a408c22d04f2 0x19ca409c3eb084a 0xef426246738d2a 0x205e1a2840f102b) (w 0x8f240cc3511025 0x1ac440dc011001e 0x196634a8658903b 0x207e00980110979)) (q (w 0x108a410c33d0989 0xa0c2e048238922 0x8b413a826e904b 0x126c2b28066904f) (w 0x20ae23d841c9053 0xfe2416c3eb083d 0x17da417c013001e 0x9e413648318abe))) (q (q (w 0xb241554833845a 0x191634d8644906b 0x190a412c4ef1049 0x13a42dd46438d2e) (w 0x20e629a8052906f 0x16ea41dc3350989 0x844033483d89ba 0x17dc41485f8907f)) (q (w 0x3c00680ce9053 0x210e2b885f49083 0x211611882ef0555 0x1312423c543098d) (w 0x14cc41c48498a86 0x212e24485ec9073 0x21361ee847b095d 0x33a427c4a706cd))))) (q (q (q (q (w 0xf7425748518292 0xb3c299805290a7 0x146c2c2485585a2 0x215e2ad88068b0b) (w 0x1afa42cc42f0b81 0x5bc137485b905e 0x217e25984d090bb 0x16fa430c2850b79)) (q (w 0x5bc12c4863850a 0x15862b084d090cb 0x1f9a416c4291059 0x11cc07b47e788e6) (w 0x33a433c45b08a6 0x108c37e48698062 0xcca435c029005a 0xd4c2b0486d875a))) (q (q (w 0x21be1d183888ac3 0x177c2ee84771071 0x21ce1f6845490e3 0x19e243ac3a10665) (w 0xc9c25c46798d2e 0x21e6045823a90ef 0x182243dc33f081d 0xb5415446098c16)) (q (w 0x21f604583f68c17 0x11243fc1631005 0x147443b461f8c3e 0x220e15a82389103) (w 0x524442c2b50615 0x2226043823a910f 0x222e0a182e1061d 0x223617080b104b5)))) (q (q (q (w 0xc42447c3dd0b01 0x104a448c1d5039e 0xbfc11d48938156 0x18863108058912b) (w 0x3a424382e1024d 0x32a074c147015e 0xc42093c087028a 0x1a6c30648978292)) (q (w 0x226600386570c1b 0x12e244dc2d504e5 0x18142de489d8a3a 0xca425c489f89ba) (w 0xb5c12d451f8a3e 0x228e0bc84c89143 0x2282452c51b0bc1 0xc9425c48a78156))) (q (q (w 0x22ae0ca83089153 0x131a456c45d080d 0xf742c448af8a72 0x22ce16482509163) (w 0x16ba45ac38b08b1 0x18042ed48b7896a 0x22ee30085dc9173 0x214a45ec38b08b5)) (q (w 0x14dc2ee48bf8292 0x230e14185bc9183 0x9ba462c2b30bc1 0x147425d48c784fa) (w 0x232e23e84a89193 0x8842c148cd87ba 0x23462228388919f 0x12aa469c0a10821)))))) (q (q (q (q (q (w 0x58c11e48d58292 0x23660b184bc91af 0x1b7636e86a70011 0x144246dc17f098d) (w 0xc9c25f48dd8966 0x23860b1823891bf 0x12e2471c3dd0951 0x20ec1ba48e58a36)) (q (w 0x23a6217886291cf 0xa3a475c1630975 0x93a476c28b012e 0x14e42fb48ef851e) (w 0x17da478c2d50b06 0x5e40ce48f3915e 0x23de29d84c491eb 0xe2a47cc22f0555))) (q (q (w 0x28412d450d8a1a 0x23f618c84b891f7 0x104247fc47d11a9 0x524258490188fa) (w 0x18bc02c490387ba 0x96c3fc82588c5f 0x241e16482f8920b 0x2426300855f0be9)) (q (w 0xf74485c32706bd 0x243e29c8580921b 0xc3a287c50f0561 0x52418549118442) (w 0x94448ac2b31227 0x246611885ae922f 0x12ea48dc2210b11 0xcfc485491d8a4a)))) (q (q (q (w 0xbbc139490b87ba 0x248616a85fc923f 0x2cc31886910c81 0xafc11c492380b2) (w 0x2152493c15f124b 0x1d82494c75f0d82 0x1da242ac6c510aa 0x4441688403084e)) (q (w 0x6c203492b87d6 0x24ac41c892d802e 0x177c494885507d6 0x11f420748559172) (w 0x20e2495c33f1253 0x1e52497c0170222 0xcba498c7bb0862 0x6c3e185bb0862))) (q (q (w 0x24d62e587989267 0x24d421885cb0f91 0x1a5c31549319262 0x1f242e587ba8c57) (w 0x1fa449885bb0f77 0x14cc2c586011266 0x14e42af855b1172 0x24ce49589349263)) (q (w 0x24cc3dc85cd0f09 0x1ee62188839059a 0x1ee435e892b0d8d 0x1e1a3dcc7bb0862) (w 0x20e416687bb8b9a 0x10243dc86cb0f7e 0x156c45c892f1262 0x42c22c47b98abe))))) (q (q (q (q (w 0x101c00d838b1072 0x22e4497853307da 0x1ee62ad85630f72 0x20e416685cd0f01) (w 0x24c63d286c11172 0x108a3dcc55b0f72 0x156c498493386ae 0x17e409b84229263)) (q (w 0x16c212849b06ae 0x24e63868066926f 0x19c1f589370805 0x1ec249bc70d0f6a) (w 0x1e0c2ad893b8b9a 0x109c3628839059a 0x24bc49b858b0b76 0x18043dc89311172))) (q (q (w 0x1ee62af85630aca 0x21dc15988790e69 0x17e2498c8b90a36 0x24de03387ff0936) (w 0xf9449ec3a90bb5 0x1d4a2cbc597127f 0x23ac3a7c74f0b96 0x168c28d85291283)) (q (w 0x1b924a1c2f9040e 0xbd4033894591c2 0x13a427585971286 0x126424d84910566) (w 0x180c36e85f70bea 0x52404580ce9287 0x1b9437c86e10062 0xa2417a80670dea)))) (q (q (q (w 0x14cc1f24947846a 0x81c4a4c59f0b4a 0x10ac4a3827d05f2 0x16f42dd8427085e) (w 0x17dc24c849b1286 0x250e36e86030bea 0xb4a2c6c58d127d 0x176c2d3811503ca)) (q (w 0x16c449887b8927f 0x163449f85d90f73 0x16f42dd82870856 0x250c2b1823509d6) (w 0x1ee22c6c6030dba 0x22e42c585bb085e 0x1ee630186dd1286 0x1ee408a823505a5))) (q (q (w 0x4dc40784789263 0x2514033849b0bf2 0x1594159893100a2 0x180c36e89430ac6) (w 0x16363dc81150b1a 0x21ac03381331179 0x12441f784710bf2 0x180c20587b90b1a)) (q (w 0x15942b1855b0dba 0x10ac41b458d9286 0x1e043fa877e8f73 0x5c00d8404906f) (w 0x24fe1f588711263 0x162c2fa84911281 0x14a428d85bb09d6 0x180c3dc858d1176))))))) (q (q (q (q (q (q (w 0x1bfc2e587069283 0xc9c49a8794928f 0x173c3d047958972 0x1ff23cac7950f02) (w 0x1ee43ca49358932 0x251c49b47958c06 0x159417885f69297 0x1e544a5c94b129b)) (q (w 0x1e5649a86030dba 0x146c45d894b0b19 0x180c3dc86dd0f2a 0x251449b458d926a) (w 0x250427582b3129a 0x163421385bb127e 0x163649a86030dba 0x250c14c886f0a29))) (q (q (w 0x14a42ad88bb0bee 0x20fa14cc9350c06 0x105c26c87958056 0x20f426e85f70936) (w 0x1b74301855f1212 0xa642c64417926a 0x19c09b89328533 0x17e42fa886b0aca)) (q (w 0x102c14c849107de 0x24d430187b90dba 0x11c41c54299882e 0x4cc2c6c45508b6) (w 0x215c435856500ce 0x12441f785f90bea 0x24d436e86030816 0x20e422f86c6907f)))) (q (q (q (w 0x162c2de828905a2 0x117445c85df10aa 0x1dfa42ac6030b62 0xfd419387990b9a) (w 0x126c2fa885710aa 0xa6441f893500ce 0x102c36e86030f72 0x1dc43f9874a90ab)) (q (w 0xb5442a87a310d7 0x10bc40782f70ffe 0x180c3dc83570842 0x19c24d8417026e) (w 0x1d6a407c9350dba 0x16f414187650b9a 0x1ffc14c880f09d6 0x19c24d860310ae))) (q (q (w 0x9623ffc9350dba 0x1d3a407c17905aa 0x165c2d1880f0a52 0x1ffc2b282071292) (w 0x1b743dc8935107e 0x172c3ba474f8c06 0x168c294874f0ef2 0x81c17a89490b2e)) (q (w 0x24d441f87ff0aca 0x1d3e30186dd0f72 0xb4443888770f45 0x1b2c3b187971072) (w 0x146c14c84170e9e 0x1ee44a485970b46 0x159430186dd126a 0x252427587ff040e))))) (q (q (q (q (w 0x1b743ff8565040e 0x20a449a86030f72 0x165e49a86dd0c06 0x9623a7c4eb1185) (w 0x5e4479477585ae 0x1bb4301874f0dca 0xac14c86e91022 0x105c2cb87030052)) (q (w 0x22ec2948946882f 0x1ba44088417120e 0xa4015805b00ba 0xa6614c883f0b2e) (w 0x93c12581110139 0x165e30185ba882f 0xb4a3a7c13b05f5 0x103a3ffc04f00a2))) (q (q (w 0x203e24184af076a 0x20a623b847500a5 0x7b408583a300a5 0x177c439883f88a6) (w 0x14da42ac3ed08da 0x9aa437c04f009a 0x65425d48c38316 0x19c634b867091e7)) (q (w 0x241e02c862b0cc5 0x17f2499c4850821 0x171c3d048af915e 0xcd41e983748f43) (w 0x24de1f785ae926b 0x24fe10a816f0359 0xaa24a0c4910bf9 0x82c1584943845e)))) (q (q (q (w 0x25160ee82a88417 0x12aa4a3c0ab0e6d 0x10dc071494988ba 0x71c154494b8072) (w 0x254601c80dc929f 0x170e27784370b85 0x8ea4a9c4ef0b79 0x7d412c495580fe)) (q (w 0x183400341f783ee 0x11434486268c1b 0x8040ff82588c4f 0x256609f84b092af) (w 0x71a4adc3d3095d 0x18ac02c495d83c2 0x257e0e082a88c57 0x14a4b0c7d90bb9))) (q (q (w 0x32a296c52b0a5a 0x17143d249638102 0x142e285845892cb 0x136a4b3c3ef0835) (w 0x15a428849698966 0x169a4b5c3870966 0x17724b6c59f078a 0x76c115496f8a52)) (q (w 0x25c60b481c683b7 0xe2a43ac01b10e9 0x640b549738742 0x25d600c816c82d7) (w 0xcca197c01b065d 0xac0c743338036 0x6460158190831f 0x8aa038c0710295)))))) (q (q (q (q (q (w 0xa4061414b80e6 0x30601480c08187 0x202205fc029017d 0x9c01e422b805a) (w 0xee013803a807b 0x27a114c0730451 0x5c04e409f802e 0x26e00b809a813b)) (q (w 0xf921f3c07507cd 0x6c19843e580ea 0xd5e01683568663 0xd621aac02d06a9) (w 0x1d41f44359805a 0xfa600d886c80eb 0x5b2039c07303b5 0x3c047416d83ba))) (q (q (w 0xde0068036811f 0xca0edc06f07bd 0x3401a4033801a 0xcae009832a806b) (w 0xd2a1a4c0250691 0x941a3434b804a 0x60e0118182868f 0x2ca0c2c0230309)) (q (w 0x440b340b38042 0x3e007809082cf 0x2d2048c06d0445 0xb440640b58042) (w 0xf7e11788348447 0x170a404c2871295 0x14ec3f445c3850e 0x1f5e01187d6901b)))) (q (q (q (w 0x1a3fcc0210ff1 0x184c00346118c22 0x184e3128044800f 0x112311c6230089) (w 0x18c402c40458c52 0x16631980588c4b 0x1742314c69f0ba1 0x1a742e846318d32)) (q (w 0x18ce34b86548ba3 0x18da32ac6970cb9 0x1a6c32646378d36 0x197634d865e8c9b) (w 0x18c232fc69b0cf5 0x1a5430c46318d36 0x18e634a86388c33 0x193a31fc6950c7d))) (q (q (w 0x1a54308464f8d2a 0x186e348861a8c23 0x1a33ac6910ce9 0x1a4430940078d22) (w 0x189634886248c27 0x16233dc6890cf9 0x19ac30e40598d12 0x194e33586528c3b)) (q (w 0x22022c66b0089 0x17c00440298052 0x7600e800880bf 0x22013c0270011) (w 0xb4004402b8056 0x16e02d8008805b 0x2202ec05d0011 0x1bfc004466b8db6))))) (q (q (q (q (w 0x1a2637880088cfb 0x22348c6e50011 0x1b8400446958e06 0x1a6637480088d2f) (w 0x2234dc6f50011 0x1c44004469d8e0e 0x1b6e38680088d3f 0x22370c6ed0011)) (q (w 0x1bf400446e58df2 0x2638480088dd3 0xda033c6a300cd 0x7c0194037803e) (w 0x7e00f80348067 0xca01ac069006d 0x1a400f403380d2 0xde00a803c803f))) (q (q (w 0x1ca01dc0150075 0x640b6403d8406 0x76350801c80e7 0x19aa013c015004d) (w 0x1a9c033416d8d4a 0x80e363867c80cf 0x1a42335c6b90d11 0x1b2c34a467d8d5e)) (q (w 0x1a4635586968d13 0x1a6a34ac6b30d31 0x1b3c34e46978d7a 0x1a6e36c869e8d33) (w 0x1b8234ec6d50db5 0x1b04372469f8d6a 0x1b1e36286e88d47 0x12ea004c6d10011)))) (q (q (q (w 0xb5c3f946db82c2 0x14440f085188dc3 0x1b9627185c083c3 0x93c12681e902d5) (w 0xb401584da8dd3 0x6400b82528ddb 0x1bd602780f68de3 0x8cc014802b04e1)) (q (w 0x1bf609c80c28df3 0x144237fc1390181 0x127a381c58f0b2a 0x93a383c05f00b6) (w 0x127a384c019002e 0x4d407b470d80c2 0x1d61e180748e23 0x20d60168029083d))) (q (q (w 0x21b602d805f0939 0x252e28c81e10389 0x18824bbc13501f1 0xdea4bcc3db07ae) (w 0x14524bdc3c3079a 0x11f43de41bf837e 0x12143d6497d8f6e 0x1e123d6c97d08fe)) (q (w 0x23824bec5c90b8e 0xca41fa497f856a 0x18ba4c1c4651303 0x173c3de463f8c7e) (w 0x148436d49858b92 0x262613f85bc930f 0x262e037806b095d 0x187a4c6c4e30b75)))))))) (q (q (q (q (q (q (q (w 0x9fc2df498f873a 0x264e11088b09323 0x187a4cac2210611 0x8842c349978cf2) (w 0x266e11088969333 0x57e15d815f0471 0x12a215dc0bb04d9 0x267e230899d87b2)) (q (w 0x1f524d0c2b50475 0x10724d1c17702e6 0x1c0431049a58176 0x11434749a78e46) (w 0x117c3fa468f8a4e 0x2676232899c9353 0x26ae23384650c1d 0xcba268c55909a1))) (q (q (w 0x101c21889ad875e 0x26be1f6846d0806 0xe8c4d8c71108b1 0x21544d7811100a6) (w 0x176c0f683ed125a 0x11521d1c46d0bbe 0x20fe2ef85db107e 0x1a1e022868708d1)) (q (w 0x215629183db0b01 0x23824d7c03106cd 0x23411d49b38566 0xc2a4dbc2bd136b) (w 0x26ee15a89b98286 0x160c2c0821912f1 0x263621b898c8433 0xfe2469c8d301b9)))) (q (q (q (w 0x2d24dec327010a 0x18fe12d89570c7e 0x184218ec31d07e9 0x187c4d5831d0fd6) (w 0x26fe315862f0fa6 0x187c4d5832907f5 0x6724e0c62b0fa6 0x26420fcc1f903fe)) (q (w 0xb5c3be41ff885e 0x17244bf87569387 0x5cc00f819e938b 0x187c31186090c32) (w 0x235a4e3c08d010a 0x272e3a089c98116 0x21f2415c0a11055 0xc7430649cd9356))) (q (q (w 0x20c30649cf8c3e 0xfd419483210c3e 0x18ac3e989ab07ee 0x274615985de8107) (w 0x150c3b149d388ba 0xca431049d58ece 0x27662e4876a93af 0x273c3e949c5938a)) (q (w 0xeec20749cf8c56 0xfbc21789a493b7 0x190e321861e934b 0x12ba4eec0bb01c1) (w 0x1dc20849df87aa 0x1a16309868493c3 0x278e09284830fa5 0xf561ea833b06c9))))) (q (q (q (q (w 0x1ee090807b01dd 0x2222090c8550c3d 0x26ac3e942bd857a 0x2796084809a9113) (w 0x279e25783950955 0xd8a4f4c13508b1 0xacc45240318062 0x238c07f84ae93d7)) (q (w 0xb7444349ed87ba 0x27c604683f693df 0x27a422949f388ce 0x27d6292858293d3) (w 0x26521e0c3c107cd 0x10dc37249f7856a 0x27e603789788dcb 0x100a4fdc3a108b1))) (q (q (w 0x10024fec3ed08da 0x12aa4ffc3eb084a 0x1602500c1470206 0x1882501c3db0736) (w 0xf5c1ed814305b2 0x281e30c8622940b 0x131a504c3a1065d 0x5241874a0b82e6)) (q (w 0x283e291860e941b 0x1143414a118fa6 0x9401084128d07 0x1bc03685869427) (w 0x285e0b188c8942b 0x100250cc0850c21 0x6c2044a1b8632 0x15642694409802e)))) (q (q (q (w 0x252e2d5894a943b 0x6c2040c0810475 0x104a50fc18b04fa 0x7f412e4a21866e) (w 0x4943e94a2384b6 0x4c405f4a258772 0x943078a24944f 0x28a613c826a944b)) (q (w 0x1f7a268c4b309a1 0xb8431547df82ba 0x12e2515c25b1446 0x8344ae4a1b9436) (w 0x6e2516c8f9055e 0xac20a8c1fb02a2 0xaaa0fdc2ab03be 0xebc0294a2f85aa))) (q (q (w 0x177c2ed82cb059a 0x14a518c3a308da 0x1f52519c2cf05a2 0x94251ac343068a) (w 0xc1c0aa8a378566 0x80610b820103f2 0x1f9a183c1650975 0x28e637885df0dba)) (q (w 0xbe409b812d01b9 0x28ee3ed85f90426 0x125c51ec07101b9 0x172436c8a3b0dfa) (w 0x1ae411685bf085e 0x14c00a80170e12 0xb4416484710dba 0x1c251cc2851472)))))) (q (q (q (q (q (w 0x290606e8a3f825e 0x5451d842f0dfa 0x28ee2ff85bf002e 0x1b3a521c12d0bf1) (w 0xb5c48a4a458b9a 0x1ad411986f10d72 0x16b42138930948f 0x1acc117866a9493)) (q (w 0x293609982f89497 0x80c14b821308aa 0x11ec23e87db0bf2 0x293e2ff85df0b5a) (w 0x90451d8a470d21 0x1af2523c0470466 0x5406f843710ee 0x1fc43484a51802e))) (q (q (w 0x1bf451f8a5114a7 0x293c52382970bf2 0x24b436080470d6a 0x176c28d86c50b5a) (w 0xb4a527c5ff0bbe 0x177c527822d0462 0x293e02480470bfe 0x1ae252ac3c908b1)) (q (w 0x29661188a578b92 0x29765278a5b8db2 0x1c40948a3f08a9 0x4c422a4a5f8b5a) (w 0x29862d686fd0186 0x16dc2ed851b14a1 0x297c53080dd01be 0x5c00a85c70406)))) (q (q (q (w 0x12143f886ab008e 0x24b43608a5d0d6a 0x293c36c86c50b5a 0x29461178a56949f) (w 0x297619483210fc1 0x1fac0b2815d011a 0x298e470867c94c3 0x116a532c5c90db1)) (q (w 0x299e1c580670266 0x215c2fc85650ac6 0x201e2d6804b100e 0x159c2b8857314cd) (w 0x121436c85f50bf2 0x299e2d6804b08f6 0x116a403c603100d 0x4cc2ee85750a0a))) (q (q (w 0x16b417c8a4700c6 0x17e43ed8213100e 0xf2c22d48078bfe 0xbdc03380f714d3) (w 0x84c2d68047100e 0x201e3ed85ff0bf2 0xbcc1528a6900cd 0x17e45338213100e)) (q (w 0x1b6410185ff0fb6 0x16b423d848508fa 0x158c2b6853694cf 0xbcc14b80670bba) (w 0x1f6c10980490096 0x1af2534c5ff0bf2 0x24c42188a6b90f6 0x1a244038a6d88f2))))) (q (q (q (q (w 0x299c2d680470096 0x291c460480794d2 0x157c03382f71183 0x29a440385670ae2) (w 0x12c3ed85f90426 0x80a403c5ff0092 0x1ae424a8a698b9e 0x28e43fb869094df)) (q (w 0x127417a86b50466 0xb5409d8a6f00ce 0x293c40385ff0092 0x15bc5224a398d8a) (w 0x17dc1e886b900ce 0x293c40385ff1472 0x125c5364a6f8d8a 0x11c025868914de))) (q (q (w 0x293c4038a670b5a 0x12c4604a6d8d8a 0x135a460c5ff0092 0x29be2d582630b72) (w 0x29bc2de84cf04e1 0x24c421883551182 0x19c24b813908f2 0x29b42b385730abe)) (q (w 0x12c51c85f707a2 0x201c2ff85ad008e 0x17da267c6c5149e 0x10d452948c18ace) (w 0x29b651e86aa9473 0x24c2537c87b0d11 0x1ad453385ad1472 0x28e636284cf0462)))) (q (q (q (w 0x15cc21b8a6b0d11 0xbc451f85f701be 0x125424b86ab00ce 0x1bf451c84790fe2) (w 0x201c26782310d6a 0x5c00a804b0bfe 0x1b145338a4f008e 0x201e3fa86bc899f)) (q (w 0x150c4024a39886e 0x24538c68914d7 0xc9c34b84e909c6 0x19f451c85bb07ea) (w 0x117413f82870d6a 0x8bc3594a398d82 0x29d63f886b494e7 0x8b453a4a778462))) (q (q (w 0x29e643e869494eb 0x117451c869114ea 0xdf251cc6c114ce 0x5402583790782) (w 0x238c35e43c18036 0x16d400483c114eb 0x117451c86050b6e 0x171c1014a3994ce)) (q (w 0x28e453ec46d14f7 0x1b1426786d9149e 0x29fe29485109473 0x133c36c8a7d149d) (w 0x16f427488069503 0x295a403c6c10c0a 0x1a5c21b869114ee 0x29e253bca6710f6))))))) (q (q (q (q (q (q (w 0x1a442de85d70de2 0x29d422e86e509c6 0x201c0048a770d96 0x293c22e8a810d82) (w 0x1b1426786d914ce 0x4ac03844cf9472 0x1aac095c0e501c2 0x1b04378869510fa)) (q (w 0x133c2df84050bae 0x54527845d1472 0x16b4023801b002e 0x201e2e786b8899f) (w 0x1b6251cc5c70db1 0x21fc35e4a4f8bf2 0x5c00a89dc94cf 0x1ad411088f493bb))) (q (q (w 0x8f404586ab04fe 0x58c2678a490d82 0x16fc33e86890012 0x10ac27784e309d2) (w 0xa1c2df48f5899e 0x176c22e83f494eb 0x1b0419384b90a36 0x23d435e84cf1492)) (q (w 0x176c28d858091eb 0x29de1ee83fb08ba 0x244c15988e50bb9 0x1ad414c86d905c6) (w 0xc9c53386af04fa 0x10ac21786910d7a 0x133c52486c10b76 0x1b62540c8f50b7a)))) (q (q (q (w 0xa5c48985f705c6 0x14e422e85df0566 0x2a040048a7707f6 0x8d413e82330d6a) (w 0x1af41938a670d5e 0x2924360842b0116 0x16ec21786910b7a 0x19f214bc4cf11ea)) (q (w 0xf0427788f591ae 0x20ac2574a778856 0x1782415c5ad0196 0xf744154a8191ca) (w 0x18140048a770d7a 0x1b0414b808b0292 0x52a415c4cf1492 0x640d881b5040a))) (q (q (w 0x23d453bc049002a 0x22c41585b70b66 0x292436082970c0a 0xc9c35e482b899e) (w 0xa1c533867c91eb 0x20ac355842f0b82 0x133c52486c106b6 0x38405c80709493)) (q (w 0x11c00b801501ca 0xf0452486bc94cf 0x1aac2178a670b6a 0x133c14b86051056) (w 0x241108a0c852f 0xa1434886050783 0x1ae416b82830cfa 0x1acc11686b5045e))))) (q (q (q (q (w 0x19f2415c5bb052e 0x1ae416b82831222 0x52411686b5045e 0xa5c35982850d22) (w 0x13743f986889223 0x19f441589110da2 0x8bc35c82d70506 0xa5c359822d0d6a)) (q (w 0x24462af8a649057 0x169426982050451 0x1b2c2b083e51222 0xb5c024804b0fe6) (w 0x8b435a822f0d72 0x1acc141867d0b6e 0x10ac2d585b9052e 0xb5c1e084cf1056))) (q (q (w 0xa1414186910cfa 0x8b435a822f0d72 0x1b62102c2970d66 0x1bc41178a4714ae) (w 0xa5c359822d040a 0xa5e2ad8a44840b 0xb5417486d90bee 0x8b435a822f0d72)) (q (w 0x15942b1806685d3 0x1fdc52086aa8783 0x11c00b80150dfa 0x1b14174822d0d6a) (w 0x133c14b85f4899f 0x108a14bc22f0d72 0x1a2403381371076 0x14e42af85650ac6)))) (q (q (q (w 0xa5c2d685f90bea 0x37420c8a66899f 0x133c51f89130d56 0x11c00b8015052e) (w 0xa5e17486f10566 0x1b62174c4110d89 0x37214bc29714a2 0x158605084cf827e)) (q (w 0x54171825b0616 0x296434f46f1802e 0x21e435586f11057 0x5c00a812a8de3) (w 0x28fc2fc483b808e 0x244609f830b05aa 0xb54133825b0d69 0x284208847b0bf2))) (q (q (w 0x5c00a891101ba 0xf042fa4911808e 0x1c2520c4190172 0x374521ca3f1486) (w 0x20ec48886c71482 0x1b640238017002a 0x1bc614b86950de2 0x1bc4488c8790d21)) (q (w 0x8ca378c2970d2a 0x8ca520c2f305ee 0x2916033894d05ea 0x12c3fe849508f1) (w 0x4d41564a47808e 0x291c03382f30bf2 0x177c024894d038e 0x1b2a523c5dd0a52)))))) (q (q (q (q (q (w 0x171436c4a4986a2 0x177429486cf148e 0x1bc415982b50cd6 0x1bc61f882970d2a) (w 0x291e24b85cb0405 0x158c2ad80670d9e 0x295e2fb85f90aca 0x1b1446a88d30d55)) (q (w 0x17d423d8499147e 0x117402380150ac6 0x16b437886a3080e 0x2904522801b002e) (w 0x101a14bc29714ae 0x6c00b85ad14fa 0xa5c520c6d911a7 0x8f214bc6f10d46))) (q (q (w 0x2bc51a46f187e6 0x236c0c0825b0d8a 0x98409b86b50846 0xcd452385f905aa) (w 0x1b3c08c84c7098a 0x158c2ad868900ce 0x1a84005855f0aca 0x14e414b85ad0d4a)) (q (w 0x103421186c6948b 0x96c2f680a108f6 0x291e19a85ad05c6 0x156452bc4c50d11) (w 0x17143674a598a72 0x1ad45238a5914cf 0x14e42e4866b0462 0x962522ca450db2)))) (q (q (q (w 0x98c35a8a5985c6 0xacc4b7426382de 0x1abc0d782150612 0x171412c869902f2) (w 0x1a2400a801905c6 0x16ac14b826309a6 0x1aaa131c82b148a 0x1b04357887904f6)) (q (w 0x1ae446982b512fe 0x25be11682310d2a 0xf4c1af84c3148d 0xc9c25c851b0b46) (w 0x138436086bd0d12 0xa2c46981ab09da 0x1ad45228297040a 0x1ad4171825914a2))) (q (q (w 0x98e14b826312de 0x1a240c0817f1469 0x2c4207833509b6 0x1a8400586c5015e) (w 0x17d423d85ab0d4a 0xb5412c816f04b6 0x1b642fb82610d6a 0x234e14b8a4504c6)) (q (w 0x235449884290d55 0x9042ef845d08f2 0x1264033894d0466 0x11c02588d30922) (w 0x17d409d847b0b5a 0x98c36c85f704c2 0x1a8a131c297148a 0x70c2894297925a))))) (q (q (q (q (w 0x2536300826291a7 0x1a7c16e82310cd5 0x29064a68a4092df 0x2872522c94d14c9) (w 0x5fc35786cb09da 0xb8c12c816f02e2 0x291433582310d6a 0x253436c85c50d32)) (q (w 0x11741fa83270d2e 0x28762d58a410d82 0x188c492c1651249 0xca41908a1d0c22) (w 0x1fac1fb83f5011a 0x2914335822f0d2a 0x1a94350800b08ba 0x24250eca410d82))) (q (q (w 0xc240b2819503ee 0xacc17182590472 0x8c42f086950d6a 0x1a643358529045e) (w 0x1b642bd85c50b92 0x296a522ca1d129a 0x199c5224a47929a 0x199e350800b0c22)) (q (w 0x8bc4d589250d29 0x1724522866b0cca 0x1a94005832107ea 0x2904360894d0db2) (w 0x6bc2c984d2948b 0x5fc35786cb09c2 0x16ac00a801902e2 0x1ad4171825902de)))) (q (q (q (w 0x253436c8263148e 0x10b452f80de84c7 0xc9c22f86970406 0x1b1c1fc83f70d56) (w 0x199c05780770146 0x96c0508a4504c6 0x287452386b505c6 0x253436c8a410d82)) (q (w 0x98e0238017002a 0x164e13182050c0d 0x27e448746678bc6 0x2c23d81250bfa) (w 0xb5413180090d42 0x1aac21486c6824b 0x287646a8411129b 0x10a4348814912c5))) (q (q (w 0x1a5450e847d0d8e 0x80c16b866b045e 0x24c4203845d08da 0x96c2d6801b002e) (w 0x8bc16b86b892c7 0x117450ec7eb0d66 0x287412d4a418d82 0x19aa522c9630d82)) (q (w 0x146c2f082d71002 0x117c25082030b02 0x17f429c82630012 0x2914523c2d508f6) (w 0x290436086670db2 0x29ca528c25b12c6 0xb5c03e866b010a 0x80c248845501ce))))))))) (q (q (q (q (q (q (q (q (w 0x10443638a4508be 0x1b642d68a4114a2 0x258c360825b0cce 0x160c042889492c7) (w 0x17dc11785390d2a 0xb8c16b86d90cd6 0x225616a82630012 0x11ec2fc85e90db1)) (q (w 0x5c203845d0952 0x290616a85ad0036 0x11742ed851b1129 0x1b0419383f5112b) (w 0x98c00483dd1482 0x96c44a8a1c9483 0x1214527489592c6 0x1094362841108f6))) (q (q (w 0x1a5c44a86a31262 0x258c12d82d51482 0x10b447a48958b5a 0x117c1018491083a) (w 0x199c36c83f707f2 0x1b1c03b80a10b5a 0x225405186ab015e 0x1acc12080dc8ccf)) (q (w 0x177c159823b14be 0xfdc22e845f0406 0x199c0238017002a 0x28c35580770142) (w 0x10a44984667912a 0x1b1c35586670d46 0x16b444a80af0146 0x22561ee84b08ccf)))) (q (q (q (w 0x1b1247ac57300cd 0x117435e8203119a 0x101c219846d0852 0x1aac04286a31262) (w 0x5c15a80810476 0x8c435c85ad0036 0x199c34f822d0d2a 0x1b02040c2630012)) (q (w 0x11743e9892d1356 0x25e42c084a90776 0x7c4208840f0162 0x125424880670d8a) (w 0x1a94350800b092e 0x11ec13180090b5a 0x117422f82968ccf 0x255c2c148cd8b5a))) (q (q (w 0x124410149638436 0x12ac05888cd0d8e 0x27e430f81431456 0x1a8400583d707b6) (w 0x11ec13180090d4a 0x23343338202943b 0x258c23d8a1d0952 0x292a333c2630012)) (q (w 0x184250ec2b7057e 0xc4c11c8a4182b6 0x1b041fb83f5011e 0x1f4c31784330c6e) (w 0x103c35580b101be 0x1b1406187f10822 0x5400584970922 0x20435286a1002e))))) (q (q (q (q (w 0x291634b847b04aa 0x1844221831507e9 0x18dc007815901da 0x18bc11d82390c8a) (w 0x52434a82030fa6 0x19ac1178a4505c2 0xc2418882d7094e 0x22c42c483d7143a)) (q (w 0x1a840058667043e 0x28fc23d80810d4a 0x98c0048963008e 0x1174233829681db) (w 0x16b407681470956 0xf2446840ed88f6 0x17842f785110887 0x199e2d5804b0bba))) (q (q (w 0x30c48980dd0d55 0x125c24882d70482 0xf241c486b90466 0x28fc2898511053a) (w 0x5c00a804b0bde 0xacc12a85ab008e 0x12c22142338cce 0xa7614e81c48483)) (q (w 0x90428885170ade 0x1a6433382330bb6 0x124076851b0a3a 0x3b613180090b56) (w 0xb8c119c5390bd9 0x16ac2ed82410a22 0x3b436c85c50d32 0x46c041424188f6)))) (q (q (q (w 0x1a5436084ab02ca 0x15240a6822f08da 0x17b425d866b0406 0x17242e3825b04b2) (w 0x2c22e82e312c6 0x90428d86a50d42 0x98c00480ed0db2 0xc843ea43c988f6)) (q (w 0x12e42a4811b029a 0x9642f6830b0976 0xacc171896304b6 0xf2449685df0d82) (w 0x1a8400582410a36 0x1b6404085ad0d4a 0x11ec131800901da 0x90407685928483))) (q (q (w 0x161c18184b081db 0x117452384ae8483 0x242c382410606 0xb542fe853904c6) (w 0xf2617186d901da 0x87c17f89b512f1 0x2435286a10016 0x26ac4f8444384c6)) (q (w 0x160c29289790b27 0x17f429c800b0886 0xb5c335822f0d2a 0x98c00483d70fa6) (w 0xb7c35286a105c2 0xb8c36c80ed05aa 0x1b1447f86908fab 0x1094219845d0406)))))) (q (q (q (q (q (w 0x1a8c498840708da 0x5c1ee86970faa 0x98c00485ad0036 0xf2422e82968fab) (w 0x17f429c87d50482 0x16b416a82e30db2 0xa5e07682630012 0x12a40a4847d1299)) (q (w 0x11b422e82030962 0x6c00b8931080e 0x287418443c98b5a 0xa5c1318009043e) (w 0x255c1de8a108fab 0x1a8400585870b12 0x234613180090d4a 0x160405a8a0f0c79))) (q (q (w 0x5344e783bd0906 0x1abc14086950472 0x23440fb8221060a 0x5240a386ab01ba) (w 0x12c4254813f023e 0x1a8400b80150016 0x20413180090d4a 0xa5c12d80a104b2)) (q (w 0x23461e486c10faa 0xef415988a50b01 0x48c25187d30616 0x96c13180090d42) (w 0x2c3ea89ab052e 0x11741e486c10d4a 0x139c36548ff91a2 0x102c2078439068a)))) (q (q (q (w 0x1f4c35580b501be 0x23fc25781430292 0x7dc11086af035e 0x5c00a8019042a) (w 0x20413180090d42 0x9640b7825b0142 0x1f544d5863d052e 0xf2436086a50016)) (q (w 0x23341018a5f040a 0x20602388d108ba 0x2042c489eb0611 0x98c00488d108ba) (w 0x139c0d74081852e 0x6040a586af0d96 0x5400c81f102ea 0x292a102c16f0092))) (q (q (w 0x51c18582b90582 0x10b420e48cd852e 0x2c405386c70d56 0x1a5c10288cd13f2) (w 0x1a84005808107ba 0x3b413180090b5a 0xa5c12d80a104b2 0x4041fb40818faa)) (q (w 0x3f41fb40ed820a 0x3b6076830b01fe 0xa5e1c9839507e9 0xe5610d89570b0d) (w 0x26823eac5491095 0x8c435c884b8116 0x20434f822d0d2a 0x23362d6892d0d82))))) (q (q (q (q (w 0xc2a415c0811055 0x129410d821f024a 0x98c00485810b06 0x1a5411886b9056a) (w 0x496040869f045a 0x99e17b82671479 0x49429c85fd04c2 0x11ec16985e10a36)) (q (w 0x1240238017002a 0x1b044db88cd0d56 0x8b434a85ad125a 0x20434f82310d72) (w 0x99a092c82b0db2 0x1a7c0238017002a 0x2ec17442678102 0x28fc2fe42e98142))) (q (q (w 0x5c00a826701ba 0xb6c4fc48d1808e 0x27dc0af858905b2 0x234413d867d0442) (w 0x98c00486a10016 0x8c435c822d0d2a 0xb4c45280810d3e 0x23343558049008e)) (q (w 0x16b449686c1136e 0x8c435c822d0d2a 0x26ea452c0810d3e 0x87c4fc88d185b6) (w 0x146c2c085830436 0x11c00582d30bc2 0x98c00486a10092 0x16b449686c1136e)))) (q (q (q (w 0x8c435c822d0d2a 0x229429c80810d3e 0x20ac36c812505d2 0x233435580810d3e) (w 0xb5423d85fc824b 0x99a415c91311aa 0x986040869f04c2 0x1b3c0b2854113f1)) (q (w 0x12a425586670286 0x17dc23d85d31402 0x20ac35582610bfa 0x98c00486a10016) (w 0xb4c29c812508ba 0x220c15a8049008e 0x8c435c822d0d2a 0x8ec53280810d3e))) (q (q (w 0x1a5411886b9056a 0x986040869f045a 0x161c18481471409 0x1a94350800b0622) (w 0xad413082630012 0x8b434a82310d72 0x1b02133c0810d3e 0x12dc2bf83c907ea)) (q (w 0x98c004812508ba 0x1ae4441816504ce 0x1a7c11686950462 0x50c4bc41258102) (w 0x1a94350800b028e 0x24c421986aa8793 0x110c4fc86a3057a 0x1a5c1e4830b05b6))))))) (q (q (q (q (q (q (w 0x86c092858107ba 0x1a84005816504ce 0x98413180090b5a 0x8b434a8883056a) (w 0x20434f82310d72 0x4961a284c48103 0xe02130c15d02a5 0xfac4984263862a)) (q (w 0xaf63fc841084cf 0x101a18ac6130cd1 0x110e23683c987da 0x29ec333c01b002e) (w 0x20ae2948a668cd3 0x32a452c2bf1449 0x2ac466c1490116 0x25242ed48ff8d6a))) (q (q (w 0x199c48082029293 0x2ac47f86a3129b 0x109c13349a18d6a 0x26d446686c0936b) (w 0xac24ddc9a10d8e 0x126c4bb8067041e 0x17dc2fc84910932 0xb8c33586d90bfe)) (q (w 0x20402382d505ae 0x274c1fd49eb8d6a 0x13bc35e83271226 0x8d42df85bb0512) (w 0x26d4360808b018a 0x274e4d086c713d6 0x19c0f88979095d 0x10741e6847b0926)))) (q (q (q (w 0x117c10183ef083e 0xf3635286a10016 0x11fc20e83ef0405 0x29c1e684ab08f6) (w 0x240a489bb0142 0xafc2ff86d90c0a 0x27ac4e989130582 0x268436389b50d82)) (q (w 0x21a433e43cd8d6a 0x18142d985b714ee 0x225441586d0883f 0x107c2ef85dd08ba) (w 0x22c0a489130566 0x1af44f589b50d82 0x268436383cd0856 0x8ac05f8422879b))) (q (q (w 0x12442fa85f905e6 0x19ac2ef847907de 0x17fc48988870566 0x26d44f583cd0db2) (w 0x11c02589a10d8e 0x277a1e6c0c50d4e 0x11f43f8441f8906 0x80c1f586c51057)) (q (w 0x14324d0c667125a 0x1f4c22985fd0766 0x183c24882a907de 0x1b1c15982bf0406) (w 0x21e422f846508ce 0x11744d086c111fe 0x1a94350800b0096 0xb8416f82d50102))))) (q (q (q (q (w 0xb5c33582e30db2 0x143643e83b38d6a 0x180435e83dd0011 0xfac49885f9084a) (w 0x199c101847d0d8e 0x12c423d850d0d46 0xb8c36c83b311aa 0xece35a814905aa)) (q (w 0x11ec23f89090db1 0x2684101845d11aa 0x1b2c04586a30cce 0x6640bc86d1019e) (w 0x8540d6867d0442 0xecc12c830f02de 0xa3400a80190292 0xf3435a8235018a))) (q (q (w 0xf362e586ce8767 0x1832286c6670405 0xaac33548ff9442 0x96c09b82d71343) (w 0x20405080c30262 0x71a4ddc6b50816 0x274e10780670ada 0x37a442c2d71109)) (q (w 0x53447f49df827e 0x23fe350800b04ae 0x70e0e182f10561 0x6124f5c21305f9) (w 0xfbc53d46598cb2 0x2816424868893e3 0x17f24f8c9f10839 0xb5c33582a913a6)))) (q (q (q (w 0x1ad4040804905aa 0x23d62b888f493a7 0x10a435e87f50d81 0x5405080df085a) (w 0x283e1d986ab002e 0x50c4d5863d0169 0xc2450781cf00ee 0x1b0411c823b0616)) (q (w 0x96c05080df0852 0x1a9400b80150016 0x102c1d986ab0d6a 0xd7c19e89be9423) (w 0x9042c383f3043e 0x1af436083dd13e6 0x1a84005842d0852 0xee426242418d4a))) (q (q (w 0x87c4bc89bf095e 0x1a94350800b0606 0x161c0eb89f8867b 0x1b044f9833d0b06) (w 0x8ec46d82410812 0x23d400486890472 0x17f42eb86010a72 0xb7c17089d30bf2)) (q (w 0x1a840058a1105aa 0x11c03883b30d56 0xee41a542418d6a 0xcc306836102fe) (w 0xf644ce8323063a 0x26ac307861b0cea 0x2c05a863d0c82 0x26f41a5c6a50d42)))))) (q (q (q (q (q (w 0x10b414586bd0326 0x2840a180df01ba 0x5412d8259061e 0x1aac35a8235002e) (w 0xd862d8840b0766 0xd2a320c42904cd 0x117c3f584ab0902 0x120650380328697)) (q (w 0xc9c1af836307b2 0x80c1f78423066a 0xa2c35e81930696 0x28406f80dd085a) (w 0xd84182825b04b2 0x5c00a800b0b62 0x102c35a82350d4a 0xecc35586410d82))) (q (q (w 0x11e2182c2c1057e 0x17e42ef822b12ce 0x1b5421785ff0fb6 0x90415989d3060a) (w 0x11c03886a70096 0x9061d986ab0c82 0x173c33581c30799 0x19c02389770102)) (q (w 0x90424882030932 0x90615f89aa8387 0x26ac182c2bf0475 0x2c31f87d3010a) (w 0xb8c1d986a50d42 0x134a1a5c6b512ae 0x1b4436584b309c2 0xd8629c87d50aa6)))) (q (q (q (w 0x17840d785950da1 0xacc10a83dd0bbe 0x50c185830f095e 0x642f283610696) (w 0x171434c840b002a 0xb8c12c816f08ba 0x7dc444434b8d6a 0x1224185830f057e)) (q (w 0xd2c2f6848b0946 0x96c05080dd0516 0x2c217842d0d7a 0x1a943508017002a) (w 0x1c41d986ab046a 0x70c36c82e3008e 0x23ec06f434b8d6a 0x1aac00b80150696))) (q (q (w 0xb8c02380710766 0xd2e0e186d90d6a 0x11c0388a0f04b5 0x1ad40e186d905c6) (w 0x190435141c38696 0x70e1d986ab0386 0xfac06f8a3f0839 0x11c00b80150852)) (q (w 0x37c51f89f08697 0x2e40238015002e 0xd861d986ab0386 0xc2c44282b31341) (w 0x295a1e6c6b50102 0x19ac15881c70ace 0x1b642fe8539110a 0x4a4210833506c2))))) (q (q (q (q (w 0x37c09f8a3f025a 0x1240238017002a 0x2e403086b50102 0xd861d986ab0386) (w 0xc4446d83950679 0x4fc34483dd079a 0x4f429c85670012 0x46424d85fd0c02)) (q (w 0xd844f9842d0d7a 0x2e41a586c10d6a 0x4f61d986ab0386 0x73c50789ab0c79) (w 0x96c184813f016a 0x102c352800b079a 0x8ec04282390232 0x2e41a586c10d6a))) (q (q (w 0x2d61d986ab0386 0x1b6424d813d0bf1 0x71c15980b505c6 0x20402482b10556) (w 0x2d60e180610d6a 0xfbc22a845d141d 0x96c36c85c70406 0xb5409d82f3025a)) (q (w 0x2d635a81c3016a 0x2d407a89a90405 0xd2c360842d0d7a 0x1aac1b081c30172) (w 0x4fc50840b58766 0x1ae416b82b5110a 0x1a2205ac6b5016a 0x6bc20784e7068a)))) (q (q (q (w 0x6544df86af0906 0xc2410a81cf03ee 0x5400580190872 0x27cc1f886a50d42) (w 0x9640a6816f111a 0x8e405a86c505ae 0x273a05cc6b5056a 0x57c0ba819707aa)) (q (w 0xa1c2ef867d08ba 0x1a840058a3b0bfe 0xb4c1d986ab0d4a 0x8d402480470526) (w 0x2144f980b50d8a 0xad411c814d0476 0x2e421b86bd0d6a 0xecc355888d04b2))) (q (q (w 0x1ad416b80b50d8a 0x4fc4dd80de8173 0x1aac00b80150616 0xb5c05a86c50766) (w 0xa4c16982b50d6a 0x4f611a8049008e 0xcc1ea40b98172 0x18ec315861b02bf)) (q (w 0x65e0fb800f0c6a 0x96c1848077032a 0x50c11c823b04b2 0x10cc35e830b028e) (w 0xad405c86a3027a 0x1aac35286a105ae 0x1ad405a86c50766 0x8ec0cb83088173)))))))) (q (q (q (q (q (q (q (w 0x22341d986a50d42 0x1b1435a825b015e 0x5ec308413d816a 0x188c19d83370fa6) (w 0x11f44cf840f0c1e 0x4f415f86670406 0x223435286a10016 0x96c057825907e2)) (q (w 0x4f605a86c50d6a 0x65e16081470615 0x4b40e1c1290799 0x37419bc13f00e2) (w 0x65c09e81930516 0x5c00a825b0142 0xecc3558235008e 0xacc155413d8d6a))) (q (q (w 0x1c4094823b032f 0x28405780dd001e 0x2040238017002a 0x2e433583b30d56) (w 0xcf635a80b50d8a 0x1b121b0c47d0a19 0x28021cac0b5129a 0xcf4160823b06c2)) (q (w 0x2d43628637072a 0xa2c09e82d507e2 0x105219ec2350326 0x1f4c19d841f0ac2) (w 0x64c145833d13c6 0x1a943508017002a 0x22341d986ab046a 0x4f416f80b50d8a)))) (q (q (q (w 0x2254048433d8d6a 0xb0411d83110206 0x11f4257403f807e 0x183c33383d90406) (w 0xfc007823b057e 0x18dc1f886a50016 0xc04007823a807f 0x241c01f4395828e)) (q (w 0x1a8431b8395083e 0x1f4a01fc3f10d4a 0x1a8401f861702be 0x1964317403f8d4a) (w 0x10442098483067e 0xfc00080af04ba 0x1af409e82df067a 0x1aac35286a10866))) (q (q (w 0x2d4362888d0766 0x21403e403f8d6a 0x8ec12083f682bf 0x8e2120c6a50016) (w 0x26ac15f833d9122 0xe56352800b0946 0xfd418987d70691 0x3c4339815f072a)) (q (w 0x278c24186450c5e 0x974208841308fa 0x223435286a10016 0x1ad405a86c513e6) (w 0x3d40e382b08693 0x17f447a85730ace 0x103410184c90d96 0x204024847b08fa))))) (q (q (q (q (w 0x15c41f343cd85aa 0x13621ecc5fd1212 0x125447a80670312 0x117c10183d9092e) (w 0x139c1bb83d30952 0x62600d80150096 0x15ec2ab850104c1 0x54c15f81bc84c3)) (q (w 0x2429d815d0472 0x197434984c704c2 0x28d41a287d300b2 0x103c19a81890d12) (w 0xd240578257079a 0x1a94350800b05aa 0x223405c866b0bc6 0xd6c35a86c50d82))) (q (q (w 0x6f605a803f0872 0x8e4130c1cf0611 0x22640c243d9857e 0x103c51a841f8682) (w 0x1a8400589bf0906 0xbcc47a449b8d4a 0x103c19a818909b2 0xbc4154418989ce)) (q (w 0x11ec484803d0296 0xacc27381af0312 0x5340bf82390d96 0x2bc0b783d90936) (w 0x640de825b04b2 0x19ac0408049002a 0x27cc21c888d0172 0x2d4362803f0d82)))) (q (q (q (w 0x24220dec6af0d6a 0x814365818908f6 0xb7c12c816f0302 0x2e433586af037a) (w 0x10e436086b50d8a 0x10420c4c0b5007e 0x54241880f0ac2 0xf3425441bd802e)) (q (w 0x5c414b825904ba 0x1f4c4df89ab0c1e 0x19ac35286a10016 0x249c4f9888d0172) (w 0x81635a80b50d8a 0x81416f817504b1 0x6240c9828b037a 0x1aac11a803f0d82))) (q (q (w 0x1ad405a86c50766 0xc3c05089de807f 0x5416f81f71446 0x1ad41d986ab002e) (w 0x28419b80de8313 0x11c00b801504b6 0x6f635a83b30d56 0x1f4c159833d1355)) (q (w 0x4a440784ab0556 0x37c1e6813f00e2 0x5400580a104ae 0x1a943508047002e) (w 0x22341d986ab0102 0xfc0de82d50312 0x1b1405c866b0d6a 0x229411c4205816a)))))) (q (q (q (q (q (w 0x2141fa88ff0646 0xd244f18241072a 0x81412e84110826 0x1a94350800b13e6) (w 0x1b1401f81bd0312 0x62605c86b5016a 0x1bf44dd85d70bf1 0x2d436281bd05aa)) (q (w 0xfc0c486a30812 0x4fc1b084aa840b 0x102422e820501be 0x5401f81890d46) (w 0x1b141d986ab002e 0x17fc521403f816a 0x4dc3164189808e 0xfc05a80c30dfa))) (q (q (w 0x176c28381c6840b 0x125c09a84790562 0x124023804b00c2 0x23d453742418102) (w 0x17dc2fc847b0482 0xa1c4d9867c8483 0x1aac00a820501ba 0xfc0c480170766)) (q (w 0x17d42b886ca8647 0x964033849502f2 0xb5417882f308f2 0x11c02582410bbe) (w 0xa1c35e867d0646 0x37421a84370b6e 0x5c00a820501be 0x1b141d986ab0d6a)))) (q (q (q (w 0x19ac01f8189016a 0xf742c3403f8172 0x21220c4c2210173 0x1a240048205867e) (w 0xa2c2dc84d90b4a 0x2d436282350326 0x10e2178c03f0db2 0x1abc143813d827a)) (q (w 0xd6c1aa83e505e2 0x2d41d986ab0096 0x1ad401f86d905c6 0x964261840e85e3) (w 0x6bc27386890bda 0x5400c84370516 0xb8c1d986ab046a 0xfc36c84850d6a))) (q (q (w 0x4f2191c0b50d8a 0xfc36c82e3016a 0x1af209ec6bd0d6a 0x16dc178c32305e2) (w 0x81c1088323027a 0x27ac06f80dd00ca 0x5403880c305fa 0xecc3558047002e)) (q (w 0xbc219bc0b5007e 0xc8c09e85b70466 0xfc36c82e3090a 0x18c05a86c50d6a) (w 0x5c09b80df01ba 0x4b41d986ab002a 0x12cc26a42f1866e 0xcd434c86cb067b))))) (q (q (q (q (w 0x103c2e285390986 0x8a40d585ed04b2 0xb8c242804905e2 0x1b1435a803f0db2) (w 0x4dc06e8061016a 0xecc3558015002e 0xb8c4328337025a 0xbc635a803f0db2)) (q (w 0x1b6435a82e310c9 0x12cc5334337807e 0x5e4365823309a6 0xa1c2dc867d04b2) (w 0x1ad417183b30d56 0x1b1401f86d9090a 0xcf2119c337016a 0x130c19186cb0356))) (q (q (w 0x103c09e8699066a 0x17b412c85c50a72 0x8d419b82330516 0x1b6424286b505c6) (w 0x2d605a86c5007e 0x37409f81c300e1 0x5c00a825b0142 0xb8c1d986ab008e)) (q (w 0xbc435a803f0db2 0xb8c0de40b5816a 0x2d435a803f0db2 0x2d60a48690807f) (w 0xacc185813f01be 0x5c00a801904a2 0x28401f86b30102 0x20f209ec6b504b6)))) (q (q (q (w 0x22cc33541ab8c0a 0x5c00c813d05ae 0xfc35986b50102 0x1a44055825e827b) (w 0x5c00c88b2837b 0xc8418b41c38102 0xa2e28d88768467 0x93c14289170d21)) (q (w 0x1acc04080170032 0x70c33542f1807e 0x1ad4178832385ae 0xc42178c03f0d66) (w 0xc8c35943378afe 0x942191c6b5007e 0x1acc04080170032 0x5bc12f433d807e))) (q (q (w 0xa0406e81ad0142 0x4fc0a486af0d56 0xc2418582150442 0x5400c833d0566) (w 0x1ad401f86b3002e 0x6451b433d8646 0xd263598081002e 0xf543624361807e)) (q (w 0x64c0cc828f0696 0x183c31586650122 0x1a94350800b0c3e 0x1acc127833d05e2) (w 0x20400b8019007e 0x64c14780d50286 0xbc409e81f50122 0xfc359824f067a))))))) (w 0x199404080170032 0x1a9400581470c1e 0x51f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(4,1966192),(7,10182981046451145187346),(14,7),(15,145140366901257),(19,137),(20,1237124),(21,1368196),(22,1630340),(24,328801260268757017),(25,145138219417609),(26,145140367032329),(27,109961364504713),(29,92369178460297),(30,16107577515),(31,12214902837),(34,15089778950057228369924),(44,14942214005766452543494),(45,1302660),(46,1433732),(47,1695876),(51,113261375897733),(56,10805821596),(57,12080996517),(58,131956362322120),(61,1270064574820999191),(64,1466501),(65,1724197948860790897544003651158020),(71,10182836931263069331474),(72,11216124826914795126824),(77,98966516727957),(78,116558702772373),(79,116560313417877),(89,10256632915856673923090),(90,1245217),(92,62129789542448),(95,100066162573463),(96,117658348617879),(97,117659959279767),(116,391843406231609363),(118,5704761373),(144,117269973962199838450909188),(146,60480052453455),(147,29139004497942),(149,7969822187946138304648),(158,14497005701),(165,131953275027628),(168,1342104577746755623),(175,382835107129638931),(179,10773132750418941878306),(181,11544101029),(182,17),(193,10846928735012546469922),(194,10847144907794660253730),(196,62129789542441),(199,126455515512999),(200,126456052433063),(203,855786745484230717),(213,136905372786904),(222,684594976277323814),(223,8781713157803979694253),(225,12550840453),(237,12396716465226540220488),(240,1071985919098699949),(251,3691388975),(252,61026049794084),(253,855786745484386458),(255,1153058408234410137),(256,54710461045045981656457248),(257,1785946),(258,572019281995948105),(261,7010605019008228188314),(268,18777576772926686570938946650474856452),(273,9408915964909761839248),(276,97318457409704),(277,1076469725167599760),(281,46734210809923),(288,633902376957390407353552789577),(304,34088887361573),(305,12175256455500821782597),(307,118761685950597),(325,15905497161),(327,4320603895951693414796165502001185),(331,5704917069),(332,140204444623063),(334,851278747542061227),(349,7932955736791659724953),(350,2089320948200522271119745751318532),(372,824242854582853726),(376,16711598213),(386,3557138452),(387,7248191533),(394,11695578040494670872580),(398,50583239761987),(401,12214902847),(405,11953868503918762827842),(407,13691846853),(408,14228717765),(409,14228750533),(411,508966686712889376),(414,12214902897),(419,12027664488512367419458),(420,8925978676),(421,968391028141899909),(426,117661570236615),(427,126457663258823),(428,126458200178887),(432,12214902845),(465,9445854482457324634256),(480,1148550412170936453),(484,990912328840544404),(492,4161183789),(495,104466155479194),(498,114912791199944),(499,131955422773452),(500,14832795845),(516,120960776315013),(523,64079857656643871470452868),(527,138849662660683214131357996978021152636932),(545,120410819035284),(576,188180185631259202587132502020),(615,6789090952341407989793),(616,1085496718383702214),(645,71637525772793750729613466),(646,14295277658),(647,71032767638504118662086810),(655,7181344845),(662,8892398125842777112708),(706,1067415241476407344),(710,8634076146023964197018),(713,118780097962344818491392004),(715,1148554810352271576),(737,1153058407294771353),(744,1801509127295025210),(772,14351864145614343290884),(773,846779546229620799),(774,14499438098204019703812),(775,14499483139698522718212),(776,14647012050793696116740),(777,14794631044877875544068),(780,3252489),(782,3350793),(783,14315015698961427202052),(784,1582216129875072045039775274549252),(785,14610163604140780027908),(786,14794640053176776130566),(787,14942204997467551956996),(788,1819523525804507194),(789,14351918195407746891782),(791,14610172612439680614406),(792,1769983929903431738),(793,3186983),(796,3252501),(801,10441199443482421362692),(802,3219739),(806,3219749),(807,3252517),(809,3350821),(810,3186987),(815,3219787),(819,14698586245),(820,14295277695),(821,1523770),(824,3187015),(825,3252551),(828,3187019),(829,3318091),(830,1376296),(833,12433447803443052937220),(834,12876169661212082176004),(835,230284051237417362433687814148),(836,1884262),(839,277331515939561721611654660100),(840,1245208),(842,1474612),(843,1638472),(844,1917034),(845,2080894),(846,2031736),(847,1490998),(849,1736788),(867,1753174),(877,7248125993),(878,145),(880,56628808704041),(882,1121523314298650777),(884,828761849185239188),(886,130857387704452),(888,418881499220582436),(890,112712425390235),(892,7010600518707471343748),(895,122609909039255),(897,9482711950605160300746),(899,139652943757444),(900,101167217918085),(902,1144036915261587631),(904,122608030023835),(935,1144036913717919918),(954,3959873574),(970,927846537807249552),(976,119860995547220),(982,139652608213087),(988,1153058409979502793),(989,126456320319590),(1001,14462598659850004201478),(1002,69826572312638),(1003,2089281327771555914135819929124868),(1004,1067482314773233796),(1005,140204444598494),(1006,1351788),(1007,1541626553982344917482255098626052),(1008,1541626551262151142884897198227460),(1009,62129588461606),(1010,8744815140767158894724),(1011,995415925716025476),(1012,60480052453449),(1013,50583239565331),(1014,129208120131762),(1015,1148548762769801437),(1016,51682885427225),(1017,56629010030633),(1018,6174711881),(1019,47832917008409),(1020,2089303614319446410256819423412228),(1021,140203907727582),(1022,140203907596495),(1023,112712626946228),(1024,8191345281054270775475),(1025,5704851492),(1026,60480052191273),(1027,12483338331),(1028,9187383865151929393302),(1029,846776247694557221),(1030,508965588677877833),(1032,1121496924677259414),(1033,968391031363518614),(1034,56631224819782),(1035,6912925775),(1036,1040449725718405270),(1037,434181),(1038,1474565),(1039,5),(1040,60480052387913),(1041,9408825884121859932310),(1042,1121515067961417897),(1043,824258248953872534),(1044,995412627181142148),(1045,50033617985561),(1046,968391031161823382),(1047,696325),(1048,1153061708514517182),(1049,1121500773102297238),(1050,118761685926020),(1051,954873084648325178),(1052,1085497812794343556),(1053,118759605084293),(1055,77379443800617322860904580),(1056,2147688453),(1057,1153061707843354831),(1058,1148521271623344282),(1059,69826572509222),(1060,69826572509254),(1061,46733204037657),(1062,122603130396704),(1063,418874902083543048),(1064,1677885448),(1065,62128715800608),(1066,7584202829),(1067,1148554810352296158),(1068,1121523864993988761),(1069,1736709),(1070,828762948696719399),(1071,1071985919501590726),(1072,1153058409375244441),(1073,1153058408301502617),(1074,11207688247),(1075,8191340772507713487006),(1076,328785314934104084),(1077,7822239234750920949822),(1078,122610177982596),(1079,131957302050973),(1080,9445818450360092721284),(1081,999920078253891738),(1082,14228742341),(1083,7248453705),(1084,46733271146521),(1085,56631157776457),(1086,50583239565337),(1087,46734143561769),(1088,62129588314185),(1089,3959857188),(1090,32439284441120),(1091,34088820318233),(1093,3691380767),(1094,5838921759),(1095,62129789829193),(1096,3020202016),(1097,47833453879321),(1099,4026925081),(1100,10883876259756947587076),(1101,824256599484973119),(1102,7584178244),(1103,136905372786872),(1104,3959873558),(1105,56629546901545),(1107,47832715681817),(1108,7248388169),(1109,279256164997586981),(1110,959382182505381981),(1111,1148539963521687590),(1112,62129655324720),(1113,842272648067317908),(1114,70730278001252019864174746),(1115,128658297209010),(1116,140203907711196),(1117,140203907711164),(1118,70730351788228314702381210),(1119,62128715800601),(1120,1153061708111863998),(1121,8523251547150365376681),(1122,15839494205),(1123,9187302805307043135638),(1124,7584178212),(1125,50583642497104),(1126,46732801155094),(1127,62129789829161),(1128,3959857183),(1129,8781713157805590405295),(1130,6308986905),(1131,3557105684),(1132,4563836969),(1133,60480052191267),(1134,1071986469458731210),(1135,59379332751396),(1136,4026966057),(1137,62128715956297),(1138,1941572),(1139,65289669010055924976304231),(1140,1153058408234393753),(1141,7248191529),(1142,9150544428997608276117),(1143,614073272288864169763928211604),(1144,9445881445773925146672),(1145,59376916570151),(1147,62129588461638),(1148,855787295844245658),(1150,1613932),(1152,6107619350),(1153,62128581582873),(1154,2089303614319446441790812438183940),(1156,140203907670238),(1157,508963388580864073),(1158,62128111820870),(1159,131399223705680),(1160,83568588455989),(1161,4161241113),(1162,12684083225),(1164,124258908332215),(1165,62129655382057),(1166,7583670308),(1167,9408681751339450286230),(1168,140203706269759),(1169,1582161660512826952449269436645382),(1170,434221),(1171,3557138473),(1172,6107619398),(1173,56630956449865),(1174,120960574963845),(1175,1085497815008977040),(1176,118761551708293),(1177,8523538454),(1178,7969898771128894758983),(1179,124259512541362),(1180,9150512897751291920504),(1181,128657222451259),(1182,140753327759565),(1183,6789163017631221293095),(1184,1148548761561784510),(1185,855787295844245674),(1186,7010609527555859259557),(1187,7822104082230603603991),(1188,140753326817312),(1189,8781708636061336756398),(1190,117106914549782),(1191,70729171056983362579579052),(1192,60755311598650549368701076),(1193,1153058407294894249),(1194,9999712309),(1195,7449534511),(1196,10805280848),(1197,14026522656),(1198,130307832791211),(1199,8670825501939333480621),(1200,9445791415016285667460),(1201,62129655177263),(1202,128657088569428),(1204,1071985919434211494),(1205,1062978720179642575),(1206,9445818463007429746864),(1207,98414814027830),(1208,8633891473697612832933),(1209,128656686538949),(1210,12081004709),(1213,8560293671679284551816),(1214,14631256191),(1215,3959857193),(1216,6174711885),(1217,696397),(1218,17047437371),(1219,7181017129),(1220,1153058409375260825),(1221,770065),(1222,1153058409308299417),(1223,117269826311686055109197828),(1224,1153058408301519001),(1225,62129655324713),(1226,62126568210473),(1227,12212086874558538317828),(1228,62129789599785),(1229,62126433837081),(1230,51682751389769),(1233,17115392637100354808231985657279463428),(1234,9187478468235586101401),(1235,4665206772184756009858194104090628),(1236,6107603017),(1237,14499559723433250127876),(1238,15906439365),(1239,360328106927792153),(1240,67405731997311789365149852),(1241,12684009513),(1242,136903627808901),(1243,46733204037661),(1244,4161241119),(1247,115708965801159593283899495581450191814660),(1248,14124629597067598885097520321049706500),(1249,1144014369366466619),(1250,139650057699387),(1251,77081515421257146549185431955300217852758103085334532),(1252,46732801286169),(1253,9371630605862749773865),(1254,118780097962344818222956548),(1255,1025949988098067842281918759070915489685356548),(1256,17181671485),(1258,8855473082259450224692),(1259,14124629654013445671652665942165471236),(1260,139650056806452),(1261,61029204287567),(1262,7969961814929762885765),(1264,51682885148691),(1265,118478235595455469220659206),(1266,98966449619093),(1267,6308864032),(1268,990912328639266975),(1269,1144045709810909342),(1270,62128715800605),(1271,69822948220953),(1273,5704687645),(1274,62129789337645),(1275,508940846713184297),(1276,279798931323641768027426439172),(1277,8117553796213076697242),(1278,120411020501140),(1279,990910129817329860),(1281,62129789575237),(1282,126452360945734),(1284,13624737989),(1285,60480052076579),(1286,4161142809),(1289,712711),(1290,7584202769),(1291,62129588052009),(1292,982950083301467676342885597188),(1293,990910679573217388),(1295,75264192600692997936677000),(1297,3691372566),(1299,100065961246871),(1300,9187334333254019203238),(1301,14351918200355012345862),(1302,71637488735172821102510234),(1303,846779546229489727),(1304,77380439920290404142022788),(1305,918838239980290180),(1306,17115575191167699038926681480905146372),(1308,17046741083),(1312,119988322769652000655196164),(1316,968384434159001702),(1318,860289795624386715),(1321,83569192656951),(1322,8228238769203099328666),(1324,8523276326),(1326,1724175665335251888982071854546948),(1328,1866192154198558103518778604175364),(1329,11274780725),(1331,15704563839),(1332,1785915),(1333,572019281995685929),(1334,455609692782954491329752637464),(1336,1035897740867330089),(1338,1153058408301404313),(1339,1080991466267156613),(1340,98962221211673),(1341,1785983),(1343,1085498367852429514),(1344,14765490244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1047691,get4 s1047691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1047691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5635a832304b1 0xc243fa828f0d45 0xd841ca83230616 0x1a44064825a8767) (w 0x664357824f0502 0xecc192839706ce 0x20400b8019072a 0x74c185803f0d66)) (q (w 0xc8c35a83610612 0x664193884e8193 0x7d414780910d82 0x3fc3078665067a) (w 0xd8418481d30616 0x3241ce800b0646 0xc8c35a82590d4a 0x1b040ca88de8193))) (q (q (w 0x183c332828f0122 0x1a9400583b301fe 0xe540fa830b067a 0xc8c1b083090192) (w 0xc240e784ba81ff 0x6561b080c90646 0x3240ca88a901fd 0x6427681ae8193)) (q (w 0x10cc47740ff802a 0x1acc04080170032 0x656178813d007e 0x5bc07f88f30cf9) (w 0x85419e86d1072a 0x1a5c19183610612 0xc8c07641998192 0x1aac21686c6851f)))) (q (q (q (w 0x4f412d80a3015e 0x2d2051c3230d6a 0x273a09ec13d085a 0xee40b8862b131e) (w 0x5043f8825f0826 0x1a94350800b0156 0x18420a0c3230d6a 0x12dc190819f02e2)) (q (w 0x18e400f808f07f2 0xfc350800b0c32 0x654360828f0282 0x4f4362867d042e) (w 0x74c06486970146 0xd8418581990612 0x12a2051c6b50646 0x188c2418397073a))) (q (q (w 0xa3c0a180a30c5e 0x19f40ca82170d82 0x74c35286a10016 0x4f436283090332) (w 0xd8418580c90d2e 0xa040de40a38646 0x13b407f81b502de 0x1a5c09e86c50146)) (q (w 0xc2418582150192 0x1acc00a801906c2 0x1b4419186b5007e 0x7d4184403f867a) (w 0x3260a682388147 0x60a051c1fd0145 0x22ac44140ff8cae 0x4f617786b9056a))))) (q (q (q (q (w 0x9ac13980bb0521 0x4f20a0c03f0102 0xfc0b7814105aa 0x4f611a867d0b62) (w 0x244a0b8c18f04e5 0x666159819585aa 0x63a0cfc4130d89 0xbdc03341bd8422)) (q (w 0xbbc2fe41fd85ea 0x17f42c785f88423 0xa3e103814a84bf 0x6b2178c24f0d65) (w 0xc8e0c588c3051e 0x28419a8353033d 0xfc040826f09b6 0x9a4267830c833f))) (q (q (w 0xfc00b801505aa 0xfc040826c861b 0x642728a1e864b 0x1c2219ec03f002a) (w 0xcfc20943538102 0x9b405080bb0d8a 0x27721b0c03f0102 0x4aa1cac03f085e)) (q (w 0x11c00b8015086a 0x1c4096826c8257 0xfc040804701a2 0xece050894c81a3) (w 0x10a436280d101ba 0xf3600b80151076 0x1b441eac6010bf1 0x126e23f83dd0db2)))) (q (q (q (w 0x117435e84ab0962 0x24b410184250832 0x1a440a486671262 0xf341d986c707d6) (w 0x221c177866a8947 0x117446a847f0db2 0xfc333892d0406 0x128c267c2d507d6)) (q (w 0xd4c34a83b30d8e 0x9b2251c3cd0d22 0x1a5401f8081099e 0x1654303450786a6) (w 0x19ac2f085df05de 0xb5418588870566 0x102421f826d06ee 0x12bc22e833507a6))) (q (q (w 0x80c23e88d5081e 0x128c28386c50cce 0x20400d80150292 0x1a441a98695007e) (w 0xb9c31043cd879a 0x162c2fb44a385ca 0x176c2ef86d10332 0x12ac257845d07ba)) (q (w 0x80c218847d0d7a 0x17fc33385bf0b7a 0x1a444da86c50292 0x1b62095c3cd0256) (w 0x32a095c12b0cd2 0x10ac20e83cd8142 0xf74101869707de 0x12ac258847b08fe)))))) (q (q (q (q (q (w 0xcd42668a048a0f 0x19f2266c5c10836 0x1af453b8327135e 0x24266842b0b66) (w 0x11ec25083950d22 0x80c1f785af0c0a 0x20409586c108be 0x138c19a8a04899b)) (q (w 0x1a5c215837d06ea 0x133425783d307ba 0x2400d80150a0e 0xd4c34a808b0c0a) (w 0x1a440a4812b0d82 0x86c4fc437d872a 0x244c18782bf099b 0x141e0a486a10016))) (q (q (w 0x284054826d05aa 0xd4c34a803f0102 0x21f423384af0196 0xd4c34a808b0292) (w 0x4ac36086050012 0x155e1be86c5090a 0x158606e80a11265 0x155c355883b01a2)) (q (w 0x5c00a837d0d8a 0x155e0a1862086fb 0xe5406885610d89 0xdf42df8017002a) (w 0x52404583cc8ac3 0x1a244238008879b 0x21a4357833d09d6 0x6f22b8c1490116)))) (q (q (q (w 0x15c434b84ef09c6 0xf34136826f02de 0xdf42de85610d22 0xfc09586c10102) (w 0x1ae21bec3530d2a 0xfc16a82ef110e 0x10ac37f85f8879b 0x106421d45618b7e)) (q (w 0x17fc2b085bf0bf2 0x20406283cd04da 0xd4c34a803f0256 0x9021e6c37d0db2) (w 0x9062ff803f05de 0x904169828b0bb9 0xd4c02480470bfe 0x10dc36286bd0d82))) (q (q (w 0xf3435583951076 0x906095837d0db2 0x12400a80190645 0x2542145c03f0102) (w 0x21e418586ab027e 0x1b6417786b9056a 0x6b40b78269108e 0x5400c82d5051e)) (q (w 0x1a2401f8049002e 0x1bfa134c57b0516 0x4e417480670932 0x14e436c85fd08f6) (w 0x5bc0c384c7108e 0x9a4192826b007e 0x204145868909e2 0x90409586c1007e))))) (q (q (q (q (w 0x15a40cf42698af6 0x9ac17682eb00ce 0x1a64335816f0966 0x88450b897f033a) (w 0x9a433e84f302c6 0x90401f80810af6 0x249c04589c6833f 0x1a94350800b047a)) (q (w 0xca4134c32102c6 0x1a5c26f8689097a 0xd8a145c16310fe 0x185c30480330672) (w 0x1a84005860f0c3e 0x1854019428f8d4a 0xe7418e83670c12 0x22c046828f072e))) (q (q (w 0x75c0ae83f9010a 0x1a2419384b91006 0x1abc27684e10d7a 0x2c0cf86d10516) (w 0xbc409586c10d42 0xce00c8081002e 0x1a420cfc0b700cd 0xfc05080bb119a)) (q (w 0xbb44898a6c8517 0x5c00a826d05aa 0xa3e01f8081008e 0x28414589330d89) (w 0x1a5409586c1051e 0x4e41e0428f8386 0x180413685f70bf2 0x20414786d905de)))) (q (q (q (w 0x2172147c2b3007e 0x20420984c90142 0xbac2fe431d807e 0x19c23d86d90aca) (w 0x28405b82e91266 0xf8421e80d101ba 0x5c00a837706f2 0x346205803f0036)) (q (w 0x6341a782ed00cd 0x284365826d04de 0x34419a8413063a 0x904019803f0102) (w 0xcfc18e40d18256 0x1abc0d8818b0d12 0x5406886bd10fe 0xcc09586c1007e))) (q (q (w 0x20400b82490d2a 0xd82068c28f0032 0x22c11b86ab061a 0x1a2410a880307f2) (w 0x1abc0d8818b036a 0x5400c832710fe 0xcc09586c1007e 0xbb417580668483)) (q (w 0xa2c13642e9807e 0x4ac360803f0102 0xf841a683768517 0x90434b828b05d2) (w 0x92434a80d10d8e 0x5c00a8019051e 0x34601980810036 0xd3c362831d0d11))))))) (q (q (q (q (q (q (w 0xf841bb8335069a 0x926019801b002a 0xc220fec1fd007d 0x238435781b5042a) (w 0xcc00a801905aa 0x1ae41a98695056a 0x61c0cf86aa836b 0x25fc11d86af0116)) (q (w 0x9240da826d04d6 0xfc04082410d2e 0x1a5415a812b0d82 0x34606886b906a6) (w 0xd3c13682e90369 0x212420986cb0142 0x2401f8081066a 0x217c365412b81a2))) (q (q (w 0x147429c85430d32 0xddc1e985891332 0x61e110801b002a 0x4ac4248a490d8d) (w 0x29dc33e8187066a 0x4ae01980d10012 0x1a24135816f0991 0xcd41a6835103fa)) (q (w 0x24820c3c03f0102 0x1a4429c8a0d0786 0xf4c216899907ce 0x12c0c3837706f2) (w 0x24110801b002a 0x145417781c4830f 0x1941e183bf0bfa 0x1a641f3803f0092)))) (q (q (q (w 0x266428d851d0a72 0x12c1bb83d30b12 0x24110801b002a 0x9b41a781fc833f) (w 0x104c18e80a10d96 0x61c362819f066a 0xfc040812b0db2 0xcc0688a770cfa)) (q (w 0x1af412082f08067 0x20400b80190066 0xf4c10a85a08067 0x4ae212826681a3) (w 0x20403080bd02e1 0x82c0c740bd807e 0x50626080810282 0x1b040458197047d))) (q (q (w 0x50413f89b50d22 0xfc040823502c6 0x70c34a867d0066 0x11c26080bd01f2) (w 0x5c61778a388283 0x506101803f0282 0x201a0c3c2d50bf1 0xd220a0c2030282)) (q (w 0x25fc35c418f856a 0x2f41e085fc832f 0xc2c11082d50da2 0x124433e8149112e) (w 0x1acc13b86910982 0xfc33e8141032e 0x1b6435c818f0066 0x1b0205ec6b90b92))))) (q (q (q (q (w 0xe6c13441419392 0x1b040cbc4bd10fe 0x23ac14880bb0696 0x58c019803f0b62) (w 0x19f405e81c30d2a 0x26d40a08690833f 0x1a540cf86d504fe 0xfc33e80330386)) (q (w 0xc9c01840bd817a 0x13f41c14031867e 0xc5c32f84b90722 0x5dc4d187d30642) (w 0x132426280a9014a 0x1a94350800b0826 0x2f4362867d102e 0x66c4eb84bc8283))) (q (q (w 0x1a84005821d042e 0x5840ce419b8d4a 0x58c0cb419f843a 0xfc13b869511d6) (w 0x23520cbc67d0066 0x24c42198691115a 0x5c23e887b0d2e 0x2f4362850d0036)) (q (w 0x16e41bb41b58d46 0x12bc19a83d306ea 0xcc00d8015081e 0x1a544e4869083fb) (w 0xfc13c827f0417 0x85e0da867d0066 0x13cc2ce85910be9 0x50419a837506f2)))) (q (q (q (w 0x11ec242847d0db2 0x10f4260801b002a 0x1a44018869707e2 0x1b140da8217032e) (w 0x12ba10ec67d017a 0x1a5c10e840f126a 0x1a4421e81490062 0x6d41f88217032e)) (q (w 0x1b1433e801b002a 0x256c1ba4031817a 0x65c348843d0292 0xcd400d801507e2) (w 0x1b1443d8697081e 0x80431041b5817a 0x11844d184c7033e 0x2a4052829108c6))) (q (q (w 0x2c062814911aa 0x20435286a1002e 0xf4c4ac419f8cfa 0x10241ba80df08ba) (w 0x80c0cf86ab0866 0x2840da86a307da 0x104419a83430d2e 0x5c00a840f10f6)) (q (w 0x1b1440b80330036 0x66a0cfc031017a 0x32c06688970112 0x504128840d0566) (w 0x65c34882910292 0x121c10183ed0d82 0x5c00c819f08fa 0x1b1440b80330102)))))) (q (q (q (q (q (w 0x506018867d017a 0x9e434a89c90cf9 0xcc0a0827f0d22 0x7f434b4197807e) (w 0x1b140a4847d10f6 0x50413f8691017a 0xfb41018033007e 0xc601881970d46)) (q (w 0x141a05ec3570845 0x69427680091136 0x118c19a83d306ee 0x2a446a840f095e) (w 0x541d9890108fa 0x9d434a80810036 0xc413d86910292 0x199c1018033007e))) (q (q (w 0x50409586c68283 0x9ec26786908257 0xcc01882750d2a 0x5c4564141807e) (w 0x11ec24d401b8036 0x50400d88d50962 0x9ec348814907d6 0x80c019803f0062)) (q (w 0x50609586bd0cce 0x1af40a0892b0d89 0x4ae33382030256 0x183c30b803510a1) (w 0x1a940058329064e 0xc14005c9f307f2 0x4ac36081930116 0x9d434a827b0d22)))) (q (q (q (w 0xc601f80330062 0x22c46b808b0015 0x225a005c08b060a 0x62c27081af042a) (w 0xcc00a80190522 0x8d401f80310d96 0x23ac33e412b818a 0xc4365812b067a)) (q (w 0xcf44cd867c8283 0xfac00d84b0832f 0x33436386bd06ba 0x6bc05083b309ce) (w 0xc4416a821504e6 0x5400c81491226 0x62c00586a30102 0x227401f80310d96))) (q (q (w 0x50400481970522 0x8d401886cb0066 0x182a00dc6cf018a 0x854112830f038e) (w 0x5400c84e1035e 0x1b2c0c580810092 0x3e200ac03f0062 0xbbc42282730262)) (q (w 0x5429b85dd0c0e 0x12c148818b0292 0xcc0408049008e 0x8d401f80310d96) (w 0x31400586a30cce 0x10242db85de802b 0x11f40a484ab08ba 0x544da86c5019b))))) (q (q (q (q (w 0x6c15982b50cd6 0x1a8c33382030066 0x334019401b8016 0xfac36286670406) (w 0xc436584b30b5e 0xfa066c6a30102 0x4c4060414182e2 0x62c0a082730556)) (q (w 0xad433580cd0522 0x80c11a80330566 0x12cc2d783eb0cce 0xfc01886cb018a) (w 0x33600586a30102 0x1b4429485590a21 0xfac1d986c48283 0xc436584b30b5e))) (q (q (w 0x5c600586a30102 0x156426e86050b3d 0x8a40cb86d10a52 0x1240c5818d0522) (w 0xc43658033007e 0x9ca024c0c5046a 0x3340b88049032a 0x19aa024c03f0102)) (q (w 0x4ac15982b5002a 0x11f44a440158092 0x26d430286c50292 0x147428d86d1002a) (w 0x80c02486cf0036 0x2e00586a30cce 0x66400ac6010bed 0x94401886cb0abe)))) (q (q (q (w 0x1acc04080170032 0x88436c86d10016 0x19f4185831105ba 0x70c35c818f04ea) (w 0xcc01f800b0d66 0x11ec20a400b8292 0x1b142fe83350142 0x12cc2b384db04e6)) (q (w 0x67434c816f027a 0x1b2c0408221142e 0x220c33582ef0062 0x19f40b1827f0d3a) (w 0x1aac13b869504f6 0x5e01f80330016 0x5c36886011061 0x19ac01886cb05de))) (q (q (w 0x9ec33e81631106 0x2c35582770d2a 0x1a5200bc03f0066 0x9ec33e82771366) (w 0xfc019800b0d56 0x67411081408033 0x2dc1c4827302de 0x6415580f900c6)) (q (w 0x12cc04080470096 0x220c33580310d96 0x1a5413d867d02c6 0xcc00586ab04ee) (w 0xacc11c4019807e 0x19ac04080f50556 0x9dc34a81631106 0x1aac019827b0cfa)))))))) (q (q (q (q (q (q (q (w 0x234a00dc03f0016 0x19a023c4b30ad6 0x146c4b580470036 0xc4365801911d6) (w 0x19f40b188830cd6 0x1aac13b869504f6 0x6601f80330016 0xd3c1e38a7f09f1)) (q (w 0xba42b484db09a6 0x1b2c259801904ca 0x9fc441866b0062 0x1a5413d867d02c6) (w 0xcc00586ab04ee 0x5c36c8a67007e 0x5e05580ca8017 0x1f8200cc15d0479))) (q (q (w 0x12ec00dc16102ae 0x104408f80ca8063 0x7e426340338152 0x74c307403f82ee) (w 0x11e4d187d3033a 0x12620983b90821 0x6c018803f008d 0xd0c1c183168063)) (q (w 0x156426a4047902e 0xc843ef404b8966 0x121425440678652 0x123417385ec8103) (w 0x2de24287f08153 0x382062c5cf0cd5 0x1b1c1408093085a 0x27e405380b10d22)))) (q (q (q (w 0xf7410f867d0d2e 0x207c2c08583119e 0x3ec0148027003a 0x103c36340cd8016) (w 0x1a2423d84910986 0x252c37685fd0712 0x96412d80cd0a72 0x17c17c82d712c6)) (q (w 0x19ac2d5805b00ba 0x2c116869f045e 0x150c376868881c3 0x172434d40f58a72) (w 0x8bc33580e10257 0x14a4004852f0a36 0x38600586dd0fb2 0x151c06580a71381))) (q (q (w 0x1a4435181491122 0x94403f80930132 0x1a2425d854502aa 0x740b6881f12d2) (w 0xb4407d802b005a 0x1f6428d800b0a72 0x38429480090dba 0x283434840a78016)) (q (w 0x4f616a82770442 0x209c139826f0cfa 0x506005802b0052 0x87c30f80cd1455) (w 0x160c42a83d70436 0x50434f80a70b02 0x146c00e816d103e 0x2436e87d901f6))))) (q (q (q (q (w 0x29e00580e10a52 0x336259856709b5 0x3d2070c5cb0d31 0x7740e240f58016) (w 0xffc1fe83748283 0x1a6a0b8c11308f2 0x80c45d818b8b8e 0xb2c062418d88da)) (q (w 0x11b410186dd1052 0x25ba0c6c18d0016 0x29ec34d418f85c6 0x66608580f6832f) (w 0x66e2d684551002 0x20b40cfc9130d21 0x63c0cb819b093e 0x178445c82b30d36))) (q (q (w 0xa4016805f031a 0x20d20c6c00b00b6 0x17c303849f084e 0x63e00585ad00b6) (w 0x9140dac23b0d29 0xcba0e1c2b300fe 0x8540d741f98866 0xa440a4836d0622)) (q (w 0x1be40fc8691087e 0x55401580270ffe 0x2c15986950472 0x11641d0805283f3) (w 0x16b4165829f059a 0xe844d841fd8016 0x7f40fc8a3305a2 0x17cc0e184070806)))) (q (q (q (w 0x1b740c785ff1046 0x6342d68029005a 0x16c2f0819b0bb6 0x70c201418f8016) (w 0x7940a5419b8b5a 0x7f60ef829c83f3 0x1a62100c3a10711 0x80428b8217913a)) (q (w 0x17c0e184070632 0x63400485ad0b56 0x1742f081fd031e 0x10cc06f418f8016) (w 0x4fc0b880b50387 0x11f447184ab0d2e 0x1174014802d004e 0x11d41f3846d0406))) (q (q (w 0x634004818f00be 0x238c34b41718016 0x1b1c211881308f6 0x240c7845d02e2) (w 0x16b4014802d031a 0x38410141718016 0x11b423b8961031b 0x5c436e85d30bb2)) (q (w 0x91404d418f8016 0x1004203843303fb 0x16b429b886f065a 0x6bc33e420183da) (w 0x66c20388e106da 0x1a544ba81f90222 0x7b410080a70fb2 0x9c36e85df0566)))))) (q (q (q (q (q (w 0x5c42d6802b00ba 0x66e005857b031e 0x28d430485470241 0x103c05286890686) (w 0x19f423e890109ce 0x11540b181650406 0x4240198019047a 0x23f4203837700fe)) (q (w 0x207c219869107ce 0x9c02f801d02da 0x1b1c2bd818f0a36 0xa42d6802d0846) (w 0x3ec05386950a5e 0x2c36e81710fb2 0x63c0b8851b1436 0x10cc04d40198b5a))) (q (q (w 0x1004203822f0067 0x12e42e683190cd6 0x146c00c869910de 0x16b42bd818f02e2) (w 0x114c1d2838a8033 0x17c34c85cb0406 0x10fa052c00b0b5a 0xb421185b1012a)) (q (w 0x100400580290b5a 0x1f64297832f080e 0x5c436e8019014a 0x6600585ad031e) (w 0x5c402f859907cd 0xc6447240a58016 0x5c42d6818f0802 0x85e10b80088243)))) (q (q (q (w 0x3ec34f822d0135 0x32c1cc86870156 0x52446a807f1122 0xdb425c8691080e) (w 0x1bb427884bb0866 0x21b438384410bde 0x16ac0b6881f0816 0x63c28d83f10b5a)) (q (w 0x1654004801908f6 0x2c090869d02e2 0xf7448784da8033 0x204c34b80cb89e2) (w 0x165400480190d8e 0x16ac0158029005a 0x6600581710a36 0xac01680cb0011))) (q (q (w 0x32e00586970b56 0x14cc497832f080d 0x4440fe421d8b5a 0x87406541fd880e) (w 0x177c0b8851b0dba 0x802065c18f0032 0x101c49781110fb2 0x642ef80cb06da)) (q (w 0x63c0b885ad0dba 0x177a00cc00b0242 0x10d42d989ad03fa 0x5c42d680190862) (w 0x1b1a00cc121031e 0x26c34c882d101a 0x44412280090fb2 0x1a2401486dd043a))))) (q (q (q (q (w 0xb42d5801909ae 0x26b420386970056 0x2c2d6818f02e2 0x1a6429d888e8197) (w 0x1b7441c87d90012 0x1a2434b81710a36 0xb42d5801909ae 0x52a090c00b0056)) (q (w 0x23ac33e81af0b36 0x48402680990d2a 0x17401384bb02aa 0x101c01580190a36) (w 0x177c2d68171135a 0x32e005818f0196 0x23f41bb83ab0149 0x5c428d80270336))) (q (q (w 0x2c01680190196 0x24bc2cc85de814b 0x2447e840706ee 0x63c00c80cb014a) (w 0x9c36e81710a36 0x6600585ad005a 0xd2052ca6107ed 0xc1406789cd0c2e)) (q (w 0x1f92065c08b0292 0x2c3ec41218016 0x14e005805282e3 0x20e20c7c00b0fcd) (w 0x2c438419b8016 0x806005841683fb 0x20a210ec00b0a59 0x2c41a42258016)))) (q (q (q (w 0x90600586ec8453 0xaa016c00b0059 0x2c02f402b8016 0xa6005802880bf) (w 0x1c1a02dc00b00b5 0x2c02e42458016 0x926005883e80bb 0x28ca132c00b12c1)) (q (w 0x2c51842678016 0x178415983108017 0xa2e189840e84d3 0x6b2147c21f0c41) (w 0x1d9214ec1af0b72 0x44404d429f8a76 0x9bc09b80c085d3 0x12aa060c5ad04d6))) (q (q (w 0x202175c14708ce 0x21ca176c3db08ca 0x12fa178c3ed14aa 0x177a182c0130022) (w 0x66a186c17105a2 0xc762ef85db059a 0x14a083c10701f1 0x92c162c2c5058e)) (q (w 0x6f41364323845e 0xb244a141bd84de 0xce613e85bc864b 0x25c201433d89d6) (w 0xd2e24288d48693 0x1782061c0c301c5 0x2194269434d8542 0xd4617185ec869f))))))) (q (q (q (q (q (q (w 0x76a1a9c2b3047d 0x9b21aec0fd0d06 0xc220d2c273034a 0x117c101436183a6) (w 0x33c30c803486c7 0xcdc257437d8c46 0x88418843378292 0xe5647883088723)) (q (w 0xbf21d5c3bd13b5 0x86c14743b39022 0xef629485da851f 0xc221e0c2e30fe5) (w 0x28a21e1c22113a2 0xfb410143cd845a 0xb0434743e18b5e 0xe5c25843fd8736))) (q (q (w 0x14742c14397873a 0x105644c81828813 0xf7420bc51d0b01 0x118e0a684ba88c3) (w 0x16ba23cc92b0405 0xb84185448d845e 0x18a225fc1430937 0xfbc41144cf8c4e)) (q (w 0x13f6219840289ab 0xb0a283c0190b5d 0x7c0d042c3862a 0x143616485e0862b) (w 0x93e04b8281049d 0x9aa296c22d0401 0xd7a135c23105de 0x1b743ca435f867e)))) (q (q (q (w 0x15a625986988ac3 0x269a1abc3c706ad 0x9451a456b8d92 0x19e00880668ae3) (w 0x14a00dc0110035 0xc1a2b9c6dd0212 0xa4139457f8a42 0x166634f85918056)) (q (w 0xde41bd83a70665 0x168610985748b37 0x126624c856d0be9 0xf9a2b6c1b70a31) (w 0x1d8a1cfc3bf073e 0xbe214fc767053e 0x58c3a343bf826e 0x17de2e4875a8b4b))) (q (q (w 0x1d92305c9c50eb5 0x158c2fa461b8b8a 0x10f601c843c8ac7 0x18b630f89630c55) (w 0x18de0bc817f02cd 0x241231fc5cd0ec9 0x3cc1574641902e 0x4c609880f68cb3)) (q (w 0xc3636e830d0bb5 0x11c4239826704c9 0x1f74128465d8dba 0x199e10681c48cbf) (w 0x205c334c2d71209 0xc3432e8a688ceb 0x1a1e10f89f48d07 0x19aa349c8050e8d))))) (q (q (q (q (w 0x1a8634185dd0592 0x712349c6930ed9 0x1a9628b8511041e 0x197a341c6830cd5) (w 0x5c40898683045e 0xc34350851b0bb2 0x11ac22c45d98dba 0x1a0e08681308cbf)) (q (w 0xfbc22d84d508a6 0xe1422b46a18796 0xb2c14d8053031e 0x144a353c6dd059a) (w 0xea355c6dd02e2 0x138c1bb8373086e 0x1b74162403b8dba 0x1abe17187ce858b))) (q (q (w 0x9ca112c6dd0449 0x125c49c46b38056 0x94235ac6dd092a 0x1b7413385dd03d6) (w 0x1af60f489748d73 0x3ae31180eb0c5d 0x10161f584290809 0x1b74237846b00a5)) (q (w 0x1b1629485148d83 0x1b2e015802d09b1 0x12f4080839b0c45 0x482367c239047a) (w 0x1b740b841218dba 0x14e36e805282e3 0xda115c6dd0455 0x1b7411140378dba)))) (q (q (q (w 0x63e36e818e8447 0x7f20cdc6dd0335 0x1b7449741fd8dba 0x87636e821c8da3) (w 0x9221d1c6dd0745 0x1b7413242498dba 0x99e36e826684cb 0xc72005c6dd0015)) (q (w 0x1b74191431d8dba 0x9860ea82608647 0x9421b0c1d906c1 0xc7236ac24b11da) (w 0xfac36346d98c02 0xb3416580528dbb 0xabc17980f88ddb 0x4fc18546f98552))) (q (q (w 0x14ce29982668dfb 0x232a383c5df0bb6 0x11d4133470988be 0x165a3cac5dd0bb6) (w 0x1e523ecc43109d2 0x3023cac1fd0a66 0x172c3c240c18056 0xb2c4af47df8b9a)) (q (w 0x218c21b84f48fc3 0xe1402947e590c2 0x21cc3f3c45301e6 0x1f9c22a480787da) (w 0x274026816a8fcf 0x78c0a542018402 0x188a0d8c1b30362 0xac26b41e38c9e)))))) (q (q (q (q (q (w 0x203e2b28014901b 0x1aca411c2c10621 0x285c34c46b38b5a 0x1a5433e80091053) (w 0x1a544bf866a9063 0x20660148818906b 0x120241cc87506ed 0x1072240c1470292)) (q (w 0x159c2fe483b8052 0x20fe4aa8406907b 0xfb4178897308b1 0x211611788b285e3) (w 0x14d616785350bb9 0x213e0bb8551098d 0x1a8a32cc2c50cb1 0x1f5c12c48519222))) (q (q (w 0x14f42b4868890bb 0x14a07ac0f50a86 0xa6c2f0485f859a 0x1ec2431c45710c3) (w 0x1eaa434c7b3113a 0xa0404e486d92ca 0x176a438c24b04a2 0x17143df487f8c0e)) (q (w 0x225624287ae9113 0x1ec244cc2830495 0x221c39f489b90f6 0x1d8a452c78b0ece) (w 0x22a63a8878713ee 0x3da455c36d0805 0x4cc22b48ad8212 0x17cc2ed48b38276)))) (q (q (q (w 0x83428948c388ae 0x17143e348cb8426 0x4ec099887291a7 0x237e43082f08277) (w 0x23b63e5889d0f9d 0x23be3c785cd0f95 0x23bc2e485c50f11 0x1bd637a833291df)) (q (w 0x23bc43a88b31186 0x23c64f9868e9187 0x912479c2290489 0xcc41b688f307de) (w 0x1e6444d87be848b 0x91247ac5c51137 0x21d443185db0be6 0x932431c8c3048b))) (q (q (w 0x22743c548c38502 0x16943ad48fb8f12 0x114c2f988ee8b4b 0x22b44fe836d1412) (w 0x4ec1f682f10bb6 0x17c4b948fd90c6 0x218c46f88fc91ff 0x237e03282f890c7)) (q (w 0x23f63c187f10e65 0x1f42483c5c90f05 0x15dc12047d18b92 0x106c2178a26921f) (w 0x23fc22949118846 0x245e02886a491ff 0x1bd422c83330b52 0x21d445986f590ea))))) (q (q (q (q (w 0x24b611d876a9243 0x115450488ad1155 0x19aa455c3ed08a6 0x17cc17d412b8256) (w 0x4ec02e85db1156 0x8a209dc8631242 0xa9c22c486387de 0xa9e28885150b52)) (q (w 0x14a122c2450275 0xb2c166829b13f6 0x4ec12283ed0bc2 0x91616282508277) (w 0x4ec23683e90275 0xa6e23683e88277 0x942166c3f50f01 0x27208ac113022a))) (q (q (w 0x2486128824b04ee 0x1e04497c5c90f55 0x24d643e87409263 0x94a49cc9c50f1d) (w 0x9c0d64943813a 0x252e1fa86a29293 0x144c28b83870af1 0x9121c3c8cb0382)) (q (w 0x12143d84245845e 0x2546276832e929b 0x145a436c3f510d9 0x22743d249558382) (w 0x7ba4acc3f50f4e 0x1f1a103c20d040e 0x1efa2a6c7c10a9a 0x15362a685430a7a)))) (q (q (q (w 0x22ac4adc06312e5 0xa6c45c495f88a6 0xcbc1d6845292c3 0x169425e49679412) (w 0x114c4af887492df 0x4d609a88ac92bf 0x23ba136c02904d9 0x21ec3c3496192c2)) (q (w 0x22aa4bbc77f0f06 0x156446e497980b6 0x11622acca0909ee 0x1a7a09ac453026a) (w 0x156c00a48dd900a 0x263e4d88452802b 0xa6c1998875009e 0x23ce4798978933f))) (q (q (w 0x4ec14d8015133e 0x564b0855906da 0xfb41de88750e05 0x26c44b345598b52) (w 0x2544276804f0742 0x258414d8559002a 0xccc43a8916802b 0x17bc12045598966)) (q (w 0x1c0e41e84b31182 0x259c32f804f0e21 0x139c2ac8a09065e 0x197e2e48786865f) (w 0x150c388c5c90f15 0x83c28b483d8cbe 0x17343e4420f8a22 0x11640cc85e09183))))))))) (q (q (q (q (q (q (q (q (w 0xa6c4af849512e6 0xa6c00a887e922f 0x173439e4917922e 0x2064381849e92c3) (w 0x156419784f91156 0xa6c00a813b12d6 0xcdc25c432f922e 0x1bd219bc77b0e62)) (q (w 0x1fc0da45598536 0xcb44fe82b304ce 0x13c41b685590bc2 0x245c14d8015065e) (w 0xcbe47e876c836b 0x27a443a849712f1 0x176c303829b036a 0x25820dac29b002a))) (q (q (w 0x69419783370fe2 0x21a420880a101be 0x9b4061432f89e6 0x904197809d048e) (w 0xc642f780710ffe 0x16b42d480150276 0x178415985db07de 0x11ec198836f06da)) (q (w 0xccc02780f708ae 0x6d41f688750536 0x21d42d486a511de 0x6d41f6833300a2) (w 0x40c1fa401580b6 0xb5c3b8410387f2 0x78e0f18166836b 0x91e25e84b90a4a)))) (q (q (q (w 0x1e8c3cf887b0f21 0x1cdc4cd874a865f 0x1ec43f8873c866f 0xdc14681ac86db) (w 0x8b413a824a851b 0xdbe08b805284eb 0x1e3a2acc2dd0f0d 0xa413846f59386)) (q (w 0xb743bf48198056 0x23f62d6898e90d3 0x94412582850139 0x245e16b877684a3) (w 0x25ae3a8897f0ec5 0x17fc1d183e90bb5 0x18c4564979802a 0xfb409a82f112e6))) (q (q (w 0x1d5c370877c92e7 0x6f24c7c78f0f8a 0x4d4201499b8052 0x194386499f87da) (w 0x16a435288ee8e1b 0x1a9409a86e88d4b 0x16d44bc833109de 0xe8447e82cf0bb6)) (q (w 0x542f082d104ce 0x99c1d0899f0536 0xa6c2ed85b30bc2 0xfb447946a5802a) (w 0x16cc35287ff0666 0x25e414d85db0bc2 0x83c2bc4015802a 0x52107c05f0a22))))) (q (q (q (q (w 0x1a961f483338a1a 0x1b0416289450489 0x1a9419983ad07fe 0xcce00a813b045e) (w 0xe463e383910ea5 0x1dea1d6c2a108ad 0x17c48743ff8d5e 0x1c0c41846a580ba)) (q (w 0xcc427384df0276 0x137c43f83ed0666 0x85a357c3ed0662 0x17bc1d642178632) (w 0x85c2888517041e 0x1abc1f688750b52 0x83e00a85e10bb6 0xeb634a88d90cf9))) (q (q (w 0xc64198820f09da 0xeb2107c3ed0666 0xfb4107833109de 0x1a6a107c3330632) (w 0xc641d646af8b8a 0xccc10b84e10e07 0x23f616585e091e7 0x243e10780150fce)) (q (w 0x1c0c27385070661 0x23cc259820f0666 0x1c0e17187788663 0x1a6435788b9042d) (w 0x145a357c90f042f 0x243e22c88f38542 0x243e48783a10dd9 0x143e2d5844f0a1d)))) (q (q (q (w 0x25161598a630d29 0x176a199c5e10666 0x116415085150b1e 0x178419989510742) (w 0xcce00a8217041e 0x15e41d0c5ef0bb5 0x17402f82a10a2a 0x1784487850f08b2)) (q (w 0x5409d86af0666 0x5610b8331041e 0xaa209dc36d0ef1 0x58c3a5420f858a) (w 0x14f444742178ebe 0x1fc439f42a18a3a 0x15da198c7b30ef6 0xa6c00a433387a2))) (q (q (w 0xdb61168920802b 0x1d2c3d28a170ebd 0xb4014842087a3 0x8bc0ee820e8a7b) (w 0x1fa434b420f848a 0x1a24363854d048b 0x8bc12845798d36 0xf743c842c5858a)) (q (w 0x243e02e85748d5f 0x25e62d6844b03f5 0x267e3c485c50f1d 0x1f3a4a6c5c51299) (w 0x19f205cc79d0172 0x1fce34f86890fe6 0x23e4157820d038d 0x101c04b843e91f3)))))) (q (q (q (q (q (w 0xa405e40978802 0x26861ab8422817b 0x10024d1c2310d3d 0xfb436084070066) (w 0x26be3608406934f 0x158a47ac94d11e9 0x2644d74563892a 0xda420e409987da)) (q (w 0x17244cf494d8846 0x26be2e48780933f 0x114145866f0655 0xf2421989e49363) (w 0x234160823e9367 0x178403f8352847f 0x8f21a9c46d0792 0x282c49386cf1432))) (q (q (w 0x58c25e832111d6 0x1a2c4928526847b 0xd84478468b8c56 0x8f42a9868b05ce) (w 0x12f4475839b007e 0x8fc313403f82c6 0x1e9211ec5270d1a 0x146c00a8353007e)) (q (w 0x1d943a988eb02c6 0x1c9438286cd0f7e 0x12c211fc57b0b8a 0x13221a9c9ab028e) (w 0x160028173068e 0x7a0b9c48b0105 0x76430c81a3112e 0x18bc36d816103a6)))) (q (q (q (w 0x17ac1728a0b02e6 0x1b6a0b0c48b0912 0xe6e04181d386c2 0x1e544ff85950029) (w 0x5dc1cd45eb88da 0x5842f284c71416 0x122c3d885eb0f4a 0x13dc1ad84850912)) (q (w 0x1b343828725047e 0xe6e2e287530f7e 0x24842f5c1dd02d5 0x1c0c19283df01e6) (w 0x1a2e11782c905aa 0x183c16189b90fa5 0xca4232886c8d9f 0x21b40e986ce90db))) (q (q (w 0x1a2c2f685530aaa 0x1e942e482eb0f12 0x1b343828725046a 0x52345c7530f7e) (w 0x1e22436c31911ca 0x1e542ca85c90a1a 0x17141cd868b08da 0x19cc002423f847e)) (q (w 0x3c6078815e8737 0x1f9a0afc3850761 0x8c2644673831e 0x704029468b804a) (w 0x225e1ce84b88fcf 0x23960bb8555098d 0x122c0b9839b0c5d 0x1a2c40f84850912))))) (q (q (q (q (w 0x76c258439b91ca 0xe6e1ad839a91e3 0x1a2c40f816106c1 0x5861ad839b0db6) (w 0x1b4258845d04d1 0x14a40b0806f00d6 0x12c41c984b882c3 0x108a134c149072e)) (q (w 0x131419a83618052 0x1e7c1f7847b0bca 0x1a2433e8161090a 0x1f9a0b0c23f09ee) (w 0xaa615582a901e6 0x17b40e985530d9d 0x55c0d141d38b92 0x724181801f0106))) (q (q (w 0x11740c784ab11aa 0x17820abc62b0c2a 0x1f8442f42ab84ce 0x1d6411882a98552) (w 0xec21cbc2ab0eb6 0x14a41c283e308e2 0x185622682ae8737 0x11740ab83b50951)) (q (w 0xb9c1718397098a 0xbac0e982d50bce 0x207c2e484fb007e 0xfe472868b1306) (w 0x12ac25481c906b9 0x55e22e818f07ee 0x14a42bd898b007d 0x70430a86c4807f)))) (q (q (q (w 0x8bc2ec818f0b1e 0x74e29482670556 0x8e449383fd0979 0x1d7c10b82e791d6) (w 0x1c7c35f878103a6 0xd6c2bd85c9007e 0x14a400a839b09f6 0x8ec22e88c4807f)) (q (w 0x12ec03380850fd6 0x189c34685270972 0x13ec2bd82eb124a 0x1c5437186ad0a52) (w 0x260c3a381d30e86 0xe6c01f874b0b92 0x8fc27b8529002a 0x76411e403f82c2))) (q (q (w 0x1d8c0b188eb0472 0x17244c1878703a6 0x1e8c29480150736 0xfc39186c90ea2) (w 0x8fc27d84f70af6 0x1ac036830e807f 0xcb423583b082c3 0x74e295838507c6)) (q (w 0x1d1a00fc01f0345 0xba20d1c75b11d6 0xaac20083c90866 0x11b429480150bc2) (w 0x8fc01f81d307da 0x1b04403403f89ee 0x76c0a184ac83a7 0x154c09241d98fa6))))))) (q (q (q (q (q (q (w 0xed434081d8824b 0x8f617584a90c1e 0x7bc0aa88030d2d 0x8bc32c8052847f) (w 0xe5e0ae808286bb 0xd921cdc05f0715 0x1bc0348721067e 0x70411f86a280d3)) (q (w 0x14a433982cb044e 0xd960eb868e847f 0x1fd443b8103073a 0x1c6c1cec3271006) (w 0x8fc2e4877f0f02 0xfbc27d857b103e 0xaac4f243b188f6 0x10041e483850852))) (q (q (w 0xec4236887308a6 0xec623d852907de 0xd921f1c4850f25 0xe743cf43fd8206) (w 0xf8c03485e50fd2 0x13ec276857b103e 0x14a400a83b1112a 0xb2c456406989da)) (q (w 0xf241c2857300b6 0x11b443984530bc2 0xe76294801507da 0xc22034c47b00d2) (w 0x1a401f43b1856a 0xf8e2e4883680d3 0x1b1c235c87b0d2d 0x13b41ce823f07de)))) (q (q (q (w 0x200c4ce83fc847f 0x1e041fec32710ee 0x262c2e4823f0efe 0xe7427d857b103e) (w 0x1a401f868909da 0x25542d582ae847f 0xf8c1cec2cb0382 0x63c2368445088e)) (q (w 0xd921f1c52908ba 0x1fd443b880308ce 0x13ec2bd89830d2e 0x13b44c586a3103e) (w 0xb2c41f85f686cb 0x4440af82ab00a6 0x176c1e482b30b3a 0x541b283ed0bc2))) (q (q (w 0xd9627683e30a52 0x63c22284470739 0xfc1b2823e87c7 0x17143cc406980d2) (w 0x17143fa87a4847f 0x11742368365847e 0x119c232868e888f 0x200c43b81d706ca)) (q (w 0x171440f87250f4a 0xd96276857b047e 0x143404d842911e9 0x28242ca84010792) (w 0x21cc229824901e6 0x1a4223836507da 0x100204dc03f09da 0x26c477436587da))))) (q (q (q (q (w 0xff43d2409b80d2 0x8fc2e2881f0e4a 0x1d9211fc57b08f6 0x178415985c5107e) (w 0xc742ca80150a1a 0x13b411f83ed08da 0x1a401f809b11de 0x8742ae81be807f)) (q (w 0x42c17883c880d3 0xef42ed819b0da2 0x115a04dc46d03fa 0xee411e41bf81ee) (w 0x1210ec54f098a 0x182434081d9090e 0x187c30780310ce2 0x14342ca831c800b))) (q (q (w 0x8f62ca85e083b3 0x23c201fc03f0d35 0x183c31586810286 0x8f42ef423f8c3e) (w 0xbc62198348847b 0x1cca1a4c0f310e1 0x15cc40543fd8b92 0xaac28d85310976)) (q (w 0x24da223c38504ce 0x197418644ad896a 0x13de1f38374861b 0x63c1fb807f0d71) (w 0x1e942ef845d08e2 0x23bc2e282c9045e 0x149e01f8607061a 0x100c2ef82c912e5)))) (q (q (q (w 0x149c236842513fe 0x13c41f78607061a 0x24c0b84425807e 0x8bc164850d1186) (w 0x14ae16488ee8a4f 0x63c0b48323133d 0x14ac2ef432388e2 0xc3414083230a57)) (q (w 0x1ec41a5873c8647 0x14ac186845d0b8a 0x1094303830d0646 0x250a191c03f09e6) (w 0x142c1ae434b82d2 0xfbc060435d81e6 0x5ce3ea81728183 0x63c23981e904c9))) (q (q (w 0x5ca212c03f0c0e 0xb8c46d83510302 0x1e1c3c0876d098e 0x5ce50a85c90dde) (w 0xfc303847304c9 0x14ae0b788468a17 0xe40d687110cbe 0x207441e81728a9f)) (q (w 0x794388854f04f6 0x724212850b0596 0x13c4279846d031e 0x239a0b9c323007e) (w 0xf4c165c54310da 0x177a212c5430b02 0x5cc01f850b8c0e 0x176c09087108a9f)))))) (q (q (q (q (q (w 0x153c0b9803f0c0e 0x1e0c24283508abb 0xb2c2e4842d0eda 0xb2e2a1803904f6) (w 0x15ce0f481e50359 0xfc30381730bb5 0x211c165893e82e7 0xe421283710b06)) (q (w 0x13c427987dd0a86 0xfb427e42cb807e 0x484165865e86e3 0x153c2ae81730a36) (w 0x17b417289f882e7 0x121404080a905d6 0x442e287a50f62 0x131c25d842d0046))) (q (q (w 0x11b40c781c9084a 0xe42ef808188ba 0x181c2ee851b0a9a 0x13cc278817311a6) (w 0xb2e0b98889007e 0xfb427ec4330801 0x1bb428e87888a9f 0x17242ed84710102)) (q (w 0x5cc01c854d11a6 0x181c16584f309e2 0x2a40414081807e 0x17143d883b50f4a) (w 0x8c051806f1092 0x10942638581085a 0x269c008815d02ca 0x14c1d7861b0976)))) (q (q (q (w 0x20428d81ed10de 0x5cc469854d0072 0xacc27984f10646 0x5cc444803f0596) (w 0x19c05789328023 0x1bb42ee40238976 0x27bc3c0408188e2 0x2041fe85f710fa)) (q (w 0xfc236845d0c0e 0x11520b9c0110646 0x21fa165c3ef0332 0x1cf20b9c03f02e6) (w 0x21f44b243b58b8a 0x14c41dac61b076a 0xff622e846d031e 0x211c0e7846303c5))) (q (q (w 0x1ac425d858310aa 0x10963b389d50e2e 0x1c44285c1210a15 0xc8c008817307fa) (w 0x8c0c1455d807e 0x19dc32d832b068e 0x11431383130cde 0x5740b281f507ae)) (q (w 0x280c3458849108e 0x12e450a85830b02 0x8e2a1881f0976 0x5c407d84250aba) (w 0xc8c0b9851b0326 0xfc27984f106b6 0xed42338964884b 0x19ba1dac1930046))))) (q (q (q (q (w 0x33c19580350c3a 0x21240a280870626 0x1714020873d0972 0x234c1da83f10046) (w 0x146c0c984250c36 0xd6c191801102e6 0x8e01f84f309e2 0xff42e4850b0f0d)) (q (w 0xfc0b983230022 0x4601188890046 0x8e25d80670971 0x5c423981210bbd) (w 0xe9409a83c8806b 0x176c1648267075e 0x10623683ed0bbe 0x26dc441806707e9))) (q (q (w 0x117404087eb0f1e 0xc343b5870f0e56 0x11b42a740878bb6 0x176a043c0870f56) (w 0x1d0406587ab08da 0x1cac1ad8193010e 0x21e186876b0dae 0x1eaa067c08500cd)) (q (w 0x24b403f80cf0792 0x3ec239878f056a 0x5c401a84bb0972 0x1dac43680870a36) (w 0x21e387872b061a 0x189c0c180e9068d 0x18cc33886090c56 0x5340b3864b0ca2)))) (q (q (q (w 0xc8410d821f07ae 0x160c2c088f70fc6 0x1eac46488ed0a3e 0x1b5c39582350082) (w 0x1f2c29d851d0e1e 0x22343db40e98f9e 0xdd413d842d0efa 0x32c3a08039035a)) (q (w 0x1cac1ad81930106 0x60a065c70f0dae 0x486319862b111a 0x11b44ff866d0f6e) (w 0xc4c06587ab0656 0x23dc10a821b066a 0xf4c1ed83d70b06 0x5540ae816502de))) (q (q (w 0x12ec26385810632 0x14ec074876b113a 0x181c04387cb0a3a 0x13c41ad84f30326) (w 0xfc3e7870f0e56 0x131a008c0110f8a 0x11c304403f82fa 0x131c0fa8582808f)) (q (w 0x2541b840878a8e 0x1244216853c812b 0x44300830c8197 0x516190864081d3) (w 0x1a220b9c4910be9 0x11ec0bec6c708d6 0x94a0b9c1730bea 0x39614080e50352)))))))) (q (q (q (q (q (q (w 0x97a04cc04d0131 0xbbc3f941838a1e 0x14540c181f585aa 0x442ad81c10a26) (w 0x19ac4bf867c8307 0x22e20c1c1830d2a 0x3a40088183031e 0x60e300801081d3)) (q (w 0x168a129c55b0be9 0x63c238822707ca 0x156c0c185631172 0x3a607484ed0022) (w 0x3a2189c8ad0791 0x25344d040e98a52 0x5e0a480168647 0x116a1a3c73d0ef2))) (q (q (w 0x124409b81330646 0x12442b180bc8647 0x1fd43cc437187de 0xebe41b85cd0f4a) (w 0xed62fa858b1171 0x1e421fec0f71179 0x10963d1879f0fd2 0x3a41da845d075d)) (q (w 0xebe00881830136 0x14e434482450d8d 0x10b62e68976848b 0x8f2285c0a51105) (w 0x226a11ec8b90a66 0xdc41d7847b085a 0xebe008818301d2 0xfbc216c0291299)))) (q (q (q (w 0x1d944bf87528a7b 0x13b4335854f8b9a 0x3a41da818f0a6a 0xed60088183075e) (w 0x1fac40b884f0009 0x1d6c17583290642 0x1e0c16687810e8e 0x1adc37787870f12)) (q (w 0x72429a854f1316 0x26c2bd845d031e 0x235c1f9823e800b 0x147c40b8521109e) (w 0x1d1c3ad896f05d6 0x1e243c187810346 0x262c35b86ef0f0e 0x15ec002823d0a9e))) (q (q (w 0xed423d84910136 0x3a41d7835b09da 0x1ec2002c0110306 0x60c04d41a3868e) (w 0x124429e8370847b 0xb3412285f4859b 0x97a1a3c0110306 0xd1c276801103ea)) (q (w 0x9140b941f5800a 0x5ce0088183059a 0x1b343a9816305cd 0x8fa122c98b0eca) (w 0xbac4278987043a 0x1b0c37d874d0a3e 0x26c210ec7af0f3e 0x15fc25e81470726))))) (q (q (q (q (w 0x1d7c10b84ab0952 0x1d0c2bf860e842f 0x46c0ed80310d02 0xc8425584a901fa) (w 0xfdc1fa881713c2 0x1a2c10b851f0822 0x874344885b1316 0x1bc41d640319316)) (q (w 0x1a5433e81630d46 0x15ec23d82450062 0x7d40b9835b09da 0x60c16680e9047a) (w 0xbbc2c840318022 0x5ce058862081d3 0xc429a818f03b1 0x17ea002c0050306))) (q (q (w 0x8c4074403185aa 0x60e2e6878281d3 0x3aa0ecc5cd0cd5 0x180412940eb8c9e) (w 0x1b1422283bc83b7 0xc4c43941f5841a 0x22f210bc8ab041b 0x38a10ec94d0262)) (q (w 0x14ec10c40e38052 0x1d1437587190ef2 0x8f61e786a08433 0x8fe03180610ae9) (w 0x916236805b042d 0x260c49289f30c25 0x1c6c3c0875b0ba2 0x29435142538d6e)))) (q (q (q (w 0x5b400e881f04bf 0x1a54173c8831296 0x86c4df431388ba 0x205c0ae816511a2) (w 0x1a8c44183b101f6 0x240b6801d103e 0x1a5434480f70d8e 0x1104129831308aa)) (q (w 0xbdc16a84fb0bc6 0x5a413a40fb8bfa 0xd1e0c785d70627 0xd1c22a844708a5) (w 0x17d421680fb045a 0x44122800509e2 0x221c065873081f7 0x28416a825b0eb2))) (q (q (w 0x12f2065c94d1282 0x1d7c3b08759028a 0x58444187630dce 0x175c103815506e3) (w 0xe4e16a818f0ba6 0x1bdc3cf86750ee1 0x12e4194831f0f46 0x189c33180910a46)) (q (w 0x53c0dd86610caa 0xc2c11d829501fa 0x9840b083b1056a 0x3b40b9825a829f) (w 0x1d843ac8983102e 0x53c3b186e70ebe 0x20740b0837104c2 0xe4c22a80e7029f)))))) (q (q (q (q (q (w 0x5ce16a881d03e2 0x3e4c08269001d 0x191c32486390c26 0x3f40db829501de) (w 0x854185823b03de 0x5840e483b1056a 0x3b425b862c836f 0x1d641fa8983102e)) (q (w 0x1d9c373875f0ec2 0xdc40aa81b70ec6 0x6de0e4881d02c2 0x17f40b9805b05f1) (w 0x178c27d82530bea 0x1c6403341738882 0xb5c4f983f50dd6 0x6ee0db8883036a))) (q (q (w 0x6ec3ac82d7036d 0x53c0f98294836f 0x5ca0a7c2b50762 0x178c22082530196) (w 0x91400284f109f6 0x81c17c40cb8022 0x16c0b485fd02e7 0x440c785d30bae)) (q (w 0x29c15541bb861a 0x6ec229838503df 0x32e0c980fb0196 0x78207dc2d70d3d) (w 0x6ee2d4818f0892 0x178428981df0389 0x11442b68294838b 0x4fc03f811701ce)))) (q (q (q (w 0x16a415a830b0476 0xe6444b41178d2a 0x18e4309800f03e3 0x1e407786470c92) (w 0x3e13081610476 0x86c4c1881701d5 0x1b9c3af876102ce 0x98400787630ece)) (q (w 0x20741b881610612 0x1e646581c4801f 0x1e40b885d5022d 0x13ec2f1844104a6) (w 0x1e60dd82d50b52 0x3ae15583850a21 0x17f40dd8079014e 0x91406585a90bea))) (q (q (w 0x7412f40798022 0x6da065c94b02da 0xb9c33541178fd6 0x3f400741b78d2a) (w 0xbe4185814f0232 0x6da007c23b05aa 0x1fe20dbc46d08ba 0x131c12d8321102e)) (q (w 0x1a7c351816d103e 0x1a2407d894b0d8e 0x14278842d0a72 0x6dc18683470cd6) (w 0x6de03c845d08da 0x6620e2c9b306c9 0x114c28285e100b6 0x6de03c81b708aa))))) (q (q (q (w 0x7ce34a80fb029d 0x21c434a80cb1105 0x5040ef866b103e 0x11cc22485310a2e) (w 0x16b42d4845d031e 0x178c12940cb87da 0x17c401481a48283 0x17c42ef41a58bb6)) (q (w 0x141422b810b0b22 0x1ea0d2c1a502e2 0x21541ec88a10c86 0x5b400486a313e6) (w 0x1a5407d869f03e6 0x11040a081a5103a 0x14e4002819309f6 0xfb41f780cb0b5a))) (q (w 0x4403c856f036e 0xb441c281be80f7 0x16c05385e10556 0x15bc0db80cb00f6) (w 0x14279801100f2 0xf3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1117025214377279707),(3,14794586003383372529668),(4,1966192),(5,1153058408503091397),(7,12053445387993202110055777561483093282601421541108921670107170),(8,1144050660432199899),(10,129758010237125),(11,47832447000596),(12,1745075),(13,188186834760201105790816354310),(14,7),(15,9740205156482844753944),(17,32644133314793692962357254),(19,137),(20,151),(21,167),(22,199),(24,1153061708313116735),(25,8006846305223574782101),(26,1153051812507115707),(27,13423018121),(29,75264155603631956639121576),(30,16107577515),(31,60480052125731),(32,140752186941621),(34,15089778950057228369924),(35,4337944131452902094995284308697456700360278020),(36,5839118358),(37,8892389116999288537254),(41,13691617436),(44,14942214005766452543494),(45,159),(46,175),(47,207),(51,210470662604424519479910858758),(52,8892389100502855819420),(56,10805821596),(57,12080996517),(58,131956362322120),(60,74962071835286824235524282),(64,1153051261811777723),(65,1724197948860790897544003651158020),(67,62129655570479),(71,10182836931263069331474),(72,11216124826914795126824),(74,8117553797862075375769),(75,614084758301793266685036757173),(76,986405429537317021),(77,140753663385813),(78,116558702772373),(79,116560313417877),(81,4026916903),(82,227806659448066174745609027588),(83,15906726069),(84,69826371051551),(89,10256632915856673923090),(90,1245217),(91,69824827285529),(92,9372026963314640535600),(94,8486502191235264528584),(95,100066162573463),(96,986404329220399256),(97,534854781291855223646099546248),(98,1523803),(100,32988905922595),(102,1148547113099509926),(103,210470662604424519480112185350),(104,8892402629997260054577),(112,1917019),(113,972878685320454280),(114,576945347238037414245242708116),(116,17114292407),(117,71939794188743398815129781),(118,5704761373),(120,5719862363128656155833301779791891),(122,8523751535),(125,12214329403),(127,14462490573459618586658),(129,5704810525),(131,119857573249179),(138,995395035397914781),(139,1471372336408567776644085458265138490473527643565942284318),(144,7890072760963086214188791236788230),(146,69825901289551),(147,29139004497942),(149,2080954),(152,102265051635863),(154,8117553796212875280533),(157,8634040096882086985822),(158,7047489502705573830697),(162,2089303616435177306580855751229444),(165,131953275027628),(167,313095338716472133439931695630525141418010),(168,1342104577746755623),(171,36724365508588482397774454939118075908),(175,71335294317890093301997764),(176,507921),(179,10773132750418941878306),(181,11544101029),(182,17),(184,15906726044),(185,584365431687399629608130478238),(190,126458200129630),(193,117660227297366),(194,10847144907794660253730),(195,140754602934335),(196,62129789542441),(197,2080859),(198,1917146),(199,14832853164),(200,126456052433063),(202,12818284569),(203,2080986),(204,103916332368027),(205,16175177884),(207,10201055292),(209,8634040096882086985748),(210,42373990443441712782506735845376409769),(213,136905372786904),(216,72544109294885952004866184),(218,954863182198333499),(221,1071985918763294931),(222,8486331036855090610326),(223,67103500542403732950991004),(225,64382716206256697879199880),(226,66499000712086124095766683),(233,8670969634171584471212),(236,1523819),(237,140203907703006),(240,1071985919098699949),(241,1541591888941272553707278082113540),(247,129207381885109),(248,761933),(250,633898146676455129764551188655),(251,3691388975),(252,131954080358574),(253,855786745484386458),(254,140753663336636),(255,1153058408234410137),(256,64079857656643871738888341),(257,1785946),(258,572019281995948105),(261,98966247743529),(262,67103500542409780936261790),(263,7527127368819182772372),(264,1148548761762881719),(267,70428120337833205308014750),(268,318534538782627129144983723424764873900036),(270,318543013706612852211906151264424379760796),(273,1148549312122773662),(274,14832804012),(276,14497276114),(277,131404995747998),(281,46734210809923),(286,77077839544019371282784442),(287,1080995317913796767),(288,15973802210),(291,2292100472652267710702864497246212),(292,1153043565163274450),(295,7859128224800700661913),(296,75263454537274166670033052),(304,4161118245),(305,12175256455500821782597),(306,140753260478620),(307,13691756725),(309,1148520721666203814),(310,104465954169010),(314,846777347407683748),(325,51682885541955),(326,5030532812734094830307495147503768),(327,2292105426830165765949484571869188),(331,5704917069),(332,140204444623063),(333,14832853189),(334,75263638950665110362030216),(335,8855491124149307170868),(336,69826572542025),(339,589330793994158900944882360507),(340,8670956115124821647538),(341,129757137698997),(349,7932955736791659724953),(350,2089320948200522271119745751318532),(353,188185324230183448801647394820),(354,75263454609335059444170908),(357,67103500542410879978127518),(358,77380661380309477790277847),(372,103915929665685),(373,6308929565),(374,572019280922189901),(376,8117526774615043907737),(386,884741),(387,7248191533),(390,140753260732597),(393,846777347407716521),(394,9740205156482844770328),(398,140753663393979),(401,631419848451025172784362283167),(402,104466155479210),(405,11953868503918762827842),(407,8486466160788306116692),(408,8855401025766601654366),(409,9372026984762365960366),(411,7822176175560715829308),(412,1153058409375260841),(414,1153058409979240617),(419,9482621869813164056745),(420,4442372646602786243501544275476635),(421,524943402959740189905207394456),(422,1062970470889250971),(423,8781695141208056643639),(424,69826371108919),(425,118780098083942008430395396),(426,117661570236615),(427,126457461932231),(428,126458200178887),(430,39383146286144804600067481766267814045),(431,463918595744276548),(432,122060220809414),(433,14630494293),(434,990912329042010308),(438,7822266264600257527964),(439,66498447197157976790220948),(446,12629126402398977608884037009841192964),(451,42207857228854686786719678552132247725),(456,8855491090059480236064),(458,9445881445773925122096),(459,14124629614399364414552023442296717316),(461,15705145547),(462,8707921659766565609626),(463,16107839691),(464,1148549312458514652),(465,1153058408503091386),(469,7449796687),(470,12080971844),(472,34088820318256),(473,628948802636715673673136324758),(478,140753663516892),(479,860289795624386711),(480,69825901027369),(481,1153042458469711913),(484,990912328840544404),(486,1121500773102297254),(488,8634031088584394416212),(490,140203907596478),(492,4161183789),(495,104466155479194),(496,124259109584986),(497,8707921671313719779515),(498,114912791199944),(499,131955422773452),(500,14832795845),(510,4746633558828370772311303246823580),(511,1144046258962169919),(514,968391031027605652),(516,62129789820976),(522,1338772745269375909803418336673796),(523,62129789821008),(527,138849662660683214131357996978021152636932),(530,8486466160788306247764),(542,74961407666921880757280905),(545,120410819035284),(560,62129789821001),(561,7248076835),(565,109958075760727),(572,119853680353353),(576,22971214066318568870453252),(582,124258908332213),(588,1153061708111732943),(589,32989040082975),(593,2576059161281805723769204740505604),(598,1053968771340492978),(607,4026982431),(614,279798931434322232469683748868),(615,2555846080552074081696962081587204),(616,1085496718383702214),(618,1148538315932745878),(635,594276508452219125133540360328),(638,8117526774615044030617),(643,15168348370),(645,227806659448093205139466272772),(646,129757137559733),(647,71032767728592055201939643),(655,7181344845),(659,8670960609377996054681),(661,91817744670823),(662,7822248250201748045976),(665,132507057496245),(666,140753663074477),(670,1049460773666611401),(678,1080992568865448047),(683,1582216129875072058550574156660740),(684,1035930177400258623),(688,113262516822174),(689,1153061708514418895),(692,15504007274),(693,569483248557709473859642834972),(696,2089303612203088261587729672962052),(697,6973698017312745242760),(700,9372026982013318381768),(703,7181082669),(706,1067415241476407344),(710,8634076146023964197018),(713,118780097962344818491392004),(715,1148554810352271576),(716,12752142390),(717,8560262144282467025032),(720,8855513644349823500479),(722,837768498012176421),(737,1153058407294771353),(757,11476992165),(763,102266662019124),(772,14351864145614343290884),(773,1144016572014460980),(774,14499438098204019703812),(775,14499483139698522718212),(776,14647012050793696116740),(780,3252489),(783,14315015698961427202052),(785,14610163604140780027908),(786,14794640053176776130566),(787,14942204997467551956996),(788,1819523525804507194),(789,14351918195407746891782),(790,153825576008423414444884663127163933868036),(791,14610172612439680614406),(792,1769983929903431738),(793,3186983),(795,88255385108873683681992741),(799,128654940528692),(802,3219739),(806,3219749),(809,3350821),(810,3186987),(815,126456320483430),(819,105015844110507),(820,2089303614319446428280013556072452),(821,1523770),(825,8670969634171383144620),(826,255041944664600915159088676868),(828,3187019),(829,3318091),(830,1376296),(833,121508518387863),(834,12876169661212082176004),(835,7584202797),(836,1884262),(839,277331515939561721611654660100),(840,1245208),(841,6863008542918494183482),(842,1474612),(843,1638472),(844,1917034),(845,2080894),(846,2031736),(847,1490998),(849,1736788),(850,1144046262452805858),(851,8670969634170108092603),(853,1071985919098437788),(855,954873079749312593),(857,116011228913814),(858,9408956492909703970936),(862,12685050021),(867,1753174),(869,15973810407),(871,106180727402945769490059087701140614201348),(874,614082641722238621718240624804),(876,140203907580091),(878,14295916630),(880,56628808704041),(882,1121523314298650777),(884,828761849185239188),(886,13691756731),(890,1144016572148334655),(892,77077064627628293481644188),(894,10805035068),(895,122609909039255),(897,1053942376886517823),(899,140753663393973),(900,50033618231376),(902,139652943757487),(904,131953878622320),(935,1144036913717919918),(954,3959873574),(970,140753663336629),(976,119860995547220),(982,139652608213087),(988,1153058409979502793),(989,126456320319590),(1000,139654620708923),(1001,14462598659850004201478),(1003,2089281327771555914135819929124868),(1004,1148554810352115913),(1005,140204444598494),(1007,14631256171),(1008,1058450378587521197),(1009,62129588461606),(1010,77380440014875341092094105),(1012,60480052453449),(1013,50583239565331),(1014,129208120131762),(1015,1148548762769801437),(1016,51682885427225),(1018,6174711881),(1019,47832917008409),(1020,2089303614319446410256819423412228),(1021,140203907727582),(1022,140203907596495),(1023,112712626946228),(1024,8191345281054270775475),(1025,5704851492),(1026,60480052191273),(1028,9187383865151929393302),(1030,127558852821190),(1031,140203907334319),(1032,1121496924677259414),(1033,968391031363518614),(1034,56631224819782),(1035,6912925775),(1036,12752191671),(1037,434181),(1038,1474565),(1039,5),(1040,60480052387913),(1041,29140279623709),(1042,1121515067961417897),(1043,824258248953872534),(1044,128650444185641),(1045,50033617985561),(1046,968391031161823382),(1047,696325),(1048,131957100282024),(1049,1121500773102297238),(1050,12483723305),(1052,70125519893996081396629640),(1053,122060287959250),(1055,8117526774614707372085),(1056,2147688453),(1057,1153061707843354831),(1058,102816485245076),(1061,46733204037657),(1062,122603130396704),(1064,116558433583157),(1065,62128715800608),(1066,7584202829),(1067,1148554810352296158),(1068,1121523864993988761),(1069,1736709),(1070,2089281327771814240610445900775428),(1072,1062970471157817499),(1073,14698610903),(1074,11207688247),(1075,8191340772507713487006),(1076,900822188578897983),(1077,7822239234750920949822),(1079,131957302050973),(1080,64080005230596461482508444),(1081,999920078253891738),(1082,14228742341),(1084,46733271146521),(1085,56631157776457),(1086,50583239565337),(1088,62129588314185),(1089,3959857188),(1090,32439284441120),(1091,34088820318233),(1093,3691380767),(1094,5838921759),(1095,62129789829193),(1096,3020202016),(1097,47833453879321),(1100,9187325324955051434148),(1102,7584178244),(1103,136905372786872),(1104,3959873558),(1105,56629546901545),(1106,8855274923877523652670),(1107,47832715681817),(1108,69520097627376896986366014),(1111,1148539963521687590),(1112,62129655324720),(1113,990912328102305951),(1114,70730278001252019864174746),(1115,128658297209010),(1116,140203907711196),(1117,140203907711164),(1119,62128715800601),(1120,136355146301499),(1121,6936791021115222990996),(1123,9187302805307043135638),(1124,7584178212),(1126,46732801155094),(1127,62129789829161),(1128,3959857183),(1130,6308986905),(1132,4563836969),(1133,60480052191267),(1134,100062940946473),(1135,932350138709885086),(1136,4026966057),(1137,62128715956297),(1140,1153058408234393753),(1141,7248191529),(1143,17047568570),(1145,71335294344902343942168731),(1147,62129588461638),(1148,70729097265500169579102362),(1149,1080992565912174650),(1150,129757137559725),(1151,8634076146574324023493),(1152,6107619350),(1153,62128581582873),(1154,2089303614319446441790812438183940),(1155,117660227461206),(1156,140203907670238),(1157,508963388580864073),(1158,62128111820870),(1159,1080995317913796814),(1160,75263823593768775060996251),(1161,4161241113),(1162,12684083225),(1163,1035927976698961979),(1164,124258908332215),(1165,62129655382057),(1166,7583670308),(1167,9408681751339450286230),(1169,1582161660512826952449269436645382),(1170,434221),(1172,6107619398),(1173,56630956449865),(1175,139652204494907),(1176,139652205330516),(1177,8523538454),(1178,9371630605863219798069),(1179,124259512541362),(1180,1144016572014461054),(1181,128657222451259),(1182,140753327759565),(1184,1148548761561784510),(1186,12685050024),(1187,7822104082230603603991),(1188,828759099802173604),(1190,8597182655677521797270),(1191,70729171056983362579579052),(1192,1085495616992747689),(1193,1153058407294894249),(1194,8707921672961711890605),(1195,7449534511),(1196,1080992567657201732),(1197,128656485163167),(1198,130307832791211),(1199,579426366505895801857896915130),(1200,128653061480472),(1201,62129655177263),(1203,999919527893991621),(1204,1071985919434211494),(1205,1035926881616838715),(1206,9445818463007429746864),(1208,8633891473697612832933),(1209,70730278001253668527489173),(1210,12081004709),(1212,8154447284909244899501),(1213,8560293671679284551816),(1214,14631256191),(1215,3959857193),(1217,696397),(1218,17047437371),(1220,1153058409375260825),(1221,770065),(1222,1153058409308299417),(1223,9371981919625544007806),(1224,1153058408301519001),(1225,62129655324713),(1226,62126568210473),(1227,12212086874558538317828),(1228,62129789599785),(1229,1035929081647349928),(1230,51682751389769),(1233,12550823990),(1234,9187478468235586101401),(1236,6107603017),(1237,14499559723433250127876),(1238,15906439365),(1239,116560715833428),(1243,46733204037661),(1244,4161241119),(1247,115708965801159593283899495581450191814660),(1248,14124629597067598885097520321049706500),(1250,139650057699387),(1252,46732801286169),(1253,9371630605862749773865),(1255,1025949988098067842281918759070915489685356548),(1258,8855473082259450224692),(1260,139650056806452),(1264,51682885148691),(1265,118478235595455469220659206),(1266,98966449619093),(1267,6308864032),(1269,1144045709810909342),(1270,62128715800605),(1273,5704687645),(1275,508940846713184297),(1276,279798931323641768027426439172),(1279,990910129817329860),(1284,13624737989),(1289,712711),(1290,7584202769),(1291,62129588052009),(1297,3691372566),(1302,71637488735172821102510234),(1303,846779546229489727),(1312,119988322769652000655196164),(1318,860289795624386715),(1321,83569192656951),(1324,8523276326),(1326,1724175665335251888982071854546948),(1332,1785915),(1333,572019281995685929),(1336,1035897740867330089),(1338,1153058408301404313),(1340,98962221211673),(1341,1785983),(1344,14765490244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1047691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c3f583210829 0x232404383f502ba 0x1e243ad853b0a3a 0x1bbc3c3878b0f02) (w 0xec43b2407b8d6e 0xa7c20487668197 0x1d6c05288c88283 0x1e2c38d87810f12)) (q (w 0x1e92052c0130dde 0x173407e8705019e 0xad40b0830b036f 0xb6c08b41f39106) (w 0xad411d81f3036a 0xc843344117814a 0x1b9c3af87590ec2 0x4c08b87630e2e))) (q (q (w 0xbdc2fe40a5814a 0x81e4f9802283e7 0x1e243ad851d0fd6 0x1bbc3c5871b0f02) (w 0x94e1918940848b 0x1d9c3b0834511ed 0x45c05287650ec6 0x220c0ae800e814b)) (q (w 0x175c2fd863f0b9a 0x63c22080a50566 0x256422e846d048a 0x17c1fe81f304a6) (w 0x13cc0c980790022 0x11c4236845d000a 0xbd42fe400f88e6 0x220c0db823a822f)))) (q (q (q (w 0x175c018830b02c2 0x91431f80a5056a 0x45c10e895908ba 0x44220800f00ca) (w 0x1174002807909e2 0x11cc238818f08da 0xc603188de801f 0x3e00887ef001d)) (q (w 0x3dc032c86f0bc1 0x45e0f980a58332 0x94c09882cb00c9 0x81a032c455129a) (w 0x1e043c4875b0a3a 0x666377878b0e36 0x53a0dbc5cd0ef1 0x173431f877905ae))) (q (q (w 0x9141f9823a829f 0x53c3c0875b11f6 0x8dc057807c83e7 0x1db43c181990976) (w 0x178428d814f0eb6 0x45c03281f30566 0x257c22a80e7038a 0x1e42788011001e)) (q (w 0x3e00284f30326 0x250412985d302e5 0x104203ec18f0bea 0x205c04187f9090e) (w 0x14ec46d80870fc6 0x1db43c1851d0642 0x1e2c38d87810f12 0x20e00986ef0f0e))))) (q (q (q (q (w 0x1ec43bc83210ce9 0x1efc39287050f4a 0x20c2e681738026 0x4403e819992b2) (w 0x724236845d00f2 0x63c167816904ea 0x1f6007800509e6 0x1db43c180170e65)) (q (w 0x1ebc29d87b283e7 0x68c2e681f2840f 0x257c1e482f100fe 0x20c0e6850283e7) (w 0x147444e88c90a76 0x7363c3878b0f12 0x260c12c817f048d 0x1de40b982d70206))) (q (q (w 0x1efc39286cd0f4a 0x734081c5cd0f8e 0x45c1bf81f302e7 0x1f422a845300ca) (w 0x13c4008800f046a 0x14279819300f2 0x196464878a801f 0x26ac043815d01fd)) (q (w 0x14742bf88c90fc6 0x1c6c3c0878900f6 0x1f635b87870f16 0x205c10d88d1072d) (w 0x1ec4065888307b2 0x1c9438286cd0f4a 0x21e2e687c70f7e 0x2534098804f0715)))) (q (q (q (w 0x1d9c466873e8197 0x142c3d240ff8f4e 0x4c39287050eca 0xc4a03dc07b0b9a) (w 0x63c4ac807b059e 0x64c03c845d08da 0x1ee12a800509e6 0x115203ec07d0eb5)) (q (w 0x3c11f807b014a 0x87203dc00500f2 0x11cc0e48199047a 0x1174236818f08e2) (w 0x1e400784f10022 0x732052c07b000a 0x8d40b94117829e 0xf2c0658217022e))) (q (q (w 0x115422980e706fe 0x64c278807b014a 0x1e4007823f09e6 0x21c31f400f800a) (w 0x1f612a807d00f7 0x1db43c1814511f5 0x1bbc3c3871b0f02 0x1ee03e881d00f6)) (q (w 0x1f6014802b104d 0x19444e82610105 0x1f4081878b0f12 0x17f416a807b046a) (w 0x1961f683ef0326 0x243a03dc5cd0d31 0x3c032807d80be 0x1427980790022)))))) (q (q (q (q (q (w 0x3e236820c800b 0x1f043bd86e10ea9 0x1e2c467874680cb 0x20e057825a80f3) (w 0x33a043c65302cd 0x86c18440a5811a 0x114c341845a8197 0x17e411e85a081cf)) (q (w 0x1b843a541038bea 0xd5c07341178ee2 0x121443d40e78836 0x9e4116899a8263) (w 0xfbc073841c828b 0x92c0aa880281cf 0x1d344708760829f 0x6662e4877e82e7))) (q (q (w 0x20420e6c65f0f89 0x1e720f9c02b0052 0x1f3a10bc7ab064e 0x126405e421d8b92) (w 0x8f607385b30206 0x8fe016805f09ed 0x17e42fa80310b41 0x91649a87aa8063)) (q (w 0x2442123c7110f9d 0xfbc22a845306ae 0xfbc11e800484a7 0x97e29985de847b) (w 0x181429a818f0e0d 0xb2e2e4898e84d3 0x1e3c3a38a6b0ed9 0x91c0a282e78596)))) (q (q (q (w 0x91a17ac00504d2 0x6fa189c00504d2 0xc3425a41bf9166 0x13bc07389370b66) (w 0xaaa18fc22d000a 0xe140df415f82be 0x28413382d11066 0x1eac19f8413029e)) (q (w 0x53e11687b70f3a 0xb463c181310efd 0xa0c277814f0b92 0xc7c002830d068e) (w 0xd2a0a7c8ef05ea 0x11cc0c7842f04ce 0x13bc12980e708e2 0x1dfa18fc0050506))) (q (q (w 0x150c2e487830fd2 0x1e7448587aa8647 0x1f12191c3230f6e 0x53c0e643478b92) (w 0xbd617a81cc829f 0xc7c1a5c3230399 0x53c18982f509de 0x2714168414f800a)) (q (w 0x91a168c14f1272 0xbd600282d109d2 0x1e043a389c90e65 0x53c189c9c50c16) (w 0xc7e17a8005134a 0x53c18f896b0f0d 0xc7c2758246863f 0x10dc4c8431f800a))))) (q (q (q (q (w 0x188c30c801e86af 0x21f417581c90652 0x121422e818f07ea 0xc2429284a2803f) (w 0xbac19481c991d6 0xca6110848507ea 0xca423384650391 0x146c03c41c98442)) (q (w 0x7c0e482b30bc2 0x1214110840f068a 0x1bbc3a385a50a86 0x24e435b871b0f06) (w 0x15ec498860b138a 0x1e64e28786803f 0x10ac41d401f803e 0x13d41ad801f07de))) (q (q (w 0xc7c2bd814f000a 0xf741af8906803f 0x150c2128199064e 0x13bc1a5831e8333) (w 0x15ca0e4c005003e 0x223c28d85dd0a56 0x221c39a43298a86 0xca43bf875d10d2)) (q (w 0x22c1fd4329806e 0x1e743d58741064e 0x1564443434b8ed6 0xca43c387630e76) (w 0x11740c783298696 0x269407385b30492 0xc7c0a781c907de 0x1400f827d09de)))) (q (q (q (w 0x72616881cc803f 0x1e2168c2f50f81 0x72427482d105ce 0x72600f814f000a) (w 0x13ac0e68323048d 0x72600281c909de 0x7363b589cb0ead 0x53c073842f0625)) (q (w 0x91a168c0050392 0x1d1c3b6807914d6 0xb442748939138a 0x1e6002801f029e) (w 0x10bc19483ff1149 0x11740c785b90b66 0x13bc275825301ce 0x53c00281c900f2))) (q (q (w 0x7ac2ee401f803e 0x1e6238818f04ce 0x17e42ed886f037d 0x9e429640e78bfe) (w 0x39c03c87e50062 0x1f6c2fc85a10796 0x7c2ff8269061a 0x9d4018414f800a)) (q (w 0x11c403c8267029e 0xc342d083cb01ce 0x17fc2fc87db04d2 0x22ea073c01f000a) (w 0x7c3ed858b128a 0x1a420a7c0e7000a 0xb543358695110e 0x1d0a0e4c5f9037f))))))) (q (q (q (q (q (q (w 0x285c3d84247919e 0x722133c7610e9a 0x39c0a784f506ae 0xb46002801f0bfe) (w 0x1312032c0650f15 0x32e06588db0ae2 0x1d143a682e78106 0x22a44ca86ad0e2a)) (q (w 0x11cc13282b300ca 0x46401882d50a72 0x14f42fc821305f2 0x53c16887db09ea) (w 0x1400f85ff01ce 0x176c282845685eb 0xbd4189c5ff0fb6 0x1f6c10982f90266))) (q (q (w 0x17fc16880310bf2 0x53e002801f029e 0x2522168c5cd0f7d 0x99401581f903d2) (w 0x1f40c784730426 0x17fc2fc84eb0fb6 0x14da03ec00504fa 0x16b43ff81ed034a)) (q (w 0x1f412485db0bbe 0x1427585ff0fb6 0x1ecc3f4879a80fb 0x1c74173876e834b) (w 0x1e4a0f4c90b0d76 0xacc21281e90fea 0x1fd43cb41a5834a 0x11cc13281a50f46)))) (q (q (q (w 0x464099831308ba 0x8f403e803105f2 0x14e40a784ef09d6 0x17fc2fc821305aa) (w 0x39c002801f0fb6 0x1e0c4438738803f 0x540b8897280fb 0x100c43984010212)) (q (w 0xfb41d1846d0b66 0x1e02002c005003e 0xa1c2e0401f822e 0x45e084809c81cf) (w 0x2f61f7842b0179 0x16f20a7c2d70e61 0x158c05e41a5850e 0x40c24c80bc83db))) (q (q (w 0x40e4a3879e817b 0x8f63ac88870e61 0x19aa00fc01f0f45 0x9260ed807b80f6) (w 0x1cda173c5ff0062 0x1d8217ac75f110e 0x1c4c065407d80fa 0x206c3fb80830e76)) (q (w 0x32c453872e8197 0x8f6452807d047a 0x1f43ad80cb0ed9 0x1d3203ec8a5047a) (w 0x7c45481e9132a 0x1f4143843700ca 0xc4c23982650566 0xb9c17c81190266))))) (q (q (q (q (w 0x17e410982d50a72 0x92405e85bd0fb6 0x7e00285ff0b76 0x1400f89890391) (w 0x9e4018401f8bfe 0x16f4124801f061a 0x1db200fc0050bfe 0x1e0c3c78733016e)) (q (w 0x169c4b683e48063 0x63c0cd85dd03ca 0x912032c47108e6 0x117401889d90b92) (w 0xef413480650f72 0x10dc2dd40318c0a 0x18141de80650062 0x1cfc4e487548063))) (q (q (w 0x221c3b5407d8ece 0x212c3b540bd8e82 0xb7445240cb8e82 0x6660cc87ae8393) (w 0xb4a0f4c3a50a6d 0x7a60f485e10216 0x1e7c39b88a70ee1 0x1efc23087968427)) (q (w 0x229c3be423d8f82 0x7243c542458f1e 0x172400f869a8393 0x1a3c011401f8cd6) (w 0xb4e4c18249924a 0x230216ec5cd0f49 0x1c9416942e7803e 0x206c2bd8a130b9a)))) (q (q (q (w 0x8ec4f980851276 0xb7616e863f056a 0x1544189c181098d 0x205c30f862b063f) (w 0x19aa194c983124a 0x1cac16942dd85ba 0x26dc04285c90e1e 0x13ec15a881b0476)) (q (w 0x76c2bd892f13b2 0x15542f6434b85ba 0x2b44df435f85ca 0x616989250002) (w 0x1bbc38d86b709f6 0x103c175834506be 0x1d6c3c784851266 0xd2c3c387810f06))) (q (q (w 0xb4e2bd82dd03b6 0x11430f867f008d 0x24940ae80cf008f 0x103c241838285bb) (w 0x148c011434b862e 0x5940ae80cf008e 0x8e15a823b0472 0x11e2a380a3098d)) (q (w 0x1b4c01180850475 0x1ed43e187290e16 0x8e3e682b50f52 0xfa051c4fb0882) (w 0x50c255403f8a8e 0x27cc05140cf890e 0x7c3d4876905ce 0x1b418840a385a6)))))) (q (q (q (q (q (w 0xb6c4dc406d80d6 0x2704520862e85a7 0x2244252858885b7 0x18220ebc1cf03ae) (w 0x183c30f87d3007e 0x41e0948106807f 0x98a094c22f0d29 0x11b41b24263871e)) (q (w 0x1a6026806885cf 0x83a04ac46f0129 0x8bc516420f80a2 0x36006848086cb) (w 0x1a921b8c22f11f1 0x11b40e2438f8b56 0x8fe013823e838b 0x1b3a1aec35d00a5))) (q (q (w 0xc14316439382c2 0x2c4057885c872f 0x12cc120439984b6 0xe721d7c5670747) (w 0x1ac006439d8a62 0x1e3411a80a2801b 0x1494183406b803e 0x28c2c9860e8147)) (q (w 0x6d417a40a39306 0xc1e4bf874a85eb 0x181411a82f5067a 0x13a421b8596876b) (w 0x181427581a487e7 0xed61da8307034b 0x167a09dc5cd0275 0x14a42ad818f044e)))) (q (q (q (w 0x180c19e813b077a 0x21e44bf872c8277 0x260c0ab4227856a 0x13a409d822682af) (w 0x165c27582268277 0x4ee23d813b0876 0x11ec43d897f0e91 0xfec15a817287f7)) (q (w 0x8d409d83f3034a 0x23ba09dc06b076a 0x181419e84eb0062 0x19ac09d8235138a) (w 0x5ce27783388277 0x16fa19bc2b5066d 0xce613e81730876 0x17fc11a82f5066e))) (q (q (w 0xcbc2e1830685eb 0x24bc23d82f50bfe 0xd0c1cc42f58f4e 0x53c398840f068a) (w 0x53e40d884b0e26 0x17fc0a78339044d 0x4ec17a847b0d8e 0x21ec3cd414f80d6)) (q (w 0x21ec2e68798844f 0xcde43d876e865f 0xad411d82dd0471 0x1c7437982dd9306) (w 0x20c175887b0d76 0xcdc19784fb05ae 0x173416e43378b86 0x20c38a86ad0dc6))))) (q (q (q (q (w 0xb7617582d70dc2 0xcdc16e897f0e89 0xd5c23542dd8bfe 0xb7622082dd0bfe) (w 0x1b1a19bc53b08c1 0xbd423d814f05ba 0x32a0a7c06b0276 0x2022065c2350b92)) (q (w 0x25ec24f8139025e 0x4be21b803909de 0x4e62e4887b0f39 0x4e43d981990f6d) (w 0x53c4e280cb025e 0x4ec17a847b046a 0x18c43e940cb80d6 0x150c1a8876c8273))) (q (q (w 0x32e065866a8277 0x1a7a0a7c5c90f6d 0x1a220ccc6910fe2 0x7d440740cb8196) (w 0x159430085cd0f92 0x173401141f58d6a 0x1f440fa847b05d6 0x1ea43c6806b0882)) (q (w 0x9a434a40238196 0x170c43d875c80d7 0x1b843a187f10e5e 0x13bc19740cb8eb2) (w 0x1cb20fac2830b7a 0x1f940db87f10dc2 0x32e065830d03ea 0x1d340dbc28312a5)))) (q (q (q (w 0xcdc28e8793119e 0x1ecc18687b10a76 0x11aa065c0cb0ec2 0x22da0fac5ff02e6) (w 0x8b413c87e50182 0x32c34a81f5061a 0x7c363847b0bfe 0x9143a040c180d6)) (q (w 0x874191812f0b92 0x8c00f806b0182 0x8c06082ca8197 0x8c060814f0196) (w 0x4be2fb876a8197 0x20cc050847b0821 0x7c386874f025e 0x14ac1e6412f8182))) (q (q (w 0x4bc3b087b70f66 0x304386874f0196 0x19ac00f802300d6 0x17fc18682d080d7) (w 0x1e1c1a387870ec6 0x22e2011c02300d6 0x180429a818f04be 0x8e011869c80d7)) (q (w 0x1772060c0a50471 0x11c423986ed0336 0x8c065c605063a 0x1a1c30f412f8b62) (w 0xbb41af80a90c56 0xcaa0a7c40f068a 0x1fa426288550686 0xd14090866c83eb)))))))) (q (q (q (q (q (q (q (w 0x48626284c703ea 0x39e21b84ef01cd 0x131a10ec9f313f1 0x19fc1c0850302a2) (w 0x189c02283430cc2 0x176a0a8c40f008b 0x6542fc40818102 0x12ac4fc847b0582)) (q (w 0x27e2122c149019e 0xacc48982e1024e 0x40c122845d0bbe 0x5cc2e187710e6e) (w 0x160410f821b0d5e 0x1e9429d83d10b06 0x1e8c35f86f70f4e 0x1d52081c5ff0f3e))) (q (q (w 0x11ec0c3412791d6 0x1cfc19881878fee 0x9160b985c30ef6 0x11ec3f485390fb5) (w 0x89e113879b04bf 0x1f041138245024d 0x86c10e41278bfe 0x14ec2c18581043e)) (q (w 0x21f439e86df044f 0x8742c04245905e 0xb2e39e821d8a76 0x1e62122c0cf0489) (w 0x170c35d86f3044e 0x89e48580cf048a 0x1cc435484bf0595 0x524420837c8597)))) (q (q (q (w 0x86c03682cb0116 0x5cc2e18395043e 0x542036c19306b6 0x160410f83d70942) (w 0x1c743cc853b0b06 0x21ea045c46708ca 0x1aec045415184be 0x119c2ef82b300da)) (q (w 0x17fc113845d08ca 0x8743a9406d9426 0x87c10d82210d5a 0x14ec3a9408b872a) (w 0x1ab210ec91b0b02 0x27e2009c01311b2 0xb04009821912c6 0x9141ab808b057e))) (q (q (w 0x4e10e8a13019e 0x103c356821f0089 0xe4429d8a170b06 0x117423385df0566) (w 0xf6c03784a70942 0x1e62022c21d07ae 0x1140098749142e 0x4e2ff815100da)) (q (w 0x1ddc39d81870fe1 0x1162ff81730b86 0x11602288810f2d 0x1efc0228a170ea1) (w 0x40c14981270026 0x27e4159849a8027 0x21f422e84670bbe 0x160c2c0821f0436))))) (q (q (q (q (w 0x170c3b987390292 0x81c3c9826702e6 0x1ebc3d987b1066e 0x17fc00986c30df6) (w 0x146c09784410206 0x8c2ff8081006a 0x2241fb40138b62 0x27e2022c0cf13f2)) (q (w 0x114233839305c2 0x160410f821b07ae 0x1d64397814110aa 0x1b9c3b281730b86) (w 0x1fa43ae87670d62 0x1d9c1238763053e 0x4c14f87610ebe 0xd428d812f0526))) (q (q (w 0x16c401185ff0102 0x8c413e826c8027 0xd442f6877105aa 0x1163d38543090a) (w 0xd7c4fc81471045 0x23ac29285870152 0x150c022874b0442 0x1bdc3d587a7090a)) (q (w 0x8c3cf87a30d7e 0x11609780130b62 0x231a036c12f0011 0x53a037c02b0462) (w 0x12142a182eb1316 0x4c509882f0d36 0x1dda044c06d008a 0x233405580a100de)))) (q (q (q (w 0x8c3cb80e70e76 0xc0c2c3406f8b62 0x1494458408b8bda 0x152c2a4856b043e) (w 0xbb425781430116 0x1214175806f07ba 0x14944fc406f8f8a 0x17b42c388cf05ca)) (q (w 0x2a611084850152 0x15f42b58143095d 0x152c2a484bb0a4a 0x1c0436482ed0152) (w 0x58c3e2848505d6 0x1b4044806f0ea2 0x11636380450026 0xa3a036c08b095d))) (q (q (w 0x122c24487d306a6 0x14942c3821b00da 0x1b61ee888f0a46 0x275424282eb029d) (w 0x1d843af87670ed6 0x1c5c37386b10ec6 0x4e0978013008a 0x11624b82f30bf1)) (q (w 0x2e2037c3430989 0x1c3c36b87cf051e 0x86c18740898e56 0x7ec0e3408b85be) (w 0x2e615f89f88153 0xa434f89a3123d 0x16142f040cf8056 0xc2418782b3094e)))))) (q (q (q (q (q (w 0x1134156410388ba 0x17402d82fc824f 0x149c097c11707be 0xa0c0b4824d031e) (w 0x1f820a0c2c9045e 0x5040b581eb070e 0x4ba0a0c22f03e6 0x504422824b050a)) (q (w 0x4c11781f30592 0xd72097c5b10046 0x5060c7850d0a5e 0x17402d80290765) (w 0x8bc0a087e10056 0x4c09785a90283 0xc32097c5b10046 0x9a4009812f0bfe))) (q (q (w 0x39c2bc412f8026 0x9340b48371022e 0xb2411782831132 0xb12073c5b10046) (w 0xabc028804d0bd6 0x17b20a1c22f06e2 0x112c24641478a9a 0x9440b581eb0a1a)) (q (w 0x8bc073814301e6 0x8c00982c9025e 0x39e09784b50b62 0x177c437807904a1) (w 0x8bc16485ff0bba 0x16c4011801301ce 0x4e0098269025e 0x2552011c9710bd5)))) (q (q (q (w 0x10bc4314079824e 0xa4015826e81cf 0x4be2b0826e824f 0xac02e85b30361) (w 0x8a20a1c3ef0452 0xfbc01b81430b6e 0x10ac11441438026 0x4c1f78143029f)) (q (w 0xd601a80808287 0x4c07380818286 0x268c538867c8287 0xfbc2d7807d039a) (w 0x9bc46e407d81ce 0x1a2401480f50b6e 0x8a4015867d0d36 0xd41f785ab0012))) (q (q (w 0x4c0a1807d02a3 0x50e10481b280fb 0x54440289190ee1 0x150c07380810e96) (w 0x1f43d187a70f56 0xfbc0a0801307de 0x1714381407d8026 0xcdc3e54081828e)) (q (w 0x39e3e287cf0f3a 0x1dea0a0c8630025 0x1dba0a3c7790a3a 0x1de43bb877b066e) (w 0x8c403e84ac82a3 0x64414e41738026 0xab41078073007a 0x108c05f8061026e))))) (q (q (q (q (w 0x10bc21580371222 0x1534262823c806f 0x27419a8036807b 0x11cc0c7803d0dda) (w 0x10bc1f7825308e2 0x1d4a01bc0130856 0xf63e387990312 0xde01b847b0101)) (q (w 0xf43aa83370e91 0x5cc0a88037100a 0x10ac073854d047a 0xde03e80130282) (w 0xac138805d05f5 0x124c13e81410832 0xf60098037003e 0x27143bf88bf0e65))) (q (q (w 0x7343d540618392 0x9fc42c406180c2 0xf40a284f500c2 0xdc00f847b0026) (w 0xf600983ef029e 0x1dfa030c02b0361 0x1adc377871b00da 0x197c38885c90a86)) (q (w 0x2084044406d935e 0x223c29188d105d6 0xa3a039c79d0f9e 0x2344184899d05d6) (w 0x1dac0398545056a 0x1c3c39587cf0f3a 0x1bd43e287ab0dae 0x4ea036c06d0f1e)))) (q (q (q (w 0x1ce32f87110b92 0x39203ec01502bd 0x1f40b885d50126 0x238c257845d027e) (w 0x1cc3e7879d07ba 0x216453a88ef00da 0x11ec009842f050e 0xdc00f8075007a)) (q (w 0x1d0445f879c80db 0xf423d80730f9e 0x1b601b806d003e 0x1d6277828710b1) (w 0x1cc3c786f50179 0x1b4215882500ea 0xdc00f847b0026 0x11ec039406d807a))) (q (q (w 0x263c01e8037003e 0xde036803d006e 0xdec1bc83a707cd 0xfbc488845a807b) (w 0x1ce065803680db 0xac01485ab04e5 0x77c034851705f6 0xef42ee818f088a)) (q (w 0x124c01b86050a52 0x1a60098073003e 0x1a6034807311dd 0xc427589c50cd5) (w 0xc60348073006e 0x1ffc0cd810b1169 0x1d61f785df0bb6 0x14e44e286930f0d))))))) (q (q (q (q (q (q (w 0x13ac2ee81e50b46 0x63c03283e50336 0x1ee403a847108e6 0xdc03486050062) (w 0x4c039801f091e 0x2062018c03704d2 0x4bc15d403785f6 0x19f2032c0bb04fe)) (q (w 0xd82034c6a30416 0xf2c0364073805a 0x11417785a10456 0x17fc3ed80350bf2) (w 0xc4248801f0922 0x7b42dd401f8026 0x124400f8603059a 0x25d2009c0130062))) (q (q (w 0xd54406401f83d6 0x1a5a018c01309ca 0x15a434d80090542 0xc60098031008b) (w 0x19cc40085310bc1 0x23cc22b406d8b5e 0xaa429783850bc2 0x4c352806d0b5a)) (q (w 0x5c40e0807880db 0x11c4376818f08e6 0x63c4bc85af071e 0xdda036c01300da) (w 0x23fc0168027073e 0x9c1bb407588a6 0x11c414d83e7005a 0x1b42d484b300ea)))) (q (q (q (w 0xc600984e50062 0x114016839f0075 0x12cc2d4845311fe 0xb401d40798026) (w 0x11c414d83e7008a 0x4c018806d00f2 0xfbc039403180be 0x1d2018c0310077)) (q (w 0x12cc03c804509ca 0x2032036c0130b52 0x32c0184079805a 0x1aac02d89ea8063) (w 0x115423986a50546 0x1f62d78919054a 0xd417e85b504dd 0xa4352802b00b6))) (q (q (w 0x1e403e85ad00ba 0x112018c0310026 0xf9c013802d06ee 0xc4036847107d2) (w 0x114018406d8026 0x17c009806d09c6 0x2a415840318196 0x1f6352801280db)) (q (w 0xd424f85b310c5 0x4c018807900fa 0x1f6065805f00b6 0xcca040c5eb055d) (w 0x12cc01886cb00ba 0x112018c01300fa 0x4c03e803109c6 0xea41f340318196))))) (q (q (q (q (w 0x1a5c03a83e906ee 0x17c26c853908c2 0x24016802b004e 0x1e42d484b30ad2) (w 0x118434c40458026 0x1a5c00485390ace 0x1d600980310482 0xc403a84cb0fb5)) (q (w 0x116022801309c6 0x9c2cd84370331 0x124423d86c7005a 0x15a2022c031008a) (w 0x2403c853908c2 0x11403ac6cb0d2e 0xa1437240458026 0x226440869880fb))) (q (q (w 0x1a5c004802d019a 0x114271802b0d46 0xc2022c0310026 0x1160228255019e) (w 0x137404ec55f0d95 0xc400980450153 0x13642598576808b 0xb4015805d00f2)) (q (w 0x2ee10086e880f3 0x177c00582e9080d 0x1061f6846d0082 0x10421a800b05cd) (w 0x1064d680148017 0x50a05ec43514e9 0x19aa030c0610056 0xd6401e40bf81f6)))) (q (q (q (w 0x2e2ff800a8197 0x19aa072c5ff0b7d 0x1a7c3638691114e 0x1b2c030883081cf) (w 0x11b41f6840701ae 0x10fc1f6846d012e 0x110c21f80d90016 0x18604e800b05ce)) (q (w 0x26b423683a10d95 0xfb4030896700c2 0x7dc29f855680c3 0x16044f684af02ca) (w 0x25c34a81f10b12 0x2324471851d08ba 0x5b440f801d07ba 0x33c34b80090d32))) (q (q (w 0x104005847b07da 0xe94430409d80c2 0x16bc265839b0bfa 0xfb422984550032) (w 0x1b64236809d00c2 0x105a030c3af08da 0xe942f0409d8a72 0x4d441f838b0566)) (q (w 0x10404b83c90d2a 0x2c24a806107da 0xf7404e404188da 0x1a5c36580090d32) (w 0x180404d40418082 0xe2a020c041013b 0x3c0f4806300a2 0x114c50484551212)))))) (q (q (q (q (q (w 0x114c504809707da 0x2c020806107da 0x1ca005c3af08da 0x2e005849107da) (w 0x2c25a83ed0a0d 0x125407988b48083 0x14541a6845880c3 0x16bc154850f0a5e)) (q (w 0x17cc23683ed0032 0x12440be40638bde 0x3a005c00b08f6 0x23f204bc3ed12ce) (w 0x74c06bc46d0a62 0x106020800b025f 0x2e005805b012d 0xfb422a89e50791))) (q (q (w 0x2e020800a812f 0x1f8c2c181cf0c6d 0xcc1e440418a76 0x182019c3ed0802) (w 0x2c1f68033009e 0xbc452940338632 0x1a6428e84b90066 0xfb436380cf0012)) (q (w 0x1ec248847b0016 0xedc131403388da 0xaac43780f6809f 0x1a4400b80ce80c3) (w 0x23fc0e2413b8d8e 0x2c1f6846d08aa 0xe941cd41418066 0xfb4236850d08a6)))) (q (q (q (w 0x25a0a1c0330282 0x163204bc3ed09fa 0x16c0074145878e 0x182007c1430066) (w 0x11b422a845312b6 0x50c0a0832d07da 0x3e005800f0066 0x1782019c0630069)) (q (w 0x642d7850905d2 0x2640b882aa806b 0xcc09a8385006a 0x11b417384430866) (w 0xd6007800b07da 0x18601a80970015 0x1fc09d805b0419 0x18417889ff0792))) (q (q (w 0x11b401a800b07da 0x5401380ca806b 0x1244219809502e2 0x2c00783af092a) (w 0x9cc15a8194802b 0xac34886950032 0x5437f80e70cd6 0x124400780350066)) (q (w 0x14c06b80f6802b 0xcc0858a808067 0x2c1968319001e 0x542368455006a) (w 0x7ba00ac05b07da 0xd4196800f08da 0x1362005c0150016 0x116a007c55f09be))))) (q (q (q (q (w 0xe40e14015828a 0x2e04e800a806b 0x13e281804f0971 0x1f1c029c5cd0f15) (w 0x6e429f804e80c3 0x2b432a86791382 0x2944f980670c3e 0xa4c509840f0822)) (q (w 0xc1428f857f113a 0x13e464815d0a3a 0x26ac30782970951 0x1f4c0a9815900c7) (w 0xbac44680af0ae2 0x87c0434067868a 0x233c2c184630cde 0x227429d87e303ea))) (q (q (w 0x1e9c3d1851d1192 0x56c25d40878f4a 0x2bc01f85710a4a 0xb0a01fc3430162) (w 0xc1c3af409583aa 0x219406640978f02 0x2c42b8840e8133 0x96412d817f015e)) (q (w 0x1c7c35f8771036a 0x32420f89be813b 0x9415a83d913ee 0x23444f08922815b) (w 0x104415a88790476 0x1e7c04e87808193 0x139c00d867c8197 0x147c44e86970516)))) (q (q (q (w 0x2bc36588c91102 0xe5a00dc69f0822 0x105c2c183d7043e 0x6c29c851d0a3e) (w 0x33434c816d003a 0x2c4175802b005a 0x2c351847b0822 0x6e24886c70d3e)) (q (w 0x1b2c19384e10759 0x1ac007855f0d2e 0xac016800b0d46 0x3de2738376801f) (w 0x3e007801b0011 0x3c12a80cf03b1 0xac01680cd0d32 0xfc2a384c6801f))) (q (q (w 0xd0c05887d71306 0x7417580af068a 0x1b1c23d8411081e 0x1a8c0b6881f0922) (w 0xca4124401b8016 0x104405780b11306 0x24035869513e6 0x7423d869f0036)) (q (w 0x1244363816d103e 0x19f200dc00b0d46 0x32201fc695104e 0x103c1a282b5008e) (w 0x3262f98272808f 0x11c34a830d045a 0x1b1c23d85cd0d32 0x74014802b0922))))))))) (q (q (q (q (q (q (q (q (w 0x954067866b02da 0x1a2400586a30036 0xf640314047801e 0x248c05982d90c7a) (w 0x10442078085068a 0xad416988790476 0x24035869505d6 0x954067866b008e)) (q (w 0x2c351847b0036 0x207c00e84910d8e 0x3e007868902da 0x260c30781d71239) (w 0xadc184401b8f16 0x11e0b0828f0c1e 0x273c047814d1105 0x18ec021846507ee))) (q (q (w 0x72c14a40438c4a 0x187a031c2b70612 0x96403188a70086 0x18ac32480ef0036) (w 0x3b40b086250fa6 0x120c243882f1426 0x11e0768046810b 0x2ce1a183450579)) (q (w 0x285c0ae81210971 0x1c7c04388c90a3a 0x1e943d3853b0dee 0xe7c41c410b8f46) (w 0x4d603786688243 0x17f209dc9f30651 0x75c0b34141801e 0x103a0a1c8c90146)))) (q (q (q (w 0x26dc0418085015a 0x1d8c16b8775111a 0x20e39187870eee 0x11e41780470fa5) (w 0x85401c82810365 0x26642c387970ea2 0x11c1eb833b0776 0x2c40578085081e)) (q (w 0x1dd412d873b02de 0x1ddc4c182d7114e 0xe650987230f0e 0x212056c3210695) (w 0x120c16b86690006 0x104c261825c8163 0x48421e8372828b 0x220a6c875073e))) (q (q (w 0x53e34b869908c2 0x3c2fe85391212 0x19f41e980f682a3 0x227446785810632) (w 0x9c34c80090a3a 0x16c07bc5390446 0x54400785fd1212 0x1a8c044869682a3)) (q (w 0x5c39b40898016 0x2114125807f0502 0x1e9c3b888c902aa 0xb24117879f0f4a) (w 0x934061811682b3 0x1c443881a70352 0x1cd2061c22f01e6 0x22043c9876f002e))))) (q (q (q (q (w 0x264c3a540178346 0x1e9c3c8851d02b2 0x1fc00b41178f4a 0x1fc42240178502) (w 0xc9c40183f902aa 0x341b341598f36 0x8dc232830b094e 0x25641fc816302ca)) (q (w 0x1e6c3b383271006 0x3c48486a30112 0x36005815105aa 0x8c42280170495) (w 0x17427c80c3055e 0x45c164822f0872 0x54417986cb0016 0x5640078909001a))) (q (q (w 0x2424005800d022e 0x14e40a7400d801e 0x360078909001a 0x19f200bc4e70d95) (w 0x3400b86951052 0x260c04a88c88047 0x3b40b68699132a 0xb54149867d103e)) (q (w 0x3400b800b0d46 0x24011823502a2 0x3407b800f1212 0x544179800f1212) (w 0x104c37d400d81d2 0x160a00bc0250042 0x8628e8417099a 0x183c2a083ab0fa5)))) (q (q (q (w 0x147c0b080ed0042 0x2324130851d060a 0x962e6876c8047 0xb5c4ab83ab008d) (w 0x36006807a8113 0x18ac30480af0091 0x42c29d83128093 0x2562bd87a30ee2)) (q (w 0x15fc29d89f30041 0x1a7c3448695111a 0x121c02783928043 0x147c011826100aa) (w 0x58407682931192 0x5c42d80208047 0x2c00680950016 0x160414b828e8043))) (q (q (w 0x13e50a882f0b06 0x8c4f1864d0285 0x2cc40288db0302 0x1f8c40b869f142a) (w 0x1104344853b11ee 0x8d42bd8087105e 0x8400680170016 0x120c04e40218d8e)) (q (w 0x1dc429d813500ae 0x1c7c37b87a30f02 0x28c02040238d7e 0x1f4c326851d1192) (w 0x1f8c417888d0302 0x9429d8a15102e 0x60c01180170f76 0x86006800b0042)))))) (q (q (q (q (q (w 0x223439287050271 0x60416f82588047 0x1efc2f184410046 0xc02140238526) (w 0x19a44ab80ed0112 0xb5c09a88a704b2 0x223440b80230f12 0x1c943d887790f7e)) (q (w 0x843d286cd0e0a 0x1a8a001c00d0016 0x103403340218016 0x26fa011c82f0992) (w 0x8c0bf825707b2 0x20bc4f981450a02 0xb6a011c817111a 0x15c41758153011e))) (q (q (w 0x20bc2648343081a 0x2bc055862b0c6a 0x130c11987f88083 0x51428084ff0082) (w 0x8c40b888d105e 0x8e29c87fb0e4e 0xd22020c9f301e1 0xb2419283df12e2)) (q (w 0xb540208767045e 0x1fe43eb864504b6 0x110439387550fa6 0x5841cc40418526) (w 0x201402083d505aa 0x2c01184c700de 0xc7c40b888d105e 0xc3448021002e)))) (q (q (q (w 0x1a7c007805d001a 0x1c6c09d875a8047 0x2234029806b0b9a 0x843dd882f002e) (w 0xc0068023004a 0x249426740238d8e 0x178c22082931306 0x1d944f987250d9a)) (q (w 0x9600587a500d6 0x1dd445081810001 0x27cc40b80250f12 0x1f1c3df806b0eca) (w 0x1c1439287b10ef2 0xc01187a50d9a 0x71a000c00d0016 0xf7c079836d03ba))) (q (q (w 0x15d2001c2c9064a 0x174007821100be 0x1ec00680010af6 0xbbc1ea85748047) (w 0x3c02e81d90422 0x354279837a804b 0x28407f827b01a6 0x1e6c0b7826b04e6)) (q (w 0xbbc00587e9098e 0xf3c1e280030462 0x17410882ef0a72 0x943fe86890016) (w 0x8c000800f001a 0x3c01287fd00c2 0x1b1c00680010046 0x2bc51140018d32))))) (q (q (q (q (w 0x188c30f86110092 0x361d786888007 0x241433d83430159 0x260c40b816d0c52) (w 0x17f416a800d0d3e 0xa4c27d85e30882 0x4010882f002e 0x60409c4023801e)) (q (w 0x205c446816d098e 0x178c22086890d3e 0x5c1d7829309f6 0x1b1c00080230a72) (w 0xc6c3c8402381d2 0x18a012c317029a 0x1c001864901de 0xa3a001c25b015e))) (q (q (w 0xfd418b81030682 0x260c04480030642 0x1f043bb891701da 0xe41787230f0e) (w 0x1e16b82df0271 0x60426180b1081d 0x20bc0038259026a 0x6ec0754041902e)) (q (w 0x90c04987ed02e2 0x139c06f80e3012e 0x134c1aa836906d6 0x84c3ba816f09b6) (w 0x12cc00587710f02 0x10e17c812d077e 0x12645981bb08b5 0x15c424180250ff1)))) (q (q (q (w 0x6040bf80af0196 0x1e8c3ba825b10d6 0x1dc4021800506b2 0x2c35f871f0f02) (w 0xdfc08c82d503b6 0x8c17c8a4d0092 0x3c000814100ba 0x5d430b8314804b)) (q (w 0x1d1c14780850036 0x139c24180ab015e 0xd542078413121a 0x5c076882f066a) (w 0x2644c1878b02c2 0x161a00dc1190882 0x255c1878755094a 0x139c04281f702ea))) (q (q (w 0x136c19a8355081e 0x1dd412d816f015e 0x3c0ed84410036 0x1a7c259834f0966) (w 0x17401182f905aa 0x6e00080250282 0x1d1c01781790341 0xa3c3bf814d0242)) (q (w 0x1e2c40b890b1306 0x10434440438f0e 0x13ec07681610086 0x14024811905aa) (w 0xbe4526882f002e 0x400781db00ba 0x11042f1800b0046 0x8840bb81a08087))))))) (q (q (q (q (q (q (w 0x4843a2802f008e 0x242c4c1876f029a 0x1ddc3bd876d102e 0x2c00b80430e32) (w 0x12408c82d503b6 0x402e82f9149a 0xd64011800f000a 0x6e0a080250036)) (q (w 0x1e8c26283450269 0x1c7c37b87810ee2 0x2c2b385390d7e 0x1bc0038904804b) (w 0x223438d8787102e 0xe0c2928996800f 0x20a017c82f009e 0xa01cc7c10072))) (q (q (w 0xe402b817b005e 0x3b402087c11306 0x223416b877502c2 0x110434f882f000e) (w 0x1429c84fb0bc6 0x159c0118025002e 0x400781db0036 0x14640f086668007)) (q (w 0x1a5a003c8670b52 0x1a8c01381211216 0xbdc1ac8689000e 0x76c00585fd0012) (w 0x1e00783af000a 0x242c43381210d2d 0xa435980270012 0xd6402d800f0016)))) (q (q (q (w 0x840118005001a 0x3c0ed8003075e 0xa3c1d840058002 0x205c4c188d113e6) (w 0xc3433586890d2a 0xb5400485f1142a 0x8400b882f000a 0x14e400783af03b6)) (q (w 0x40118003000e 0xfd2000c05f0d8e 0x3c03940038182 0x1352000c00107de) (w 0xfbc09b8133002a 0x1db44498732800b 0x229c3d840078f06 0x1d12006c9610b9a))) (q (q (w 0x221c3ac81b7119e 0x343bd81470e62 0xb5429c8909000e 0xbdc4218355131a) (w 0x1f6c2b38223000a 0x3c2ff85f90026 0x2c0008045066a 0x135c2d48866800b)) (q (w 0x9c0a784e30242 0x14e448480450056 0x4c00787db0ace 0x16c002800b0002) (w 0xa4015803e8003 0x47408d825a800b 0x120c1a0840e800f 0x195c32d860d00b2))))) (q (q (q (q (w 0x424f400b830a 0xfac114400d893a 0x1344477400f884e 0x5e21d81aa802b) (w 0x5e00b8285113d 0x1db200dc97d0e81 0x1eb44c287830fe2 0x5c03e82690036)) (q (w 0x4540868080802f 0xc7416485dd0336 0x5c00dc22f0c0a 0x171c10b83f4802f) (w 0x1ef42e487848043 0x1e843d540218042 0x10ac00d82690042 0x1c1a00bc0170356))) (q (q (w 0x5a010c45d0c0a 0x5e44f802104f2 0x222c04580b90621 0x8e431800c8043) (w 0x41423481d10d09 0x2354187830b13ce 0x8c21486910292 0x5b440f847b07e2)) (q (w 0x434d82e30882 0x2702011c69f001a 0x24405285531116 0x12ec23188eb030a) (w 0x1a3c31986650972 0x1a541ec861f0c1e 0x2429483e30a1a 0xbac0b6881f003a)))) (q (q (q (w 0x260c17185ed12ae 0x11ec2e2869914b2 0x17b407a80010d36 0x11ec01186a30256) (w 0x434d869f05c6 0x49c11880368047 0x1a5c49586c6804b 0xfcc101868903fe)) (q (w 0x9400080a90c06 0x314101402584fe 0x1a8a017c00101d2 0x21f4009820308be) (w 0x117418e40378d46 0x16ac13982fb10fa 0xb401b84dd101a 0xa401588110d2a))) (q (q (w 0x1a8c01780250d22 0x26c53d40258c0a 0x9434d802f8c0a 0x3a43ef8698806f) (w 0x3401b88570002 0x166a012c025001e 0xa6436340378856 0xfe4d486a28073)) (q (w 0x4c01880171069 0x19f401f82030002 0x4c0188014802f 0x5653d802d0002) (w 0x102c0d2843b0b75 0x5434d803906b6 0x1a5200ac605002e 0x1b8433588d90036)))))) (q (q (q (q (q (w 0x1a8c19380250d3e 0x137434484eb0cfa 0x228c33e4015802a 0xcfc4498691017a) (w 0x180c00786890d8e 0x54012869f0152 0x1a6c0178014802f 0x9c01b4015802e)) (q (w 0x5434b84e9005a 0x1a5c274859a802f 0x6e0168027002a 0x1a6c000882b0405) (w 0x6c21b8691016e 0x1a7c36380150d2e 0x1f640c5401b804a 0x9600d80150d2e))) (q (q (w 0x21cc20181090065 0xfb423688ff07da 0xde419680250406 0x13a4006801b0862) (w 0xb401380150d2e 0x540078016802b 0x8a41f78196802b 0x6e46a8690802f)) (q (w 0x1a8c22f847b11d2 0x8a41f78203001e 0x9601680290842 0xc3c0878a2f0cd5) (w 0x4fc0388107110a 0x44c08885de805f 0xbc06f4033813e 0x9434a82890066)))) (q (q (q (w 0x16b4013867d0442 0x2411483ef001e 0x9612a8029002a 0x29d41418a790d21) (w 0x3c351845f004a 0x17fc11483ef0406 0x39400b4025802e 0x204403281be805f)) (q (w 0x9434f8599019e 0x8a42d68017005e 0x240a00bc0290056 0x24012c01306c6) (w 0x1a5c00786a3002a 0x5c21786910856 0x10ac00a8074805f 0x117c2584033802e))) (q (q (w 0x52401980130406 0x1a4400786a30b72 0x10ac34b83dd085e 0xde00b80150012) (w 0x5400480330049 0x10ac34b800f0d46 0x9600b842f0d22 0x1a6411780cd0255)) (q (w 0x139403488810176 0x1a5c01b8025005e 0x1a8c00b842b085e 0x24016802b001e) (w 0xc4095400f802a 0xfc438482030002 0x241ee800f0d8e 0x641f04017802a))))) (q (q (q (q (w 0x1a8c2e285690b8e 0x3340c64017802e 0x96016802b0002 0x5e01280170d35) (w 0x3c363800108f1 0x1a6a017c0170d12 0x5c344802f040a 0x3c36380150012)) (q (w 0x1a7c4088694802f 0x19ac0978012805f 0x17142e482030d32 0x1a6c00684c10b8e) (w 0x138c03c4013801e 0xc400986888063 0x4e00a80170d2e 0x24f2017c87d005d))) (q (q (w 0x9c11f83750a5e 0xacc4ca4031805a 0x541e180088067 0x11dc0198264806f) (w 0xb54018803707d2 0x17fc3ed85f90aea 0x3c00680150012 0x13bc33e84c10026)) (q (w 0xba018c0170d2e 0x11f4014802b0fe2 0x10dc348800f0d8e 0x1a5c21886a308be) (w 0x4c0008203002e 0xf2017c031001f 0xb4013802f001e 0x3e00b8697002a)))) (q (q (q (w 0x4c00780250d11 0xac06680e0801f 0x56270804a8027 0x1b1a00bc5c50d31) (w 0xec10140258076 0x11ec242847f0d8e 0x1a7c4d18272805f 0x4ac2f682d505c6)) (q (w 0xc62f180290056 0x3442574033805e 0x9ec3488149061e 0x150c0048529024e) (w 0x268c4b486890022 0x14e4016802b0d3e 0x3c2f1802f0256 0x171c10180330bce))) (q (q (w 0x92008c5c50d32 0x1a242618023081e 0xac07a8009002a 0x171c101802f005a) (w 0x96412a85c50d32 0x4601985e70022 0x3e402682c7129d 0x5634a812900da)) (q (w 0x9ec011c01910a1 0x3ec15a827104e6 0x9616a80290056 0x24a423e80b3115d) (w 0x1a640668689001a 0x9433580cf0b96 0xb40b6881f0056 0x4101840b05aa)))))))) (q (q (q (q (q (w 0x1432012c0110d36 0xf7c05380f9021a 0x2fa00ac695002a 0x64c0128015000a) (w 0xb54008869b0002 0x9ec15a8022804b 0x2fc138800504e6 0x64c014802b0cd6)) (q (w 0x74001402385aa 0x5422f83f702da 0x4101802305aa 0x22017c0110d36) (w 0x12c423d802107aa 0xbc18082ff0956 0x207c00e89f308be 0xb5400080150406))) (q (q (w 0x4434d8023019e 0x117436c8008802b 0x11ec0a488d510a6 0x204c03986910d2e) (w 0x5435186dd105a 0x1b1c01680290046 0x56008869b004a 0x4a418788c30169)) (q (w 0x5415f81d10d2a 0xee440a40218566 0x6040bf8023939e 0x48c03b80cd0d12) (w 0x172c12c825b0d32 0x7401581010042 0x54016816d103e 0x410183f700fe)))) (q (q (q (w 0x8a010c0110d36 0x5fc140869507b2 0x334348868901ba 0x7dc34c8077018e) (w 0xac2e5825904b6 0x9c40f801d0052 0x4fc03f802d02da 0x410183f701fa)) (q (w 0xc2c08f80110d36 0x31401080150612 0x4434d80010406 0x9ec37e80dc8043) (w 0x21e41fb869100fe 0x33c3358005056a 0x9c01480210d3e 0x4434d80150326))) (q (q (w 0xf640bf8a5c8043 0x1fac1fa808d04b2 0x1a64066868907ee 0x207c00e802b0b96) (w 0x80c00a802d02da 0x8e008869b0002 0x1fc16488c30035 0x4a434a802107ee)) (q (w 0x4534401b8046 0x6c33580110d36 0xad400183f68037 0x1a7c067866b000a) (w 0x64c0b6801d0036 0x80c22f80110d36 0xe008869b0002 0x410186d90189))))) (q (q (q (q (w 0x1a42002c0110d36 0x24ac48986c7080a 0x8ec344869700fe 0x6bc27084ed12a2) (w 0x14112847503ca 0x7f434a82b30d7a 0x9c01586010f2a 0x1a6c00a80010406)) (q (w 0x1600186a30022 0x894101839d01c1 0x11d41c4847701f2 0x1a6c00080030d46) (w 0x410180c50022 0x1a5a00dc0110d36 0x1b744ff8073109a 0x524415831901ce))) (q (q (w 0x1a4434f84b906ca 0x93c13a851b014e 0x5a416782ab01f2 0x41018051009a) (w 0x1a6c00186a30032 0x6c00280090022 0x118c15c81e28043 0x52413082590616)) (q (w 0x93c13a86910d3e 0x1be41c681550cd6 0x257443785371192 0x178428d80a70d32) (w 0x40c9816d103e 0xc3518019002a 0x6c00480110d36 0x8600286950042)))) (q (q (q (w 0x1a5401082c90189 0x4434d80010406 0x1b1c057800a8043 0x96412d80070982) (w 0x37c34f84f10852 0x74014827b006a 0x64c0b68027103e 0x3c00186a3002a)) (q (w 0x86c0ae819f027e 0x8e40d781ad00fe 0x7e411d83090616 0x9c01582b30d7a) (w 0x8d40028009002a 0x79c0a540078042 0x20b4064828c8047 0x1b1c36e881300e6))) (q (q (w 0x3c01680290056 0xc35180110d36 0x20ac067866a804b 0x1a6c0008203110e) (w 0x2a017c0150022 0x223405784630166 0x9ec34f825912c6 0x2404494802f0d22)) (q (w 0x8c0d6802508fa 0x177c2f0851b003e 0x6c0108235000e 0xac00c80050012) (w 0x5b4013881f003a 0x1a6c00082030326 0xc35180150022 0x7))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,113261375987870),(4,1966192),(6,122609909481630),(7,136903023509662),(9,140203236311131),(11,1917055),(19,137),(20,151),(21,167),(22,199),(24,8523726942),(25,1040494),(45,159),(46,175),(47,207),(57,14899929298),(83,15906726069),(103,17114292278),(107,1058466323251028141),(112,1917019),(146,69825901289551),(152,69825901289545),(158,7047489502705573830697),(171,4482954773997617480197076750041092),(181,11544101029),(182,17),(196,62129789542441),(222,8486331036855090610326),(257,1785946),(276,14497276114),(339,589330793994158900944882360507),(439,66498447197157976790220948),(465,15973834983),(480,69825901027369),(497,8707921671313719779515),(499,131955422773452),(646,129757137559733),(757,11476992165),(821,1523770),(825,8670969634171383144620),(830,1376296),(836,1884262),(840,1245208),(842,1474612),(843,1638472),(844,1917034),(845,2080894),(847,1490998),(849,1736788),(851,8670969634170108092603),(867,1753174),(874,614082641722238621718240624804),(880,56628808704041),(886,13691756731),(1039,5),(1058,102816485245076),(1117,140203907711164),(1162,12684083225),(1233,12550823990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1047691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x145434b85390311 0x14741f3869906ee 0xe2445d800909e6 0x12ec02882cf0632) (w 0x5542f5816b097a 0x4260802d004e 0x16001867d001e 0x8b4139813d0379)) (q (w 0xc33e80290056 0x11741fb86a2800f 0x211428686d500fe 0x1b8433582c9045e) (w 0x3c001867d0d3e 0x2448a88ba8017 0xac13982d5000e 0xa40de82770d22))) (q (q (w 0x14005822d0006 0x29c07040058982 0x160008203000a 0x5e412c82ff0339) (w 0x8e42e7866b019e 0x19f4002869502c6 0x1600082030006 0x19f400283c10d35)) (q (w 0x3433940078006 0x171434c83ed01ae 0x172433585c70406 0x1782005c0050d36) (w 0x9cc29486a702ae 0x12142f685430012 0x207c014802b001a 0x171434c869f02da)))) (q (q (q (w 0x19ac4d185c70406 0x1a6c09280070b92 0x102c00586a3000a 0x2e002869b0262) (w 0x36c06c81c106dd 0x113c14886ed055e 0xf8c153850d070a 0x14e42a180090a52)) (q (w 0x1cc114847b0bda 0x1b1c1f78273037a 0x80c33589a30016 0x171434c85c70b92) (w 0x1a6c26080290056 0x1a7c0078003000a 0x179c34d4003800e 0x1a6a003c003000a))) (q (q (w 0x17a400380050062 0xe002869b0006 0x5c00183a30d11 0x1429c8032800b) (w 0xc0098688800b 0x1a6c0008203005a 0x16c02f805d000a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h73 h81 h97 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s1047691 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1130 7),(R Z2164 u122 122),(R u126 Z3292 126)⟩,⟨Z424,Z1415,(R u48 Z2386 48),Z3690⟩,⟨(R u6 Z650 6),(R u32 Z1590 32),(R u61 Z2715 61),Z3967⟩,⟨Z916,(R Z1874 u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1181 32),(R Z2221 u123 123),Z3373⟩,⟨Z474,Z1462,(R u48 Z2437 48),Z3897⟩,⟨(R u7 Z697 7),(R u50 Z1701 50),(R u50 Z2760 50),Z3995⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u70 Z1938 70),Z2908,Z4114⟩⟩,⟨⟨(R u6 Z262 6),Z1296,Z2276,Z3427⟩,⟨(R Z522 u73 73),(R u32 Z1493 32),Z2594,Z3918⟩,⟨(R u32 Z745 32),Z1757,Z2810,Z4031⟩,⟨Z1039,(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123),Z4154⟩⟩,⟨⟨(R u71 Z311 71),Z1349,(R u48 Z2331 48),Z3524⟩,⟨Z577,(R u32 Z1540 32),Z2680,Z3944⟩,⟨(R u50 Z858 50),(R (R Z1821 u44 44) u164 164),Z2838,Z4053⟩,⟨(R u70 Z1093 70),Z2043,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R u71 Z1146 71),(R Z2169 u122 122),Z3317⟩,⟨Z434,(R Z1422 u96 96),(R u48 Z2390 48),Z3756⟩,⟨(R u70 Z664 70),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2732,Z3972⟩,⟨Z931,(R (R Z1900 u69 69) u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1210 u96 96),Z2253,Z3380⟩,⟨Z481,(R Z1476 u125 125),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3903⟩,⟨(R u71 Z714 71),(R u50 Z1710 50),(R u126 Z2781 126),Z4009⟩,⟨Z993,(R u70 Z1946 70),(R u121 Z2942 121),Z4120⟩⟩,⟨⟨(R u70 Z275 70),Z1316,Z2307,Z3446⟩,⟨Z532,(R u126 Z1514 126),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3927⟩,⟨(R u48 (R u32 Z758 32) 48),Z1769,Z2814,Z4036⟩,⟨Z1057,(R u71 Z1999 71),(R u61 (R u57 Z3118 57) 61),Z4159⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1365,(R Z2354 u62 62),Z3602⟩,⟨Z581,Z1547,Z2690,Z3948⟩,⟨Z882,Z1833,Z2844,Z4060⟩,⟨(R u70 Z1100 70),(R Z2062 u112 112),(R u61 Z3227 61),(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1153 71),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3321⟩,⟨Z443,(R Z1427 u96 96),Z2420,Z3823⟩,⟨(R u70 Z676 70),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R Z2747 u125 125),Z3978⟩,⟨(R Z950 u81 81),(R u6 Z1915 6),Z2891,Z4102⟩⟩,⟨⟨Z161,(R u121 Z1255 121),Z2263,Z3386⟩,⟨Z493,(R Z1480 u125 125),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3907⟩,⟨(R u71 Z723 71),(R (R Z1743 u97 97) u114 114),(R u126 Z2788 126),Z4017⟩,⟨Z1001,Z1952,Z3052,Z4127⟩⟩,⟨⟨(R u70 Z279 70),(R Z1320 u122 122),Z2320,Z3495⟩,⟨Z560,(R u126 Z1526 126),(R Z2641 u123 123),Z3932⟩,⟨(R u1 Z804 1),Z1780,Z2819,Z4042⟩,⟨(R u6 Z1071 6),(R u71 Z2004 71),(R (R u61 Z3129 61) u62 62),Z4166⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1373 u123 123),(R u126 Z2363 126),Z3642⟩,⟨(R Z604 u5 5),Z1575,(R Z2694 u114 114),Z3952⟩,⟨Z900,Z1842,Z2849,Z4066⟩,⟨Z1110,Z2117,Z3246,Z1110⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1170,Z2203,Z3353⟩,⟨Z466,Z1456,Z2425,Z3867⟩,⟨Z686,Z1693,(R Z2752 u125 125),Z3985⟩,⟨Z957,(R u6 Z1923 6),Z2899,Z4108⟩⟩,⟨⟨Z187,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R Z2270 u112 112),Z3415⟩,⟨Z507,(R u32 Z1484 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3912⟩,⟨(R u71 Z730 71),Z1749,Z2806,Z4022⟩,⟨(R Z1025 u5 5),(R u7 Z1976 7),Z3098,Z4135⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),(R Z2327 u125 125),Z3501⟩,⟨Z569,(R u32 Z1536 32),(R Z2645 u123 123),Z3938⟩,⟨Z850,(R Z1798 u97 97),Z2833,Z4048⟩,⟨(R u6 Z1077 6),(R u48 Z2022 48),(R u126 Z3204 126),(R u6 Z1077 6)⟩⟩,⟨⟨(R u1 Z373 1),Z1405,(R Z2377 u112 112),Z3661⟩,⟨(R (R Z628 u69 69) u73 73),(R Z1581 u96 96),(R Z2699 u114 114),Z3958⟩,⟨Z907,Z1849,Z2857,Z4072⟩,⟨(R u7 Z1120 7),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u125 125),(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1139 71),(R Z2166 u122 122),Z3295⟩,⟨Z428,Z1416,(R u48 Z2387 48),Z3696⟩,⟨(R u6 Z651 6),(R u32 Z1595 32),(R (R Z2723 u49 49) u181 181),Z3968⟩,⟨Z919,(R Z1876 u5 5),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1186,(R Z2222 u123 123),Z3375⟩,⟨Z477,Z1465,(R u48 Z2439 48),Z3898⟩,⟨(R u7 Z704 7),Z1704,(R u50 Z2765 50),Z4003⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u70 Z1940 70),Z2909,Z4117⟩⟩,⟨⟨(R u6 Z263 6),Z1298,(R (R Z2298 u41 41) u173 173),Z3441⟩,⟨(R Z526 u73 73),(R Z1506 u62 62),Z2613,Z3919⟩,⟨(R u48 (R u32 Z749 32) 48),Z1760,Z2811,Z4032⟩,⟨Z1045,(R u71 Z1993 71),(R Z3103 u123 123),Z4155⟩⟩,⟨⟨(R u71 Z312 71),Z1350,(R u48 Z2333 48),Z3545⟩,⟨Z578,(R u32 Z1541 32),Z2681,Z3945⟩,⟨(R u50 Z860 50),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2840,Z4057⟩,⟨(R u70 Z1095 70),Z2049,Z3211,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1148 71),Z2170,Z3318⟩,⟨Z437,(R Z1423 u96 96),(R u48 Z2392 48),Z3810⟩,⟨(R u70 Z667 70),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2736,Z3973⟩,⟨Z933,(R (R Z1901 u69 69) u97 97),Z2886,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1213 u96 96),Z2257,Z3382⟩,⟨Z484,(R Z1477 u125 125),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3904⟩,⟨(R u71 Z717 71),Z1715,Z2782,Z4013⟩,⟨Z995,(R u70 Z1947 70),(R u121 Z2943 121),Z4122⟩⟩,⟨⟨(R u70 Z276 70),(R Z1317 u122 122),Z2309,Z3488⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u126 Z1516 126),Z2621,Z3928⟩,⟨(R (R Z789 u96 96) u112 112),Z1772,Z2815,Z4037⟩,⟨(R u6 Z1060 6),(R u71 Z2000 71),(R u61 (R u57 Z3122 57) 61),Z4161⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1370 u123 123),Z2360,Z3613⟩,⟨Z583,Z1571,Z2691,Z3949⟩,⟨(R (R Z894 u81 81) u114 114),Z1835,Z2845,Z4062⟩,⟨(R u70 Z1102 70),(R u121 Z2093 121),Z3231,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1156 71),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3323⟩,⟨Z459,Z1428,Z2421,Z3824⟩,⟨(R u70 Z677 70),(R u1 Z1644 1),(R Z2748 u125 125),Z3979⟩,⟨Z951,(R u6 Z1918 6),Z2894,Z4103⟩⟩,⟨⟨Z162,(R (R Z1263 u73 73) u81 81),Z2264,Z3388⟩,⟨Z495,Z1481,(R u121 Z2525 121),Z3908⟩,⟨(R u71 Z726 71),(R (R Z1744 u97 97) u114 114),(R u126 Z2793 126),Z4018⟩,⟨Z1002,Z1958,Z3095,Z4128⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1321 u122 122),(R Z2323 u125 125),Z3496⟩,⟨Z561,(R Z1528 u96 96),(R Z2642 u123 123),Z3933⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1789,Z2823,Z4043⟩,⟨(R u6 Z1073 6),Z2011,(R u126 Z3198 126),(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1374 u123 123),(R u126 Z2365 126),Z3645⟩,⟨Z616,Z1576,(R Z2695 u114 114),Z3955⟩,⟨Z902,Z1846,Z2850,Z4067⟩,⟨(R u7 Z1113 7),Z2135,Z3247,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1172 32),(R Z2217 u123 123),Z3355⟩,⟨(R Z468 u73 73),Z1457,Z2427,Z3868⟩,⟨(R u7 Z691 7),(R u50 Z1696 50),Z2753,Z3987⟩,⟨Z963,(R u6 Z1924 6),Z2900,Z4109⟩⟩,⟨⟨Z188,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R Z2271 u112 112),Z3417⟩,⟨Z510,Z1486,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3915⟩,⟨(R u71 Z732 71),Z1751,Z2807,Z4026⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),(R (R Z3099 u122 122) u123 123),Z4137⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),(R Z2328 u125 125),Z3505⟩,⟨Z572,(R u32 Z1537 32),(R Z2646 u123 123),Z3941⟩,⟨(R u50 Z852 50),Z1799,Z2834,Z4049⟩,⟨(R u70 Z1086 70),(R u48 Z2025 48),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1409,Z2382,Z3663⟩,⟨Z633,(R Z1584 u96 96),Z2700,Z3959⟩,⟨Z909,Z1850,Z2859,Z4073⟩,⟨(R u7 Z1122 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3261 u125 125),(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1142 71),(R Z2167 u122 122),(R u126 Z3301 126)⟩,⟨Z431,Z1417,(R u48 Z2388 48),Z3746⟩,⟨(R u6 Z653 6),(R u32 Z1601 32),Z2729,Z3969⟩,⟨Z921,Z1886,(R (R Z2883 u64 64) u184 184),Z4081⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1196,Z2251,Z3376⟩,⟨Z478,Z1466,(R u48 Z2444 48),Z3901⟩,⟨(R u7 Z706 7),(R u50 Z1705 50),(R u50 Z2766 50),Z4005⟩,⟨Z986,(R u70 Z1941 70),Z2910,Z4118⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1301,Z2304,Z3443⟩,⟨Z527,Z1512,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3920⟩,⟨(R u48 Z752 48),Z1763,Z2812,Z4033⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z1994 71),(R u61 (R u57 Z3116 57) 61),Z4157⟩⟩,⟨⟨(R u71 Z313 71),Z1353,(R u48 Z2340 48),Z3546⟩,⟨Z579,(R u32 Z1543 32),Z2682,Z3946⟩,⟨(R u50 Z863 50),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2841,Z4058⟩,⟨(R u70 Z1097 70),(R Z2059 u112 112),(R u61 Z3225 61),(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1150 71),Z2188,Z3319⟩,⟨Z440,(R Z1424 u96 96),Z2401,Z3816⟩,⟨(R u70 Z668 70),(R (R (R u32 Z1611 32) u64 64) u160 160),Z2742,Z3974⟩,⟨Z942,Z1905,Z2888,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1246 121),Z2258,Z3384⟩,⟨Z487,(R Z1478 u125 125),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3905⟩,⟨(R u71 Z720 71),Z1730,Z2783,Z4015⟩,⟨Z998,(R u70 Z1949 70),(R u121 Z2944 121),Z4123⟩⟩,⟨⟨(R u70 Z277 70),(R Z1318 u122 122),Z2311,Z3489⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u126 Z1517 126),Z2623,Z3929⟩,⟨(R u1 Z795 1),Z1777,Z2817,Z4038⟩,⟨(R u6 Z1063 6),(R u71 Z2002 71),(R u61 (R u57 Z3123 57) 61),Z4162⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1371 u123 123),(R u126 Z2361 126),Z3632⟩,⟨(R Z601 u5 5),Z1572,Z2692,Z3950⟩,⟨(R (R Z896 u81 81) u114 114),Z1839,Z2846,Z4063⟩,⟨(R u70 Z1103 70),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1163,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨Z460,(R (R Z1449 u25 25) u157 157),Z2422,Z3854⟩,⟨(R u70 Z679 70),(R u1 Z1647 1),(R Z2750 u125 125),Z3981⟩,⟨Z952,(R u6 Z1920 6),Z2896,Z4104⟩⟩,⟨⟨Z163,Z1269,Z2265,Z3412⟩,⟨Z496,(R u32 Z1482 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3910⟩,⟨(R u71 Z727 71),Z1746,(R u126 Z2794 126),Z4020⟩,⟨Z1003,(R u7 Z1965 7),Z3096,Z4129⟩⟩,⟨⟨(R u7 Z295 7),Z1322,(R Z2325 u125 125),Z3498⟩,⟨Z563,Z1534,Z2643,Z3934⟩,⟨Z845,(R Z1794 u97 97),Z2824,Z4044⟩,⟨(R u6 Z1074 6),(R u48 Z2016 48),(R u126 Z3199 126),(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1403,(R u126 Z2372 126),Z3647⟩,⟨Z622,Z1578,(R Z2696 u114 114),Z3956⟩,⟨Z903,Z1847,Z2855,Z4068⟩,⟨(R u7 Z1116 7),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125),(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1174 32),(R Z2219 u123 123),Z3359⟩,⟨(R Z469 u73 73),Z1459,(R Z2430 u112 112),Z3870⟩,⟨(R u7 Z694 7),Z1698,(R u50 Z2754 50),Z3991⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u6 Z1925 6),Z2902,Z4112⟩⟩,⟨⟨Z189,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R Z2272 u112 112),Z3424⟩,⟨Z519,Z1487,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3916⟩,⟨Z735,Z1752,Z2808,Z4027⟩,⟨(R Z1028 u5 5),(R u7 Z1978 7),(R (R Z3100 u122 122) u123 123),Z4139⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),Z2329,Z3517⟩,⟨Z574,(R u32 Z1538 32),Z2678,Z3942⟩,⟨(R u50 Z854 50),Z1812,Z2836,Z4051⟩,⟨(R u70 Z1089 70),(R u48 Z2028 48),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u70 Z1089 70)⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1410,(R u48 Z2383 48),Z3668⟩,⟨(R u6 Z644 6),(R Z1585 u96 96),Z2703,Z3960⟩,⟨Z911,Z1851,Z2862,Z4076⟩,⟨(R u7 Z1127 7),Z2156,(R (R Z3263 u123 123) u125 125),(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1144 71),(R Z2168 u122 122),(R (R Z3315 u96 96) u112 112)⟩,⟨Z433,Z1421,(R u48 Z2389 48),Z3749⟩,⟨(R u70 Z661 70),(R (R u32 (R Z1608 u28 28) 32) u160 160),Z2730,Z3970⟩,⟨Z929,Z1892,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1202,Z2252,Z3378⟩,⟨Z480,Z1468,(R u48 Z2450 48),Z3902⟩,⟨(R Z709 u143 143),(R u50 Z1707 50),(R Z2777 u62 62),Z4007⟩,⟨Z992,(R u70 Z1944 70),Z2911,Z4119⟩⟩,⟨⟨(R u70 Z274 70),Z1307,Z2306,Z3445⟩,⟨Z528,Z1513,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3922⟩,⟨(R u48 (R u32 Z755 32) 48),Z1768,Z2813,Z4034⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1997 71),(R u61 (R u57 Z3117 57) 61),Z4158⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1360,(R u48 Z2342 48),Z3547⟩,⟨Z580,(R u32 Z1544 32),Z2683,Z3947⟩,⟨Z866,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2843,Z4059⟩,⟨(R u70 Z1099 70),(R Z2061 u112 112),(R u61 Z3226 61),(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1152 71),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3320⟩,⟨Z442,(R Z1426 u96 96),Z2419,Z3817⟩,⟨(R u70 Z673 70),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2745,Z3977⟩,⟨(R Z947 u81 81),(R u6 Z1912 6),Z2890,Z4089⟩⟩,⟨⟨Z141,(R u121 Z1249 121),Z2259,Z3385⟩,⟨Z490,(R Z1479 u125 125),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3906⟩,⟨(R u71 Z721 71),(R (R Z1742 u97 97) u114 114),(R u126 Z2787 126),Z4016⟩,⟨Z1000,(R u70 Z1950 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4126⟩⟩,⟨⟨(R u70 Z278 70),(R Z1319 u122 122),Z2317,Z3491⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u126 Z1525 126),Z2627,Z3930⟩,⟨(R u1 Z798 1),Z1778,Z2818,Z4039⟩,⟨(R u6 Z1069 6),(R u71 Z2003 71),(R u61 (R u57 Z3124 57) 61),Z4164⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1372 u123 123),Z2362,Z3641⟩,⟨(R Z602 u5 5),Z1573,Z2693,Z3951⟩,⟨Z898,Z1841,Z2847,Z4065⟩,⟨Z1105,(R u121 Z2102 121),Z3245,Z1105⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1168 32),Z2201,Z3352⟩,⟨Z463,Z1455,Z2424,Z3866⟩,⟨Z682,(R (R (R Z1661 u41 41) u49 49) u161 161),(R Z2751 u125 125),Z3983⟩,⟨Z954,(R u6 Z1921 6),Z2897,Z4107⟩⟩,⟨⟨Z164,Z1286,Z2269,Z3413⟩,⟨Z506,(R u32 Z1483 32),(R u50 Z2560 50),Z3911⟩,⟨(R u71 Z729 71),Z1748,(R Z2802 u114 114),Z4021⟩,⟨Z1004,(R u7 Z1971 7),Z3097,Z4131⟩⟩,⟨⟨(R u7 Z297 7),Z1339,(R Z2326 u125 125),Z3500⟩,⟨Z568,(R u32 Z1535 32),(R Z2644 u123 123),Z3937⟩,⟨(R u50 Z849 50),(R Z1795 u97 97),Z2830,Z4047⟩,⟨(R u6 Z1076 6),(R u48 Z2019 48),(R u126 Z3200 126),(R u6 Z1076 6)⟩⟩,⟨⟨(R u1 Z370 1),Z1404,(R u126 Z2374 126),Z3651⟩,⟨(R (R Z627 u69 69) u73 73),Z1579,(R Z2697 u114 114),Z3957⟩,⟨Z905,Z1848,Z2856,Z4071⟩,⟨(R u7 Z1118 7),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125),(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1178 32),(R Z2220 u123 123),Z3372⟩,⟨(R Z472 u73 73),Z1460,(R Z2433 u112 112),Z3871⟩,⟨(R u7 Z695 7),(R u50 Z1699 50),(R u50 Z2759 50),Z3993⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u70 Z1935 70),Z2907,Z4113⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1295 u28 28) u58 58) u154 154),(R Z2274 u112 112),Z3425⟩,⟨(R Z521 u73 73),(R u32 Z1492 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3917⟩,⟨Z739,Z1754,Z2809,Z4028⟩,⟨Z1034,(R u71 Z1988 71),(R (R Z3101 u122 122) u123 123),Z4153⟩⟩,⟨⟨(R u71 Z310 71),(R (R (R Z1347 u28 28) u59 59) u155 155),(R u48 Z2330 48),Z3519⟩,⟨Z575,(R u32 Z1539 32),Z2679,Z3943⟩,⟨Z856,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2837,Z4052⟩,⟨(R u70 Z1091 70),Z2034,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u70 Z1091 70)⟩⟩,⟨⟨Z421,Z1411,(R u48 Z2385 48),Z3670⟩,⟨(R u6 Z648 6),(R u32 Z1589 32),(R u61 Z2714 61),Z3962⟩,⟨Z913,Z1852,Z2875,Z4078⟩,⟨(R u7 Z1129 7),Z2161,(R u126 Z3291 126),(R u7 Z1129 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
