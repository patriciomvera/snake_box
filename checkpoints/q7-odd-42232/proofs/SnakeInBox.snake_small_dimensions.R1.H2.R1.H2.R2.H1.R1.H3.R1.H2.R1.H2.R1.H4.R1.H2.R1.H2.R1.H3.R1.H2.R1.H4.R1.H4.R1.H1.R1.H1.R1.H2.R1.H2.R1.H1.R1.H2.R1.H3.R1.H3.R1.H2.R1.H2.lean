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
private def s2107574 : Store4 := (node (node (node (node (node (lf 548899) (lf 7449600047) (lf 990910679573102740) (lf 3162371)) (node (lf 46731190542357) (lf 833265998702641304) (lf 8523604059) (lf 3309933)) (node (lf 12684861595) (lf 4765294659) (lf 136905372803241) (lf 92369177608216)) (node (lf 127005875314855) (lf 128656686547147) (lf 9372026984762365821102) (lf 139652204838996))) (node (node (lf 109961364504713) (lf 132503030849705) (lf 136903762043093) (lf 3293453)) (node (lf 1237015) (lf 855786745484361882) (lf 140202699579599) (lf 12482723845)) (node (lf 10671579287) (lf 56629748359235) (lf 131407411962059) (lf 116559507521576)) (node (lf 128104447402149) (lf 15906480325) (lf 1859795) (lf 16108044394))) (node (node (lf 385041) (lf 32988905898004) (lf 122610379350219) (lf 3277083)) (node (lf 118209782210711) (lf 851282596235411612) (lf 15772475619) (lf 14362001415)) (node (lf 88521156264080) (lf 126458200178887) (lf 15906726093) (lf 136351522422836)) (node (lf 25841543503907) (lf 16040714443) (lf 1040443) (lf 25841543503907))) (node (node (lf 1187977) (lf 105015642742935) (lf 51133398294605) (lf 3162439)) (node (lf 1270064574955225115) (lf 140200551866543) (lf 131407277777095) (lf 13422960712)) (node (lf 12081004709) (lf 128106595147913) (lf 140203907735787) (lf 128655343566906)) (node (lf 7315365933) (lf 14698602707) (lf 8523604031) (lf 7315365933)))) (node (node (node (lf 303109) (lf 11745452199) (lf 6308945942) (lf 3227907)) (node (lf 10182981046451145187332) (lf 1116994424494424216) (lf 6376054815) (lf 3309935)) (node (lf 14832378013) (lf 46734412128323) (lf 1117024664621465768) (lf 109961363914776)) (node (lf 126456052433063) (lf 7315529805) (lf 141303419363565) (lf 16107880534))) (node (node (lf 630801) (lf 1080961228892078224) (lf 136903762043033) (lf 3244303)) (node (lf 47832447049751) (lf 4094124061) (lf 1144036915530088606) (lf 15435874309)) (node (lf 14966579351) (lf 47834057990211) (lf 1071986469458690250) (lf 128654135607336)) (node (lf 101716705222821) (lf 5436465223) (lf 2039929) (lf 17047617662))) (node (node (lf 1302673) (lf 846777897163571348) (lf 121510733373595) (lf 3227943)) (node (lf 17593863946260) (lf 4228341791) (lf 884772) (lf 17046683655)) (node (lf 1351717) (lf 44535120453641) (lf 1080994218401956012) (lf 116560447045686)) (node (lf 129205167038635) (lf 8781650092566125297862) (lf 1702429935492874298) (lf 129205167038635))) (node (node (lf 1237141) (lf 855785096552431766) (lf 12839352759550854397980) (lf 3162443)) (node (lf 12550660251) (lf 860289795624386718) (lf 1071984270166999238) (lf 14362484822)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 132507192058063) (lf 116561655005256)) (node (lf 12685025453) (lf 51132995510293) (lf 141304358887615) (lf 12685025453)))) (node (node (node (lf 319495) (lf 16040452263) (lf 122610110881943) (lf 3350935)) (node (lf 12147990677) (lf 105016045559963) (lf 69825364451415) (lf 3195259)) (node (lf 8117414157133615939732) (lf 5704884293) (lf 1925227) (lf 126454038577176)) (node (lf 26940786663433) (lf 14027432139) (lf 132507057856721) (lf 128657491050586))) (node (node (lf 1286289) (lf 12550856883) (lf 136903761928345) (lf 3178773)) (node (lf 12282175639) (lf 11658617006051033448476) (lf 6376103969) (lf 1187847)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 1071985919098699946) (lf 102266661453876)) (node (lf 128105521160329) (lf 7449731143) (lf 136904835801273) (lf 128105521160329))) (node (node (lf 1695903) (lf 1499191) (lf 999920078253867162) (lf 3211569)) (node (lf 119309428007061) (lf 8523341879) (lf 1892455) (lf 11275477032)) (node (lf 3557072931) (lf 43985364631560) (lf 61030076833839) (lf 128655075131446)) (node (lf 128655344107691) (lf 12396576851988690042896) (lf 15906611389) (lf 128655344107691))) (node (node (lf 1269911) (lf 136901614297269) (lf 14832853197) (lf 3260753)) (node (lf 981886983952629915) (lf 1144019320927797406) (lf 1071983720075411622) (lf 15436226662)) (node (lf 56628003266595) (lf 8560262142083443769480) (lf 140203773485287) (lf 128656283091016)) (node (lf 8707709976289488486564) (lf 50583239688212) (lf 140754603065534) (lf 8707709976289488486564)))) (node (node (node (lf 79791760533807327459983364) (lf 3288719401) (lf 972895731106496662) (lf 3178765)) (node (lf 117108525703317) (lf 855787295844221098) (lf 140202699612375) (lf 1187845)) (node (lf 6375596055) (lf 14228717765) (lf 131407546245347) (lf 98967321215016)) (node (lf 26391030841352) (lf 14027432133) (lf 8892402629997261095088) (lf 128658296356966))) (node (node (lf 1679517) (lf 33538661720085) (lf 1117012018962432152) (lf 3162391)) (node (lf 118209782161559) (lf 12685107373) (lf 6308986912) (lf 12214255623)) (node (lf 270365) (lf 127008023060679) (lf 1639370194860736556) (lf 119858847760436)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 136904768684216) (lf 8560118005452542083208))) (node (node (lf 139273) (lf 3691298838) (lf 1810525) (lf 3244351)) (node (lf 7969822186296669536392) (lf 96114251522628260181950494) (lf 60480052314150) (lf 12215001142)) (node (lf 3557138469) (lf 119311039013063) (lf 69826438291503) (lf 116560715481146)) (node (lf 4094042157) (lf 1080978823360086160) (lf 15839494332) (lf 4094042157))) (node (node (lf 1728667) (lf 101716973658265) (lf 995415378645057692) (lf 3277151)) (node (lf 6241361941) (lf 4161241136) (lf 136904835915977) (lf 1966225)) (node (lf 88859811084653856798556166) (lf 129206509478091) (lf 140203773485231) (lf 119860995244116)) (node (lf 4228259887) (lf 990910679573217476) (lf 17249067249) (lf 4228259887))))) (node (node (node (node (lf 1161964990027055108) (lf 11879702695) (lf 1761367) (lf 3187075)) (node (lf 46732801155093) (lf 1116994424628740264) (lf 6376087583) (lf 3342701)) (node (lf 14832345243) (lf 40686628405315) (lf 132506789159081) (lf 98966247473176)) (node (lf 127005875364007) (lf 1679437) (lf 9372026984762097385646) (lf 119861129461846))) (node (node (lf 109962438246537) (lf 132503030833321) (lf 119311441764505) (lf 3326221)) (node (lf 30238650343447) (lf 1548349) (lf 140202699579551) (lf 13422362629)) (node (lf 12819095707) (lf 47834058006599) (lf 131407411962027) (lf 117659019165736)) (node (lf 97318121824393) (lf 15906611405) (lf 1859763) (lf 136355146301546))) (node (node (lf 647185) (lf 101716973740181) (lf 122610379350171) (lf 3227941)) (node (lf 1253401) (lf 1564735) (lf 15705358563) (lf 15435874311)) (node (lf 2617548835) (lf 1646665) (lf 15906726061) (lf 139650057355316)) (node (lf 10994736874783114616866) (lf 14966972615) (lf 876635) (lf 10994736874783114616866))) (node (node (lf 1319057) (lf 855785096552530086) (lf 51133398294557) (lf 3211591)) (node (lf 10671595675) (lf 140200551866527) (lf 131407143526599) (lf 14227767313)) (node (lf 1368103) (lf 128107668906181) (lf 132507192090831) (lf 16107651130)) (node (lf 11611234469) (lf 1761491) (lf 69826438225983) (lf 11611234469)))) (node (node (node (lf 565253) (lf 12819226795) (lf 5839044630) (lf 3252619)) (node (lf 10182981059645553156100) (lf 1531963) (lf 8523604047) (lf 3342703)) (node (lf 12684861589) (lf 5704818755) (lf 1080992019110232232) (lf 116558433779736)) (node (lf 1384489) (lf 6241755205) (lf 132507192107185) (lf 136353804124246))) (node (node (lf 630813) (lf 12282405043) (lf 136903762026697) (lf 3260687)) (node (lf 10256632915856673923078) (lf 33539064504349) (lf 1144036915530023070) (lf 15704342533)) (node (lf 14966841503) (lf 56630151012419) (lf 1071986469458690218) (lf 16107503656)) (node (lf 128104984289445) (lf 6376005711) (lf 141303956185305) (lf 139654620758136))) (node (node (lf 1433745) (lf 828761849185206420) (lf 122610245066955) (lf 3309863)) (node (lf 17593863946248) (lf 8523341883) (lf 557092) (lf 10200743953)) (node (lf 2751766563) (lf 44535120437257) (lf 1957999) (lf 117659958689846)) (node (lf 129205167055019) (lf 1712209) (lf 17248919773) (lf 129205167055019))) (node (node (lf 1269909) (lf 855784546461073558) (lf 121510733455565) (lf 3342667)) (node (lf 14698143899) (lf 1144019321196298414) (lf 1071984270166999206) (lf 14630469649)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 132507192058031) (lf 117661166649416)) (node (lf 12684992677) (lf 6174711876) (lf 141304358756543) (lf 12684992677)))) (node (node (node (lf 581639) (lf 16040583343) (lf 122609976533143) (lf 3178761)) (node (lf 14295474325) (lf 103916399648939) (lf 69825364418591) (lf 3219847)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 7449976939) (lf 128653061865496)) (node (lf 26940786647049) (lf 13758980293) (lf 141303419314385) (lf 16107913306))) (node (node (lf 1417361) (lf 1499315) (lf 1117012018962530504) (lf 3195157)) (node (lf 14429659287) (lf 103916399665325) (lf 6376005665) (lf 10200743943)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 1941613) (lf 109963242962996)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 140754200363224) (lf 6789194545579406164104))) (node (node (lf 1695919) (lf 34638307581975) (lf 999920078253801626) (lf 3260721)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 61029808136231) (lf 12080021521)) (node (lf 29140078370853) (lf 43985364615176) (lf 69826438324303) (lf 16107618358)) (node (lf 1417261) (lf 132505178579145) (lf 17181802716) (lf 1417261))) (node (node (lf 1466519) (lf 101717107875993) (lf 14832853149) (lf 3342673)) (node (lf 2214830101) (lf 4228358177) (lf 136905372803303) (lf 15704342545)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 131407411994831) (lf 16107765832)) (node (lf 1433647) (lf 121510599237829) (lf 140754602934462) (lf 1433647)))) (node (node (node (lf 79791760605864921497911300) (lf 3288703017) (lf 999917878962077846) (lf 3195149)) (node (lf 117110136316053) (lf 855787295844221082) (lf 122610245099679) (lf 10200743941)) (node (lf 6375858207) (lf 14228750533) (lf 131407546245323) (lf 100066832859176)) (node (lf 26391030824968) (lf 14832771277) (lf 9445818464107209818288) (lf 16108011622))) (node (node (lf 1679533) (lf 4026966052) (lf 1117012018828214424) (lf 3227927)) (node (lf 12282224791) (lf 12685107357) (lf 51683221176352) (lf 12482723847)) (node (lf 270361) (lf 127008023109831) (lf 16175177963) (lf 126455917625396)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 1153058409375531192) (lf 8560118009301034123400))) (node (node (lf 270353) (lf 34088551759894) (lf 6241869909) (lf 3309887)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 6912786470) (lf 12482723857)) (node (lf 88253503491431971867082756) (lf 114912455614601) (lf 13503516619794991923246) (lf 117660227125306)) (node (lf 7315267629) (lf 14430150867) (lf 2089087) (lf 7315267629))) (node (node (lf 945853788618670228) (lf 136901614280873) (lf 1826911) (lf 3318163)) (node (lf 6241624093) (lf 4161241120) (lf 136904835915945) (lf 16644186232)) (node (lf 88859811120685952419553286) (lf 129207314784459) (lf 140203773452495) (lf 126458065109076)) (node (lf 7449485359) (lf 990910679573217428) (lf 141304358969585) (lf 7449485359))))) (node (node (node (node (lf 73733) (lf 12819243183) (lf 52232641372183) (lf 3195139)) (node (lf 46732801187861) (lf 1116994424628740248) (lf 6376054863) (lf 3211631)) (node (lf 10805813397) (lf 1613893) (lf 136904835670185) (lf 100065759117336)) (node (lf 100067236446375) (lf 5436448837) (lf 9372022478413690945710) (lf 126458199326806))) (node (node (lf 237585) (lf 797232803100295312) (lf 136903762043081) (lf 3162383)) (node (lf 47830836387863) (lf 4094124085) (lf 1144036915530088654) (lf 14227767301)) (node (lf 14966579355) (lf 56630151028807) (lf 131407411765419) (lf 119858042454056)) (node (lf 101716168335497) (lf 8707854109071898132676) (lf 1728691) (lf 139653681234026))) (node (node (lf 647215) (lf 103916265447573) (lf 121510733439179) (lf 3162407)) (node (lf 18143619768341) (lf 4228341815) (lf 7315431461) (lf 15704342535)) (node (lf 2885984291) (lf 44535120453701) (lf 16175177933) (lf 102266795671606)) (node (lf 102816082665643) (lf 16040714439) (lf 876603) (lf 102816082665643))) (node (node (lf 1450129) (lf 855785096552530070) (lf 6241820749) (lf 3227975)) (node (lf 14698127515) (lf 140200551833775) (lf 131407143526567) (lf 14228267092)) (node (lf 30239321546787) (lf 119310502109321) (lf 132507192090799) (lf 136351925076026)) (node (lf 12684992683) (lf 1794259) (lf 69826371108926) (lf 12684992683)))) (node (node (node (lf 73735) (lf 16040452267) (lf 51682885550102) (lf 3285391)) (node (lf 12147957909) (lf 279256166205571098) (lf 8523603999) (lf 3252619)) (node (lf 14832345237) (lf 5167980613) (lf 1117020816129196200) (lf 117657945423896)) (node (lf 26940786663461) (lf 7315497029) (lf 141303419363561) (lf 139652339056726))) (node (node (lf 630829) (lf 12550840499) (lf 119311307448473) (lf 3293455)) (node (lf 10256777031044749778950) (lf 4094074925) (lf 1144036915261587614) (lf 1966085)) (node (lf 8191210140627843104918) (lf 56630687883331) (lf 1071986469458493610) (lf 139649252048936)) (node (lf 128105521225897) (lf 7449747535) (lf 141303956185273) (lf 128105521225897))) (node (node (lf 1695889) (lf 846776247694688404) (lf 122610245001371) (lf 3162411)) (node (lf 17593863929864) (lf 4228309039) (lf 7248314404) (lf 10201735192)) (node (lf 29140078338083) (lf 43985364631620) (lf 69826438324327) (lf 119858981978166)) (node (lf 102266259734699) (lf 5436465225) (lf 17248919741) (lf 102266259734699))) (node (node (lf 1466517) (lf 101717107974313) (lf 14832853205) (lf 3178833)) (node (lf 120409073901723) (lf 1144019321196298398) (lf 1044962122311188646) (lf 14630920282)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 140203907735759) (lf 119860189937736)) (node (lf 15906218149) (lf 6174711828) (lf 140203773386943) (lf 15906218149)))) (node (node (node (lf 40134926082057) (lf 8781505959783715651750) (lf 999917878962176198) (lf 3211529)) (node (lf 14295670933) (lf 103916399583387) (lf 105785658223678075989245982) (lf 3277179)) (node (lf 6375612447) (lf 117111747322053) (lf 7449960523) (lf 16107372568)) (node (lf 26391030841380) (lf 14832738507) (lf 9445818464107210014928) (lf 136354072559706))) (node (node (lf 1679505) (lf 1532083) (lf 977398781112287384) (lf 3227925)) (node (lf 100615985504407) (lf 103916399665309) (lf 6241787937) (lf 11274616839)) (node (lf 270367) (lf 118211393167559) (lf 7315742797) (lf 116560312827956)) (node (lf 8560118009301034123428) (lf 14027448523) (lf 140754200363192) (lf 8560118009301034123428))) (node (node (lf 113261375897744) (lf 4161200166) (lf 990912328639266970) (lf 3309873)) (node (lf 7969714099905612644488) (lf 8523341855) (lf 7382818886) (lf 12080783412)) (node (lf 3020234789) (lf 119310502125765) (lf 69826438324271) (lf 139650191573046)) (node (lf 3288703019) (lf 941365585509941392) (lf 17181802684) (lf 3288703019))) (node (node (lf 1728663) (lf 136901614297257) (lf 14832804045) (lf 3277149)) (node (lf 6241394717) (lf 4228259873) (lf 132506789404873) (lf 15704662122)) (node (lf 56628540203047) (lf 1663051) (lf 131407411994799) (lf 139651399532616)) (node (lf 3288719403) (lf 121510599237781) (lf 140203706269886) (lf 3288719403)))) (node (node (node (lf 110512261243017) (lf 11215841098488869093392) (lf 999917328870719638) (lf 3244301)) (node (lf 117110136348821) (lf 855787295844155546) (lf 140202699612367) (lf 11274616837)) (node (lf 12819112095) (lf 1630279) (lf 130307900334283) (lf 102265856147496)) (node (lf 101716168335525) (lf 15906513101) (lf 9445818464106941382832) (lf 136354877866086))) (node (node (lf 112161730035856) (lf 4026966036) (lf 1794139) (lf 3277079)) (node (lf 14429708439) (lf 12685058221) (lf 6308888608) (lf 13422362631)) (node (lf 88521290514576) (lf 117661570236615) (lf 132507057873101) (lf 128654940913716)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 1040491) (lf 8560118009301034107016))) (node (node (lf 401425) (lf 105015777091751) (lf 6241869901) (lf 3350935)) (node (lf 7969822190145161560200) (lf 105015911309471) (lf 128108608643271) (lf 12483436602)) (node (lf 99517413531813) (lf 128107668906183) (lf 13503584176538449985582) (lf 119859250413626)) (node (lf 4094009381) (lf 14698586323) (lf 8523735135) (lf 4094009381))) (node (node (lf 1220629) (lf 136901614280857) (lf 6376087639) (lf 3178861)) (node (lf 10805813403) (lf 4161142816) (lf 128108608430249) (lf 17046683665)) (node (lf 100617059377319) (lf 129207314800843) (lf 140203773452463) (lf 128657088397396)) (node (lf 4228243495) (lf 972894631594852500) (lf 17249018097) (lf 4228243495))))) (node (node (node (node (lf 172037) (lf 16040468655) (lf 6308945990) (lf 3219847)) (node (lf 10182836931263069331460) (lf 1116994424628641944) (lf 8523604055) (lf 3285391)) (node (lf 12684894365) (lf 4899512387) (lf 1117024664621465800) (lf 102264782405656)) (node (lf 126455515512999) (lf 6241787981) (lf 132507192107241) (lf 128657222615126))) (node (node (lf 368657) (lf 1080961229026328720) (lf 119311441666201) (lf 3211535)) (node (lf 47832447000599) (lf 4094124077) (lf 1004422578034032798) (lf 14630469637)) (node (lf 12819095703) (lf 56630687899719) (lf 129207851638955) (lf 126455112319016)) (node (lf 128105521160359) (lf 1695823) (lf 15168323762) (lf 16644964472))) (node (node (lf 9961593105864873607174) (lf 846777897163571364) (lf 121510733439131) (lf 3211559)) (node (lf 18143619768329) (lf 4228341807) (lf 884804) (lf 1966087)) (node (lf 23092294615075) (lf 40136939708425) (lf 16175177901) (lf 109963377180726)) (node (lf 129204361732267) (lf 16040845519) (lf 745531) (lf 129204361732267))) (node (node (lf 1712273) (lf 828762948696850582) (lf 6241820701) (lf 3342663)) (node (lf 120409073885339) (lf 140200551833759) (lf 127008828350631) (lf 14362001425)) (node (lf 56627600613411) (lf 128106595131529) (lf 140203907735783) (lf 139650460008506)) (node (lf 15906218155) (lf 1744981) (lf 141304358887647) (lf 15906218155)))) (node (node (node (lf 188423) (lf 12819226791) (lf 122610110881991) (lf 3326211)) (node (lf 14295441557) (lf 105016045559979) (lf 52232909938767) (lf 3187075)) (node (lf 14832607389) (lf 5704851525) (lf 1117024664621220008) (lf 119856968712216)) (node (lf 22542605918217) (lf 7315628109) (lf 141303419347177) (lf 126458467762266))) (node (node (lf 9887797121271134814212) (lf 1482931) (lf 136903762026649) (lf 3326223)) (node (lf 10256777044239291965446) (lf 4094074909) (lf 6376104017) (lf 17046683653)) (node (lf 1318945) (lf 56630687948871) (lf 1062978719843958954) (lf 100067638165556)) (node (lf 128104984289417) (lf 6375989319) (lf 141303956054201) (lf 128104984289417))) (node (node (lf 1433759) (lf 846777897163456660) (lf 999920078253867210) (lf 3178801)) (node (lf 101715094462613) (lf 4228309023) (lf 7248314404) (lf 11274616849)) (node (lf 3020202019) (lf 40136872591368) (lf 61030076833871) (lf 126456051843126)) (node (lf 128654538801323) (lf 5436448841) (lf 17248788669) (lf 128654538801323))) (node (node (lf 1728661) (lf 101717107974297) (lf 121510733455517) (lf 3211601)) (node (lf 14698373275) (lf 1144019321196232862) (lf 1071984270166769830) (lf 15435874321)) (node (lf 30239724199971) (lf 8560262138234951729288) (lf 140203907735727) (lf 126457259802696)) (node (lf 15906349229) (lf 5704810516) (lf 140754603065566) (lf 15906349229)))) (node (node (node (lf 79790579942186610048679940) (lf 1450033) (lf 999917878962176150) (lf 3227913)) (node (lf 99516339658901) (lf 105015911211163) (lf 122610245099727) (lf 3309947)) (node (lf 4228112407) (lf 13691846853) (lf 7449960491) (lf 139648178307096)) (node (lf 22542538801160) (lf 15906480331) (lf 9445818464107210014896) (lf 139652607492186))) (node (node (lf 1417373) (lf 1482805) (lf 1117012018962530456) (lf 3277077)) (node (lf 118208171548823) (lf 12685107381) (lf 6308986960) (lf 12080021511)) (node (lf 2214830105) (lf 127007486189767) (lf 7315742765) (lf 117659824472116)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 140754200232120) (lf 8560081976655523119240))) (node (node (lf 1187857) (lf 4161200150) (lf 999919527894007962) (lf 3277117)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 7382818854) (lf 12214255633)) (node (lf 3557105701) (lf 128106595147973) (lf 69826438291535) (lf 109963645616186)) (node (lf 3288703013) (lf 1080978823360118928) (lf 17181671612) (lf 3288703013))) (node (node (lf 1466523) (lf 136901614297241) (lf 14832803997) (lf 3342685)) (node (lf 4093878293) (lf 4094042145) (lf 132506789404841) (lf 1966097)) (node (lf 88858040197222780681601030) (lf 12175328519692063703115) (lf 140203773485263) (lf 117661971955796)) (node (lf 3288719399) (lf 121510330671253) (lf 17249067257) (lf 3288719399)))) (node (node (node (lf 92369178460297) (lf 97318524526761) (lf 119311441764553) (lf 3260685)) (node (lf 954862087519273109) (lf 846779546229620890) (lf 140202699612319) (lf 12080021509)) (node (lf 14966595743) (lf 47833655337027) (lf 130307900137643) (lf 109962437656616)) (node (lf 92919941079177) (lf 14832738501) (lf 9445818463007429755056) (lf 139653412798566))) (node (node (lf 253969) (lf 3557064724) (lf 122610379350227) (lf 3244315)) (node (lf 14429905047) (lf 12685058205) (lf 6174670880) (lf 14227767303)) (node (lf 88521290481808) (lf 126457663258823) (lf 132507057873069) (lf 16107601972)) (node (lf 1400875) (lf 14966972619) (lf 1040475) (lf 1400875))) (node (node (lf 663569) (lf 105015777091735) (lf 6241869853) (lf 3178821)) (node (lf 1269787) (lf 140200551866551) (lf 128108608643239) (lf 13422362641)) (node (lf 11544101029) (lf 119310502125705) (lf 132507192090855) (lf 126456320278586)) (node (lf 7315234853) (lf 1745107) (lf 8523735103) (lf 7315234853))) (node (node (lf 29139004497941) (lf 136901614182553) (lf 6376087631) (lf 3195245)) (node (lf 10537361557) (lf 4026925088) (lf 136905372803273) (lf 17046839422)) (node (lf 127005338443943) (lf 119860593524939) (lf 8855513644349823500462) (lf 16107864148)) (node (lf 7449468967) (lf 990909030104334484) (lf 141304291852528) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb620e831d09b5 0x189a3d7c627008d 0xc02386050d26 0x1ece0b981750f63) (w 0x113a3dac3390829 0xf23dbc37d093a 0x101a3dcc5430a82 0x1a3c33647bb863a)) (q (w 0x1efe2fb85f08f7b 0x17ba3dec7bd0c49 0x52426447c18bee 0x180434786188f87) (w 0x1f1e00187c5805e 0x186a3e4c6010005 0x189c3e5c02f0c0e 0x1f3615d87b88c4f))) (q (q (w 0x1f123e7c4710079 0x13523e2c00302b2 0x181400147d1864e 0x1f4e26085a68c0b) (w 0x9523eac0a70811 0xc3c1f547d782da 0x1f6e05382568fb3 0x11423eec0ef08a1)) (q (w 0x169a3efc29b0256 0x1f41f647e187be 0x1eca3f2c07b0fc7 0x17e42f747e78152) (w 0x132a3f5c56d0fd3 0xb8402a47ed860a 0x71414e47ef85c6 0x1fce1cb85d28fe3)))) (q (q (q (w 0x17ba3fac16d09ad 0x84c02a47f78bf6 0x1fee0a4824c8ff3 0x105a3fcc3c50ff1) (w 0x1fca3fec3db0842 0xc3c26547f3872a 0x8ac13882668fff 0x200e2b3859c9003)) (q (w 0x20161ed841f0831 0x123e247832f080d 0x18a4332c68d0cc9 0x101c1d984d4900f) (w 0xce44024809865e 0x24003823e9017 0x192234fc69f101b 0x2426546498d1a))) (q (q (w 0xc9426a480f8016 0x204624c841c864b 0x99a409c27b0b71 0x15240ac22b04da) (w 0x107240bc4a30ade 0x1c1f748198936 0x159c2f8481b8016 0x125c1be8456903b)) (q (w 0x8ac1388264903f 0x208e15b829a9043 0xfe2412c12b05e1 0x13fc2d94827862a) (w 0x20ae2a3803c9053 0x1352416c2710b6d 0x13cc2d9482f863a 0x20ce10780549063))))) (q (q (q (q (w 0x205e2f888170be5 0x17ba41ac33909d1 0x20e625088378af6 0x20ee11882df0535) (w 0xa82415c5451055 0x4ec066483d81de 0x21060038005107f 0x14aa421c0ef08ad)) (q (w 0x184431748458b46 0x151401e4611808e 0x1fda317c2bf057a 0x10a42dc48478ac2) (w 0x212e13e85b49093 0x952426c27d0b6d 0x11f425c484f82c6 0x214e11687d290a3))) (q (q (w 0x13a242ac4f509d5 0x11cc3e74857866e 0x2166038841c8f9f 0x1e0242dc3e108ae) (w 0x167242ec78d0842 0xe7c18d485f8ad6 0x218e3f9837e90c3 0x175c2ea84771055)) (q (w 0x219e1ee845090cb 0x19a2434c3930635 0xf8440f46698d1e 0x21ae18784c6903f) (w 0x1be2436c0830479 0xc9c203486f8b3e 0x1f2630187c890e3 0xfb2439c44f0dd9)))) (q (q (q (w 0x10c436688758106 0x11ec240887290ef 0x21e62de86fe90e7 0xba43dc1570ffd) (w 0x171436e487d8c32 0x220627e84e890ff 0x19c03285f91005 0x220e2fc86f89007)) (q (w 0x8ea442c54b0be2 0xc7426c4887854a 0x6dc1b6854b02c6 0x19403085030b3a) (w 0x58c26c488980ce 0x16740db83270a96 0x18421085010dd2 0x1eca26cc06700ca))) (q (q (w 0x1ac434c80570146 0x223609d80ca9117 0x11ec447c0a10839 0x1b3409d84bd0196) (w 0xd1c37483db0846 0x135418e8327068a 0x17c416f887e868f 0x108c3f386e89123)) (q (w 0x15c11b828504ae 0x224e36c86b10d32 0x8b42eb83f50499 0xba444986d5056e) (w 0x224e02580490586 0x224c2a688850dfd 0x153c2a581491122 0xbea442c54d0dfe)))))) (q (q (q (q (q (w 0x224e09d8891854a 0xb7c36a88958dba 0xb0c12a86d904da 0x1ba421186cd0be2) (w 0x1bfc44284db064e 0xc1c1a3854b0a9a 0x1b8418786e509b2 0x1bd40a483051112)) (q (w 0x11ec09d84bc868f 0x1ba421186cd0bde 0x153419383450dfe 0x58c26b84db0a96) (w 0x19403083470366 0x2224370830f0dca 0x131c37a8149060a 0x11641f586e4868f))) (q (q (w 0x221603f823c89b3 0x136423685c30dd9 0xd1c29984c50ba6 0x17e437f43478dea) (w 0x4d416782fc89b3 0xd1c2de84d89113 0x2a412b43478dea 0x181c30244d9859e)) (q (w 0xd1e1a386f8912f 0xbfa44cc0a704b1 0x21e244dc1dd03ae 0x102a44ec6f51006) (w 0x13dc44e489f814e 0x11a1a3c3470de2 0x228609c86278c4e 0x1816303830b0c09)))) (q (q (q (w 0x181e03f81370191 0x8f2451c13b05fd 0xd1c37c48a5855e 0x1b8418786e4868f) (w 0x32a453c4250842 0x22a613886d9014e 0x171437f82df0db9 0x8b443f48ab8b7a)) (q (w 0x22a609d88a8915b 0x91c43fc2b710fd 0x1bd445688a9115f 0x1ba40ab86d50292) (w 0x10bc3668015114e 0xd1c368830f0dca 0xfd42fe85d29153 0x1f1a458c8ad0496))) (q (q (w 0x1ac434c80570102 0x22d643f824c9167 0x22de1f684670f8d 0x1b34188830b1166) (w 0x1b8421584310dca 0x1ac434c80571152 0xd1c368814b02aa 0x194299886e9153)) (q (w 0x16c4263886f80ce 0x1f412548b98b5e 0x1be245dc8ad07de 0x1bd426385331162) (w 0x22e437a88bb0dca 0x55c36a81491152 0x332454c3470da2 0x22c609d82ff0326))))) (q (q (q (q (w 0x131a45cc30f07dd 0x22c229ac5350622 0x22b412348bb8546 0xb1417d48bd8dea) (w 0x4ec125822b0db2 0xadc45d86dd00fa 0x1b540a488bd0546 0x22f61a386d102ae)) (q (w 0x1b7445fc2c504ad 0x2e415b86d91183 0x184069824f0142 0x1f41f748c380c6) (w 0x1b84372830f1186 0x22f436684270846 0x1b440ab86d50292 0x21ac37248bd868e))) (q (q (w 0x109c21186e11187 0x231e0b684da918b 0x11c07c83cd097d 0x182c31886290116) (w 0x2bc31c863b0c06 0xbec17f81170432 0x32c03e824d0546 0x944115813b019a)) (q (w 0x1b54358869900ae 0x14cc2ec408b802a 0x2326456824c8c17 0x107c370808b050d) (w 0x1b3437486d107ce 0x93411582868117 0x32c31c80ae9197 0x186416481930c06)))) (q (q (q (w 0x94401782fb05fe 0xa1c04086dd0276 0x232c15188bb056e 0x1b54358869900ae) (w 0x22c37285350d9a 0x55c0aa86e9117a 0x22a41a386d10292 0x11642ec46038dea)) (q (w 0x186626383eb0a66 0x15c30c830b116d 0x91429a86b10d32 0x1b5437a860300fa) (w 0x1ba445e808b0dca 0x55c0aa814b1152 0x22e0a483470da2 0xfac22c887f0bb1))) (q (q (w 0x23143728533098a 0x1bd4374808b0846 0xd1c36881570daa 0x22bc06888b48117) (w 0x100c0a48437115a 0x55c43f86d481a3 0x1b5406886f48c07 0x22c1a386d102ae)) (q (w 0x29c45f40d19152 0x21fe09d80c88c33 0x17cc2ec85f90a91 0xcc23d84870dfe) (w 0x171415848a9806a 0xbc30f860d0cae 0x12e425e80fb070e 0x1bd434c80571152))))))) (q (q (q (q (q (q (w 0x31c45882fd0586 0x21fc1fa81550326 0x55c04580d100fa 0x1f441f83470da2) (w 0x1b540a486f51192 0x22e1a386d102ae 0x22c366809b1191 0x55c36a81490dea)) (q (w 0x180c1a386d101a2 0x22e37a83470da2 0x6f2063c54b09ad 0x346032806104ea) (w 0x16721a3c2b70499 0xe0422a46038b0a 0x21fe26185a68c1b 0x1752454c5f90ba5))) (q (q (w 0xe0422b48ad8bf2 0x22c643c86f4915f 0x12f245ac08b0991 0x121c37f41338266) (w 0x22ee13d85b4916f 0x1be445ec8a910f1 0xfd426488c58a66 0x132422c88c487eb)) (q (w 0xfd403e86e507da 0x1b821fac6f50116 0x21bc26448c58ffe 0x22c2d785b110df) (w 0x11ec2a585ee9193 0xc9c2fd840709aa 0x16d427986f11197 0x1bd443c88c90bf6)))) (q (q (q (w 0x174c23686ec9193 0x21e437a85f70b86 0xd401988c90a92 0x1bd404587ff0dca) (w 0xc741b648c98dc2 0x17dc045886e919b 0x13fc37c486f9162 0x12da437c8c910de)) (q (w 0xc6c1b648c988fa 0x234629d859a919f 0x234e03380650ac2 0x12415b882d05d1) (w 0x10fc23c48d58096 0x1ba221fc0350062 0x11ec05088d78812 0x236e09d84b891b3))) (q (q (w 0x35246ec157047d 0x132a46fc6cd0fc6 0x236c46f48e182ae 0x11ec22c806300c2) (w 0x1ea46cc6e511b2 0x10241f680a100fa 0x233a46fc6e50dd2 0x18402680350682)) (q (w 0x116446f48cf80ce 0x134253844308f6 0x1b6221fc43f0092 0x21dc36a822b0faa) (w 0x1b9437486cd086a 0x238e3ec86e091bf 0x116437288df0862 0x239628186f891bf))))) (q (q (q (q (w 0xc74182836d0506 0x19c030840707d6 0x23a60b984d691cf 0x94423d845911cd) (w 0x1cc03680d291cf 0x239e031806111ce 0x8bc47382330db1 0x10fc46f8433086e)) (q (w 0x1b9437488d908f6 0x236605c80da887f 0x161246fc4c10a51 0x55c11d45858a76) (w 0x23ae041823e91cf 0xce427c842506e1 0x169a476c06700c2 0x23c626088ef846a))) (q (q (w 0x131a403c807008d 0x13cc2ce48f38a66 0x23d603380650bfa 0x1942ce85cb0b31) (w 0x8c414d48f780ce 0xb0c16886dd0db2 0x167c2e785e50b82 0x19c03288f70a96)) (q (w 0x2cc3f248f98a76 0x14a42d188db0d9a 0x23e429d84590b1a 0x23ee214884c91f3) (w 0x8c42d385230541 0xb2c16886dd0db2 0x166c2a585e50586 0x23e403280670a76)))) (q (q (q (w 0x110422186f91162 0xc437f847907c2 0x10fc372847b006a 0x22c424c84789163) (w 0x10fe01a8031087e 0x22c646985c30de9 0x23e624c86ed0bf2 0xff247ec1570991)) (q (w 0x25412648ff860a 0x23fe03e88fe9203 0x1be2481c2c50db9 0x11b425548f991f2) (w 0x23e421f804d0092 0x2416116829a91f3 0x134024846d094d 0x1b4221fc8f9087e))) (q (q (w 0x148c0e748f98a06 0xa6414d80790b4e 0x12c01985f5046a 0x131a483c5cf087e) (w 0xdac3704909860a 0x243607788ae9217 0x132a3dac3db0f69 0x11f4204490f8292)) (q (w 0x241e48385f29223 0x12fa489c5bf0dfd 0x18a402349158276 0x95c3f382548c53) (w 0x246615185d4922f 0x169a48dc3db0829 0x354366491d845e 0x23dc2c2859e923f)))))) (q (q (q (q (q (w 0x19c032804b009a 0x248615b82e88b0b 0x15342cd853b0de9 0x248e03380650a96) (w 0x249637685f91225 0x24942df88b10dfd 0x159c2f748b18dda 0x22c437c49258bf2)) (q (w 0x249e038829a9163 0x169a494c5710bdd 0x10fc483492b8466 0x24b616886fe920f) (w 0x240a497c2d10db1 0x240e49682c3120e 0x223a483c5270541 0xe0442d488f863a))) (q (q (w 0x1bc42a584d5063a 0x17e446989250bde 0x22c421f804d006a 0x2fc37449318df2) (w 0x23dc2a584d49267 0x11b42d4843b06ba 0x1be4378831d1162 0x24d4213833e926b)) (q (w 0x138c47b4935809a 0x8cc2d384e389ba 0x24cc20e8417126a 0x1ba437c83e1087e) (w 0x73429549339162 0x115c1c0853b0abe 0x138c2d3823500ee 0x12c019804d006a)))) (q (q (q (w 0x138e45883e1087e 0x136c19f816d11f1 0x23dc378831d009a 0x152c41786f091ef) (w 0x20be37c84e311ee 0x23de050892f04ad 0xf8421f882f083a 0x24c437f88b10db2)) (q (w 0x1ed2417c6e91266 0x149c22b47b5883e 0xf8447b841691f3 0x1b6421f88b10dd2) (w 0xf8420b80bf0dfe 0x23de374843f1162 0x3bc2bf852108ad 0x16cc270833f09fe))) (q (q (w 0x1342f782e9082a 0x105c2db825f0092 0x1ba421f85f307c2 0x1bec47b85f71162) (w 0xba4477804b105e 0x17dc2f985b704be 0x12c024841711ee 0x22c437483e1087e)) (q (w 0x1be247bc82f0df6 0x1094026833f09c6 0x1ba441786fb11ee 0x1bee09d82fa89c7) (w 0x240c12b482f8546 0x107405080bf0db2 0x22c437483e109c6 0x23de43784e3887e))))) (q (q (q (q (w 0x240e2d985f710f1 0x1bd2497c2310b4d 0x1be247bc8f71206 0x1b9247bc8f709e6) (w 0x22c422c846d0fb2 0xdca498c4f90dc2 0x238c033806110ee 0xd418d822f0daa)) (q (w 0x130422c85a70dca 0x22c4236893111ee 0x242a43bc8b107ca 0x19c030831d064e) (w 0x13fc46586e091c7 0x138c43b86f11206 0x21c437048cb8dea 0x1bfc2c2848709fe))) (q (q (w 0x17f427188770de2 0x234c43788ca8b0b 0x1be427185fd0b0a 0x1b841a0836a8b0b) (w 0x1341f58305061e 0x1344201806700c2 0x232e050840a90ef 0x51a43bc8770dc9)) (q (w 0x21c0b381510382 0x18cc0018047005e 0x1a4c30086250c36 0x1b44336866f0d1e) (w 0x15c34c850307a2 0x4e437c83430d62 0x121c25b84b9026a 0x706196832f0186)))) (q (q (q (w 0x5b436c88ab0be5 0x14cc2cd854b09ae 0x1bd404586d10992 0x1be42fc88d30a06) (w 0xdb41f681c10dfe 0x1841f583050622 0x10dc372806700ca 0x116421f88770866)) (q (w 0x22c423685850806 0x18f20e0c4e3063a 0x11c055862b0d0e 0x7fc3f384890c03) (w 0x202426d840b080e 0x7041f5830b09aa 0x116443b84370186 0x161435880570d32))) (q (q (w 0x22c423686e50806 0x249437c41c189c6 0x8ea21fc43f10ef 0x54e0a988ab855a) (w 0x186c319802f010e 0x13f433186d10d26 0xea4079836d0666 0x101c25b84b9063a)) (q (w 0x19c03080570d32 0x1b8406186f10d62 0x121c21f86fe8c37 0xc3c18583ed0c36) (w 0x11641f583050622 0x138c458846d0dca 0x21dc37f443f8de2 0x18ce27a86f88c37)))))))) (q (q (q (q (q (q (q (w 0xc3c21b86e106e6 0x11641f5843f060a 0x1b94201806700c2 0x22c437884e308da) (w 0x101a0e0c1c10b0a 0x21de193843f88fa 0x1db2458c10b1055 0xc5a47bc7950856)) (q (w 0x1e763ce85b30856 0x1e8a481c5c30ee1 0x23dc481842b0b86 0x1896347862491ef) (w 0x242e3d185c30f29 0x1e743e888f70b66 0x22a42a285870bf2 0x1e762a585670ac2))) (q (q (w 0x1d7247bc8771205 0xaec47b87910b8a 0x23de485842b1056 0xaec485c5c50ebd) (w 0x100447b87991056 0x158445488b10f3a 0x40422a479d8ace 0x15141ee83811056)) (q (w 0x15842b6879d1152 0x23de2e287588f3b 0x1df4454882b0576 0x1e762b0879d1263) (w 0x24c2499c33f0839 0x49c20e49318ac2 0x107c251833f0be6 0x1e2c02a83db07f6)))) (q (q (q (w 0x24d62e287868f17 0x20ac15d875b0ac2 0x1e2c2c385b30842 0x1e7449888a91162) (w 0x159c2b6856f0bf2 0xa8c43687088f17 0x1e76454853310d6 0xb9c498c4a30be5)) (q (w 0x1543f78930926f 0x140447e86d09263 0x19c03285fb0b3a 0x229c04584cc9273) (w 0x24e4266c5870b66 0x14cc46982b70daa 0x100c27185d71152 0x17ec26648a78bf6))) (q (q (w 0x61c13344cd8a66 0xba42d884110456 0x175c025804911aa 0x1404160840309c6) (w 0x17bc2f888f50b3a 0x22a42eb88a7099a 0x19403384e311a6 0x17ec20180310066)) (q (w 0xf541cd85d28823 0x10841fd44cd8b22 0x170c39444e387b6 0x229e47e85918e4a) (w 0x8142cd85330a76 0xb9402a48d585d2 0x140426688d51273 0x1284251849909fe))))) (q (q (q (q (w 0x17ec20885f10bde 0x8dc49c828091ab 0x16742a283d49273 0xba4102893b8b2e) (w 0x10a4212893904ea 0x128c46a85b50b66 0x17ec2f785f10942 0x1e743c548d58822)) (q (w 0x161c2d984290b52 0x17ec20888d51152 0x43c11b82c08f17 0x1ff423c479d8f16) (w 0x15425185f3024e 0x15b42b7879d0076 0x43c2fd841111aa 0x48c457479d8f16))) (q (q (w 0xf8423885f300aa 0x17ec3c5879d0932 0x15bc2b685610822 0x1094414478b91aa) (w 0x1d643ec87568f3b 0x17bc24c88a69053 0x14cc2d985010b0e 0x1e743c588ad0a76)) (q (w 0x240c3b648a78bf6 0x1de2457c4c7061e 0x24e63ac89038b8e 0x12843f548af915e) (w 0x17ec3ce88ae927b 0x15bc17085f0915f 0x22bc498c931127f 0x22be49e85fb0822)))) (q (q (q (w 0x14cc45689310f15 0x17ec3ce8411115e 0x24c4453478b927a 0x17ec208878b0842) (w 0x218c296478b927a 0x22b42f888d5051e 0x24f42fd853b0ac2 0x103c41984ee914f)) (q (w 0x20c427985f10946 0x10442fd8567124a 0x229c3c548af927a 0x15409389328f17) (w 0xf842f985ef0ade 0x1e74208878b0932 0x1e2e457893d0bf6 0x114422b84710701))) (q (q (w 0x15446ac123114f 0x17cc2f788470ade 0x10442fd849907c2 0x18bc1404931927a) (w 0x22a42eb85870b6a 0x1d5a317c5fb08b2 0xfac18787710b8a 0x128c2f788470c5e)) (q (w 0x17ec3ce893d00aa 0x1f5c390462f8822 0x18bc3bd89418e92 0x1ff417387ef0586) (w 0x1e7419f841b0852 0x128c45781270bf6 0x106e49e841100aa 0x1cf4317c5c50e61)))))) (q (q (q (q (q (w 0x106c28085b504f6 0x17ec42387ef0f16 0x24f420880550946 0x1fbe187876c8837) (w 0x9521a2c345096d 0x25160b689438586 0x1e422c8c53b0b21 0x25142c849478b8e)) (q (w 0x81449d84cd0b36 0x24f4498841b0ade 0x16462fd84110f3a 0x1d444a2c5c30e99) (w 0x13342cd853b0b22 0x15bc10282e51276 0x1e7449e89310836 0x1dea2c8c5fb0822))) (q (q (w 0x20ac15f886510d6 0x22bc2c8873b0ede 0x13342cd85330f16 0x104449e879d1276) (w 0x106c102856f0bf6 0x15bc102893b0a02 0x17ec3ce84110836 0x10442fd8817127a)) (q (w 0x140445d4411927a 0x133616282548837 0x16ca1cec39d07a9 0xec16045918bf6) (w 0xea4203478b8072 0xf240bc485097a 0x1662457c47708ea 0x22ee19e83b7078a)))) (q (q (q (w 0xbae176804f05d5 0xbb6093812b0ff9 0x7bc08087f30079 0xdc2a44931889e) (w 0x604131493b8072 0x19863478660927b 0x102203cc07910fd 0x16fc3bc4949890e)) (q (w 0x25361f085a69297 0x1df24a7c4990be9 0x8d449349518b86 0x254e28285b8924f) (w 0x11a4aac22d0531 0x1c2a3dec3d10f7a 0x10c406d4957814e 0x10c42dd4959803a))) (q (q (w 0x1f411e45bb8a0a 0xa624aec2a312b7 0x7dc12a495f8396 0x211414c496183f2) (w 0x58c0508258908b 0xbc33d862092c7 0x8040ff82548c43 0x259e269825492cb)) (q (w 0x11a4b4c1e7039d 0x72414c46258c4a 0x25b63dc85d492d7 0x25be29e853f0079) (w 0xa6a4b8c5bd0ef9 0x8d414d4973824a 0x147e28f845492eb 0xdf426085730a51))))) (q (q (q (q (w 0x165c1dd859e92ef 0xf1c1dc859c92f3 0x25f61be844e92f7 0x4f24bfc3930701) (w 0x194113413d80c6 0x5060318140844f 0x8a209fc063027d 0x194112422980ca)) (q (w 0xf5e03383d6844b 0xf621eac06707a9 0x17e446943d980ce 0xe76033839c91a7) (w 0x21a4c0c1e302c1 0x1400d4087800e 0xf4602f83d08037 0x6200bc005002d))) (q (q (w 0x2c1894019800a 0xcce00983328627 0x5ea198c0130661 0x440bb417b8022) (w 0x5e6008817882ef 0x2ba055c00f0155 0x240ad40af801e 0x226003808882b7)) (q (w 0x2b210ec05d0439 0x8b441140ad801e 0x256613f89589047 0x24322ddc27f0b75) (w 0x1dc03c490d87ca 0x1ece00887b280f3 0xa3f3c00f0fcd 0x183c00146098c12)))) (q (q (q (w 0x183e30f802e8007 0xba30ec61d005d 0x18ac023402f8c46 0x11e31680468c3f) (w 0x1722311c6970b91 0x1a542e4462b8d22 0x18b634786388b93 0x193231cc68f0c89)) (q (w 0x1a4c33f46458d1e 0x18ae349862a8c9b 0x18d230bc68d0c2d 0x1a3431d46358d1a) (w 0x190e34686428c77 0x194a304c68d0c11 0x1a1c33846538d0e 0x183e343860e8ce3))) (q (q (w 0x11a30fc6870c3d 0x197400140478cf6 0xbe32e802e8007 0x5a00dc00d0035) (w 0x3400c4017801a 0x6e02c801a8033 0x6200bc059002d 0x554264401980b2)) (q (w 0x19ee16287d68cbb 0x19fe29481e70a61 0x57a343c31707f1 0x1a36125824903d6) (w 0x992347c22f012a 0x8bc3f04691817e 0x8e03080228d27 0x1a562c6858f0a51))))))) (q (q (q (q (q (q (w 0x129625480510949 0x160c254c04f0959 0x231c3aa4583878e 0xd0234bc72d0f3e) (w 0xee41ec47e18786 0x14c433f81cc87b3 0x14a24c1c053077e 0x124255498592de)) (q (w 0x29c2064987809a 0xee41e183709313 0x26360e3852c9317 0x263e3c6847d0f2d) (w 0x263c24084870f05 0x17042df875c931f 0x264e15288e69323 0x265639c847d0e6d))) (q (q (w 0x11944cbc31107d5 0x266e31d86289333 0x17044cec5c70f2d 0x268629b865c933f) (w 0x1524d1c2770b69 0x16c25e46ed8dda 0x9dc2db49a580be 0x9924d4c42f134f)) (q (w 0x43c23c49ab8b46 0x26be05c8264935b 0x11744d8c3cf096d 0x26d621183f89367) (w 0x8f232fc6250cbd 0x59c3d849b7854a 0x2e420b49b982d6 0x26f61ed84231377)))) (q (q (q (w 0x23fe26588ff047d 0x1b0c31349bf82ae 0x10842d949c18dde 0x14e401786829387) (w 0x271e22d87d8938b 0x1f2a4d8c4651361 0x13a24e4c46708ca 0xe8418b49cb8abe)) (q (w 0xfec1ff842b139b 0x11524e7c3dd08da 0xf43f989d180d6 0x7bc1ee89cf0216) (w 0x273e23685d70ba6 0x11424e9c3bf12fd 0x24c62eb85d31262 0x8f22adc6890ab5))) (q (q (w 0xbea344c2ab010a 0x275e15289d5826a 0x95c4b2899b0159 0xc2618483ea9337) (w 0x1ebc43e89c90c12 0xfc24ecc6250c52 0x1ebc43e89c90622 0x7fc0ca49db8c4a)) (q (w 0x1740cd49dd83f6 0xcec02a49df80b2 0x109c19c841893c3 0x269a4f2c0b913c7) (w 0xb143aa49e78852 0x17044c9872c93d3 0x27b600c819693d7 0x1c5c4f7c08311b9))))) (q (q (q (q (w 0x27ce4e4887493e3 0xc2643e8309112d 0x1ebc4e483ed0102 0x27de0aa89f58c4a) (w 0xd3a4fcc4f51069 0x18141f549fb861e 0x1d0a302c7af1392 0x27ae4f589fd8b82)) (q (w 0xc2631283090f5d 0x26ea4ffc3b1080d 0x12f2500c3e10852 0x12143d74a03879a) (w 0x1b5402a4a058236 0xaae1558884940f 0x340088157032d 0x28260c184f0910b))) (q (q (w 0x282e25e83870971 0x1ea506c12508a9 0xa8c3054a0f824a 0x28461f2892a8c17) (w 0x119c509c08507d9 0x2836506844e942b 0xc5a50bc06b10cd 0x172c2274a1986ae)) (q (w 0x28761c984549437 0x287e1ee846d07f5 0xfe2510c42307f5 0x12e2511c3db083e) (w 0x101a512c13901f2 0x37c22b4a27863e 0x28ae30b861c9453 0xffa516c2cb0df5)))) (q (q (q (w 0xe4c18b4a2f80d6 0x135a519c3f91463 0x4ec17e4a3582ce 0x118623083ea946f) (w 0x28e6009800f0815 0xb0251dc15713bd 0xf0c19f4a3d83de 0x157c2754a3f8832)) (q (w 0x95c0fe82589483 0xebc08d87ae9487 0x12842bd85f4948b 0x4c3e58a44948f) (w 0x272e26089ca9493 0x20023e2c1510f89 0xb3c3124a4b80d2 0x25a2521c2571486))) (q (q (w 0x2936482829f0416 0x293e14d81e50541 0x21d244fc327113d 0xe842e94a5188b6) (w 0xae415d88af007a 0x294e2e187a48743 0x295615e82bf0079 0x295e196832f0f61)) (q (w 0x132252cc09b0491 0x47c09e4a5b82b2 0x297e09182e894bb 0x1f1a530c3bf08a9) (w 0x214531c3110616 0x299e0ac815114cb 0x14a2534c5710be1 0x9fc2db4a6b8a76)))))) (q (q (q (q (q (w 0x1762537c42914db 0x29c611e82a311e6 0x27e2539c9190475 0xfa411f49f98abe) (w 0x29de168825494eb 0x22aa53cc1cb0a55 0x4643d748ab82b2 0x53c3044a7b8f96)) (q (w 0x29f62138416829f 0x29fe07d80f707d9 0xbec07a80f307d9 0xe1c1f540f594fe) (w 0x11641f64a7f870a 0x26de04189b69503 0xcfa4ebc2c913ad 0x1352541c41d083e))) (q (q (w 0x19941994a85865e 0x2a263f38408950f 0xffa32bc60f0cad 0x2a362368a8b87ba) (w 0xe1e18683870699 0x3222a9c5530c49 0x1f52547c13b0106 0x13ec2dc4a9188fa)) (q (w 0x224616288909527 0x2a560e582e10541 0x135254bc21305e1 0x28ac00b4a99875e) (w 0x2a6e0e582a09457 0xbea54ec2ad0479 0x2a861578a9f8272 0xbe2551c17f09dd)))) (q (q (q (w 0xab411d81d783ae 0x2a9e168884e954b 0x21aa554c30b0605 0xf42555c5d30a66) (w 0xbe2556c4bf0756 0x61a0fbc1fd03ee 0xb7c2fa4aaf841e 0x17d42c685f29563)) (q (w 0x15dc24e85f49567 0x2ade2fc85f2956b 0x1f2400b8321069d 0xf2c10b85989573) (w 0x29ce2998a729577 0x17ca55ec0c104d5 0x5540ca4abf8586 0x284135421b8436))) (q (q (w 0x6c41f4ac182c6 0x2b162fc85f09587 0x29e240ec5f91039 0x32253cc4c10aea) (w 0x54411f4ac7814e 0x5540a587c69593 0x322566c4c91597 0x2b3e0528409022a)) (q (w 0x27760b589dd09ad 0x1ebc0ca81db0f95 0x2b2c56689dd1372 0xcb41bb830295a3) (w 0x25741ff43779012 0x2b561ee8ad38bb2 0xc2c3e24ad788da 0x121c25b47c58622))))) (q (q (q (q (w 0x2b6e24387d495b3 0x924126827b02bd 0x13042b884f095bb 0x2b860f181cc95bf) (w 0x23ca571c42d01a9 0xc5c1ff4ae5860a 0x299e53383ec95cf 0x2ba608781030539)) (q (w 0x3344f986150035 0x27ce041813b153a 0x2bae2ec82a305fd 0xf74203847d0dd9) (w 0x2bb60258049009a 0x6ca577c301080d 0x19403081b70b62 0x92c04a88c295e3))) (q (q (w 0x12c02489210456 0xb7c16048c38a66 0x230c0c480330062 0x1b842d8804b0be2) (w 0x175c0d084fb0a0a 0x1bc406385850b56 0x1e12018c16309f6 0x19ec39840c78fae)) (q (w 0x16c638c873b0e5e 0x230e09c84670971 0x24861ee8a6110cd 0x13aa530c6d900a9) (w 0x2bd627b8af382fe 0x2bde3dc82bf0bad 0x175c2e982bb1055 0xe8c087803c95f3)))) (q (q (q (w 0x2bf621083f895f7 0x2bf257fc0eb08a1 0x9f400f4afd87b6 0xad401e4b0184f6) (w 0x2abc13242b58566 0x184c4f64b0384ce 0x259452b86250296 0x95408b84d7064e)) (q (w 0x25524f6c259014e 0x9d42da4955856e 0xfea583c501160b 0x16fc3764b098136) (w 0x12c024804d07ba 0xc6c4714b0b87f6 0x1bb2471c035080e 0x12402685bf142e))) (q (q (w 0x12b44718b0b0096 0x176c2018049009a 0xdc2471c1c1090e 0x121c03380610f76) (w 0x55c34986d4942f 0x13f436883050996 0xc6c2de86f50982 0x18401a87bb06d6)) (q (w 0x285c378848700ce 0x1a406d48e391c6 0x20c48f40dd81ba 0x18c03083ef00fa) (w 0x1bb41ee8686923f 0x12402680350b7e 0x5241a346878096 0x8ac2e087ff0dba))))))))) (q (q (q (q (q (q (q (q (w 0x35436680a70db2 0xfbc48f807d0daa 0x2840318061061e 0x247c34386e4923f) (w 0x252447186e10382 0x18413780da8d0f 0x258c06a48e380c6 0x8f40a4807d036e)) (q (w 0x19403180610476 0x213e42784ea923f 0xc5c1fc8aab0dc9 0xd437c84ff0dc2) (w 0x258e2d985850b42 0x21ca50bc0ef08a9 0x1c422848738b42 0x105c2408aab8dda))) (q (q (w 0x13423d84870dd2 0x2c2e2d0804b0092 0x258a586c4ab082d 0x2b9a4b1c6f90bfa) (w 0x902573c5a10856 0x244c3764b0f8546 0x1ac06884550062 0x1b9457883ff0312)) (q (w 0x131c47e830f0da2 0x12402685330a3a 0x258c2c285a10096 0xc6019823702c2) (w 0x2272068c521089d 0x227637c84c109e6 0x1342fe84110c05 0x1be403380650096)))) (q (q (q (w 0x17f42cf4603913a 0x19c03285191227 0x14ec2cc45198df2 0x194301851915e3) (w 0x2bc228cc6f900ce 0x101a301c06700ca 0xc9c3018561116e 0x258c28c86e910de)) (q (w 0x146644e86f10df2 0x16ac2c285870ba5 0x234437c851912c6 0x258c2d5806700ca) (w 0x21e228cc6f90a32 0x1ba437a86f90822 0x14664b1851910de 0x1b8421284ff119d))) (q (q (w 0x227437c89630a32 0x19c03289128a33 0x1b8418b803090df 0x254503889d0856) (w 0x16144b18ae707ea 0x12c0248519006a 0x23743684031809a 0x281c018886f0a02)) (q (w 0x1464573807d012a 0x12402680350df2 0xc64b185850096 0x10e228cc66f07a1) (w 0x16843ee4585811e 0x140c4dc86d090df 0x123c19686e1159e 0xc7420e86e9064e))))) (q (q (q (q (w 0x15c34c84d509ae 0x2a0a43cc5a10d62 0x24ca44ec4c10b42 0x22de2d084270166) (w 0x2b5a467c0ef053d 0x281c03584550a3a 0x1340258049012a 0x16841ff83f907ea)) (q (w 0x288c28348d18382 0x1344c384a711a6 0xfd426080310092 0x7042d083ff07f2) (w 0x62c561491391a2 0x1bfa499c0310a12 0x24cc46988790ab2 0x295c19687c90c26))) (q (q (w 0x2b3c23e8343080e 0x244c44e86e90872 0x1a435880570d32 0x1f426086f11592) (w 0x281c04786cd0062 0xffc1fc83f5012a 0x234437681c10b42 0x21e6024804b009a)) (q (w 0x261c489c8d30df1 0x1340348439113a 0xfe41fa808f0062 0x23440e085a107fe) (w 0x23465118340913b 0x130443c889d06da 0x1341ff83f907ea 0x7042d0806700c2)))) (q (q (q (w 0x1bb4068859890f3 0x1bfc25685bf0df2 0x13426385331226 0x19c032804b0092) (w 0xd8c18281c10b42 0xd443c8317083e 0x34404584ca81a3 0x992068c879060a)) (q (w 0x281a44ec26b034e 0xfec03e809514e2 0x13443c830501a2 0x7042d0804b0092) (w 0x12c472818681a3 0x9e421b487989a2 0x8f2489c0d10062 0x1f141f480fb81f6))) (q (q (w 0x15c34c893394ce 0x258e06886e50d62 0x19403089130365 0x1b4407a8aca9227) (w 0xb0c4b186d51226 0xc4435880570d32 0x52406886e50616 0x234c49680f492c7)) (q (w 0x244c36885091596 0x134435880570d32 0x52401880d10dca 0x24cc50349138116) (w 0x258c13586d91226 0x131c26483110616 0x12c0248699009a 0x1b942d186b100ae)))))) (q (q (q (q (q (w 0x116c1bb491381a2 0x187443e86090cd2 0xfac1f7838f010a 0x13140ef81510a22) (w 0x1ac402b86990116 0xbe2334c0d10dca 0x19a411d492d83b6 0x70429985d90546)) (q (w 0x1a0c2e285388cd3 0x1b7402b8699005e 0x70429985d9056e 0x24ce06886e50622) (w 0xb0c162826b0db1 0x3d449949638b46 0x1b744b182f903b6 0xa8c06886e5056e))) (q (q (w 0x244c0e085330bb2 0x144434185389267 0xe3c0458987805e 0x76c49983eb0996) (w 0x1b744b180f505f2 0xa8c33486d5056e 0x21e448985330bb2 0x1ba40e080570d32)) (q (w 0x2aaa334c0d10dca 0x284204847b1222 0x1241b6836b0cd2 0x168403380610096) (w 0x1ba401a831b0382 0x134268834101a2 0x3e40ff8a7a8cd3 0x135426d840b070e)))) (q (q (q (w 0x21c40ef83eb07de 0x1ffc435830f064e 0x1ba440486690dc2 0x1b9435880570d32) (w 0x27dc368438781a2 0x1a640a48143036e 0x1ac4032806100ae 0x19a60b180d10dca)) (q (w 0x132c185888b015d 0x1b34314863b0cd2 0x136c21383b303fe 0xc7419f835d09aa) (w 0x28408c8417083a 0x16843588057009a 0x11ec1c3840309a2 0x1bea057c0d10dca))) (q (q (w 0x1be445486ff0bc6 0x176415184270d9a 0x1be231dc1c10a66 0x2c2c37f86699152) (w 0x222e0e085330c76 0xbea334c5330cd1 0x1764151811b022a 0x5c400141158382)) (q (w 0x199c33281150c52 0x222c26a83af0662 0x100c35880570d32 0x132c1858343070e) (w 0x132429980d10dca 0xc7431d84148007 0x132400184db09ae 0xe23d83870b42))))) (q (q (q (q (w 0x27d231dc88b070d 0x45405f86d902ea 0x107420a84270d9a 0x135c18e83af0286) (w 0x14cc0ef863b09aa 0x168435880570d32 0x344372847b070e 0x225c331463b8006)) (q (w 0x135c1d783310286 0x100c358869909aa 0x14742274667870e 0x18a424181150dda) (w 0x198c19884db03fe 0x13404588970c12 0x15c02580490d32 0x100c0e085a10d62))) (q (q (w 0x199c1d9847b070e 0x120c3d941158686 0x1b64174886f0dda 0x17e428481b304be) (w 0x21e426d85ef0bea 0x2c2c20b831d0dfe 0x1a64026837306d6 0x18402b804b0092)) (q (w 0x7042d0806700ca 0xc426880350636 0x1b94185847b070e 0x6ce1d9854b01a2) (w 0x107405f82590db1 0x4540a184db063a 0x131c18586670366 0xd0c00181490c76)))) (q (q (q (w 0x1b9423d83870b42 0x10ea001c0af01a2 0x344018804d116e 0xcfc20a838709a2) (w 0x13442d0804d0006 0x236a001c47b070e 0x1c422886ed08b6 0x16840258049009a)) (q (w 0x70406886e50006 0x2cc20b40af8d9a 0x105c05783870b42 0x1be2057c3870b42) (w 0x45626884c30a76 0x1f4122823d140d 0x12402680db01aa 0xa8c03180610096))) (q (q (w 0x1b7415b82848367 0xbec161896304d6 0xa8c01885a30276 0x2394368425f8d9a) (w 0x97c13386d902da 0x58c08a85d90366 0xdac18e841309b6 0x168c033806106e6)) (q (w 0xe1c01a831b0382 0x1bb208ac0d1015e 0x236c37f845b0932 0x1b5415b86dd145a) (w 0x12402686cd10da 0x1b9400183870096 0x23020d9c2a301a2 0x22a437f425f856e))))))) (q (q (q (q (q (q (w 0x95c48f850705a2 0x97c50381570da2 0xa8c0d980b90db2 0x106429980a10bb2) (w 0x1b8419f87ff10d6 0x12c024804d022a 0x34437281c10b42 0x2bc1c3803109a2)) (q (w 0x22c0ef8986815f 0x1a643ff886b1362 0x1b94057800300ae 0x21b4503411581a2) (w 0xa8c2e086dd056e 0x12402685330bb2 0x1b8421386cd0096 0x1b9400188c3022a))) (q (q (w 0x2bc1c381c101a2 0x185c566801a8367 0xfa444d80cd0c3a 0x131c264830b04bf) (w 0x4ec46d84650366 0x45437084270d9a 0x1ac402b86991186 0x1b940578003070e)) (q (w 0x97c46d411581a2 0x109c36688c30276 0x1324188830b0dc2 0x15c34c84c710d6) (w 0x2bc00183870d62 0x1bfc33480d10dca 0xdb2001c1c1022a 0x10dc21d83390c66)))) (q (q (q (w 0xc403380610186 0x1bc401a80d10636 0x2cc46b40af8006 0x233420341158142) (w 0x1ba421984f50367 0x34418d806700c2 0xc37886f9006a 0x278c46240318062)) (q (w 0x34437285a10062 0x1bc426081150116 0xc605786cd0006 0xc423d88730c35) (w 0x1bc426083810382 0xc601a804d0006 0x1841b984dd06d5 0xd4068831b00ce))) (q (q (w 0xc601880030de2 0x1be426385331179 0x1bc426086f50382 0xc4370830f0006) (w 0x143a001c0d10dca 0xc627884e9034e 0x1f72057c0770b4d 0xecc4ff40d187ca)) (q (w 0x2942498408822b 0x97e1f088ee814b 0x17042df86dd0dda 0xc0258049009a) (w 0x124e29d85d2870f 0x70437483e10fb9 0x11ec24386dd0dda 0x1342f285c10b7e))))) (q (q (q (q (w 0xb4430dc04b0092 0x2a9c275463b8db2 0x732333c00309ee 0xce025803301de) (w 0x8d403d895d0535 0x1b740508823140e 0x14ac01985c104ae 0x176c17880030a76)) (q (w 0x1b642df86ed05a2 0xf84024804b009a 0x199c378854d0dea 0x152c2df86ed0dd2) (w 0x13436c86f90c76 0x1bc2019c0490096 0x1bd4269860309ee 0x121c2de840714ee))) (q (q (w 0x152c37c86d90066 0xb443eb40338c76 0xadc29d85d88c77 0x17042de86dd0dea) (w 0x23f4305823a8ccf 0x1343338a0702ae 0x1b440e0804b0092 0x169a019c6f90066)) (q (w 0x248a305c22d07ca 0x1b72333c6f90bfa 0x19a6118822b13d6 0x12043eec45b0971) (w 0xf841ed86ed0dca 0x21be0258049009a 0x1bb2439c003125d 0x1342df85a707ba)))) (q (q (q (w 0x21e6001804b0092 0x1342df83e50dd9 0xc2d3804b0092 0xb2c36e80330462) (w 0x14cc45a461b8c36 0x19c03285990c06 0x19a443c84329117 0x176c44584f709ea)) (q (w 0x100c019861b0a96 0x1b72334c6f90d0e 0x21ce01985c110e6 0x21ca43cc48b1405) (w 0x1b42437c13b10de 0x9bc1398a0711c2 0x124026807d01a6 0xcc03180610096))) (q (q (w 0x21ce18783ef061e 0x1b920cac2f50329 0x76410e487390e6 0x19a41c386e89117) (w 0xe3415789c4870f 0x23f426582410cd3 0x281c54e86d102ae 0x36c471807d04e6)) (q (w 0x12434c804d01aa 0x18c03080570096 0x108c43986e080c7 0x18c01980b9084e) (w 0x1bc42a680330172 0x12fa019c61b070e 0xbfa031c38f0712 0x1b32439c1db03c2)))))) (q (q (q (q (q (w 0x1b92019c03310de 0xc9c370842d1332 0x282c09d86cd080e 0x140c10d86d090df) (w 0x101c26983270dc2 0x4e409a862510fa 0x22d635880570d32 0x1b94368821b1391)) (q (w 0xf4421685030cde 0x101c43884d30dc2 0x12e402b86990d9a 0x1a1c43788b5097a) (w 0x152c2a686f50c06 0x186c2ab85590df2 0x1ba424383870de2 0x294312421b8066))) (q (q (w 0x10e41a183d10cda 0x22d425e821b0186 0x1ba4243868710de 0x155c35880570066) (w 0x1bd437c86030ab2 0x1bc430d854b0a9a 0x199c3784033870e 0x186c2a586f911ea)) (q (w 0x8ac2d340338066 0x86e1fa83fe814b 0x284053880b0dd1 0xfd62b38854870f) (w 0x1be2301c5f70b65 0x1bfc0b183f587ea 0x1bfa30dc0030066 0xfd6001803307ea)))) (q (q (q (w 0xbec03e82a30491 0x98c161813b0192 0x58c40a826d0142 0xb0c16f88948ccf) (w 0x1b7415189268d0f 0x1a1c09d889305f6 0x132a40ac0330dfe 0x282c1a5861d02b2)) (q (w 0xd2e02b8699097a 0x221c17f889b0439 0xd2c08d82d9054a 0x18e4324864f0cb2) (w 0x181c40a81fd02f6 0x1a1c13580a10196 0x9440b184d10276 0xcc37f861b0dc2))) (q (q (w 0x1243688667140e 0x5ee119804d0096 0x8c450389930db9 0x12c024804d0456) (w 0x1be42fc85d68697 0x9ac16182fb0546 0x4ec06580a10696 0xcc37f81630382)) (q (w 0x186c370817b002a 0xd2e2b386f882f7 0x132231cc0330dfe 0x2bb437446498286) (w 0x12cc065465987b6 0x1ec2259c0a71312 0x1ac402b86990146 0xd3c1e68307111a))))) (q (q (q (q (w 0x5940b4801506a2 0xc7437c84f70da2 0xc31c84f109d6 0x1b6430d86e102c6) (w 0x1f4c045405782f6 0xf6c1fc822f02f7 0xc3c36a86e90dca 0xd3c0ab84b3060a)) (q (w 0x15c0e0819706a2 0x1b52259c31d002a 0x65c32c8157014a 0x5ec1fc461b8006) (w 0x186c372417b8382 0x1b641a7831d061e 0x5402b831d0966 0x5ee1ef817a802b))) (q (q (w 0xc1437286d50456 0x1324263886b02ae 0x13dc368859b0a66 0xcc37f85670b3a) (w 0x13c40c2806500ce 0x167427b86d1002a 0xc03380650096 0x5601986ff0ace)) (q (w 0x521a7c89b0991 0x1be401986ff0bf2 0x86e10d83f8802b 0x15c36c838704b1) (w 0x1a4a1c3c0150dc2 0x13d42cc44b38006 0x132437c85330ace 0xcc37f806700ca)))) (q (q (q (w 0x12cc503861b82ae 0xe1c1fa81810da2 0x1b840258049009a 0x186c3704387802a) (w 0xc6c1b943f5802a 0x13f440186f88967 0xcc37f83f50da2 0x12ca1fac0150dc2)) (q (w 0x18401a8835086e 0x1b62001c00300ce 0x17dc2da40359132 0x13e401986ff04e2) (w 0xfd436a8057006a 0x5437088ed0dd2 0x8ac138868c806b 0x30c1a5800280af))) (q (q (w 0x5437080330dfe 0x1f4a001c035070e 0x18cc001403587c6 0xd02001c0150dc2) (w 0x116c1f64015809a 0xe1e29988a88697 0x1be401986ff10d6 0xe1c37f43f58dca)) (q (w 0x22cc41f43878066 0x136c32e814b031e 0xdac281831d0da2 0x22c182830b06e6) (w 0x1b841c384c9098e 0x14d4033806107ea 0xc37888d30dea 0x1b9437c80330dfe)))))))) (q (q (q (q (q (q (q (w 0x23441b5418f8382 0x1324263808b060a 0x14cc0338061009a 0x1bfc46985f90ba6) (w 0x1bb21c3c1c10066 0xf6c1ee86e910ee 0x1b8426383050436 0x17e42e98533070e)) (q (w 0x12402681c111a6 0x1bc401986ff0096 0xe0c786f90006 0xbec17f81f90439) (w 0x12e11685a68093 0x19641ed83270dd1 0x21ac18286e50436 0x7042e98533098e))) (q (q (w 0x4d416782fa809b 0x1bfc469804c831f 0x2e4471404d8066 0x23f40b686d50db2) (w 0x5428184db0da2 0x22c1b58373063a 0x14cc26384c9060a 0x18402686e10ba6)) (q (w 0x70400186cd00ce 0x134401986ff11a6 0xfe42d2817a8007 0x132418286e50116) (w 0x234c0e084c710d6 0x19c2b3859b0a66 0x200c27a86e100ca 0xc37880330dfe)))) (q (q (q (w 0xf8440840038df2 0x13604d824c802b 0xfea030c42d07f5 0xac2032c3df011e) (w 0x220c00140678cae 0x1762001c0330dfe 0x1a43fe4033856e 0x12bc438408b89c6)) (q (w 0x9bc133417b869a 0x98a0e0c22b0172 0x228210dc23105be 0x1f412442b1826a) (w 0xe1e001883286e7 0x215c1fac00300a9 0x186e1de833e8967 0x2912319c2090399))) (q (q (w 0x15ac57a46398026 0x19661e389828caf 0x295a333c6a91381 0x243e246878026) (w 0x1ac60048aca8d33 0x1b3600180ff0079 0x296a348c2330d21 0x128c02a46d18a6e)) (q (w 0x8441fa46d58006 0xdc41cc831a8db3 0x84c2bf46dd86de 0x1b962bc85f08dc3) (w 0x1ba625085770bdd 0x362372c2e50dc9 0x4f409f8105003a 0x1bb60be826281b3))))) (q (q (q (q (w 0xed61da839107ad 0x1c72378c12705d1 0x170439846f582ae 0x1bfe4f587308df3) (w 0x17ba3d8c0a70e05 0x7421b47c58ada 0x20462e2873c9007 0x1cf240ac809122d)) (q (w 0xcd420a48338b86 0x20fe073829e906b 0x2156095812308a1 0x17d242bc5bd0e85) (w 0x2fc135486f8afa 0x22561de837e9107 0x168c2d08129141d 0xc57b85d29137))) (q (q (w 0x11cc52a896c9143 0x1e4a459c00308e2 0x93245ac7630b8e 0xfaa3e1c22b0f86) (w 0x14ec45a47ef8fde 0x2284459828b0baa 0x22f610581cc916f 0x23062b0852d0be2)) (q (w 0x14b2462c2c5122d 0x230445a48cd917a 0xaf452a85d1072a 0x22cc145899f116e) (w 0x1f9245bc0031142 0x14bc3f2c5a10b46 0xfd40938123117a 0x116446682130aee)))) (q (q (q (w 0x22bc3ac8a55072a 0x22cc4c88767057a 0x22dc2ea82b71142 0x8340e648c18006) (w 0x226a468c52f0a52 0xf1c2bc80550fc6 0x230446885f30be2 0xe544c887590ece)) (q (w 0xaf452a82b7115e 0x228445984590baa 0x93244dc003116e 0x14cc2648149045e) (w 0x226c3dc810d0ba2 0x115244dc0031142 0x1a434648b788d6 0x8cc40082711183))) (q (q (w 0x235e095897291a7 0xb8414c820d0be9 0x115c038801491c7 0x14aa472c3c107c2) (w 0xad2476c0030f72 0xb443d442b58006 0x22be00188ae91eb 0x244e2f886d904d5)) (q (w 0xc24e849f00a9 0x247e0f6824c80ab 0x248e0018a550baa 0x582499c273135d) (w 0x108c1fe495d83d6 0x11ac01e496387b6 0x14b2237c00308de 0x9cc46c49738a76)))))) (q (q (q (q (q (w 0x260e19b84ee91b3 0x18724c3c4f50ad2 0x8fc26580f7071a 0xc3e649898476) (w 0x1ee600187b88f9b 0x1fe201ec0030079 0xc01047f98006 0x7e001801e8043)) (q (w 0x20aa3e7c0030f9d 0xc432482b8006 0x22c600188b090cb 0x26124b7c00312dd) (w 0xc4f049858006 0x270600189ce9373 0x25b2498c0031261 0xc52a496d8006))) (q (q (w 0xe8600183a0939f 0x2c024f0c00315f1 0xc57d49f58006 0x18604780608007) (w 0x158e2b1856507e9 0x75a42bc8570e79 0x78449641d783ba 0x24b62fc89e083bb)) (q (w 0x24b443282b9115d 0x16fc3c6492d8bf2 0xaec15c803c93ef 0x280e2be85f093ff) (w 0x174c507c545139d 0x116c4644a2d8bae 0x174c23a89ce9193 0x21945078a458baa)))) (q (q (q (w 0x17142e1875c94ab 0x25ae15c896a94af 0x7a52dc4211235 0x142a533c27704ea) (w 0x212e425884d0862 0x113c073837b0079 0x6041334a7188a2 0x92404b882a94f7)) (q (w 0x2a9e15b8033153b 0xfd22e8c5d11539 0x2a7649f85f10ada 0x14b22a9c5550aa5) (w 0xb941314aab839a 0xedc19e4ac38306 0x2b2e27e84ee876f 0x1bb6115826d0dd9))) (q (q (w 0x6a566c5770be9 0x26e420e401b8c26 0x29ea567c1831373 0x24f256bc22b04da) (w 0x1072573c22b04da 0x190c30e4aed87c6 0x15a42b583f48c87 0x15d42b983f48ad3)) (q (w 0x2bb605f8aec8ad7 0xfd2578c2050b35 0x35257ac2db05ba 0x2af257bc2730046) (w 0x12841fa4abd85ce 0x260a57dcaed15f3 0x128c57d49838af6 0x13f44c14afb95da))))) (q (q (q (q (w 0x2c060be82689307 0x122585c17d04d5 0x107c41a4b118caa 0x2c4e2b78ac4906b) (w 0xfd458ac1831105 0x2c5e25184a10466 0xa8446b81e5039d 0x295258cc1250462)) (q (w 0x128c57c4b1b8bf2 0xdb258ec7b515f3 0xce45654b1f90d2 0x2c8604d89629597) (w 0x28aa16cc65b05b1 0xfd232dc1390276 0x105420b833b016e 0x93e0ae824e9457))) (q (q (w 0x2c261ef84231611 0x2c8e1f180bd0839 0x17d2592c5a30495 0x256c1ff4b278ae2) (w 0x24844bf845492b7 0x45c4034b2987ba 0x96412a89650662 0x5b426b83b113da)) (q (w 0xd1e1168346900f 0x27b615e85470ba9 0x5ac595c55109ad 0x20fe15a883e965b) (w 0x2cbe01e837b1309 0xf2598c7b304a9 0xa442ec4b338576 0x2cde4ff85d8966b)))) (q (q (q (w 0x174a59cc9710f01 0xc9c3b94b3b8bfe 0x121c3c44b3d8f36 0x121c3c24b3f8f52) (w 0x1d0c470872c9683 0x16f437d87129687 0x2d1e4388786968b 0x1d8c39f88930e29)) (q (w 0x1cec44987109693 0xd8c1fd4b4b8ebe 0x4ac0918452969b 0x2d462f585d2969f) (w 0x2d4e109820b0a55 0x219a5aac5bd0f41 0x2ca25abc12b0246 0x10642564b35966a))) (q (q (w 0x1d9c2e287a496b3 0x2d762de876096b7 0x2d445adcb5b0b82 0x2d7e43483e5089e) (w 0x12745b0c3e5089d 0x2d9650a89c496c7 0x21a450bc3e5142d 0x1dc45a3879896cf)) (q (w 0x2d7e5b38b5e968f 0x1cc25b4c2790491 0x8ac1254b6b8dea 0x113c2f58b5a8497) (w 0x1ac50f83631462 0x2d7c1ee8b290ba6 0xba259acb5f166a 0x1f543834b5f80a6))))))) (q (q (q (q (q (q (w 0x210434d4b6d8eb6 0x1d2c06387228d37 0x21062e087aa818f 0x285a5b7c22f1201) (w 0x23325b8c3f5077e 0x23425b9c213131a 0xec4664b758076 0xf9422783c70636)) (q (w 0x21a45a78b7307ea 0x20145a884ac96ef 0xfec035806910ce 0x2dcc518836306ae) (w 0x2ddc5ab83dd00a6 0x1ac5a64b51966a 0xf7422784511462 0x2d342f582ee969b))) (q (q (w 0x2ddc5ab8b510ba6 0xf9422842ef966a 0x25f41fa4b358246 0x2d9c177497d87ca) (w 0xa4450e803c96a3 0xf742ec82b90576 0x932148c2ef16a2 0x218414842ef856a)) (q (w 0x115a148c29108da 0x84c5784a1d80e2 0x2d46236886095e3 0x1d6c3a287db0e0d) (w 0x92a5bbc9eb16af 0xfac3ac4b7984de 0x92e136824a96f7 0x2df6086810f0499)))) (q (q (q (w 0x1c5a5bfc5c10f01 0x1e043a18b8190ea 0x2e164f587669707 0xbba5c3c12707e9) (w 0xdf429642ef845a 0x1e1a5c4c3f50ac6 0x140c18b4b8b890e 0x2e3e1f58b38971b)) (q (w 0x1dfa5c8c1c90a5d 0x8140f84b9387d6 0x2d444544b958416 0xc5c1cf844e972f) (w 0x2dac2654b999462 0x113c5a688689737 0x169c26f826a973b 0x92c0d08268973f))) (q (q (w 0x92e5cf850d04da 0x2e7e594806b143d 0x2e862d2807504d5 0x1d7a5cbcb9716b5) (w 0x2e8e3ab875b10e2 0x8245d2c07104d5 0x21a41fa852d08aa 0x2ea6319826a974f)) (q (w 0x28c4286855f11bd 0x2eb605f84189757 0x2b125d7c0690831 0x14c5ac4bb18ac2) (w 0x11545068aab00e2 0xc6c434803b089e 0xb443a24b5996a2 0x2dde4f58b771767))))) (q (q (q (q (w 0x23c0c3826b1686 0x2ebc256804f0252 0xdf40f288ed0b46 0x27445a6810b0582) (w 0x2d6418a8a1f139e 0xc1424985d90b1a 0xd8c1488b511762 0x2e5c5d584f506ae)) (q (w 0x124c434869496b3 0xa3234ac5a107ba 0x1d9c3aa8bab858a 0x4ec16882fa976b) (w 0x2ed42e087070e8a 0x14c0df84ad0846 0x158c1258aab0a5a 0x1dc50f82a30f16))) (q (q (w 0x28342ec80df00e2 0xc645cc845513a2 0x2e34281803b0726 0x2d445d8869516b2) (w 0x13c2125c291172e 0x2e9234ac57d02fe 0x2e361fa8b5982fa 0x130418d886916e9)) (q (w 0x13c40e3863296eb 0x126c1fa856b0a56 0x15ae2608977082a 0x2b7c295820907e9) (w 0x25dc534849f0bce 0xfd25cbcb270982 0x14a445b8575024a 0x2dd451883171732)))) (q (q (q (w 0x22de27e89770982 0x26325d8c13d15c5 0x14c0e64bb58af2 0x10642c184ad0a5a) (w 0xec22a8a0d00e2 0x736430831b10d2 0x1d8a2c1c5c10ebd 0x137c2d34bb78b82)) (q (w 0x1dc11481d1042a 0xfd401d84fd0afa 0x2c92114c31b0632 0x74413c82150356) (w 0x169c0bf803b0f16 0x1dc1fa83170a1e 0x174c1b184390bce 0x274411485d9143e))) (q (q (w 0x127424c897f08aa 0x2d445ce824b0522 0x2d441258b3a8357 0x171438941ab8356) (w 0x21a403c84548453 0x6ac2838363173e 0x1a320d5cb510496 0x2e5c256497f850e)) (q (w 0x2d341b183570ad6 0x25dc5ba88b70a1e 0x6ac5a8824b0522 0x1d4c5d58b6c8ad7) (w 0x6fc151813d01aa 0x15e42968ba70bb2 0x37c24e849907ea 0x1dc038847b039a)))))) (q (q (q (w 0xe4227845513a2 0x7365a8831b10d2 0x9643d8c7b10e6d 0x8540b18753047a) (w 0x1a444e806107ea 0x7a40f288ed0b46 0xb0449084990bce 0x1f4035810b0bfe)) (q (w 0x174c5a682a3139e 0x7342ec8315143e 0x14241b1836706ae 0x92c148856b0a0e) (w 0x1d120d5c1ab16a2 0x1f5438b41cd96da 0x127c5a643578eaa 0x2d440d58a0d10d2))) (w 0x2d4412585d30bfe 0x1ab87ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,130306960498860),(10,1148538315932745878),(11,145138219417609),(12,145140366901257),(13,213310087954441),(15,11275534473),(16,13423018121),(17,13423149193),(23,15089778950057228369924),(24,614090803816416128958354473145),(25,129757137559733),(26,129208120172722),(30,13691617436),(35,14942214005766452543494),(36,1369127275022581792),(37,124258908332213),(38,7859159751647963676825),(42,140202699612334),(43,1121496924677275796),(48,990909030104375449),(49,7315496992),(50,120960776315033),(51,188185324230183448801647394820),(60,15705358491),(67,1243022086335823893),(68,1243039678521868309),(69,1121518367771648213),(82,124258908299445),(85,1252030385236410391),(86,1252047977422454807),(87,15168323739),(99,8486466144293484150846),(104,122060556427451),(108,65289410679062857648423062),(110,972878685320454280),(122,5704761373),(125,51130847698964),(138,7449796687),(153,51682415468569),(158,10805821596),(159,10805821592),(160,10805805208),(167,14647012056842285137924),(169,3557138473),(173,10773132750418941878306),(187,10846928735012546469922),(188,10847144907794660253730),(189,3800448161783168417860),(199,4026982431),(202,283749319063142433),(213,9150648038179800129722),(217,70125372288514441674997847),(224,968374537346662553),(230,7896044233144138448954),(235,4161118245),(238,7315374125),(251,4026916903),(269,1148520721666203814),(270,1369121227842879528),(274,97318457409704),(275,131953275027628),(276,128653061480472),(295,6936804533563641110676),(303,124259512541371),(328,1062977619862528191),(341,32439150026777),(344,193141617416390632146481496068),(346,112162871140533),(364,122106156644342787438133278),(373,139650796044470),(374,1121514519010992287),(375,918837140468826260),(388,125238035656502422153554536019398729187332),(393,11953868503918762827842),(402,60480052387913),(408,12027664488512367419458),(409,12027736546106405347394),(418,423388947407233093),(419,102816485245076),(421,6107602964),(423,7248125984),(427,9371765728147973849175),(441,846777897163571221),(443,817072466263005420091039318083),(451,113262516822174),(462,130306155331784),(464,1153038615817199803),(474,16107839691),(475,117661771563207),(488,1513254010252525640),(490,114912791199944),(491,131955422773452),(492,131956362322120),(506,13825851550),(520,140204444623063),(525,1153058409979224233),(543,6107619398),(560,50033483948100),(567,121510733455532),(583,56630956449871),(585,140753663516892),(594,139652943790294),(596,1144036915261587631),(601,71939646596776409353797790),(614,3959873574),(620,5838921759),(625,1121517267924459668),(652,1765455589385273416),(655,71637525772793750729613466),(666,7181344845),(681,117572721930475793989894150),(685,14905469169396917846062),(689,132507192090782),(692,132507192058014),(705,126456320483430),(706,9150562459341116997781),(712,1148554810352271576),(728,8486340043504723755060),(733,1153058407294771353),(740,1801509127295025210),(744,72846525383869030970310809),(768,193134968324319696343904944134),(769,140204444549336),(770,1724197948860790897544003651158020),(771,29139004497942),(772,1787965338231554052),(773,124259512311989),(774,70730278001252019864174746),(775,14794631044877875544068),(776,15089787958356128956422),(779,3252489),(780,47832715681817),(781,126457461932231),(782,14610163604140780027908),(783,14794640053176776130566),(784,14942204997467551956996),(785,1819523525804507194),(786,14351918195407746891782),(787,1582216129875072045039775274549252),(788,14610172612439680614406),(789,1769983929903431738),(790,3186967),(791,102266661855284),(793,102266125508775),(794,3252501),(796,14462675234789779685392),(797,69825901027369),(801,10810134324956612395012),(802,3186987),(804,7248076835),(806,3219821),(809,3285297),(811,1085494518957334697),(812,1058470172212977850),(813,22971214066318568870453252),(814,7248125993),(815,11990734953972924284934),(816,3187015),(818,3252551),(819,569483248557709473859642834972),(820,269902967644358118490337574916),(824,3285329),(829,56628808704041),(831,1071985919098699949),(835,255041944849009797557095890948),(836,46733204037661),(838,828761849185239188),(839,117110337872040),(840,118210252177591),(841,15168348341),(842,9408879933363896836265),(843,9371981917425580884038),(844,25692219556204164975558662),(845,1245189),(847,1474565),(856,22972025727563611546714118),(870,112161730027669),(872,7181082669),(874,1148540514956066990),(876,131405465313438),(878,8560262144282467025032),(880,8855513644349823500479),(882,1153061708111470767),(884,1153061708111732943),(886,855784546662473897),(888,860289795624386711),(890,837761893560393765),(892,102266662019124),(893,4161241113),(895,1144016572014460980),(965,112712626946228),(974,1153058409979502793),(982,8191322758105713664038),(983,14462598659850004201478),(984,7896017195047189905431),(985,255039224581488759049782689796),(986,1040453574143418569),(987,9408897944465281007823),(988,15906726044),(989,13355434071),(990,200569863221943473470368251910),(991,140204444598462),(992,140204444598494),(993,846777347407511660),(994,1153061708514443471),(995,188186834870868059434057252868),(996,1751936541212590084),(997,14499483139698522718212),(998,130307900022971),(999,14832853164),(1000,60480052453449),(1001,129208120131762),(1002,51682885427225),(1003,56629010030633),(1004,6174711881),(1005,47832917008409),(1006,51683154108448),(1007,544759813722670512407171031194),(1008,126458804224199),(1009,9999974485),(1010,1022401787875524693),(1011,2089303614319446410256819423412228),(1012,140203907727582),(1013,140203907596495),(1014,1613860),(1015,981894676104298581),(1016,7010609527555657932954),(1017,17181548747),(1018,60480052191273),(1019,1148554810352320734),(1020,131404995747998),(1021,846776247694557221),(1022,1121518367436087446),(1023,5704851492),(1024,1121496924677259414),(1025,74961407666921880757280905),(1026,968391031363518614),(1027,2089266474002647664524070435733508),(1028,6912925775),(1029,1040449725718405270),(1030,434181),(1031,5),(1032,128654940528692),(1033,1121523865061073065),(1034,255041944664614425957970788356),(1035,5839118368),(1036,8080642293666678038678),(1037,696325),(1038,140203907670206),(1039,1058466323385409690),(1040,1121500773102297238),(1041,104466155479194),(1042,1144036913717887150),(1043,8117540287063797637321),(1044,954873084648325178),(1045,16175177884),(1046,1153058408301519029),(1047,12684083225),(1048,1153058409979633880),(1049,128654940790836),(1050,8191322759759008489673),(1051,1153061707843354831),(1052,1153061707843297487),(1053,1148521271623344282),(1054,986392784549593258),(1055,66196215737755668879589533),(1056,139654620708923),(1057,999919527894007995),(1058,71939794188723605458084010),(1059,1148554810352296158),(1060,1121523864993988761),(1061,77380440014875341092094105),(1062,1153058408301502617),(1063,8781695141208056643639),(1064,50583642497056),(1065,1058472920119468213),(1066,990912328639176863),(1067,139653681676340),(1068,999917328870719643),(1069,999919528229552326),(1070,9372067505057135509588),(1071,77380144830941916288123055),(1072,14832795845),(1073,140752119775435),(1074,140753663336636),(1075,999920078253891738),(1076,14228742341),(1077,7248453705),(1078,46733271146521),(1079,1148544913472209071),(1080,56631157776457),(1081,7315234848),(1082,50583239565337),(1083,56630956449865),(1084,69824290562080),(1085,46734143561769),(1086,14315015698961427202052),(1087,128658297209010),(1088,8781690634857973596329),(1089,968378385771675814),(1090,3557105671),(1091,3959857188),(1092,3691380767),(1093,1369127825113989160),(1094,1677901832),(1095,999917328869679127),(1096,32439284441120),(1097,34088820318233),(1098,119860459299015),(1099,1769950939722072068),(1100,47832447107097),(1101,17181794485),(1102,8597038522895112151190),(1103,463918595274367001),(1104,140753260740789),(1105,4026925081),(1106,3557007380),(1107,8634076146023964197018),(1108,140203907711196),(1109,434221),(1110,140203907711164),(1111,14832804012),(1112,132507057496213),(1113,1153050712055963829),(1114,16107913402),(1116,5704851476),(1117,72846488539936973401940144),(1118,105015844110507),(1119,3959873558),(1120,828761849185239191),(1121,6308929565),(1122,2089303614319446428280013556072452),(1123,56629546901545),(1124,50033618231376),(1125,10134151238),(1126,71939794188730202729169068),(1127,986391685037965482),(1128,8707921672961711882412),(1129,1121496924677275814),(1130,70730351788228314702274719),(1131,1004406083547447455),(1132,65289927183393321821347976),(1133,6308986905),(1134,3557105684),(1135,1071986469458731210),(1136,4563836969),(1137,9408839380075791401135),(1138,77077839544019371282784454),(1139,4026966057),(1140,60480052191267),(1141,46732801245209),(1142,1071985919098437788),(1143,15168323771),(1144,129208120131771),(1145,1941572),(1146,139654083371063),(1147,116560715669588),(1148,71032767724088456044175514),(1149,1153058408234393753),(1150,7248191529),(1151,972894631593680932),(1152,959370086871089316),(1153,119860995194939),(1154,855787295844245658),(1155,71032767638504118662086810),(1156,1613932),(1157,126456320319590),(1158,8634076146023695745211),(1159,1351748),(1160,6107619350),(1161,633902376736029476273035395222),(1162,6174670873),(1163,2089303614319446441790812438183940),(1164,17181802557),(1165,999917878962200774),(1166,15168323765),(1167,8744603467186022228116),(1168,990912328840634522),(1169,9445651799581023117460),(1170,140203907670238),(1171,104466222637207),(1172,1153061708111864030),(1173,15168323767),(1174,140203907522747),(1175,124258908332215),(1176,1153043565163274450),(1177,7932955736241568293017),(1178,128657222451259),(1179,1153061706769293471),(1180,119860996030548),(1181,131957302050973),(1182,8523251547150365376681),(1183,1153061708514156719),(1184,7822239234750920949822),(1185,12818243622),(1186,119858982117430),(1187,128657491050555),(1188,8523538454),(1189,119860995547220),(1190,124259512541362),(1191,1148548761561784510),(1192,128657088274516),(1193,1121515067961442473),(1194,104466155479210),(1195,7822104082230603603991),(1196,9187383865151929393302),(1197,8117526774614707372085),(1198,12685050021),(1199,8670825501939333480623),(1200,3691388975),(1201,968391031027605652),(1202,7449534511),(1203,499956188252192823),(1204,130307832791211),(1205,1058450378587521197),(1206,140753260478620),(1207,132507057873052),(1208,128657088569428),(1209,1085498367852232874),(1210,104466222637210),(1212,9445818463007429746864),(1213,9445818460807802511536),(1214,8670969634721742831774),(1215,74960116246199239473037460),(1216,12080996517),(1217,9408879922918737649830),(1218,8892402629447102578844),(1219,1085494517682479270),(1220,119687677770771328900661252),(1221,8560293671679284551816),(1222,8781713157803979694253),(1223,139652608213087),(1224,14631256191),(1225,3959857193),(1226,981902378591313972),(1227,6174711885),(1228,696397),(1229,2251560415268433628930310223822854),(1230,139652607492155),(1231,17047437371),(1232,7181017129),(1233,1153058409375260825),(1234,770065),(1235,1153058408301519001),(1236,1153058408100192409),(1237,1022421581367271574),(1238,995415378645057725),(1239,7932955736791659724953),(1240,51682751389769),(1241,51683154042953),(1242,8117535783464170193049),(1243,46733204037657),(1244,69823657405502942164009110),(1245,8191327264458147291289),(1246,999917329071923353),(1247,972894631593680937),(1248,140754200256725),(1249,1153058409375523029),(1250,32947139636540034250833924),(1251,6107603017),(1252,14499559723433250127876),(1253,1085496718383702214),(1254,15906439365),(1255,13691756725),(1256,990912328639266965),(1257,128657827389637),(1258,4161241119),(1259,3959857183),(1260,14124629597067599032680484508027371524),(1261,14124629597067598885097520321049706500),(1262,56628003282980),(1263,2751758353),(1264,140753663393979),(1265,8523364151435908554902),(1266,8523364151435908800665),(1267,1153058408234410137),(1268,1144014369366466619),(1269,139650057699387),(1270,140753663074477),(1271,46732801286169),(1272,9371630605862749773865),(1273,25692330236670256298983428),(1274,136901614280841),(1275,139652338770006),(1276,8892389116449197318345),(1277,46734143701000),(1278,139650056806452),(1279,13691756731),(1280,9187478468235586101401),(1281,1153061707843092655),(1282,118478235595455469220659206),(1283,927840490963058740),(1284,8781690634857772146863),(1285,6308864032),(1287,132507057496245),(1288,15168397495),(1289,50583239565341),(1290,5704687645),(1291,120960977551547),(1292,128106796474565),(1293,9482693929058885583050),(1294,999919527894007959),(1295,120411020501140),(1296,8117535783464169840788),(1297,990910129817329860),(1298,6308470805),(1299,51682885574723),(1300,999919527894007835),(1301,69823657410009292986499225),(1302,140753663393973),(1303,990909030104334491),(1304,13624737989),(1305,8117540287063797620936),(1306,60480052076579),(1307,4161142809),(1308,712711),(1309,3557105681),(1310,1067457028019355804),(1311,69521462848593783112138902),(1312,8892389116999288766630),(1313,14351918200355012345862),(1314,140753327792309),(1315,1148544913002586302),(1316,1927017100693637863179502787624964),(1317,1121496924677259413),(1318,71637488735172821102510234),(1319,855786745484386458),(1320,50033483751449),(1321,139653681234011),(1322,140753663336629),(1323,14631256171),(1324,7859159753297432559769),(1325,1121518367436087494),(1326,14966595740),(1327,860289795624386715),(1328,927841590474686518),(1329,210470662272369615354122518532),(1330,1724175668055703945019708720332804),(1331,136901614297225),(1332,1153061708111863998),(1333,1085498367852429514),(1334,1153058408301404313),(1335,1153058408234295449),(1336,71032583247640519694049452),(1337,140744803655716),(1338,418881499220582436),(1339,8523276326),(1340,1062978720179380399),(1341,8523224525002509721750),(1342,8191322758109136625814),(1343,5704917069),(1344,14831755284),(1345,569519521461118857394706301078),(1346,60480052453455),(1347,14647174204573161676866),(1348,2089320948200522271119745751318532),(1349,990912328840544404),(1350,120410819035284),(1351,46732801155094),(1352,50033617985561),(1353,1121523315305283753),(1354,9408897926320587399322),(1355,1144045709810909342),(1356,60480052518991),(1357,8670825501388973662362),(1358,9445881516148173267102),(1359,4161241117),(1360,4161183773),(1361,8781695141206178521257),(1362,4161183789),(1363,72845898041448137514959001),(1364,46734210809923),(1365,71939794188730202393526444),(1366,12396639910080054624288),(1367,126456656363687),(1368,1148548761762881719),(1369,1148550411768807614),(1370,1148547112294277310),(1371,140203907596478),(1372,64639066106214611858873200695031414788),(1373,8892402629997260054577),(1374,9408807852129016660127),(1375,140754602934335),(1376,855784546460033047),(1377,9408879910273146044591),(1378,140203907727550),(1379,391843406298685460),(1380,3557056532),(1381,8781690628810659405990),(1382,1148547112495603902),(1383,571995401465880107155968999574),(1384,17115392661866711454099164380000206852),(1385,8707854111821012697141),(1386,8707854115119748907061),(1387,1040432131384615062),(1388,69825163092048),(1389,69824827285529),(1390,9187325324955051458708),(1391,1148547113099509926),(1392,102266259726501),(1393,64382716206256697879199880),(1394,1941701),(1395,1040435979809628329),(1396,995399983804268701),(1397,129757136420896),(1398,122060220711095),(1399,51682885541955),(1400,9445818463005819003055),(1401,8781695141208057569449),(1402,113262516986039),(1403,534850550088384564190698979476),(1404,140202699579566),(1405,1148536115768516782),(1406,1121517267924459716),(1407,999920078253867167),(1408,7010591510958125162646),(1409,8486331036855090610326),(1410,1153058409375260841),(1411,1153058409979240617),(1412,990910129817165977),(1413,7010587004609718722710),(1414,628939434384104006163734184086),(1415,103907405889556),(1416,1819487237759631392),(1417,140203907334319),(1418,8523364140439584522415),(1419,9408879931715770368183),(1420,70730388551099427000271007),(1421,140203907522741),(1422,9408879927317589729454),(1423,70125519893996081396629640),(1424,968391031027835033),(1425,122060220711071),(1427,1148547113099706558),(1428,8634067138824910708890),(1429,58830784684070),(1430,58830784684073),(1431,72846562340430665466871964),(1432,255039224581520293043267305476),(1433,112162871140524),(1434,999920078253711519),(1435,129757137699003),(1436,139653681938516),(1437,1144050660902011100),(1438,1080990367828598855),(1439,139654084608095),(1440,1035945570563047519),(1441,1144013272673927236),(1442,1053925884211740732),(1443,8634112172071532183646),(1444,1080966177231142974),(1445,8486340042403332538430),(1446,8597182658426904944837),(1447,990912328102305951),(1448,14832853189),(1449,1062978719843868847),(1450,16108044415),(1451,7896044233144138186810),(1452,7010587004609718722715),(1453,17047568570),(1454,128655343738938),(1455,932350138709885086),(1456,122060556427466),(1457,1148538865957069002),(1458,269902968234721482843453784068),(1459,990912328773443771),(1460,6936791021115222990996),(1461,837768498012176421),(1463,117110606307492),(1464,8228238769201555554462),(1465,8707921659766834151599),(1467,628938224351331111829058551935),(1468,824258248618221716),(1469,954865381758500922),(1470,995395035397914781),(1471,139652204494907),(1472,9371630605863219798069),(1473,9371900851531702845532),(1474,1144016572014461054),(1475,113262516879511),(1476,72846488553450519318053022),(1477,1053959969072562271),(1478,62266690297158011813347483),(1479,1144042962440388676),(1480,8707921672961711890605),(1481,131955623166020),(1482,8707723493685574607012),(1484,999919527893991621),(1485,837768498012258362),(1487,8634067138825112166597),(1488,116011228913830),(1489,8486466154190296825914),(1490,855784546461073563),(1492,57430839444746905639542934),(1494,972895731106496695),(1495,972895731106496661),(1496,527423211087881405179851079816),(1497,837769594772381754),(1498,9408902456310104449197),(1499,16107651199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107574,get4 s2107574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92e1f780f907d5 0x1d4a1b3c2c50e91 0x190c0ad456b858a 0x190e04183ee82b7) (w 0x1dec3bb88710ed1 0x1d1c438874e916f 0x1d2c16280c692ef 0x1f5438940c78eb6)) (q (w 0x1f543884a0d8f0e 0x9b41234b258f0a 0x121c3ad4b6d8456 0x2e5e04c83fa96eb) (w 0x2e76094812108a5 0x1d9a40cc3e11031 0xc9c0bd49e993d2 0x5ee3c0878d07d6))) (q (q (w 0x2e9e2d2807708a9 0x1cea5d5c2c50e9d 0x174a5dcc7271326 0x6ac2fb89c110c2) (w 0x2ef60358b289777 0x1e7c396867b0ea9 0x2cf43c44bbf8ece 0x2f0e0348b029783)) (q (w 0x2f161ee89d107f5 0x2d6a254c0530951 0x1a32468c5a111a2 0xc6428288d113a2) (w 0xaf42e985ad1776 0x17644e78393174e 0xe4c5e28b510356 0x174c2d585d9139e)))) (q (q (q (w 0x2c0a468c1ab16a2 0x1a4425682330252 0x2e9e470871c8d23 0xefc34885b113d6) (w 0x141427c89d1169a 0xc6c18b83dd143e 0x16ac2d688d10f16 0x2eec5a885d30bb2)) (q (w 0x6ae14883050356 0x1d3a18dc9770e95 0x23d43a9469185a2 0x23d65b381aa91a3) (w 0x25de1e183c709e1 0x6ac47a80ef1651 0x1cf4473872891eb 0x29c415c85d896cf))) (q (q (w 0x1d425ddc3e50356 0x2eec47a4bc585a2 0x3bc54a8b709777 0x14ba5e3c49f046a) (w 0x27fa14ac455052a 0x241a14ac2950726 0x285c483c5a3089a 0x23d45dd83e5052a)) (q (w 0x6ae2ec82910356 0x166a148ca0d0ea1 0x85214ac3b9078e 0xad414c48f582fa) (w 0x1a5634a850e856b 0x283639a81570e41 0x1cf43be89ef0e25 0x1f5438a4bbb8e52))))) (q (q (q (q (w 0x16025e4c7890ea6 0x2d440d54bcb878e 0x1fc615c87f08357 0xad25a8c1e50429) (w 0xad6177822d03c6 0x2f36390816d0e91 0x111e2d28447149d 0x2e2a2d2c2cb13d1)) (q (w 0x82c0e74b8b8b7a 0x10e2482c905053e 0x2f3e1fc83ff0136 0x10725e8c2db07e9) (w 0x11bc1ff4bd38c36 0x233e11a88ce97ab 0x3425ebc49d0f89 0x11bc4334bd996e2))) (q (q (w 0x2f76072845097b7 0x2f561ee809d17a9 0x11be5ed846f145d 0x28be20e835d082d) (w 0x2a2a5edc5c10eb1 0x1ac5454bdf812a 0x214157824097c3 0x176403e8b0e8483)) (q (w 0x2622587c46d1516 0x23f451a81530c12 0x26260ab84cb0616 0x189433e88ab0a71) (w 0xb540ee8b648cfb 0x27744c485570cfa 0x55c26588fd071a 0x1a0412086208cfb)))) (q (q (q (w 0x19f43be49898a72 0x55c29981ab161e 0x1e6439e872911fa 0x16f437986c50d56) (w 0x59c19884da961f 0x123430241678002 0x66c451801896cb 0x5540ed81e10c2e)) (q (w 0x28d45b286290cba 0x123424585e305a6 0x76e0ee865c82ab 0x163c0d54be38c0a) (w 0x2f962368a551446 0x135c51a816b17c5 0x2f943be81550bba 0x121c245848d0f0e))) (q (q (w 0x1bcc587850d0686 0x1ca43cc86ab0d8a 0x78c0af4be38b7a 0x2f9e077882297cb) (w 0x27543d74be98586 0x2e3a5f5c7cb00ce 0x2faa5c7c31108ca 0x155c2ac8b8f03b6)) (q (w 0x230c3b08be90bca 0x1bcc11b877d0b82 0x1ca43cc86ab0d8a 0xc1447981aa971f) (w 0x1704019876097d3 0x2e3c2368a550b1e 0x2c3e58785bd17c6 0xe92332c66502cd)))))) (q (q (q (q (q (w 0x1f3c5384b8f86f6 0x4c00884da94e3 0x2fb60e4803c97c7 0x135a5f7c38f098d) (w 0x18a25f8c16b0ab2 0x122c2468b650cca 0x2fc45f1880f090e 0x2d961e884be8ccb)) (q (w 0x772332c3430cc9 0x19745f1880f02aa 0x2baa0aac3430cca 0x16c02e84bf08b2) (w 0x55629d815500be 0x18c25f8385098d 0x25ac53840638276 0xb443ac87490462))) (q (q (w 0x2e2232ec2c30596 0x25ac14f82db0246 0x8c453881c90572 0x17043eb87590e92) (w 0x19741f0853b08f6 0x121c3bb83e108f6 0xae4467415582aa 0x1c7232eca710392)) (q (w 0x1c8c1f0865d0b82 0x55623d8155090e 0x2d041f0865d0b05 0x2c3c286847b02aa) (w 0xa640738bec82ab 0x155c5f546658536 0x2bae2e085e503b6 0x66a5c4c66d07a1)))) (q (q (q (w 0xbd400c86050296 0x1f3c25c88db03a6 0x52e312861308b2 0x2cca17ac9cf0bb1) (w 0x8c4309c66512d6 0x2cce17a87310e5e 0xe925f9c3d30749 0x14ec1bd83d308e2)) (q (w 0x2fde224829e97eb 0x52c5fcc3a9096d 0xb4459984d508b2 0x2bac16185df05aa) (w 0x1704288867d1186 0x2fc45f18999101e 0x25ca0a5c53b134a 0x1f3c2c681c917ee))) (q (q (w 0x273c17a822d1136 0x19a4265467d8a76 0x283447e823b02a6 0x1a943ac867d0e6a) (w 0xd0c2e0814b0dc6 0x14ec0d58bf50a22 0x131c34c84c88297 0x1884340853902a7)) (q (w 0x144446186699156 0x1c6436786b50d3a 0x17044cc871d0cfa 0x6ac5fa814b0e42) (w 0x554587850d0a76 0x8ec0f089888297 0x19f439d815711fa 0x2fd42e089990ebe))))) (q (q (q (q (w 0x1c9c3bd853b0356 0x14340a586ef0d52 0xbf20a5cb0f0a22 0xe920aac05b00ba) (w 0xdec1e9831508d6 0x23f438e41e18a7a 0x9a45bb446b8e62 0x12a415c8855030e)) (q (w 0x248401e8069095a 0x1ac085828908a2 0xfe45118a8b085a 0x14ec0d585d905ea) (w 0x52c0f083dd08da 0x12ea0a5c50d161e 0x7863d783d1026a 0x4ce3d783d10265))) (q (q (w 0x4ca134c5571509 0x4ce01787cb0ce6 0x12ee24d81cb07e9 0x1f2c1d4866f03c1) (w 0x2836461867d896e 0x2a162d084451721 0x20fe116883f0079 0xc0a575c01706a5)) (q (w 0xc9c1a843218642 0xd4602f80590dce 0x12fa587c1c9119d 0x2712599c05f00b6) (w 0x92c1c78b7783be 0xc3c3ff87d910d6 0x1d5c3ac86db17e3 0x203c32e85c117ef)))) (q (q (q (w 0x2fee23d83e10a22 0x11b45f0cbe110cd 0x2fee23d8bfb17fb 0x1f3c29d8a850cb9) (w 0x2ffe243876a950b 0x1dda600c24b16ed 0xd442ee87d117e2 0x1444281880f17fe)) (q (w 0x14ec0d58bfb1682 0x6ac5fe43518a06 0x11ec1a88b418a76 0x2fc615282f886a3) (w 0x20a21a8c3510295 0x11645428bfb8b82 0x1ffc4d88c00950b 0x1d645ffc30f10d6))) (q (q (w 0x26942e080d10eae 0x2d045428511101e 0x2a161a8814b0a06 0x7245c885a3053d) (w 0x110c5fd8b418572 0x11643e7846d0882 0xa4c2ec4bfb8a76 0x2222149c5a30a56)) (q (w 0x19443d78747043a 0x28545b887cb05b6 0x194609587331156 0x21ac3ff846716ed) (w 0x19443094b778fb2 0x194629d82930066 0x1944600c37b142d 0x19462a585570ab2))))))) (q (q (q (q (q (q (w 0x14ec1498c010c25 0xa4c2c684928527 0x2ddc32885e50586 0xa4e40785111332) (w 0x2dc40e589ff119d 0xa4c45b849b1802 0xa4e5fd8be3134a 0xa4c2e086a117ed)) (q (w 0xa4e28885030316 0xf415c895b0df1 0x164c0858b8f05ea 0x17642e98a8b0546) (w 0x14ec0d5829307ba 0x1dea149c50317f6 0xcc39d8bff15aa 0x1bbc29d81ab0a22))) (q (q (w 0xa4c3b785830d52 0x52c542850317f6 0x164c5c7429386a2 0x14ec0d582f51142) (w 0x1636185824a86a3 0x1df22c9c5bd0ee1 0x11b42c985bd0fb2 0x140c14980d108b2)) (q (w 0xf741fc46518296 0xa4c3288b5a8ddf 0x1bcc5ff877c8ca3 0x11ec2c985bd101e) (w 0x16f44ad873c8b27 0x6ac01985d90546 0xf7423689e10b1e 0x19445ad85030b26)))) (q (q (q (w 0x23ba0a5c2930296 0x15944c642938986 0x2ca4545456592de 0x174c41588b10202) (w 0x11b443285938926 0x22c60e282988ca3 0x1cb24b7c20b0535 0x8ec3ba81570a06)) (q (w 0x1f3a4c6c7430fb2 0x2832542c0d1161e 0x28362a784d5075e 0xa7c0f187e305dd) (w 0x52c3c0822d01de 0x784244816695ab 0x2b4433087c90cde 0x9040b3c87d0f96))) (q (q (w 0x55c596830b141a 0x1dd4281872d1686 0x2b543a181e18fb2 0x1f3c3c081d30a6a) (w 0x1bf422c846d08e2 0x1e943cf86c90d5e 0x163c4f042418296 0x1bf40f04ad18066)) (q (w 0x1d0c36886c90d5e 0x29d20f0c7a50a6a 0x1d0c3968b4302ae 0x1f241ba832094eb) (w 0x5ec0a883e1089e 0x140c3ba830f0ffe 0x784233887d14ea 0x1abc37e87810a6a))))) (q (q (q (q (w 0x1d0c3d286d10d92 0xc862c785d882f7 0x904568817b10ca 0x5ee0a5879f150a) (w 0xfac264830b0d61 0x116431086810a72 0x1ef616487bc950b 0x12fc17d83ab058e)) (q (w 0x2a1446181390552 0x1f45bc4a8588b2 0x132c1f887170292 0x1d54542831100c6) (w 0xd0c281872d0cf6 0x116436486af0dfa 0x1f643ba4a858f02 0x1d9c3cf8a8515ab))) (q (q (w 0x2a163c081d308b2 0x1d9c3a182a51319 0x4d45b2498d8f02 0x21f43e586250cde) (w 0x12fc3de82fa8cdf 0x283433781390552 0xd0c281872d165a 0x2b5436486af0dfa)) (q (w 0x74c4c68a850a6a 0x116423687cf0f02 0x1ef60a587670f3e 0x1ef4190c3210bad) (w 0x1f3c068417b82f6 0x2632506c17b0572 0x11642368471139e 0xd461a88b5a950b)))) (q (q (q (w 0x5ec0a58a0d150a 0x26342328b7696cb 0x1bf43c08b5b0a22 0x2a2c28187750d5e) (w 0x8f4396807d17d2 0xa8c5b2874311ce 0x52c0bd8a0d150a 0x1d54403869682f7)) (q (w 0xc2c36486af0dfa 0x1cb40ab879f0996 0x9042a38b40931b 0x2b443e784410886) (w 0x184a120c17b056e 0x29d40f04a0d97ea 0x262416181da83c3 0x8c40f08511141a))) (q (q (w 0x55c47e898d071a 0x1bf412087431686 0x1e7c5f483430d5e 0x52c286872d0f02) (w 0x2e143de835083b7 0xc4a0edc14b03b6 0x135c57783ad0cbe 0x7e40c981910996)) (q (w 0x12f406680c9022e 0x4ec37d88a31416 0xa8c3c6842d0e2e 0xc8451183f900fa) (w 0xf9c1ee846d07fe 0x1b2437e8be903b6 0xd0c396847b0f3e 0x6460a5817b0a1a)))))) (q (q (q (q (q (w 0x14e4288824116b5 0x1bf446186210d02 0x26c43ff81df0d5e 0x1e040bd886b08f6) (w 0x52c0c885030eea 0xfbc0418ab88327 0x185c0c9874302a2 0x26c40ef887d0c3a)) (q (w 0xc3c3ff886b1186 0x1b2435786fd0f02 0x62c0bd847b0f3e 0x52c0c885030eea) (w 0x646236859282f7 0x6442c781ab17bd 0x64e0bd846d0642 0x6ac0c9895b0e85))) (q (q (w 0xc8415181910b1e 0x52c0bd83dd08da 0x5ee2e087068297 0x1fea0c8c15d0079) (w 0x14cc2a184c90d9a 0x64e1bd89cf05ea 0x20fa0edc8b31141 0x25b20f0c0e70a3e)) (q (w 0x9060a585ff08e6 0x1f3c12082b9176d 0x1ee42ec42418296 0x52c2ff85d68627) (w 0x27fc5db43518482 0x14363e68bb6871b 0x174a28fc37b13fd 0x9040a585ff0a1a)))) (q (q (q (w 0x9060a58b5506a2 0xd4623889ff0ba9 0x14361fd8bbd0ddd 0x11cc2c9c7cd0bad) (w 0x2744545465f8f72 0x13643c647bd872e 0x9040a587a88ff7 0x90626283ee8297)) (q (w 0x28ba1bbc3770f91 0xdaa262c4990166 0xb8c1fa436b886e 0x205618588148f93) (w 0xfd241fc4990bdd 0x2f52459c2e317ae 0x241c5594989806e 0x26c617087c8931b))) (q (q (w 0x14ac296837d131a 0x26360a585610392 0x22a2506cb7307e9 0x17c424f8a0d0882) (w 0x26342fc8bd70bde 0x22a24c6c14b0ac2 0x26360a5898d0f9e 0x168407788f9119d)) (q (w 0x28362fc814a91f3 0x263253ac5610bdd 0x28bc5e9498d8a76 0x2ae609d8ac6950b) (w 0x49c0918a8508ad 0xb942f84a858932 0x15bc54283f4958f 0x126441f8bd71566))))) (q (q (q (q (w 0x1f643b84ad187c2 0x20a641485c50efa 0x161e2f785871151 0x26342c384591051) (w 0x20a60a58a0d0ca2 0x2e8a577c56f07e9 0x283c1904b658b8a 0x2d945a34b719152)) (q (w 0x2b44414847b168f 0x20a60a58a0d131a 0x2f5c559856f170d 0x2d961f0883f145e) (w 0x20245968a3513b1 0x1d6438e80f50226 0x1b6c3b0875b07ea 0x28d635086bb0ebe))) (q (q (w 0x171439e89930e51 0x15bc1618a3516ef 0x19442f78ab30a96 0x1f3c4f681d30a06) (w 0x20a45b2898d0b0e 0x28d60a58a0d0fd6 0xc2c4048b2d02cd 0x1d6438e88c30622)) (q (w 0x1d7c3b0875b16f6 0x2ddc4d286a10d76 0x11643e781d313da 0xfa433741678ca2) (w 0x202429b8b2d11ba 0x1cc45cd88c30a6a 0x1d6c3ac846b0e3a 0x1a8435d875f0ec2)))) (q (q (q (w 0x59c5b88b77134a 0x28d423d84990ca2 0x263441483430a06 0x17ba0b3c14b141a) (w 0x2acc1718bd715de 0x11ae0a58a0d02ce 0x2bbc49f88b30be1 0x11ac24f849d02ce)) (q (w 0x189a0b3c14b141a 0x17143ad446b8152 0x22ce2fc8a749053 0x82c4b984410925) (w 0x28361708b12931b 0x2f8251ac39508ad 0x15fc2fa4a75969a 0x1fe447283f495df))) (q (q (w 0x17cc10983e1150a 0x2d961be867e969b 0x115a1e2c3c511c9 0x13c2bf40eb81d6) (w 0x11b453a48e580a2 0x22ac50a860e96e3 0x1d6439885c91332 0x1cfa2e4c6a10db6)) (q (w 0x2e1e1468b7b854a 0x115c29680df037e 0x17bc2e583f506fa 0x17d417382e50586) (w 0x176c21e85c912fa 0x17d417382e50a22 0x2db60ae8b6c9737 0x113a5eac7cf0b9e)))))))) (q (q (q (q (q (q (q (w 0x8ac5ea84510326 0x2dc40b385ef1736 0x131438241938296 0xb0c12b872f1126) (w 0x1316517894f0142 0x1cdc39788150995 0x221c39d86b70e6a 0x2e540a4881582aa)) (q (w 0xb0c3e785cb0b9e 0x1914327821c9737 0xa9414681450386 0x95a0a2c1d717e2) (w 0x266440480f508d6 0x1adc39a87370e5e 0x20540eb81450e76 0x37c0a2c69f02aa))) (q (q (w 0x1a7c0f98b9b08a2 0x18c04441c38586 0x18d43078089932e 0xa34070863f0c82) (w 0x8f40f880f3037e 0x2fc4152821705f6 0x52439f815503a6 0x173c235c69f102a)) (q (w 0x215422c87cf0b96 0xb0c0e182e90226 0x14442e485ef0bea 0x1a620e1c43d0bb6) (w 0x28541f586b90dae 0x11ac4438367058a 0x1cbc162846a8c8b 0x7d4146446b8c8a)))) (q (q (q (w 0x5161528bf1028a 0x10f42e484c50385 0x59c28385110bb6 0x2e520e1c14b16e2) (w 0x14743e785cf02ba 0x1c44a6845108ae 0x28bc4a786f1045e 0x2e5417441f583b6)) (q (w 0xdaa262c15d0bea 0x934123808d0362 0x1441eb8341045e 0x173c0ae81ab098a) (w 0x52c3e784710b96 0x3943dc41b183b6 0x1144227837b05ea 0x64c0e181f50362))) (q (q (w 0x2dc40b385070316 0x111433f41938296 0x2fba0d8c5a10f9e 0x183c04481c38716) (w 0x38431f86410c6a 0x1cfc0eb8155047a 0x1812044c69f102a 0xdec29441f582ea)) (q (w 0xf940c9436b85ea 0x1cbc43a87048327 0x28bc05e83f4898b 0x15e42bb81670a0e) (w 0x2272283c1930296 0x18162d18521143a 0x6fc2928a290519 0x221c10b814903e2))))) (q (q (q (q (w 0x24aa292cbf1054a 0x18160a585e90c0a 0x11aa292c5250e7d 0x172430285250592) (w 0x59c2ed843d0a0e 0x11640a581930a22 0x173c3e7854308da 0x141e17383f488d7)) (q (w 0x3cc04445258be6 0x15ac11e82fb028a 0x202447481f48113 0x1cd439b872f09ae) (w 0x22439d86d30d6e 0x144421e83f50226 0x14942e4869f03a6 0x11ac5a6896d0546))) (q (q (w 0x62c28885db087a 0x15e42bb854b02ce 0x11cc236814b0326 0x148407540898f9e) (w 0xfd4079c91d01d7 0x2240a585770af2 0x148405740898326 0x64c0448451089e)) (q (w 0x2260b3850907ca 0x2d7a057c2e50be9 0x24ec2ec414580a2 0x64e2e287508297) (w 0x1c1a0fac3e90479 0x11ae3a2875b1572 0x14963b185c50f41 0x1c4a044c1670112)))) (q (q (q (w 0x19ec39545c98276 0xe02302c79b0ea6 0x2a3c383463f8782 0x1ca2322c7590e62) (w 0x21434c464f8b8a 0x17cc1e286e08cff 0x19ec39048158bde 0x186c50e489d8e92)) (q (w 0x121c438461b882a 0x8ac5e180569257 0x186c20b494d84e2 0x239c39b461b87c2) (w 0x9f434749978e46 0x28762c1879e8d1f 0x1dd2514c57707e9 0x1ea2517c781061e))) (q (q (w 0x84c1fa4b4d8b82 0x20542f78a850dd2 0x2a1630d85ab0be6 0x17cc2f781450dc1) (w 0x2dc65c0878096bf 0x2225c0cbb70f51 0x28a2542c3e1150a 0x17cc2f786e505ce)) (q (w 0x283e50785d6972b 0x17f44f687cf1459 0x2f0e0448b811737 0xbd24a4c9490f0d) (w 0x24ac3ab4b8f971e 0x17043cf492b8eb6 0x2e144f5892a97ab 0x13fc5c0492b9786)))))) (q (q (q (q (q (w 0x2fbe044892b17d3 0x1d6438e89ef0e0d 0x2f0c5fac9eb0dfe 0x28065f780891402) (w 0x2f0c5008bb90ebd 0x2ee62808b809403 0x269a500c0891402 0x20c1f849a78862)) (q (w 0x1e0438b8bf7861e 0x28725fdc7430eea 0x2fbc3cd492b9256 0x2ee4044892b09fe) (w 0x27c4396492b8112 0x10a45fa49f18e86 0x2244958bc30c36 0x2d2250ec08917d2))) (q (q (w 0x186c2148bb991a2 0x24ac50e85050a02 0x186e5008bc30112 0x115a495c0bf1605) (w 0x48c31fc3e50c7e 0x161c238850705d2 0x17cc10988b30fd6 0x22430d87c10bee)) (q (w 0x1e603c863e8b0f 0x1b841e08b6108e2 0x17cc2c387c1172a 0x18fe30d80890bee) (w 0x18fc302c6050ec5 0x146c22945878b0e 0x146e2fb87c10ba6 0x28a231fc5c50f31)))) (q (q (q (w 0x1f0423880790426 0x2242fb85f305ce 0x1e41f2893080f3 0x1dca03cc0890bee) (w 0x1dba498c7890fa2 0x1164498877b0fb2 0x2d7c17481230a36 0x14142808a8500f2)) (q (w 0x17cc109854b0b0e 0x22430d87c10bee 0x6ac3dc8bbc80f3 0xfec43383f901fe) (w 0xf744e0846d0b56 0x1d6203cc08900f2 0x21d43834089913a 0x3fe4f586ff0eb2))) (q (q (w 0x16e228dc7e30491 0x2f4c22b458784fe 0x10941fa8123024e 0x27bc388461b87c2) (w 0x1c1237fc73b0e4e 0x5142fa47e3858a 0x227613f85b490cf 0x17cc5eb856f0c35)) (q (w 0x15e430d49318bde 0x17bc40a85f30dd2 0x20564ab87768c37 0x8a63d888930451) (w 0x1ec639788930e09 0x2d5c3d8822904ad 0x226044877a8453 0x1c74470830f0ead))))) (q (q (q (q (w 0x2ddc470c7310f63 0x8a413f84310112 0x16cc2da85f30586 0x22cc20880790bee) (w 0x84c5eb85071736 0x2263e085f70be6 0x8a639a88930e15 0xb0c5a4827f0c09)) (q (w 0x17dc04485b50be6 0x21845b0495780f2 0xeec1b687c10782 0x22430d86e1086a) (w 0x16d453389a30b66 0x255c17387f900f2 0x2e542fb85f30f82 0x2d7a1ddc5f712ae))) (q (q (w 0x2241dd81db04e2 0x22603c85f70b6a 0x1d9c3838adb0e89 0x2245ad43bb8eb6) (w 0x167c4bc83d48c37 0x20ac2ea81e912af 0x25e623884730f9e 0xeec4fe85c116e1)) (q (w 0x2e6c4bc879d08b2 0x16ca1ddc5fd0926 0x124c4bc83bb0862 0x268c07f43bb8bfa) (w 0x124c22c83bb160e 0x1e42fe8b9b0c36 0x27bc39540ff8112 0x26dc3a1461b8e2a)))) (q (q (q (w 0x18643a4479d8e2e 0x1d3a4bcc7770e16 0x3fc5c049a3964a 0x266433440898112) (w 0x19a62e2877c81ff 0x28e42e286f301fd 0x204450a8935101a 0x15bc28349358cd2)) (q (w 0x17e43f585ef156e 0x15440ba84d69403 0x202443e8625143b 0x1364514c9991156) (w 0x1d9c5008745142a 0x1d6c3b087310b7a 0x1b6c3af87590d76 0x3fa49ac9350d42))) (q (q (w 0x1a242e086c90dfa 0x2dfc4fe8511101a 0x1792533c9351166 0x3fa542c2d30ab2) (w 0x1aec36d86a10a22 0x1cc43b384871186 0x22cc53387590eb6 0x19ac1bb4935926a)) (q (w 0x54434c802f10fa 0x1a244cc83779156 0x4d425c466b910e 0x24d404487a68d13) (w 0x16c02e82fe926b 0x275616489d494cf 0x53e4ed814f0c51 0x1bba001c1ef0005))))))) (q (q (q (q (q (q (w 0xa2c2d2462988da 0x1bbe1ed88348b4b 0x342030c3df00c1 0xdc2b24835978e) (w 0x35e57b80d68acb 0x2ef24edc12b1669 0xec15a4af787ee 0x2c9623989e0856b)) (q (w 0x293259ac2130a0d 0xec4914a4d845a 0x2a9e1168aa69247 0x196a58cc04f1631) (w 0x2e7c3144005800a 0x241611689048cb7 0xf2495c2331255 0x269409941e183c2))) (q (q (w 0x2d5e0aa8bea8267 0x2cc612b80a91661 0x14c45a983971129 0xe1c27883f50416) (w 0x29a441c85ef0946 0x128e2b8883f0982 0x2d0241fc2331105 0x4ac58c4b418a86)) (q (w 0x2c5e1728b169633 0x2ec2002c05b0009 0x8dc49a4b53803a 0x2d7e1b38228926b) (w 0x2c1c5b0c9930e41 0x2dfe2fe823716be 0x2e5627f84310b21 0x22762fe85011139)))) (q (q (q (w 0xa425bfcb7f16c2 0x88c2cb42918b8a 0x124c29d85610f9e 0xa462fd8b070522) (w 0xa9443689930e01 0xa4627f8291173f 0x10d42c88501173d 0x1c7a148c47b0522)) (q (w 0x2ec623d88711326 0x2ec44cbc2a5132d 0x8dc1488b95113a 0x2d6a148c93516fe) (w 0x2c1c28083bb8776 0xa4411b89eb0bfa 0x13fc4d383ba8523 0x2e5444e87b08777))) (q (q (w 0xb943a287db0e0e 0x127c1fa8b130586 0x124c5ae47b1893a 0x1d9c2fe887508b2) (w 0xeec5d14b5d8eb2 0x17f43d88b5d0e0e 0x11ec148875b0eb2 0x14145824291926a)) (q (w 0xeec21a85b68777 0xcb459847b184ea 0x1c142038b05865e 0x20344db86cb0fc6) (w 0x1f8c3d88b9e8fc7 0x1dfc23d87890bee 0x1dca3d8c9350522 0x17143b847e390e2))))) (q (q (q (q (w 0x8ea5aec871136f 0xdde4cc82a506ee 0x21c435186df0d7a 0x16ec5ae85111186) (w 0x1ad42e283768d47 0x230c33d86cf0d3a 0xddc4c9871a86ef 0x26da1bbc5f70d46)) (q (w 0x269c43883f50dca 0x1e2421e83770bee 0x11ec24e849f0f62 0xdde49a82910efe) (w 0x1a7611b85c10f39 0x12b4094811f12b1 0x10c400e85051316 0x170443887748d47))) (q (q (w 0x27ac34e86a30f12 0x1dfc23d823706ee 0x1eba1bbc9350522 0x2a6054862b8c56) (w 0xa4614883770ec5 0xdde2fd856f0be1 0x1c4444e88e70e4d 0xb0c172874f0fb6)) (q (w 0x1d7c152879b06ee 0x1e1424f849d07ea 0x24d4148875f17aa 0x16741ce85968523) (w 0x167629d8b5a873b 0x44234ec5050b65 0x263458946a381ca 0x17e42e287a30f3b)))) (q (q (q (w 0x21043d380550ade 0xa461488765126a 0x1a1a3d8c2731601 0x136412a840702e6) (w 0x15bc4c68810926b 0x17ec5cd8a0706ee 0x2566044849d093e 0x25664ac8b9b13f9)) (q (w 0x1c0c2dd88710e65 0x1cbc33d87190faa 0x16d42828b5c8e33 0x19ec380427b84f6) (w 0x9ec42581930faa 0x64e3c4871903b6 0x64c50386e51021 0x11ec24e849f0bee))) (q (q (w 0x8ac1f2887e84f7 0x17dc0c9827b03b6 0x2d344ac808908f6 0x1d0a0c9c29112b2) (w 0x2e6c3b1427b8df2 0x64e14881930e62 0x1cec2fb81db0c7d 0x64c3af8bd50ebe)) (q (w 0xf2c25f41938522 0x1f3c50788a88c7f 0x99237cc5f913da 0x1c66376822b1182) (w 0x2ed2408c3410db9 0x212e22087cf0b96 0xa443a086f90f4d 0x80c0c442918326)))))) (q (q (q (q (q (w 0x21020c4c1bd0372 0x64e0c987650522 0x1752101c67f0475 0x11c423989ff1056) (w 0x64c148c5fd13c2 0xa5c296467f8b52 0x10c42828586852f 0x8d40778a948b0f)) (q (w 0xd461a885d28e83 0x2afa420c8fd0e55 0x1c545e487db08f6 0xeee1dd85bb0ea6) (w 0x11ec3e8854b0f81 0x21023edc7e30ee6 0x17dc3cd87db0776 0x130c50843bb8f12))) (q (q (w 0x14cc33f83ba8fb7 0x16a40c985f706a2 0x1f8e04083ec8777 0xeee33f83bb0e7d) (w 0x25ac30987cf1801 0x19fc3bf48418462 0x2e740be8bd89183 0x99413187cf06f6)) (q (w 0x8c413a896b0c26 0x4ca131c2c311a2 0x4ec37d8a0b055a 0x17942ab85870e2a) (w 0x16a40c9834304c6 0x1ea454286c70d5a 0x19fc1dd8b3f0f36 0x98c59e840684c7)))) (q (q (q (w 0x230c3d485bd0f42 0x19fc1dd88c1167e 0xb0c42088d084c7 0xe241c78ad88b0f) (w 0x161c47e81dd138a 0x1ab43d485bd0f42 0x1cac59f88c30dee 0x19fc2d4819304c6)) (q (w 0x1b3a131c8c10776 0x4d425e438f9476 0x19fc13187888777 0x4de09b84b884c7) (w 0x98e33f82630e7d 0x161e3a48bcd14ed 0x127c309c2e30be5 0x210619684d48cff))) (q (q (w 0x73a00dc01b0195 0x112414e48c1949e 0x64c3058262853b 0x15040f0460b8b52) (w 0xadc58787cf0066 0x234646b82f083c3 0x98c30585a103c1 0x20820c9c5a90326)) (q (w 0x182a131c2dd0176 0x2e420c9c1930986 0x30044ff429d853a 0x197c1a8460b8b9e) (w 0x2566212869c8cbf 0x207c14f84bb11f1 0x197c2d180ef0c16 0x2f1212fc19304be))))) (q (q (q (q (w 0x2a3c38244bb8b7a 0x2fdc389498d8e5e 0x269e2de873d0ee2 0x64c4dbc3e10525) (w 0x27c43c0425f84be 0x27f613a895293e3 0x208640083871041 0x2e3a12fc25f1701)) (q (w 0x13242658533060a 0x212613f8848940f 0xdc41b7839907ad 0x58c0a481b68733) (w 0x2a562fe8b06941f 0x167c2ca82070449 0x2afe148825e840f 0xfd24b7c96f053d))) (q (q (w 0x124c3e784410aca 0x126c24b825f0bfa 0x97e0c98abf0112 0x97e12f8abf16b5) (w 0x6ee110817d0375 0x189a2b2c42512a5 0x254e35586c50de6 0x1b843fc83c110b5)) (q (w 0x1f0432f85f30cfe 0x126404484990bee 0x16ca044c19304be 0x2242fd8ad11262) (w 0x2260c9825f0932 0x1bfa0c9c5bd16cd 0x142c2d946e190e2 0x7b40b046ff94da)))) (q (q (q (w 0x24c656a878090b7 0xa7a41ec2351079 0xef42744abf80d6 0x1b642744ad18782) (w 0x111c47744ed89da 0x342223c0d10f9e 0x1b66260890d08e2 0x11cc3dc81c90539)) (q (w 0xa7623889ff0f9e 0x1f3a0c9c1930f51 0x168c07780d1149e 0xf944774447888e) (w 0x1606109858095ab 0x1b6604486d915a9 0x13b41c387f909d5 0x243651a890c8ff3))) (q (q (w 0x1ec03e83ed1671 0x2ce251ac4ef04c2 0x99c0588bfb134e 0x137c2d688d3134f) (w 0xbc451a84fb09f2 0x27fc467896906a2 0x168c0298051088e 0x3441ca84590982)) (q (w 0x3bc22b83bd0782 0x1b6456a85a10112 0x3bc48680d0888f 0x72429f852a8db3) (w 0xc3c43a87088a7f 0x1cfc30d877e921b 0x230646082a08c37 0xa7a580c4070f11))))))))) (q (q (q (q (q (q (q (q (w 0x8d44604b0f97ca 0x83441e4b39809e 0x20f25b3cbcb16bb 0x2d9c1fa84ef0412) (w 0xe1c2c084ee96cf 0x28d4178458196ce 0x3bc5ec88c108b2 0x111c2c08053078e)) (q (w 0x2b5426085a30b42 0x9fc0c945818112 0xa8c122810b013e 0x103c4b7807b0b72) (w 0xfd425680ef0826 0x168422385810786 0x22456a84c10b46 0x64e17888c0813f))) (q (q (w 0x10640598b5513e1 0x1f3c50b87f30b56 0x168415b89ff0572 0x2b5426e84fb0982) (w 0x64c254896f0112 0x3bc26085a3088e 0x64e044809f15aa 0x25a41a885ad134d)) (q (w 0x234c3e782b9119e 0x12a422c84fb09be 0x22426084f9088e 0x12a45ec8ad50b46) (w 0xd4604f8193088e 0xd4424b8bd1107d 0x111c04f84df0326 0x27e148808915aa)))) (q (q (q (w 0x27c076812b1671 0x2242238ad50982 0x64e2bd87c0813f 0xfd2148c2e110dd) (w 0x22404f82910326 0xb842fb8a028327 0x2240c9849d07ea 0x17dc33f4193813e)) (q (w 0x1d4a0c9c09f0326 0xcf4276435184aa 0x111e2ba8af2881f 0x6aa26ec42b0d39) (w 0x17b446a44df939a 0x23c1fe457585d2 0x71c10f82148b03 0x11be1ee846e8b57))) (q (q (w 0x1c1a1ccc3410731 0x17dc4e0469d8276 0x20fe2bd88668fe7 0xbbc15981e3053d) (w 0x11b450b42ef845a 0x127424f840e90cf 0x233e1ee88f0881f 0xf74469c08f07fd)) (q (w 0x18a43f9843908da 0x25a623680d091ab 0x2e6446a89d310cd 0xbba433c3dd11aa) (w 0x233c43348d5812a 0x196c2c28a8a90cf 0x137e23687f309be 0x1d8c1a8c56b06a1))))) (q (q (q (q (w 0x15f427781630306 0x219c24e833d09be 0xcf427744df80aa 0x19422c2c57d02fe) (w 0x137e26f865b8bf2 0xf742278a3117f9 0x13b226fc46d09be 0x1543f9833d0d2a)) (q (w 0x127424f84df0982 0x29a42c7852a89db 0xcf456f83870412 0x13b420785710982) (w 0x130424e849f00aa 0x2e645fe438789be 0xe1e1ee8387081f 0x113c518849917c1))) (q (q (w 0x11b41c3849907ba 0x103e1ee840e870f 0x256a1d0c3a10bad 0x24ec51e44df854a) (w 0x6f40f6859889db 0x5740de458f8446 0x11b45e346958446 0x1e6c438878890cf)) (q (w 0xe1c23d84990ee6 0x233e1378264870f 0xe1e207865b070d 0x103e1ee83150f79) (w 0xe1c2078381142d 0x13f40da47bd893a 0x1c0c55c872e934f 0x9ac11e8a358e6e)))) (q (q (q (w 0x20f403e80690412 0xc54546823500c2 0xcc2ec82a313fe 0x1ef41708499070e) (w 0x1ef624f849d07ea 0x28f6284801f06d9 0xe041cb878b0bb1 0x12741ee8a8b13a2)) (q (w 0x58c44c8700872f 0x17ac4738215037a 0xa8c0f481eb03ca 0x14cc3a985d90ba6) (w 0xa1439f8789098e 0x9945ac828883d7 0x1c43f981eb05ca 0xd8c1b2803d0932))) (q (q (w 0x2ca41fd807701ca 0xe5c182831515ee 0x1ef41c383dd00c2 0xe2c1c284b683d7) (w 0xbd44e7891e8717 0x2ca4072803d072f 0x8bc5ef8095062a 0x12741fa838703d6)) (q (w 0x15220f5c46d093e 0x174c2eb840f03de 0xe1c0f585e708da 0xb8445841eb92d2) (w 0x103e1de88a683df 0x1f4a0f5c1eb0a49 0x137c51a45e780da 0x5f42d5446b88d6)))))) (q (q (q (q (q (w 0x42c16085eb07ea 0x148428e85d90ba6 0x28f4235806d0b4e 0x11ae3f083b500fa) (w 0x11ac4c487b905e9 0x219c4e8837b0bce 0x11b43148a8d085a 0x7ac1c387f307ba)) (q (w 0x11ae24f849d0932 0x2f8226fc2e51615 0xa140da446b88d6 0x11ae236846a8a43) (w 0x55c38d86190e01 0x13a22d5c23b018e 0x1b450f835506c6 0xe1c1ee84c10fa6))) (q (q (w 0x16c42d58ba686c7 0x1764151895d0312 0x62614284c70a66 0x85c15188a30e29) (w 0x149c28e82150bb2 0xf745c6817d08aa 0x18450882e50466 0x127c1fa857908da)) (q (w 0x16ae1c381eb093a 0x132c39f81570e55 0x16ae23583050b56 0xd9411e807d143d) (w 0x6ac15181890e7e 0xc1426385330bb2 0x1841b185ab08da 0x11ac1c387f308da)))) (q (q (q (w 0xfd42bc87410932 0xd8e0f5849d093e 0x107c1b280af0311 0x25f43e98a1f0af2) (w 0x18453a807700d6 0x11b42288aff106a 0xc140f587f307ba 0x1de1b1838708d6)) (q (w 0x18409f86a30f71 0xe1c23682f5139e 0x7ac24f8061812a 0x1dc1c3846b062a) (w 0x11b457f80608313 0xc5403b818907ba 0x1860f5838708d6 0x1b4a03bc22111e9))) (q (q (w 0x5443434189871e 0x159c27a84ee83d7 0xd9627a816686c7 0x5fc1c3c01d036d) (w 0x11ae17185f4871f 0x2b8a207c40f08ad 0x196c0304567803a 0x1734077897480c3)) (q (w 0x1cfa2d5c2e10be2 0x10243c445b1847a 0x16c403e807b0142 0x8d44b782a3046a) (w 0x6ac59b83a5089a 0x126423d83e50b56 0x82427741ab87b2 0x127424c883d067a))))) (q (q (q (q (w 0x1fc20d5c1ab05c2 0xa4a1d2c7cf0886 0xb841f283a50356 0x1e6c5e084d48357) (w 0x12640d5854b0afa 0x168c19e84f08357 0x8f41f4890c8527 0x1cfc26382a512f2)) (q (w 0x6bc56180dd039a 0x6be2878433035a 0x8540e6c1e703a1 0x14cc49d8a5d035e) (w 0x143c0bf857d08f6 0xb0410f8b50835f 0x1e2c1c0845501ca 0xa4c0d7817f0bb2))) (q (q (w 0x6ac030850f02fe 0x127424c83e50afa 0x4f4083814a835f 0x41c06e861a820f) (w 0xcf427781830506 0x15f403080230866 0x126424e8585093e 0x175c27685d2820f)) (q (w 0x41c0d785eb0297 0xd1458041078356 0x41c22c8b930ee6 0x2d1c030849908f6) (w 0x41e24c847b0356 0x55c46e83e90995 0x6be27e8aa28357 0xc7433e81ab0e56)))) (q (q (q (w 0x2c044cc8a150da2 0x1b1c35687a10e7e 0x7cc23d89a50efe 0x15f408383430932) (w 0x17143b141d180c2 0x1ec426c8752843f 0x6ac38a86250e56 0x19f409980a110fa)) (q (w 0x266420488090da2 0x1cfc3cd8b01142a 0x1b1c35687890f42 0x26940f982e10efe) (w 0x19a43ac41338a4a 0xd1653f84b68527 0x51c0a689c90f96 0x230c26c86870f5e))) (q (q (w 0x11ec099414d865e 0x744083834300c2 0xb845f341078932 0x41e3d08107043e) (w 0x41c03081930a49 0x4ce27b8584820f 0x7463ac8b610e69 0x3f401c81090c19)) (q (w 0x127c24e80dd027a 0x8c24c80610866 0x4264cb873681fb 0xa0c07e85c51775) (w 0x3f603081d111c2 0x283407e82e51625 0x41c24e83e50266 0x17ac2cb40fd8932))))))) (q (q (q (q (q (q (w 0x26040b0821503da 0x7342cc41338ade 0xa141ad82e500ee 0x4cc1c781b7134e) (w 0x15bc110817f035e 0x14cc15188ac80ef 0x2dac38e88fd0476 0x283403b8b770e62)) (q (w 0x1be408380fd06ca 0x28340834077820e 0xe741028b1281fb 0x59c2b7849d0bf2) (w 0xeea099c10700ee 0x1f2c33987af07a2 0x230c29a86d1005e 0x28e440d81f30c5e))) (q (q (w 0x26944858407065e 0x1be414981330686 0x11ec083807701fa 0xb1449a417f80c2) (w 0x1bcc3cc87610ea2 0x17e4563817f0d56 0x41c2b781f308f6 0x283a0bfc07701fa)) (q (w 0x7444382550442 0x21b43eb870d0c9e 0x1cdc3a582a5058a 0x15bc2fc86f9158e) (w 0x1843bb875b0f0a 0x59c09980fd02fe 0x1de083849900ee 0x13bc1ce835910bd)))) (q (q (q (w 0x13cc10782051062 0x1dc04483770bf6 0x127403081070ade 0x28240b1835080ef) (w 0x1d8c580831d15be 0x12642bc874108f6 0x1e7207ec0770982 0x3f4083c5790bf2)) (q (w 0xd9c49a40fd80ee 0x4ce37186a50e92 0x1cd444389d703d5 0x4ca0b3c6e30d4a) (w 0x1ddc3a087591422 0x18423d81f30932 0x103456084da82ff 0x10dc00f86dc835f))) (q (q (w 0x1bb438c850904de 0x6bc19381670ed2 0xb940bf85a30682 0x1ddc3bd87590266) (w 0x3f40f9849d08f6 0x1dc3a0849900c2 0x102419780a882cf 0x1d7c3ad8745080e)) (q (w 0x126458040a98d76 0x275c300417f88f6 0x1cbc15281af90da 0x15ac58241cd8812) (w 0x1ab43c4879b0ea6 0x14443a089a50152 0x11ec24c81f300ee 0x28440bf843d0bb6))))) (q (q (q (q (w 0x2dec0d741eb81fa 0x10243cd832f0e7e 0x4c12889a503e6 0xcb446281cc835f) (w 0x736009879b065e 0x14b415181bf0519 0x113407287b90bb2 0xb14046807b01be)) (q (w 0x85623d874f1346 0xcbc19688c50ea5 0x7340ed884b042a 0x15e440d84090142) (w 0x14443a089a50152 0x11ec24c81f300ee 0x1e24009843d0bb6 0x1cda054c49902fe))) (q (q (w 0x21a41da851d171e 0x1c43868455151e 0x58c13580a10162 0x184203878509b6) (w 0x168c2d0849908f6 0x394048811082ff 0xc645c787b90b9a 0x4fc00f881107b2)) (q (w 0x1d8c0d7826f086e 0x28413284df0a12 0x11ec24e849f0812 0xb94372884b02fe) (w 0x1d042d085a30152 0x126407e816703d6 0x12643c4807700c2 0x1d62054c077020e)))) (q (q (q (w 0xcf2072c7770266 0x83c3fc8adf09f2 0x130424f849d0932 0x111a07ec0610112) (w 0x29a2083c4c109f6 0x18404480fd0bee 0x15602a80770152 0x249403bc0610efd)) (q (w 0x172c5ee40a980aa 0x3f6260852b11da 0x101c18e8adf0a49 0x21bc10789250522) (w 0x50c443411180aa 0x11941f68309010e 0xb630f8637005a 0xa9c17c81d50519))) (q (q (w 0x1864016887c8267 0x3843b182550266 0x55430f86250c82 0x122440d8a3901ea) (w 0x10f43a9802d890a 0x38617282c303e6 0x44207ec3e501f9 0xa44054892501c2)) (q (w 0x2a22054c05510de 0x2c7a070c32d065e 0x21044624111876a 0x4fe2b787e88267) (w 0x28a203bc05500ee 0x1542fa4167942a 0xb845ae82e102ff 0xb20e6c525035f)))))) (q (q (q (q (q (w 0x38420341d5858a 0x1d8c3a984cd03aa 0x15e405786f70f36 0x15421e881b039a) (w 0x1dc05481af03e6 0x96203bc055027e 0x1e22054c40b09a6 0x1de02a8077027e)) (q (w 0x21bc2f7820b01f9 0x15409f81cd0af2 0x3f628e8a1a81c3 0xed4088880306d1) (w 0x1f3c503411190d2 0x520edc14902ba 0x76c5a441eb8166 0xd7c1ac8427036e))) (q (q (w 0x28400a8417067e 0x1d4c3eb872b04ae 0xb0c10782050f36 0x1e403b83e1129e) (w 0x7342bc80af01c2 0x6bc0298055027e 0x38602a86d880ef 0xf9402a85f50af6)) (q (w 0x52403e8346827f 0x6be18787ff07de 0x141a941cd8ee6 0x8e423282fb096a) (w 0x2e4c1f7815702b2 0x1dcc39f830f0ffe 0xb0c02a89250efe 0x1dfa002c061027e)))) (q (q (q (w 0x24940308005039a 0x15ec1fa400580aa 0x16840888842839b 0x13f41fa84b3066e) (w 0x76e03b805500c2 0xbe20ebc1d70991 0x7ce5ab80670432 0x7cc105c53703ad)) (q (w 0x6ac0b4866e83e7 0x7cc29a86d104aa 0x1f241d3853501ea 0x1ab43d087530e56) (w 0xa2c0ed86f70d8e 0xb8c002877f0686 0x154492813f0586 0x1dc0e6806100ee))) (q (q (w 0x2302002c13f05c6 0x8c42bd83f501da 0x1dc0028ab105be 0x102c360400580aa) (w 0x1d1209fc013001e 0x2d446741ab8b8a 0x1429240b58456 0x952002c055124a)) (q (w 0x26c20e6c175059a 0x1dfc47b8ab70fd6 0xfd20edc05500c2 0x7ce2fc867f0fd6) (w 0x10140a642158f36 0x27620a6c81b09b6 0x5340b98253154a 0x206c50a80a90a2e))))) (q (q (q (q (w 0x53a0a6c80909b2 0x1a1c4618147010e 0x206c26d832d080a 0x51e05386250c62) (w 0x51c2698aa90fcd 0x206c05485170a2a 0x1bdc0a6880909b2 0x1eca054c54b0fd2)) (q (w 0x55459841478dee 0x21040a38ab70586 0x136440d80a909ae 0x76c09f8a1d1012) (w 0x15403b8005042a 0x19fc3f58a608153 0x15405487530bf2 0x59c39840a980ee))) (q (q (w 0x87c37c85c50db6 0x242c40d813f09b2 0x1405481ab03b6 0x1e240f988288153) (w 0x2a603b80550152 0x1be439e8a1501fd 0x1aac36286f30f42 0x2a603080a90efa)) (q (w 0x17d207fc1e3039d 0x143ed41478a0e 0x1fac28340058152 0x115c2e582968153) (w 0xfd41be83e516c6 0x1dc23585f50bde 0x23e414e414d80aa 0x26c432f80d10c16)))) (q (q (q (w 0x53602a814d0aee 0x29c42e581c90a59 0x53e1be83e516c6 0x17ba0a6c14d0009) (w 0x1da20a7c577029e 0x4461818111060e 0x6ae16282cd0c55 0x5d426981d5080d)) (q (w 0x206c0d582550266 0x6c41b541d59012 0x90c04b87d30f72 0x13f406a80dd03a2) (w 0x13ac19e835d06c2 0x25e4266816309e2 0x130403087490eb2 0x376174811d0de2))) (q (q (w 0x4765a781b108ad 0x1a1c24281110fcd 0x25040ba817301ca 0xd043bd84cd04ae) (w 0x1d643a480dd00f2 0x22cc03086a50dc6 0x4741ba81130586 0x1dc0a682e914be)) (q (w 0x37602a800502fe 0x13f401681690e55 0x13c418e833d080e 0x10f43b184cd02c6) (w 0x213c26080551166 0xb0c45987530982 0x37402a817f029a 0x7543cd402d800a)))))))) (q (q (q (q (q (q (w 0x14440aa876301cb 0xba409f81130586 0x1402a88b300ee 0x1d4c21e85db029a) (w 0xb402a80051166 0x4ca016c17f01ba 0x1d243bd84d5065e 0x1a9437186bf0eb2)) (q (w 0x37603085710a96 0x202442081ab122d 0x44626c86db0ebe 0x1364162815501c9) (w 0x10f43a9881b0222 0x4fc2a585110bb6 0xb42b8814d01ba 0xb600280551166))) (q (q (w 0x37602a8077028d 0xfd450885a101d5 0xfd2072c05500ee 0x39406e40eb80ee) (w 0x1cd2016c005005a 0x1e2206ec759110e 0xb402a80051166 0x2d9445e8530805b)) (q (w 0x5341be85f50982 0x14016857700aa 0x7421980d681cb 0x6f403e812f04c2) (w 0x8f417d8217036a 0xa945f8814904e6 0x1cd40e880dd0452 0x93206bc7590586)))) (q (q (q (w 0x14b42e7806b15c2 0x168407e87b708ae 0x5142f782331422 0x3762bb837d0bea) (w 0x1e6c37b866b0e7d 0x3744598511087a 0x1d8c40d805500ee 0x1e2409f80551166)) (q (w 0x184072807901ae 0x15dc2fa81451166 0x140a6802d01ba 0xfaa002c05500ee) (w 0xf84070402d8406 0xf8432e4079800a 0x2adc03c852481af 0x103c00a407980aa))) (q (q (w 0x1e41f081270246 0x154002807707ea 0x1dfc3ec877280f3 0x215400a84590672) (w 0xfd40308b27024e 0x1403c88b307c2 0xcfc070c05500ee 0x3f626a875e81cb)) (q (w 0x3f426a8bab1695 0x44605b8a7c81fb 0x3f4079c3e101e5 0xfd418e80e50222) (w 0x152c03b80d707c2 0x1e402a8005129e 0x22fc4c640e581c2 0x2dc079864516be))))) (q (q (q (q (w 0xfd407288190142 0x144a7807701ae 0x2de03c805500c2 0x5418e84d50f35) (w 0x22cc1fa80b70182 0x1e4070894f0a96 0x2de02a8077000a 0x1e403088b30efd)) (q (w 0x1f9448e40e580aa 0x48c45982c31692 0x5419f811108b2 0x215407280d7024e) (w 0xfd405b80e100f2 0x15403b800507c2 0x2de19d81ea80f3 0x263206bc2570e91))) (q (q (w 0x11c417780d704ae 0x1c403480d10f9e 0xb0c030883f016e 0xcec00a80a1148e) (w 0x2bec002805500f2 0x1e400280770676 0x544db8004802b 0xf14174894e816f)) (q (w 0x1540288077016e 0x543ed8079000a 0x6fc5c38762802b 0x172c16180dd0a5a) (w 0x1edc55a814f01be 0x15dc1be86e9103e 0x1fac1f08077002a 0x1603c800500aa)))) (q (q (q (w 0x1542fb883701d5 0x5603080050112 0x20dc0c980770ae9 0x18404487c10ae2) (w 0x17dc2f9801505ce 0x161f28055000a 0x189a00ac56f158d 0x28544cc880909b2)) (q (w 0xb7c2f940559156 0x1de2bc80ae80c3 0xcfa03cc00516b5 0x101a057c5770ae2) (w 0x225c02384850652 0x2de0bc86470c96 0x37643285890bb1 0x12b206fc3a308f1))) (q (q (w 0x1e02070c4a7000a 0x16fc3d440e587de 0x1a32079c5f701d7 0x13ec2da40fd811a) (w 0x4760018a448223 0xcc2099c5bf0f25 0x117c09b41478602 0x5361ef8580826f)) (q (w 0x262c1e381a51595 0x1a405e8a1f0956 0x1ff20a7c80b0f6a 0xff40348179947e) (w 0x17f44e1417f87b6 0x11d418b41ab8a02 0xf6c0d8c06907f6 0x5fc0bc81b58842)))))) (q (q (q (q (q (w 0xf6c26e89c309f6 0xf6c0bc41bf8842 0x11b44e841798842 0x6d40bc41d1943e) (w 0x6d628284fb02f3 0x13ec210850502fd 0x26743b341b5836a 0x1e420edc99103ab)) (q (w 0x10620f5c5bd0b7e 0x5e40bf41f38166 0x22fc3b341798842 0x249c5db82038eaa) (w 0xfec02985cf05e2 0xf6c09480690956 0x85605085f70842 0x1cc52789910405))) (q (q (w 0xbaa101c0a10bee 0xfd410185cf12de 0xf404580bd00e6 0x85437780710bee) (w 0x138a039c179062a 0x6ac039847700d2 0x10842dc8275037e 0x1a450f4073836a)) (q (w 0xbc2039c42100e6 0x8d44ff866512de 0x126c03589d31702 0x10841ed8a1f03a2) (w 0x2f60bc83150bee 0xc545c089ff12e9 0x2f4255812505da 0x201419a85f70ffa)))) (q (q (q (w 0x6fc0d5807302f2 0x6d421085b904ea 0x130c5a08bb880e7 0x1b45d785a7112a) (w 0x18a423a88af00d6 0xf6c0398afd07fa 0x21240df85f70356 0x6d42dc82751026)) (q (w 0xec0b040738842 0x6c420c40bd862e 0x139c2d341b187b6 0x12ac0278227036e) (w 0xc5c01d808b00da 0x74405e81b10676 0xf6c57e84e31462 0x53c01088130356))) (q (q (w 0x17dc21085b900e6 0x22e0da8849037e 0x169c18b806d07f9 0x2d6a036c42107b6) (w 0x1ff419d84ab11ae 0xc5c1fe8069175e 0x173c03685a30982 0x53c045847508da)) (q (w 0x17dc0da85b900e6 0x1b621083db037e 0x1d32039c5a504a9 0x17043a2408b85a2) (w 0x16945d940bd8eaa 0x48c54b414f93d2 0x2c3a0d5c29f0532 0x17544158b7d0206))))) (q (q (q (q (w 0x8b42fe89e1056e 0x6d651783ea8363 0x6fe3cb85c10eb9 0x1c3a0e8c94b0f01) (w 0x143a642038b7e 0x856243847d0eaa 0x86637580050df9 0x9345be83f708f1)) (q (w 0x16fc3ba421f873e 0x13042af853e844f 0xdc0e488ec8453 0x1c3c2e387068487) (w 0x9f404682488507 0x2b72142c22d056e 0x248a086c037021a 0x25b401e8a4d00d6))) (q (q (w 0x175c1d1822d021a 0x27a086c2b70baa 0x7b40af428d88da 0x80e56d820283db) (w 0x80e10185bf0e99 0x1e0a149c98f06ae 0x16fc3c7429793ee 0x9245f28abe853b)) (q (w 0x9c41308ad7048e 0x1c3c3c78adb0e9a 0x924525822d0b7e 0x80e116820304e2) (w 0x208c03582b515b9 0x274a130c22d056e 0x34450b8bdf03c2 0x17dc04f83dd051a)))) (q (q (q (w 0x1f543aa409f821a 0x78604a824904e2 0x4ec0f087dd0f01 0x98410187970e2e) (w 0x263c142822d056e 0xa5c08685f7013e 0x78604f810d0bee 0xa7c02980711619)) (q (w 0xbb402b8be505e2 0x2545b7842100da 0x4342fb822d056e 0x15e13083e3013e) (w 0xec01b8479072d 0x27c11682b715ba 0x79c23c803280db 0x2a043bd41e78076))) (q (w 0x24143dc84c10066 0x1ac048829f03ce 0xadc02b806d00fa 0x8b41f185a7013e) (w 0x1e183c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15906611389),(2,2089179),(10,1153061708514123951),(11,145138219417609),(12,145140366901257),(13,14314997682364162973718),(15,11275534473),(16,13423018121),(17,13423149193),(22,27808430067874117751799814),(23,15089778950057228369924),(24,614090803816416128958354473145),(25,129757137559733),(26,129208120172722),(30,13691617436),(35,14942214005766452543494),(36,1369127275022581792),(37,124258908332213),(38,7859159751647963676825),(42,2089303616434660757209447435124740),(43,1121514519010959541),(48,1153061707239088311),(49,6174646297),(50,120960776315033),(51,188185324230183448801647394820),(54,1121512867998638228),(57,1144014364870107174),(59,1148547112495407279),(60,15705268410),(67,1243022086335823893),(68,136904634491092),(69,981884782848458815),(79,136903896031413),(82,124258908299445),(84,9408924967160677589166),(85,1252030385236410391),(86,1252047977422454807),(87,1148549312391217351),(90,855784546662342809),(91,16949421629795769386300731642326597636),(94,139650460467254),(99,8486466146493447602262),(104,122060556427451),(107,954863182198325270),(108,65289410679062857648423062),(110,1085498916601503932),(111,1067474622353146012),(112,122609909481630),(114,1144030862040924180),(117,17047617627),(121,141303956242523),(122,5704761373),(125,51130847698964),(126,828761849185239193),(127,128654538793125),(131,1121525515335098537),(132,963869287578779707),(134,140754199994549),(136,1153058409308160169),(138,7449796687),(142,1153043014937452725),(153,16107913343),(155,51683153649689),(158,10805821596),(159,1753095),(160,10805805208),(162,113812272791734),(163,12027664488512367419461),(165,9445813958307485270196),(166,118761551593625),(167,139650460467263),(169,3984879555028526956550),(170,507921),(173,1541591888941272553707278082113540),(179,17780513747239684460845620082591711236),(187,10846928735012546469922),(188,1121522765482598600),(189,102264782970904),(191,75264118746180303827042500),(196,12080971793),(199,4026982431),(200,918833841128644764),(201,136903896236219),(202,283749319063142433),(213,76775607935975732257636522),(215,102816484597833),(216,1121528810917241000),(217,70125372288514441674997847),(218,9371900862525074014293),(221,72846340749794557503545480),(223,139652607983706),(224,968374537346662553),(225,761933),(230,6912663599),(232,139652608196692),(234,139652607983742),(235,7248265261),(237,17047437498),(238,7315374125),(240,136901748498534),(243,65894279430757190603202716),(245,15705260159),(246,15906177189),(247,9408686257138100986029),(249,972895731106496665),(250,418881499220639797),(251,4026916903),(259,77380144848956864553386152),(261,7181156397),(266,100061934182454),(268,8456454161),(269,1148520721666203814),(270,1369121227842879528),(271,66801195201436892100182180),(274,97318457409704),(275,139651399245896),(276,1085496718316232877),(288,59929088270356),(289,1071985919098577069),(293,5704810525),(295,6936804533563641110676),(303,1144051209986597076),(304,136901949874357),(305,1121499123834855583),(308,69825901289551),(317,139650460450868),(321,119859250921496),(322,136901748498585),(326,1144051209382617275),(328,1148544913472184495),(329,9371927891823178219607),(330,9445818463006825767088),(331,139652608213078),(334,126458467967078),(341,32439150026777),(344,193141617416390632146481496068),(346,855786745685713044),(364,122106156644342787438133278),(373,139650796044470),(375,7527113854721228750996),(378,129757137698997),(393,129207381754012),(397,8486466154190028390454),(400,132506789314748),(402,60480052387913),(409,12027736546106405347394),(418,51683221217357),(419,102816485245076),(421,6107602964),(423,7248125984),(427,9371765728147973849175),(433,9408924972109151125670),(441,846777897163571221),(451,70125113921492577663877273),(453,6308864069),(454,131955087089791),(460,594281345040995349531188600968),(462,77380144857964063674138800),(464,1153042465181704379),(474,16107839691),(475,117661771563207),(477,6308888607),(488,1513254010252525640),(490,114912791199944),(491,131955422773452),(506,13825851550),(520,140204444623063),(525,1153058409979224233),(543,6107619398),(547,8671014676765800259753),(560,50033483948100),(567,999919528095285420),(583,56630956449871),(585,140753663516892),(593,1153061708111864023),(594,139652943790294),(596,139652943757487),(601,71939646596776409353797790),(605,128655075303487),(610,6715425574332261900342),(614,3959873574),(620,5838921759),(623,9408663734191960432790),(643,1148531167496429742),(646,8634067138825112166610),(652,1765455589385273416),(653,6936804533563976024149),(655,1058466322579955899),(656,5030612040896609094645088691454104),(666,7181344845),(671,8892402629447102455981),(681,117572721930475793989894150),(685,14905469169396917846062),(689,132507192090782),(690,1121514518205628585),(691,64382716246792943017574548),(692,132507192058014),(693,131953609662523),(705,126456320483430),(707,7822239234752531718228),(710,5704802333),(711,596759038582046463027678879880),(712,1148554810352271576),(713,1153051812507123899),(718,139654151905466),(733,1153058407294771353),(740,128653061865505),(744,72846525383869030970310809),(769,140204444549336),(770,1080990366889853096),(771,29139004497942),(772,1787965338231554052),(773,1157554311548870843),(775,14794631044877875544068),(776,15089787958356128956422),(777,1153061707239088287),(779,3252489),(782,14610163604140780027908),(783,14794640053176776130566),(784,14942204997467551956996),(785,1819523525804507194),(786,14351918195407746891782),(788,120411020501188),(790,3186967),(793,102266125508775),(794,3252501),(796,14462675234789779685392),(797,69825901027369),(799,14026506272),(801,46733808017433),(802,7822257255749788319766),(804,7248076835),(806,3219821),(808,140753663385813),(809,3285297),(811,1085494518957334697),(812,1058470172212977850),(816,3187015),(819,569483248557709473859642834972),(824,3285329),(829,56628808704041),(836,6308986911),(839,1121513417351692441),(840,1035927978377003071),(841,15168348341),(842,72846340749793457857699976),(843,9371981917425580884038),(844,25692219556204164975558662),(845,1245189),(846,102264782405665),(847,1474565),(856,22972025727563611546714118),(870,112161730027669),(872,7181082669),(874,1148540514956066990),(880,569506825931948192359114252361),(882,1153061708111470767),(884,1153061708111732943),(886,855784546662473897),(887,999917329072120009),(890,837761893560393765),(893,4161241113),(895,77380440014875343441166489),(965,112712626946228),(982,8191322758105713664038),(983,14462598659850004201478),(985,255039224581488759049782689796),(988,15906726044),(989,13355434071),(991,140204444598462),(992,140204444598494),(993,846777347407511660),(994,1153061708514443471),(995,188186834870868059434057252868),(997,14499483139698522718212),(998,130307900022971),(999,14832853164),(1000,60480052453449),(1001,129208120131762),(1002,51682885427225),(1003,56629010030633),(1004,6174711881),(1007,544759813722670512407171031194),(1009,50583239368729),(1013,140203907596495),(1014,1613860),(1015,981894676104298581),(1018,60480052191273),(1019,1148554810352320734),(1021,1144031961552445471),(1022,1121518367436087446),(1023,5704851492),(1024,1121496924677259414),(1026,968391031363518614),(1027,2089266474002647664524070435733508),(1028,6912925775),(1030,434181),(1031,5),(1033,1121523865061073065),(1034,7896161310237211942935),(1035,5839118368),(1037,696325),(1038,140203907670206),(1040,9187406390848056967318),(1041,104466155479194),(1042,1144036913717887150),(1043,8117540287063797637321),(1045,16175177884),(1046,1153058408301519029),(1047,12684083225),(1049,128654940790836),(1051,1153061707843354831),(1052,1153061707843297487),(1053,1148521271623344282),(1056,60480052453443),(1058,71939794188723605458084010),(1059,1148554810352296158),(1062,1153058408301502617),(1064,50583642497056),(1065,1058472920119468213),(1066,990912328639176863),(1067,139653681676340),(1068,999917328870719643),(1069,15906275493),(1070,9372067505057135509588),(1072,14832795845),(1073,140752119775435),(1074,140753663336636),(1077,7248453705),(1080,56631157776457),(1081,7315234848),(1082,50583239565337),(1083,56630956449865),(1084,69824290562080),(1085,46734143561769),(1086,14315015698961427202052),(1087,128658297209010),(1088,8781690634857973596329),(1089,968378385771675814),(1090,3557105671),(1091,3959857188),(1092,3691380767),(1093,1369127825113989160),(1094,1677901832),(1095,999917328869679127),(1096,32439284441120),(1097,34088820318233),(1098,119860459299015),(1101,17181794485),(1102,136905372278937),(1103,463918595274367001),(1104,140753260740789),(1106,3557007380),(1108,140203907711196),(1109,434221),(1110,140203907711164),(1111,14832804012),(1114,16107913402),(1115,8486466160788306116692),(1116,5704851476),(1117,72846488539936973401940144),(1118,105015844110507),(1119,3959873558),(1120,8633932013241554550938),(1121,6308929565),(1123,56629546901545),(1124,50033618231376),(1125,10134151238),(1126,71939794188730202729169068),(1128,628940944618919710928791814318),(1129,990909030104334489),(1130,7859231812540737888410),(1131,1004406083547447455),(1132,65289927183393321821347976),(1133,6308986905),(1134,3557105684),(1135,1071986469458731210),(1136,7379535397981833044026),(1137,9408839380075791401135),(1138,1080995317913796767),(1139,4026966057),(1140,60480052191267),(1141,46732801245209),(1143,15168323771),(1144,129208120131771),(1145,1941572),(1147,116560715669588),(1149,1153058408234393753),(1150,7248191529),(1151,972894631593680932),(1152,959370086871089316),(1153,119860995194939),(1154,8633923006042501120154),(1155,71032767728592055201939643),(1156,1613932),(1159,1351748),(1160,6107619350),(1161,633902376736029476273035395222),(1162,6174670873),(1164,17181802557),(1165,999917878962200774),(1168,990912328840634522),(1170,140203907670238),(1172,1153061708111864030),(1173,1035946124144730280),(1174,140203907522747),(1175,124258908332215),(1176,1144030867007455324),(1177,7932955736241568293017),(1179,1153061706769293471),(1180,119860996030548),(1182,8523251547150365376681),(1183,1153061708514156719),(1185,12818243622),(1186,119858982117430),(1187,128657491050555),(1188,1053959969072562198),(1189,119860995547220),(1190,1121522763334852776),(1192,128657088274516),(1193,579387977797812130688010534940),(1194,104466155479210),(1195,77380144848956864285180080),(1196,1153058408234557609),(1197,8117526774614707372085),(1199,8670825501939333480623),(1200,3691388975),(1201,968391031027605652),(1202,7449534511),(1203,499956188252192823),(1205,1058450378587521197),(1206,140753260478620),(1207,846779546229661850),(1208,128657088569428),(1209,1085498367852232874),(1211,1040455773703495846),(1213,9445818460807802511536),(1215,74960116246199239473037460),(1217,9408879922918737649830),(1218,8892402629447102578844),(1219,1085494517682479270),(1223,139652608213087),(1224,14631256191),(1225,3959857193),(1226,981902378591313972),(1228,696397),(1229,2251560415268433628930310223822854),(1231,17047437371),(1232,7181017129),(1234,770065),(1235,69822882502621565881204900),(1236,1153058408100192409),(1237,1022421581367271574),(1238,995415378645057725),(1239,7932955736791659724953),(1240,140201558532283),(1241,51683154042953),(1242,8117535783464170193049),(1244,69823657405502942164009110),(1245,8191327264458147291289),(1246,999917329071923353),(1247,972894631593680937),(1248,140754200256725),(1249,1153058409375523029),(1250,32947139636540034250833924),(1251,6107603017),(1252,14499559723433250127876),(1253,1085496718383702214),(1254,15906439365),(1255,13691756725),(1257,128657827389637),(1258,4027015199),(1259,3959857183),(1261,120960977461407),(1262,56628003282980),(1263,2751758353),(1264,140753663393979),(1265,8523364151435908554902),(1266,8523364151435908800665),(1267,1153058408234410137),(1269,139650057699387),(1270,140753663074477),(1271,46732801286169),(1272,9371900851532776800382),(1273,25692330236670256298983428),(1274,136901614280841),(1276,8892389116449197318345),(1277,46734143701000),(1278,1121515067961434281),(1279,13691756731),(1280,140203907596471),(1281,1153061707843092655),(1282,118478235595455469220659206),(1284,8781690634857772146863),(1285,6308864032),(1289,50583239565341),(1290,5704687645),(1292,128106796474565),(1294,58830784749615),(1295,120411020501140),(1296,8117535783464169840788),(1297,990910129817329860),(1298,6308470805),(1299,51682885574723),(1301,69823657410009292986499225),(1302,140753663393973),(1303,1144030867007455301),(1304,13624737989),(1305,8117540287063797620936),(1307,4161142809),(1309,3557105681),(1310,5030631862445380626379100524970136),(1312,8892389116999288766630),(1313,14351918200355012345862),(1316,1927017100693637863179502787624964),(1318,8744810636617776013466),(1320,50033483751449),(1321,139653681234011),(1322,140753663336629),(1323,14631256171),(1324,7859159753297432559769),(1325,1121518367436087494),(1329,210470662272369615354122518532),(1330,1724175668055703945019708720332804),(1331,491537),(1332,1153061708111863998),(1333,1085498367852429514),(1334,1153058408301404313),(1335,1153058408234295449),(1337,140744803655716),(1339,8523276326),(1340,1062978720179380399),(1341,8523224525002509721750),(1344,14831755284),(1345,569519521461118857394706301078),(1346,69825901346863),(1347,14647174204573161676866),(1350,120410819035284),(1352,50033617985561),(1353,1121523315305283753),(1354,136905372393641),(1356,60480052518991),(1357,8670825501388973662362),(1358,9445881516148173267102),(1359,4161241117),(1360,4161183773),(1362,4161183789),(1363,8892321538262712098969),(1365,71939794188730202393526444),(1366,12396639910080054624288),(1367,126456656363687),(1368,1148548761762881719),(1369,1148550411768807614),(1371,140203907596478),(1372,47832447000596),(1373,8892402629997260054577),(1374,9408807852129016660127),(1378,140203907727550),(1380,3557056532),(1381,8781690628810659405990),(1382,1148547112495603902),(1383,571995401465880107155968999574),(1384,1044962122311262411),(1385,8707854111821012697141),(1387,1040432131384615062),(1388,69825163092048),(1389,69824827285529),(1390,9187325324955051458708),(1391,1148547113099509926),(1394,1941701),(1395,1040435979809628329),(1396,995399983804268701),(1397,9740241199025571037208),(1398,122060220711095),(1399,631421964218832994419017760942),(1400,9445818463005819003055),(1402,113262516986039),(1404,140202699579566),(1409,8486331036855090610326),(1411,1153058409979240617),(1412,990910129817165977),(1416,1819487237759631392),(1418,8523364140439584522415),(1419,9408879931715770310831),(1420,1053964920902049951),(1421,140203907522741),(1422,9408879927317589729454),(1424,968391031027835033),(1425,122060220711071),(1426,1153054010456367261),(1429,58830784684070),(1430,58830784684073),(1431,72846562340430665466871964),(1433,753681),(1434,1148549310444986551),(1435,129757137699003),(1436,1053946778959995034),(1437,1144050660902011100),(1438,1080990367828598855),(1439,139654084608095),(1441,1144013272673927236),(1442,1053925884211740732),(1446,17047617595),(1449,527423211493718783650184741012),(1450,16108044415),(1453,17047568570),(1460,6936791021115222990996),(1462,846777347407716521),(1464,9371900836136794947637),(1465,8707921659766834151599),(1466,963872583362273338),(1468,824258248618221716),(1470,995395035397914781),(1473,9371900851531702845532),(1474,1144016572014461054),(1476,1747441190875791432),(1477,128657222787167),(1482,1148554810352017561),(1483,8117540287063797244057),(1488,116011228913830),(1489,8486466154190296825914),(1490,855784546461073563),(1492,57430839444746905639542934),(1494,972895731106496695),(1499,16107651199),(1503,9371981919625544007806),(1506,1053942376886517823),(1508,1080981570528149598),(1510,7822239234750920949799),(1511,614084758301793266685036757173),(1517,116560715833428),(1521,843783),(1522,11476992165),(1526,1058458075168858268),(1529,72846488485888830205403332),(1531,414377899861647385),(1532,51683221168199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2107574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c482803703cd 0xf22101c22d056e 0xa4c13188210f76 0x98e4c784a5052e) (w 0x159409981b510b9 0x253412381a11026 0x98c20182711002 0xe6c26885a70a46)) (q (w 0xa7c0f3803d072a 0x1ee40198459045a 0x1a403582030122 0x27c0f0806d00de) (w 0xa1408685f70bfa 0x109419f41a1856e 0x14446b8b23082e 0x148c13181a105e2))) (q (q (w 0xcc1ca839b0b4e 0x80c0f3803d0f72 0x244034829f12de 0xadc036806b00de) (w 0x27c2fb8285045a 0x98408681e109a2 0x1be02982f080db 0x235418b80e90732)) (q (w 0x16b42d7803b07fa 0x92456e827113ea 0x1b41ef809500ae 0x17f40f084d104c2) (w 0xadc116810d0bee 0x17c41e385f280af 0x264c392406d828a 0x4362e3876c813f)))) (q (q (q (w 0x96435c41458eae 0x3620d0c00f0022 0x26ec05c88d9023e 0x1e2c18b40d9803a) (w 0x6d613789ae823f 0x14820f0c8cd0be9 0x13044c241e7870e 0x1c8c4f7877684c3)) (q (w 0x143c142638e1a 0x9c62e085c70f1a 0x13dc149c4c11481 0xe4429442978302) (w 0x157c260853d0b32 0xe444c781b2854f 0x14a401e8b2f0726 0x235a0d9c78d0a76))) (q (q (w 0x11cc3058451046a 0x38c44a863307ca 0x1d9a071c039006e 0x1d5401e8243099a) (w 0xfd40718163052e 0xa4c274865715a2 0x13042af852b0a52 0xcf2173c4f70a76)) (q (w 0x8d42d383e30366 0xec15386330346 0x2b441fa80e305ce 0x14a432b829309d2) (w 0x157c260853b0a56 0x2c9444a40e389ee 0xf414984e90c66 0x130429585290722))))) (q (q (q (q (w 0x38c2cb82230b2a 0x38e29d855f09ee 0x10041ff83db0871 0x105c19c843a8347) (w 0x12043ba41b3883a 0xfd40c28976854f 0xba60b1894285cf 0x1e42176cbf70e1d)) (q (w 0xa8c2ea853b0b7a 0x1e4c44e870f0df6 0x279c17643018116 0x256439c876d0602) (w 0x15c22c85bf131e 0x294438b42ed8326 0xbb43cb874314de 0xbb60c98057131e))) (q (q (w 0x1c3c180c5c30e25 0x1e82181c73f10ea 0xc0a184c7930b86 0x11f43b5430394de) (w 0x16ec1f5830f0eda 0x1c3c23e870c8633 0xc0c4ca88750632 0xb8c1fa87eb0aee)) (q (w 0xbb42f785f30426 0x11ec0c9805708b2 0x1ddc208877e8427 0x1de4240847d0f02) (w 0x1b52109c1930426 0x26c441c85f31406 0x21d438742ed9072 0xc0e5c185bf0e72)))) (q (q (q (w 0x1dfc02b845905da 0xc660c9811104fe 0x12ca196c1930605 0x41c2608a690256) (w 0x41e27d85711252 0xee40d2886106d9 0xfd44c188370786 0x2ce20d2c2e305c2)) (q (w 0x17cc2bd80e1024a 0xcb408381a50be2 0x16cc13f8319086a 0x15c22c84fb0222) (w 0x246401641078efe 0x6960a983ed0a66 0x116438a88750e7d 0x69218cc77f00ae))) (q (q (w 0x1f6436f86bd1186 0x21c439b432d8b76 0x29bc196873b0e66 0x116408383190b76) (w 0x41e3bf821300ae 0x7442088a6f0605 0x1f5438543038822 0x2a543a4889d0eee)) (q (w 0x15c10981070606 0x41a18cc19308b2 0xf4c4ff432d913a 0x14ec2b085d50b2a) (w 0x16cc21a8301065f 0x1f5438785bf16e2 0x20ca180c19308b2 0x1d0c2c88435065e)))))) (q (q (q (q (q (w 0xc04381873915b6 0x1c32180c19300ae 0x15c180873710ea 0x2a5419684c508b2) (w 0x84c08383030a02 0xc640c9845900ae 0x41c2fe80f2820f 0x84c09987968427)) (q (w 0x64c08385fd0bee 0x84e438876c820f 0xa7c14c812305e1 0x89e113876c85e3) (w 0xc060c980eb0f25 0x1d5a181c5f70bfa 0x11d44f043198b8e 0x2a6a196c9ff0bfa))) (q (q (w 0x8b414f432f85b6 0x79e28181e68663 0x1d9a037c05100dd 0x20bc12443378b8a) (w 0xb0c05880690e2e 0x8cc1368ad715ce 0xd6c42d859886a3 0xfd411081bb134e)) (q (w 0x60427b84ef130e 0x163c0b081b88377 0x2c40dd83b70042 0x49c2b484ef017e) (w 0x60427b893d14f6 0x166419d83d4824f 0x216c0d4803b1176 0x28da0b0c4f702c2)))) (q (q (q (w 0x13bc0b081b7042e 0xb0c0c084f70ad2 0x49c13987170042 0x2d6a010c3510466) (w 0x8614b802105ba 0x5863d282dd066d 0xfd416d88930ecd 0x604010898702c2)) (q (w 0x9cc38b8743052e 0xb0c1198351024e 0x2fc465878c8043 0x2ec2b484ef063a) (w 0x13dc119802104d6 0xf1c07040218302 0x49e00284788177 0x5862e989ad0ba9))) (q (q (w 0x265424380050e85 0x24dc1fa41a98e6e 0x17520dbc6e90dca 0x1c7206fc5d701be) (w 0x16f439441b98b8e 0x41c20d82c08377 0xec23a839b040e 0x1e2103c5fd021e)) (q (w 0x584002825f1396 0x167c4ab842b06b2 0x81c01e89ff03d2 0x174c2ea810f0b66) (w 0x12443c740798bfa 0x251c3b042078f0a 0x14ec02b822194ae 0x97e03c85470f9e))))) (q (q (q (q (w 0x88219bc1eb1261 0x7ac5c1433b8a76 0x22bc3e784590862 0x14ec2fe85b30a8e) (w 0x22bc3e78459066e 0x1e429d825f0a8e 0x8840e78ae8866f 0xd464bd87ea839f)) (q (w 0x8820e7c12b039d 0x17f40e785f305c6 0xe742b783f50f9e 0x1e42a3853b1056) (w 0x73e2fe833706a2 0xc140883b0441 0x14ec41581030f9e 0x15bc3fb40038a8e))) (q (q (w 0xa1a8c3f501c2 0x1e419b81cf172a 0xe12f85fd0b6a 0x73e2f8812b0bdd) (w 0x14ec00181070441 0x1e42a388af0f9e 0x7ac52987968007 0x41c583806c84bf)) (q (w 0x73c10280e1044a 0xcdc20885f10bde 0x17f445780030b16 0x882001c0790a8e) (w 0x1e429d8205800a 0x16742fe800313c2 0x1e42fe800313c2 0x1e61028b5a8007)))) (q (q (q (w 0x2192102c2630e6d 0x882131c5fd065a 0x1b41a881cf0ac2 0x17f4328808880db) (w 0x1e3a196c00309e6 0x21c408443378b8e 0x14045d1810d066e 0xcb400184f309fe)) (q (w 0x278422c87d8821b 0x6921acc5fd021a 0x1ccc36f81a5942a 0xc27f83590d7a) (w 0x17f408689e108b2 0xc27984ff116e 0x231c0dc8724821b 0xcb40868263064e))) (q (q (w 0x1d320dcc0030a02 0x6e41acc7450b8e 0x6e60868263065a 0xcb40dc83370ebd) (w 0x434131800309e6 0x6e4084875a8373 0x43413180030a02 0x13fc0868263028a)) (q (w 0x1dd2084c32d0006 0x1c7c3a3876f0c76 0x1f5c2df8724821b 0xcb4001850105a2) (w 0xcde5178b428373 0x13fc0dc8bbf04c6 0x140427981090822 0x1f642c341b98006))))))) (q (q (q (q (q (q (w 0x17f44f0826308b2 0x1d5405e80030a02 0x13cc27f810d0372 0x42420880030a02) (w 0x13cc196829c817b 0x104405e879f0006 0x2f600184f30212 0xfec1fe84751431)) (q (w 0x11ec3fe891b019e 0x17f447d85b7017a 0x2192067c42f0006 0x18ec3cb4109823e) (w 0x436392874d0f1e 0x6e6392887b0e71 0x14040dc85bf066d 0xf9c196800309fe))) (q (q (w 0xa762df89f08373 0x6e402b89c7037d 0x13fc1968227065a 0xcb40a241b98006) (w 0x1cca0dfc00309fe 0x1c240df81b114a2 0x13fc196876d0a02 0x4a454e42278006)) (q (w 0x9dc11882df04ca 0x11f405e812980c2 0x1db428085fd0362 0x13fc208876b065a) (w 0x2cd405a43378006 0xe6c2cd856d06a2 0x542e8822502c2 0xcb400185010456)))) (q (q (q (w 0x27b4516827d0822 0xcdc18c40b58bfa 0xc27f876d044e 0x1b2113c1b9065a) (w 0xf9c19685fd016a 0x88205ac1b90822 0xcb405e847b108e 0x17543c581608443)) (q (w 0x2d419d832d0bfa 0xd4205ac3e7065a 0x11ec55987eb05c6 0x2d40d88129017a) (w 0x104400185010bfa 0x11ec37040b58372 0x8142db828100c2 0x14042fe81b1086a))) (q (q (w 0xf9c00184ff09e6 0x2d411381b90822 0x20b437082048253 0x13cc280847b086a) (w 0x10441f3800309fe 0x6e42fe80b5044e 0x2d40548ab2816b 0x6e400185fd002a)) (q (w 0x6e4208812900da 0x1d6a036c32d0bfa 0xcb4141889f04e2 0xc27984ff02f2) (w 0xc27f832d028a 0xcb449c832d06b2 0x8843cf40a980da 0x5e405e8207016b))))) (q (q (q (q (w 0x13fc27980a90ef6 0x2a6036832d0006 0x96440a84110539 0x1de43bd8749179a) (w 0x13cc28080a904c6 0x2a6036832d0006 0x15c036832d1271 0x17f452a40578152)) (q (w 0x17f452a80568253 0x81c05e40578152 0x15c19685010d1e 0x1b400184f30ef6) (w 0x15c1ed80ce8153 0x1a3c05480b4819f 0x98c02b8501019e 0x1b400184f30ef6))) (q (q (w 0x2d619388c68153 0x1ddc20885870f01 0x1da43908749016a 0x1b400184ff0a02) (w 0x124408640b58152 0x1f442a587c103aa 0x98c054832d018e 0x1a3c05e847b09e6)) (q (w 0xc2808057019e 0x2d41318145016a 0x15e196800309fe 0x4a42e3809f0e71) (w 0x240c19680030a02 0x1d6a04fc06d065a 0x27c3ae875f10ee 0xcb400184f3037e)))) (q (q (q (w 0x1dec43b8776813f 0x27c13187690ef2 0xcb400184ff09e6 0x98c0e8409f80da) (w 0x27c208806d065a 0x1084084817e8153 0xc27f84f31272 0x17f404f806d065a)) (q (w 0x252c42e40038152 0x1044001882d0842 0xcb42fe809f0806 0x382001c05700da) (w 0x29a4494812b0cb2 0x17dc17640578982 0x15dc2bc83f480db 0x2a625087c4813f))) (q (q (w 0xc2205ac17b0e2d 0x1c415040bd8006 0x15fc489820d018f 0x1842f883c711ca) (w 0x442067c23105be 0x2154460410984fe 0x34449084a9095a 0xf7400280ef046a)) (q (w 0x2d6c0c9828d0842 0xa3428680bd000a 0x145ad819307ba 0x9fc549410d817a) (w 0x8543a54111885e 0x4ae16887428253 0x2eda0a2c56909dd 0x5861f187a911de)))))) (q (q (q (q (q (w 0x5860b084c10219 0x22d20bcc0b313c5 0x1b60b0800500da 0x15c0e782e105cd) (w 0x13042b88a691252 0x22d40868a6905be 0x17dc084800500da 0x1ea41808bb680db)) (q (w 0x264189410980da 0x10bc086846d143e 0x239c151813302c3 0x1dfc088872b0f52) (w 0x444347406d80da 0xf9c03641118e7e 0xe32036c1090222 0x1e4c3148161062a))) (q (q (w 0x10c42fb87a90b7e 0x175c23b896c8213 0x1f3445785d28223 0x2f4099c1110572) (w 0x4242dd89c10c0a 0x2c458140bd80da 0x1ea45db82310213 0x9dc4d489fd0bee)) (q (w 0x2f6218806d017a 0x2d320b0c4311099 0xa143b181610bee 0x224079879282c3) (w 0x692079c06d017a 0x2243c980f308b6 0x58439f80bd0efe 0x2f603686f70d8e)))) (q (q (q (w 0x1e4a079c09b16f1 0x1b42854161800a 0x17dc536417b817a 0x10bc2df87a902f6) (w 0x16fc30187a882f7 0x287a0bdc17b085e 0x10bc0bd8793011e 0x2f42fb86fe82f7)) (q (w 0x2243c980eb00da 0x1e22075c06d02f6 0x1e4c075842910ee 0x2f43b9817b0112) (w 0xc22036c06d0f36 0x25942f24089800a 0x58459f40bd85ae 0x12ca075c40308fa))) (q (q (w 0x58622383f50ae6 0x1da095c12b0e5d 0x1de029804f01c2 0x237a0bdc45b0d11) (w 0x8ac0da417f8ae2 0x6c6118832e834b 0x2ce20dac55f04c1 0x94403941b981d2)) (q (w 0x6fe00187a880e7 0x366139842701b1 0x1d9a0e8c0f707e1 0x8cc13541d58b7e) (w 0x23cc59d42058302 0x81e23685a9060a 0x442106c46d1675 0x8343dc810b0bfe))))) (q (q (q (q (w 0x2d6c2d48207151a 0x1d8a103c9910bb6 0x474450420d8006 0x12341dd411d8222) (w 0x88604a83fe842b 0x128c02b422787be 0x96618e843e80af 0x9861f68a6507d5)) (q (w 0xac2131c39f062d 0x9c625b84b90712 0x5120f9c3e303e5 0x9bc52c414585ba) (w 0x136c0ff84d484ef 0x17c41708af884fb 0x31425c427f8bde 0x1f7a140c47d1222))) (q (q (w 0xefc1fa40ed81da 0x3b44b7845108aa 0xfd44ed890681db 0x3bc0d884551242) (w 0x3461ee892f01a2 0xa42131c26307f9 0xa0e029804f01c2 0xdfa142caf50531)) (q (w 0xa36295852f0782 0x3b2148c1e50a59 0xf9407784550a3e 0xa6623685d881db) (w 0x5ea14ec5930ba5 0x153c3fa417b8906 0x70455789ae8543 0x2ab425c42b18456)))) (q (q (q (w 0xb9e26089f885af 0x21ac36f84f50ded 0x1b2c04d86e30482 0x62c0c4805b019a) (w 0x90603e89df00b2 0x934176c2a314cd 0x524120822f0603 0x9060c5818913be)) (q (w 0xa4a184c5c1037d 0x17402c819902c6 0x622120c6f70482 0x170c10c41898316) (w 0x9bc36b815505a2 0x33436582ed048e 0x9044a9805900b6 0xa40208025007e))) (q (q (w 0xc0403e80270086 0x5244ef42938312 0x8b403c42938526 0x6260c482930482) (w 0x1b2a0b6c16d0dad 0x91c03e826f019a 0x16c53382a3049a 0x277c0a4822b00b2)) (q (w 0x28ec0cc816d0da6 0x624333805d00b2 0x9c02180250052 0x922012c03f0082) (w 0x16c066807d05da 0x94367826d00b2 0x862013c6cb0456 0xfe23e8029890e)))))))) (q (q (q (q (q (q (q (w 0x1b8c37388c90051 0xa8c1618277034a 0x17c25e8a6705fa 0x9c115805d00b6) (w 0x10741aa89cc804f 0xf6c1ff83fb0bb2 0x33405080830dc6 0x24cc03586cb0196)) (q (w 0xb0c36d82310536 0xbf422c82a3054a 0xfc3738b3314ce 0x16402d89a508f6) (w 0x1b4c01286cf00ba 0xb440aa4025804e 0x2ada012c0250dae 0xb0c4d2802788f6))) (q (q (w 0x1bdc02e805b05fa 0x1792012c0250dfa 0x2be4515402992ce 0x10601d8632807f) (w 0x10e3c980030f29 0x13c028828505e1 0x16e074829a80b3 0x170435d405d85c6)) (q (w 0x34007888c80bf 0x5600a8af8801f 0x32e19c842703e5 0x27ea0aac00f0d65) (w 0x32c35e800d0026 0x1afc5f186c3027e 0x2e409f401382aa 0x8c402f416d82aa)))) (q (q (q (w 0x3c359827314f6 0x3e5f186c302da 0x65c35b814901e5 0x4c008800d110a) (w 0x360aa800f0d6a 0x108c4de8b17007d 0x5545f186c30026 0xf7c09f800d0d92)) (q (w 0x1d9a006c1a10026 0x226c0f5400f8b8e 0x5a40ba87268023 0xfe21384148027) (w 0x17e27e84c102c1 0x3ce2cd8af10449 0x21f209fc0250f65 0x943e54155804a))) (q (q (w 0x5a6012861c82c3 0x1882017c025005d 0x94307416d804a 0x3401280468313) (w 0x34012861e808f 0x340128610832f 0x9400686248333 0x3401287ae8343)) (q (w 0x7ce006860883d7 0x86600680251409 0x89600680251335 0x2922120c0251391) (w 0x9431c4293804a 0x940068a4285db 0x3401286988603 0x3401286b08633))))) (q (q (q (q (w 0x19e0128066864f 0xcb600680250aa5 0xcbe0068025100d 0x54a19bc02513e5) (w 0x59a0a9c025001a 0x27120b3c00d004a 0x9402a4339804a 0x340164055801a)) (q (w 0x943e3402d804a 0x940ad433b801a 0x3401280b682b7 0x340128a62816f) (w 0x94006826086a3 0x34012827084c3 0x960d08154801b 0x422138c5bf037d))) (q (q (w 0x426119815d04de 0x1aaa1acc4d70f3d 0xd6e35786a90a9a 0x9ac13684e5030d) (w 0x29605289ab0bea 0x19a1aec3151445 0xb94283435f83b2 0x11c32a821c86c3)) (q (w 0x6e180801a86cb 0x22ba075c0eb0f11 0x1ee21b3c5d903e2 0xfea1b4c5cb172e) (w 0x9e4127436b812a 0x9de1158276849f 0x1bba1b6c3db1441 0x7b412643758942)))) (q (q (q (w 0xa4614888cc86ef 0x386029804f01c1 0xbc2021c5a90085 0x52426742f197ca) (w 0xe1e042833a8703 0xe3602782e31181 0x270c57c84e114b5 0x181c0b0438f8afa)) (q (w 0x24ba1c8c1eb0142 0x6845c443938982 0xe660cc8672872f 0x5021cdc31108c1) (w 0x2b4419e4105820a 0x75e0ee81d68283 0x195206cc3e301b1 0x15e457c433d808e))) (q (q (w 0x37c0818202873b 0x218c5b940df856e 0x14ec2b081cf07ea 0x2be430941cf800a) (w 0x2a6054893f07ea 0xefc296828f0ba9 0xfd42b6853b0fd6 0x1faa101c2e305c2)) (q (w 0x8ac3e9428f852a 0xb860018752852b 0x131a171ca730991 0x264c3a24307860e) (w 0x2c6c2fc81330e5e 0x1ba40e785f0873f 0x73e2b085f90266 0x1d4a1cfc39f0ea5)))))) (q (q (q (q (q (w 0x22a43a943a58a76 0x4ec4288459074a 0x143a587050e9a 0x73c3a943a5883e) (w 0x73e17083a50872 0x130427484f70ea5 0x10fc18d831d0ae2 0x4a4002874d0e96)) (q (w 0x1c6c0e7842d0846 0x144a24129873e 0xb62094c1290ea2 0x8d407641cf808e) (w 0xf7c1b540ed88da 0xc54049803c85b3 0x24e1ef83f907f6 0xb8623d846f131d))) (q (q (w 0x92e1f7824b010d 0x9a08dc11b0811 0x2c6405d402785be 0x2b1416f8ab70177) (w 0x17143c8431b85be 0xbe410b828f0a76 0xb0c2fc875d054a 0x140c3f7436b86c2)) (q (w 0x9bc2e8859501e6 0x28b422c88db0e1e 0x2c6c4f6822b0ef2 0x17b41dc836b0e72) (w 0x3ce2fc8a0106c2 0x3cc2f8856100f1 0x79c10940f38bf2 0x7dc10b8725016e)))) (q (q (q (w 0x5240b18143031a 0x275444384cd05f2 0x1d3416286a70f06 0x2de02182a5046e) (w 0x2b410e86530c79 0x224c0c681f70287 0x133445f8aa505f2 0x1e5c079874d058a)) (q (w 0xa9444385c113ae 0x32c3c741e78eba 0x79e20181e68427 0x2dc2e080f30f2d) (w 0xbe205bc75d03ce 0x1f5c2428aa506ca 0x1e3c162818f039a 0x76c50089250e9a))) (q (q (w 0x1d7415280b708f6 0x2244500874c81e7 0x634062814283cf 0x22fc55282f903ee) (w 0x63c443823d099a 0x28043a682c501e6 0x1e4c152828b03ce 0x31423d80b6818b)) (q (w 0xa2c0ed87930516 0x8445d281b0816f 0x192412a40c58462 0x50e16781ea81e7) (w 0x1e20c6c0a30341 0x45c08d418f856e 0x46e18283ee822f 0x28e09880a30191))))) (q (q (q (q (w 0xe32098c3e310a5 0x216419841e7824a 0x84629383bf077a 0xb1624a81970cf1) (w 0x1de2167c47b1235 0xd9622c88af04c2 0x15842fc82030be1 0xdae46181528407)) (q (w 0x176442281c9115d 0x6417b819a871b 0xbea00cc7d905ae 0x92a0cdc135022e) (w 0x92e0b483510c6a 0x96a162c3ab0589 0x18b40d080ad03fe 0x21c07b8a9e83ff))) (q (q (w 0x9aa0ffc1ff0c62 0x1f4c0dc80bf159e 0xea400641b98462 0x146217bc4b7080e) (w 0x2c6c3c9439f82c2 0x23cc01981db074b 0x2541ef83ff060a 0x1e0c4c782f6876f)) (q (w 0xdfc10884c913ba 0x158c26089730f1e 0x574091828d0e4a 0x7243dc85ff0292) (w 0x441a382b505de 0xe943cb81db04be 0x11641ef80430d4e 0x74c23a89cf08ee)))) (q (q (q (w 0xa3604a83b7115e 0xad614683ed0ef1 0x1e4a158c26f0561 0xede2eb83a58bf2) (w 0xadc03c83a51135 0x1f415a8459076e 0x273c2a08078856b 0x2a0401943a5856e)) (q (w 0x97c00885ff0a76 0x1f415a879703b6 0xad6021828d0ef2 0xd7e51b835f05f5) (w 0x236c25f85e1070a 0x9bc387813b0102 0xfb44cf82370d4e 0xadc116824907d6))) (q (q (w 0x14ec0198459056a 0x97c3cb80110bfe 0x10c146877903b6 0x1e3c53c82f0870b) (w 0x14ec0ed87250fae 0x1e5c045874d04be 0x122c0ec839e85e3 0x266425f82fb05fa)) (q (w 0x4ec04088db0fb2 0x22c1788b690e1e 0xcc22c83ed070a 0xadc1a385ff0a76) (w 0x76c12f8011045a 0xa343bc86a70f2e 0x1e2008c2b50086 0x17e444d8a2d01be))))))) (q (q (q (q (q (q (w 0x463c98011051a 0x12e40aa80f91149 0xba41b140df9416 0x13640b3878f103a) (w 0x1a9c18e831b0e9a 0x24b43bc82030f22 0x1e4c2fc80a90f06 0x4439c80b70eba)) (q (w 0x1d340b3878e81f3 0x46423d8027124a 0x1e44353840b080e 0x1e0c49687790406) (w 0x1d743c985f90152 0x9e0088739016e 0x1b441f78151070d 0x1db418787ff063e))) (q (q (w 0x1e0c4cc802701f2 0x80c3bc80a90f22 0x1a9c3c9892d0bf2 0x4439c80b70eba) (w 0x1ffc0ef8338804f 0x3e650a899910d6 0xb541698879008d 0x14e455081390d02)) (q (w 0x108c16741198672 0xd343878783063a 0xf3c48a8ad9096e 0x131c0ac81190386) (w 0x16f407c87790996 0x1a9c00887390f2e 0x88c0f84159804e 0x5240edc72503b3)))) (q (q (q (w 0x7242e784c911fa 0x5641828ad3115e 0xf7c09985ff0a76 0x1e5c2de80f90ef2) (w 0x1ce405b875d0d4e 0x9c12f80430022 0x77c0e9811883bf 0xc141868ad3115e)) (q (w 0x4cc2ff853b02b2 0x1a9c07c877907be 0x1ce402180b70eba 0x1e5c2de825f0022) (w 0x17845124119804e 0x5661578aa1047a 0x6843c782690f05 0x22c169829701b2))) (q (q (w 0x4d4013825f0f2e 0x1d320efc13b0e1e 0x8740de896104e6 0x740ef82f9042e) (w 0x1240a4813b0e1e 0x140c00887390476 0x84c4c741bd8e4a 0x9c3cb80bd039a)) (q (w 0x1e3c4c78a8483bf 0x77c3a6829701b2 0x77e013825f0f2e 0x4542ab82130f05) (w 0x9c3cb848b0bca 0xe7c10a81a0822b 0x5543b681df022a 0x9c3cb81590d4e))))) (q (q (q (q (w 0xb5a08ac0110e72 0x7c609d833708d2 0x68406c88170f05 0x45416a808b05e6) (w 0x6f40f8870f03be 0x195433986770e4a 0x5540b6802f11fa 0x5642de86a70672)) (q (w 0x4439c80270f2e 0x76a045c1190eda 0x72429d814902ae 0x4439c80b70eba) (w 0x1c3a08ac02704be 0x107c216898f11b6 0x22bc08a88ff004e 0x1de41ef85d908b2))) (q (q (w 0x22c1c1899913fe 0x97c05b875d0a76 0x22ac08c876d004e 0x1ce2045c0110e72) (w 0x9c2ff801105c6 0x1a9c1b241158086 0x175c00887391156 0x2dc3ae85430f9a)) (q (w 0x17fc12f80110e72 0x2cea08cc043004e 0x6f60a8826108b2 0x4640de81330ef1) (w 0x22c2ff811502a2 0x2dc3ae86a71156 0x4439c802704be 0x22bc04940118086)))) (q (q (q (w 0x22e0e481d88087 0x6fc3d540938572 0x4561068764816f 0x33e00185f7019d) (w 0x86c08cc2710021 0x6f613a81930302 0x33a0dfc1930231 0x6fc067c5f7053a)) (q (w 0x9c2083c107037a 0x6f60c9801105be 0x440de8a6904e1 0x169a0dfc3030326) (w 0x8c4063852300ea 0xb6c06240c784d6 0x61c0de80c6818b 0x6fc0838231018a))) (q (q (w 0x64c3df8118818b 0x182062c0c5037a 0x31408640618bee 0x4cc1c780ba818b) (w 0x17dc3df8061019e 0x2ee08c82df018a 0x79c15c81ef07e9 0x1844578133078e)) (q (w 0x8c405d85f70f7e 0x18608c82df018a 0x184086846d01a1 0x3b408c4061818a) (w 0x2ec2fb81328177 0xe8c1ca852c8177 0x31e2bb89b0818b 0x1b6075806d1791)))))) (q (q (q (q (q (w 0x1b2016c02d07d9 0x17ca001c0610006 0x17dc13f80c7073a 0x64c008800304e2) (w 0x832001c10d0176 0x1401380030b8e 0x142e3802680c3 0x834030830880db)) (q (w 0x168c07e40038006 0x2ee002802680c3 0x11b4182890f043d 0x8b45848b21056e) (w 0x3a45a98b42818f 0xf6c059831700f6 0xc1423b8475018e 0x8d438b836d12c6))) (q (q (w 0x22bc049825e8167 0x52415182990bb2 0x8fc11e882b0e5a 0x2cc03e809911ba) (w 0x1ea438b80c70e86 0x12ac54184168127 0xfd416d826b0306 0x8c403d80ef01d2)) (q (w 0x71419840b387b6 0x66434540c78566 0x8d402d40cf8aba 0x17c41ca88cc80b7) (w 0x27b42ea88a1139e 0x14ec2fc82030ac2 0xa3c431897281a3 0x43c16081e903ca)))) (q (q (q (w 0x14ec1018561000a 0x22b42fc849301a2 0x17ac4af40d18a76 0x50427440e995f2) (w 0xfe19a803e81db 0xf7c04a826305b1 0x41e0ee833881fb 0x1422086c4c1067d)) (q (w 0xc287410f8006 0x506001843a8233 0x1e9a0c9c0030871 0xc3d141bd8006) (w 0x71600185fe837f 0xa1a0ecc0030511 0xc01841db8006 0x7760018bce8063))) (q (q (w 0x6ca0efc0031479 0xc4bf41b38006 0xe00181a283cb 0x4ec25e8abb05fd) (w 0x4562e081148347 0x99a0f3c5a31629 0x29ea0f4c0b904e6 0x114c00841f18466)) (q (w 0x83622780108407 0x9a0f8c0b903e1 0x38a002c0050b86 0x11d41ae402781a2) (w 0x7c613981f081c7 0xfa109c2310509 0xec177403f8942 0x26004815a842b))))) (q (q (q (q (w 0xe1a0adc00b06a1 0x203c0b34007800e 0x85e1ee801082cf 0x4210dc3e10021) (w 0xdec008421f87ca 0x8fe24b80108447 0x4212fc37d0021 0x11c400842638936)) (q (w 0x9c6236801084d3 0x42139c4450021 0x39c00842758896 0xa16224801081cf) (w 0x42143c4730021 0x3bc00842898882 0xa36228801081df 0x3c2008c4550021))) (q (q (w 0x10f41bf40f1887a 0xa6621e8478851f 0x692157c43d0955 0x2ea0d2c1c1041e) (w 0x153c192420f9066 0xad60fb8b2a8567 0x562fc80151401 0x27fc02185430719)) (q (w 0xdd4071841f1362 0x83c068873e8087 0x1a4c01b8126841f 0x2b341bc88bd05ea) (w 0x15c4295817f077e 0x1045d041278982 0x169c0938361051e 0x14ac0bf822b0176)))) (q (q (q (w 0x182020c4c10ae2 0x8ac13780b114f6 0x2c619a841c80c3 0x784158808d049d) (w 0xcd41de81410522 0x2ac405f841d082e 0x2be41f185f506c2 0x9941368186824f)) (q (w 0x27c2f48abd0182 0x3060db822b024e 0xef4078803703c1 0x48c1b082df0bd2) (w 0x2fc03d80a5083a 0x6dc06083db012a 0xde57c822b0176 0x1ea052c13b0e29))) (q (q (w 0xe5407885d9048a 0x2554296828f0072 0x2fc495826b0412 0x8ac05d857907c6) (w 0xb94376804f00a6 0x34c0cf8186809f 0x1f40508b7904ce 0x9bc11583ed0812)) (q (w 0x1600281be80a7 0x9609c81350049 0x30646080e10519 0x2da069c02505f5) (w 0x10b441341278b7a 0x274c035828c8283 0x67e0358010830f 0x1f8a0f0c12501e1))))))))) (q (q (q (q (q (q (q (q (w 0x8fc1fa424588ce 0x1a40d9823f84c6 0x3bc10a80c7011a 0xcc1438269007a) (w 0x9b45f240c78436 0x208c0358249049a 0x3fa132c2b712aa 0x49a07fc33112de)) (q (w 0x26d2002c1bf000a 0x2be420e412787b6 0x6fe11980bf09be 0xa32090c12104d5) (w 0x39c008426781de 0xac6111820c8523 0x9c2160c25f0a51 0x88c01e42cf8b7e))) (q (q (w 0xb8e294853f05b3 0xb0216cc2d90a51 0x80a160c4c10ae6 0x256c42b41238246) (w 0xe9410383a1053a 0x7142eb85d30546 0xb9613882170bb6 0x62623481890ce9)) (q (w 0x1762172c5bf05c9 0xf445783fb0216 0xb340a142e98a92 0x41e35581068287) (w 0x25ca127c2bd049d 0x273411042ef8ac6 0x2be458e8aee8443 0xbc61ba81ef1362)))) (q (q (q (w 0x14ec16780330229 0x1658d80b7000a 0x2de0bf857101d9 0x6f2076c3171641) (w 0x16fc10b4005800a 0x6f60e285d682ff 0x2cc03d81e1082d 0x2545d680bf066a)) (q (w 0xda059c22b083e 0x8ac01a8037809e 0x89e18a8226809f 0x14cc1ef890903b9) (w 0xf6c11041dd8bb2 0x17620eec5d903ba 0x12043c6422195ca 0x5740f242f388fa))) (q (q (w 0x4fc26d415d849a 0x4ec48a80cd0692 0xa9c38b87550f3e 0x1a6c240848308fe) (w 0x9c42df8a52819b 0x2c6c04441e583ba 0x3f20f2c1e5054f 0x8bc0ae40fd8326)) (q (w 0x77417cc095115e 0x84c10882ee8607 0x432109c22b00b2 0x784078841d00a2) (w 0x2fc03d821300a3 0x8ac126869303c6 0x9c404a80fd0606 0x71445783df08ee))))) (q (q (q (q (w 0x3c60f2811d03ba 0x164037828f05dd 0x1be116896b0392 0x1bc086c5bf001d) (w 0x9c40e280f104ee 0x22bc0f2811d08ea 0x13c07e406f83ba 0x77445785430606)) (q (w 0x1e22078c06f03ca 0x954009800d08fa 0x4a426484cb0016 0xb0c03883a701aa) (w 0x7bc10a813d07ea 0x9c422c805d12d6 0x8c13b81d308ee 0x11d4076809b049e))) (q (q (w 0x1bc0f287d31636 0x3c4026814907be 0x1f4c30281dd115e 0x26c127827707be) (w 0x2c6c0f288af01e2 0x1812006c1dd00de 0x342d1822d016e 0x9dc12780ed0232)) (q (w 0x1bc58d80f10136 0x22bc23a81e50a86 0x61c1fc400d83ba 0x12da009c217033e) (w 0xb943d4402385e6 0x6f441585d880df 0x1c5c17988da80e3 0x274c14640b78b7e)))) (q (q (q (w 0x13bc43f40d58022 0x93412481db033a 0xfec1ff8355045e 0xc8429987c307be) (w 0x2540de85d901ba 0x116405b40dd801a 0xaba076c0dd04e2 0x105c03d8335024a)) (q (w 0x8bc0ae80bf100a 0x22bc1ef80ed083e 0x3404a80dd04e2 0xb0c4aa814e81bb) (w 0xf7c3f683fc81db 0x10b4117804d0292 0x3406e804d8136 0xe04126409b854e))) (q (q (w 0xf7c1ff8305045e 0xc4c04e85d90a66 0x27c121409d8136 0x27206ec22d00ba) (w 0x2cc05b40f185f2 0x11dc1388459001a 0x2ce04e80f107be 0xed405bc5770a59)) (q (w 0xef405b411987ae 0xfcc1b840b78682 0x78c08c80b703be 0x2c6c027810f1202) (w 0x2db43e9801f0166 0xf7c2e580f10456 0x3404e88af08ea 0x34026809b023a)))))) (q (q (q (q (q (w 0x85c00983fa801b 0x7e37d87168027 0xbea026c18f0019 0x7e00f85c10d3a) (w 0x3415b814f0546 0x26e2b58762809f 0xa8c04d86fb0e29 0x3415b804f1636)) (q (w 0x160378004809f 0x8fc1778b731751 0x88c10680bf04c6 0x1e41ed854508ea) (w 0x13c115800501fa 0x3415b89cf057a 0x2fc028807a800b 0xafc15b80950b4e))) (q (q (w 0x12f2028c3db0456 0x63a037c3cd08fe 0x13c07e800500a2 0x88c03c4005801a) (w 0xadc10b83ff033e 0x273c002831508ea 0xe5c25e4095801a 0x2754179813b102e)) (q (w 0x16fc3b3878d058e 0xadc151801f016a 0x1407183430706 0x1604a800d139e) (w 0x273c23a822701f9 0x144044401f801a 0x2ec58d801f01c6 0x344e7804f000a)))) (q (q (q (w 0x4942b18aaa800b 0x88c106801101c2 0x4342a08475042e 0xadc026811d038a) (w 0x11d40028b09057a 0x1d8a002c00d139e 0x2c6c15b801f80da 0x50a002c00d000a)) (q (w 0xa8c11e400d82c2 0x1ac06a404d8bb2 0x85c519820c809f 0x5041b48b3680a3) (w 0x28c4008406d8266 0x256085810107fe 0x1404dc23d10ad 0x1f42eb82a30266))) (q (q (w 0xb3c0e283a107fe 0x140a5409d8f52 0x1ee42df80948167 0x1ea405981110ba6) (w 0x1ea4167809d038a 0xfe404c8192812b 0x27607380d507fe 0xa8c002807d0135)) (q (w 0x35204ec09d00e2 0x27604e83ff01de 0x170c04e40b38b7e 0x4204ec0b30f4a) (w 0x16fc059c22301de 0xd5c51888d2816b 0x21dc3cf8393036a 0x2d43ba878d05e6))))) (q (q (q (q (w 0x17644ff82bb0166 0x27604a809d0a76 0x2741388a53059e 0x21dc114879e816b) (w 0x2d416787750f1a 0x25404e8271115e 0xfe40478192813b 0x17643c5831707fe)) (q (w 0x27404a80050a76 0x23e04e807904e2 0x274047800f0b7e 0x1ac5188002811f) (w 0x144146820d0846 0x12e450581888007 0x1c4151809a80a3 0x17241b6809900fa))) (q (q (w 0x1aac455815900a2 0x11ec1f388570b7a 0x1404782710006 0x14ec1118b36812b) (w 0x4cc0e581c505de 0x8fc04a809b84e2 0x23c138800304c6 0x14451280fa812b)) (q (w 0x24c46d813b0da2 0x2543d287430d5e 0x11ec131823f0136 0x141f382710006) (w 0x26e2df8095811e 0xb6c16e80bf1371 0x1174031409d8372 0x2de0fe8358816b)))) (q (q (q (w 0x33206ac5c30129 0x14e403f845f060e 0x120c0f5864d02c2 0x63418040cd8186) (w 0x2d406680df81be 0x22ac478879f039a 0x4ec03786af0eaa 0x33a066c7a50eea)) (q (w 0x107418e84d504fa 0x68a078c47b0906 0x7640d381130ac6 0x7e44d5826b039e) (w 0xa8c37d82ff0586 0x3c446d84590bb2 0x24bc1c980bf0f3e 0x14ec06682510462))) (q (q (w 0x4ec03780d50f4a 0x24c3d487750186 0xa2c04a809b0e86 0x2b4a04ac08f000a) (w 0x9ec29d85d9023e 0x2541388079040e 0x26e04a8115000a 0xdb40938a31033d)) (q (w 0x16fc04d40cd84e2 0x4ec03f80508137 0x334001871708f6 0x1abc3a183e704e2) (w 0xa9411e88ab0b8e 0x25404d87430ece 0xe1ef8005011e 0xae44ff831505c1))))))) (q (q (q (q (q (q (w 0x11ec14680e700e2 0x2cc4ff407f84e2 0x4cc0e2853b0bb2 0x1442b408f84e2) (w 0x11c2ad4095811e 0x179401483b10137 0x33620384d9017a 0x16f43c38751178a)) (q (w 0x1c4073829a81ab 0x1ac06040fb84e2 0x3ec4ff831507fe 0x1c2035c08f04e2) (w 0x5041fd89ff0132 0xab40284071885a 0x2d140ac85c90133 0x8c403582c30b7a))) (q (q (w 0x1fc04a869b01aa 0x9c4038808f07ce 0x13c1fd40958006 0x25420f804f9446) (w 0x16fc0018271011e 0x25cc377828e812b 0x13a060c1c901c6 0x142027c41f04e2)) (q (w 0x4ec05388ab0c0e 0x2a8404c86fa81ab 0x1d54118806b0586 0x1c438b813b01aa) (w 0x1d0c1f3827100fe 0x1ae3c686af000a 0xe7c1c58389098d 0x214401181390752)))) (q (q (q (w 0x10b403688ab08b2 0x10fc357834306ae 0x12f2011c2f30f1a 0x4ec05a8137073e) (w 0x524045872c80e3 0x23fc4df88af0b9e 0x1c438b842d00da 0xe4c3cf848f1156)) (q (w 0x1e94099853b0046 0x1e3403582f30b86 0x1abc3a180030686 0x8e00280950f52) (w 0x288a027c08f009d 0xc07189ff0442 0x1642b1406b8046 0x8d43d281c90182))) (q (q (w 0x22bc46d847b0b86 0x27fc027806b08b2 0x1ea401180e30126 0x8e1ef8003012a) (w 0x1c1a027c5c116e9 0x4ec37a807d0ace 0x14411d823d025e 0x56445582a30142)) (q (w 0x14ec3ad85d90812 0x9ec40682070b82 0xf9c1388079009e 0x16fc00280230006) (w 0x14ec0268730809f 0xfec03e82070b82 0x1401182710026 0x16fc001804f083e))))) (q (q (q (q (w 0x4e0bf8023022a 0x12416384850679 0x4ec44982ab00a2 0x9c41fd842d0e2e) (w 0x275c15286af07ce 0x2e140c5878d0b8e 0xa9411e807d1156 0x13600287430ece)) (q (w 0x107c1fd85c704e1 0xa9411e807d009a 0x13600287430ece 0x1d9c02685c7042d) (w 0xe00180230026 0x4e09c845f10a1 0x8e001892d01d5 0x1d4c0a180f30675))) (q (q (w 0xc8c1c981610672 0x1e8459e8a271366 0x2ec21f80130ee6 0x83c3c488ab125a) (w 0x24b434f80bb0b86 0x13601180050006 0x130456f88810309 0x13e14183930ae2)) (q (w 0xd9c06d81ad06e1 0x72400e812f0796 0x1cac0a48851096e 0x23fc22c88af0b9e) (w 0x10b40368369137e 0x1e6c24780710e2a 0x22ac3d08133009e 0xd0c49686ad0b86)))) (q (q (q (w 0x83c02689110142 0x2ec0118407063a 0x24b43c480050006 0x24b404440238006) (w 0x13e478804d8006 0x37c241839101e1 0x73403780b51156 0x1d4c05287150f36)) (q (w 0x1dcc40780bb0bb6 0x8c107804d0a22 0xc4968005009e 0x2be40578ab0809f) (w 0x9ac0ec817d037e 0x24bc11880bf1356 0x8c027804d05be 0x532002c003000a))) (q (q (w 0x108c0328475062e 0xbc2002c023000a 0x107c49682e9046a 0x27a026c0e313fe) (w 0x26c4026804300b6 0x14071837513fe 0x161ef80030046 0x34400f402380f2)) (q (w 0x8c0028003003f 0x1610f82668007 0x8e26c89650135 0x2aa021c7b905b1) (w 0x13631681a1059a 0x2f14027c22d04c9 0xec17a40598586 0x101a02dc7b90086)))))) (q (q (q (q (q (w 0xbea032c3a90756 0x284a035c2fd1116 0x1b440aa406d88c6 0x73c10080b680df) (w 0xc4b84071822e 0x22e5aa87a880ff 0x8a047c2b70ba9 0x273c4b640238762)) (q (w 0x24e450828704d2 0x2560128241097d 0xa1c13489ff12d9 0x16fc2e08763053a) (w 0x22e3d4808b038a 0xce43318147098d 0x3e40ac88ab02c2 0x26626a848b1332))) (q (q (w 0xac204dc8fd02ed 0x39c52640a584d2 0x2be06382b71056 0xbec05ac30f03a1) (w 0x55404a802507a2 0x19b429a820b0482 0xc0578078812b 0x14d403740b78116)) (q (w 0x6cc050864480df 0x7c44f288e0817f 0x6ca05fc09d017e 0x3e4050877102f2) (w 0x1cf45e2875104ae 0x170405f869f0b7a 0x11ec00180b700fe 0x7aa05bcb8b0436)))) (q (q (q (w 0x2562aa832d012a 0x2fe2f1848d0916 0x30616b853910d5 0x1a0438985c900c6) (w 0x12340cc8673008e 0xfb2063c1d70916 0x90406380c303fe 0x1e642ac81eb03ae)) (q (w 0x122c24380bf0ea2 0x254a05fc5e3091a 0x18c17d82d7016a 0x66433987130b92) (w 0x58c3d640b583ae 0x90205cc1c10172 0x7ac05c80b503ae 0x2fc04a87990ab2))) (q (q (w 0x122c23d835b0bc6 0x1aa04ac237091a 0x11c035c0250caa 0x1fd40e68999008f) (w 0x1aac3a8879903ae 0x19a05ac4bb0b7a 0x3240eb82fb0102 0x28438985c91332)) (q (w 0xc7420e80b90b82 0x16f4355879909aa 0x25405a85e1046e 0x11ec5c5821b12e2) (w 0x122c24680b70006 0x1cf404c8798812b 0x121c2ee85bd0d56 0xc05b809512e2))))) (q (q (q (q (w 0x8c2f240958b7e 0x1e1c5e28751080e 0x1b3412440238b7a 0xadc116890504d2) (w 0x134401140b5954e 0x23f456587288047 0x3e419c81630ee2 0x1cf44cc88ab14ee)) (q (w 0x1d842f280af0a96 0x16f43558bc50ea2 0x22c00185c11186 0x97412340238046) (w 0x13243b88149130e 0xb7408383f510d6 0x13c15b82c305b6 0x1e411888c30116))) (q (q (w 0x2de04a85bd1332 0x1ca40c081450409 0x1dc419c84f511fa 0x2dc39e80f91156) (w 0x101c0508999063a 0x16f43c380791292 0x254461808b1036 0x79c2098a08816f)) (q (w 0x15a40c182db04d6 0x8c404e8263047e 0x2dc10d85bd0ec2 0x1fc011808b0b82) (w 0x5b40354023812a 0x75c05e85570fae 0x1d443cc89990bca 0x16f446186ab178a)))) (q (q (q (w 0x19c0cd406b92e2 0x202435581d712a6 0x1fe11b87990bbe 0x1fc2f282c304c9) (w 0x266446182310b82 0x16f43cc8a850f0e 0x8c035897100f2 0xdaa03fc003012a)) (q (w 0x1fc39e88ab0672 0x16f435588c31332 0x1fe04a800312e2 0x2760eb806705f5) (w 0xb6c11f80b90b92 0x170411b8059009e 0x1fc10d86ab1186 0x1e42de87991332))) (q (q (w 0x254011897100d6 0x36438940598006 0xce447e81bb066e 0x1cf407c88ab0ee2) (w 0x1aac03f899900b2 0x25c4461806b0b7a 0x16fc00180950046 0x16609d835e8047)) (q (w 0xa2c02782c301ea 0x29c00d406b846e 0x1a5405a401b8276 0x6c38b801d04f2) (w 0x6e3ba84f50316 0x30c55c81db06e5 0x82c0b2824a80ff 0x2684006809584aa)))))))) (q (q (q (q (q (q (w 0xb5c1668398801b 0x34233813901ea 0x6bc00d872d00fe 0x22c11b822d056e) (w 0x1e044cc87a50d5e 0x3601187550006 0xbf40b784b104c1 0x6840a1896104aa)) (q (w 0x2854455815502c2 0x1fec242800d0352 0x266403c86af0f1a 0x8c3aa80030f02) (w 0x190c2578aea8037 0x1c5a03fc30f0fb2 0x1fc3ba833702f2 0xfa400c40a78d5e))) (q (q (w 0x20c265823b0033 0x185c05388dd02ae 0x22ac01781690ce6 0x86c0578857142a) (w 0x1e4357808b0036 0xc01187811332 0x13d403084b28037 0xb6c3ba87170ad2)) (q (w 0x13c0d7806b05ba 0x1863c089990d5e 0x8ec33986170031 0xbc0b480830996) (w 0x266450a88dd02ae 0x6403087428033 0x6c010872d1342 0x1e04357808b00f2)))) (q (q (q (w 0x6e01187a50006 0x272053c537069d 0x8dc145804f0586 0x19c0b68b10813b) (w 0x12fc05182c4816b 0x28e09d84670102 0x62c3eb82ed0d2d 0x287405180b502c2)) (q (w 0x29c29a86af0eaa 0x2c2051c79f0276 0xfc40648a2f0142 0xb6c233808107ea) (w 0x28c027809d05ba 0x14d423d86af0276 0x8dc10d84030f02 0x9a40c8404f8516))) (q (q (w 0x2da45538247012e 0x20611682b704f2 0x1e3415a82190df5 0x13c053806702c2) (w 0x14d4357813b048a 0x13e11b87810f3e 0x94339824105ad 0x1224404819903d6)) (q (w 0xcbc2c68292812f 0x2e43aa86970fae 0x2cb404b878d0436 0x1c5c040872d1342) (w 0x14d423d86af009e 0x1e040d785c50f3e 0x7ca027c08b0006 0x154426b884102e2))))) (q (q (q (q (w 0x1b4429a8169012e 0x153c54c4097942a 0x287410e88890342 0x25c3c680d90eaa) (w 0x1fc3ba83370e2e 0x6432a86150e5a 0x1b44037816d02c2 0x1e40278857142a)) (q (w 0x1abc00d879f0a6a 0xc01187810f4a 0xe7c15087548037 0x12f4053809d016a) (w 0x14d411b88c30d5e 0x8fa027c28b0f02 0x1fe10d80b9034a 0xc9c04a82530329))) (q (q (w 0x343968329102e 0xd5c3fd87d50102 0x102420380610eaa 0x1abc04580af0f1a) (w 0x266403c82371186 0x8c3c087a50036 0x1c402c400d8006 0x266446186af0faa)) (q (w 0x68202cc79f1012 0x2cb40aa80670336 0x1c5c040872d1342 0x230c357880900b2) (w 0x1663cf8999046e 0x2cb43fa854f0049 0x1fc39687551342 0x13c09d87170102)))) (q (q (q (w 0x343cf80590f1a 0x1e42e28999035e 0x1e043d286af0116 0x3600d80030046) (w 0x13411c81f704a9 0xca407284cb03d6 0x5543c0833b02b6 0x1e3435788ab02c2)) (q (w 0xccc02282f6809b 0x132c3ff84c907d2 0x13400081511592 0x843aa87fb0faa) (w 0x102426880190e5a 0x22ac0aa8661080e 0x266446186af0f1a 0xc00d808b0f02))) (q (q (w 0x6011800d0e86 0x8647583190c85 0xd4c11c84b50091 0x28bc3ec87ff1172) (w 0x1c5c00b80cb0eea 0x5b432a80190042 0x1abc45581610c2a 0x230c00087811332)) (q (w 0x1d0c00187810036 0x2aa000c023001a 0x12f409a813b02ce 0x10244388809073e) (w 0x18b429a86d10f1a 0x1e0435788c300de 0x20c45c8336802f 0x1c08d836e8043)))))) (q (q (q (q (w 0xcac2818427003a 0x13544748775063a 0x22240f5854f0566 0x1e3968a1d043a) (w 0x58c435851306b1 0x8c406c81e90eea 0x8438b80070eaa 0x5c03c80190e5a)) (q (w 0x1b440b681610caa 0x1d0c000879f0a6a 0x22c00d88c3001a 0x8c3c087a50d5e) (w 0x7e40d040018006 0xb5c17f82fb0cda 0x2003c13901ee 0x601187a50b86))) (q (q (w 0x332006c67107a1 0x11941a24017890e 0x1a4082812c8033 0xbac12683f5011a) (w 0x10c17181e3038e 0xbd41438289050a 0x14ac111822f139e 0x157c26082c114d6)) (q (w 0x6e04580010a76 0xcc4143826917d9 0x14ec07782b70066 0x122c2468046803b) (w 0x155c01280b48043 0x75c01085e51186 0x1f5c12a81751332 0x17043a286a10ebe)))) (q (q (q (w 0xc00d8bdb046e 0x22c000801d029e 0x209414380048047 0xb8c11a89ff0536) (w 0x14a411180ef14f2 0x22c29d855f0982 0xb9c3ab40258002 0x1cc400b80f90eb6)) (q (w 0x1a7c28885c10e8a 0x40128bdb029e 0x5e00180230116 0x70c031863d0159) (w 0x121c2468021032e 0x155c11240218916 0x179409a813b080e 0x2a8401080510052))) (q (w 0x35c3eb81d7039a 0x1a7c3a4877b0e6a 0x8600b80030046 0x27fc14d896f11a1) (w 0xfb422c80050166 0x8d410f807b00fa 0x407782570142 0xb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2081002),(1,213),(2,76773689447517135875588151),(3,27808171885525125820555285),(4,22971509232241996432949276),(6,1805987986031607880),(7,139650460008539),(8,990907380299677786),(9,6107619357),(10,140203907539127),(11,1144041311159967834),(12,6308929613),(13,1144041311160410202),(14,1085496715363393626),(15,17114685626),(16,9371765714401662500926),(17,1144014373057978458),(18,1144041311495962714),(19,1085496718316085374),(22,50583239622709),(23,1842014031989407748),(24,72544330867512608388858041),(25,129757137559733),(26,129208120172722),(27,77077728922107771495047349),(30,13691617436),(31,9408807866974370078873),(32,77077728922108319304704181),(37,124258908332213),(41,38219017007960687999780137225893371989),(42,31133049971381735164067844),(43,1153061708111863994),(45,71939757254719553597046874),(46,1148521271623303327),(47,1058472919515340958),(49,6174646297),(50,5839134799),(51,22971841336692315527544836),(53,56524034390513158512123908),(54,50033483751453),(57,139641936601126),(59,1148547111958536367),(60,1917114),(63,7932924209942986809434),(67,1243022086335823893),(68,17114726634),(69,2081008),(71,140753327579317),(73,140753260421210),(76,2576138398512739604457885322878980),(77,88860032481618685627523106),(79,140203773485214),(82,1058467972317290586),(84,1153061708514386107),(89,8670960622023990534234),(93,2089050),(96,901321902279728590503725596704),(98,1071985918763180202),(103,4649079464412796272670),(104,17114734827),(105,23576857666840638091788292),(110,77077691988064135806361773),(112,14967029935),(116,636378257884660029478548234418),(118,1144014373058330687),(119,12550627418),(127,70729097265500169579045018),(132,8486326532155616043161),(144,7010587004609114661019),(145,8191345271708555927642),(149,1144014372990345268),(152,1058472920455012533),(159,31132717844420014532444164),(167,139650460467263),(169,59379332587548),(170,1747438439814627332),(176,1769956437951479812),(180,1783467236833591300),(182,1823999633479925764),(189,6107602975),(208,213860246470686),(213,76775607935975732257636522),(216,1058448729051619482),(219,1153061708111732919),(230,6912663599),(234,139650459721786),(235,507949),(246,15906177189),(250,418881499220639797),(257,999920077112557658),(263,17114234932),(264,4766928346623489481426420320657589),(271,1728602),(273,129206375243866),(300,13355409495),(303,129206509461594),(306,855786745819996338),(308,14832738394),(313,121510196502618),(314,122609708130394),(319,1153061708313059515),(320,414381199335825429),(323,14832345178),(328,8117513259417175564378),(330,1058472920119435445),(331,1085496718316200105),(332,995412079572910171),(374,1765463285496799278),(378,129757137698997),(396,382843905034723356),(397,9408924973759290892471),(412,4021867631413578399748),(419,102816485245076),(421,6107602964),(428,1144040757645918246),(443,8744603467186022187156),(461,6107603021),(506,13825851550),(653,6936804533563976024149),(689,132507192090782),(705,126456320483430),(785,1819523525804507194),(799,14026506272),(804,7248076835),(806,3219821),(829,56628808704041),(840,1035927978377003071),(847,1474565),(988,15906726044),(1001,129208120131762),(1004,6174711881),(1028,6912925775),(1031,5),(1037,696325),(1045,16175177884),(1064,50583642497056),(1081,7315234848),(1089,968378385771675814),(1095,999917328869679127),(1109,434221),(1121,6308929565),(1124,50033618231376),(1133,6308986905),(1137,9408839380075791401135),(1147,116560715669588),(1192,128657088274516),(1209,1085498367852232874),(1228,696397),(1269,139650057699387),(1279,13691756731),(1290,5704687645),(1302,140753663393973),(1303,1144030867007455301),(1346,69825901346863),(1347,14647174204573161676866),(1352,50033617985561),(1365,71939794188730202393526444),(1387,1040432131384615062),(1398,122060220711095),(1460,6936791021115222990996),(1466,963872583362273338),(1470,995395035397914781),(1474,1144016572014461054),(1488,116011228913830),(1517,116560715833428),(1522,11476992165),(1529,72846488485888830205403332),(1532,51683221168199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2107574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x75c50a833902a5 0x1439780299332 0x8c34f85110042 0x191c04d40058002) (w 0x135c0b083390c92 0x285400cc8ab0032 0xb4c168812b0e92 0x142ef85e10d22)) (q (w 0x8c34f80010a22 0x1cc2002c0170006 0x5e34f85c10052 0x8c002814f17b6) (w 0x1600085110006 0x9c00d80251709 0x5b200dc0010116 0x285445586231332))) (q (q (w 0x1444145801d0e86 0xce4264401d8d5e 0xbea004c0090043 0x22011c1390552) (w 0xce426340099332 0xa944cc802d03ea 0x5cc0118009004b 0x1d9c0eb80730cf6)) (q (w 0x6c3cf801d029e 0x1435787810eaa 0x4288808b0006 0x97c1438290800b) (w 0xb740e483f5007a 0x27fc14d829f043e 0x2ca00dc1b10462 0x3bc00d8269043e)))) (q (q (q (w 0xa5413982f48037 0xa5c29489eb0446 0x7629d855f0982 0x1400d800317b5) (w 0x168402d40278002 0xa617a8039014a 0xa54294827504e6 0xe629d855f0982)) (q (w 0x10e119821f0fa5 0x4002801b0b06 0x135418e8aec808b 0x11e23d85dd16ea) (w 0x230c2ab806701a5 0x26640238a850bca 0x11e11b86a103ae 0x684407899902a9))) (q (q (w 0x9a401e81d30093 0x1704023404d850e 0x9c00080050036 0x14440138017008a) (w 0x5e00080050036 0x2dd426b81631105 0x9e11582c30bc6 0x88c2b181210405)) (q (w 0x8ac29d82f50052 0x11645fc804c808b 0x220c07040479186 0x88c01d822b1556) (w 0x2e84008404f85ea 0x13c2b181250023 0x11c17a80450446 0x177c26b84d502c6))))) (q (q (q (q (w 0xb4c161853b004e 0x6c01c875f05aa 0x6c16587590596 0x121c2f18098804f) (w 0xe42ef80188073 0x1cc4021875f142a 0xb4c3508759004e 0x144400180170596)) (q (w 0x4002801b04a2 0x18c38b40178116 0x1a143c6816100fe 0x1abc024855d0912) (w 0x42412340198766 0xbf409d871704de 0x173c01e801903f6 0xa422c828704d2))) (q (q (w 0x24c3cf85110a96 0x158a00cc47b0456 0x11401482230246 0x1e32013c53b05ea) (w 0xe623d848915da 0x1340b581710011 0xc741d780270072 0x641ac84d502c6)) (q (w 0x1abc29d851108f6 0x6c3b38023046e 0x28ba004c79f03ae 0xce4263830517e6) (w 0x144417a83830446 0x146a00cc6af0a76 0x173c46d871704de 0x75c004801908b2)))) (q (q (q (w 0x1e0400d87670046 0xd62004c22b0126 0xa4013854b02c6 0xecc06740198a76) (w 0xac09c80c08047 0x684026864d0cda 0x8c26a83af05da 0xa1c134803d03a6)) (q (w 0x144423d801908b2 0x1d9c16382c90f3e 0x8244b940238036 0xec00d804f1556) (w 0x9e29d82f50446 0xd6409281630021 0x88c013854b0ac6 0x4629d82f50032))) (q (q (w 0x13425b83ad09a9 0x230c0088459008e 0xb0c16482c70046 0x1d9c00e879f0012) (w 0x404580050036 0x2600b80030f02 0x1d0c4558a150049 0x1abc3c087670012)) (q (w 0x6c2888003002e 0x16fc002c001000a 0x2f9413c87168013 0x75c43980ed0276) (w 0x1c0a484c90672 0xc4403e83470492 0x120c1f583ed0fb2 0x24357878108fe)))))) (q (q (q (q (q (w 0xadc00285110006 0x14ec0198459045a 0xa62003c08b0002 0xa7c0d58103018a) (w 0x1f41a38b6917ca 0x1e0446d83ed0e2e 0x8b422c80070012 0x14ec00182b70066)) (q (w 0x754002808b0002 0xc440104007800a 0xb41f58319055a 0x1d0c1a5845b010a) (w 0x14442df86af0f02 0x442e380068023 0x1e00280010006 0x924137806b0e2d))) (q (q (w 0x1abc003822b056e 0x1e044cc834b00fa 0x3c0018009000a 0x42003c0050012) (w 0x1c00280010006 0x3fa002c0890003 0x23c4158b7d0206 0x1e451682b7045a)) (q (w 0x1600080050bf2 0x8ac00082df04c9 0x26068877e800f 0x3e00280030002) (w 0x3c000845b0175 0x17c06e815e8023 0x4116805d0982 0x9640184017856e)))) (q (q (q (w 0x2ec26080170ed6 0x8b402e809f01a2 0x18da00bc001056e 0x4c4048087001a) (w 0x1e6c3c48a911192 0x1d4c1f6839b0fb2 0x1f41a38249002e 0x8b415b823707da)) (q (w 0x34405d80110fb2 0x360078001000a 0x1c441e4813b0c7d 0xf8c025803f0422) (w 0x9fc074876f066a 0xf8c4474013845a 0x4c09f84db04b6 0x8b41d3827f01d2))) (q (q (w 0x2c185817b0ea6 0x17d41fa82c307d6 0x9fc074813111c6 0x8b402e809f001a) (w 0x2ec00887d9056e 0x3c000800501a2 0x1400f80008017 0x2b5c1bb400b8016)) (q (w 0x17343dc80750122 0x1c11582950082 0x1c00080570002 0x4bc0298706801b) (w 0x1d6c23e88510502 0x1dc00685c707da 0x44002800b000e 0x1e00780010176))))) (q (q (q (w 0x924126826d03d9 0x6dc01a80370b9a 0x3c1f6807d000e 0x8ac00080050022) (w 0x17e405440058016 0x5a40328a86800f 0x101c11d82ad1192 0x214188830b0632)) (q (w 0x1f641f683eb08fa 0x170c22d86ab0f0e 0x1e1c0e680548017 0x206c2e1800b0ea2) (w 0x1c3d0400b92a2 0xc00580790b86 0x14000820f0176 0x13242888538800f))) (q (q (w 0xc64455802f0d06 0xfac036869f0736 0x2405d820f08b6 0x140008003000e) (w 0x26001877e800f 0x543be831b11ed 0x1c000800901a2 0x22ac01040038006)) (q (w 0x116c1f583190b86 0x2ec1cd806d1036 0xc0028001041e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h56 h58 h59 h61 h64 h73 h81 h97 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u9 := (R u73 Z368 73)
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
  have u140 := (R Z3437 u213 213)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2107574 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1130 7),(R Z2169 u122 122),Z3317⟩,⟨Z434,(R Z1422 u96 96),(R u48 Z2385 48),Z3816⟩,⟨(R u70 Z667 70),(R u1 Z1644 1),Z2691,Z4015⟩,⟨Z933,(R (R Z1901 u69 69) u97 97),Z2856,Z4122⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1196,Z2252,Z3378⟩,⟨Z474,(R Z1480 u125 125),Z2425,Z3911⟩,⟨(R u71 Z723 71),Z1749,Z2738,Z4037⟩,⟨Z981,(R u70 Z1950 70),(R u121 Z2942 121),(R Z4158 u56 56)⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R Z1295 u28 28) u58 58) u154 154),Z2304,Z3446⟩,⟨Z519,(R Z1528 u96 96),(R u121 Z2525 121),Z3959⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1798 u67 67) u97 97),(R u126 Z2787 126),Z4060⟩,⟨Z1005,(R u71 Z2000 71),(R u61 (R u57 Z3118 57) 61),Z1005⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1365,Z2334,Z3642⟩,⟨(R (R Z602 u5 5) u9 9),Z1575,Z2626,Z3992⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1835,Z2834,Z4085⟩,⟨(R u6 Z1077 6),(R u121 Z2102 121),(R u61 Z3227 61),(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1148 71),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3321⟩,⟨(R Z443 u9 9),(R Z1427 u96 96),(R u48 Z2389 48),Z3824⟩,⟨(R u70 Z674 70),Z1698,(R Z2695 u114 114),Z4020⟩,⟨(R (R Z950 u67 67) u81 81),(R u6 Z1921 6),Z2887,(R Z4128 u56 56)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1215 u96 96),Z2259,Z3385⟩,⟨Z493,(R u32 Z1484 32),(R Z2431 u112 112),Z3927⟩,⟨(R u71 Z730 71),Z1757,(R Z2747 u125 125),Z4043⟩,⟨Z988,(R u7 Z1965 7),Z3052,(R Z4164 u56 56)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1318 u122 122),Z2311,Z3501⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u32 Z1537 32),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3977⟩,⟨Z845,Z1806,(R Z2802 u114 114),Z4066⟩,⟨Z1039,Z2005,(R (R u61 Z3129 61) u62 62),Z1039⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),(R Z1373 u123 123),(R Z2354 u62 62),Z3661⟩,⟨(R u73 Z618 73),(R Z1581 u96 96),(R Z2641 u123 123),Z3996⟩,⟨Z903,Z1846,Z2838,Z4102⟩,⟨(R u70 Z1097 70),Z2135,Z3246,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1155 71),Z2203,Z3328⟩,⟨(R u73 Z453 73),Z1457,Z2394,Z3867⟩,⟨Z682,(R u50 Z1710 50),Z2700,Z4026⟩,⟨Z957,(R u70 Z1935 70),Z2897,Z4135⟩⟩,⟨⟨(R u70 Z271 70),(R u121 Z1255 121),Z2269,Z3412⟩,⟨(R u73 Z503 73),(R Z1506 u62 62),(R u48 Z2439 48),Z3940⟩,⟨(R u32 Z745 32),Z1768,(R Z2752 u125 125),Z4049⟩,⟨Z997,(R u7 Z1977 7),Z3098,Z997⟩⟩,⟨⟨(R u71 Z312 71),Z1322,(R Z2325 u125 125),Z3546⟩,⟨Z569,(R u32 Z1541 32),Z2594,Z3982⟩,⟨(R u50 Z854 50),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2819,Z4072⟩,⟨(R (R Z1055 u69 69) u81 81),(R Z2034 u56 56),(R u126 Z3204 126),(R (R Z1055 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),Z1405,(R u126 Z2363 126),Z3692⟩,⟨(R Z630 u69 69),(R Z1585 u96 96),(R Z2646 u123 123),Z4004⟩,⟨Z911,Z1850,Z2843,Z4108⟩,⟨Z1105,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125),Z1105⟩⟩⟩,⟨⟨⟨Z163,(R u32 Z1168 32),(R Z2220 u123 123),Z3372⟩,⟨Z460,(R Z1476 u125 125),Z2420,Z3900⟩,⟨(R u7 Z704 7),(R (R (R Z1743 u66 66) u97 97) u114 114),Z2727,Z4032⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u70 Z1944 70),Z2908,Z4153⟩⟩,⟨⟨(R u70 Z278 70),Z1286,(R Z2274 u112 112),Z3422⟩,⟨Z510,(R u126 Z1516 126),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3949⟩,⟨(R u48 (R u32 Z755 32) 48),Z1780,(R (R Z2777 u56 56) u62 62),Z4054⟩,⟨Z1001,(R u71 Z1993 71),(R (R Z3102 u122 122) u123 123),Z1001⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),Z2329,Z3609⟩,⟨Z577,Z1560,(R (R (R Z2617 u49 49) u52 52) u179 179),Z3986⟩,⟨(R u50 Z863 50),Z1830,Z2824,Z4079⟩,⟨(R u6 Z1071 6),(R Z2062 u112 112),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u6 Z1071 6)⟩⟩,⟨⟨(R u73 (R u65 Z412 65) 73),Z1415,(R Z2377 u112 112),Z3754⟩,⟨(R u6 Z651 6),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2681,(R Z4008 u56 56)⟩,⟨Z921,Z1881,Z2847,Z4114⟩,⟨(R u7 Z1118 7),(R Z2164 u122 122),(R u126 Z3292 126),(R u7 Z1118 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u71 Z1142 71),Z2170,Z3318⟩,⟨Z437,(R Z1423 u96 96),(R u48 Z2386 48),Z3817⟩,⟨(R u70 Z668 70),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2692,Z4016⟩,⟨Z942,Z1905,Z2857,Z4123⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1202,Z2253,Z3380⟩,⟨Z480,Z1481,Z2427,Z3915⟩,⟨(R u71 Z726 71),Z1751,Z2739,Z4038⟩,⟨Z983,(R u70 Z1951 70),(R u121 Z2943 121),Z4159⟩⟩,⟨⟨(R u7 Z287 7),Z1298,Z2306,Z3491⟩,⟨Z527,Z1534,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3967⟩,⟨(R u1 Z795 1),Z1799,(R u126 Z2788 126),Z4062⟩,⟨(R Z1027 u5 5),(R u71 Z2002 71),(R u61 (R u57 Z3122 57) 61),(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1370 u123 123),Z2336,Z3644⟩,⟨(R u73 Z607 73),Z1576,Z2632,Z3993⟩,⟨Z898,Z1839,Z2835,(R Z4086 u56 56)⟩,⟨(R u70 Z1089 70),(R u121 (R u73 Z2106 73) 121),Z3231,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1150 71),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3322⟩,⟨(R Z446 u9 9),Z1428,(R u48 Z2390 48),Z3825⟩,⟨(R u70 Z676 70),(R u50 Z1701 50),(R Z2696 u114 114),Z4021⟩,⟨Z951,(R u6 Z1923 6),Z2889,Z4129⟩⟩,⟨⟨(R u6 Z262 6),(R u121 Z1246 121),Z2263,Z3386⟩,⟨(R Z495 u9 9),Z1487,(R Z2432 u112 112),Z3929⟩,⟨(R u71 Z732 71),Z1758,(R Z2748 u125 125),(R Z4044 u56 56)⟩,⟨Z990,(R u7 Z1967 7),Z3095,Z4166⟩⟩,⟨⟨(R u71 Z302 71),(R Z1319 u122 122),Z2313,Z3505⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u32 Z1538 32),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3979⟩,⟨(R u50 Z849 50),Z1812,Z2806,Z4067⟩,⟨Z1045,Z2011,(R u126 Z3198 126),Z1045⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),(R Z1374 u123 123),Z2360,Z3670⟩,⟨(R u73 Z619 73),(R Z1582 u96 96),(R Z2642 u123 123),Z3997⟩,⟨Z905,Z1847,Z2839,Z4103⟩,⟨(R u70 Z1100 70),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3247,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1156 71),Z2214,Z3351⟩,⟨(R u73 Z454 73),Z1459,Z2401,Z3868⟩,⟨Z686,Z1715,(R u61 Z2702 61),Z4027⟩,⟨Z963,(R u70 Z1938 70),Z2902,(R Z4136 u56 56)⟩⟩,⟨⟨(R u70 Z272 70),(R u121 (R u73 Z1258 73) 121),(R Z2270 u112 112),Z3413⟩,⟨(R u73 Z504 73),Z1512,(R u48 Z2444 48),Z3943⟩,⟨(R u48 Z746 48),Z1769,Z2753,Z4051⟩,⟨Z998,(R u7 Z1978 7),(R (R Z3099 u122 122) u123 123),Z998⟩⟩,⟨⟨(R u71 Z313 71),Z1339,(R Z2326 u125 125),Z3548⟩,⟨Z574,(R u32 Z1543 32),Z2613,Z3983⟩,⟨Z856,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2820,(R Z4073 u56 56)⟩,⟨Z1057,Z2049,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z1057⟩⟩,⟨⟨(R u73 (R u65 Z408 65) 73),Z1409,(R u126 Z2365 126),Z3696⟩,⟨(R u6 Z644 6),(R u32 Z1590 32),Z2678,Z4005⟩,⟨Z913,Z1851,Z2844,(R Z4109 u56 56)⟩,⟨Z1110,Z2154,(R (R Z3260 u123 123) u125 125),Z1110⟩⟩⟩,⟨⟨⟨Z164,(R u32 Z1174 32),(R Z2221 u123 123),Z3373⟩,⟨Z463,(R Z1477 u125 125),Z2421,Z3903⟩,⟨(R u7 Z706 7),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2729,Z4033⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u70 Z1946 70),Z2909,(R Z4154 u56 56)⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R Z2275 u112 112),Z3425⟩,⟨(R u73 Z512 73),(R u126 Z1517 126),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3951⟩,⟨(R u48 (R u32 Z758 32) 48),Z1789,(R u126 Z2781 126),Z4057⟩,⟨Z1002,(R u71 Z1994 71),(R Z3103 u123 123),Z1002⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1347 u28 28) u59 59) u155 155),(R u48 Z2330 48),Z3611⟩,⟨Z578,Z1571,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3987⟩,⟨Z866,Z1832,(R Z2829 u56 56),Z4080⟩,⟨(R u6 Z1073 6),(R u121 Z2093 121),Z3211,(R u6 Z1073 6)⟩⟩,⟨⟨(R u73 Z417 73),Z1416,Z2382,Z3756⟩,⟨(R u6 Z653 6),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2682,Z4010⟩,⟨Z923,Z1886,Z2849,Z4117⟩,⟨(R u7 Z1120 7),(R Z2166 u122 122),Z3295,(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1144 71),Z2188,Z3319⟩,⟨Z440,(R Z1424 u96 96),(R u48 Z2387 48),Z3820⟩,⟨(R u70 Z670 70),Z1693,Z2693,Z4017⟩,⟨(R (R Z945 u67 67) u81 81),(R u6 Z1918 6),Z2858,Z4126⟩⟩,⟨⟨(R u6 Z255 6),(R Z1210 u96 96),Z2257,Z3382⟩,⟨Z481,(R u32 Z1482 32),(R Z2429 u112 112),Z3917⟩,⟨(R u71 Z727 71),Z1752,Z2742,Z4039⟩,⟨Z985,Z1952,(R u121 Z2944 121),Z4161⟩⟩,⟨⟨(R u7 Z297 7),Z1307,Z2307,Z3498⟩,⟨Z528,(R u32 Z1535 32),(R u50 Z2560 50),Z3969⟩,⟨(R u1 Z798 1),Z1800,(R u126 Z2793 126),Z4063⟩,⟨Z1032,(R u71 Z2003 71),(R u61 (R u57 Z3123 57) 61),Z1032⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1371 u123 123),(R u48 Z2340 48),Z3645⟩,⟨(R u73 Z613 73),Z1578,Z2633,Z3994⟩,⟨Z900,Z1840,Z2836,Z4087⟩,⟨(R u70 Z1091 70),(R u121 (R u73 Z2109 73) 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1152 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3324⟩,⟨(R u73 Z450 73),(R (R Z1449 u25 25) u157 157),(R u48 Z2392 48),Z3854⟩,⟨(R u70 Z677 70),(R u50 Z1705 50),(R Z2697 u114 114),Z4022⟩,⟨Z952,(R u6 Z1924 6),Z2890,Z4131⟩⟩,⟨⟨(R u6 Z263 6),(R u121 Z1249 121),Z2264,Z3388⟩,⟨(R Z496 u9 9),(R u32 Z1492 32),(R Z2433 u112 112),(R Z3931 u56 56)⟩,⟨Z735,Z1760,(R Z2750 u125 125),Z4047⟩,⟨Z995,(R u7 Z1968 7),Z3096,Z995⟩⟩,⟨⟨(R u71 Z303 71),(R Z1320 u122 122),Z2317,Z3517⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u32 Z1539 32),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3980⟩,⟨Z850,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2817,Z4068⟩,⟨(R (R Z1051 u69 69) u81 81),(R u48 Z2016 48),(R u126 Z3199 126),(R (R Z1051 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z402 65) 73),Z1403,(R u126 Z2361 126),Z3689⟩,⟨Z622,(R Z1583 u96 96),(R Z2644 u123 123),Z3998⟩,⟨Z907,Z1848,Z2840,Z4104⟩,⟨(R u70 Z1102 70),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3257,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨Z161,Z1158,(R Z2217 u123 123),Z3352⟩,⟨(R u73 Z457 73),Z1462,Z2408,Z3870⟩,⟨(R u7 Z695 7),Z1730,(R u61 Z2714 61),(R Z4028 u56 56)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u70 Z1940 70),Z2906,Z4137⟩⟩,⟨⟨(R u70 Z273 70),(R u121 (R u73 Z1261 73) 121),(R Z2271 u112 112),Z3415⟩,⟨Z506,Z1513,(R u48 Z2450 48),Z3945⟩,⟨(R u48 (R u32 Z749 32) 48),Z1777,(R u50 Z2759 50),Z4052⟩,⟨Z999,(R u71 Z1988 71),(R (R Z3100 u122 122) u123 123),Z999⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),(R Z2327 u125 125),Z3550⟩,⟨Z575,(R u32 Z1544 32),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3984⟩,⟨(R u50 Z858 50),Z1827,Z2821,Z4076⟩,⟨(R u6 Z1060 6),(R Z2059 u112 112),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u6 Z1060 6)⟩⟩,⟨⟨(R u73 (R u65 Z409 65) 73),Z1410,(R u126 Z2372 126),Z3746⟩,⟨(R u6 Z648 6),(R u32 Z1595 32),Z2679,Z4006⟩,⟨Z916,Z1852,Z2845,Z4112⟩,⟨(R u7 Z1113 7),Z2156,(R (R Z3263 u123 123) u125 125),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨Z187,(R Z1186 u56 56),(R Z2222 u123 123),Z3375⟩,⟨Z466,(R Z1478 u125 125),Z2422,Z3905⟩,⟨(R u71 Z720 71),Z1746,Z2732,Z4034⟩,⟨Z979,(R u70 Z1947 70),Z2910,Z4155⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),Z2276,Z3427⟩,⟨(R u73 Z513 73),(R u126 Z1525 126),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3955⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1794 u67 67) u97 97),Z2782,Z4058⟩,⟨Z1003,(R u71 Z1997 71),(R u61 (R u57 Z3116 57) 61),Z1003⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1353,(R u48 Z2331 48),Z3613⟩,⟨Z579,Z1572,Z2623,Z3988⟩,⟨Z882,Z1833,(R Z2830 u56 56),Z4081⟩,⟨(R u6 Z1074 6),(R u121 Z2096 121),(R u61 Z3225 61),(R u6 Z1074 6)⟩⟩,⟨⟨Z421,Z1417,(R u48 Z2383 48),Z3810⟩,⟨(R u70 Z661 70),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2683,Z4013⟩,⟨Z929,Z1892,Z2850,Z4118⟩,⟨(R u7 Z1127 7),(R Z2167 u122 122),(R u126 Z3301 126),(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1146 71),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3320⟩,⟨(R Z442 u9 9),(R Z1426 u96 96),(R u48 Z2388 48),Z3823⟩,⟨(R u70 Z673 70),(R u50 Z1696 50),(R Z2694 u114 114),Z4018⟩,⟨(R (R Z947 u67 67) u81 81),(R u6 Z1920 6),Z2886,Z4127⟩⟩,⟨⟨(R u6 Z256 6),(R Z1213 u96 96),Z2258,Z3384⟩,⟨Z484,(R u32 Z1483 32),(R Z2430 u112 112),Z3921⟩,⟨(R u71 Z729 71),Z1754,Z2745,Z4042⟩,⟨Z986,Z1958,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4162 u56 56)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1317 u122 122),Z2309,Z3500⟩,⟨Z532,(R u32 Z1536 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R Z3971 u56 56)⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1803,(R u126 Z2794 126),Z4065⟩,⟨Z1034,(R u71 Z2004 71),(R u61 (R u57 Z3124 57) 61),Z1034⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1372 u123 123),(R u48 Z2342 48),Z3651⟩,⟨Z616,Z1579,Z2636,Z3995⟩,⟨Z902,Z1841,Z2837,Z4089⟩,⟨(R u70 Z1093 70),Z2117,Z3245,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1153 71),Z2201,Z3327⟩,⟨(R u73 Z451 73),Z1456,Z2393,Z3866⟩,⟨(R u70 Z679 70),(R u50 Z1707 50),(R Z2699 u114 114),Z4023⟩,⟨Z954,(R u6 Z1925 6),Z2896,Z4134⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 (R u73 Z1252 73) 121),Z2265,Z3390⟩,⟨(R Z500 u9 9),(R u32 Z1493 32),(R u48 Z2437 48),Z3937⟩,⟨Z739,Z1763,(R Z2751 u125 125),Z4048⟩,⟨Z996,(R u7 Z1976 7),Z3097,Z996⟩⟩,⟨⟨(R u71 Z311 71),(R Z1321 u122 122),(R Z2323 u125 125),Z3545⟩,⟨Z556,(R u32 Z1540 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3981⟩,⟨(R u50 Z852 50),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2818,Z4071⟩,⟨(R (R Z1053 u69 69) u81 81),(R u48 Z2022 48),(R u126 Z3200 126),(R (R Z1053 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z403 65) 73),Z1404,Z2362,Z3690⟩,⟨(R u73 Z625 73),(R Z1584 u96 96),(R Z2645 u123 123),Z4003⟩,⟨Z909,Z1849,Z2841,Z4107⟩,⟨(R u70 Z1103 70),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨Z162,Z1163,(R Z2219 u123 123),Z3353⟩,⟨Z459,Z1468,Z2419,Z3871⟩,⟨(R u7 Z703 7),(R (R (R Z1742 u66 66) u97 97) u114 114),(R u61 Z2715 61),Z4031⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u70 Z1941 70),Z2907,Z4139⟩⟩,⟨⟨(R u70 Z277 70),Z1269,(R Z2272 u112 112),Z3417⟩,⟨Z507,(R u126 Z1514 126),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3947⟩,⟨(R u48 Z752 48),Z1778,(R u50 Z2760 50),Z4053⟩,⟨Z1000,(R u71 Z1991 71),(R (R Z3101 u122 122) u123 123),Z1000⟩⟩,⟨⟨Z315,(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),(R Z2328 u125 125),Z3602⟩,⟨Z576,Z1552,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3985⟩,⟨(R u50 Z860 50),Z1828,Z2823,Z4078⟩,⟨(R u6 Z1069 6),(R Z2061 u112 112),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u6 Z1069 6)⟩⟩,⟨⟨(R u73 (R u65 Z411 65) 73),Z1411,(R u126 Z2374 126),Z3749⟩,⟨(R u6 Z650 6),(R u32 Z1601 32),Z2680,(R Z4007 u56 56)⟩,⟨Z919,(R Z1876 u5 5),Z2846,Z4113⟩,⟨(R u7 Z1116 7),Z2161,(R u126 Z3291 126),(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1190,Z2251,Z3376⟩,⟨(R Z473 u66 66),(R Z1479 u125 125),Z2424,Z3907⟩,⟨(R u71 Z721 71),Z1748,Z2736,Z4036⟩,⟨Z980,(R u70 Z1949 70),Z2911,Z4157⟩⟩,⟨⟨(R u7 Z285 7),(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),Z2303,Z3445⟩,⟨(R u73 Z516 73),(R u126 Z1526 126),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3957⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1795 u67 67) u97 97),Z2783,(R Z4059 u56 56)⟩,⟨Z1004,(R u71 Z1999 71),(R u61 (R u57 Z3117 57) 61),Z1004⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1354,(R u48 Z2333 48),Z3632⟩,⟨Z580,Z1573,Z2624,Z3991⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1834,Z2833,Z4084⟩,⟨(R u6 Z1076 6),(R u121 (R u73 Z2100 73) 121),(R u61 Z3226 61),(R u6 Z1076 6)⟩⟩,⟨⟨Z433,Z1421,(R u48 Z2384 48),Z3811⟩,⟨(R u70 Z664 70),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2690,Z4014⟩,⟨Z931,(R (R Z1900 u69 69) u97 97),Z2855,(R Z4119 u56 56)⟩,⟨(R u7 Z1129 7),(R Z2168 u122 122),(R (R Z3315 u96 96) u112 112),(R u7 Z1129 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
