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
private def s2107574 : Store4 := (node (node (node (node (node (lf 286725) (lf 15906218155) (lf 14966989007) (lf 17248788669)) (node (lf 46731190542357) (lf 4161200150) (lf 136903761928345) (lf 3195173)) (node (lf 2214830101) (lf 4228309039) (lf 1144036915530023070) (lf 12482723847)) (node (lf 30239724199971) (lf 1646665) (lf 893035) (lf 126455917625396))) (node (node (lf 110512261243017) (lf 11879702699) (lf 114912791199888) (lf 140203773386943)) (node (lf 954862087519273109) (lf 101717107875993) (lf 122610245001371) (lf 3195205)) (node (lf 8117414157133615939732) (lf 1144019321196298414) (lf 557092) (lf 12215001142)) (node (lf 26940786647049) (lf 128106595131529) (lf 7449927759) (lf 119859250413626))) (node (node (lf 385055) (lf 401453) (lf 121510599237829) (lf 3350935)) (node (lf 14429905047) (lf 105016045559979) (lf 14832853205) (lf 3318163)) (node (lf 14966579351) (lf 1613893) (lf 131407143297191) (lf 16644186232)) (node (lf 128104984289417) (lf 128656686547147) (lf 7449976913) (lf 136353669906516))) (node (node (lf 1187977) (lf 3557064724) (lf 119311441649815) (lf 3326223)) (node (lf 7969822190145161576584) (lf 4094074925) (lf 8523603999) (lf 12080021509)) (node (lf 3020202019) (lf 56630151028807) (lf 131407546245347) (lf 100066832859176)) (node (lf 129205167055019) (lf 14832771277) (lf 141303956054201) (lf 139654620758136)))) (node (node (node (lf 172037) (lf 15906218149) (lf 16040714443) (lf 17181671612)) (node (lf 10182981046451145187332) (lf 105015777091735) (lf 1117012018962432152) (lf 3162407)) (node (lf 6241361941) (lf 8523341855) (lf 6376005665) (lf 14630469639)) (node (lf 88858040197222780681601030) (lf 40136872591368) (lf 7315742765) (lf 102266795671606))) (node (node (lf 368645) (lf 11745452199) (lf 14698586323) (lf 1153061708313116862)) (node (lf 47832447000599) (lf 136901614280873) (lf 990912328639266970) (lf 3227975)) (node (lf 4228128799) (lf 4228358193) (lf 61029808136231) (lf 13422960712)) (node (lf 26391030824968) (lf 8560226109437932765320) (lf 69826438291503) (lf 139650460008506))) (node (node (lf 1302673) (lf 97318457376912) (lf 990910679573217428) (lf 3326217)) (node (lf 17593863946260) (lf 105015911276715) (lf 14832804045) (lf 3309935)) (node (lf 270367) (lf 5704818755) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 7382859856) (lf 128657222615126))) (node (node (lf 1237141) (lf 103915996995733) (lf 972895731106496662) (lf 3277077)) (node (lf 1270046982769180699) (lf 103916399665309) (lf 69825364418591) (lf 14227767301)) (node (lf 3557105701) (lf 56630687883331) (lf 130307900334251) (lf 117659019165736)) (node (lf 1417261) (lf 8707854109071898132676) (lf 140754200232120) (lf 1417261)))) (node (node (node (lf 188423) (lf 3288719403) (lf 8781650092566125297862) (lf 8523735135)) (node (lf 14295441557) (lf 855785096552530086) (lf 6376087579) (lf 3162411)) (node (lf 12684861595) (lf 105015911309487) (lf 51683221176352) (lf 17046683655)) (node (lf 127005875314855) (lf 128106595147973) (lf 15906726061) (lf 119858981978166))) (node (node (lf 9887797121271134814212) (lf 16040452263) (lf 1794259) (lf 3162371)) (node (lf 10256777044239291965446) (lf 1116994424628740264) (lf 6241869901) (lf 3195211)) (node (lf 6375858207) (lf 4161241136) (lf 60480052314150) (lf 14362484822)) (node (lf 128105521160359) (lf 1663051) (lf 131407411994799) (lf 126457259802696))) (node (node (lf 1695903) (lf 1482931) (lf 1761367) (lf 3260685)) (node (lf 101715094462601) (lf 855787295844155546) (lf 6376087639) (lf 3187075)) (node (lf 88521290514576) (lf 97926090784102505085681668) (lf 128108608430249) (lf 116558433779736)) (node (lf 1400875) (lf 7315497029) (lf 7248412720) (lf 128657491050586))) (node (node (lf 1269911) (lf 846777897163571364) (lf 136903762043093) (lf 3227927)) (node (lf 120409073885339) (lf 12685058221) (lf 122610245099679) (lf 15704342533)) (node (lf 11544101029) (lf 98531217821735768159698950) (lf 131407411765419) (lf 136350717116456)) (node (lf 4094042157) (lf 7449747535) (lf 1040475) (lf 4094042157)))) (node (node (node (lf 40134926082057) (lf 3154468903) (lf 5436448841) (lf 69826371108926)) (node (lf 99516339658901) (lf 855784546461073558) (lf 122610379350171) (lf 3277117)) (node (lf 14832378013) (lf 140200551866527) (lf 15705358563) (lf 11275477032)) (node (lf 126456052433063) (lf 119310502125705) (lf 8523735147) (lf 139650191573046))) (node (node (lf 1417373) (lf 3288719401) (lf 6174711828) (lf 3227907)) (node (lf 118208171548823) (lf 1531963) (lf 6241820749) (lf 3195229)) (node (lf 10671579287) (lf 4026925088) (lf 131407277777063) (lf 15436226662)) (node (lf 128105521160357) (lf 129206509478091) (lf 140203773452463) (lf 117661971955796))) (node (node (lf 139273) (lf 1482805) (lf 5839044630) (lf 3211535)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 6376054863) (lf 3309947)) (node (lf 2886000675) (lf 14228750533) (lf 128108541313192) (lf 128653061865496)) (node (lf 10994736881380318609451) (lf 13758980293) (lf 15168323762) (lf 136354877866086))) (node (node (lf 1728667) (lf 846777897163456660) (lf 136903762043033) (lf 3195163)) (node (lf 14698373275) (lf 4228341815) (lf 140202699579551) (lf 10200743943)) (node (lf 56627600613411) (lf 127008023109831) (lf 1071986469458493610) (lf 109963242962996)) (node (lf 7315365933) (lf 7449731143) (lf 745531) (lf 7315365933))))) (node (node (node (node (lf 548899) (lf 11879686309) (lf 16040730831) (lf 15906611389)) (node (lf 46732801155093) (lf 3691298838) (lf 1117012018962530504) (lf 3227941)) (node (lf 4093911069) (lf 4228309023) (lf 1144036915261587614) (lf 13422362631)) (node (lf 56628003266595) (lf 44535120453701) (lf 7315742797) (lf 128654940913716))) (node (node (lf 92369178460297) (lf 11879702695) (lf 114912791167120) (lf 140754603065566)) (node (lf 1237015) (lf 136901614297257) (lf 999920078253867210) (lf 3342661)) (node (lf 1302559) (lf 1144019321196298398) (lf 7248314404) (lf 12482723857)) (node (lf 26391030841380) (lf 128107668971721) (lf 7449927727) (lf 126456320278586))) (node (node (lf 647199) (lf 401449) (lf 121510599237781) (lf 3178761)) (node (lf 118209782210711) (lf 105016045559963) (lf 121510733455517) (lf 3342687)) (node (lf 14966841503) (lf 4899512387) (lf 1071984270166999238) (lf 17046683665)) (node (lf 128105521160329) (lf 128657491853515) (lf 7449976881) (lf 139652204838996))) (node (node (lf 1319057) (lf 32988905898004) (lf 122609976533143) (lf 3178773)) (node (lf 7969822190145161560200) (lf 4094074909) (lf 52232909938767) (lf 12214255621)) (node (lf 3557072931) (lf 56630687899719) (lf 131407546245323) (lf 102265856147496)) (node (lf 102266259734699) (lf 14832738501) (lf 136904835801273) (lf 102266259734699)))) (node (node (node (lf 303109) (lf 15906349229) (lf 14966972615) (lf 140753327849660)) (node (lf 10182981059645553156100) (lf 101717107859607) (lf 1117012018828214424) (lf 3211559)) (node (lf 6241624093) (lf 69823216672815) (lf 6241787937) (lf 15435874311)) (node (lf 88859811084653856798556166) (lf 43985364631560) (lf 893005) (lf 109963377180726))) (node (node (lf 368669) (lf 12819226795) (lf 1745107) (lf 140203706269886)) (node (lf 47832447049751) (lf 136901614280857) (lf 999919527894007962) (lf 3293511)) (node (lf 6375612447) (lf 4228358177) (lf 7382818886) (lf 14227767313)) (node (lf 92919941079177) (lf 8560262138234951729288) (lf 110621361574202983892762670) (lf 116561655005256))) (node (node (lf 1433745) (lf 97318323159184) (lf 972894631594852500) (lf 3178765)) (node (lf 17593863946248) (lf 105015911211163) (lf 14832803997) (lf 3342703)) (node (lf 2214830105) (lf 5167980613) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 7382859824) (lf 136353804124246))) (node (node (lf 1269909) (lf 103916265447573) (lf 999917878962077846) (lf 3326229)) (node (lf 1270064574955225115) (lf 12685107381) (lf 105785658223678075989245982) (lf 14362001413)) (node (lf 3557138469) (lf 56630687948871) (lf 130307900137643) (lf 119858042454056)) (node (lf 3288703019) (lf 1695823) (lf 136904768684216) (lf 3288703019)))) (node (node (node (lf 319495) (lf 3288719399) (lf 1712209) (lf 8523735103)) (node (lf 12147990677) (lf 855785096552530070) (lf 423388948615217178) (lf 3195179)) (node (lf 14832345243) (lf 105015911309471) (lf 6308888608) (lf 10200743953)) (node (lf 127005875364007) (lf 119311039013063) (lf 130307833036972) (lf 126456051843126))) (node (node (lf 1286289) (lf 16040583343) (lf 1744981) (lf 3187075)) (node (lf 12282175639) (lf 1116994424628740248) (lf 6241869853) (lf 3293515)) (node (lf 10805829783) (lf 4161241120) (lf 128108608643271) (lf 14630469649)) (node (lf 128104447402121) (lf 12175256455500821782594) (lf 140203773485263) (lf 128656283091016))) (node (node (lf 1695919) (lf 12550856883) (lf 52232641372183) (lf 3293453)) (node (lf 119307280507017) (lf 846779546229620890) (lf 6376087631) (lf 3195259)) (node (lf 88521290481808) (lf 117111747322053) (lf 136904835670185) (lf 117657945423896)) (node (lf 32438613270563) (lf 7315628109) (lf 1859795) (lf 136354072559706))) (node (node (lf 1466519) (lf 846777897163571348) (lf 119311441764505) (lf 3277079)) (node (lf 12550660251) (lf 12685058205) (lf 140202699612367) (lf 16643981317)) (node (lf 12080971941) (lf 118211393167559) (lf 129207851638955) (lf 139649252048936)) (node (lf 7315267629) (lf 5302214727) (lf 1040443) (lf 7315267629)))) (node (node (node (lf 79790579942186610048679940) (lf 4228243495) (lf 5436448841) (lf 141304358887647)) (node (lf 117108525703317) (lf 101717107974313) (lf 121510733439179) (lf 3309887)) (node (lf 12684861589) (lf 140200551833775) (lf 7315431461) (lf 12080021521)) (node (lf 1384489) (lf 128106595147913) (lf 7449960527) (lf 109963645616186))) (node (node (lf 1679517) (lf 3288719401) (lf 5704810516) (lf 3252619)) (node (lf 118209782161559) (lf 4228341803) (lf 6241820701) (lf 3277149)) (node (lf 12819095707) (lf 4765294659) (lf 128108608413863) (lf 15704342545)) (node (lf 128104447385737) (lf 129207314784459) (lf 1076488969238724782) (lf 119860995244116))) (node (node (lf 270353) (lf 33538661720085) (lf 51682885550102) (lf 3244303)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 8523604055) (lf 1187845)) (node (lf 23092294615075) (lf 1630279) (lf 136355079848104) (lf 136349643374616)) (node (lf 102816082665643) (lf 14832738507) (lf 2039929) (lf 139653412798566))) (node (node (lf 945853788618670228) (lf 1499191) (lf 136903762026697) (lf 3244315)) (node (lf 981886983952629915) (lf 4228341807) (lf 1144036915530088654) (lf 11274616839)) (node (lf 30239724216359) (lf 117661570236615) (lf 1062978719843958954) (lf 116560312827956)) (node (lf 11879686315) (lf 7449862223) (lf 1702429935492874298) (lf 11879686315))))) (node (node (node (node (lf 1161964990027055108) (lf 12685025453) (lf 13893198023) (lf 17181802716)) (node (lf 46732801187861) (lf 34088551759894) (lf 977398781112287384) (lf 3309861)) (node (lf 6241394717) (lf 8523341879) (lf 6376104017) (lf 14227767303)) (node (lf 56628540137507) (lf 40136939708425) (lf 7315742765) (lf 136351522422836))) (node (node (lf 109961364504713) (lf 12819243183) (lf 114912656949392) (lf 140754603065534)) (node (lf 30238650343447) (lf 136901614297241) (lf 999920078253867162) (lf 3162439)) (node (lf 2214846491) (lf 1144019321196232862) (lf 7248314404) (lf 12483436602)) (node (lf 22542538801160) (lf 8560262142083443769540) (lf 8523735119) (lf 128655343566906))) (node (node (lf 647215) (lf 97318524526761) (lf 121510330671253) (lf 3211529)) (node (lf 1253401) (lf 103916399648939) (lf 14832853197) (lf 3211631)) (node (lf 1318945) (lf 46734412128323) (lf 1071984270166999206) (lf 17046839422)) (node (lf 6789194545579406164104) (lf 1679437) (lf 7449747505) (lf 119861129461846))) (node (node (lf 1450129) (lf 101716973740197) (lf 999917878962176198) (lf 3195157)) (node (lf 1269787) (lf 11658617006051033448476) (lf 52232909938719) (lf 12482723845)) (node (lf 29140078370853) (lf 47834057990211) (lf 131407546245291) (lf 109962437656616)) (node (lf 128654538801323) (lf 15906480325) (lf 140754200363224) (lf 128654538801323)))) (node (node (node (lf 565253) (lf 8707709976289488486564) (lf 16040714439) (lf 15839494332)) (node (lf 10537345173) (lf 105015642841255) (lf 1794139) (lf 3227943)) (node (lf 3394471143134332141588) (lf 69823216672799) (lf 6308986960) (lf 15704342535)) (node (lf 100617059377319) (lf 43985364615176) (lf 892973) (lf 116560447045686))) (node (node (lf 630813) (lf 16040452267) (lf 14698602707) (lf 17249067257)) (node (lf 10256632915856673923078) (lf 136901614182553) (lf 1810525) (lf 3342663)) (node (lf 4228112407) (lf 4228259873) (lf 7382818854) (lf 14228267092)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 140203773485287) (lf 117661166649416))) (node (node (lf 1695889) (lf 12282405043) (lf 990909030104334484) (lf 3195149)) (node (lf 17593863929864) (lf 855787295844221098) (lf 995415378645057692) (lf 3252619)) (node (lf 270365) (lf 5704851525) (lf 136904835915977) (lf 102264782405656)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 60480387940400) (lf 139652339056726))) (node (node (lf 1466517) (lf 101716973625493) (lf 999917328870719638) (lf 3162391)) (node (lf 12550643867) (lf 12685107373) (lf 122610245099727) (lf 14630469637)) (node (lf 88253503491431971867082756) (lf 98530627489893313900199942) (lf 131407411962059) (lf 126455112319016)) (node (lf 3020251173) (lf 5436465223) (lf 1153058409375531192) (lf 3020251173)))) (node (node (node (lf 581639) (lf 4228259887) (lf 5436465225) (lf 8523604031)) (node (lf 14295474325) (lf 828762948696850582) (lf 122610379350227) (lf 3244331)) (node (lf 10805813397) (lf 140200551866551) (lf 6174670880) (lf 10201735192)) (node (lf 100067236446375) (lf 128107132035271) (lf 1957999) (lf 128655075131446))) (node (node (lf 1417361) (lf 8781505959783715651750) (lf 51132995510293) (lf 3195139)) (node (lf 14429659287) (lf 1116994424628641944) (lf 51133398294605) (lf 3342667)) (node (lf 12819112095) (lf 34088887386144) (lf 128108608643239) (lf 14630920282)) (node (lf 128104984289445) (lf 12175328513094859710530) (lf 140203773485231) (lf 136352864600136))) (node (node (lf 113261375897744) (lf 1499315) (lf 6308945990) (lf 3326221)) (node (lf 101715094446217) (lf 855786745484361882) (lf 8523604059) (lf 3219847)) (node (lf 2617548835) (lf 13691846853) (lf 136355080093896) (lf 119856968712216)) (node (lf 10994520702001000833058) (lf 3984911095072614334532) (lf 1859763) (lf 139652607492186))) (node (node (lf 1728663) (lf 828761849185206420) (lf 136903762043081) (lf 3326231)) (node (lf 14698143899) (lf 851282596235411612) (lf 140202699612319) (lf 17046683653)) (node (lf 12081004709) (lf 127007486189767) (lf 1071986469458690250) (lf 100067638165556)) (node (lf 4094009381) (lf 6375989323) (lf 876635) (lf 4094009381)))) (node (node (node (lf 79791760533807327459983364) (lf 7449468967) (lf 663629) (lf 141304358887615)) (node (lf 117110136316053) (lf 101717107974297) (lf 121510733439131) (lf 3350935)) (node (lf 14832345237) (lf 140200551833759) (lf 884804) (lf 12080783412)) (node (lf 26940786663461) (lf 128107668906181) (lf 7449960495) (lf 116560715481146))) (node (node (lf 1679533) (lf 401455) (lf 50583239688212) (lf 3260675)) (node (lf 12282224791) (lf 279256166205571098) (lf 12839352759550854397980) (lf 3342685)) (node (lf 14966579355) (lf 5033730115) (lf 131407143526567) (lf 15704662122)) (node (lf 101716705222793) (lf 129207314800843) (lf 1144045712696787118) (lf 126458065109076))) (node (node (lf 401425) (lf 4026966052) (lf 122610110881991) (lf 3260687)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 6376054815) (lf 10200743941)) (node (lf 1351717) (lf 47833655337027) (lf 1925227) (lf 139648178307096)) (node (lf 129204361732267) (lf 15906480331) (lf 141303956185305) (lf 136355146301546))) (node (node (lf 1220629) (lf 34638307581975) (lf 119311307448473) (lf 3277083)) (node (lf 1286173) (lf 4228341791) (lf 1004422578034032798) (lf 12080021511)) (node (lf 56628003282983) (lf 126457663258823) (lf 1071985919098699946) (lf 117659824472116)) (node (lf 11611234469) (lf 14027448523) (lf 17248919773) (lf 11611234469))))) (node (node (node (node (lf 73733) (lf 12684992677) (lf 14966972619) (lf 17181802684)) (node (lf 10182836931263069331460) (lf 105015777091751) (lf 1117012018962530456) (lf 3326245)) (node (lf 4093878293) (lf 8523341871) (lf 6376103969) (lf 14362001415)) (node (lf 56628540203047) (lf 43985364631620) (lf 7315742797) (lf 139650057355316))) (node (node (lf 109962438246537) (lf 16040468655) (lf 14430150867) (lf 140754602934462)) (node (lf 47830836387863) (lf 101716973658265) (lf 999920078253801626) (lf 3211591)) (node (lf 2214846487) (lf 1144019320927797406) (lf 1892455) (lf 13422362641)) (node (lf 26391030841352) (lf 7969930299079227113608) (lf 8523735087) (lf 136351925076026))) (node (node (lf 9961593105864873607174) (lf 97318457409680) (lf 990910679573217476) (lf 3227913)) (node (lf 18143619768341) (lf 103916399583387) (lf 14832853149) (lf 3285391)) (node (lf 2214846489) (lf 5167947843) (lf 1044962122311188646) (lf 92369177608216)) (node (lf 8560118009301034123428) (lf 5167996997) (lf 7315529777) (lf 126458199326806))) (node (node (lf 1712273) (lf 101716973740181) (lf 999917878962176150) (lf 3227925)) (node (lf 32437673631771) (lf 103916399665325) (lf 69825364418639) (lf 13422362629)) (node (lf 3020234789) (lf 56630151012419) (lf 130307900334283) (lf 116559507521576)) (node (lf 128655344107691) (lf 15906611405) (lf 140754200363192) (lf 128655344107691)))) (node (node (node (lf 73735) (lf 1433647) (lf 16040845519) (lf 2089087)) (node (lf 12147957909) (lf 105015642742935) (lf 6376104027) (lf 3309863)) (node (lf 10537361557) (lf 96114251522628260181950494) (lf 6308986912) (lf 16643981319)) (node (lf 127005338443943) (lf 119310502125765) (lf 15906726093) (lf 117659958689846))) (node (node (lf 630829) (lf 12819226791) (lf 1761491) (lf 17249059064)) (node (lf 10256777031044749778950) (lf 833265998702641304) (lf 6241869909) (lf 3162443)) (node (lf 6375596055) (lf 4094042145) (lf 6912786470) (lf 14362001425)) (node (lf 101716168335497) (lf 8560262142083443753096) (lf 131407411994831) (lf 119860189937736))) (node (node (lf 1433759) (lf 12550840499) (lf 990910679573102740) (lf 3244301)) (node (lf 119307280507029) (lf 855787295844221082) (lf 1826911) (lf 3162491)) (node (lf 270361) (lf 5704884293) (lf 136904835915945) (lf 109961363914776)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 7382630448) (lf 126458467762266))) (node (node (lf 1728661) (lf 103915996881045) (lf 119311441764553) (lf 3211543)) (node (lf 14698127515) (lf 12685107357) (lf 140202699612375) (lf 15435874309)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 131407411962027) (lf 128654135607336)) (node (lf 3288703013) (lf 6376005711) (lf 1040491) (lf 3288703013)))) (node (node (node (lf 1122313) (lf 7449485359) (lf 663631) (lf 69826438225983)) (node (lf 14295670933) (lf 855785096552431766) (lf 122610379350219) (lf 3309867)) (node (lf 12684894365) (lf 140200551866543) (lf 15772475619) (lf 11274616849)) (node (lf 126455515512999) (lf 128107668906183) (lf 7449960551) (lf 136351656640566))) (node (node (lf 1679505) (lf 1450033) (lf 6174711876) (lf 3219847)) (node (lf 100615985504407) (lf 1116994424494424216) (lf 51133398294557) (lf 3178845)) (node (lf 14966595743) (lf 4161142816) (lf 131407277777095) (lf 15435874321)) (node (lf 101716168319113) (lf 12175328519692063703115) (lf 140203773452495) (lf 139651399532616))) (node (node (lf 1187857) (lf 1532083) (lf 6308945942) (lf 3162383)) (node (lf 119309428007061) (lf 1548349) (lf 6376087583) (lf 3277179)) (node (lf 2885984291) (lf 14228717765) (lf 136355080093864) (lf 126454038577176)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 1728691) (lf 128658296356966))) (node (node (lf 1466523) (lf 846776247694688404) (lf 119311441666201) (lf 3162395)) (node (lf 120409073901723) (lf 1564735) (lf 140202699579599) (lf 1187847)) (node (lf 1368103) (lf 127008023060679) (lf 1071986469458690218) (lf 102266661453876)) (node (lf 7315234853) (lf 6375989319) (lf 876603) (lf 7315234853)))) (node (node (node (lf 79791760605864921497911300) (lf 7449600047) (lf 663625) (lf 141304358756543)) (node (lf 117110136348821) (lf 136901614297269) (lf 121510733373595) (lf 3178821)) (node (lf 14832607389) (lf 860289795624386718) (lf 884772) (lf 12214255633)) (node (lf 22542605918217) (lf 119310502109321) (lf 8523735143) (lf 117660227125306))) (node (node (lf 112161730035856) (lf 3288703017) (lf 121510330785941) (lf 3326211)) (node (lf 14429708439) (lf 105016045559987) (lf 121510733455565) (lf 3211615)) (node (lf 12819095703) (lf 40686628405315) (lf 127008828350631) (lf 16643981329)) (node (lf 128105521225897) (lf 119860593524939) (lf 1144045712428351662) (lf 128657088397396))) (node (node (lf 663569) (lf 4026966036) (lf 122610110881943) (lf 3293455)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 8523604047) (lf 11274616837)) (node (lf 2751766563) (lf 47834058006599) (lf 495455339819909162) (lf 98967321215016)) (node (lf 129205167038635) (lf 14027432133) (lf 141303956185273) (lf 139653681234026))) (node (node (lf 29139004497941) (lf 4161200166) (lf 136903762026649) (lf 3178789)) (node (lf 1946378261) (lf 8523341883) (lf 1144036915530088606) (lf 12214255623)) (node (lf 56628540153895) (lf 126458200178887) (lf 1941613) (lf 119858847760436)) (node (lf 12684992683) (lf 14027448519) (lf 17248919741) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a23f1c09d0895 0x196402347e58176 0x18d436a86588fcf 0x61c3f4c005008e) (w 0xddc23247eb830a 0xef427984a28fdb 0x16442c7803e8fdf 0x1fce1ad84548fe3)) (q (w 0x188a3fac62d0c49 0x57428f47f78c5a 0x192a3fdc57f0ff3 0xc431887fd8da2) (w 0x12400c0050fff 0x165c29648038c62 0xc431b864c900b 0x1fc2404c659100f))) (q (q (w 0x131401f480b85de 0x140b587fe901b 0x203e1b1852a8fff 0x176231ac6350009) (w 0x17f431148118a2e 0x205605484569027 0x10da40bc17f04fd 0x2a41404819869a)) (q (w 0x207607c84a49037 0x207e16781430949 0x10e2410c42b0bb1 0x209603d882380fa) (w 0x1482413c0ab0fd5 0x76c16848298682 0x20b61ee86049057 0x152417c17f0a59)))) (q (q (q (w 0x57413b48318466 0x20c620688309067 0x20d6213847108cd 0x1482416c3db1059) (w 0xa7c14a4837869a 0x11bc2344839849a 0xdac22a483b884e 0x1b3435444e389c6)) (q (w 0x151a41ec65b0d53 0xfec295483f86ee 0x20ea420c36b08aa 0x24130484386ee) (w 0x211e37088458016 0x1482346c6cd0d19 0x14aa424c00d0016 0x13bc236484b86c2))) (q (q (w 0x213e15485ea909b 0x2146126829b0529 0x11a2429c4f108d9 0x2421d4855884e) (w 0x11c42f44857801a 0x13b41de84aa90b3 0x93414f829290b7 0x217e17582ce90bb)) (q (w 0x213a33cc6d50cf1 0x1b4433b48618aa6 0x218e1a984468cef 0x14aa432c29f0bd1) (w 0x8bc02a486786b6 0x2400380cc90d3 0x21b61bb854290d7 0x13dc437c5b70c45))))) (q (q (q (q (w 0x94c18a82ce90e3 0x21d60c8854490e7 0x14aa43bc59f0a59 0x137c30c48798b3e) (w 0x21f607c82d490f7 0xe3243fc4cf0a25 0x53c0664881883e 0x221600480071107)) (q (w 0x15da443c0f90955 0x107c28948898baa 0xcdc2e285129117 0x11c3208660911b) (w 0x3400388808c83 0x223e07c807a8cc3 0x1732448c2430351 0x11e42f545cd8afe))) (q (q (w 0x225615585e69127 0x9fa44bc2ab0bd1 0xd6c2a5489982ee 0x2276268850e9137) (w 0x204244fc1770a95 0x11cc42a48a1849e 0x228e1ba854290ab 0x11b2406c4c71019)) (q (w 0x10b425588a580e2 0x1f3423887c2914f 0x22ae1f183589153 0x1292456c1910399) (w 0xf641ac48af8852 0x1abe36886ae9163 0x147242dc42d10b5 0x20c12f48b3869a)))) (q (q (q (w 0x22de1b18454916b 0x10e2401c6331005 0x120438a88b98106 0x22f60e487189177) (w 0x20da45fc5ef0e89 0x192c01848c182d2 0x23162fb87249187 0x10da463c5510a85)) (q (w 0x160445948c9895e 0x233641387209197 0x972467c57f0a3d 0x5dc29648d185b2) (w 0x15c05287ea91a7 0x32a46ac6f70db6 0x28c23648d7829e 0x236e16c833291b3))) (q (q (w 0x53c28948dd829e 0x238603f825e91bf 0x238e0a48303066d 0x239618180ab0501) (w 0x1a9c023818906da 0x1bdc02b86590d16 0x18dc31a48e78426 0xe0c1f688e711d3)) (q (w 0x14ac2e485cb0676 0x66c37b86db0a5a 0x23ae20f85c891cf 0x23b60b688030cfd) (w 0x1474296815511cd 0x239e39e85810b2e 0xce2477c0a90505 0x1162478c1f503de)))))) (q (q (q (q (q (w 0x1ff434448f38152 0xca412f47fd8062 0x107c04e85d10e3a 0x154403e87290906) (w 0x18c03081cf01b2 0x133c28748f580ca 0x1654306862b095a 0xb5c194832b0b96)) (q (w 0x202402348f785ee 0xf2447cc14d1013 0x172c2e883390b36 0x171443f862a91f7) (w 0xd2431a487f8b2a 0x196439686358c6e 0x105c394804708fa 0xcb443f85c9083e))) (q (q (w 0xc043a288f711f6 0x1c740b1816b060a 0x9fc17b88f5054e 0x176c37b86db00ae) (w 0x2a438a80ab0146 0x1cc40ae851b0506 0x62c474868a8c6f 0x17442e4821711eb)) (q (w 0x15443948343083e 0x18dc0bb81550392 0x1bdc36d806500c2 0x146c39c819b02ba) (w 0x1fc0a580c88c6f 0x19fc018816d11ef 0x62c34486330c96 0x11cc0f782170e2a)))) (q (q (q (w 0x107c39685d10b92 0x154439488b30696 0x15c0bb81550392 0x1bdc36d806500c2) (w 0x146c39c819b02ba 0x23f60a7833891f7 0x21fa47dc8fb0505 0x18cc32580310296)) (q (w 0x29417b80470cae 0x167438a874504fe 0x1724239859b0b32 0x22cc1a5841f0e5a) (w 0x146c37b86db00ae 0xddc1d4487f83de 0x23fe03380610aa2 0x21fc2ce815511e9))) (q (q (w 0xd0c20f85d10b92 0x18dc47d88ff0e52 0x1ce40cd86f70db6 0x97a31bc51b0682) (w 0xc403f887f85c6 0x1431886330c96 0x5ac37b86db00ae 0x1c541a5834302c6)) (q (w 0xa6c15087290e3a 0x6440e481c50aa2 0xd42c986370e42 0x1cf40328061006e) (w 0x18c6473873902ba 0x1cf431bc5810a39 0x1c52318c63111f7 0xd3439648ff91de))))) (q (q (q (q (w 0x240623a84710e52 0x147448088ff0e61 0x64415687210b02 0x153c0e481cf02ee) (w 0x239c39c86310e82 0x57439e806500c2 0x1c8405480ca8c63 0x18b430248e7853e)) (q (w 0x240e16b827091ff 0x239a482c24f1189 0xbac46248e7829e 0x239c483c271118b) (w 0x1c740ae873d120a 0x64480873102d2 0xd34396847f0e2a 0x2002473c6310e32))) (q (q (w 0x1bdc36d80570102 0x242e46282769213 0x243621c84bb1001 0x1c541a783491212) (w 0x1ca423d84810e5a 0x1bdc36d805711ce 0x18c438c815f02ce 0x68406648e791f6)) (q (w 0x10ea47dc14f0672 0x1472484c729069a 0x161e2c3890f869e 0x9c247dc2d711f5) (w 0xcca488c73d120a 0x934489c72105f2 0x1c9403e814f04ea 0x244416b82eb11f6)))) (q (q (q (w 0x1c640b4871d02ba 0xbe414049118c62 0x1c8448bc725122b 0x9e405180bb05d6) (w 0x2466031806101b2 0xd3448c807d0875 0x11dc23987290e5a 0x1c740ae89110e2a)) (q (w 0x2446318871902d2 0x1ca448cc8b30e59 0x14ba48dc47708e6 0x105428a491d82fe) (w 0x196c04580470212 0x19c4319863b0cc6 0x4b411c80b10cda 0x9dc16b83330672))) (q (q (w 0x53c06680cb00fa 0x1b6c02b827b049a 0x22e00c871d0dee 0x113248fc57f0c19) (w 0x9da490c4ad0682 0x22c15a4923920a 0x1c64219846f0e52 0xad2045c7150e62)) (q (w 0x2c2492c277049a 0x68431980cb0cda 0xccc19c864b05fa 0x1c940a7827b0062) (w 0x23ec17582b50102 0x1b6c02b892505ae 0x161c38a871d0dee 0x1cc4488808b0e5a))))))) (q (q (q (q (q (q (w 0x1c640ae816902ce 0x68639e88e70c62 0x18ce2bf84ad0c19 0x243247dc51d086e) (w 0x1b6c02b88fb0692 0x1f413585870dee 0x1cb438e873d0342 0x239c39889110116)) (q (w 0x1c640b4816702be 0x1832045c15d0c62 0x146c21b84ad118a 0x11cc48d872d0afe) (w 0x1c7439e87310116 0x22e318871902d2 0x241448380d71215 0x686228815d090e))) (q (q (w 0x23160b488c50e39 0x5a438e81a10e79 0x239c04586310e32 0x68605489148117) (w 0x1832473c14f0191 0x110c01b80350b26 0xd741c4408b8116 0xd2c28e44438686)) (q (w 0x1cf40458922920b 0x1c640b4871d02ba 0x18c438c88c50c62 0x1654296408b8e7a) (w 0x18415181ce8c63 0x107c2e848c580ca 0x242e0ce85ca920f 0x9da440c34d1101)))) (q (q (q (w 0x14642ec490d85d6 0x246e1e084aa9223 0x1cf2491c14f1115 0xaa42f34925917e) (w 0x24a616b860c924f 0x22c495c5810a3d 0xa8c14a492d8e7a 0x18415188ac925f)) (q (w 0x1344286493180ca 0x172a49ac41f1267 0xd641d449378486 0x18403a80da9273) (w 0x28c22b493b80c6 0x20c139871c927b 0xb64392493f80fa 0xcc24a84cc9283))) (q (q (w 0x115c3984495806e 0x143a4a1c4cf0146 0x5a41304945829e 0x1c5441180da928f) (w 0x252e40a87149293 0x69a4a6c35b074d 0x5a4290494f8486 0x1844a2894892a3)) (q (w 0x250c26784ad00c6 0x1f403d49438e5a 0x1cc422b84390146 0xdfc49c49498e5a) (w 0x19c030804d006e 0x254e4a287149273 0x1cc445b87290902 0x12b44a449558e72))))) (q (q (q (q (w 0x13427e8499099e 0x1c8224ac4950092 0x22ec38e824d102a 0x1cb43988715090a) (w 0x255e40c87289293 0x12b439689490902 0x17dc12081d69293 0xcc415e8739030e)) (q (w 0xbe416c855104fe 0x3ac390871d0562 0x18e431d867b0d2a 0xd0404280050752) (w 0x10e4055835b0676 0x18422b8455086e 0x1c7437b86db00ce 0x614296463b8e42))) (q (q (w 0x16542d6873912b3 0x18ec2fb873d0afa 0x12c01a872503c6 0x18ee13d84cf095a) (w 0x18ec039806d01b1 0x1754031806104ae 0x18ec12a87208c77 0x2524241848704a2)) (q (w 0x1cc44a184cf092a 0x13f424b848d0e5a 0x1242818049009a 0x2ec0704495809a) (w 0x250e28b85748c77 0x9724a4c34d0a49 0x107c286495b82d2 0x154c417871892bb)))) (q (q (q (w 0x2586041826092bf 0xeb24b1c4750bd5 0x1841bb854d08ea 0x95c2ec496580ce) (w 0x11a4b4c51712cf 0xc3419d836d107a 0x1864296852b0436 0x105c4b487390b3e)) (q (w 0x1bdc02b84370a1a 0x1c942f7873d08a2 0x1472186c95d0be6 0x133c186483d8afe) (w 0xe9a186c7450e5a 0x117c14c496b90ce 0xd6c39283a704a6 0x5dc1ac85f305ee))) (q (q (w 0x167c29686190a56 0x19c03080370e72 0x1c924b6c745099e 0x1764129896f8be6) (w 0x1cf43a2896d0a2e 0x133c4ae87290bde 0x10b4256830d0e42 0x125401b8033099a)) (q (w 0x11e444b430d8e8a 0xc3427784cc92db 0xc3601b8033092a 0x147a24ac341074d) (w 0xd04225497182d2 0x25d604b827692e7 0xbdc4bbc5950c49 0xbdc4bb85ca92f3)))))) (q (q (q (q (q (w 0x25ce03e897292f7 0x181a4bec2f7066d 0x5fc0d1497f8afe 0x260e04880da9303) (w 0x2616031806108c6 0x245a4c3c2f90e49 0x2d441d498984ae 0xc344ae8729130a)) (q (w 0x133c4a984ad099e 0x2574394846f095a 0x254e256830d099e 0xe9a4c2c5970a55) (w 0xa94070498b888a 0x263603180610176 0xb3a4c7c09d01c5 0x130427e4991849e))) (q (q (w 0x254c186804d0092 0x254e49e8292861b 0x7924c5c98b01b5 0x28c14049938ade) (w 0x1e44c985d8932b 0x18ac12b82cd059e 0x1804186804b006a 0x265e1a0851c9327)) (q (w 0x246a4ccc3a70e51 0x109c3f6499b81f2 0x267e2688944933b 0x109c49d87310e2a) (w 0x1ca221fc4ad087e 0x1c54051835b1316 0x251422b845512ba 0x18c030893b89a2)))) (q (q (q (w 0x14824c5c4ad00ce 0x265423349a182ba 0xc3421f898b0e62 0x115a21fc72105ee) (w 0x264c313498b89a2 0x268e2f88744932b 0x107c4d2c14f0a29 0x1cc42378729134f)) (q (w 0x267e38a84ad133e 0x11f439889350e51 0x12b4266899f08e6 0x267e39a8033006e) (w 0x26a603e80a301b1 0x9fa32dc65b008d 0x181a4d5c281104e 0x109c23249ad85ae))) (q (q (w 0x26c612885d8935f 0xe1a4d9c25703c5 0x1c524dac363083e 0xab438c49b781b6) (w 0xcc40a782430e2a 0x1c624dcc2d70666 0xbac18f49bb926e 0x18ac060843e937b)) (q (w 0xd6c233852b0b2a 0x17c43a2842708ca 0x10fe186899f0e6a 0x26fe1aa80690895) (w 0x119c21f8739133a 0xc344cf8037084e 0x10fc49d8730887f 0x19c0318061095a))))) (q (q (q (q (w 0xdc266899f0e6a 0x17144be443f8066 0x17642b6852b0c56 0x107c39483770e72) (w 0xf041ad814f0a2a 0x1c5403980710956 0x24ee216804d006e 0x189c4c9c9930e49)) (q (w 0x1c8414082f705f2 0x119c051893b0176 0xc3421f842d08ca 0x1c4167493b895a) (w 0x27061a68386933f 0xddc39489c3883e 0xd6c43c8739138b 0x10b4260872d08ca))) (q (q (w 0x24ec3a2830d087e 0x271e2d686229277 0x10b44e4c0c108d9 0x176c186848b06ee) (w 0x27024e5c43f1276 0x1ca4236841f06b6 0xc344e584770176 0x10fc396893b085a)) (q (w 0x27362e283369397 0x1c5417b814f0a2a 0xdf40bb84770532 0xd6c230852f0a56) (w 0x27242ea8739009a 0x272612a85d888c3 0xc3425689cb08c2 0x118621f893b085a)))) (q (q (q (w 0x7340e482650565 0x14bc0bb817f0e32 0xe5c390806500c2 0x176c026837d08ee) (w 0x10b42ec873906b6 0x2714230843f1276 0x2622132c72d06b6 0x1c84216846d0146)) (q (w 0x265618689949313 0x26224e2c3050e89 0x1764186843f08c2 0x99621f842d04ca) (w 0x261a4c4c3050e41 0x261e4e282f7132a 0x166439c85170e79 0x15cc16a49958b3e))) (q (q (w 0x1cf407c84ab138b 0x17542f985ef0e4a 0x1ce443388a69397 0x165449685170ada) (w 0xc344e587450c56 0x24ec21f8265085a 0x188c30082d29397 0x12ac18f856d0ae6)) (q (w 0xc34025804900e2 0xc7a4e7c5d5087e 0x724159826d111e 0xe5c0bf8719039a) (w 0xd6c1be852f08ee 0x12402689cf08da 0x10b4186806500c2 0x175439085db087e)))))))) (q (q (q (q (q (q (q (w 0x12c28b81990e72 0x9940258049064e 0x24b44e5893b08c2 0x99621f84c11276) (w 0x1cc2136c35b11b1 0x78c2bb426584ca 0x17644d9857688c3 0x28c4c48280911f)) (q (w 0x2626237899c9277 0x12aa4cec243066d 0x24ec23349b38ae6 0xc3421f8731085a) (w 0x119c06087450e42 0x1cc4186843f085a 0x16ec2b684aa9277 0x11942f2853701f2))) (q (q (w 0x1240268623063e 0x10b423385e90512 0x10fc398830d0c4e 0x9943a0893b0c5a) (w 0xa2418f89670096 0x24ec31686270bd2 0xc34025804908ce 0x1d0421f8731085a)) (q (w 0x17cc3a2493b84ca 0x107c48083869397 0xd6c49d84750e52 0x99639882650e82) (w 0xa0249dc14f0665 0x28c0608721130e 0x1cc4216826508da 0x22fa132c30d087e)))) (q (q (q (w 0x176245fc5e50c5a 0x22fc39e498784a6 0x130448c48bf925a 0x22fc2a687290b02) (w 0x1cb245fc43f0e7a 0x10fc25684c11032 0xeba4e7c54d0e52 0x255c03380611176)) (q (w 0xdc1ac82510e3a 0x145c25685d90e5a 0x10fc26089cf117e 0x255e4e58724917f) (w 0x22fe21f8431117d 0x1d124e5c2530531 0x273e2ca859f0c46 0x1841ad83631331))) (q (q (w 0x90c2e8499980ce 0x25524e9c57f13a3 0x12b43a284db08a2 0x147a4aac265117e) (w 0x93449f49d58b1a 0x257c49d872105ae 0xea438a871d0bc6 0xd0439484811176)) (q (w 0x10dc21c835b06c6 0x1cb403380610a56 0x273c25682650982 0x189c17b88bf0e72) (w 0x10fc4aa862d061a 0x107c1b189c09177 0x26641a08436927f 0x14aa4aac4db08aa))))) (q (q (q (q (w 0x18b44e783591332 0x1cb401b89550e8a 0x10fc260830d095a 0x22fc39c88bb04ca) (w 0x1ca41bf83a69177 0x13421b8341069a 0x149c228806700c2 0x25560518458917f)) (q (w 0x14b245fc8bf0e59 0x155c2cf82a1119a 0x136c22b80a301b2 0x18c03080570db6) (w 0xda41b585270dee 0x264c31448cd80fa 0x9fc2ca82f705f2 0x52439087eb0a5a))) (q (q (w 0x114c06c850f0542 0x15c36d84ad0146 0xc3437b806300c2 0x1f4132836906d6) (w 0x163412085d092bf 0x1b6c284814d0062 0xbdc315499380ae 0x275e0fa8335139f)) (q (w 0x275c01881070671 0x14542e085c50a3e 0x196436a864d1326 0x1b6c2ca85a3008e) (w 0x36232cc6f700ae 0x1fac15387210166 0x15c36d80850e3a 0x1f437b806300c2)))) (q (q (q (w 0x11c10d83369327 0xc432586d10cae 0x57428f858d0b8e 0x18402b86db038a) (w 0x275e0bb86f700ca 0x1b6c15087eb0e41 0x275a4ecc6f700ae 0x11c11e85cf0a12)) (q (w 0xc432586d10cae 0x7140ae851f0b1a 0x14b40bb899313b2 0x257c22b84dd0cb2) (w 0x19402b86db0aae 0xda41b585270dee 0xea421c88cd0e8a 0xd3c03080670682))) (q (q (w 0x121c241835b086e 0x1144396830d117e 0x99445d843f0982 0x1b1c339464b895a) (w 0x196602380ad0cba 0x115410e882709ba 0x14ac420852f08b2 0x31432584370692)) (q (w 0x1b6c25688bf090e 0x114445d86f700ae 0x99421f84c10e5a 0x15d424d888e8c97) (w 0x145c2d686230bfa 0xc340258035125a 0xb8412e4673887e 0xc40438165111f)))))) (q (q (q (q (q (w 0x1c6436a864d0cca 0xea41b785510d4e 0x143c1ad83ed0202 0x15c36d84550a1a) (w 0x1ce437b806700c2 0x25520b2c729018a 0x19cc1d380db06b6 0x1f40b284db0e8a)) (q (w 0xd341a487290872 0x12b421b8341069e 0x1cb4033806300c2 0x1ce4132843f0982) (w 0x18ac17b899c82cb 0x1c6406384db0e8a 0x154421c845908aa 0xe9c1d7835b0a6e))) (q (q (w 0xd3438a84870e52 0x12b421b81650682 0x1cb4228806700c2 0x10fc39c82650982) (w 0x596325830d1176 0xd8c132c4d108a9 0x1f4c23d87ae861b 0x192e23d8354887f)) (q (w 0x195a326c5f50f65 0x17dc3d146578da2 0x22fe1be846c8ce7 0x189a466c5f70f91) (w 0x1c624aac31d09f2 0x11c4224495f92e2 0x20643cd4993884e 0x272e18a89ca933b)))) (q (q (q (w 0x129425584c50781 0x1e6a4ecc13b13af 0x205c3b349db8bee 0x17dc3bb49dd8f1a) (w 0xd343d749df8f06 0x278e2fc87d093c3 0x9fa4f2c5f50f21 0x50c19249e785f2)) (q (w 0xec01e82f493d3 0x27b61f6845493d7 0xeba4f7c4d90a26 0xfa0dbc1b9036e) (w 0xc824f8c4cb0992 0x20d2190c323009e 0xfa191c13f0286 0x128c1058111105a))) (q (q (w 0xec01c859293e7 0x27de0c8829093eb 0x2442352c6d10d49 0x15fc2bb407980f2) (w 0x11c32b864293f3 0x27f626d845693f7 0x17624ffc5f10f75 0x5dc0e24a01885a)) (q (w 0x13bc3154a03846e 0x281e2fa87be940b 0x17aa4cfc257133d 0x10b42334a098aa6) (w 0x283612782cc9417 0x1d42507c4810bd5 0x12040704a118152 0xd6c2a14a138042))))) (q (q (q (q (w 0x8406c4a158b2a 0x154c24085ec942f 0x28662c087be8bdb 0x1a8250dc5530bcd) (w 0x1f412f46a18daa 0xb3250fc2d7143b 0x84c13f4a2183c2 0x22241664a23842a)) (q (w 0x5dc05182829113 0x289e13e80c8944b 0x28a631384cf116d 0x194e01886c10ca5) (w 0x97a48fc91f0ba1 0x87413f4a2b8212 0x8040f24a2d843e 0x195e32b8046945f))) (q (q (w 0x181a518c1df0599 0x17bc3df4a338fe2 0x28de09e82ce946b 0xb3a51cc113059d) (w 0x15ac2544a3b84ae 0x28f628b854a8ad7 0xef428b85af0ae9 0x29061de8574947f)) (q (w 0x27da521c3bd0945 0x7ec1234a4584a6 0x291e0b781e483f7 0x542524c3d90781) (w 0x194123415180c6 0x54e0318152848f 0x922125c0650495 0x19c210424980ca)))) (q (q (q (w 0x109603384248843 0x24c2211c0670845 0x11e44c649318a9e 0x7ee03281fa931b) (w 0x21a525c1fd02e9 0x1c00f40878012 0x6e003801a803f 0xd4200ec0070039)) (q (w 0x541b74351801a 0xdc600a837086df 0x6221b6c01506d9 0x4c0c541898026) (w 0x2b600880ac8317 0x5b2058c0110161 0x24044416d8016 0x2be00880ae8113))) (q (q (w 0x284a42fc24f10bd 0xab42f64a13855a 0x29362cb880e8bdb 0x1e24cdc4311335) (w 0x4c3f5407980ee 0x209e00888268fd7 0x1231cc6390009 0x18fc002463d8c7a)) (q (w 0x18fe3288030800b 0xc2327c64f0061 0x197402340318caa 0x11e32f80468ca3) (w 0x17ea32ac6d90bf5 0x1b4c2fd465d8d9e 0x17ee36b85fa8cbf 0x1a22336c6d10cd9))))))) (q (q (q (q (q (q (w 0x1b4434846898da2 0x1976368865c8d23 0x1a02332c6d50cc9 0x1b5434946818daa) (w 0x1ac636a86b08d27 0x197a35cc6d50d71 0x1b34323465f8daa 0x199e36686668c8f)) (q (w 0x1a0a338c6cd0ce1 0x1b3431c46838d9a 0x18f6363863c8c73 0x194231fc6c70c7d) (w 0x1b0435546518d8e 0x1ace36086b28d57 0x19aa023c6c1008d 0x1a74324466b8d3a))) (q (q (w 0x19d634e86748c93 0x12343c69d0d0d 0x1a7401840058d3a 0x7e007801e8063) (w 0x7200dc00f0035 0x16400f401d801e 0x6e02c801a803f 0x7ea00ec0590039)) (q (w 0x59c28f41fb8442 0x1a7617c88168443 0x1b062ba82010af9 0x17aa363c2f90661) (w 0x1b3e23d86cd8a9a 0x125c368c355088d 0x5c2369c4290776 0x9d413986d5840e)))) (q (q (q (w 0x156a36cc0970daf 0x293e2a2854b072e 0xa4a36cc2510db1 0x9444104a518182) (w 0x1d54054879094a7 0x9e030802694ab 0x13ea52bc17104f1 0x140a27dc4ff00a2)) (q (w 0x103c2df84ff809e 0x107c00c838a94b3 0x2976205837e94b7 0x108a52fc9d10e8d) (w 0x1b040f144238802 0x14c2038a618afa 0x2996054845a94c7 0x299e20e84171011))) (q (q (w 0x29a6200840b0759 0x1f52535c1dd0af1 0x1f12536c7cd09a2 0x29b653684d509b6) (w 0x29be2f985f10f41 0x1df2538c2d912b5 0x10da539c77f09a2 0x29de25c8a75869e)) (q (w 0x196a53cc57f0c09 0x17e43ea4a7b8ce2 0x179a53fc5f314fb 0x1cd402a4a81854a) (w 0x17c02d85128e6b 0x2a162a685e49507 0x193a543c41f0715 0xa942f44a898cce))))) (q (q (q (q (w 0xa4a546c47f1517 0x90c4834a8f8baa 0x2a4e206837a9523 0x133254ac2430661) (w 0x1abc4614a97823e 0x2a6e20f87b29533 0x23f254ec2430b9d 0x1a9434f4a9f8486)) (q (w 0x2a8e05d82929543 0x12c420cc4190a19 0x2a9e2398446954b 0x1fa2554c2d904bd) (w 0x119a555c17d02f2 0x109c2398aad8176 0x14844b98260955f 0x2022558c16912e7))) (q (q (w 0x1792559c7370e16 0x12bc40c4ab588e2 0x106625c8418956f 0x2ae625d84b9100d) (w 0x11ec55dc3e506a9 0x1304224844d157b 0x1ac2544abf8852 0x46c01f882d1583)) (q (w 0x18141058429157e 0x292255fc4c10c12 0x27cc2524ac3880e 0x196a4f9c6090c0a) (w 0x1492562c0890cce 0x10742e44ac782d2 0x641c64ac98b16 0x182416b895a9597)))) (q (q (q (w 0xb7c042825e959b 0x2b460a48332959f 0x8ec5334ad385b2 0xeba11dc5cb0b92) (w 0x12045424ad588ea 0x2b6628b857695af 0x1cc256dc93d01b1 0x26363908715131a)) (q (w 0xa045168a7b015d 0x2b761a2843694f7 0x1f9c4618ab90c72 0x10f256fc6570cb6) (w 0x1f9c4618ab9069e 0x8740d14ae18cae 0x1740d44ae3842e 0xde402a4ae580b2))) (q (q (w 0x11dc1bb846895cf 0x1e62575c0bb15d3 0x29c43b94aed85f2 0x20c4a34aef8be6) (w 0x22e2579c75d15e3 0x2b744744af59572 0x10e40408add9186 0x2bde32b87e71572)) (q (w 0xd341c44af982ce 0x2ae431a843695f7 0x53c3a446358fce 0x2bfe16b860895fb) (w 0x1e02580c5990f05 0x17cc3c34b038b3e 0x2b743f34aef95de 0xfe422a4add8cae)))))) (q (q (q (q (q (w 0x10b423c8aac960b 0x2c2633680ac960f 0x1aea585ca890111 0x13643f34b0d8c7e) (w 0x4a40654b0f8262 0x1c7402a4b11825a 0x238616f88e09627 0x1c0a16fc2df1455)) (q (w 0x28ae00a800f150e 0x3c00981690349 0x2c5e0c9854a962b 0x2c6628983cb0a1d) (w 0x1ea58dc13d0951 0x5dc44d4b1d827a 0x106c2c185c89137 0x25740828512963f))) (q (q (w 0xbfc46e4b21883e 0x2c9621889c89647 0x10e2593c41d0a19 0x2cae25d8b29810a) (w 0x128a596c6670111 0x1ac4574b1b9636 0x2cc62c685ca965f 0x1fb2599c2d91529)) (q (w 0x17f425147ed88ea 0x1b3624086cc966b 0x299a59bc54d10d9 0x10a45364b3980be) (w 0xf642544b3b884e 0x2cfe1e985c8967b 0x2d0621484c10891 0x111a5a1c4730891)))) (q (q (q (w 0x143a5a2c42708de 0x11525a3c14d0212 0xf442e4435d86ba 0x39425543d1883a) (w 0x143409585149693 0x2d36323864e9697 0x24ea5a7c58b0b1a 0x1ac2264b5185fe)) (q (w 0x2d561ec835496a7 0xcda5abc1790a59 0x12d421b4b59829e 0xd3c2c58ac6896b) (w 0x540088458958f 0x2d760b48ae496b7 0x2d7e02f805d0b9d 0xbd25b0c1691255))) (q (q (w 0x7b40eb4b638416 0xe343934b6582ae 0xdf25b3c05f00b2 0x29825b4c4690816) (w 0x841d54a618baa 0x64415181ca96d7 0xa0410d828296db 0xfdc09887e696df)) (q (w 0x13dc2db862a96e3 0x544038b7096e7 0x2dde14f829096eb 0xb323ffc1630ffd) (w 0x1a441c4b79862a 0x2dbc181865696f7 0x8ac5174b7d8502 0x7525bfc99105a6))))) (q (q (q (q (w 0xb520acc21902b2 0x23ca10cc2cf03fe 0x133c22a48f386c6 0x2e0e25788b89703) (w 0x27c401f83e50c09 0x1f7a5c2c2ed05de 0xbcc01f4b878bea 0xdac3f44b8985e2)) (q (w 0xffc1bf47e986d2 0x2e2e16b827687ff 0x147a5c6c09d04e5 0x4dc0a84b8f82d6) (w 0x2e4e257895c9723 0x12a25cac13b063d 0xd244004b97880e 0x2e6e0428b99869e))) (q (q (w 0x152a5cec16b02c6 0x16b4312428d851a 0x2e862cf882e973f 0x38c06f813302a1) (w 0x2e8e12186c68267 0x17a25d2c2430345 0x2ea623c8ba7855a 0x15fc30284ad086d)) (q (w 0x20f43064bab8a3a 0x5425d6c25f05ae 0x2ebe07180df0172 0x9725d8c24316b1) (w 0x52c28a4bb3935a 0x2ede182827e976b 0x223a5dcc1e10aed 0x4bc3f3488f82d6)))) (q (q (q (w 0x107c28a4bbb900e 0x2efe21a851c977b 0x2f0611e8a2d0b95 0x78a5e1c1610c71) (w 0xcb428a4bc5858a 0x2ae45944bc78b9e 0x2f2e23b84669793 0x2f3608581070871)) (q (w 0xccc08281010871 0xf2c21b4bcf979a 0x28b42e74bd18792 0x40c1984bd3847a) (w 0x169443d4bd5866e 0x2f5e256843890f7 0x2b4a5ecc0831551 0x133c3154ad385fa))) (q (q (w 0x11b4237837c97b7 0x2f7e354836e97bb 0x115a5f0c33d0765 0x18fc34c4be3904e) (w 0x2f9e214844c97cb 0xf2c1c34be98982 0x20c06443cb8696 0x134440a4beb829e)) (q (w 0x2fbe2a785ea97db 0x115246dc2f911b5 0xb52273c4e706be 0x6a5f8c1e1062e) (w 0x78416a4bf3969a 0x2fde170825e97eb 0xb8c5fcc14d0665 0x97c0848bbc97f7))))))))) (q (q (q (q (q (q (q (q (w 0x63c2a44bbd85c6 0x56c17081d897fb 0x7bc19841d984ba 0x3006170825d17ff) (w 0x173a47ac36511e9 0x30161218c03883e 0x10da603c36310f1 0x15fc4594c0987a6)) (q (w 0x171c19c4c0b8c0a 0x303e14d8290981b 0x622608c2130661 0x55412e47fd8ffa) (w 0x304610d8c109827 0x65a60ac2f71275 0xc543154c17845e 0x306e11282469833))) (q (q (w 0x30762d984f30c55 0x11625b6c54f16d9 0xc244044c1f86c6 0x8f459c4c21860e) (w 0x309605189fc9847 0x2eca613c3430a41 0x30c14c4bb38afe 0x30ae17b86269853)) (q (w 0x8fe11f81670345 0x139605384e508ad 0x30b60bb80a30531 0x220a617c4f108cd) (w 0x25e41984c31803e 0x2ee24bcc243126e 0x3225dcc5170b62 0x58c1304c338152)))) (q (q (q (w 0x59c0af8800986b 0x32261cc51f186f 0x30ee05384570256 0x30f60be8ae30a59) (w 0x1f9c0d181f3100d 0xfdc22b4aab9556 0x30f45554c3f88b2 0xcfa555cc371872)) (q (w 0x31064208369076e 0x10a43068a1f0899 0xd243ff4a1f8982 0x136c28647ff869e) (w 0x13a418486189887 0x31162a9848489d3 0x5c2623c4db1029 0x312613982770552))) (q (q (w 0x312e28b85ad0a95 0x91a626c1fd03c5 0x7fc5e24c4f840a 0x314623e80da978b) (w 0x1132629c3411079 0x2e7421c4c5586aa 0x2bfe57f825e973b 0x33457a8645003d)) (q (w 0x315e041814f17ee 0x18d262cc0570db6 0x168c13e81851802 0x1b6c29584590a5e) (w 0x210447286f700ae 0x2e740ec87e898b7 0x12bc4c5843704fa 0xbe43f386930cbe))))) (q (q (q (q (w 0x316c1b489ab0602 0x1ce4420892d0aba 0x1bdc02b86db0aa2 0x23f438a41d991ca) (w 0xd64306847d05ae 0x7240bb852d0b86 0x1474290857f02ba 0xd040b28065006e)) (q (w 0x184033835b0752 0x145c2d6854298b7 0xd6c62d8739125a 0xbdc5c0862a98b7) (w 0x1cc40bb872104fe 0x16b4436854510ea 0x72262ec92d0a2e 0x1ce4297817702ea))) (q (q (w 0x18401a8c5b18ba 0x1c8262dc25900ca 0x11dc150873103b2 0x66c1c08c590e2a) (w 0x183416b833883b3 0x1ca262ec57f0b86 0x1f40668b45070a 0x317e1a08427089a)) (q (w 0x200c324815f003d 0xf3c1a8869f0d46 0x3342298385128a 0x53c37b86db0192) (w 0x10ac22643858676 0xd04219838500fa 0x11542688734870b 0x12c024804d0852)))) (q (q (q (w 0x2d4e5a988ae88a7 0x1c72630c33b08a9 0x1a7c4018c35012e 0x25141e78c6106a2) (w 0x1bdc36d8b53099e 0x31424483810866 0x113403e84510bb6 0x7a5a9c341088e)) (q (w 0x1a94324836f1556 0x12cc1a8869f0d46 0x27bc4a28c61079e 0x2d4c39a84d108aa) (w 0x3240668381014e 0x1134223807d0912 0x12c02486db009a 0x10cc2ed86f700ae))) (q (q (w 0xd04228814f018a 0x2d4e12088089557 0x53c631c9290665 0x178c0e24c6582ca) (w 0x319e03280610392 0x93413a80971231 0x15fc0258049137a 0xcc18a82f49233)) (q (w 0x189448c8199006a 0x154c39485e30096 0x177430481ad0a9e 0x153c39c86311176) (w 0x205c3e3463182ee 0x1dd434e87769233 0x1e0a4dec75f0f02 0x12ec2874c698b2e)))))) (q (q (q (q (q (w 0x12e46214c6b829a 0x2e5c4574c6d883a 0x2c2924b978852 0x1c8402a4c6f801a) (w 0x31ce0c7854498e3 0x31d63f882f30c11 0x47e1f3811f007d 0x129263bc471088d)) (q (w 0x10c42788c7981ea 0x31de2138c7698f7 0x31f615482ab0045 0x18aa63fc54f109d) (w 0x19043654c818b6a 0xb9c174803e9907 0x3216127827105d3 0x321e14a8c170525))) (q (q (w 0x179a506c2eb1419 0x2742244c898546 0x323626d89449917 0x13421485f10e69) (w 0x323e224804b0092 0xdc22a83591331 0x17c459787349333 0x323c0258049009a)) (q (w 0x12402685031332 0x59426d860f08a2 0x1843f983ac9333 0x1c72597c4db00ce) (w 0xd04290816914a6 0x1cf428b85510e32 0x1fcc1d383590bde 0x136c0338061006e)))) (q (q (q (w 0x26664cc8b2f0e72 0x2cbe071806901c1 0x10ec03e8083136d 0x1b424dbc06300c2) (w 0xdc2f887350852 0x323e0258049009a 0x20dc392815d1219 0x2a4390824d0be6)) (q (w 0x1f438e80db0e2a 0x1841a6843b136e 0x1cb24dbc0a300c6 0x1ca40b289b7191e) (w 0x3824ccc9fd1332 0x26de0318061053a 0x32460318061165d 0x1f40e48a2501b5))) (q (q (w 0x18412e825f02ba 0x1512512c06500c6 0xbdc4dc4c939132 0xdc2c985610c4a) (w 0x18242f48605006a 0xaa44dd49b99176 0x1ca42a9895e9377 0x26544dd8b1311d6)) (q (w 0x18142bf89b90e8a 0x1242f285e91176 0x12a24afc04d0096 0xc1430c49b981f2) (w 0x3e44e284a89377 0x18642f882f70e6a 0x174c0258049009a 0x1c42524c958baa))))) (q (q (q (q (w 0x135464cc735192f 0x133c26d873108ce 0x174c0258049009a 0x17cc64a87249937) (w 0x26564ca85ef0e7a 0x265264ac50108cd 0x257c31687451936 0x11ec62a495f9176)) (q (w 0x164c47f4c558ba6 0x1c6247fc517124a 0x24e42a985dd159a 0x24964af88bb08f6) (w 0x12a431889a30e69 0x11340cc806b118a 0xd3438c872d18ce 0x15fc2b3851d12e2))) (q (q (w 0x174c0258049009a 0x9640ba895f1176 0x21e43a248c5806a 0x231445d86050c5a) (w 0x2494394835506c6 0x23163988739006e 0x18142f085dd039d 0x14842bf81690e32)) (q (w 0x23140ba89010a3a 0xd412c892d0a2e 0x257c45d806500c2 0x18b41758956918b) (w 0x14742bf86050c1a 0x2404462871d1176 0xdc47f490192be 0x265247fc8bb006a)))) (q (q (q (w 0x22ec316874509b6 0x25ba492c9010e62 0x22ec492860905d6 0x311249cc8c50e3a) (w 0x1ac06c8c8718aa 0x13f42f384a900e2 0x1fdc312831f053e 0x158417589390e8a)) (q (w 0x181430485930ace 0xd40268037124a 0x18c030804b0092 0x257c45d85d50ba6) (w 0x23fc48088c50e3a 0x22ee04884888ac3 0x2f72462c5d31039 0x22fa47fc5170ba6))) (q (q (w 0x22fe2e98477016a 0x287a480c0f905a5 0x2c4c03584a90ace 0x1340258049012e) (w 0x174c2268447125a 0x2d142aa492582ca 0x1584024804d09fa 0x174c223892d0a2e)) (q (w 0x30c249cc92502ca 0x190c2b085570336 0xe0422a83691006 0x23fc398848909a2) (w 0x1a437b86db1272 0x1f428b8739186a 0x2c4c04887150ac2 0x1134223892d012e))))))) (q (q (q (q (q (q (w 0x249439a81650ba6 0x2496024804b009a 0x122447f84cf1245 0x158402680690e52) (w 0x111c49680910e2a 0x23fe0b285d3089a 0x23fc1d48b4506fd 0x111c4968517124a)) (q (w 0x174c0338061009a 0x5dc45e48ff82ca 0x317419c852d0486 0xe740328061029e) (w 0xdc1aa847d0e2a 0x183416b852102ba 0x23fc1a0851d0afe 0x24960b285170e72))) (q (q (w 0xd04492808b0a41 0x5dc0e4492591fe 0xa640d882929273 0x25c5d68b1292af) (w 0xd04492844900fa 0x12c024804d11fe 0xcc247fc1650ba6 0x170c492c60d05ae)) (q (w 0x2d4c198495f8afe 0x9c438a82d71876 0xf3c3ff871d011e 0x1b6c03e84390876) (w 0x2f3c2ea86f700ae 0x1c724b7c8ff0e5a 0x25bc28e87ff04ea 0xbdc5e7895f0a3e)))) (q (q (q (w 0x6b40d882930b46 0x5dc29681970332 0x1bdc02b804b0db6 0x210429381650baa) (w 0x121a4b7c8ff0e5a 0x268e47f8561054e 0x1ffc21a810b04bd 0x268c0e24a1f973a)) (q (w 0x149c2ab806500c2 0x2c4a4d1c15d0ac2 0x147c4d18a1f943e 0x12436d804d0a3a) (w 0x1cb437b80570096 0x12bc62049a391fe 0x193c46186390d5e 0x10dc21d83d3010a))) (q (q (w 0x146c0fb81630aba 0x1bdc02b86db0116 0xcc2566c8ff0e5a 0x2b3412e4bad83e6) (w 0x5942bf860d05ae 0xa9c04780d8959b 0x18c0308557090e 0x2f7647f85610a4e)) (q (w 0xbdc17c82990e41 0x2f7438e4c318baa 0x1cc44b789a3159a 0x18ac43b874492df) (w 0x14b40cc8595051e 0x268e293804b02ee 0x115c267898b1931 0xea41d3896f0146))))) (q (q (q (q (w 0x19c030804b0092 0xdc1ac81650ba6 0x149c1bf88ff0e62 0x8745dd496f809a) (w 0x14bc22c83cb0212 0x7dc21b843b0a56 0x22cc1a68363116e 0x21044b78729106e)) (q (w 0x1bdc02b86db0e62 0x1c624b7c8ff0e5a 0x5740aa81c915f2 0x19403080570db6) (w 0x5dc47f872d0dee 0xd2446a80b0959b 0x196c3388acd0a42 0x11dc1fd821d0e2a))) (q (q (w 0xdf41cb852b0a5e 0x4bc233846d06b6 0x1bdc02b804d0146 0x25bc22885270ba6) (w 0x235647f872d099e 0x163455c8bb5100d 0x1cb402b86db0b82 0x2b3623b871511fe)) (q (w 0x18ac17b85c30661 0x1f9c5668c9b0e8a 0xb5c26786f700ae 0x16540b2857f0c1a) (w 0x170c19a4af987f6 0x5942bf860d05ae 0x87457c81310256 0x4c4095833295f3)))) (q (q (q (w 0x4ae0b2860d05ae 0x4ac32d81830009 0xfdc1b686ad0d52 0x15c36d8af90a56) (w 0xe044b784510dee 0x1cb42908349069e 0x2eee28f857f11fe 0xdb42328acd0d4d)) (q (w 0x14bc296835b07ee 0x147c1a783491776 0x25bc22885d30a42 0xe0447f872d099e) (w 0x10dc25784ea9777 0x1afc09587e70b52 0x14bc1ad8465159a 0x174c37b805715f2))) (q (q (w 0x1cb4267896f08a2 0x2eec28d857f11fe 0x23fc3968c0907f6 0x2bda35fcbbb0a36) (w 0x4ac0608721030e 0x11b423284770e2a 0x14b41ad83f702aa 0x15fc0fb86bf0a56)) (q (w 0x174c37b80570db6 0x23fc39684cf12de 0x23a435346bf9776 0x14b41fb836d02aa) (w 0x114437b86db0a56 0x159c2514acd92de 0x196c26b812b0e6a 0x1a9c1b6852f043a)))))) (q (q (q (q (q (w 0x13404588e90c72 0x15c02580490db6 0x11440b285d30dee 0x2b341fd84cf12de) (w 0x135c3f5408b8702 0x1c8418f88c50e6a 0x18ac2ab81c50512 0xd6c3a289a30a5e)) (q (w 0xebc1d38c9b08ce 0x12c02486db009a 0x19c032806100ae 0xdc1ac81650ba6) (w 0x133c4b785610a4e 0x165447f872d0692 0xa0c390412b87f6 0x14bc1ad846d0182))) (q (q (w 0x2b34095808b02aa 0x57435f851d0692 0x25bc2e983811776 0x235447f872d099e) (w 0x13445f848a8117 0x25bc29388ff0ac2 0x134045837d08ca 0x133c4b785270ba6)) (q (w 0x1cd425789448117 0x1240268071094a 0x1cb404585d30096 0x1cd2095c16511fe) (w 0x4ac38a4289895e 0x1afe05a84668257 0x119c095896f0ba6 0x32a095c96f0ba6)))) (q (q (q (w 0x7c0c480a5028e 0x66c322868b0fce 0x1b6c2ab88e90b42 0x87429386f700ae) (w 0x147c0aa851d0692 0x158447f872d0afe 0x23c50f48c58702 0x147c462871501b6)) (q (w 0x1b6c026857f0a3a 0x18c02b804b0092 0x25bc23183af0dee 0xd6c297852b0256) (w 0xd640338061074e 0x231647f872d006e 0x1f4135825f1625 0x12402680e101b6))) (q (q (w 0xb5c03180610096 0x1c9417582b291ab 0xccc17b8c310532 0xb5c2b085d5029e) (w 0x1b1c39249a38e2a 0x170c38e82d705d6 0x7140ae851f04ba 0xa54390817f0e32)) (q (w 0x183416b88d51346 0x14ac2978177118a 0x1841d3835b08c6 0x5942ea806700ca) (w 0x4ac4b7803706b2 0x1a413a46c791fe 0x12bc2778734918b 0x1c945a889450e8a))))) (q (q (q (q (w 0x1c5445a871d05d6 0x25bc0258049009a 0xb5c47f872d0116 0x245e175891691ab) (w 0x5a438c85551449 0x2ec39089171626 0x28c30682d711aa 0x20dc45984690afe)) (q (w 0x134363872906fa 0x5942e9804b0092 0x158429388ff0e5a 0x7a095c12b12de) (w 0x33432786471872 0x26522b0c43511e2 0x7a363c1650116 0x235632780cd0c8e))) (q (q (w 0x31ac0a785611289 0xd2439484770e2a 0x1474459851f069e 0x25bc37b80570db6) (w 0x23fc396812b0116 0x245e60685128ac3 0x1ca4277828912b9 0x1240268477117e)) (q (w 0x22c4b785270096 0x23fc39686c70e8a 0x53c48b412b8256 0xb5c09587150513) (w 0x22c2b0857f0c1a 0x145c496408b82ca 0xe9a095c08b0e72 0x19c03083af0a66)))) (q (q (q (w 0x1ce401b88ff06b2 0x1cf2095c12b0116 0x22c39c85171196 0x23fc396812b0e52) (w 0x150c0d8855a8117 0x5dc477412b8a96 0x1b1e12183388ac3 0x1c8245fc97b0661)) (q (w 0x7c06648ff84fe 0xfbc1fd85c892df 0x265603b85d892f7 0x22424d1c08b094a) (w 0x10c440e48918032 0x28961fd8b04943f 0x156a566c23d16a5 0x2be62a585430322))) (q (q (w 0x1f412f809d0e39 0xd6c2a78542960b 0x22dc22a85950e72 0x1ca426d808b0c32) (w 0xc141568c910902 0x136c4a587310e42 0x259a4a5c7210e62 0x1c9439a8b51885a)) (q (w 0x12402685f30be2 0x252c5a9c08b0096 0x183417581e29297 0x160439e8bbb8aee) (w 0x7dc55c4bdd8afe 0x1b6c61388b3086e 0x201a604c34d00ae 0x2b2440c858d0976)))))))) (q (q (q (q (q (q (q (w 0x30241b8859f0b92 0x6c32186450d4a 0x107c1a6838d070e 0xdc643d80570db6) (w 0x167c39c855110d9 0x282a604c08b0b2a 0x18640518735099e 0x11dc60482810be2)) (q (w 0x13422883710e52 0x1c540cd804b0092 0x167c463873886e3 0x1864241835b0b2a) (w 0x1cc426d899908aa 0xdc6045843306e2 0x136c22a889b176d 0x3024647489b8116))) (q (q (w 0x59444d873108e6 0x1c542ca859f0e72 0x1cc423984669137 0x28c26784db1676) (w 0x1cb444d82810c32 0xc14307871506e2 0xb5c0b2860886e3 0x18bc1b8814f0666)) (q (w 0x1c84182860f1296 0x1cc4216881c86e3 0x136c392873502ca 0x18642f985f1099e) (w 0x20760258049009a 0x78a44dc721060a 0x252e025803501f2 0xb14505c4310bb1)))) (q (q (q (w 0x1c9446785770c1a 0x13458985f302d2 0x1c6402580490116 0x282a162c16506e2) (w 0x17cc3928371849e 0x22c2cc873d058a 0x1342f887350b2a 0x147a162c0490096)) (q (w 0x16344614a0b83ea 0xb16162889a9813 0x94c1268aef0e49 0x309e0ae82709137) (w 0x143a618c17104e1 0x9345bb4c39895e 0x30ee218873496ef 0x12c024804d0be2))) (q (q (w 0xb14129808b0bb2 0x207640e82ff0e4a 0xe0422a835b15f1 0x191400e4af98116) (w 0x90c11f81a7100e 0x152c2a881770e32 0x31b422a835b0a86 0x1c5423e872d18d6)) (q (w 0x165404580570db6 0x1ca44cc84db103a 0xc245058a669333 0x170419c83370216) (w 0x53c4a285130b8a 0x136c2d38af91332 0x165437b80570db6 0x201a4ccc2c5103a))))) (q (q (q (q (w 0x2d4c3984af98216 0xf3428a49999332 0x7e419c4b5387a6 0x167c40e4c4583e6) (w 0x26664cc873918ab 0x2b6a647c59f0e71 0x1764031806100de 0x226c15284db0116)) (q (w 0x266462a87391262 0x150a44dc60f058a 0x136c045854d0fe6 0x20744cc8595191e) (w 0x31564988c8e95b7 0x226c38a84db1245 0x2b2a44dcadb0e52 0x1ca456dc34d083e))) (q (q (w 0x20742ca808b166e 0x266444d898d0e62 0x207464782c504f6 0x22c4e4498d8e5a) (w 0x9342ec4c8f884e 0x1c64647898c9923 0x3154162889b0e62 0xb16162881d1332)) (q (w 0x1132368c42b0da1 0x1cc240ec42b132e 0x226e05180a91086 0xd6c1bb8a650e61) (w 0x16b4315854b099e 0x1d14495873d131b 0x17924ccc08b058a 0x114c2234a658c5a)))) (q (q (q (w 0xe9c1ad83770e62 0x1cf449686370682 0x26340b2806700c2 0xb143a2828105ee) (w 0x59c0c5498d8116 0x137432d8af70d1a 0x15c36d8457187e 0x172a62ac1550dee)) (q (w 0x1cf40ce8c8f8b02 0x15442ca85ad0e32 0x1cc41bb85470a96 0xbdc396899918aa) (w 0x149c5b78281131a 0x22c162874502ee 0x26661a083ae931b 0xd6c1bb84590e61))) (q (q (w 0x1604485892a96df 0x16542d687190e7a 0xddc2a3854b0aa2 0x22c0bb80a90e62) (w 0x242e4c682c50e8a 0x1cf449684950c6d 0x19c030854b0b5a 0x125604582c50e8a)) (q (w 0x1c7412188510e31 0x1c9446e814f066e 0x28c14c82f7062a 0x1d1424a8b6f04aa) (w 0x242c390898d858a 0x16042e4490b82ee 0x1cf462ac41f16df 0x242c39485950b5a)))))) (q (q (q (q (q (w 0x1c6264cc2c50e8a 0xd6c2a2854f14b6 0x5dc0458c990a96 0xcca64dc90b0e52) (w 0x16ac17b86c515f2 0x1454267897b0c56 0x1b6c0a782410a26 0x1d142ae852700ae)) (q (w 0x320c2d546c58ba2 0xe1c1a586c495f3 0x152c1ad85c9043a 0x107c0bb808b1932) (w 0x320e162890b0e52 0x327637b805715f1 0x129264fc1550a3d 0x109c277894b9296))) (q (q (w 0x15d42bb837b077e 0x13401b8c830afe 0xe1c1a6872d02ca 0x1d1464c854b06b6) (w 0x107c0bb808b058a 0x2ef2641c90b0e52 0x1a04403816d0296 0x7bc10e818b0d16)) (q (w 0x24ac2e485d1193e 0xd2c641873d0b02 0x326c2ad819b070e 0x149c02b86db083e) (w 0xd6c2a2890b0e52 0x5dc0458c990a96 0x109c22987309217 0xf2c362859288a7)))) (q (q (q (w 0x6442a5835b18ca 0x14540458035006e 0x174411e89d10e32 0x17242ca862b05ee) (w 0x144c26782c50e8a 0xbdc47f841f029e 0x242c2e485950c56 0x144c26782c50e8a)) (q (w 0x318a1e5c41f029e 0x1cf42d6862b05ee 0x133c1e5857f0b02 0x107c0b2814f0a26) (w 0xa0a1e5c2c50e8a 0x954362c7211136 0x226c21588109137 0x226e1e587291216))) (q (q (w 0xf2c394890b0d89 0x23fe0458a528d8b 0x1c6447f8b611625 0x1cf4362898d0322) (w 0x12c024804d1136 0xeba362c3cb0e52 0x24b44cc489b86b2 0x154447fc5810a3a)) (q (w 0x18439e8b610e32 0x26661e5872900ce 0xdc43684871135 0x2ef6045806700c2) (w 0x2ef42a88af10e31 0xf2c39480c50bb6 0x26642d686c50e5a 0x1cb24ccc2c50e8a))))) (q (q (q (q (w 0x1c82631c6c515e2 0x1c644988c8391de 0x1d044b2873118c6 0xf2c394890b1332) (w 0xa7c31685e69263 0x320c2a682c50e8a 0x1cc4498871d1216 0x25961e5872912ca)) (q (w 0x2666126829f0dad 0x2ef42d688ff0e79 0x1d14062806700c2 0x1b141e58729058a) (w 0x14dc24a48ff92ca 0xdc1ac44958a72 0x2ef621788108a73 0x24b40258195049a))) (q (q (w 0x1842a583a7090e 0x320a631c08b00ce 0xddc29d8731131a 0xf2c39488ff1216) (w 0x14ec29c8c628a77 0x259447f8551092a 0x1ca436289310e3a 0xdfa1e5c0c50796)) (q (w 0x10bc2ec4495809a 0x14ee045853984a2 0x25ba362c04d06f9 0x2bd457b8645028e) (w 0x1b6c4b8851f02d6 0x20c61a86f700ae 0x13bc216894a828f 0x15fc2bb8575077e)))) (q (q (q (w 0xe0429d8b13028e 0x165c39e84950d8a 0x14bc295821d0b42 0x124026803706b6) (w 0x1d140b2808b0096 0x1cb41e58739058a 0x155c0cd8c58892b 0x1cf42ba88b10752)) (q (w 0x19c030857f0b02 0x1cb41e585db0116 0x12bc21c453b8702 0x14ec4b88c588d8b) (w 0x242439684950702 0x2eea29dc72d0106 0x232c459873d0afe 0x22c02580350e52))) (q (q (w 0xd45ee48ff82ca 0x24260b2808b0096 0xd041d38539090d 0x1c7447f89090a3a) (w 0x19c03084950a76 0x1cb42ed80c50116 0x1a94228836c892b 0x5b41d3867f090e)) (q (w 0xd2420b81ef033a 0x172c64f87290682 0x147c459851d0b92 0x176c062806700c2) (w 0x14ac1ad852d0e5a 0x145229cc3cb0e72 0xce45ba85c70976 0x53c48b8c1118ca))))))) (q (q (q (q (q (w 0x15fc2c6860d05ae 0x15c36d82590a72 0x14ac296872d02ca 0x1ce424a85951592) (w 0x24a445a45398796 0x84c0a3453b82ca 0x22cc2e485cb082e 0x51e1e587390a5a)) (q (w 0x2c4c0a3857f0a75 0x1cb424a85950a72 0x51e0258049009a 0x23dc338827d0161) (w 0x4c45ba865b0fd2 0x245c608893b07ee 0x183416b8c13029e 0x15c36d857f0b1a))) (q (q (w 0x14ac29681650dee 0x2c61e587391592 0x9f61a888030d3d 0x172464f833b083e) (w 0x14ac56480b10a3a 0x1ce437b86db0a5a 0x2c60a384330796 0x15545a28aab0e61)) (q (w 0x5dc29481c908a6 0x176c0b2806500c2 0xfde1a083cb0e72 0x53c1c28c5f0e61) (w 0x5741fb852f070b 0x25c428f851d0e32 0x51c1e5873902ca 0x12c0248b130162)))) (q (q (q (w 0x53c62e43f7809a 0x13458980b107ee 0x2c60b2804b0092 0x11bc0cf85551179) (w 0x2aac03e8731019a 0x114c0bb844d088e 0x5741a083850a5e 0x53c62e851f0a3a)) (q (w 0x176c0b2806500c2 0x67e0a383cb0e72 0xe1628f83850a39 0x1c64390824d181d) (w 0x1c9412182f705f2 0xb5c17583390666 0x5dc1c2857f0c1a 0x53c0cf852d0a56))) (q (q (w 0x1ce40b281470162 0x18c464340b18796 0x17642f380751072 0x22c126829f10ca) (w 0x244c16287450796 0x182416b82eb0e4a 0x1d140b2862d0c0a 0x7120a3c14f058a)) (q (w 0x1842f385e90c62 0x12c0cc419f80ca 0x1b4439643858796 0x319c2a98729069a) (w 0x19403080370392 0xf2c15183848797 0x147438c815d033e 0x13458989710a3e))))) (q (q (q (w 0xb143a2804b0092 0x18b430281470afe 0x1d140b280b10e82 0x93c2ec40b1858a) (w 0x67e1818332828f 0x59460543858292 0x10ac582844c8797 0xf2c396851d0682)) (q (w 0x18142bf80b10e2a 0xf2e0b2860905ae 0xfde16289790e89 0x133c39a84311345) (w 0x11dc39884571316 0x13450b80e30146 0xa9c030804b0092 0x23c03180b10e2a))) (w 0xfdc38c80b10e2a 0x1814304857f05ae 0x3f782ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008533760000004),(13,145138219417609),(14,145140366901257),(15,145140367032329),(19,13423149193),(24,15089778950057228369924),(35,14942214005766452543494),(60,15705358491),(67,1243022086335823893),(68,1243039678521868309),(69,1859729),(86,1252030385236410391),(87,1252047977422454807),(88,1187865),(143,1067474620406661264),(149,74962182506741866738270393),(153,7969822187946138304648),(163,124258908332213),(168,10805821596),(169,10805821592),(172,1342104577746755623),(178,1810577),(182,10773132750418941878306),(196,10846928735012546469922),(197,10847144907794660253730),(207,32989040082975),(208,47832715681817),(219,65289669010055928265121957),(236,4726338764383237555949464407679029),(253,1450155),(268,855786745484386458),(272,7248125993),(285,2231332464749866172671924014989316),(287,3020234790),(291,11879694508),(292,11879694504),(293,11879678120),(306,6107619398),(310,999917328869679127),(318,207996898847158495412001751044),(324,59929692438553),(326,71939609680754869964038323),(354,1187967),(367,51131250548765),(372,918838240383246480),(390,56630956449865),(400,139650796044470),(401,1121514519010992287),(424,11953868503918762827842),(430,51682885574723),(438,12027664488512367419458),(439,12027736546106405347394),(440,124259512311989),(450,4026982431),(485,17181057097),(488,7382605893),(507,140750978719889),(511,126458200203463),(524,51682751389769),(528,14027440332),(529,14966989000),(530,14027423944),(543,8043757814362546061384),(545,47833655304200),(560,71939794188743396533059756),(602,50033483948100),(625,56630956449871),(626,50033617788953),(627,69824827482185),(628,69826371051551),(637,139652943790294),(639,1144036915261587631),(688,91815059841049),(693,71637525772793750729613466),(707,7181344845),(742,130299510521904),(758,1153058407294771353),(765,1801509127295025210),(793,12617359453),(794,1724197948860790897544003651158020),(795,876612),(796,1787965338231554052),(797,65289927187904618030112904),(798,1805979736741036036),(799,14794631044877875544068),(800,15089787958356128956422),(803,3252489),(804,3350793),(805,1121515618522726597),(806,128656282968136),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,1819523525804507194),(811,14351918195407746891782),(812,193134968324319696343904944134),(813,14610172612439680614406),(814,1751969531393949754),(815,1769983929903431738),(816,598021),(818,3219733),(819,3252501),(821,3350805),(822,3186967),(824,3252503),(825,126456320319590),(826,3350807),(827,3186971),(828,3219739),(832,3219749),(833,3252517),(835,3350821),(836,3186983),(838,3252519),(840,3186987),(841,3219755),(846,56628808704041),(848,3219781),(850,3187015),(852,3252551),(853,3318087),(855,3187019),(856,3219787),(857,3318091),(860,3219805),(863,999917878962176153),(864,1071985919098699949),(866,6107602964),(867,4026867744),(870,1121523314298650777),(871,1121523315104096440),(873,71032620136623418419798216),(874,12684951717),(875,828761849185239188),(876,117110337872040),(922,981897980142665818),(1009,7969952822025031950489),(1010,7969961829224420925593),(1011,14462598659850004201478),(1012,2089303612203088261587729538662404),(1013,255039224581488759049782689796),(1014,9187519002281500098761),(1015,9408897944465281007823),(1016,130307899752592),(1017,13355434071),(1018,140204444598462),(1019,140204444598494),(1020,1351788),(1021,1941669),(1022,12628761323979081256974991411682344964),(1023,210470662604424519479776559108),(1024,188186834870868059434057252868),(1025,1751936541212590084),(1026,7181492262),(1027,14499483139698522718212),(1028,1582216129875072045039775274549252),(1029,1067482316988178576),(1030,121510733119632),(1031,60480052453449),(1032,129208120131762),(1033,1148548762769801437),(1034,51682885427225),(1035,56629010030633),(1036,6174711881),(1037,47832917008409),(1038,120960574455916),(1039,544759813722670512407171031194),(1040,15168348338),(1041,9999974485),(1042,7748434236364146049109),(1043,2089303614319446410256819423412228),(1044,1613860),(1045,7010609527555657932954),(1046,17181548747),(1047,60480052191273),(1048,1076469725167599760),(1049,846776247694557221),(1050,1121518367436087446),(1051,5704851492),(1052,1121496924677259414),(1053,968391031363518614),(1054,1941572),(1055,8560329705974398525606),(1056,6912925775),(1057,1040449725718405270),(1058,434181),(1059,1474565),(1060,5),(1061,60480052387913),(1062,9408825884121859932310),(1063,1121523865061073065),(1064,824258248953872534),(1065,8080642293666678038678),(1066,968391031161823382),(1067,696325),(1068,1153058408234655928),(1069,1058466323385409690),(1070,1121500773102297238),(1071,104466155479194),(1072,1121515067961417897),(1073,8117540287063797637321),(1075,13355565159),(1076,927846537807249552),(1077,2147688453),(1078,8781695141208057897161),(1079,1153061707843354831),(1080,1153061707843297487),(1081,1148521271623344282),(1082,8781695141208057634985),(1083,8523669542),(1084,8523669574),(1085,8523472958),(1086,986392784549593258),(1087,3557007380),(1088,5704851464),(1089,1677885448),(1090,204805),(1091,999919527894007995),(1092,71939794188723605458084010),(1093,6308831264),(1094,61029204082720),(1095,434221),(1096,40134926172185),(1097,1121523864993988761),(1098,1153058409375244441),(1099,1153058408301502617),(1100,11207688247),(1101,70125667485965818562945160),(1102,50583642497056),(1103,1071983720075411495),(1104,1058472920119468213),(1105,8781695141208057831625),(1106,999917328870719643),(1107,999919528229552326),(1108,9372067505057135509588),(1109,14832795845),(1110,70126220762173494508462216),(1111,999920078253891738),(1112,14228742341),(1113,7248453705),(1114,46733271146521),(1115,56631157776457),(1116,50583239565337),(1117,9150562459341116997781),(1119,1153061699587637296),(1120,46734143561769),(1121,14315015698961427202052),(1122,828761849185206423),(1123,8781690634857973596329),(1124,6107603012),(1125,7181344841),(1126,128657222451259),(1127,1941540),(1128,3959857188),(1129,11208081511),(1130,12629126402398977608884037009841192964),(1131,1677901832),(1132,999917328870719511),(1133,32439284441120),(1134,34088820318233),(1135,6308888601),(1136,32439150026777),(1137,3691380767),(1138,5838921759),(1139,1677901844),(1140,1769950939722072068),(1141,7382859849),(1142,163423802844818829280737804292),(1143,47832447107097),(1144,3020202016),(1145,463918595274367001),(1146,16949421711509181412519286740480999428),(1147,29139004497942),(1148,1582216129875072058551673668288516),(1149,12617162820),(1150,4026925081),(1152,986391685037965482),(1153,828761849185206333),(1154,7248388169),(1155,7248355376),(1158,842272648067317908),(1159,7248453709),(1160,128658297209010),(1162,3959873558),(1163,59929692438560),(1164,8486466091509812224041),(1165,70730351788228314702381210),(1166,56629546901545),(1167,120958896177200),(1168,959382179283705925),(1169,6308831257),(1170,129757136535600),(1171,1153058409375244457),(1173,876580),(1174,15705251985),(1175,9187302805307043135638),(1177,50583642497104),(1178,50583642497097),(1179,7382859817),(1180,8560081976655388672039),(1181,4161241113),(1182,10134208599),(1183,56630687998025),(1184,102264312668213),(1185,1071986469458731210),(1186,6308986905),(1187,3557105684),(1188,59379332751396),(1190,7969930299079092404295),(1191,2751774728),(1192,4563836969),(1193,7010591510958325874775),(1194,1153061706769293471),(1195,8597038522895112151190),(1196,60480052191267),(1197,4026966057),(1198,6308986953),(1199,120953729032254),(1200,46732801245209),(1201,1121523864994128056),(1203,15168323771),(1204,129208120131771),(1205,65289669010055924976304231),(1206,1153058408234393753),(1208,7248191529),(1209,972894631593680932),(1210,959370086871089316),(1211,140754602672239),(1213,7248535631),(1214,12818186272),(1215,17181409389),(1216,463901001410486308),(1217,7969952794534355320968),(1218,7181492294),(1219,124258908332215),(1220,1040453574143418569),(1221,6107619350),(1223,65289853400927223680278664),(1224,855787295844245658),(1225,1121517267924459668),(1226,15168323739),(1227,1613932),(1228,1121496924677275796),(1229,8634076146023695745211),(1230,900822186230194234),(1231,104466222637207),(1232,1351748),(1234,6174670873),(1235,6174613529),(1236,6789122479187260792853),(1237,2089303614319446441790812438183940),(1238,17181802557),(1239,999917878962200774),(1240,15168323765),(1241,71032767724088456044175514),(1242,56630687899716),(1243,7969817698090406297745),(1244,990912328639267003),(1245,69826371108919),(1246,8486340043504723755060),(1247,7969952822025568977047),(1248,46734613487686),(1249,5704851526),(1250,71032767638504118662086810),(1251,1153061708111864030),(1252,15168323767),(1253,1148520721598955670),(1254,61028331667488),(1255,140203706269759),(1256,7248412713),(1257,15905456169),(1258,368676),(1259,8634076146023964197018),(1260,70730351788228314702274719),(1261,109963645902920),(1262,7822239234750920949822),(1263,128655344173108),(1264,981894675970039877),(1265,128657491050555),(1266,119858982117430),(1267,3959873574),(1268,1144036913717919918),(1269,112712626946228),(1270,51682885640271),(1271,5839118368),(1272,121510330466448),(1273,9445732885817544294544),(1274,15906717853),(1275,8523251547150365376681),(1276,1071985919098437741),(1277,9777125665127778091014),(1278,8523538454),(1279,119860995547220),(1280,124259512541362),(1281,6789163017631221293095),(1282,1148548761561784510),(1283,128657088274516),(1284,1121515067961442473),(1285,7248257069),(1286,104466155479210),(1287,1121523864054464665),(1288,7822104082230603603991),(1289,9187383865151929393302),(1290,1044962122310475847),(1291,60755311598650549368701076),(1292,128657088421972),(1293,1153058407294894249),(1294,9999712309),(1295,122060556427451),(1296,8670825501939333480623),(1297,3691388975),(1298,7449796687),(1299,2324537472709533310996),(1300,9445881488104787468361),(1301,1638407),(1302,7449534511),(1303,130307832791211),(1304,8670825501939333480621),(1305,1153050709840855184),(1306,128657088569428),(1307,8228103644170304241823),(1308,8154316667875466035357),(1309,104466222637210),(1310,1071985919434211494),(1311,1062978720179642575),(1312,8781713157805590667471),(1313,8670969634721743126735),(1314,8523251548799699968169),(1315,8633891473697612832933),(1316,128656686538949),(1317,12080996517),(1318,58830785011785),(1319,74962182506741867878875302),(1320,968378385838825650),(1321,15168348341),(1322,8043600154838470156311),(1323,6936804533563573993620),(1324,1144045712428490966),(1325,40136872370201),(1326,126458804224199),(1327,756688307530367000),(1328,8781708636061336756398),(1329,8781708649257959547066),(1330,140204444549336),(1331,200560190634605774638665482244),(1332,8560293671679284551816),(1333,8781713157803979694253),(1334,139652608213087),(1335,14631256191),(1336,3959857193),(1337,981902378591313972),(1338,6174711885),(1339,696397),(1340,17181671533),(1341,2251560415268433628930310223822854),(1342,139652607492155),(1343,17047437371),(1344,1153058409375260825),(1345,770065),(1346,1153058409308422345),(1347,4899520520),(1348,10219838514597906743300),(1349,1153058408301519001),(1350,1153058408100192409),(1351,1022421581367271574),(1352,7248355369),(1353,131406002454727),(1354,4161241129),(1355,995415378645057725),(1356,12212086874558538317828),(1357,128656283091025),(1358,7382630441),(1359,4026867737),(1360,2679109),(1361,7932955736791659724953),(1362,51683154042953),(1363,8117535783464170193049),(1364,3959857172),(1366,8191327264458147291289),(1367,999917329071923353),(1368,972894631593680937),(1369,4665206772184756009858194104090628),(1370,1153058409375523029),(1371,6107603017),(1372,14499559723433250127876),(1373,15906439365),(1374,1121526613907513541),(1375,1153058408503091344),(1376,990912328639266965),(1377,128657827389637),(1378,1703915539256622691261096568946694),(1379,46734411997225),(1380,901197),(1381,360328106927792153),(1382,193141617527008043445176549380),(1383,46733204037661),(1384,4161241119),(1385,3959857183),(1386,75264192528649149941842056),(1387,1153058409308299417),(1388,1071986469458731178),(1389,46734143463449),(1390,125238035656502422153554536019398729187332),(1391,14124629597067599032680484508027371524),(1392,14124629597067598885097520321049706500),(1393,61026049794084),(1394,2751758353),(1395,8523364145386782703760),(1396,8523364151435908554902),(1397,8523364151435908800665),(1398,1144014369366466619),(1399,139650057699387),(1400,46732801286169),(1401,9371630605862749773865),(1404,2555858464789129534723152861593606),(1405,46734143701000),(1406,98966247473185),(1407,140752252739604),(1408,1053941277374930996),(1409,1035926878865449012),(1410,959350843269849148),(1411,9187478468235586101401),(1412,1751929943874535447),(1413,207996897813956156608928153604),(1414,12876169661212082176004),(1415,118478235595455469220659206),(1416,34636696854536),(1417,927840490963058740),(1418,3557105671),(1419,8781690634857772146863),(1420,6308864032),(1421,990912328639266975),(1422,8228193710663414235284),(1423,60480320806985),(1424,6308831261),(1425,69822948220953),(1426,15168397495),(1427,6308986957),(1428,50583239565341),(1429,5704687645),(1430,1787975233433698325),(1431,972878685320454280),(1432,7382368301),(1433,34088820318249),(1434,9482693929058885583050),(1435,9187550532427432255689),(1436,24482445145825900224364548),(1437,139652272644191),(1438,8117553796213076697242),(1439,60479381307469),(1440,120411020501140),(1441,8117535783464169840788),(1442,990910129817329860),(1443,6308470805),(1444,999919527894007835),(1445,6174670879),(1446,9777116656828877504516),(1447,1193513826516074500),(1448,124259512541371),(1449,7315496992),(1450,13624737989),(1451,60480052076579),(1452,4161142809),(1453,712711),(1454,3557105681),(1455,901137),(1456,7181082665),(1457,1067457028019355804),(1458,1342130966160039973),(1459,13422329873),(1460,69521462848593783112138902),(1461,70125667436420724566597785),(1462,9187518980837935972488),(1463,7382851664),(1464,118478235523397875182731270),(1465,1148544913002586302),(1467,1121500773102297254),(1468,9408686257138436554922),(1469,1121496924677259413),(1470,14351918200355012345862),(1471,71637488735172821102510234),(1472,14965989446),(1473,50033483751449),(1474,9445692340774500786320),(1475,139653681234011),(1476,112162871091344),(1477,815249400095998013),(1478,7859159753297432559769),(1479,7248191533),(1480,14966595740),(1481,51683154108489),(1482,860289795624386715),(1483,990912328840634522),(1484,210470662272369615354122518532),(1485,1724175668055703945019708720332804),(1486,227806659448066174745609027588),(1487,1153061708111863998),(1488,69825901027369),(1489,32989308706857),(1490,2751774756),(1491,1153058408301404313),(1492,1153058408234295449),(1493,17180565572),(1494,59927544954925),(1495,65289927187889774153334920),(1496,4161085465),(1497,140744803655716),(1498,50582903824409),(1499,8523276326),(1500,1062978720179380399),(1502,129208120172722),(1503,59379869720597),(1504,7248207919),(1505,14647012056842285137924),(1506,103915862737067),(1507,60479314198591),(1508,118780097962344818491392004),(1509,8191322758109136625814),(1510,5704753181),(1511,5704761373),(1512,5704917069),(1513,5369159727),(1514,4161142813),(1515,14831755284),(1516,46733204037657),(1517,140203706007647),(1519,14647174204573161676866),(1520,12175256455500821782597),(1521,2089320948200522271119745751318532),(1522,11695578040494670872580),(1523,990912328840544404),(1524,120410819035284),(1525,46732801155094),(1526,50033617985561),(1527,1121523315305283753),(1528,9408897926320587399322),(1529,188180185631259202587132502020),(1530,8670825501388973662362),(1531,3557138452),(1532,4161241117),(1533,4161183773),(1534,8781695141206178521257),(1535,34088887361573),(1536,4161183789),(1537,7382573104),(1538,7382573097),(1539,69825901289545),(1540,14315164335341316472836),(1542,59928820023328),(1544,4026916903),(1545,32988905922595),(1546,12818284569),(1547,126456656363687),(1548,1148548761762881719),(1549,12819243180),(1550,1148547112294277310),(1551,56630687899670),(1552,2576059161281805723769204740505604),(1553,24482555826290342481674244),(1554,10134478935),(1555,846777897163571237),(1556,7932955736241568268447),(1557,140754602934335),(1558,855784546460033047),(1559,8080646800015889784982),(1560,6936804533563976679592),(1561,391843406298685460),(1562,3557056532),(1563,188186834760201105790682054660),(1564,51683154108448),(1565,950372782751072346),(1566,56628003282980),(1567,5839118358),(1568,817072466263005420091039318083),(1569,69825163092048),(1570,7315234848),(1571,69824827285529),(1572,9187325324955051458708),(1573,1148547113099509926),(1574,102266259726501),(1575,12685025454),(1576,64382716206256697879199880),(1577,1941701),(1578,7382851657),(1579,25692330236670256298983428),(1581,77077581267074442520043573),(1584,51682885541955),(1588,1053941276301123636),(1589,6308929565),(1590,69824827531341),(1591,884741),(1592,927841590474686518),(1593,8781695141208057569449),(1594,9445800448058358931600),(1595,1121517267924459716),(1596,999920078253867167),(1597,120960977658015),(1598,1121498024188706953),(1599,1121523315305259177),(1600,1148547112495464623),(1602,7527113856371033145488),(1603,8486331036855090610326),(1604,1153058409375260841),(1605,8117540287063797440665),(1606,69825163091993),(1607,7382851632),(1608,124258908299445),(1609,8781695141208056643639),(1610,628939434384104006163734184086),(1611,999920078253867159),(1614,359040696651732762544098885662),(1615,7248076835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107574,get4 s2107574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4c0b2807d15fd 0x114e026804b0092 0x12bc24ac6530ca9 0x1b6c5fb84390972) (w 0x14e659582c500ae 0x2efc21b87ff0a3d 0x14ee37b80570db6 0x14ec12f82d90a71)) (q (w 0xdc2bf85930aba 0x1972318cb2b006a 0x162c4618437095e 0x5ac29d87ff0b02) (w 0xbd412e825f0572 0x2cac318860b05ae 0x15c01a80330db6 0x12458981650dee))) (q (q (w 0xce162804d0096 0x11f4318c42b0891 0x1c5422980330e5a 0x1ca41fb81650162) (w 0x10b442640338796 0xfde04e82768797 0x1122229c47d0891 0x1c54368c42b0122)) (q (w 0x20723a0c1650162 0x594058871501ae 0x18342bf8741103b 0x27ec00d474182ca) (w 0x146c1c3838d06be 0x239420f8bd3103a 0x11cc23e87310e52 0xb5c12e8b050c62)))) (q (q (q (w 0x1c5437b80570e82 0xac40cd81650162 0x316a318c27b04b2 0x766162874503b2) (w 0x6c0ec88810e51 0x162c2c688070c8a 0x24b42ae85390a76 0x66c05880570db6)) (q (w 0x2cac13d82590562 0x22cc5a7801a8e83 0x1b6c1a6841f071a 0x226a40ec0b100ae) (w 0x21360338061006e 0x18e41b3c3670a55 0xa0c5be81850b42 0x230c03e80db0146))) (q (q (w 0x162c2c685390c9e 0x18402b86db0b02 0x2c438a86f700c6 0x165c4b548659656) (w 0x14ec28e85390682 0x21342a8873910ca 0x2cac3a0881d0e52 0xac40cd86310e5a)) (q (w 0xae4033806104b2 0x2f94172453984f6 0xcc45ea823f0a77 0x15c36d830102f6) (w 0x740d346318486 0x195c0bf86430e83 0x10744718631193a 0x172c483855d07e2))))) (q (q (q (q (w 0x90c2bf85930ba2 0xa9c17587190c1a 0xd401b85390e3a 0x2c438a86f700ae) (w 0xde15c82c502ca 0x1ce461e81790fd1 0x133c26e862b0b5a 0x2ec398845708b2)) (q (w 0x1cf40bb82990146 0x5a41218b610346 0x94c18a8b130e32 0xdc390829d0542) (w 0x12c02486db009a 0x2c438a86f700ae 0x1c6201bc2c50e8a 0xa741508b1314e2))) (q (q (w 0x1c540258049009a 0x299c4e943f18162 0xb6c16e88e30c1a 0x2e8c121817b05ae) (w 0x1c8437b80570db6 0x1a24293818a8a73 0x22423e86630aaa 0x18c605887150e5a)) (q (w 0x18c40ec881d0e51 0x5340e4807d01b6 0x5740b1825f1822 0x2c4c46882d911b6) (w 0x28c29c8719054e 0xbe413f828102ee 0xdc39283f10e42 0x1840258049009a)))) (q (q (q (w 0x2c438a806500c6 0x233c306403782ca 0x234438e826f03b3 0x28c0e280d902ba) (w 0xbe413f828102ee 0x1c54032806300c2 0xfc601b81650162 0x183229cc2eb03b1)) (q (w 0x59429c463185d6 0x7140ba853982ba 0xdc0328061006a 0x247a032c3f10e4a) (w 0xb5c171832914ce 0x36403e8bf704be 0x15c36d82830146 0x1c5437b806300c2))) (q (q (w 0x5dc01b81650162 0x15e181830100ca 0xbac127853904e1 0x1c9401b80570e3a) (w 0x1940bb827f07e2 0x2744285843880af 0x1f404e857f0e5a 0x1c5401a8a570c1a)) (q (w 0xcdc01b81650162 0x1c64121833105ae 0x26a4130406580ae 0x19458981690502) (w 0x1840258049009a 0xdc058871500c6 0x362032c0570e32 0x98416b807d133e)))))) (q (q (q (q (q (w 0x18c030816904ba 0x1c6401b80b10e2a 0xbe439282f700ae 0x93c618426180ca) (w 0x1c94130871d05d6 0xd402b806505f2 0x1fec1384057806e 0x93401b81650c1a)) (q (w 0x30ea032c0570e42 0x59605d87311316 0x13413780d90146 0x18c030804b0092) (w 0x17640588715006e 0x15c390808b049a 0x253422c426180ca 0x19c03080a3019e))) (q (q (w 0x24b430e846080cf 0x1cc403389b70526 0x12bc3948735085a 0x10ec21c8341069a) (w 0x9d403e809d0e5a 0x1942ff82eb04c2 0xd4026824d0bb2 0x1c54045804b0092)) (q (w 0x1c8401b80330162 0xd6162874500ae 0x196129894104bd 0x194033c06f0bb1) (w 0x15c390808b00fa 0x12c02480351626 0x5943904035809a 0xd406c80a300ae)))) (q (q (q (w 0x1c5401b806300c2 0x124025804d0162 0x15c390808b1392 0xd43168032806b) (w 0x68a019c2c50e8a 0x20d201ac1f503e2 0x9d201bc99300d2 0x23146434049854e)) (q (w 0xa7414a404b849a 0xa42026c24d0176 0x176202bc253062a 0x52447c4061884e) (w 0x1961b1838680c7 0x152045c03310d1 0x33e45180b18066 0x78a0b2c40506f9))) (q (q (w 0x94c5bc42618452 0xca600a8b70858b 0x2aca1f8c40f14c5 0x543f444618dde) (w 0x190e00587fe8a73 0xfa36dc00b186d 0x294237bc033021e 0x16245c7471584aa)) (q (w 0xcc27c80548b13 0x1c7611880b08e33 0x732390c13f1061 0xf7c1ac4725844a) (w 0x16ea394c3ab075a 0x16d4312472d8466 0x13dc2d986228e63 0x1cc618d87308e73))))) (q (q (q (q (w 0x54c08a802101bd 0x634148473d82a2 0xff41eb84208e8b 0xff6634878087af) (w 0xc7a3f4c9c30f61 0x5a43b147fb827e 0x20762f987768fff 0x592426c8b30ef1)) (q (w 0x52459c486588ea 0x2206577877690d3 0x8a44dc0a90e91 0x1e0a0dec033037a) (w 0x8424348a38bde 0x22f61d283a91167 0x233e4618bc10cad 0x106e20d834b070d))) (q (q (w 0x23e60bf818502d9 0x26aa47fc5f70f05 0x840e249099082 0x244e2fa87829217) (w 0x119248fc5f10efd 0x3c4169492986e6 0x24c609d84a4925b 0x24c24a0c5f10f0d)) (q (w 0x17bc3c349318286 0x25362dc862a9297 0x20fa4b2c0c10531 0x10141df483f8aa2) (w 0x174c0a08b1c92df 0x31d430249798baa 0x2e24519498d8066 0x268e01984c5098e)))) (q (q (q (w 0x9344d4c7f904ed 0x1c2439986da936f 0x4bc56e49fb8bf2 0xa044bd88f1193e) (w 0x2f044a2814f04fe 0x1dac153875505f2 0xd241a7827913f6 0x1ccc28f843702ba)) (q (w 0x27ee2fc87090dda 0x1e42528c9e1086d 0x15fc25689b713f6 0x1eec303811d01fa) (w 0x26344d18a330996 0x78a4dbc0330bf2 0x199433749fb8456 0x115c3f580ad010e))) (q (q (w 0x2d1c28687c5082e 0x1ccc26784f9128a 0x26aa531c1230dda 0x2aae4208a6785f2) (w 0x14ac19d8a630c4d 0x1cd421b84390a5a 0x1f3c2ca85b50b66 0x18942fc8a7f173e)) (q (w 0x27ec2bc4a6394fe 0x90419d88009567 0xcc42958959029a 0xc743c884370666) (w 0x16cc2d687350f9e 0xbdc55985950466 0xf141ed87bb14c6 0xbc45c4860313e2))))))) (q (q (q (q (q (q (w 0x1bb438489b705ae 0xae453f85f90e66 0x26344d184ad04b2 0x175441247098066) (w 0x27ec2bd88258ba6 0x298e1208b30936f 0x1d3257ac82f0ec5 0x4ec4db4af7912e)) (q (w 0x8cc2d980b1027e 0x2e241ed84ad1566 0x1ea417889f10f3a 0xbac4c689a314de) (w 0x26de01987090c0e 0x78a57acaf50f11 0x2bfe2bd8575045a 0x16d402a882312f1))) (q (q (w 0x2bfc3138625081e 0x29bc3ce87a9136e 0x2e2417589f107b6 0x268c256860705e2) (w 0x1c260198709131a 0x5744bcc25104ed 0x180c2bf851f136f 0x263438487f1023a)) (q (w 0x12fc25447098066 0x2c7603486d6960b 0x2cc612a8839053e 0x28da5a7c2310329) (w 0x8b43154a378286 0xf2a5b8c317059a 0x2dd621684ab00e2 0x1c842a24b798812)))) (q (q (q (w 0x1c8601982950a8e 0x2e3e01987f10aed 0x2eee105820904f1 0x27c2174c03305d1) (w 0x1c7414c49f18066 0x1525e9c625177f 0x15601984f309ea 0x181c5eec20904ed)) (q (w 0x2a8a5f2c0331712 0x81c0ba4bf78542 0x193c073865a9817 0x2e342eb844881cf) (w 0x303e04e81170232 0x30c621384730895 0xcc26184bf007d 0x18ee150863a897f))) (q (q (w 0x202a61bc3750a91 0xcc3f8480b8066 0xfe019803e8fe3 0x92418c0331061) (w 0xcc01140258066 0x2036019880c8047 0x2afa573c03315cd 0xcc4f94abf8066)) (q (w 0x28ce0198a3293e7 0x2e125c4c0331711 0xcc6424b858066 0x30f60198c7c9877) (w 0x114a019c033023d 0x252c3c1411f8122 0x2ffe0fa8bfe9297 0x1f225d6c1f91759))))) (q (q (q (q (w 0x17c43e64c598bea 0xbbc176803e98b7 0x317e2dc862498bb 0xe9a631c5f90f3d) (w 0x2a4c2a34c658046 0x16043e44a938a8a 0x24ce257893298cf 0x181c30284c91711)) (q (w 0x17dc2fa87a098d3 0x11ec15185ea98eb 0xbb45184c7d8aa6 0x320e23889ae9463) (w 0x321615282a30045 0x225444b84810ab1 0x3c41dd803e9933 0xfa64dc4a50946))) (q (q (w 0x264c63b811b07ca 0x32860c88294993b 0x328e2db85b90161 0x32960c9831b0521) (w 0x1d12653c5510a91 0x18aa654c24d0536 0x80c1234cab8b66 0x2ce2656c1cd0396)) (q (w 0xa6c6504caf85ba 0xa6c4fb4cb1849a 0x10bc2364cb3849a 0x13e40618541196b) (w 0x32e6341864e996f 0x32ee2d885af0161 0x193a65ac0c11969 0xc4c0584cbd8d52)))) (q (q (q (w 0x33061bc8cbf8622 0x330e150802701b5 0x2c2614c31d1851 0x331e65a8cc589ee) (w 0xc74664c0b7052d 0x30de2db8c369997 0x333618e80bd0531 0x331e65a84f9198d)) (q (w 0x332a61bc551186d 0x63414b4ccb8542 0x333e0c68298852f 0x1e8a494c46f1251) (w 0x2592668c2f71666 0x32d412a862b0a82 0xc6c18e8ae68a83 0x2f4a2a0ccb50a82))) (q (q (w 0x30412a80b10636 0x334e2a084f709f2 0x954058819312c9 0x187c66ac4f909ee) (w 0x15062a08cd399a6 0xb5451b81ff03c9 0xada66bc13d04a6 0x13e46624cd98166)) (q (w 0xea266dc989198b 0xddc6534cdd9162 0x337e2ad8548994f 0xcda670c4ad12bd) (w 0x274618486990d2 0xc3e34d830e99c7 0x2fca34dc6450035 0x2c25f9c14d029e)))))) (q (q (q (q (q (w 0x119423383790172 0x339e0b7827899cb 0x33a621584731915 0x31ee1bc8c7b18e1) (w 0x33ae28b85ad10d9 0x33b621780bf08d9 0x18aa677c5d504e9 0x28742264cf18b5a)) (q (w 0x2e5c52484a899e7 0x93c4864cf58852 0x33de12b82d4921b 0x9fa496c2e91259) (w 0xbbc01f4cf98fd6 0x33f6161860c99f7 0x183267fc6370f05 0x18dc3e44d0198ba))) (q (q (w 0x341651a87c29a07 0x1f5a683c62f0c09 0x5a43b74d098bde 0x343645b87c89a17) (w 0x1e8c3c088dd0ead 0x1e8c59987809a1f 0x29343bc4d118eda 0x344e3c0877d0f06)) (q (w 0x129a68ac39d0891 0x181268bc1430276 0x8ac2bb4d198c3e 0x4ec4574d1b8466) (w 0x33f467a4d1d8286 0x347e31b87de99fb 0x34863d485f70fbd 0x17cc691c5ef0f49)))) (q (q (q (w 0x3464690cd211a4b 0x349e45884310946 0x13cc694c4310945 0x34b60bf88049a57) (w 0x22c44dcc4311371 0x1ecc68687d69a5f 0x349e6978d269a1b 0x1e92698c2a704e5)) (q (w 0x13b40584d338c6e 0x34de3ff87769a6b 0x348213ac24d04e9 0xe745aa84a30c3e) (w 0x33d4302806b1682 0x349c67e8d270852 0x349e029831e99fb 0x34e63cf88150e99))) (q (q (w 0x1e7a442c8850db9 0x24643b44d3b8be6 0x2c043c349198f1e 0x34f62f987e09603) (w 0x9444ba4d3f8f4e 0x2c420389b89a83 0x8cc5358ab29a87 0x351e01e8afe9a8b)) (q (w 0x103c1ac803d1565 0x351405884310946 0x1e1a6a4c8b11a2e 0x34642814d4b84be) (w 0x1ac03488af1076 0x2d541ce83910892 0x347421480531a8a 0x345268cccfd1a92))))) (q (q (q (q (w 0x128c2528b5500d6 0x187c1924d158852 0x347468c86051a2a 0x129267eccfd1a92) (w 0x347609d8d198862 0x290e2188a430161 0xfa6a4cd2f19f9 0xbb417782c3167a)) (q (w 0x33f46a484290c1a 0x2cf617482768587 0xb0c26088ab0585 0x33f603884aa8587) (w 0x22aa6a4c1910a95 0xa7413a4d4d8982 0x354611986229a9f 0x354e3cf80a90e99))) (q (q (w 0x1f0a6aac29b04e9 0x35663ce8d578be6 0x356e3c388b90eb9 0x2bbc3d44d5d8f86) (w 0x358612882709abf 0x1ea59ec24f1679 0x77c2bd4d638baa 0x10dc31b87be9acb)) (q (w 0x8ac112820c9acf 0x167c2cc87d69ad3 0xd541f184a29ad7 0x34dc2904d6d96aa) (w 0x35c60c982989adf 0x35ce2518d151161 0x35d667a806b1681 0x35de2eb80750531)))) (q (q (q (w 0x1e6c3cf88b70f45 0x35ee03882989af3 0x2c42bc84a90452 0x33641484d7d9162) (w 0x1a42344cd98532 0x360618287889aff 0x29226c1c2f90579 0x1ac2244d858812)) (q (w 0x6e413b4d8799ea 0x361425141b984e6 0x63c2a54d898c56 0x6346bd4d8b8b72) (w 0x351a6c7c0b11b1b 0x351e28b83591162 0x15dc2a581dd04c1 0x119427880b11976))) (q (q (w 0x2c265dc517147e 0x186c62585770452 0x145c51f8b9f09ea 0x4f40584d9199e2) (w 0x35b42ba8b050b62 0x145c6a38b5506aa 0x16fa582c551147e 0x16d453545bf809e)) (q (w 0x15e402981e294d7 0x1c42348a590a06 0x22c401e84a91636 0x1e8a0f1c8ab06b2) (w 0x36562cf8d938be6 0x17626cbc5f70fb9 0x92c0f382350a6a 0xf42a885b900ee)))))))) (q (q (q (q (q (q (q (w 0x92e1ac83570162 0xa9c11a81b519dd 0x63c01e89eb03ce 0x2c41aa855b0bb2) (w 0xe74244861b00ee 0x92c3068b410c0a 0x13bc52484a91582 0x35346b982c309e6)) (q (w 0x6d46a68d06836b 0x22c403c84a8836b 0x6d42aa839d1aea 0xad436b41b59a9a) (w 0x32ec6c885028497 0x156c68a839d0722 0xb0c51f8d47160a 0x1472582c1b51a9a))) (q (q (w 0x34e265dc74b0512 0x54406d8cbb1b06 0x35f430681d105ae 0x13bc05885b50af2) (w 0x133c0f180e509e6 0x12a4560807700e2 0xd64458803b0946 0x1df20f1cd4d0682)) (q (w 0x32ec12f82831136 0x47c058823502ee 0x2e3c2ea806912ae 0x13bc30d820503fe) (w 0x133c31782f5172e 0x2e2403e806b0236 0x2d043028d1505ae 0xe440f1860d06a6)))) (q (q (q (w 0x15542ab839d0742 0x35341618341160a 0x34e43c441b5836a 0xe4640a875c83c7) (w 0x13d468a489b8f32 0x35340da8b1b1162 0x10c46a686050c5e 0x10ec0848436836b)) (q (w 0x32ee17c878c960b 0x163465cccb902d9 0x10ea677c5210a3a 0x22dc3d54d398106) (w 0x1e4a6a3c7bd0f72 0x24626b9c78b116e 0x35f63cf878f05f2 0x1da26c1c2b101b1))) (q (q (w 0x1b1c3b64d918d8e 0x1d4454f87669b33 0x173c0f985c89b37 0x367640a875883e7) (w 0x20543ab4d9f8f92 0x7126d1c7c71b43 0x9c26d2c0250566 0x11226d3c24d0536)) (q (w 0xbfc3d14da98136 0x214e21688529b57 0x1e92576caed0f51 0xbfc3cd4dad8be6) (w 0x175c03b84a89b5f 0x36ce17c87929b63 0x36d63b68a710f01 0x18b455f88ab0c09))))) (q (q (q (q (w 0x1ac67a4db7836a 0x36ee41787749b73 0x1a743cc4dbd8ebe 0x36fe3d487db0ee6) (w 0x321a6e0cb330ec1 0x2b042244dc380d2 0x14c27f4dc58852 0x1d8c5b0877689ff)) (q (w 0x34826d6caef1b5a 0x1b5a57fc5d315fe 0xd5c2a98aff1582 0xbc430285df1b6e) (w 0x18345c483d91b62 0xf646e28d4d036a 0x18142ee860d1712 0x321a57fc1b51a9a))) (q (q (w 0x1c5428182550282 0x371e4a887629b63 0x101c6d889bd15de 0x154c2a68ac11a2a) (w 0xd641aa84291682 0x17742ef8aff13d6 0x36dc6a686050c1a 0x6d61618341036a)) (q (w 0x1e3a1acc6c70edd 0x18dc3eb46c79ae6 0x34be69781b495ff 0x36c6205840f0a95) (w 0x6d469780f919e9 0x1e0c4ad876e9a5f 0x326c176860c9b6f 0x37266978431036a)))) (q (q (q (w 0x95c07c8bf11a85 0xb1c2bd4dcb89ea 0xf6462e42c78952 0x12844e242c7858e) (w 0xb1c4dc89c58baa 0x6d46978dc90862 0xb320dac60d0586 0x362c2ad42c385d2)) (q (w 0x1dec0b48766858f 0x16042cc88ea9a5f 0x1e3447787509b93 0x1efc57887589b9b) (w 0x16f2578c76f0f06 0x35340da4dcf881e 0x20ae176882a836b 0x1e2a6a6c1490fcd))) (q (q (w 0x1e6c3b287b10d3a 0x374e0ff82349ba3 0x1d9c3df8b610ef5 0x93c0fe82c29bab) (w 0x107c3d542c3967a 0x175c24e82189baf 0x175e0138d82893b 0x360e3d285ef0f51)) (q (w 0x1eda6ecc2ff15d9 0x8ac0f24ddb9806 0xba44c8c99105a6 0x12fa174c4ab07b6) (w 0x2742444ddd8432 0x2c26efc447089a 0x5942364de18622 0x3e41748a1e9bc7)))))) (q (q (q (q (q (w 0x12fc22642e9849e 0x240612b89009bcb 0x12926a1cd43143d 0x27c6f24de781de) (w 0x37a621889b09bcb 0x119a6f2c4291bc9 0x1f8a6f5c46d072e 0x17cc6c147e38852)) (q (w 0x37b62f9879c9b07 0x2f9a6f7c09717cd 0xfd45f04df180d6 0x37ce0a6851487eb) (w 0x138431a4df59572 0x37e60fe81709bef 0xbdc6fdc0f910bd 0x14ec56887e69bfb))) (q (q (w 0x20f40da4dff900e 0xeec1f44e018682 0x326e4068c9a9c07 0x381600a80130a5d) (w 0x1472703c1df007d 0xf2428e4e0987a6 0x382e0a78b530a2a 0x326c0ef82ed1201)) (q (w 0xb340788e069c1b 0x2e243064e07859e 0x381c5188cfa9c1f 0x38461f6852a99f7) (w 0x1474709c6430a3d 0x16c02e83369c2b 0x386600e81a89c2f 0x2c270dc9710ec5)))) (q (q (q (w 0x32270ec4f103c2 0x5bc1064e1f8102 0x93c496803e9c43 0x388e00d838c925b) (w 0xb9c0b7824f04e1 0x389e0c680b09c4b 0x16439783630715 0x77c4804e2980be)) (q (w 0x17c02d85149c57 0x37c66f888ae9c5b 0xb641984e2f8982 0x35942ea82d29c63) (w 0x26e2719c2ed03be 0xd245824e358776 0x17bc3d94e3786da 0x38ee21484469c73))) (q (q (w 0xb3271ec51912cd 0x8ac16741db83b6 0x3906715880c9c7f 0x1b6a721c8231679) (w 0x20643db4e458692 0x39262f9874c9c8f 0x20ca25fcbbb097d 0x15fc2c8851f0dee)) (q (w 0x1bde1dd8b891c1e 0x2f92419c9a31319 0x1314406843900fa 0x93c3df8609095a) (w 0x20cc69085ef05d6 0x361c5a249a38c5e 0x20cc4d184c108de 0x268e2aa842d0c5e))))) (q (q (q (q (w 0x183469880990fe1 0x361e1758d209777 0x20340b78c3b1b05 0x361c3044d83898a) (w 0x20cc1538d831b0f 0x1f2464687589b07 0x361c41984ad0bde 0x268c31788331b06)) (q (w 0x5bc6b049a38aae 0x3c42b5892c991b 0x24b643d8df68ad7 0x203426382071465) (w 0x61c4964d618c5e 0x14b418289591376 0x1c043d1879d0f12 0x28ca496cb5f0be6))) (q (q (w 0x21da6c1c62f098e 0x7146c98d8782ee 0x36544964df78042 0x8146fb82a1108e) (w 0x7a46b08d8305da 0x15542ab84c1101a 0x1fc4306492d9346 0x167c700896a9ac3)) (q (w 0x167c2e4841312d7 0x365631786089b07 0xeec62e4df7925a 0x393626d89ba9c97) (w 0x17cc23b87890f3e 0x167c01082a112d6 0x81c10281c492d7 0x18bc49686049c9f)))) (q (q (q (w 0x21dc4b58a02925b 0x846c183a30b96 0x15542ab87f90b3e 0x114e21484528747) (w 0x15fc40583a31b25 0x2ce21d1cdf7125a 0x13a46358619060e 0x1efc3e484db1886)) (q (w 0x11dc009800b0bde 0x7a46c1852d0a3e 0x24b625684c1101a 0x15fc6b580210c12) (w 0x15541d1862f0c0e 0x25ae1d18d090aae 0x280e214847d088d 0x24b462e85810f49))) (q (q (w 0x35ac2f98605098a 0x155c2aa83a30042 0x26e2496c62f12d6 0x27d417a803f105a) (w 0xe8c49686030416 0x3424317896b1346 0x317430343a38746 0x2c8c3ce4603898a)) (q (w 0x180c724881d1172 0x268c26084ad0c5e 0x1c46f5492d8746 0x24b64968d0692d7) (w 0x28d26c1c5ef0eb1 0x37de4518d831172 0x12b4260880d0b22 0x7bc64f8cb89c93))))))) (q (q (q (q (q (q (w 0x147c2e58ac910ee 0x21de581871b0dc2 0xd42728c80b1b29 0xc419d86a31c26) (w 0xf44702887902d6 0x212428f851d16be 0x3f443b8e538b3e 0x24b42bf819b0fe2)) (q (w 0x155c2aa83811346 0x37dc25d8a3490ef 0x19243514df79ca6 0xcec0668351003e) (w 0x147443c814b00fe 0x394c2f7802d0eb2 0x11246dc8e3a805b 0x37dc219802c8c93))) (q (q (w 0x15fc0cd88771146 0xe044d183a3125a 0x1e8a016c5570aaa 0xe8c72485f31ca2) (w 0x3424016892d1346 0x126403d402d805a 0x10b412a80c11bd6 0x21de40586088747)) (q (w 0x2f9a496c7f1098e 0xf944d1c3dd1582 0x10a430486051712 0x190c21b4d098982) (w 0x180c3d48acf11a2 0x1e1c3888743095a 0x280a6fbc6051066 0x280e6fb87c30982)))) (q (q (q (w 0x315c3e184c10c09 0xe040cd8a030eba 0x20cc3c386f50e86 0x190c5f387c29407) (w 0x1ea416c8d4b00fa 0x147c28e80fd098e 0x280c2bf87f1125a 0x1d0c41987871c02)) (q (w 0x5544764a038e22 0x172c40283490482 0x34243e1892b1a3e 0x160438886f504b2) (w 0x1f32476c7df0b2e 0x11dc3cc8d0991ca 0x840e283a70542 0x66c31a8c570eba))) (q (q (w 0x1c4437a87430702 0x195c47281889a3f 0x1a7c3e68d4b8d12 0x1f0c1a884c1168a) (w 0x8f41ad833b1a3e 0x105c2e58985046e 0x5ac0bb8413083a 0x17241a0815d02c6)) (q (w 0x1e1c31b851f0a5a 0x1f7c2c0859711da 0x155c0cd862f1406 0x1c443a185550702) (w 0x1f9a016c02d0fb6 0x23b62d185c11696 0x10ea0c1c1830a59 0x31044014a038a36))))) (q (q (q (q (w 0x14b410985ca9697 0x2d46f54c418b46 0x121c1d34d1f89de 0x380618c80b09bef) (w 0x188a484c3491211 0x6ec13c4e4989de 0x37920ddc2a701c6 0xc5c70042798072)) (q (w 0x3e44d989009bcb 0x37ac6f149b38ba6 0x30ce0a78c329ca3 0x12aa729c7590f2a) (w 0x13bc09f813b1ca2 0x1ee440787aa9ca3 0x17dc6bc4e558f7a 0x394c3e44e579a1a))) (q (q (w 0x377624c8ddc9ca7 0x1c9a72cc0ab1011 0x18a2714c7371c52 0x17dc3cf4e5b85ee) (w 0x39e34180e69cbb 0x12aa72fc69d0f2d 0x397c3ec4e6187b6 0x345668a8df09cbf)) (q (w 0x246e6f580711235 0x382731c5bb0c55 0x2c2732c135027e 0x10b4728883116f2) (w 0x1b02733c6270466 0x165c11d4e69877a 0x1d8437f871f0f2a 0x1d8c4c087888477)))) (q (q (q (w 0x31962438c649cd7 0x2902206c40d16f1 0x3d42554a418b66 0x1e7c52687a481eb) (w 0x16ea5bcc7a30f36 0x1dba736c051009e 0x130468a4e6f953a 0x223c595863e9ce3)) (q (w 0x1ddc739c5fb14ee 0x1b94391879d1ceb 0x39e60608dea9cef 0xcdc26e823d0fcd) (w 0x199c043814f128a 0x29dc21c864f100e 0x1bf43bd86e10efa 0xaf416c82dd0e36))) (q (q (w 0x12ac2bc80e503a2 0x7a405883eb077a 0x188c256880d0bfa 0x18ac18e831b05ee) (w 0x39f611e8ade9cf7 0x123473b8e7b1485 0xc7418d855d0c1e 0x5bc6d34e7b8c56)) (q (w 0x3a0640686011cff 0x3a0425286f70945 0x188c73c8e7b049a 0x1bde0168e710aaa) (w 0x1dd446e8d1f0e95 0x281405182f70502 0x24242904d1f9bd6 0x1bf43bd877d0eea)))))) (q (q (q (q (q (w 0x242670b88d10f02 0x17f43008d6902ba 0x1e3273dc2f7101a 0x1ef438287b91556) (w 0x162c28e834f068e 0x55c0eb86970ca6 0xccc12f82bd0202 0x75e5ff8e1705b2)) (q (w 0x21045e78e590501 0x1dec3be877514ee 0x2ffc0eb87810dfa 0x75e4238e171212) (w 0x83c73d84a501ca 0x22272cc2f7108e 0x18fc53aca751c16 0x3ac33d867d0cce))) (q (q (w 0x83408081d1057a 0xb6411b833304be 0x39ee70b81e91c62 0x21045e7851b119d) (w 0x1df43ba843714ee 0x39ec3c086fd0ef6 0x211c70b890902ba 0x17f43008e7b83d2)) (q (w 0x48c49884ad101a 0x18ac17b8e59063e 0x183c2ae8e770c46 0x1c7c3214e59891a) (w 0xbe459584370dfe 0x3a0e73d88d11976 0x3a0c3ba82f91cf5 0x75c10882bc9cf7)))) (q (q (q (w 0x39620ebc2d91c62 0x183c2468e771a3e 0xb473885550aba 0x18040b78d688423) (w 0x12942558567101a 0x1fec12880711402 0x347e4198deb140a 0x18ac6b4cd69063d)) (q (w 0x70c6fb4e5982de 0x94413b8271011e 0x3964028842106fe 0x17f4300816f036a) (w 0x20cc016880d098a 0x383c07787f08387 0x70c25284a30776 0x155437b82111a3e))) (q (q (w 0x1b020e1c02d1ce2 0x8462e9880d0936 0x29d424dc3cf1c11 0x19ec33e86670c7e) (w 0x2ffc70b825f01d6 0x29dc42080e68d83 0x1dec3be816d047a 0x2ffc36087810dfa)) (q (w 0x211c4848e170662 0x1b060c3863481cf 0x1bde70783bb0ae9 0x1d2a0e1c4310385) (w 0x1e34484c7751172 0x347e05f80b094eb 0x16d42d985551bd6 0x255a6f5c1c3005a))))) (q (q (q (q (w 0x255e2ea856d19fa 0x7442b88b490579 0x234411b815d041a 0x27222b8ce3105b2) (w 0x255e016861d12ae 0x2f3c09181871011 0x1dd42968ac91082 0x1bf43bd877d1626)) (q (w 0x16542b88e170f02 0x39ea2b8c84703d2 0x255c2b88b4985fa 0x183c2468deb1cee) (w 0x70c2da85b30aba 0x164426084ad005a 0x2c22b8c601101a 0x37ae3138957863a))) (q (q (w 0x48c073c10101cd 0xbdc18f833303ae 0x39c0eb4df784be 0x2e72073c25f0666) (w 0xbe421b8b5f0dfe 0x23440b180e71976 0x256436040e7908e 0x1df43ba852d1082)) (q (w 0x1e0438d86fd0ef6 0x1234058812301ce 0x39dc42381e90aba 0x399c51982d71bd6) (w 0x1574307848d0ae2 0x16d42d985950336 0x1304256802d0386 0x3d2073c80d098e)))) (q (q (q (w 0x1b064d885718ada 0xb42d985b50162 0x2652073c1c301ce 0x39c25284a30ada) (w 0xeec69440e78386 0x39e21880e68387 0x1e8c3b182431cd5 0x39e0738556932b)) (q (w 0x37ae7188afd066d 0x2442647c3fd191d 0x24aa704c0e704aa 0x1e743d28777173a) (w 0x2e7600687010e46 0x40438686430f7d 0x385c1998e598bee 0x97c5a488d105b2))) (q (q (w 0x299a5a4cb9d05b2 0x1dec3ba877d0692 0x2d243c0871b0dfa 0x359c5cecb9d001a) (w 0xc7c3148a050c02 0x123402883eb1c12 0x130425680e7005a 0xc743154e6b901a)) (q (w 0x16045958e149ce3 0x1e743d287771cef 0x281273dc7010e46 0xdac4c24e839ca2) (w 0x2e743c187810efa 0x58c6fb4b499692 0x18a447f85f711a2 0x12345a482d70c02))))))))) (q (q (q (q (q (q (q (q (w 0x12b42608e7b101a 0x2c47388e831ace 0x66c073802d1cd6 0x18a626084ad0aae) (w 0x97a5cec31b0c55 0xccc70b88d11cb2 0x2d2416c86011cb6 0x359c2568e7b11fe)) (q (w 0x18a40298b9d1236 0x39c2aa802d091a 0x131440684c1095a 0x2d260288d268c53) (w 0x18a601688130c51 0x1e52409c9f50c19 0xbe40eb4d278bee 0x75e2fb88ff0f2a))) (q (q (w 0x12926fbc43504bd 0x39c3148e5980f2 0x3a0c2fe8d688c53 0x35a64068623140a) (w 0x18d441384dd08ad 0x256462088051082 0x1e7c2c083490b2e 0x1c8c3ce87a50f12)) (q (w 0x18d600687010f46 0x1f243ca83491555 0x1f5c39d870d0f7e 0x18d42fb8aab801a) (w 0xb46b48e5b9ace 0x7a426084ad01ce 0x2034178816f1b4e 0x1d32314c6290aae)))) (q (q (q (w 0x35a63c4879f1866 0x157a735c5970f8d 0x24ac2cb863503da 0x1e8c3d285810c6e) (w 0x9fc0c28cee83db 0x2aac17c8b0514ee 0x1cec37887bf0f2a 0x18d60f685f70fae)) (q (w 0x18a607386291cb1 0x7a472d840d1235 0x12b4260880d098a 0x39c3148555005a) (w 0x75c0f6402d9c12 0x75c12c863483af 0x3941d8896b1a2a 0x382401684a50946))) (q (q (w 0x39c2ab819b0aaa 0x53c3ac402d8862 0x1f2440d875881cf 0x7b620483c083af) (w 0x1e743bb8beb0e99 0x18d61218dea8c53 0x1d8a48dc8d10f05 0x1e942cb896b926e)) (q (w 0x1a1c0b64aab8f46 0x37ae04286428d0f 0x8f41984e098872 0x189c206872c9cb3) (w 0x1a743b34e5b8c46 0x59467e4e718f1a 0x370c4cc4e7b88ca 0x119a741c29f049a))))) (q (q (q (q (w 0x1df273dc42d1cf6 0x1e6a742c76912b6 0xaac36c4e878be6 0x3a266c987da8db3) (w 0x1eda745c5b30161 0x2c2746c7c3069a 0x188c72887390466 0x39ec2ee86271cb6)) (q (w 0x35ac2cb87de9ca3 0x188c5a4872c9d1f 0x1442df4e918c4e 0x128c0b28cb48b7f) (w 0x5944524e93885a 0x3a5621684a50946 0x39462168e510059 0x188c398831d1d15))) (q (q (w 0x17cc6df4e8b8c4e 0x1d8c5d087889d2f 0x3a0c74cce970f52 0x131464b4e9b805a) (w 0x380c7074e9d8782 0x70e0e18b889c07 0x13144068b891919 0xb415485531d2a)) (q (w 0x1e7c407879a991b 0x1f0a74fc59f0be6 0x3a7c3e687b7127e 0x3a862f987da9d3f) (w 0x3a2274dce9b1d11 0x154c6468e899d3e 0x1e8a646c02d1d36 0x12045454db59b6a)))) (q (q (q (w 0x193c3238e189517 0x7a4751c34f1d37 0x203421b88b918d6 0x3082752c4db095a) (w 0x30864b883310b1a 0x136c21b8c6b069e 0x12e46104ea78486 0x30861218ea70976)) (q (w 0xb5c306857f12d5 0x11541b58ea51842 0x34dc2cf84db0486 0x1c8c3cf87010ec6) (w 0x22045778d5f0dca 0x2bbc3d14c219ab2 0x39e2610cc211ab3 0x15641c08c21085a))) (q (q (w 0x19469d4e79991a 0x3954743834d083e 0x154c74440658b3e 0x3a1e0168e791a77) (w 0x15fc3038d871c9d 0x1d3a727c59f11d6 0x1e6c3bc8daf11ba 0x10f26d7c0251c9e)) (q (w 0x1d74727c34d0106 0x3a263c387b70f86 0x1e043ab8dab11b9 0x3a246d78dab8f46) (w 0x27cc256880d1b5f 0x10b45838e7b0bba 0xa8c2a98c8d1d0e 0x35624f9c02d1cf2)))))) (q (q (q (q (q (w 0x27ce4f98c8d1d32 0x1dca583c02d1a76 0x36ba579c78715e6 0x20342f185dd08f2) (w 0x154c74a8e7b095a 0x32340168b0713e6 0x27ce0608c868bc7 0x20345c482090c0d)) (q (w 0xa7c0254b07898a 0x10246948b071d22 0x20cc3fb86270e5a 0x12e01685e30c5a) (w 0x2e240258da71d21 0x102469484c5160e 0x189c3fb88330e5a 0x12e2f1802d0c5a))) (q (q (w 0x7b621881ed0955 0x7b2583c9370ebd 0x16043c141ed80f2 0x1da45b087c8991b) (w 0x13140f64d3b8efa 0x3a2c39684091a52 0xb431686270fee 0x14aa6acc5e303db)) (q (w 0x36be72c89590a72 0x1b7c38b87610ed2 0x1d8a72ccd11152a 0xb5c72c4e79952a) (w 0xbdc2ca84c71466 0x8cc18f81231d22 0x35643fb8e670c4e 0xb42f1862d0096)))) (q (q (q (w 0x18142b184a68097 0x12c253c62d0fee 0x1fdc119831f0276 0x18b46ac8e910c4e) (w 0x1f5a025c02d0bc6 0x39663d18d598bee 0x1b9c3938daf0f15 0x20643d64e67927e)) (q (w 0xb5c72a8e671d0f 0x1ef440c87b09cab 0x12b42638a331caa 0xc7c091813b094e) (w 0x154c72881ed1d22 0x8cc17b85950096 0x178c3fb862d0c4e 0x23743a9404b805a))) (q (q (w 0x1fc46dc41ed8f3e 0x22bc223810f036a 0x2afc26085dd0892 0xb6016804b0852) (w 0x17aa087ce710f39 0x378c25545e3855a 0x11d4058813b027e 0xbe43a54de3885a)) (q (w 0x39565a4862a9ca3 0x39c64e8824117e5 0x189c39c85b51bc5 0x1ee26f1c6231cb6) (w 0x23743a54a119422 0x43c3de4e5b8eea 0x3a663168e90821f 0x3a963bd88dd0ea1))))) (q (q (q (q (w 0x36ba0f6c1ed0ef9 0x211440d87570e26 0x36bc0d087489b5f 0x1e2272dc1ed1cb6) (w 0x396c0f687771b5e 0x399c54a87689b5f 0xab4240810f1a22 0x131c51982d71b5e)) (q (w 0xc7c091813b094e 0x8cc17b85951d32 0x378c2f387f70c4e 0x43e016862d0bca) (w 0x1fdc20488ab1a51 0x1cb424284030752 0x321454085e51bc6 0xc74418802d0bce))) (q (q (w 0x18b431387f7021e 0x43e316810f1d16 0x43c419829f1d21 0x43e016862d0bce) (w 0x1ea43a68c470f11 0x43c69044a78f3e 0x378e49f87b69b5f 0x1e1a72dc7cd0fb6)) (q (w 0x1e1a733c75d11ba 0x1f0a745c75d17b2 0x1943e34e5b9cb6 0x1f0c74587a89d23) (w 0x3a9e1ee85929d33 0x1ee43a881a10f19 0x368e6d187929d53 0x11b2755c06b0949)))) (q (q (q (w 0x1ec2432c46710ca 0x283a756c7d718aa 0x3a7c3ed4eaf855a 0xb46af8e991d5e) (w 0x6843cc4eb1821e 0x159c7014eb38f52 0x3a0425183d71162 0x9342188e830bb2)) (q (w 0x3ac441987cd1d66 0x3ad6087875d1b5e 0x3ac475a82ab141d 0x283e0878e5b005a) (w 0x22c41d480170199 0x12b41ad84a307ae 0x53c04188b908aa 0x1e7c3a6877709b6))) (q (q (w 0xb421885f30f3a 0x3abc6104e5b941e 0xe04087802d1cb6 0xeec5c482729cb7) (w 0x3a0425284a300d6 0xa7c12684311d06 0x3932757cdaf1066 0x1e8c3cf87890b3e)) (q (w 0x396c5078eaf0be6 0x39340328d929c9b 0x1cc5004a0f941e 0x18042fe820d0ae6) (w 0x6f40db84a5101a 0x321406882af00e2 0x33f41eb88b115aa 0x11d423385eb0bca))))))) (q (q (q (q (q (q (w 0x3a4c57641b7885a 0x1ea47448e67095a 0x283c0db8e7b08f2 0x17cc087802d1b5e) (w 0x12940388864837b 0x10f425688658946 0x1ddc3cd8083069a 0x11e40de879d0e9a)) (q (w 0x283c21681b71cf6 0xeba0dbc02d1b5e 0x33f461e83d71162 0x10b423a84670bd6) (w 0x1f41288272837b 0x12b43008ad5887a 0x1edc1a688651066 0x1784216810f0f86))) (q (q (w 0xb450781bd1cf6 0x17cc6d781b71066 0x1e6c1a68ad4821f 0x12b4300810f0f3a) (w 0x6f473d85e11d2a 0x36bc50781b71066 0x17dc3df410f805a 0x6f60878d96836f)) (q (w 0x1862432c1870a59 0x2d2a2d4c3070b52 0x190c01888c30d6a 0x283e53b888f02c6) (w 0x97256ac5a10fcd 0x14b25a5c2d9141e 0x2d2a642c5a31822 0x1f6439f870f0de6)))) (q (q (q (w 0x1234379c7c10f96 0x168c0c1470f8aba 0x1cfe0a4850e8307 0x2cac3874d9789ba) (w 0x43c3e08785037a 0x16c02e8338837b 0x16841b388028e1f 0x58c2c58adf1186)) (q (w 0x32141b3c88f1c2a 0x214383872f0dd6 0x234456982d904be 0x2b4617e8ad09b5f) (w 0x2b865708bc30cb5 0x7dc47885090ba1 0x142419b4bc383de 0x200a72dc5cf1c9b))) (q (q (w 0x201c46187e70306 0xce10580329d27 0xfd25f0c3c717c1 0x130471d43f5878e) (w 0x376615c8dd89c77 0x24a2573c19315cd 0x10ac08f4929884e 0x32761058c9c823f)) (q (w 0x3a3a74acdcb143d 0x13bc5ba4e8f8a4e 0x37666180dc96eb 0x3472661c5d31ac5) (w 0x11146dc4d1d8286 0xb0e01e82c29ac7 0x2f925bfc24f16fd 0x13c66b4be5807a))))) (q (q (q (q (w 0x2fce0038bf299af 0x26426bacd751c75 0x9544f94991849e 0x15ae2b5803e93e7) (w 0x37fa6dcc0071ce1 0x31bc4674dff9c2e 0xa040558cf8919f 0x346c1ee896e99f3)) (q (w 0x152c058822b0afa 0x21c431184f90116 0x16b47248517173e 0x259612a896489f3) (w 0x333264ec0331939 0x16447194ccd84aa 0x335e0a18cd69c67 0x2fca66ac31b19a9))) (q (q (w 0x13c469a4bf380b6 0x39262608d749a6b 0x6f26d6c60f1b59 0x6f608787a704b2) (w 0x29dc4478bc9100d 0x39c665d8ea49793 0x1d1a757ca710ecd 0x3ac616c88b514e2)) (q (w 0x3222742c2d91d09 0xb646cd4c898aa6 0x322424285e89b37 0x39c46cd8eb58546) (w 0x3aba6cdc62d04b2 0x366c3168d470bda 0x33e26a3cd57099e 0x1d2c22a836b06d2)))) (q (q (q (w 0x21145ec87131ca2 0x33e475a8eb099f3 0x3ad469d4cf98c5a 0xbe4312878f0b6a) (w 0x33e40f680b105ee 0x351c267862d04b2 0x7b60de84f509e6 0x22dc67cc5f70f65)) (q (w 0x1c9c3818b4a9aaf 0x157463588b70dce 0x2d2a6cdc5ed1aae 0x1c5c36f86fb0bee) (w 0x1d825a5cc6b0d3a 0x366c5a58eb794e2 0x1cc467c4b4b8c5a 0x18b454588b70162))) (q (q (w 0x31525a5c48d1696 0x5c1c64cf98b2e 0x22c11281c5838a 0x33e43e485b50c4a) (w 0x107c1a6852102ba 0x1da415685ed0f5a 0x366e31680b10d3a 0x2a2c3e48cf90f59)) (q (w 0x2c46cd878f0e62 0x13d40f68b4b0c5a 0x6f46a384cf09e6 0x9642f98e8a83db) (w 0x50409b8a129697 0x842a98a690a06 0x22dc3db4a138902 0x3a443e64d9b8be6)))))) (q (q (q (q (q (w 0x2bbc5a58a131b36 0x351c267825903da 0x1cc455541ed837a 0x18143c4857f1d6a) (w 0x13d431680b1102a 0x22e4256879f09e6 0x2aae3ce84cf0e9a 0x50c0a082550525)) (q (w 0xa4c5308d229697 0xc9420384a900e2 0xa8c2188b4b0162 0x3082530c7a909fe) (w 0x29642538a61116e 0x1d3445c84ad1556 0x1e74267879f04b2 0x296632f87e6894f))) (q (q (w 0x165c2d08a618156 0x17b43b1882f08ae 0x1c8c38088b70f36 0x2a2c6bc4aab8f3e) (w 0x2c41078aab0f12 0x183c27984f50c5a 0x1e22555c4cf091a 0x30825a5c59f1376)) (q (w 0x133c03288b71426 0x129c55587a90f3e 0x1960de825903da 0x6da0f6c5f30f99) (w 0x5740e244a78b6a 0x1ec420f834d0a42 0x89468882ad0bda 0x1e4c31282f90116)))) (q (q (q (w 0x17dc3eb87310b6a 0x1d5c31680b104b2 0x13cc3de87a317b2 0x1943d18ea109ea) (w 0x22d43ae4065837a 0x2aae2a985e4838b 0x1bca610c0ef0241 0x12342678c6b0bee)) (q (w 0x1943e087a7037a 0x6f6150829680cb 0x9fc22a81850a71 0x954148429791ca) (w 0xa8c30f80b1031a 0x22dc3bc46f39912 0x1d7c40a87490bda 0x2012688c7750d3a))) (q (q (w 0x154c6ab4d23904e 0x1d1a6a3c2a90bce 0x326469388150d3a 0x344668888331a8e) (w 0x1da450dc2a91435 0x33e42c087ad126e 0x1df441987c90b2e 0x1cc447f4d119a22)) (q (w 0x13d43168d111626 0x244247fc4cf09e6 0x23fc419824d0862 0x43c267862d1a22) (w 0x17cc759875c91ff 0x43c47f8e9f1426 0x23fc74b4a1380ca 0x23fc0f68a1300ca))))) (q (q (q (q (w 0x20743c341ed80ca 0x28c26784569427 0x13fc4f48a1310ba 0x2dda509c8ff021e) (w 0x284c3be87cd1b0e 0x23fc27f89e903da 0x286a0f6c10f00ca 0x22dc3cd88ff8c5a)) (q (w 0x160449b4a138f3e 0x20cc3d285971627 0x133c50987630c5a 0x167c4dd4a13821e) (w 0x133c3c48a130f52 0x8c43fa4a13821e 0x13d4058831b16ee 0x21725bbc10f09e6))) (q (q (w 0x13fc3d489e9184a 0x1e7c3bb8a1316ee 0x7b6087806503da 0x1e0431688331ab1) (w 0x7b43d18ea10f46 0x36743ca41ed80ca 0x2dde20985149427 0x3462612c1c304e5)) (q (w 0x34461268c2500d6 0x32a41268b1d0525 0x349e1bf87289a33 0x346414e84870046) (w 0x13cc02a8ca90aae 0x18046124d478c3e 0x3096128883304e6 0x34464198e811a21)))) (q (q (q (w 0x370a6abc24d0dad 0xeba6abcd57049a 0x10dc1a0872907fe 0x101469443ff8046) (w 0x1ed26acc72906fe 0x1f2c3e0893f07fe 0x7b4243804b0fb2 0x35660258d5887ff)) (q (w 0x12b40e1c1c30c19 0x1f404c87f10872 0xa9c40a875b184a 0x35e63e088150eb6) (w 0x125c40685fd14d5 0x285c03884a8892f 0x2e245c883bb0862 0xa9c1288bbb05e6))) (q (q (w 0x35e402a8497011e 0x20543ad8e5f0ee2 0x17dc3ee87090f2e 0x1e9c3ec88b70f6a) (w 0x7b43e580650f0a 0x344614d8d109af3 0x12b46ac4d579aae 0xa74243802307fe)) (q (w 0x1943c28d111aae 0x35e46a383ff83da 0x1f643e588b70f6a 0x1e9c2fb87dd0e12) (w 0x34460f680650f0a 0x73c0e582450331 0x70e0e1880d02de 0x846a3c93f0f69)))))))) (q (q (q (q (q (q (q (w 0x1d6c04c87f10386 0x1e9c3ec8c250342 0x6843ad41c38f2e 0x1e9c3cb81c3054e) (w 0x70c72f87708387 0xffc6a341c38f4e 0x3444267804b0386 0x1f643e585f70fba)) (q (w 0x1943c287c10f4e 0x88c0cc404b83da 0x34f2032c1cf0396 0x12e0f687a70096) (w 0x230a0e1cdeb04b9 0x16a4274865714c6 0x7b622a836b18da 0x14ac564836906a1))) (q (q (w 0x352c34f4223901e 0x14ac296822306d6 0xb2e165857887ff 0x178e24085530bc5) (w 0x1e1612b80f917e1 0x14b23e0cb2b1671 0x1ad41d9855f02b2 0x194c01883690d2e)) (q (w 0x31ac1d9c45502b3 0x8f420b87c109ba 0x298e2e585c90482 0x189a301c6030c09) (w 0x2ce426782e3182a 0x2fc60a78d970a1e 0x24ec18188f71671 0x2fc4256860905ae)))) (q (q (q (w 0x17b43c687511422 0x90411e8dd71912 0x165c6ea85cb0b92 0x1ef437487050f7e) (w 0x30aa508c62d0f72 0x305640d8bf1899e 0x133c40785950fed 0x90411e87c0984b)) (q (w 0x34462cb85cb0b92 0x215c45c87590df2 0x165c3e085c89a7b 0x34f26a3c7590f83) (w 0x34443d94d3d9b2e 0x34f42f686e70e06 0x351a688c93f1b2e 0xe163a586dd070a))) (q (q (w 0x20c0a7886b11a9 0x90411e870f070a 0xe0464485ed117e 0x14141d943858336) (w 0x172c2e48241082e 0x12e439387b30b2e 0x309445b43b38976 0x21ae11e85ca8dbb)) (q (w 0xb5c1c286e70765 0x12b425c84bb0c12 0xe165ad862d1a22 0x90c36f87c10edd) (w 0xece45f8241047a 0x27442e485970edd 0x344a886de8f83 0x8ec5e08b3891ab))))) (q (q (q (q (w 0xecc17082e311aa 0x2d6c6cb8d3d1516 0x9040ac423b8f82 0x2d842e584550dbe) (w 0x182416b83590b2e 0x142c28284ad0976 0x1f0420b841d00be 0x1d945b087b282b3)) (q (w 0x1b741c281590476 0x305440a41598c5a 0x17b43c987570477 0x1ec21c2c62d1912) (w 0x1db21c2c3851196 0x5643eb838516c2 0x67a0acca110572 0x12ec3048b3905ae))) (q (q (w 0x90411e88b9095a 0x1d4c0a785cb0b92 0x34ec64485ed0f1e 0x1f2467c8e6b0f5a) (w 0x56437587070f8e 0x2c920acca110c5a 0x12340ac419f8a32 0x18b4301892d0afe)) (q (w 0x10e20acc5db0096 0x365c59c80818102 0x37fc1818b38870b 0x8f420b83850976) (w 0x323c56485c90482 0x32242f687750e92 0x1de437086fd0f06 0x2c1c3c083fd101e)))) (q (q (q (w 0x5641fe877d0ef6 0x180c496857f0572 0x5662ed804b0c5a 0x28c467d880d1c69) (w 0x1e3417b8253070b 0x17bc3df89bb0c32 0x1ef43e1859f09b6 0x5642ed804b0f72)) (q (w 0x1b76129892e8767 0x1bd43ef858114c5 0x3a3c5af8ac916b6 0x31ac37881ec8dbf) (w 0x2d7c36f84db0bde 0x350a36fcb5b1d1e 0x1b74149822f0626 0x1e6436ec2530546))) (q (q (w 0x12b45f580a30152 0x22e23e0c75d1aba 0x7b246ac5c90a0a 0x167c6358a831092) (w 0x12c2f187c109b6 0xecc5ad81590bb6 0x2a0c37381ec8f83 0x136c2cf8c6b116e)) (q (w 0x2d6c0ac87c11bc6 0x163424a47c18766 0x125663589711592 0x17044038d4d0a25) (w 0x16844b88ac7111e 0x2d6c63584950b46 0xb5c720860c892b 0x173c2bf85090672)))))) (q (q (q (q (q (w 0x201a497c24312e2 0x168c52c49519be6 0x125426c84dd125e 0x1d0c3b986df0aba) (w 0x2d6c15c848d0dea 0x1b7e5ae8716892b 0x31ac497ca8303d9 0x215c24a84db0b3e)) (q (w 0x176c0258b5b0f82 0x1e4a24ac3b302b2 0x2a425680a30dba 0x178c3ab88b917d6) (w 0x1b762ed804b0f62 0x1f0630c832d0b9d 0x1184120858d120d 0x5243e085a70b4a))) (q (q (w 0x1b7420f8c6d0a26 0x1b763ed84db18d6 0x24dc183858d1671 0x136c27486190b9e) (w 0x5242894a118486 0x16342e0846114c7 0x28442d385a50a3e 0x31ac38586ef18da)) (q (w 0x1db40b487db09b6 0xecc0ac84950dba 0x1b762f787c8892b 0x94c67d84ad1c69) (w 0x1f243c782f71172 0x17bc4dd86190ea6 0x167c2ed804b0bc6 0xcda508c7c70f9a)))) (q (q (q (w 0x163459c8b5d860e 0x2b342e785cb0a12 0x2b24383872f0dd6 0x137c27087c70b3e) (w 0x303446a4c158f9a 0xb8c28a85e30ea6 0x167c60a814d0976 0x1f343d68a110f8e)) (q (w 0xbdc726861891ab 0x173c3c78253070a 0x34ec3b48243105e 0xecc2ed804b11aa) (w 0x1f1c0ac87cd0b3e 0x1f042894385892a 0x1f9c6fa8acc8f83 0x8f43e084e109be))) (q (q (w 0x162c2c688d58b9e 0xe14508c41f11d6 0x1c1c3e387cd0b3e 0x56424a86eb0e5e) (w 0x52c28743858766 0x136c63581ec8297 0x1df43bd87871606 0x1c6c37e86e10f02)) (q (w 0x189a0acc159070a 0x14aa0f6c4f50632 0xd8c52d438586d2 0x125656685ce8767) (w 0x1c4437a8acd1bb5 0x107c24a4a5b8e86 0xc0411e8336892b 0x183416b89169607))))) (q (q (q (q (w 0x15fc256850b122f 0x309610c81e4982b 0x1832636c2e11671 0xcdc16b850b0b9a) (w 0xb422e6c4ad0662 0xdc40ac449f893e 0x15aa1b8c5db0096 0x38ac40686310b1e)) (q (w 0xdc42e9856b85d6 0x12e2ed804b02b2 0x2f618980bd10b9 0xdc20accd6b0c31) (w 0xd62025c04b0a32 0x291c6fc437181ce 0x127e24f8d64948f 0xa5267dc37d08d1))) (q (q (w 0x38d462e4d118116 0x24b43014d3d8c02 0x351e23a8aaa925b 0x216c1698e1d1365) (w 0x24b42ea80f91a7a 0x7325a8c04b16a2 0x2fac3a54227844e 0x16043ca4d4b8eea)) (q (w 0x1e545b087609a9b 0x393c3ac4d578eea 0x35662f787830f66 0x1d1612983110e89) (w 0x35963d989230eb1 0x315c3c04d798bde 0x361e37787370eae 0x366e3d98c050edd)))) (q (q (q (w 0x12c6cec42d1c79 0x2ec67d4b5196a2 0x1e6c2cf8a1099f7 0x1b9438087230f46) (w 0x3a64508cded0be6 0x370c06088509b87 0x10b469a818d19f6 0x12c5a8810f09da)) (q (w 0x389c12a829490a3 0x13b4151885108be 0x12c5a8810f09e2 0x2146491874c88bf) (w 0x1f0a67dcaef0f36 0xa944494dc395e6 0x117c741855919f6 0x2d4408784cf0096))) (q (q (w 0x33ee1518a0888bf 0x386a6edc2a513e5 0x27ca440c88115de 0x12c22f847519f6) (w 0x167c43387289bc7 0x376c74180231b56 0x117c23a8b5119f6 0x2841d148678096)) (q (w 0x22042bf8605098e 0x3a0c6ed88670bbe 0x117c23a8cfb16a2 0x3a0c6af8de30096) (w 0x2d4422f847519f6 0x22c42e43a38096 0x219e602876288bf 0x296a22fc45f1071))))))) (q (q (q (q (q (w 0x162c5698c6b1096 0x2b32440c7b711d6 0x2b4c198841918d6 0x1e1c44085a105b2) (w 0x1bd438887430f6e 0x1ea457687db0f86 0x17cc5a544199422 0x6d470148819b26)) (q (w 0x17fc04c81ba9423 0x12b40a28a110fe2 0x1edc20f895d0a26 0x2e9c69084191102) (w 0x12c23c82ad1126 0x43c21183a3099e 0x248c3db41bb96a2 0xe8c26788810eba))) (q (q (w 0x6ee5a881bb021e 0x14842bf83411c05 0xab444944198a3e 0x399a5a5c55314b7) (w 0x220467dc7a915da 0x11d44308b4b1b27 0x43c267804b0376 0x224a0ddc3a316a2)) (q (w 0x133c44048938556 0x36fc1d18b51021e 0x6ee0dd83a316a2 0xeb41d583df0841) (w 0xf7e71f82d28747 0x2ec1528d111545 0x344623a8a0896a3 0x1bc4386873b1011)))) (q (q (q (w 0x34966928d5e9b57 0x1cb44188409114d 0x1fdc496862703da 0x13bc08784ef0c5a) (w 0x36da025c04b0376 0x8240ba410f8bde 0x21f612b887c8e5b 0x1d12453c06b05a5)) (q (w 0x10142a14ddb8546 0x1c742a14de38812 0x270c3d94df38a8e 0x3876475878a9beb) (w 0x287c406849d12cd 0x266c2628a1e893b 0xa8c5224e278a2e 0x17ac1cc81cc948b))) (q (q (w 0x1fc40ef849e9c57 0x131462e880d098e 0x16662cc8af2893f 0x1e1c3ef8b610ee5) (w 0x864406410f821e 0x12742ea80f9143e 0x38d62188966893b 0x38d22dec2330b79)) (q (w 0x1512713c04b1c4e 0x20c66f9808b1062 0x266a71fca950ee5 0x10e4682499b9cc2) (w 0x1524147807b00fa 0x3a246ac8d049c83 0x2cc46acc2950166 0x153c2a685350bbe))))) (q (q (q (w 0x28bc30183271c82 0x14424e8c5d1202 0x12b428b85d500a6 0x10142048a1f07b6) (w 0x174c02580f90956 0x200a24ece271c6a 0x266c50f4e2786ca 0x37343dc499b81f2)) (q (w 0xd3445c874e9b9b 0x309661282d49c9b 0x1e3a72fcdf50f7d 0x95c6124e6188aa) (w 0x8b443e4e67809e 0x21f26e7cdcf1d13 0x373c05885490452 0x22c2de85489b9f))) (q (w 0x390419345bd9b9e 0x3e46a18c25095a 0x12742de8053081e 0x38d428b85d50ba6) (w 0x5bd8096 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008533760000004),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(22,1049465171914481850),(24,15089778950057228369924),(25,15906611389),(26,33538124881958),(27,1121518367771648213),(31,13691617436),(35,14942214005766452543494),(36,6678523088336269287572),(37,136904634491092),(38,968374537346662553),(42,140202699612334),(43,1148520721666203814),(48,124259244089522),(49,193141617416390632146481496068),(50,70126183868684796863742088),(51,15168061589),(60,15705358491),(64,50583239368729),(67,1243022086335823893),(68,1243039678521868309),(69,113262516822174),(86,1252030385236410391),(87,1252047977422454807),(88,13825851550),(94,1121499123834855583),(103,71939646596776409353797790),(110,65289373781066162262687892),(115,128653061865505),(122,999919527894007967),(135,1144042960293527612),(143,120960574890137),(149,74962182506741866738270393),(153,7969822187946138304648),(163,124258908332213),(165,51683220758553),(168,10805821596),(169,10805821592),(172,1053968765165486142),(178,126457461932231),(182,10773132750418941878306),(193,6912598051),(196,10846928735012546469922),(197,10847144907794660253730),(207,128658297282743),(208,47832715681817),(218,129758010237125),(219,128657088217147),(220,8597029514596345782420),(221,1144051209986597076),(222,7010587002960048496790),(225,25692219587738157990412294),(226,9371630605862749831221),(235,8634040080386325200951),(236,14765490212),(237,7010609527555859275949),(241,7896044233144138448954),(246,1153061707037761695),(249,7382630445),(253,1450155),(264,1071985918763294931),(268,855786745484386458),(272,7248125993),(273,11953985612353488191557),(275,72241877839982844467003528),(285,1153061698178310169),(287,3020234790),(291,11879694508),(292,11879694504),(293,74960116246199239473037460),(304,102266125508775),(306,6107619398),(310,999917328869679127),(314,828762948898160788),(316,986405429537317021),(318,207996898847158495412001751044),(324,59929692438553),(326,71939609680754869964038323),(331,255044061059562002656841039876),(353,855786745685713044),(354,1148521271623344298),(355,631424382033583241328196108463),(357,71939794188730202729177243),(367,51131250548765),(372,70730351788228313427124396),(390,56630956449865),(391,122106156644342787438133278),(400,139650796044470),(401,1121514519010992287),(404,14462675234789779685392),(424,11953868503918762827842),(428,1053934678895460384),(430,51682885574723),(435,17115534581782650431992613629849550852),(438,12027664488512367419458),(439,12027736546106405347394),(440,1053934681982844988),(450,60480052453443),(456,9371630605863354032183),(465,8560262140983932141704),(473,463918595274252313),(485,1148538315932745878),(488,7382605893),(491,1712331),(495,846779546229661850),(504,1058470172212977850),(506,1486240109874995269),(507,7859159751647963676825),(510,1053968768722395188),(511,18278974245658726198206958438145196038),(518,9408915959963302158543),(524,8670960626971994136612),(525,5167980614),(528,14027440332),(529,14966989000),(530,14027423944),(543,8043757814362546061384),(545,47833655304200),(553,8117553797862075342996),(559,9187406390848056967318),(560,569483248557709473859642834972),(586,2231258198020096198393180876488708),(587,77682892808186039157612719),(589,761933),(590,9372067507812156735675),(591,8670987649670008258747),(595,9408915954462790156347),(602,50033483948100),(607,71637009259452786955165844),(625,56630956449871),(626,50033617788953),(627,69824827482185),(628,69826371051551),(636,1153061708111864023),(637,139652943790294),(639,139652943757487),(668,255041944849009797557095890948),(669,188185324230183448801647394820),(672,140203236450487),(688,91815059841049),(693,1058466323049701557),(696,72241988714127912580300959),(707,7181344845),(708,7181082669),(716,76773431130083795764338773),(724,69825901346863),(734,628948804149519845396028285086),(735,139654017630367),(742,60479381159984),(747,5030532812734094794273749453684884),(753,136902687924377),(758,1153058407294771353),(765,1801509127295025210),(769,140753327841467),(788,7822257255749788319766),(792,129757137559733),(793,12617359453),(794,810731499971633193),(795,876612),(796,1787965338231554052),(797,65289927183393321821347976),(798,1805979736741036036),(799,14794631044877875544068),(800,15089787958356128956422),(801,25692219556204164975558662),(803,3252489),(804,8634067138825112166610),(805,1121515618522726597),(806,128656282968136),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,1819523525804507194),(811,14351918195407746891782),(812,193134968324319696343904944134),(813,14610172612439680614406),(814,1751969531393949754),(815,1769983929903431738),(816,598021),(818,3219733),(819,3252501),(821,3350805),(822,3186967),(824,3252503),(825,126456320319590),(826,3350807),(827,3186971),(828,3219739),(832,3219749),(833,3252517),(835,15089670863666976956450),(836,3186983),(838,3252519),(840,3186987),(841,3219755),(845,215506963595273),(846,56628808704041),(848,3219781),(850,3187015),(852,3252551),(853,3318087),(855,3187019),(856,3219787),(857,3318091),(860,3219805),(863,999917878962176153),(864,72241988691608264571789471),(866,6107602964),(867,8486466154190028390454),(870,1121523314298650777),(871,1121523315104096440),(872,120960776315033),(873,71032620136623418419798216),(874,12684951717),(875,828761849185239188),(876,1121513417351692441),(877,22972025727563611546714118),(878,128657222787158),(879,11274723345),(889,631424683895990659775578054814),(891,71939794188743398815129781),(900,17181794485),(903,491537),(906,118210252177591),(908,1148540514956066990),(910,131405465313438),(912,574474002033287802400930152614),(914,70124745022643199228035208),(916,8560262144282467025032),(918,15906275493),(920,1153061708111470767),(922,981897980142665818),(924,1153061708111732943),(926,65289410679062857648423062),(927,6308986911),(928,9740205156482844770328),(930,842274297670394025),(962,1148547112294113455),(992,69826371108944),(1009,8080646798915438813337),(1010,7969961829224420925593),(1011,14462598659850004201478),(1012,1035937872303792198),(1013,255039224581488759049782689796),(1014,9187519002281500098761),(1015,9408897944465281007823),(1016,15906726044),(1017,13355434071),(1018,140204444598462),(1019,140204444598494),(1020,1351788),(1021,860289795624386711),(1022,12628761323979081256974991411682344964),(1023,837761893560393765),(1024,188186834870868059434057252868),(1025,1751936541212590084),(1026,7181492262),(1027,14499483139698522718212),(1028,1582216129875072045039775274549252),(1029,130307900022971),(1030,14832853164),(1031,60480052453449),(1032,129208120131762),(1033,128657625940125),(1034,51682885427225),(1035,56629010030633),(1036,6174711881),(1037,47832917008409),(1038,102266662019124),(1039,544759813722670512407171031194),(1040,15168348338),(1041,9999974485),(1042,1022401787875524693),(1043,2089303614319446410256819423412228),(1044,1613860),(1045,855786745283059866),(1046,17181548747),(1047,60480052191273),(1048,8560329705973794463902),(1049,140753260732597),(1050,1121518367436087446),(1051,5704851492),(1052,1121496924677259414),(1053,968391031363518614),(1054,1941572),(1055,8523413693780588830886),(1056,6912925775),(1057,1040449725718405270),(1058,434181),(1059,1474565),(1060,5),(1061,60480052387913),(1062,900818888769052724),(1063,1121523865061073065),(1064,837753099883454522),(1065,986406529182982294),(1066,968391031161823382),(1067,696325),(1068,1153058408234655928),(1069,1058466323385409690),(1070,1121500773102297238),(1071,104466155479194),(1072,1121515067961417897),(1073,8117540287063797637321),(1074,60480052191279),(1075,837761897050218554),(1076,200565026485530252135976976388),(1077,7382859823),(1078,8781695141208057897161),(1079,1153061707843354831),(1080,1153061707843297487),(1081,1148521271623344282),(1082,8781695141208057634985),(1083,1153051812507123899),(1084,8523669574),(1085,8523472958),(1086,120409275457706),(1087,3557007380),(1088,1035930181091450974),(1089,1677885448),(1090,1245189),(1091,999919527894007995),(1092,71939794188723605458084010),(1093,6308831264),(1094,61029204082720),(1095,434221),(1096,40134926172185),(1097,1121523864993964185),(1098,1153058409375244441),(1099,1153058408301502617),(1100,11207688247),(1101,9371765728147973849175),(1102,50583642497056),(1103,1071983720075411495),(1104,1058472920119468213),(1105,128654941085748),(1106,999917328870719643),(1107,846779546229620885),(1108,9372067505057135509588),(1109,14832795845),(1110,70126220762173494508462216),(1111,999920078253891738),(1112,14228742341),(1113,74961407666921880757280905),(1114,46733271146521),(1115,56631157776457),(1116,50583239565337),(1117,9150562459341116997781),(1118,5030612050569196387315621910053033),(1119,1153061699587637296),(1120,46734143561769),(1121,14315015698961427202052),(1122,828761849185206423),(1123,8781690634857973596329),(1124,6107603012),(1125,7181344841),(1126,128657222451259),(1127,2190693378812128837810127930261510),(1128,3959857188),(1129,11208081511),(1130,2576138392165030415662204221177860),(1131,1677901832),(1132,999917328870719511),(1133,32439284441120),(1134,34088820318233),(1135,6308888601),(1136,32439150026777),(1137,3691380767),(1138,5838921759),(1139,1677901844),(1140,1769950939722072068),(1141,7382859849),(1142,970578542513086570893582401542),(1143,47832447107097),(1144,3020202016),(1145,463918595274367001),(1146,16949421711509181412519286740480999428),(1147,29139004497942),(1148,88255385108873683681992741),(1149,12617162820),(1150,4026925081),(1151,1148554807667499177),(1152,120409141239978),(1153,828761849185206333),(1154,7248388169),(1155,7248355376),(1156,6715425574332261900342),(1157,60755311630180695435149465),(1158,102816485245076),(1159,7248453709),(1160,128658297209010),(1161,128654940790836),(1162,3959873558),(1163,1062970465654128672),(1164,8486466144293484150846),(1165,1053941275965218852),(1166,56629546901545),(1167,119858848063540),(1168,959382179283705925),(1169,6308831257),(1170,129757136535600),(1171,1153058409375244457),(1172,999917329072120009),(1173,876580),(1174,140753260732603),(1175,2576138397605713162324236069552132),(1176,990912328639176863),(1177,50033618231376),(1178,50583642497097),(1179,7382859817),(1180,8560081976655388672039),(1181,4161241113),(1182,10134208599),(1183,56630687998025),(1184,139650057068596),(1185,1071986469458731210),(1186,6308986905),(1187,3557105684),(1188,59379332751396),(1189,139653681676340),(1190,1148544913472209071),(1191,2751774728),(1192,118780356338376633556795396),(1193,7010591510958325874775),(1194,1153061706769293471),(1195,1148531167496429742),(1196,60480052191267),(1197,4026966057),(1198,6308986953),(1199,120953729032254),(1200,46732801245209),(1201,1121523864994128056),(1202,118210252169382),(1203,15168323771),(1204,129208120131771),(1205,837761897050505274),(1206,1153058408234393753),(1207,119860459299015),(1208,7248191529),(1209,972894631593680932),(1210,959370086871089316),(1211,140754602672239),(1212,103366241058964),(1213,7248535631),(1214,12818186272),(1215,17181409389),(1216,463901001410486308),(1217,7969952794534355320968),(1218,7181492294),(1219,124258908332215),(1220,1040453574143418569),(1221,6107619350),(1222,140753260740789),(1223,65289853400927223680278664),(1224,8633923006042501120154),(1225,1121517267924459668),(1226,8486340043503917547556),(1227,1613932),(1228,1121496924677275796),(1229,8634076146023964197051),(1230,900822186230194234),(1231,104466222637207),(1232,1351748),(1233,71636972365964641281089732),(1234,6174670873),(1235,6174613529),(1236,846776247694557292),(1237,2089303614319446441790812438183940),(1238,17181802557),(1239,999917878962200774),(1240,15168323765),(1241,8670992153819391426747),(1242,56630687899716),(1243,103366240927781),(1244,120960977551547),(1245,69826371108919),(1246,8486340043504723755060),(1247,7969952822025568977047),(1248,46734613487686),(1249,5704851526),(1250,71032767728592055201939643),(1251,1153061708111864030),(1252,15168323767),(1253,1148520721598955670),(1254,61028331667488),(1255,140203706269759),(1256,7248412713),(1257,15905456169),(1258,368676),(1259,8634076146023964197018),(1260,70730351788228314702274719),(1261,109963645902920),(1262,7822239234750920949822),(1263,128655344173108),(1264,981894675970039877),(1265,128657491050555),(1266,119858982117430),(1267,3959873574),(1268,1144036913717919918),(1269,112712626946228),(1270,51682885640271),(1271,5839118368),(1272,14832804012),(1273,1035946124144730280),(1274,15906717853),(1275,8523251547150365376681),(1276,1071985919098437741),(1277,105015844110507),(1278,8523538454),(1279,119860995547220),(1280,124259512541362),(1281,59929088270356),(1282,1148548761561784510),(1283,128657088274516),(1284,1121515067961442473),(1285,7248257069),(1286,104466155479210),(1287,144296839210555930887449652721319518715908),(1288,71335294376437438951850165),(1289,8633895965198249607255),(1290,1044962122310475847),(1291,60755311598650549368701076),(1292,128657088421972),(1293,1153058407294869673),(1294,9999712309),(1295,122060556427451),(1296,8670825501939333480623),(1297,3691388975),(1298,7449796687),(1299,2324537472709533310996),(1300,9445881488104787468361),(1301,1638407),(1302,7449534511),(1303,130307832791211),(1304,1058450378587521197),(1305,140753260478620),(1306,128657088569428),(1307,1004406083547447455),(1308,8154316667875466035357),(1309,104466222637210),(1310,1071985919434211494),(1311,1062978720179642575),(1312,9408902456311715422415),(1313,8670969634721742831774),(1314,9187518984687434784937),(1315,1053941830285353125),(1316,128656686538949),(1317,12080996517),(1318,58830785011785),(1319,74962182506741867878875302),(1320,981894676104298581),(1321,15168348341),(1322,8043600154838470156311),(1323,6936804533563573993620),(1324,2555846080552147868674356565639174),(1325,1121523864993865881),(1326,126458804224199),(1327,756688307530367000),(1328,171519927024729425192536324433333987704838),(1329,6308888607),(1330,140204444549336),(1331,2089303614319446428280013556072452),(1332,8560293671679284551816),(1333,9408902456310104449197),(1334,139652608213087),(1335,14631256191),(1336,3959857193),(1337,981902378591313972),(1338,7822239241351279116342),(1339,696397),(1340,17181671533),(1341,2251560415268433628930310223822854),(1342,139652607492155),(1343,17047437371),(1344,1153058409375260825),(1345,770065),(1346,1153058409308422345),(1347,4899520520),(1348,10219838514597906743300),(1349,1153058407294886041),(1350,1153058408100192409),(1351,1022421581367271574),(1352,7248355369),(1353,8560329705974331408550),(1354,4161241129),(1355,995415378645057725),(1356,12212086874558538317828),(1357,128656283091025),(1358,7382630441),(1359,4026867737),(1360,2679109),(1361,7932955736791659724953),(1362,51683154042953),(1363,8117535783464170193049),(1364,3959857172),(1365,1153058408301666473),(1366,8191327264458147291289),(1367,999917329071923353),(1368,972894631593680937),(1369,71939794188730202729169068),(1370,1153058409375523029),(1371,6107603017),(1372,14499559723433250127876),(1373,15906439365),(1374,1121526613907513541),(1375,140754200256725),(1376,990912328639266965),(1377,128657827389637),(1378,1703915539256622691261096568946694),(1379,46734411997225),(1380,901197),(1381,360328106927792153),(1382,193141617527008043445176549380),(1383,46733204037661),(1384,4027015199),(1385,3959857183),(1386,118478825963314075041660934),(1387,1153058409308299417),(1388,1071986469458731178),(1389,46734143463449),(1390,125238035656502422153554536019398729187332),(1391,14124629597067599032680484508027371524),(1392,115708966064830916015603443802976425132036),(1393,61026049794084),(1394,2751758353),(1395,8523364145387386757278),(1396,8523364151435908554902),(1397,8523364151435908800665),(1398,1144016572148334655),(1399,139650057699387),(1400,8634031088584394735722),(1401,9371756729746557222997),(1402,6863008542918494183482),(1403,77380439906764760778489880),(1404,2555858464789129534723152861593606),(1405,46734143701000),(1406,98966247473185),(1407,128658296324164),(1408,1144042960293060660),(1409,3691372576),(1410,5704810525),(1411,810740299286282292),(1412,1751929943874535447),(1413,207996897813956156608928153604),(1414,12876169661212082176004),(1415,118478235595455469220659206),(1416,34636696854536),(1417,7382851625),(1418,3557105671),(1419,8781690634857772146863),(1420,6308864032),(1421,990912328639266975),(1422,828761849185239191),(1423,60480320806985),(1424,6308831261),(1425,69822948220953),(1426,15168397495),(1427,6308986957),(1428,50583239565341),(1429,5704687645),(1430,1787975233433698325),(1431,972878685320454280),(1432,1121496924677275814),(1433,34088820318249),(1434,9482693929058885583050),(1435,9187550532427432255689),(1436,24482445145825900224364548),(1437,139652272644191),(1438,918837140468826260),(1439,60479381307469),(1440,120411020501140),(1441,8117535783464169840788),(1442,990910129817329860),(1443,6308470805),(1444,113812272791734),(1445,1121514518205505689),(1446,9777116656828877504516),(1447,131403854708903),(1448,75263565298804501731590297),(1449,7315496992),(1450,13624737989),(1451,60480052076579),(1452,4161142809),(1453,712711),(1454,69822209974304),(1455,901137),(1456,7181082665),(1457,1067457028019355804),(1458,1342130966160039973),(1459,13422329873),(1460,69521462848593783112138902),(1461,70125667436420724566597785),(1462,9187518980837935972488),(1463,7382851664),(1464,9408839380075791401135),(1465,1148544913002586302),(1466,1148538315932778694),(1467,14026506272),(1468,8634112172071532838970),(1469,1121496924677259413),(1470,14351918200355012345862),(1471,8744810636617776013466),(1472,14965989446),(1473,50033483751449),(1474,1153038615817199803),(1475,139653681234011),(1476,13691756725),(1477,815249400095998013),(1478,7859159753297432559769),(1479,1071985919098437788),(1480,14966595740),(1481,51683154108489),(1482,860289795624386715),(1483,990912328840634522),(1484,210470662272369615354122518532),(1485,1724175668055703945019708720332804),(1486,1148548761762848943),(1487,1153061708111863998),(1488,69825901027369),(1489,32989308706857),(1490,2751774756),(1491,1153058408301404313),(1492,1153058408234295449),(1493,17180565572),(1494,7315374125),(1495,65289927187889774153334920),(1496,4161085465),(1497,140744803655716),(1498,50582903824409),(1499,8523276326),(1500,1062978720179380399),(1501,71032509316528143911428249),(1502,129208120172722),(1503,72240918636317007984967830),(1504,7248207919),(1505,6375710757),(1506,103915862737067),(1507,60479314198591),(1508,1769961386357686276),(1509,8191322758109136625814),(1510,5704753181),(1511,5704761373),(1512,5704917069),(1513,633902376736029476273035395222),(1514,4161142813),(1515,14831755284),(1516,46733204037657),(1517,140203706007647),(1518,8744603467186022228116),(1519,14647174204573161676866),(1520,1486237360290619461),(1521,2089320948200522271119745751318532),(1522,1153021022355955860),(1523,990912328840544404),(1524,120410819035284),(1525,46732801155094),(1526,50033617985561),(1527,1121523315305283753),(1528,140754601893951),(1529,342297763620593673),(1530,8670825501388973662362),(1531,7932955736241568293017),(1532,4161241117),(1533,4161183773),(1534,8781695141206178521257),(1535,4161118245),(1536,4161183789),(1537,7382573104),(1538,7382573097),(1539,69825901289545),(1540,14315164335341316472836),(1541,12685050021),(1542,59928820023328),(1543,65289853400927223747420313),(1544,4026916903),(1545,32988905922595),(1546,59929692708945),(1547,126456656363687),(1548,1148548761762881719),(1549,12819243180),(1550,1148547112294277310),(1551,56630687899670),(1552,8117553784115428565140),(1553,24482555826290342481674244),(1554,8633932013241554550938),(1555,846777897163571237),(1556,9408807852129016660127),(1557,140754602934335),(1558,855784546460033047),(1559,8080646800015889784982),(1560,968391031027605652),(1561,47832447000596),(1562,3557056532),(1563,9408879922918737649830),(1564,51683154108448),(1565,918837140670292132),(1566,136901614280841),(1567,5839118358),(1568,7248601135),(1569,69825163092048),(1570,7315234848),(1571,69824827285529),(1572,9187325324955051458708),(1573,1148547113099509926),(1574,102266259726501),(1575,12685025454),(1576,64382716206256697879199880),(1577,1941701),(1578,7382851657),(1579,25692330236670256298983428),(1580,128657222492246),(1581,139652338770006),(1582,13691756731),(1583,1153061707843092655),(1584,51682885541955),(1585,117660227166294),(1586,5030567484123171598338974484332696),(1587,128657222639702),(1588,140753327792309),(1589,6308929565),(1590,200564724438542781519197421572),(1591,884741),(1592,927841590474686518),(1593,8781695141208057569449),(1594,14631256171),(1595,1121517267924459716),(1596,999920078253867167),(1597,571994797150566779226294698038),(1598,1121513418693992617),(1599,1121523315305259177),(1600,1148547112495464623),(1601,1121518367436087494),(1602,6912704559),(1603,8486331036855090610326),(1604,1153058407294886057),(1605,8117540287063797440665),(1606,128654940938292),(1607,8634112153373592944688),(1608,124258908299445),(1609,8781695141208056643639),(1610,628939434384104006163734184086),(1611,999920078253867159),(1612,9445854488502490955929),(1613,8670969634171383144620),(1614,1121526613773295805),(1615,7248076835),(1616,8523224525002509721750),(1617,140203773452446),(1618,9408879910273146044591),(1619,8781690628810659405990),(1620,855784546662473897),(1621,1148547112495603902),(1622,8560118008201522495624),(1623,200564724659903718100427653124),(1624,1040432131384615062),(1625,1040435979809628329),(1626,122060220711095),(1627,77077839584549566758051999),(1628,1541591888941272553707278082113540),(1629,954863182198333499),(1630,12064512921968861904900),(1631,113262516986039),(1632,8523364145387923792055),(1633,124804905746580),(1634,140202699579566),(1635,1148536115768516782),(1636,7010591510957521100953),(1637,9408663729243554046105),(1638,140200014823583),(1639,7010587004609718722710),(1640,8486362563696648429609),(1641,1148544913539522743),(1642,9408879931715770310831),(1643,1053964920902049951),(1644,74960411403112718263451814),(1645,9408879927317589729454),(1646,70125519893996081396629640),(1647,74962182506727572952645798),(1648,61030210969662),(1649,968391031027835033),(1650,69823657410009292986499225),(1651,6936804533563641110676),(1652,990910129817165977),(1653,9408897951063156121801),(1654,122060220711071),(1655,188187439628952796825101926404),(1656,1148547113099706558),(1657,8117526774614707372085),(1658,8634067138824910708890),(1659,104466155389082),(1660,7181492297),(1661,9371783759042782101630),(1662,999919527894007959),(1663,128654940602420),(1664,129757137699003),(1665,128657222451268),(1666,139653681938516),(1667,139654621659356),(1668,1144031961552445471),(1669,1053934678895403045),(1670,8634112172071532183646),(1671,8486340042403332538430),(1672,1121514518205628585),(1673,8634112172071532789812),(1674,1049460773733753045),(1675,990912328102305951),(1676,855785096552554671),(1677,1062978719843868847),(1678,120960977461407),(1679,118211325837463),(1680,17047568570),(1681,2170472869535836089660481866956804),(1682,1144042960696279208),(1683,574473699433001615455581446280),(1684,122060556427466),(1685,1148538865957069002),(1686,58830784749609),(1687,954862088324022309),(1688,6936791021115222990996),(1689,128655343255610),(1690,122610245099694),(1691,837768498012176421),(1692,46733808017433),(1693,1053959972629839958),(1694,1157554311548870843),(1695,139654621249656),(1696,117110606307492),(1697,990912327095533726),(1698,8707921659766834151599),(1699,1153058408234557609),(1700,8781690634857772146857),(1701,6715425574331791884310),(1702,128655075156022),(1703,824258248618221716),(1704,1153061707239121071),(1705,7896044216645155479575),(1706,824258248953856148),(1707,1053942380443795510),(1708,42207735474965363192783122661582880860),(1709,9371756720948719091797),(1710,9371900851531702845532),(1711,1144016572014461054),(1712,129207381754012),(1713,1053962723623739541),(1714,1053952274168889438),(1715,128657088282692),(1716,7896044233144138154004),(1717,128658296529007),(1718,999919527893991621),(1719,837768498012258362),(1720,8523251546600273993878),(1721,8486403093893734916150),(1722,1053963273782362325),(1723,116011228913830),(1724,1053952274169061470),(1725,855784546461073563),(1726,8486466146493447602262),(1727,972895731106496661),(1728,837769594772381754),(1729,128653062037528),(1730,131407344656581),(1731,69519876140310937142362152),(1732,631420150387336677060953809086),(1733,9408879933363896836265),(1734,7010587004609718722715),(1735,62266690297158011813347483),(1736,963862685005873184),(1737,76775275885572457317466206),(1738,139654621528252),(1739,6174728223),(1740,1035920280117542944),(1741,1053952275242664042),(1742,1053968771340492987),(1743,8634040080386325463095),(1744,8486186877131156021303),(1745,8486466144292410540126),(1746,5030532812734094830307495147503768),(1747,846777347407683748),(1748,8117540287063797244057),(1749,579387977797812130688010534940),(1750,1053944579467051135),(1751,7895670381594011983925),(1752,1040455773703495846),(1753,1035927976698961979),(1754,1035930180957569126),(1755,1053941280126353468),(1756,32643948950947293175087113),(1757,6715425551243255644201),(1758,6715425583129563029556),(1759,9371981919625544007806),(1760,6715371481656495358005),(1761,9371900851532776800382),(1762,990912329042010314),(1763,837761894231523381),(1764,8523702345),(1765,9408897946114615632059),(1766,7896161326734449999910),(1768,8486403096098664415304),(1769,71938096881095543866368166),(1770,1053958873118212180),(1771,116561655005265),(1772,139650191056955),(1773,1121499123834806441),(1774,67405768890801585246396594),(1775,614084758301793266685036757173),(1776,927846539149631646),(1777,1044962122311262411),(1778,140201558532283),(1779,999920078253867165),(1780,15168397493),(1781,25692219556204164505796614),(1782,116560715833428),(1783,990912328840544437),(1784,999920078253891780),(1785,8560329705973794521246),(1786,1053952271081709638),(1787,418881499220639797),(1788,11476992165),(1789,120409275457717),(1790,120409074081855),(1791,12961514575554903502204478479143059460),(1792,1148531167496462510),(1793,71335294317890093301924021),(1794,843783),(1795,71032472495102539003814066),(1796,27808430108406515471876102),(1797,6174646297),(1798,1058467972921311419),(1799,129757137698997),(1800,60480052404303),(1801,32644133386865031566721030),(1802,3984879555028526956550),(1803,507921),(1804,9740205156482844753944),(1805,837761896915877941),(1806,900819988415086646),(1807,382823562458898454),(1808,71333560148283137287602345),(1809,9740241199025571037208),(1810,842274297536159913),(1811,117571246046814918208962564),(1812,126458200129553),(1813,616564264678144460515865600166),(1814,753681),(1815,122060489269444),(1816,34088820318256),(1817,1058456975657246874),(1818,15168397499),(1819,98530627521421809893826589),(1820,128656283263048),(1821,120411020501188),(1822,128658297209019),(1823,1144006672785063996),(1825,7527113854720624263253),(1826,210472778814922674786655141894),(1827,1144024264971354197),(1828,128657559060693),(1829,1058466322579955899),(1830,7379382227210420658229),(1831,414377899861647385),(1832,819738699293483032),(1833,8634040096882086985748),(1834,9408911456362869244086),(1835,8634112172071532839006),(1836,128658297012326),(1837,60479515377712),(1838,117660227297366),(1839,1053958874459881542),(1840,963870382124220470),(1841,77077655112609079869554862),(1842,7969853728537095381128),(1843,1053946778959995034),(1844,8781708649257691111597),(1845,1035945569489346646),(1846,131407344877727),(1847,1053934679164272720),(1848,7822239241351279050811),(1849,311992929754932388073148907524),(1850,3772973882778427868728297452077060),(1851,481931892929724422),(1852,837761893828886586),(1853,8486502193434690511048),(1854,14124629604495239268392766157422116868),(1855,846777347407716521),(1856,9482621869813164056745),(1857,1121522763334852776),(1858,7896017203845363359797),(1859,963880277594783829),(1860,1076480720217006255),(1862,1144030867007455301),(1865,17115392661866711564779628822257516548),(1866,1148547112361484475),(1869,12629126412303707181064117611535663108),(1870,70730351788228314702373015),(1873,115707969204686260015836967469040833527812),(1874,7822230218754297937979),(1875,130307833028780),(1876,7896161326734449999931),(1877,999920078253867157),(1878,1053968770064564326),(1879,954855485616906293),(1880,756688305986691125),(1883,819747495118028853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2107574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c05082ad021d 0x1ec2f582d704d6 0x3e4231845d07be 0x16f420580b10a06) (w 0x145c2ea85d3093a 0x3092050c04b1c6a 0x16646b2410f864e 0x2d46bc8dc28b33)) (q (w 0x3a9c30185dd08d2 0x1274267880d1372 0x14cc2a785170ba6 0x38d407c85d50432) (w 0x18622dec04b0a9a 0x2d45798d050b32 0x20b468285dd08d2 0x20342de89b905ee))) (q (q (w 0x133c1758c5d05da 0x153c28b85d3093a 0x12c2a68e350a66 0x127408784ff07be) (w 0x38d407c85170baa 0x3562087c04b0142 0x240451786030bbe 0x14d4598880d05da)) (q (w 0x127427f84ad0a9e 0x175402585170a9a 0x127427f8d431c6a 0x25922ccc0a1021e) (w 0x43c2cc84ed1bc2 0x38d424e80a10a6a 0x34401140a18096 0x11d439484690bd6)))) (q (q (q (w 0x399a068c5d306ee 0x145c05080f70286 0x286025849d1c6a 0x2532087c5b70fed) (w 0x43c058449d862e 0x43e02580a1093a 0x1b322ccc2a91c55 0x18b462f45bd8556)) (q (w 0x180e05883170bbb 0x24063b281690ef1 0x12c08784f30c05 0x18b40f6410f8142) (w 0x27da087c0a1021e 0x7b60c882a30e42 0x21ba2d8c5b118e5 0x11ec555460389e6))) (q (q (w 0x259655d81b48e43 0x28be18f862113b1 0x2182555c47f174d 0x19ac35e4af388f6) (w 0x1f8c0da85ea9663 0xaac25f847f0556 0x11fc2148c8b013a 0x1f8e048844a897f)) (q (w 0x7760ee82450469 0x2d2418f808b0e49 0x2c438e82268117 0x45408c8448844f) (w 0xdfc1d1411582a2 0x1c760a7874c8233 0x3092392c62d157d 0x6446564ba780e2))))) (q (q (q (q (w 0x341618d8d7098e7 0x2ce26a1c5171649 0x16dc72a4d59829a 0x27664ec862a9af3) (w 0xb4a6e1c62d0bd1 0x93c59e82e703fa 0x373e26089b885cf 0x33f26f0c42912d1)) (q (w 0x34dc2914cfd9d3a 0x38ae728874c8a47 0x130421480910899 0x38ec39284891c83) (w 0x39562608a1e9ca3 0x35b47288ac31b9d 0x1de26e7c4291ca2 0x25c1734e51920e))) (q (q (w 0x373e6f08dce9d17 0x25946ba88bb17cd 0x1d9245dc4c10e4a 0x17423b2c78b1746) (w 0x7dc0ad49659b72 0x2594401803103a6 0x144c25e86b70d7a 0xe34330835d1642)) (q (w 0x28ac3b2895d083e 0xb5c6998d0316ce 0xd5455d83c50c1a 0x63c0c98be90682) (w 0x16e42a4809102ee 0x22ec2678433091a 0x392424484f306f6 0x74e02a87251b9e)))) (q (q (q (w 0x16e40c7837b0a91 0x74e26081d28d6f 0x1d962518b551c5d 0x27620e9c1d30852) (w 0x13040e948bb80a2 0xdec1638df283a7 0x74c28b80550e4a 0x38ba0e9c4f309ea)) (q (w 0x10a40e982c79ada 0x2d542778df083a7 0x74c27784290946 0x10a416341d38982) (w 0x74c2148e3c858f 0x27665c2860892cb 0x344c5b3c2d919e5 0x10a45bccddf16f2))) (q (q (w 0x259427781d30e4a 0x2d8e4fa8b6292cb 0x74c4b2807919e9 0x52456649658982) (w 0x144c24d859b170b 0x25745908b6f0ba2 0x1ec43eb841f0b02 0x35b671486ef0e16)) (q (w 0x2de26bac965143d 0x128c0e98d7516aa 0x2294392842912ca 0x25942518165094a) (w 0x1eca0b2c1d30852 0x5924b2c7c9101e 0x13046e541658982 0xe1c1af8ac496f3)))))) (q (q (q (q (q (w 0x2574568825f0212 0x2c420f82d9041e 0x1ec43e387810f46 0x2a42562c70b0e6e) (w 0x191c25e801b07a6 0xd84320865b0d7a 0xe1c1c682df15a6 0x1df4107841f12ba)) (q (w 0x22dc38380b10f3e 0x314562848d1c52 0x10a45608be90682 0x195a16fc4330982) (w 0x2d1c04486631082 0xb641078ad104be 0x1eb43bc879b0162 0x2b1416f87030e4e))) (q (q (w 0x2b045f48341018a 0x122421984c10852 0x390216fc4c11b8a 0x13d45bc82df16aa) (w 0x74c26784ef09e6 0x1b4a562c1650e4a 0x1c9416f8ac50912 0x13cc27784cf03a6)) (q (w 0xb7e0b28b7909ea 0x1b2c25e85ab167d 0xd7c0a486410d7a 0x25741c38b210a26) (w 0x1f1c058820f083e 0x1af638587370f62 0x18a365c29d0525 0xe1c28981f706c2)))) (q (q (q (w 0x107c28e84190936 0x1c1c058895d041e 0x1b4e71488b70dd6 0x353c2ea80491ba1) (w 0x10642bf815d0aea 0x371424486d30a3a 0xd045aa86bd1582 0x186c5bc82df1bbe)) (q (w 0x10a4219860f091a 0x13cc26781650aba 0x1c9427781d309ea 0x2fa2024c4c10846) (w 0x44408d84a916aa 0x12430286090fe2 0xb1c0b284290982 0x230c1b086568093))) (q (q (w 0x14b4564852b0426 0x44620f81f31806 0x59621483531345 0x1240b283c11371) (w 0x7bc47c41d389e6 0x84e2cb88050b96 0x1dd2163c8830e95 0xb7e3be87491866)) (q (w 0x1a4114829904be 0x95c08f887d00fa 0xb5c62e835317d2 0x13bc02486310c1a) (w 0x13cc05881d3062e 0x8c1d441d389ea 0x27ac30646bd8aae 0x2f9c56083c107ba))))) (q (q (q (q (w 0x1d1a369c4f30852 0x8d40e7817711de 0x81c0ff861f12b6 0x183430282d7040a) (w 0x340c28e857f1a9a 0xada441c2b319fe 0x220c18d82931b1a 0xfc27780710e4a)) (q (w 0x1dc077839d073e 0xd4c6b18cf50892 0x10a408f86d30682 0x14320e9c1d30092) (w 0x2f721e4c3cf0792 0xfc1e7ce0f1712 0x25c1a98cf501de 0x1240e982511bde))) (q (q (w 0x130427a84f30162 0x594105859283a7 0x59626086050c12 0x592105c3f317c1) (w 0x59602481d30c36 0xf3a0e9c5c50671 0xfce707859300ee 0x76a369c1651ca9)) (q (w 0x5946f841db862e 0x23be20289d69107 0x1dba441c4c11105 0x64469985f70c6a) (w 0x15246c48d7905ee 0xe741c784530682 0x1243698d631682 0x13042518a491b0a)))) (q (q (q (w 0x1e4441842902ca 0x59421484c1094a 0x13041f984a488a7 0x114c1a98d630852) (w 0x596024888302ca 0xb7a229c06d1021 0x77216fcd6916ce 0xbd430f80b1031a)) (q (w 0x159c30686050236 0xb7c03685d90ada 0x29741eb807d0d7a 0x9e43f88e0e85bf) (w 0x2b041dd845305be 0x38ec5f4847d16f2 0x12439284290982 0x13d427984ef02ca))) (q (q (w 0xb7e18d8cce84f3 0x2f7213cc2791be1 0x130413c44538066 0x1d840d0874684f3) (w 0x15b612e8d7d02d2 0x2d041c7839d0a85 0x10a428b881100da 0x15b46e3439d8092)) (q (w 0xb5c6058065137a 0xacc28e857f0c1a 0x18d647e874c8adb 0x1b4e044858b1511) (w 0x32c58881250579 0x195c3238b65003e 0x1684461864f0d22 0x1b4a441c1f70b16))))))) (q (q (q (q (q (q (w 0x7dc442825f11fa 0xa2614487488da7 0x2a0c28e85210da6 0x183407e823705ae) (w 0x15cc2b3803f046a 0x363c0c684a903ba 0xd4c1a084290866 0x2c9418d8255099e)) (q (w 0x2c42da84c1023e 0x9e40b284f309ea 0x170c31a41dd8092 0x220c3a345238a46) (w 0x1474290828902d2 0x1d1a31ac8851506 0x18d4144816911c2 0x14b4291851d0a42))) (q (q (w 0x183416b8db51c0a 0x28c03884a90ace 0xadc66c829302ee 0x15741c0842903ba) (w 0x1e1410784cf0682 0xe7402484c1023e 0x1c940b282790b6a 0x13d4058831b04aa)) (q (w 0x2d020eecb2509e6 0xa241cf825f00fa 0x18340da82d70ada 0x13041a0851d0afe) (w 0x130408f839d03ba 0x133c13c80490e4a 0x2c42da878509de 0x7760b284f309ea)))) (q (q (q (w 0x11bc1cf8b9d0ad9 0x290c4088b410b6a 0x47c68a807700d6 0x13042528c791d2a) (w 0xd040b287250852 0x1de0ee804904f2 0x47c0a98c210fe1 0x1242608e0f1712)) (q (w 0x59427a811f812e 0x1dc024827906a6 0x130463c811e83bb 0xd4c03b81dd0852) (w 0x1260b2804904f2 0x14e203bc6df0e35 0x11f45b5411f82c6 0x77618c862a82cb))) (q (q (w 0x314213cc8ef0955 0x234c0e442898042 0x17fc07c8a3a873b 0x1dea1cfc3170c4a) (w 0x15b621c852384be 0x1ee231ac25f1919 0x1ec05184571d0e 0x2132369c56d00fa)) (q (w 0x148e291863504be 0x4240448b310979 0x10d422b8d028c6b 0x1f403d80a30c6a) (w 0x369406286d30a46 0x1d446eb88de8a47 0x115c46587ac8c6b 0xa840518d650c6a))))) (q (q (q (q (w 0x95c29187450532 0x1ef2291ccdf02ea 0x18d63dc87ab149a 0xf7c16b85230aa9) (w 0x33dc12b81fb0452 0xf141f484a106f6 0xe7c0da8d01007a 0x13cc267848d0862)) (q (w 0xc5c211804909de 0x232c480892a83f7 0x15221cfcaf11b9a 0x13bc43e837b0452) (w 0x7ee0fd831709e6 0xfa640684991055 0x10c41f481fb1c79 0x82c28e41fb862e))) (q (q (w 0x1abc0ea85810abe 0x162463588c30d22 0x14ac31a8c131092 0x38a468989650a5a) (w 0xb5c62e8ead078a 0xfa415c848d0c12 0x7ec2ca861b0b72 0x13bc2678049062e)) (q (w 0xdec2a541fb841e 0x10d4726420b8baa 0x147416c8ea904be 0x329459781e31ca2) (w 0x120c11b81bf0382 0x8040f341c18ab6 0x27d45c881c1046a 0x63c2dc84cf0afe)))) (q (q (q (w 0x9146e941c18ab6 0xf0425480ef05ea 0x7040c7860d13d6 0x1242ad818f0416) (w 0x13bc21885b903f6 0x45c40941c189e6 0x2cbc1cf411782a2 0x5dc0c982b1022e)) (q (w 0x9c241837b0a92 0x1adc27a85b90092 0x181208bc4ef09e6 0x187c0f3c60916c6) (w 0x45e0fd81170382 0x1de45158e090a3d 0x2a6c6eb858112ba 0x12b46b38a830a1a))) (q (q (w 0x395c02484cf022e 0x45e27784cf03f6 0x28c22b87071bd5 0x15b412e807d00f6) (w 0x1d7c722892a8383 0x15b40e081010dfa 0x133c07c83df05ae 0x706024843109de)) (q (w 0x3e41ef82d71b6d 0x375428783c90382 0x95c2678a830aa2 0x70608b80491ace) (w 0x24aa0fdc4550f71 0x1c1c3be820b8c86 0x10e422a8101046b 0x91422a87c8848b)))))) (q (q (q (q (q (w 0x15241ad81fb0a1e 0x359c0e0887d0452 0x13bc54183170b72 0x9f20e0c049099e) (w 0x126c495816318c2 0x1ee43df877b0c6e 0x7ee1c086e90e0a 0x1dd449580ab15c1)) (q (w 0x2d6c22b8c6104be 0x33641ef82d71b22 0x105c2ec80f90a6a 0x83c27784cf0a16) (w 0x3425d83170862 0x27443af4245886a 0xf7c16b825f191a 0x10d412b824501f2))) (q (q (w 0x12426784ef03f6 0x8d2122c6370aa2 0x1154681423588aa 0x8a42a4835b046a) (w 0xc5c2dc824510fa 0x133c27781fb0976 0x10d429042358092 0x2ff2122c169128e)) (q (w 0x9143b7827d8aa2 0x1f243c1845506b6 0x45c0e081fb046a 0x133c2778a830b72) (w 0x356428641c18092 0x7ec2c48ad30a1e 0x1c143df877b0f3a 0x1ffa0fdc20f0dd2)))) (q (q (q (w 0x397211ac92b0bee 0x63c2a4835b08aa 0x1f9a0c7c2350aa2 0x230c4038ad31c4e) (w 0x11540b1816b14ee 0x1f243d2891b1656 0x83c0c786f10e1a 0x2a0c2dc81fb13be)) (q (w 0x45c02484ef099e 0x58c1ff418f8382 0x25c449586370b2e 0x1c143dc87bd0b02) (w 0x2d6c59586428383 0x8d6495863703f7 0x105c46186a506d9 0x39ac4c28b6f18d6))) (q (q (w 0x31bc1a482350f8e 0x160431b85890b0e 0x39ca122ca830382 0x183c12287bf0de2) (w 0x2002122c2b91506 0xe146358241193e 0x1df4647852d1592 0x1b841fe8c8d0f02)) (q (w 0x9143bd87830dfa 0xe7e10782b19506 0x1c1c3cf8deb1551 0x704495863703f6) (w 0x2cac50741c19506 0x1f243eb87a51236 0x7043df86f10e1a 0x83c1cf89df1506))))) (q (q (q (q (w 0x7ee0db879c8383 0x124267848d0381 0x13bc0c781170702 0x63e18b8dfa822f) (w 0x241c25e82411619 0x121cfc95d1642 0x1617c827f193e 0x143c6824d1ae1)) (q (w 0xf0638286e90146 0x141e0831b0f19 0xe7c1a886a308ae 0x160431b83c918c2) (w 0x1ee43ce87050dd2 0x133c2778a83091a 0x1b6c3b140058092 0x161c3cd834904fa))) (q (q (w 0xe7e49588cb0c6e 0xe7a1e0c24d1a09 0x2d6c2dc8c6b0bee 0x144a1f4c45506b6) (w 0x107c1af8907170a 0x133c54183e887fb 0x397408b818f000a 0x1608b818f09de)) (q (w 0x20dc1af8bff1b55 0x5c45c58ba2886b 0x10d43d9827d0ede 0x29dc24c83f3007a) (w 0x152c2ea808f00f6 0x367c055827f02ee 0xf04218879505f2 0x115422b835b0146)))) (q (q (q (w 0x1efc3e487a518d6 0x13bc10784cf000a 0x45c0c785b90092 0x209c12087fc800b) (w 0x201449b85cb193e 0x21041b485810b2e 0x115422b8c6b0b0e 0x35b468688490c6a)) (q (w 0x904343418f9506 0x24dc2e58c9f0d46 0x18dc2cb88050446 0x1efc3de85811256) (w 0xf062188e3c8447 0xf021f9c8411a45 0xfcc3c443c1800a 0xeaa1f9c5f70f46))) (q (q (w 0xa742ab84870046 0x93418d829305be 0xd041a483c107e6 0x83c0c78a830c6e) (w 0x28c22a835b10ae 0x45c12c822308ae 0x1402484ef099e 0x5860b0851e8757)) (q (w 0x2ac74985390b1a 0x8c1d143c186d2 0x32a414e8557090e 0x1e54126831b0526) (w 0x31ac4208a770782 0xd6c05183ab0fae 0x215c22a845716b6 0x83c279818f0446)))))))) (q (q (q (q (q (q (q (w 0x13bc541811704b2 0x45e02484cf000a 0x172c1b682411979 0x2b242c08349082e) (w 0x33e4635898516de 0x1ee43e48e6b1a06 0x2a0c08b87c70dd6 0x13bc0028049099e)) (q (w 0xdbc630843a800b 0x196c33286a9010e 0x20545ad84550fce 0x118208bc4570156) (w 0x12e44f78d9903ea 0x53c05382430346 0x1d5c3b68c6b128a 0xb7c14e8177100a))) (q (q (w 0x93418d82930532 0xeae22b80a3041e 0x329224cc54f0d6d 0x7ea291c29f049a) (w 0x14d60248005021e 0x1d322b6c8cb13b5 0x1bcc3c488150bc6 0x160470d879f099e)) (q (w 0x3adc3ba461b8eee 0x15b42fb861a8c6b 0x16f42fb81e28c37 0x186c29184cf0ada) (w 0x13cc27a810f0a6a 0x14024804b09de 0xcc417b85dc83c7 0x20322eec24305b2)))) (q (q (q (w 0x18b4302860705e2 0x17743c189070afe 0x1ecc24c876f0486 0x43c3d2804b09e6) (w 0x1d6224cc4ef0092 0x17743b78bd90bc6 0x284a2eec7a50f06 0x12642ee85230b7a)) (q (w 0x13bc26781e30f92 0x124002810f0096 0x3abc3bd40058a6a 0x3a143be41e38f3a) (w 0x148e22a879e8933 0x1242778b810f71 0x1e3465d827e8a6b 0x16d46258b1702ee))) (q (q (w 0xd6c29a45dd8a2e 0x143c2879d0bba 0x34dc5d245358092 0x279c31a45dd8ec6) (w 0x5dc2ec82510bba 0x312c58b8d8b0862 0x1e14267845506b6 0x186e00285170b6a)) (q (w 0x238c332c2db1671 0x90c54a857f0ba2 0xe5424c87691422 0xd6c4e187ad0aa2) (w 0x9fc0bb8c4b0a8a 0x1c1c375851705f2 0x35dc648439589de 0x270c3d685510932))))) (q (q (q (q (w 0x64c51e854506b6 0x1e7c63583950f1e 0x133c5cf84970c36 0x13bc2da8785041e) (w 0x39820c9c0050a2e 0x131c22a8523072a 0x312c5c7835b01fa 0x64c18d822f0456)) (q (w 0x16d43c2820f099e 0x14d4002851709de 0xe5644c8c4a8327 0x1ba43c68cbb052d) (w 0x2b4c08f42978e56 0x1cac374877b11a2 0x1e745928296823f 0x83c27787b90f0a))) (q (q (w 0x14ba291c049099e 0x1ca229ac45b185a 0x155c14e84870046 0x47c3d58ca91a32) (w 0x17541bf853506c6 0x1e7414b831b0a46 0x13cc26787b90f7a 0x13bc0248193041e)) (q (w 0x298208fc0050f0a 0x1e2422a845706d6 0x148e38087a30f3e 0x300456f85a10a55) (w 0x32e229ac2f915a6 0x147c28e8bff0792 0x186c24b895e8c37 0x14d43be88330a56)))) (q (q (q (w 0x1a7413f8c6b030a 0x1f1c375870705f2 0x2a0c29184551cc2 0x83c002855d0f0a) (w 0x123430784cf09de 0x304c47a8ade8a6b 0x5416c8c011666 0x105c1fc85c88d0f)) (q (w 0x29dc2bf83fd022e 0x1e0441984970dee 0xbe413f80ab0d0e 0x542da820f0f26) (w 0x133c635845710ae 0x22d456986588d47 0x1ade22b877505b2 0xdac1b48a671bd2))) (q (q (w 0x2a0c29188570d46 0x83c002855d0f0a 0x123430784cf09de 0x15fc30d46a3802a) (w 0x1df441984970dee 0x1a7413f81851b5e 0x1bac3c78c6b05f2 0x148c2da86a30f8e)) (q (w 0x142ae87851506 0x183c26784ef041e 0x47c5928535091a 0x2b4c1b346a38326) (w 0xfe454e436791a2 0x6f432c876d082e 0x1e045ec8ad30eae 0x28c00a827b041e)))))) (q (q (q (q (q (w 0x6f458346d388ae 0xcdc3a485c70b8a 0x52417e80a70a26 0xb6c19c41bd8146) (w 0x53c25c8ab9159a 0x19663f38659128a 0x83c32c8ad30379 0x1b4c1b58c6b04f6)) (q (w 0xc6c541885708ae 0x1a1c4f341bd802a 0x1e4c3c082f90156 0xda453386b68da7) (w 0x5436986b786d6 0x74415e46d388ae 0x1fc4306857905ae 0x1ec07284a101de))) (q (q (w 0x1e4c6d182f9011e 0x2eec3b044a1899e 0xcdc16b874b0486 0x52417e8ad1014e) (w 0xdac1b48a670cb2 0x1b4c41984970942 0x215c22b80a318d6 0x1e1454185230b6a)) (q (w 0x13bc10780050aba 0x54246860f099e 0xcec2c688008943 0x2b246d78cef0c36) (w 0x1a744f381850a52 0x1bac3c78c6b05f2 0x14d400a84a10f8e 0x15743c28a830a46)))) (q (q (q (w 0x133c277820f000a 0x1df2250c48d0c1e 0x22c41eb85671c06 0x1c43a984a917d6) (w 0x5dc14c80a30166 0x12422a87c70a5e 0x17542e984ef099e 0x90c36d81a28a6b)) (q (w 0x1e8c3b1836914ee 0x24c090461b802a 0x380c3f885ff01de 0x8c693842306ae) (w 0x6f414e848702a6 0x155c0bb8c6b0c36 0x28c14982df0532 0x2a0c27984f508ae))) (q (q (w 0x1cc424b8535099e 0x174c2ea84a10636 0x64c08f86a30f0a 0x3be002804909de) (w 0x8c4918d270f59 0x155c14e84870ea6 0xd9c3be8ca91a32 0x1f1c375879f18d6)) (q (w 0x13cc29a801501de 0x133c3c28a83041e 0x128439884970636 0x47c35185d30baa) (w 0x1402484ef0326 0x1ee414b879c81df 0x21041e08456823f 0x15341bd419388aa))))) (q (q (q (q (w 0x13bc11788311896 0x12c28b84f509e6 0x153c2d841bd8092 0x18b45cf43678a2e) (w 0x3bc024804b037a 0x3862002c055000a 0x2b643df40558486 0x6da077c57f0b02)) (q (w 0x6f622a835b1896 0x62c49b85f70b55 0x9fc34686c9193e 0x137426c865b008e) (w 0x1e743c680ef037a 0x83c307872b0e0a 0x16e424e85270092 0xc6c115822f05ee))) (q (q (w 0x379a077c005129a 0x15dc0decb8f0bfa 0xe7c3d243c18a2e 0x105c1fc8e6e873f) (w 0x10d43d9811704fa 0x9fc34385f714ee 0x2d6c293820f073e 0xd6c22b80ab18d6)) (q (w 0x2a0c1ad8c4b08aa 0x45e2dc885708aa 0xd6c62583e90f29 0x127408b871f08aa) (w 0x253418d822f05ee 0x275208bc0ef000a 0x9f653b88071786 0x2b3440382db0661)))) (q (q (q (w 0x554468439f9c2e 0x12e421c8add010e 0x5563288669005e 0xb6c19881eb0579) (w 0x385c13e87e683d7 0x137442b8b5b179e 0x2f3c1cf43e989b2 0xfa2243ca77086b)) (q (w 0xf0224bc2f7041e 0x125c08b43c18862 0x3be002894d01de 0x63c11183810489) (w 0xdac5f1411788a2 0x123408b418f86d2 0x3bc0248785041e 0x47c2538b9c822f))) (q (q (w 0x1ef43ce8451041e 0x45c0778049000a 0x58c1ff851c822f 0x88c495858116c2) (w 0x1efc2cb87050e56 0x76c40642458f7a 0x1e1412243ff943e 0x125e107804901de)) (q (w 0x5d2250c3d719b9 0x35140e482a70b22 0x128431582250116 0x5dc1bf87ab0042) (w 0x279c4ee801b0886 0x32ec34e81a114ce 0x16d45ce878d1d52 0x11440278053048a))))))) (q (q (q (q (q (q (w 0x196c32387bd0dd2 0x1cac107870509ba 0x14016811709b2 0x12407784970f3a) (w 0x45e1c28a668117 0x13642c48b2b1011 0x110e3eb878109ba 0xc5c24bc0050c55)) (q (w 0x1f5c2c38442894f 0x2f0c0b644438e6e 0x34b44ac892b1792 0x1dd2277cb5f10ae) (w 0x1f9c34284ef1792 0x2d6c42b8b5f008e 0x2d6c221884109ba 0x2f243f3444390ae))) (q (q (w 0x1cec3c184dd09df 0xc5c74484a689e7 0x13d658f8494894f 0xffe12782eb07fd) (w 0x1f9c2fb8bc90eed 0x215c10781c109ba 0x2d7c526884116b6 0xfca29ac4510b2e)) (q (w 0xda442b84570756 0xeae2cb8b5f130a 0x327c49b82130311 0x1a14347892b0b02) (w 0x9641d584dd008e 0x165c4028b5f0a6a 0x39644208b5b041e 0x12407784a7091a)))) (q (q (q (w 0x13cc0e043ab8116 0x21045ad8857041e 0x9345df41c188a2 0x28c3ca8b9d0636) (w 0x14c22b8c6b0326 0x2d6c42b820f009e 0xbe424341938e76 0x67c42b879507e7)) (q (w 0x7040c984dd0fce 0x1cec3d28a77127e 0x123472c88410756 0x129c5ad820f000a) (w 0x64e07780490116 0x2b3c1f4868708a9 0x1e0417c89e711ca 0x70639b87a30f26))) (q (q (w 0x2a0c22a86b70a45 0x1dd21d5cb5b08a2 0x1f9c32a84ef07e6 0x13745ad8857008e) (w 0x236c39143f389b2 0xfcc02d871b0e3e 0xeae42b81c10756 0xfce42b84350fcd)) (q (w 0x8dc01082a70399 0x2a742e787b10eda 0xfcc20b835f07f2 0x5dc05583e908aa) (w 0x6844f382810eae 0x1e8c3c98a7705f2 0x19221acb5b0e6e 0x1b6c3b082a70042))))) (q (q (q (q (w 0x1d2c209841902ba 0x365c0538513095a 0x104c45e40658292 0x8842e883410ec2) (w 0x2b34403858d0a3a 0x35cc53b80650fce 0xd6c1b4836b14ce 0x115c22a8c6b0a46)) (q (w 0x15745ad8857005a 0x22c00285b5173a 0x83c024845101de 0xfa2032c48d0c1e) (w 0xbdc1f940a785f2 0x11c32a8a770c56 0x2d6c03284dd09b2 0x183c2ae83ab086a))) (q (q (w 0xb40c985b5173a 0x3bc04584a7000a 0x3382032c48d041e 0x1c8c2e8851505f2) (w 0x16c02e8b5f0e3e 0x16d45ce806500be 0x19625380050326 0x1cdc3eb82350f01)) (q (w 0x230c0fc8a0a8117 0x266a077c857179a 0x14c3dc8193885a 0x124002878500ca) (w 0x1f2473b877c83f3 0x1943c2872f0e0e 0x7e600283ff03f2 0x14c00287850325)))) (q (q (q (w 0x23343cf419383f2 0x1e6a0fcc19300ca 0x15b472f42219196 0xf2c1ad837703f6) (w 0x14c002804919fa 0xeae0fc842d0326 0x10b4029807913ad 0x1e60fc80050756)) (q (w 0x7e63ce89c30f35 0xf021d5c9c30ef1 0x16d44a686230456 0xdfa1e0c00500f2) (w 0x6f468d43ff80a6 0x16d431586230456 0x129e2b38b34837b 0xf5c25088b30749))) (q (q (w 0x5741ce43a59162 0xe3441b8529002e 0x1eb420f89c3069a 0x188c2538d45074a) (w 0x1da46408225037a 0xbe413f83ff102e 0x1e7c5ce878f0f8e 0x1241e0802d0f72)) (q (w 0x64c03c80650b6a 0x1062032c431000a 0xacc0ae816f101a 0xe4c1cc81cd0392) (w 0xf2c233837d08ee 0x205c3b382810146 0x12401687bd0f1a 0x20347074393885a)))))) (q (q (q (q (q (w 0x7340e482b302de 0x1d32159c4770732 0x28c05a801711ae 0x1d8c1598467075e) (w 0xd6c1be852f02fe 0x1e243d1842d005a 0x20340b782768733 0x122c35e86290c02)) (q (w 0x1c403480b5094a 0xe641e584650146 0x35141eb83bb1162 0x1240de85d5094e) (w 0x8bc1128623085a 0x2e741e08065140a 0x14c0c980790b6a 0x2ec43ab4399800a))) (q (q (w 0xdf415984770eda 0xa0405183cb08ce 0x2f5a1ffc42d0f26 0x1b5c707841980fa) (w 0x11dc75882b50ebe 0xf2c233837d0566 0x10b434e82810146 0x13be05a83ca8567)) (q (w 0x1241be8e7b0916 0x5c46b874a89e7 0x119c1d780a3016a 0x383c710880c875f) (w 0x23743b087751712 0xebc23b874b1762 0xb41ff842d0566 0xeec45884f3000a)))) (q (q (q (w 0x17542538d4507ae 0x188c2168049037a 0x8bc11283930456 0xf040328a0505ee) (w 0x64c03c85b5173a 0x1961cc800500a6 0x19402585b90fed 0x3872032c0050092)) (q (w 0x144cd40799a9a 0x1431585b70327 0x8966468b06837b 0x340a115c0f713ad) (w 0xd344e1849506be 0x6f2117cb5f0cc2 0x239456641bd8862 0x18dc5fd89070696))) (q (q (w 0x1eac3bd83eb0b02 0x1ee405887bf0f1a 0xace374872b0e0a 0x1c9c3bc8bcf0415) (w 0x359c515834d0f66 0xacc07c84a5095a 0x140de82f70632 0x82e218804900ca)) (q (w 0x1f41538c330ea1 0x24ac0ae890d04e2 0x93c3dc87bf0f1a 0x30cc3a742b385d6) (w 0x394c46587ad0f16 0xacc54887668733 0xebe3df87ab0b02 0xe66153807d0731))))) (q (q (q (q (w 0x13140b78c3b05ce 0x10c450f82e901f2 0xba60248005075e 0x65425588ef0a91) (w 0xba6174843101f2 0x9c21e0cbf30719 0xb4c523890d0732 0x93c032855b01f2)) (q (w 0xba402483af05d6 0x82e002820b00ca 0x82c174c5b70161 0x82e0de831900ca) (w 0x34bc13f8177186d 0x2f5420e853a8733 0x1d9c1218a9513a2 0x2ffc1cc82590566))) (q (q (w 0x1efc3c685811256 0xae4374872b0162 0x174c1d288868567 0x154405880cf06ea) (w 0xe6603280050092 0xa0437f8e090ee9 0x10e403e807b0146 0x287c12b80f9095a)) (q (w 0xebe49586370862 0xb845638a2d1b55 0x1dbc3c18bcf11ca 0xebc3e48db70f2a) (w 0x1dc17b8e0107d6 0x12403282f70566 0x6f418c820b0732 0x23c15a43ff800a)))) (q (q (q (w 0x24ac0ae890d04e2 0x147a279c2eb049e 0x14d62c6852397fe 0x2f3c54a8a770a76) (w 0x13cc378873b0ede 0x19417b82b30572 0xc6410583990092 0xffe1ff8259037a)) (q (w 0x37fc29d82390661 0xb840bd8b388473 0x36dc3b78e6f04fe 0x23945ad83af1656) (w 0x34ec42b8b5f044a 0x12403282f70566 0xc6410583991aae 0x8961ff8005037a))) (q (q (w 0x319406a80d7074d 0x104c1a0890d04e2 0x24ac5b7863702ba 0x8e206ac2eb049e) (w 0x2b245e789370b1a 0x354378870d0ede 0x2d7c70083eb06ea 0x89412c82f70572)) (q (w 0x12403282f70566 0x6f418c820b0732 0xc6403282e907fe 0x3dc61240d5837a) (w 0xc5412985b70162 0x1403280d51832 0x6f62cd8b6e81ab 0xd7c53b823d07e5))))))))) (q (q (q (q (q (q (q (q (w 0x1e946fa87b31c62 0x28ac70b856d0f92 0x1de41a68cfe8417 0x22ea105c1fb0416) (w 0x14315831f0862 0x8843d2422580ca 0x48c10582f90443 0x1e60fd80790162)) (q (w 0x16242e582151671 0x1c1a105c58116de 0x85600a801108b2 0x82c3d282f90f29) (w 0x308c2e5420b842a 0x85411cc58116de 0x57411b89388567 0x246c718827f0042))) (q (q (w 0xacc3d2879503ae 0x211c595820b1802 0x82c60082b285d3 0x1544174420b9656) (w 0x82c3d282d91b6e 0x1e4058812313be 0x211c0fd82250b2a 0x1240028d7900ca)) (q (w 0x167451287e680f3 0x385c5e78239100e 0x2ffc2c08c6f0b0e 0x85472e820b9256) (w 0x2c431582f70246 0x89603280051af2 0x5b45f081570abd 0x196c32086830d6a)))) (q (q (q (w 0x24dc20b81ef047a 0x2dbc5af82150b96 0x16542c0892b0c6e 0x1e412c848d044a) (w 0x146bc80b10246 0x17dc3c4422580ca 0x28b451283f28473 0x5ec33242b385f2)) (q (w 0x1bc43b78e6f152a 0x32b2174c2f90e1a 0xba40108551054e 0x5dc159822f0f66) (w 0x29dc13f81d7179e 0x1f243d2879505f2 0x48c112870d0e76 0x19403c81fb0162))) (q (q (w 0x12406a80051af2 0x1ab41b7845480f3 0xd245ff803109ba 0x29dc5e7820b1196) (w 0x1e7c3d28d331256 0x385c3ce86e50e02 0x300473e8e308063 0x246c5e7816315a6)) (q (w 0x17dc378870d0f06 0x325a0fdce1707d6 0x180c6588e810862 0x2b8c24a801c844b) (w 0x195c138815d0352 0x230c0a4829d0c8e 0xb5c16d87590c9e 0x2ec45e78a77066e))))) (q (q (q (q (w 0x1dbc3788243152a 0x93411282150bee 0x385c01881b703f6 0xfac2db862b05ee) (w 0x1e406a80050a4e 0x2cac3bb401d8092 0x172c20b8cb3159a 0x16042c38b6f12d6)) (q (w 0x1b9438087230f4a 0x64466540318f3a 0x29c45ec876f0eb2 0x5345e6835883f7) (w 0x39bc49b858d1672 0x7ec3c18cb30ede 0x48c17d85f70de2 0x85418e862b0b2a))) (q (q (w 0x8be05b86ca844b 0x9343b78bb10eb2 0x17dc0fd87831966 0x165401881b7044a) (w 0x2c4091831d0c56 0x3540028065003a 0x144a00ec04900f2 0xc626e8457024e)) (q (w 0xe7a03cc24d045d 0x165c43240d597aa 0x6de3de878d048a 0x7ee2dd81dd0161) (w 0x2ffc02082351bfd 0xae449585870416 0x22a105ce17179e 0x110c158408b8b2e)))) (q (q (q (w 0x160446585cb047a 0x6dc024848d0116 0x2b32045c049003a 0x215c2e585c917a2) (w 0x140fd41b796be 0x37f4105422580ca 0x88c11283eb10ae 0x7410a804904b2)) (q (w 0x1cbc73b408b8116 0x82e02487b90e0e 0x84c1b686ab0d09 0x160449588cb0692) (w 0xfac10589851a06 0x1ee43c787c703f6 0x12403280050116 0x136414b408b803a))) (q (q (w 0x1e342cb8117008a 0x1cac38287bd0f3a 0x2f2410941fb8dd2 0x1f9c34085811256) (w 0x201442b88e5030e 0x8e42cb8b5f1082 0x39740fd82150ce6 0x22e00e80490116)) (q (w 0x239439d870d14b1 0x82e180827e83f7 0x12340fd8213830e 0x7ee15c87d70c1e) (w 0x28b45e781550565 0xbe408b81a104fe 0x239442081fb0f4a 0x1cec3e487950fae)))))) (q (q (q (q (q (w 0x22c3df86f10e1a 0x3052045c01d0092 0x7f40f241558a0a 0x5244e6803083cb) (w 0x255c31541fb87e6 0x55464f88028447 0x2b446cb803101de 0x67a018ca7710ae)) (q (w 0x21a200ec08b003a 0x17f4165408b97aa 0xef42188d2b0956 0x77431586230162) (w 0x127a0aac00500ca 0x24b450f8d3d1366 0x140aa85b31bca 0x17f40ef857882ab))) (q (q (w 0xef42188d2b1936 0x5560aa801c83bb 0x7762d981dd0c45 0xcfc1d283430f55) (w 0x19f407581ea844b 0x2b320f5c63d1002 0x10dc19f85cd06ca 0x29dc15981eb0692)) (q (w 0x1e8c3c98db3179e 0x29620f5c8570e6e 0x2652117c2f90602 0x29c22a42359a6e) (w 0x9fc08b81870a52 0x29e4208857045e 0x20443f882110ded 0x2cbc0f182670132)))) (q (q (q (w 0xe5c1cd855101b6 0x5dc2a5854506f6 0x1e343ce8ea913ce 0x4d43fd85170092) (w 0x8442554239863e 0x89441342459a2e 0x61408f853909b2 0x279c14089dd030e)) (q (w 0x8e4016837f0f7a 0x1ba4395879d0f1a 0xec409182f70092 0x55418f8b95048a) (w 0x1400e849700ca 0x5ec3228740823f 0x1d8c56683e904fa 0x270c2a884d90152))) (q (q (w 0xd6c1bd845508b2 0x385c10a8bcf10ae 0x896091839514ee 0x396a11cc5090b9d) (w 0x11541f48a23145a 0x279c0bb854b06b6 0x145c6498517044a 0x2ec433780ac844b)) (q (w 0x154426c8761090e 0xd6c1bd845508b2 0x29d2133c6e30dfe 0x2cbc68e8de9095a) (w 0x15440d881b30906 0x1dd20d8c1350092 0x145c6e081b39bd2 0x6c400e81550f12))))) (q (q (q (q (w 0xc7c28b82f71896 0x99c00e806502aa 0xc7c11287890246 0x55424b82f700ca) (w 0x6ca0d8c11f003a 0x48c5e78acd1c62 0x136438f86e30dfe 0x6c42a1835b08aa)) (q (w 0xbdc112878914ee 0x125c0328155063e 0x6c600e8517023e 0x1d8c00b817f034d) (w 0x2b343cd83a50942 0x1e8c420893f14ee 0x6046f481c08367 0x48c42b848d03d6))) (q (q (w 0x24c2112c065063e 0x99e2e98cc30832 0x6cc13f80a70449 0xbdc2ae8bcf1c2e) (w 0xb412283b10246 0x1fec1338857042a 0x14032831f172a 0x183c0248155003a)) (q (w 0x5f40d341b3891a 0x1d8400b83f30486 0x29dc3c583a50942 0x1e4c3c48841127e) (w 0x12410a81b30e3e 0x2e54122812305ee 0xb400e8065063e 0x6c41bf8155000a)))) (q (q (q (w 0x45a08fc497023e 0x1e343de852b06d6 0x1ba439587050f3a 0x45e02485ad0b2a) (w 0x21041c2822f1355 0x5f647287230f46 0x6dc1db858d1531 0x10d40e041a790ae)) (q (w 0x6040d381ea8363 0x29c53b81b1008a 0xbe44f38e17179e 0x11642b817d11ca) (w 0xce42c6814d100d 0x3d2053c243126e 0x1243b083a50862 0x1f9c32b80ef014e))) (q (q (w 0x48c38f8857042a 0x3a4a053c00514ee 0xe144208857179e 0xbec620858d14ee) (w 0x1e2c295835b014e 0x31c4420880f0246 0x11438f87930f12 0x16542ae860f091a)) (q (w 0x55408b8215005a 0x1408f85ad00ca 0x255c6784045803a 0x140328222814f) (w 0x2c942e9857081df 0x45e00280650162 0x333208fc0650161 0x5f62ca852d02ee))))))) (q (q (q (q (q (q (w 0x74022811701dd 0x2cac5668e30808b 0x1dea077ca7715a6 0x1bda08bc79d11a2) (w 0x22c10885d10afe 0x90c0bd89b105b6 0x154424c87691746 0x5dc2a5854506f6)) (q (w 0x16b428b82f713ce 0x1e7c38386eb19e2 0x14a45828110834f 0x3d2088c9c3069a) (w 0xe943be8de90ba6 0xdfc08887ad1b5e 0x1bac17c89e71232 0x48c3dc87070e5e))) (q (q (w 0x69c3e3802d0f3e 0x194058878f0092 0x114002801d02aa 0xc740be862a81eb) (w 0x3d405387c70162 0x11400e800500ca 0x3d616c82bc808b 0x145c73489fb0af9)) (q (w 0x140aa83bd0c56 0x44600e80450b66 0xa3c010848301b9 0x71c0e7807d028a) (w 0xa8412f8333046e 0x3a9416c8e3102ba 0xbdc3bd81e3022e 0x313413b40dd8f3a)))) (q (q (q (w 0x12ac2bc860100d6 0x2c942e984a70fde 0x18ac5a4862304aa 0x39d208bc5b3077a) (w 0x1e020bec8570e46 0x3be42b873701de 0x55c33c80eb0579 0x385c11e8adf0fce)) (q (w 0x23445698e311802 0x14b20d3cb2b05b2 0x7ec1f983490062 0xc653b8c410a3a) (w 0x10dc6cb83491d25 0x29042e987ef095a 0x2f3c018857f0b1a 0x16cc31582f707d6))) (q (q (w 0x69c38d8a7710ae 0x45c0778857091a 0xfac2d9862b05ee 0x12340be800500ca) (w 0x19408b855d0c1e 0x1f1a018c215000a 0xc43cf877d1b5e 0x124088802d01ba)) (q (w 0x45c2d9862b1692 0x19400e8155008a 0x70c21b401d800a 0x742168192805b) (w 0x1162168e0c8063 0x3763d28c550f35 0xddc06e85f71cbd 0x12467e83cb06b6))))) (q (q (q (q (w 0x16ec2ca8031085a 0x19400e8a05000a 0x4ec13c83ca8063 0x2c4018842d027e) (w 0xc6002801d00ca 0x236c20d8bf30715 0x1e346eb87ab0ef6 0xfec32840dd8f3a)) (q (w 0x1714075850d0cfa 0x2b3c71882bd047a 0x385c1d58a2b05b2 0x19f41e8863e81df) (w 0x2b3c15e80eb086e 0x211c0f483ab05b2 0x3740fc80ef1c2e 0x74403685d70336))) (q (q (w 0x2e3c50089b10916 0x131c1ad837703d2 0xf2c23384ad101a 0xbdc09f81351262) (w 0x33c42d68517014e 0x2c40918049091a 0x740188045085a 0x1ef2053c00500ca)) (q (w 0x29c1be40dd8a56 0x44629587a281df 0x4442958db31a1d 0x4d605c8bca8223) (w 0x4440aac42d0d81 0x2c41ad80ef026a 0x16540328045085a 0xc4002801d140a)))) (q (q (q (w 0x24546a540ef814e 0x2e40aa86291ce2 0x2c407788530146 0x745028065008a) (w 0x3be01880050092 0x12406e852b0fd1 0x3bc06183cb06b6 0x29c50285950162)) (q (w 0x361a0bec065003a 0xadc0bb819b0a62 0x9540aa82930532 0x3740be8381026a) (w 0x3bc06183cb06b6 0x19421680b10092 0x16540028031014e 0x1f9a077c01d140a))) (q (q (w 0x1684705823701aa 0x3741c98751145a 0x1c143ce878d0f7a 0x12b417b81230e56) (w 0x124442835b1262 0x29c1e5837d026a 0x4fc18e8031008a 0x10b403280b101de)) (q (w 0x22a06ac01d000a 0x1b0c275850d0b8a 0x168c7168e050c82 0x221468781110b42) (w 0x37441289b081bb 0x48c17b835b03d2 0x4ec246860f08a2 0xf2c1be8135095a)))))) (q (q (q (q (q (w 0x66406a8045027e 0x29c0188931101a 0x10b405880ef063a 0xc60028065003a) (w 0x1e32022c37909dd 0xa046a540a78502 0x203426282e7014e 0x1140388069143e)) (q (w 0x2dcc17b80491af2 0xc41bc83cb0146 0xde4663801d000a 0x116018801d00ca) (w 0x29e0228d9d0039 0x29c206831f1409 0x74002805100ca 0x116022819f0062))) (q (q (w 0xe2c20d819b17e5 0x375c3d581e30a2a 0x29c07a83aa814f 0x7a42bc81d103f2) (w 0xbdc08b835b06e6 0x394256880d0bfa 0x1fbc60e81dd16ea 0x16cc1de873910b6)) (q (w 0x10b40328049008a 0x76018801d000a 0x47a018ccb71851 0x12c002862d10de) (w 0x28ba022c049003a 0x16b4437810f00ca 0xc74024804b0fee 0x743168627008a)))) (q (q (q (w 0x249a002c431000a 0x16e4311401d8a9e 0x12618a8626808b 0x1dba032c5b51739) (w 0x16b41be40a792e2 0x143d040d58b66 0x3962ea8d4881bb 0x11c26c836508a9)) (q (w 0x62c345868f11d2 0x3d6321843a81df 0x2bb2088c07d0191 0x113208bc2f71bf6) (w 0x10a43ae83e50222 0x28417584c10c1a 0x27c104803e8223 0x47e12782731876))) (q (q (w 0x47c1548bb10ee5 0x284260860d0222 0x4463ae814f05d6 0x45c08881a10f51) (w 0x4463cc875d0152 0x2d045f48abd0c19 0xb640e287c30982 0x192a08bc7870f52)) (q (w 0x45c5a08be913d6 0x1ea416c81c50f86 0x1ea416c8a1d0f0e 0x2e0c3e141178f0e) (w 0x33ea09ac7870eba 0x4d43ea41558142 0x5f615482ad026b 0x5f415482ad02a9))))) (q (q (q (q (w 0x2fbc02541558546 0x8444d8417d82aa 0x145c60285950dee 0x64e3b987b70376) (w 0x3a340c988c90fa9 0x29b445b41938f86 0x303c07141998f9a 0x38e04f82ab08fe)) (q (w 0x140a0cfc3e70999 0x1e0a0d3c4fd000a 0x10ec3e141b19256 0x153c0698cac8367) (w 0x34e5f781911942 0x6de28b854f03d9 0x179a0e0c08f0dad 0xcc63441c38a9e))) (q (q (w 0x7161cd80268067 0x327c0f7819d1971 0xdb20cec51f0b96 0x12cc0a541c78676) (w 0x38fc2f1875c8297 0x20fa0eec2d911ba 0x162c60441e38322 0x7b621587e283d7)) (q (w 0x29a420781af194d 0x1a405f8b410a02 0x20d20f7c8431312 0x112c03481fb96d2) (w 0x13241aa4211884e 0x89603484490447 0x7ec117c471084e 0x1c8455a854f0422)))) (q (q (q (w 0x7ea122c471084e 0x2b020fdc471084e 0x7ea133cb410982 0x154c2a7822f845e) (w 0x11c42a9821084f3 0x1ea213cc2790a9e 0x1f4213eca6f14fa 0x38ea14bc5ef0be2)) (q (w 0x2d423442b1836a 0x11c411782108567 0x1e6448a87a88423 0x1d2c5918788845f) (w 0x220411742cb8eea 0x14c3008327133e 0x50403485010892 0x18b42388427099e))) (q (q (w 0x29bc11742e98146 0x28c31680730432 0x18041ef8320863b 0x2fc03980b1063a) (w 0x1c4316803f006e 0x8441a982e91252 0x132c0348992817f 0x17ac1518245017e)) (q (w 0x2d0205fc27908e2 0x2fe23880bf00d2 0x317470383df064d 0x2bb40ee42e984ae) (w 0x77644087870f52 0x13c40358ac305d2 0x11c42138b4104ce 0x133c10883530c5a)))))))) (q (q (q (q (q (w 0x133c0ee821085d3 0x317451d41dd906a 0xc8c1a981dd063b 0x20d41748501027a) (w 0x84441d83730c5a 0x17ac1518245017e 0x2fe13c8471109e 0x133c28c8e331b25)) (q (w 0x35fc41a85d912de 0x27c4035806900da 0x31dc2258e3b0992 0x9143168427017e) (w 0x17ac151884f14b6 0x5d205fc47104f2 0x11a20eec355007a 0x1762108c427044a))) (q (q (w 0x13c12381c90a7e 0xf401b806d0a02 0x774108837906aa 0x31dc4c98b5504ce) (w 0x7bc012884f084e 0x18b423885eb017e 0xde13c8a5b048a 0x17641aa806d0895)) (q (w 0x34820e4c471084e 0x20d41bc8501146e 0xd5422580691afe 0x18040e485d50a2e) (w 0x7bc01b84c90982 0x18b413c85eb017e 0xde2388427048a 0x9fa05fc4d50f21)))) (q (q (q (w 0xc143c841c99bb2 0x7be52a87c483bb 0x1e64108c5f30f11 0x2bb46ec8d80844b) (w 0xba6746843684f3 0x1f0a18fc5f30f41 0x17c43aa432193fe 0x27a458e885c867f)) (q (w 0xd0e126829f09fe 0x1e421acc5f10f31 0x136c2688799000a 0x1ccc002874286cb) (w 0x1e641c887cc870b 0xe4e5a785468723 0x2eba1cac0c11961 0x11c415580e3013a))) (q (q (w 0xe662f887b6872f 0xe6e23181411be5 0xe7e1d184030759 0x264a1d2c8270a5d) (w 0xce21d3c44b07c6 0xebe4718b0318da 0xede01c81df171d 0x68a1e5c3b50925)) (q (w 0x5fc1f4c24302d2 0xfee016843887e7 0x1d321ffc5810f65 0x29a41d144038bf2) (w 0xddc2a68989081b 0x107c499441988e2 0xaac0478272886b 0x3122221c24f05d6))))) (w 0x2f9222cc039023a 0x28cc01f8b7f00d6 0x18241f3824f08b2 0x22cc2eb0c0e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089179),(13,145138219417609),(14,1153058409308135593),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(22,27808430067874117751799814),(24,77077839584549566758142111),(25,1153043014937452725),(26,33538124881958),(27,136903627808937),(31,13691617436),(34,1153061707843354799),(35,14942214005766452543494),(36,1153061707239088311),(37,136904634491092),(38,968374537346662553),(42,1188989886796169240),(43,1148520721666203814),(48,124259244089522),(49,193141617416390632146481496068),(50,1148547112495407279),(51,15168061589),(59,12080971793),(60,855784546662342809),(64,50583239368729),(67,1243022086335823893),(68,1243039678521868309),(69,24483035459659454606262276),(80,1144051209248342203),(83,1053934679030054965),(86,1252030385236410391),(87,1252047977422454807),(88,13825851550),(94,1121499123834855583),(95,981884782848499766),(103,71939646596776409353797790),(104,616564265785075222772851482792),(105,616563961819428197459740139673),(106,1148549312391217351),(110,140200215527482),(113,9187437914944326279304),(114,8781690619463602692265),(115,128653061865505),(119,16949421629795769386300731642326597636),(122,25691629188331263892783110),(135,136903896236219),(136,628948803669737849247849496663),(138,972894631594565790),(139,76775977010468245006909566),(140,70126184012817579608973448),(143,71636714043979869497786549),(149,74962182506741866738270393),(153,7969822187946138304648),(154,9371927890723532374142),(163,124258908332213),(165,51683153649689),(168,10805821596),(169,10805821592),(170,9372067502312316543102),(172,1053968765165486142),(176,7248125987),(178,70125556755956282309288089),(182,10773132750418941878306),(190,76775977010484739828949118),(193,6912598051),(196,10846928735012546469922),(197,10847144907794660253730),(199,255044061059602535053017612292),(201,5152348604802382688910350700839038),(204,9371927891819419721801),(206,272379452444052563292355428356),(207,1067474622353146012),(208,47832715681817),(211,122609909481630),(216,128654940471332),(217,1144030862040924180),(218,129758010237125),(219,9187537021625664159913),(220,8597029514596345782420),(221,1144051209986597076),(222,7181303887),(224,828761849185239193),(225,1153058409308160169),(226,128106460676233),(227,12027664488512367419461),(228,1144014364870107174),(233,61028331651104),(235,8634040080386325200951),(236,14765490212),(237,9408686257138100986029),(238,981884782848458815),(241,8523413693780588945577),(242,128654538793125),(243,1153050162232770740),(245,1747456580682645508),(246,118761551593625),(247,8043744286523381202967),(249,7382630445),(252,954873084648144954),(253,9187514494833447731350),(261,3691372582),(264,102266796236854),(265,6912663599),(266,1753095),(268,855786745484386458),(272,1053952276450418746),(273,121510330695877),(274,139650460467254),(275,72241877939066984071413896),(277,70730351788228314702241951),(279,1144016572148334614),(282,8486340043504723755066),(284,60479515263009),(285,1153061698178310169),(287,3020234790),(290,1153058408234655913),(291,11879694508),(292,11879694504),(293,74960116246199239473037460),(304,102266125508775),(306,6107619398),(307,986407079945846986),(310,999917328869679127),(314,828762948898160788),(316,139650460467263),(318,17047437498),(324,64382716246792943017574548),(326,71939609680754869964038323),(331,15705260159),(344,1062977619862683861),(345,972895731106496665),(353,855786745685713044),(354,1148521271623344298),(355,819738698689183752),(357,6863008549518382719030),(367,9408663734191960432790),(371,7527113854721228750996),(372,9371900862525074014293),(390,56630956449865),(391,122106156644342787438133278),(398,112162938249370),(399,119859250716762),(400,139652608196692),(401,1121514519010992287),(404,14462675234789779685392),(415,119856969015320),(417,628948803817455919776461660328),(424,11953868503918762827842),(428,139650191286326),(430,51682885574723),(434,100061934182454),(435,1121525515335098537),(438,12027664488512367419458),(439,12027736546106405347394),(440,1053934681982844988),(450,8456454161),(456,9371909859830469214302),(457,72241878051680066446213288),(458,1040449723704975529),(459,9187446939737377677448),(460,139651399245896),(461,70126220951346671708127383),(462,70124191552760944001925223),(463,8818588621107461931144),(465,8560262140983932141704),(466,2089303614319594033757801093922820),(467,75263602232841540619313300),(469,900818887225425972),(471,200562911049822367874201731076),(473,463918595274252313),(475,1071985919098577069),(480,24181320626191946492477473),(484,6308864069),(485,6693457640906531112244671846826010),(487,8117486226273935401108),(488,7382605893),(491,1712331),(495,846779546229661850),(500,3557105702),(504,1058470172212977850),(505,56628540252201),(506,1486240109874995269),(507,7859159751647963676825),(509,3394583748519789723654),(510,17946484705023646660994497871546990596),(511,128656283115592),(513,102264782675992),(518,8560293671678881874056),(524,9187518998433075110024),(525,5167980614),(528,14027440332),(529,14966989000),(530,14027423944),(538,50033618231369),(543,8043757814362546061384),(545,136901748498585),(553,8744752085973725454484),(556,140754199994549),(559,9187406390848056967318),(560,569483248557709473859642834972),(586,2231258198020096198393180876488708),(589,761933),(590,1148544913472184495),(602,50033483948100),(607,1121516718034165913),(625,56630956449871),(626,50033617788953),(627,69824827482185),(628,69826371051551),(634,2231329999146837660256439613046788),(636,1153061708111864023),(637,139652943790294),(639,139652943757487),(657,7248265261),(666,507949),(668,255041944849009797557095890948),(669,188185324230183448801647394820),(672,140203236450487),(688,91815059841049),(693,1058466323049701557),(716,616564264678144458866598158502),(724,69825901346863),(728,8671014676765800259753),(734,1121523314298626201),(735,139654017630367),(750,837768498012176422),(753,136902687924377),(758,1153058407294771353),(765,1801509127295025210),(792,129757137559733),(793,12617359453),(794,819754099502702646),(795,876612),(796,1787965338231554052),(797,65289927183393321821347976),(799,14794631044877875544068),(800,15089787958356128956422),(801,25692219556204164975558662),(803,3252489),(804,8634067138825112166610),(806,128656282968136),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,1819523525804507194),(811,14351918195407746891782),(813,14610172612439680614406),(814,1751969531393949754),(815,1769983929903431738),(819,3252501),(821,3350805),(822,3186967),(824,3252503),(826,3350807),(827,3186971),(828,3219739),(836,3186983),(838,3252519),(840,3186987),(841,3219755),(845,215506963595273),(846,56628808704041),(848,3219781),(850,3187015),(852,3252551),(855,3187019),(856,3219787),(857,3318091),(860,3219805),(862,614087780394927324580592025752),(863,999917878962176153),(866,6107602964),(867,8486466154190028390454),(870,1121523314298650777),(871,1121523315104096440),(872,120960776315033),(874,12684951717),(875,828761849185239188),(876,1121513417351692441),(878,128657222787158),(900,17181794485),(903,491537),(906,118210252177591),(908,1148540514956066990),(910,102264782405665),(912,1153058408100339881),(918,15906275493),(920,1153061708111470767),(922,981897980142665818),(924,1153061708111732943),(926,65289410679062857648423062),(927,6308986911),(946,8191345281055881576648),(992,69826371108944),(1009,972894631594852505),(1010,7969961829224420925593),(1011,14462598659850004201478),(1013,255039224581488759049782689796),(1014,9187519002281500098761),(1016,15906726044),(1017,13355434071),(1018,140204444598462),(1019,140204444598494),(1020,1351788),(1023,837761893560393765),(1024,188186834870868059434057252868),(1025,1751936541212590084),(1027,14499483139698522718212),(1028,1582216129875072045039775274549252),(1029,130307900022971),(1030,14832853164),(1031,60480052453449),(1032,129208120131762),(1034,51682885427225),(1035,56629010030633),(1036,6174711881),(1037,47832917008409),(1038,102266662019124),(1039,544759813722670512407171031194),(1040,15168348338),(1041,9999974485),(1044,1613860),(1046,17181548747),(1047,60480052191273),(1048,8560329705973794463902),(1049,140753260732597),(1051,5704851492),(1052,1121496924677259414),(1053,968391031363518614),(1054,1941572),(1055,8523413693780588830886),(1056,6912925775),(1057,1040449725718405270),(1058,434181),(1059,1474565),(1060,5),(1061,60480052387913),(1063,1121523865061073065),(1064,837753099883454522),(1066,968391031161823382),(1067,696325),(1068,1153058408234655928),(1069,1058466323385409690),(1071,104466155479194),(1072,1121515067961417897),(1073,8117540287063797637321),(1075,837761897050218554),(1077,7382859823),(1078,8781695141208057897161),(1079,1153061707843354831),(1080,1153061707843297487),(1081,1148521271623344282),(1082,8781695141208057634985),(1083,1153051812507123899),(1084,8523669574),(1085,8523472958),(1087,3557007380),(1090,1245189),(1092,71939794188723605458084010),(1093,6308831264),(1094,61029204082720),(1095,434221),(1096,40134926172185),(1097,1121523864993964185),(1098,1153058409375244441),(1099,1153058408301502617),(1101,9371765728147973849175),(1102,50583642497056),(1103,1071983720075411495),(1104,1058472920119468213),(1105,128654941085748),(1106,999917328870719643),(1107,846779546229620885),(1108,9372067505057135509588),(1109,14832795845),(1110,70126220762173494508462216),(1111,999920078253891738),(1115,56631157776457),(1116,50583239565337),(1119,1153061699587637296),(1120,46734143561769),(1121,14315015698961427202052),(1122,828761849185206423),(1123,8781690634857973596329),(1124,6107603012),(1125,7181344841),(1127,2190693378812128837810127930261510),(1128,3959857188),(1130,2576138392165030415662204221177860),(1131,1677901832),(1132,999917328870719511),(1133,32439284441120),(1134,34088820318233),(1136,32439150026777),(1137,3691380767),(1138,5838921759),(1139,1677901844),(1140,1769950939722072068),(1141,7382859849),(1142,970578542513086570893582401542),(1144,3020202016),(1145,463918595274367001),(1147,29139004497942),(1149,12617162820),(1150,4026925081),(1151,1148554807667499177),(1153,828761849185206333),(1154,7248388169),(1155,7248355376),(1156,6715425574332261900342),(1157,60755311630180695435149465),(1158,102816485245076),(1159,7248453709),(1160,128658297209010),(1161,128654940790836),(1162,3959873558),(1163,1062970465654128672),(1166,56629546901545),(1167,119858848063540),(1168,959382179283705925),(1169,6308831257),(1170,129757136535600),(1171,1153058409375244457),(1172,999917329072120009),(1173,876580),(1175,2576138397605713162324236069552132),(1176,990912328639176863),(1177,50033618231376),(1178,50583642497097),(1179,7382859817),(1181,4161241113),(1182,10134208599),(1183,56630687998025),(1184,139650057068596),(1185,1071986469458731210),(1186,6308986905),(1187,3557105684),(1188,59379332751396),(1189,139653681676340),(1190,1148544913472209071),(1191,2751774728),(1192,118780356338376633556795396),(1193,7010591510958325874775),(1194,1153061706769293471),(1195,1148531167496429742),(1196,60480052191267),(1197,4026966057),(1198,6308986953),(1199,120953729032254),(1200,46732801245209),(1201,1121523864994128056),(1203,15168323771),(1204,129208120131771),(1205,837761897050505274),(1206,1153058408234393753),(1207,119860459299015),(1208,7248191529),(1209,972894631593680932),(1210,959370086871089316),(1211,140754602672239),(1212,103366241058964),(1213,7248535631),(1214,12818186272),(1215,17181409389),(1216,463901001410486308),(1217,7969952794534355320968),(1219,124258908332215),(1220,1040453574143418569),(1221,6107619350),(1222,140753260740789),(1223,65289853400927223680278664),(1224,8633923006042501120154),(1225,1121517267924459668),(1227,1613932),(1228,1121496924677275796),(1230,900822186230194234),(1232,1351748),(1234,6174670873),(1235,6174613529),(1236,846776247694557292),(1238,17181802557),(1239,999917878962200774),(1240,15168323765),(1242,56630687899716),(1243,103366240927781),(1244,120960977551547),(1245,69826371108919),(1247,7969952822025568977047),(1248,46734613487686),(1249,5704851526),(1250,71032767728592055201939643),(1251,1153061708111864030),(1252,15168323767),(1253,1148520721598955670),(1255,140203706269759),(1256,7248412713),(1257,15905456169),(1258,368676),(1260,1153042465181704379),(1264,981894675970039877),(1265,128657491050555),(1266,119858982117430),(1267,3959873574),(1269,112712626946228),(1270,51682885640271),(1271,5839118368),(1272,14832804012),(1273,1035946124144730280),(1274,15906717853),(1275,8523251547150365376681),(1276,1071985919098437741),(1277,105015844110507),(1278,8523538454),(1279,119860995547220),(1280,124259512541362),(1281,59929088270356),(1283,128657088274516),(1284,1121515067961442473),(1286,104466155479210),(1289,8633895965198249607255),(1290,1044962122310475847),(1291,60755311598650549368701076),(1292,128657088421972),(1293,1153058407294869673),(1295,122060556427451),(1296,8670825501939333480623),(1298,7449796687),(1299,2324537472709533310996),(1300,9445881488104787468361),(1302,7449534511),(1304,1058450378587521197),(1305,140753260478620),(1306,128657088569428),(1307,1004406083547447455),(1308,8154316667875466035357),(1310,1071985919434211494),(1311,1062978720179642575),(1314,9187518984687434784937),(1317,12080996517),(1319,74962182506741867878875302),(1320,981894676104298581),(1321,15168348341),(1323,6936804533563573993620),(1325,1121523864993865881),(1327,756688307530367000),(1329,6308888607),(1330,140204444549336),(1333,9408902456310104449197),(1334,139652608213087),(1335,14631256191),(1336,3959857193),(1337,981902378591313972),(1338,7822239241351279116342),(1339,696397),(1340,17181671533),(1341,2251560415268433628930310223822854),(1343,17047437371),(1344,1153058409375260825),(1345,770065),(1346,1153058409308422345),(1347,4899520520),(1349,1153058407294886041),(1350,1153058408100192409),(1351,1022421581367271574),(1352,7248355369),(1353,8560329705974331408550),(1354,4161241129),(1355,995415378645057725),(1357,128656283091025),(1358,7382630441),(1359,4026867737),(1360,2679109),(1361,7932955736791659724953),(1362,51683154042953),(1363,8117535783464170193049),(1365,1153058408100077721),(1366,8191327264458147291289),(1367,999917329071923353),(1368,972894631593680937),(1369,71939794188730202729169068),(1370,1153058409375523029),(1371,6107603017),(1372,14499559723433250127876),(1373,15906439365),(1375,140754200256725),(1376,990912328639266965),(1377,128657827389637),(1380,901197),(1381,360328106927792153),(1382,193141617527008043445176549380),(1383,46733204037661),(1384,4027015199),(1386,118478825963314075041660934),(1387,1153058409308299417),(1389,46734143463449),(1391,14124629597067599032680484508027371524),(1393,61026049794084),(1394,2751758353),(1395,8523364145387386757278),(1396,8523364151435908554902),(1397,8523364151435908800665),(1399,139650057699387),(1401,1121513418693976233),(1402,6863008542918494183482),(1403,77380439906764760778489880),(1404,2555858464789129534723152861593606),(1405,46734143701000),(1406,98966247473185),(1407,128658296324164),(1408,1144042960293060660),(1409,3691372576),(1410,5704810525),(1412,1751929943874535447),(1413,207996897813956156608928153604),(1415,118478235595455469220659206),(1416,34636696854536),(1417,7382851625),(1418,3557105671),(1420,6308864032),(1421,990912328639266975),(1424,6308831261),(1426,15168397495),(1427,6308986957),(1428,50583239565341),(1429,5704687645),(1430,1787975233433698325),(1435,9187550532427432255689),(1436,24482445145825900224364548),(1437,139652272644191),(1438,918837140468826260),(1439,60479381307469),(1440,120411020501140),(1441,8117535783464169840788),(1442,990910129817329860),(1443,6308470805),(1444,113812272791734),(1445,1121514518205505689),(1446,9777116656828877504516),(1448,75263565298804501731590297),(1449,7315496992),(1450,13624737989),(1451,60480052076579),(1452,4161142809),(1454,69822209974304),(1456,7181082665),(1458,1342130966160039973),(1462,9187518980837935972488),(1464,9408839380075791401135),(1465,1148544913002586302),(1467,14026506272),(1469,1121496924677259413),(1470,14351918200355012345862),(1471,8744810636617776013466),(1472,14965989446),(1473,50033483751449),(1475,139653681234011),(1476,13691756725),(1478,7859159753297432559769),(1479,1071985919098437788),(1481,51683154108489),(1483,990912328840634522),(1484,210470662272369615354122518532),(1485,1724175668055703945019708720332804),(1487,1153061708111863998),(1488,69825901027369),(1489,32989308706857),(1490,2751774756),(1491,8633932013241554550935),(1492,1153058408234295449),(1493,17180565572),(1494,7315374125),(1496,4161085465),(1497,140744803655716),(1498,50582903824409),(1499,8523276326),(1500,1062978720179380399),(1502,129208120172722),(1504,7248207919),(1505,6375710757),(1506,103915862737067),(1507,60479314198591),(1508,1769961386357686276),(1510,5704753181),(1511,5704761373),(1513,633902376736029476273035395222),(1514,4161142813),(1515,14831755284),(1516,46733204037657),(1517,140203706007647),(1519,14647174204573161676866),(1520,1486237360290619461),(1522,1153021022355955860),(1524,120410819035284),(1525,46732801155094),(1526,50033617985561),(1527,1121523315305283753),(1528,140754601893951),(1529,342297763620593673),(1530,8670825501388973662362),(1531,7932955736241568293017),(1532,4161241117),(1533,4161183773),(1534,8781695141206178521257),(1535,4161118245),(1536,4161183789),(1538,7382573097),(1539,69825901289545),(1542,59928820023328),(1544,4026916903),(1545,32988905922595),(1547,126456656363687),(1548,1148548761762881719),(1549,12819243180),(1551,56630687899670),(1554,8633932013241554550938),(1555,846777897163571237),(1556,9408807852129016660127),(1557,140754602934335),(1559,8080646800015889784982),(1560,968391031027605652),(1562,3557056532),(1563,9408879922918737649830),(1564,51683154108448),(1566,136901614280841),(1567,5839118358),(1568,7248601135),(1569,69825163092048),(1570,7315234848),(1571,69824827285529),(1572,9187325324955051458708),(1573,1148547113099509926),(1574,102266259726501),(1575,12685025454),(1577,1941701),(1579,25692330236670256298983428),(1580,128657222492246),(1581,139652338770006),(1582,13691756731),(1583,1153061707843092655),(1584,51682885541955),(1585,117660227166294),(1587,128657222639702),(1589,6308929565),(1591,884741),(1593,70126220762173494374244488),(1594,14631256171),(1595,1121517267924459716),(1597,571994797150566779226294698038),(1598,1121513418693992617),(1599,1121523315305259177),(1601,1121518367436087494),(1602,6912704559),(1603,8486331036855090610326),(1604,1153058407294886057),(1605,8117540287063797440665),(1606,128654940938292),(1608,124258908299445),(1610,628939434384104006163734184086),(1612,9445854488502490955929),(1614,1121526613773295805),(1615,7248076835),(1616,8523224525002509721750),(1617,140203773452446),(1619,8781690628810659405990),(1620,855784546662473897),(1621,1148547112495603902),(1622,8560118008201522495624),(1623,200564724659903718100427653124),(1624,1040432131384615062),(1625,1040435979809628329),(1626,122060220711095),(1628,1541591888941272553707278082113540),(1631,113262516986039),(1632,8523364145387923792055),(1634,140202699579566),(1636,7010591510957521100953),(1640,8486362563696648429609),(1641,1148544913539522743),(1642,9408879931715770310831),(1643,1053964920902049951),(1645,9408879927317589729454),(1649,968391031027835033),(1650,69823657410009292986499225),(1651,6936804533563641110676),(1652,990910129817165977),(1653,9408897951063156121801),(1654,122060220711071),(1656,1148547113099706558),(1657,8117526774614707372085),(1660,7181492297),(1664,129757137699003),(1667,139654621659356),(1668,1144031961552445471),(1669,1053934678895403045),(1672,1121514518205628585),(1677,1062978719843868847),(1678,120960977461407),(1679,118211325837463),(1680,17047568570),(1682,1144042960696279208),(1684,122060556427466),(1686,58830784749609),(1687,954862088324022309),(1688,6936791021115222990996),(1689,128655343255610),(1690,122610245099694),(1691,837768498012176421),(1692,46733808017433),(1695,139654621249656),(1696,117110606307492),(1697,129208120205495),(1699,1153058408234557609),(1703,824258248618221716),(1704,1153061707239121071),(1705,7896044216645155479575),(1706,824258248953856148),(1709,9371756720948719091797),(1710,9371900851531702845532),(1711,1144016572014461054),(1712,129207381754012),(1714,1053952274168889438),(1715,128657088282692),(1717,128658296529007),(1719,837768498012258362),(1721,8486403093893734916150),(1723,116011228913830),(1725,855784546461073563),(1726,8486466146493447602262),(1729,128653062037528),(1733,9408879933363896836265),(1738,139654621528252),(1739,6174728223),(1741,1053952275242664042),(1743,8634040080386325463095),(1744,8486186877131156021303),(1745,8486466144292410540126),(1747,846777347407683748),(1748,8117540287063797244057),(1749,579387977797812130688010534940),(1750,1053944579467051135),(1752,1040455773703495846),(1757,6715425551243255644201),(1758,6715425583129563029556),(1759,9371981919625544007806),(1761,140204444418232),(1762,990912329042010314),(1764,8523702345),(1768,8486403096098664415304),(1771,116561655005265),(1773,1121499123834806441),(1774,67405768890801585246396594),(1775,614084758301793266685036757173),(1777,1044962122311262411),(1778,140201558532283),(1781,25692219556204164505796614),(1782,116560715833428),(1783,990912328840544437),(1785,8560329705973794521246),(1787,418881499220639797),(1788,11476992165),(1792,1148531167496462510),(1793,71335294317890093301924021),(1794,843783),(1799,129757137698997),(1800,60480052404303),(1801,32644133386865031566721030),(1802,3984879555028526956550),(1803,507921),(1807,382823562458898454),(1809,9740241199025571037208),(1810,842274297536159913),(1813,837769596450103320),(1814,753681),(1816,34088820318256),(1818,15168397499),(1819,98530627521421809893826589),(1820,128656283263048),(1821,120411020501188),(1825,7527113854720624263253),(1827,1144024264971354197),(1829,1058466322579955899),(1831,414377899861647385),(1832,900818888768782384),(1837,60479515377712),(1840,963870382124220470),(1841,77077655112609079869554862),(1842,7969853728537095381128),(1843,1053946778959995034),(1846,131407344877727),(1852,837761893828886586),(1855,846777347407716521),(1857,1121522763334852776),(1861,7859231812540737888410),(1862,1144030867007455301),(1865,17115392661866711564779628822257516548),(1869,12629126412303707181064117611535663108),(1873,115707969204686260015836967469040833527812),(1877,999920078253867157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2107574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec2231c4c10141 0x1fc2241c7571246 0x8240b84487813e 0x12662cf8618892f) (w 0x1e4219fcc47067d 0xcfe19f849f8be2 0x1f12250ca6d1136 0x17c43e744a798b6)) (q (w 0x37e445344ab8fb6 0xa3c658827104e6 0x1f3c6238791053e 0xa3e12785f10eaa) (w 0x2dea26ecc470f21 0xcfc14f8273051e 0xb0c624428f849e 0x93c175885f00d6))) (q (q (w 0x37bc2b58ac2867f 0x10a42318a1f1372 0x13ae22c862d0142 0x9cc14f88150f31) (w 0x30e43e144ef812e 0x1f543ae814f09de 0x93c175833f051e 0x18b42758a6d0886)) (q (w 0xa7c139428f88b2 0x18b414784a689df 0x3252147c4eb08b2 0xc9c169805300e2) (w 0xdc19189991bf2 0xbac04b8d4108e2 0x13ac22c862d049e 0xf3a191c33f085e)))) (q (q (q (w 0x312401e8039099a 0xf3e275824f05d6 0xf410084cd0c61 0x18c45eb87bc89e7) (w 0x13cc4c887f10a2e 0x1f4035809305a6 0x13ac1758323079e 0xa3c127842f0bb2)) (q (w 0x264401c84f2851f 0x13f612782eb05a6 0x2f422f87f30821 0x29b427d84a70942) (w 0x117e4d387ae817b 0x128624c84d50eaa 0x344425082e91151 0x3a0c13881ad109e))) (q (q (w 0x2f4228829f1072 0xf8429385d90ade 0xb4c279803f07b6 0x1fc431884ad049e) (w 0x1a403584fd0126 0xcfc17b83cf00de 0x116431684eb051e 0xdf20d6c2eb0886)) (q (w 0x28dc676846708ea 0x2f40d6832700a2 0xf6c1f085d90ade 0x13cc01f87f10c62) (w 0x1a416983df09fa 0xf3c035806f0126 0x18b4221824f05d6 0x1164147852709d6))))) (q (q (q (q (w 0x14c19340bd867e 0x3a2c1aa80f30232 0x177c2f0803d0896 0x9cc624829f187a) (w 0x2f421580970646 0x18b41478527067e 0x2f6175824f08b2 0x2d24312840f0c4d)) (q (w 0xa3e538876a835b 0x4400982830dfd 0x18ec09b873c8647 0x4de0108aad0176) (w 0xa6c71289f10c61 0x9740838b0a864f 0x2a8a19fc163186a 0x2d5456043cf853a))) (q (q (w 0xf862148c771326 0x1f12221cab30c55 0x17cc2fc87cd000a 0x44c3f88a3e88b3) (w 0xef4276842d0946 0x24743af44a190b6 0x362c66d44eb8eea 0x158c2a144f386ee)) (q (w 0x13f649587d089f7 0x11b423383770915 0x14c625787908a53 0x143229fc5f90f39) (w 0x25bc27d45479bae 0x36c21eec51707ba 0x119227dc0b1032a 0x1d521cdc4690736)))) (q (q (q (w 0x1ebc2f484791c9e 0xab44d287548a97 0x351c3d7841f0a96 0x158e2f787d08a97) (w 0x17c4536854b0efd 0x152e08780bd095a 0x2ea42b3cb830eb9 0x29b42a587d50f0e)) (q (w 0x1d622a5c10f017a 0x15ae45c87550bea 0x15b63a489a70ef1 0x15ae6a38ba90ad6) (w 0xd343d784d10f59 0x1d4a2b8c5ed086e 0x22e42b8875509a2 0x2c42d9856b14e6))) (q (q (w 0x188c31382330632 0x43c05e84ad0a96 0x269c3a8454b899e 0x1ee46a38ba90f56) (w 0x12b42a587bb09a2 0x20543dc454b821e 0x32246a387510f1a 0x12b4286456b8bda)) (q (w 0x15ae2a5856b1bae 0x21c43138c5f0e31 0x1d522b8c8711bca 0x17c42c3c77f1172) (w 0x15c42d5cd5d0b13 0xab42b580bd095a 0x16aa2e6c10f0386 0x50c06745ab821e)))))) (q (q (q (q (q (w 0x271c1b38517173e 0xea22ebc54f0b5a 0x102c20081af1156 0xc5c0588c3710de) (w 0x27d430343a98632 0x69c09e8e668803 0xea431286270b6e 0x173424285ab0bae)) (q (w 0x153c0e185e5055a 0xea62b580bd095a 0x16ae40a88b90ef9 0x10e42bf89ad0059) (w 0x1c4c25685cd9c2a 0x31ac05e87490df2 0x152c05e84ad0b56 0x25743a745ab8ad6))) (q (q (w 0x1dfc5c987788baf 0x351c2ebc5d71172 0x43c05e84ad0b56 0x1f7a2d5c56b0a96) (w 0x6642f787d10be2 0x1c0c63585cc8c07 0x17362f688190e4e 0x1e043bc88b70ef9)) (q (w 0x16ac2f68ba90b9a 0x152c05e84ad0752 0x223c74943a98ad6 0x365c20e84370692) (w 0x1eb46358933082e 0x1c0c37387af0ef2 0x2f4256895d0e4e 0x16ae087856b0a96)))) (q (q (q (w 0x1f3c3e384350f61 0x16ae2b5810f0b56 0x242230dc8b90ee9 0x1212314c5ed1912) (w 0x153c0e185e5055a 0x2f425686290b56 0x175a1d4c3a90ad6 0x351c2a580bd095a)) (q (w 0x43c1d48ba90ad6 0x1d0c38883fa8753 0xed420b893287f7 0xf1c19e88c30d5e) (w 0x19f453b863e867b 0xcf42498d0901d2 0x17c43a183fb05c2 0x10dc595885714da))) (q (q (w 0x43c25683a90c5a 0xea43168c5b0572 0x1f3c3668a50867b 0x1f5415683050932) (w 0xea43168a6d067a 0x1e4219ec10f095a 0x18b419e83b586b2 0x18b4190810f0752)) (q (w 0xe6219ec10f0752 0x22dc3d743c7916e 0x12ac25383c70927 0xab406943c794da) (w 0x94c6ed85e3078e 0x43c1d4862d067a 0xcf61cc87ae81a7 0x157419e86030955))))) (q (q (q (q (w 0x43c1d4862d0bc6 0x257419e40d381a6 0xea43168a6d095a 0xab406986cd021e) (w 0xcf64a0877e81a7 0xea431680bd01a6 0x16244ff40d3821e 0x2f425680d31aba)) (q (w 0x34e08783a90c5a 0x43c1d4862d0641 0xe664ae87b08643 0x1f3c2cf841f0f81) (w 0x1eda1e3c5f10f5e 0xf1e08783c712ba 0xf1c72384d514a1 0xab45a5847917de))) (q (q (w 0x43c1d4862d095a 0x1f52069c32101a6 0x34c31685f10ace 0x161c08783a90642) (w 0x43c05e84ad01a6 0xea4316833d0642 0x672069c10f017a 0x15220cec88f0b1a)) (q (w 0xc9460d82330b32 0x644462813f02de 0x154c1268cb11966 0x344405e8391027f) (w 0x28408b42338d9a 0x8cc6ae84af0faa 0x356a190c4330d9a 0x12c2f187d5095e)))) (q (q (q (w 0x29fa190c4330642 0x1ea411984330096 0x442119c2a9017a 0x29b40dd86cd027e) (w 0x1f3405e84330466 0x1f0a0ddc2a91a22 0xc820ddc1bb15e6 0x8ce68881bb14da)) (q (w 0x12c05086cd022d 0x55421981bb0466 0x2fb43ea40a18866 0xbdc18e41178f9a) (w 0x2d041a9806b1036 0x2a411781171c76 0xdc3e682ad0eba 0x1f0c63e879908f6))) (q (q (w 0x1f0c23d85eb0142 0xe1a050c5530142 0x2a63ed83630682 0x11fc0548e3b0331) (w 0x2843db87db083e 0x12bc3ea40a98f9a 0x5560258198822f 0x2843db87db0152)) (q (w 0xe440888a6c8153 0x8be4d3875c8377 0x27443ef857f0325 0x224c2a787731196) (w 0x10cc1c0841f045e 0xe7c2a141938f0e 0x11d41bb802301a2 0x1edc050854d0b7a))))))) (q (q (q (q (q (q (w 0x3463c384330326 0x3aaa0c9c1bb0f99 0x10c405e89990686 0x8be05084848377) (w 0x64c0dd854f109e 0x89c5fe80b08377 0x89e27684f108ba 0x1edc2198e8d070d)) (q (w 0x89c25288a506b6 0x2843db8025083e 0x10b42a782a9109e 0x10cc3c384ad0376) (w 0x2fd20ddc4af0faa 0x10242bd42278622 0xb4a119c5d30aee 0xd1c403431d849e))) (q (q (w 0x38442e4432191d2 0x42c5cc433d8b42 0x20c61a851b04c6 0xd0e041858d0876) (w 0x2c21cfc2a11991 0x296a1d4c40b0282 0x103c0d343c78a9e 0x189c3128e6d0813)) (q (w 0x14266445d8c5a 0x12ae17b8bb0894f 0x181a266cdd70b91 0x11922a4c605152e) (w 0x1e1a206c40d085e 0x1df453984db000a 0x1cc44aa80b08a97 0xbcc20045678e72)))) (q (q (q (w 0x18240cf86068803 0xe4e1c98542833f 0xbec17e82db195d 0xbac453890c85b7) (w 0x90c728456b849e 0x1fb4207839a8af7 0xe6e23a854d06ee 0x162663a89e30f49)) (q (w 0x166631281430c45 0x16ae14b8b870fa9 0x1e622ebc0050b11 0xbfc3d042cb8596) (w 0x175e2eb8d2085ff 0x1522301c8c10efd 0x1e7a314c60713d6 0x17e43c4445988b2))) (q (q (w 0x18f6186879e8c77 0x271c0a183f1034d 0x1dda1f8c517173e 0x1e843ce874d1706) (w 0x15c631685708c97 0x1d643e88b830f05 0x351c31680a08cb3 0x45e08b87c28cc3)) (q (w 0x19962d985b50161 0x1daa334c3050661 0xb52337c5f51a5a 0x2f4c11682d580e2) (w 0x18942078e6d0b76 0x8b612983150092 0x12bc26885cd1425 0x2f43c185ab0c5a))))) (q (q (q (q (w 0x206a2e6c5f50b12 0x1f1422e875505ee 0x33e43d78d470bda 0x8b43c887cf0cde) (w 0x16242d585f50c5a 0x1f242688d6488bb 0x1dbc55582450e42 0x16ac3e8862d07e6)) (q (w 0x9162c480bd0f06 0x17343e48ba90cb1 0x9143df87d1017a 0x1624316822d0f2a) (w 0x1dbc22e85ab0fae 0x1e5405e878307e6 0x1f5c2c4862d045a 0x1dfa122c45d0b56))) (q (q (w 0x11763b580bd16c2 0x380211dc62d0475 0x116313886f008a 0x70c15681ef08ad) (w 0x15c43e887c508ba 0x9140228315099e 0x17362c485ab0c5a 0xcc416b89d30c0d)) (q (w 0x1efc555876f0486 0x75c56b8a9b1266 0x17342fa87950f92 0x9142b882f7062a) (w 0x75e2c485ab0c5a 0x366c2e6c2ad0385 0x17d4312859515ae 0x16ac316824503ae)))) (q (q (q (w 0x2a1423d87be8cb3 0x1142678d651706 0x19643ac862d048a 0x2f42fa87830b56) (w 0x8ec3aa40458b12 0x117452285cd0f22 0x75c02287d10f8a 0x16ac31682450ae2)) (q (w 0x24c461240458b12 0x287c5cb84ff0a06 0x10a400280f904ae 0x3484087846308e2) (w 0x118c3248045000a 0x14690810f0852 0x133c3b24045808a 0x81c13782f483af))) (q (q (w 0x108c69442458236 0x108e623879e84df 0x118e3a6845d8f12 0x13fe3b98a910f6d) (w 0x140e3d68dc90f91 0x2db4456820302e9 0xa8c688802502eb 0x229425245898a9e)) (q (w 0xe6e1cd886c8b9b 0x10b423c80b9185d 0x11fc1568bee8c93 0xd961b2878e8cb3) (w 0x5d2337c3050f0d 0x144a0bac54f0546 0x50c4184673829a 0x50c12a8b508d03)))))) (q (q (q (q (q (w 0x11e43f28379155a 0x1a0e21782a50e2a 0x2ba2299c5330565 0x11fc2f440b5816a) (w 0x166418b84fa8d0b 0x16b45cf89c707e2 0x26c6b044fb8a2e 0x11fc02284c11682)) (q (w 0x399404d81508d0f 0x1a2e14980e101be 0x28ca351c6590db1 0x1812355c6090996) (w 0x1aac176880b13e2 0x1ade04e8d4e8d6b 0x26e04d84c30891 0x143a261c0911681))) (q (q (w 0x321a081c1030216 0x1a941b746c18baa 0xc2c51686188d87 0x2c42d780ce8617) (w 0x1b262d783a2819f 0x1dd2067c5b1019d 0x69c03245b18cde 0x1cfa337c053009e)) (q (w 0x16b44a146cb895e 0xf3e12683ce8da7 0x26a113c253044d 0x3cc733409b8852) (w 0x99e21482668db7 0x7220bec00502f9 0xbc0ce41c984f6 0x1b7e7028e92833b)))) (q (q (q (w 0x27421c1c383086d 0x2f54045865703d6 0xc82373c24311c6 0xc8628f851d02c6) (w 0x4de1508477026d 0x1ea2379c1890a5d 0xddc20646f794de 0x11d443080230a9a)) (q (w 0x1c1e2f887a88dff 0x1c362c681671291 0x383c70183bb04dd 0x5a469c801a84df) (w 0x15fc1ab826f0eee 0x10cc1c688370a3a 0x19142568221069a 0x1b9420f87a1100e))) (q (q (w 0x162c2c6879b0e46 0x1e6c1a68b050a3a 0x37606e87a88037 0x8860c882550531) (w 0x176c1a0883d1a0d 0x130468343578982 0x46c31786aa8e2b 0xd5c5f487150fe2)) (q (w 0x29bc3078d210bb6 0x1c6628b85d686af 0x1e242f683f30ec5 0x12c37b862d1516) (w 0x12fc02547258f46 0x73c0108b54897f 0x91417a81b5040a 0x38ec5a08dc50fe2))))) (q (q (q (q (w 0xab402286870982 0x12c25f847f0136 0x8163d48a6f0137 0x1e6c3cf84350f39) (w 0x18b42f18ba90d0a 0x26c3d082ad040a 0xbd623f85ea840b 0x8142ac88931add)) (q (w 0x1e7c3ce879b069a 0x1e6c3ce87a3127e 0x12bc4d3874c886b 0x1e843ce879b086a) (w 0x2fc428744358096 0x1d340a78243066e 0x18b450d8c990ec6 0x12c3d08435095e))) (q (q (w 0x1c9432544bf8f3a 0x10d425f87770096 0x165c2c0896a886b 0x10d437b44bf8f4a) (w 0x108c3a644358096 0x2bd404d8423806e 0x26e21a87a30f12 0x1a163a682d711f9)) (q (w 0x25412180911ac2 0x11ec63e8b410ec6 0x1142608c070f36 0x1e8c2cf809b086a) (w 0x3a0c1a08d6e8def 0x1bdc3cf803718ee 0x1c1c3d084c10136 0x1ea421a87a30b3e)))) (q (q (q (w 0x1aac019898c8137 0x12fc34286aa8067 0x31421a82430f46 0x12fe04d862d0ec6) (w 0x8d2342c62d0135 0x1d343428a8d112e 0x8d621a847b097e 0x11fc3cf83b30e99)) (q (w 0x156431685e5156a 0x10d43d182350f36 0x307a11ac7630136 0x8143d1879f1aa6) (w 0x8d4390879b0f12 0x8d421a8037086a 0x18f2102c09b0c5a 0x143d085e908e2))) (q (q (w 0x18b463e879b0546 0x10d404d8235040a 0x9540db409b8f46 0x1534216839a840b) (w 0x8d46a18462846b 0x1ea404d80450a2e 0xb5c0ec4235800a 0x90c3c481d98cd2)) (q (w 0x1b3469b8763054a 0x1ea411a85bd0bc6 0x7aa11ac09b000a 0x12542e885a70cae) (w 0x298a1cdc41f159a 0x8d400d443589c2 0x6e25684af0f42 0x8d601b84e70f3d)))))))) (q (q (q (q (q (q (q (w 0x8d611a85a510cd 0x23f4622825b0a75 0x90c0a780cd1122 0x1c041cd44bf8032) (w 0x8d421a86e50e46 0x8d600d879d083e 0x139e16b868714dd 0x19643b182430662)) (q (w 0x9e404d801b0f3a 0x1e74367860f054a 0x29ba31ec09b0036 0x36b428b89c90852) (w 0x1e2404d86cf053e 0x8c20c879f188e 0x1a163a6809b0336 0x1d8c63e803708b9))) (q (q (w 0x1e6c31e874d0d0a 0x8d600d879d046a 0x79a22ec47b1509 0x13441f8892315ee) (w 0x18143048c9d0f3e 0x18b422e879b095a 0x6c3ce80050f42 0x11fc42841e78136)) (q (w 0x134422e879b03ce 0x18143048c9d0f3e 0x26c00287a10c5a 0x79e00d879d095a) (w 0x176412a82790665 0x1e8421480450a2e 0x26c25981050216 0x108a082c01b0f3a)))) (q (q (q (w 0x108e3d4809b0cb2 0xb5c3c482791cf2 0x1764256860d04aa 0x1e8421480450a2e) (w 0x1ea408282350962 0x6c3ce809b03ce 0x1e7c34283e08c7b 0x12b42118c470ec6)) (q (w 0x18f42ff86870e9a 0x1e8400d879d157e 0x1ea408282350962 0x27243c443e183ce) (w 0x10a4022851707c2 0x41411a84b10f42 0x1e7404d81e70f52 0x10ac223401b8036))) (q (q (w 0x79e04b844c820b 0x2dc0a842358856 0x9c06f80e3131e 0x1b3c32c847f013a) (w 0x306c45640df853e 0x81c36a854f1966 0x94126827304ea 0x26c14f86cf01be)) (q (w 0x9e45d840df812e 0x1d3431680df01c7 0x145f687a0840f 0x11c43cf842304eb) (w 0x1e24103876318fe 0x81e04d874d01be 0x1d8c3cf827501c5 0x81c2f481c308e2))))) (q (q (q (q (w 0x1d3406f87890136 0x311c5f680dc81c7 0x81e4d3879a81bb 0x26c06e879f0832) (w 0x37c3c4874d0036 0x26c35180e3187a 0x90c273866881bf 0x1e2404d86590ec6)) (q (w 0x1e9427c84fa81c7 0x38c3d4862d16c2 0x19643b180df0eee 0x107c62140e38136) (w 0x6c13ac62d0f52 0x1b3c1f0c79b0f3e 0x38c1528a8d0d06 0x1a143d440e38136))) (q (q (w 0x22443cd845d0c5a 0x1d8c071874d0136 0x1e2220cc0df1a6e 0x70c316842302ea) (w 0x9420c809b01be 0x3743c48c7d0546 0x38c3a680370f3e 0xf842f240df8832)) (q (w 0x10dc1708ea281c7 0x9643918d370cd2 0x18b43d487630486 0x1b9406f879d0036) (w 0x136c63580e30702 0x1794156862d0f52 0x1e743cf80c50bd6 0x12044ce40e381be)))) (q (q (q (w 0x37c3ce801b01c6 0x37cc1ad81f881c7 0x17c43d086490942 0x96406f8d250a2e) (w 0x179431687a9078e 0x29ba0e1c09b08f2 0x1ea40e180b5085a 0x26c23c85e50c5a)) (q (w 0x9d43cd40b581c6 0x224c44a85bd0f3e 0x6c04d80b50eee 0x118c23a8206816b) (w 0x17ac2f3862d0f52 0x2d43a6827b0036 0x1d3400d820681c7 0x1c6441f41c3816a))) (q (q (w 0xddc2068023035e 0x2d404d81c308ea 0x3743cf40e381c6 0x2d605a874d01c6) (w 0x37c3ce801b1031 0x2d42a680dd8f36 0x8c36440b58136 0x1a0c23a8377166e)) (q (w 0x13e41f840e38a9a 0x7e61ca85888387 0x1b32103c01b1289 0x29b41034275854a) (w 0x17ac2f384750c5a 0x37413a874d0a9a 0x123404d80b50f12 0x123414f864a840f)))))) (q (q (q (q (q (w 0x2d43c480dd04ea 0x81e10380df0136 0x204412688b90eed 0x81c3d080450862) (w 0x1d3406f879d0036 0x2d43c480dd04ea 0xd6c132401b8136 0x10e45cd84368137)) (q (w 0x3761f18354816b 0x16842e0895111d9 0x143c1e6806281bf 0x10bc15940638a1a) (w 0xace2178468840f 0x2362146c5d50519 0xa745c6439586f2 0x14bc10e852a878f))) (q (q (w 0x145c215898687c3 0xfc62f9801a87c7 0x10663aa80830f75 0x1be2ec806f0dad) (w 0x14ca211c5a315a9 0x36ec3c0445d8ba6 0x38d400d44638ebe 0x145c2f885f30efe)) (q (w 0x118e02284630943 0x1df423885590bd5 0x1e043a4877911e6 0x1e1a273c775055e) (w 0x17a45d084f98c5a 0xabc273847b0a67 0x139e3af87750f02 0x1dfc3ba8bed0e91)))) (q (q (q (w 0x14ca2c4c4e70096 0x1d7c2c4877d08ea 0x14ce3c082af0eea 0x14cc3bc84af134d) (w 0x12c3bf877b0e92 0x311c27c44e789ce 0x17ac2f384750efa 0x311c3c344f98a9a)) (q (w 0x248a299c7490eea 0x14cc002877f09a2 0x1dd43a484f90ef2 0x1dec257856c8a67) (w 0x143bf8dc308e2 0x2c0227cc74909f2 0x13e43c384630942 0x1dd427385330efa))) (q (q (w 0x2ec43a44463855e 0x1d7c3bf80050b62 0x12fa273c9410943 0x15ec2b68b530966) (w 0x53c38d86e10ef2 0x312c0d844bf8e92 0xddc01a81f502ee 0x2ce45a989d0806b)) (q (w 0x10e43bd41b18a76 0x12cc0a584cf1312 0x12fc01a81b1020e 0xc0c18082f911fa) (w 0x90c273814f1762 0x1d7c38d86e10dfa 0xd625087490eea 0x1dd401a8bed0ef9))))) (q (q (q (q (w 0x1dd201ac4a10e92 0x1d7c00285b1102e 0x18aa0d8c0350f02 0x12bc4a284cf0956) (w 0x33120fac5950ebe 0xc5e3118625062e 0x155c206835b09d5 0x2fb43be84bf08de)) (q (w 0x36ec0fa877b0d3a 0x1e0401187490eea 0x1dfc3af8463006a 0x16c440b41b18362) (w 0x1d7c01a87810362 0x31c28740358eea 0x13ba063c4d11316 0x154443a41b1849a))) (q (q (w 0x118e2a888ac83eb 0x142ed82d71b29 0x1c441718e128943 0x12ae00285810e86) (w 0x2034317882317c9 0x1ea412784a1095a 0x1e1a250c0050bb6 0x128600284a10956)) (q (w 0x2c2255c0f7103d 0xf7c25284a9080e 0x94450044a58956 0x269c3db44ab8a2e) (w 0x139e203857c897f 0x13ae12980bb190d 0x2e5c0588d1d1389 0x287c07c82270952)))) (q (q (q (w 0x260a277c429130e 0xfc208ac47f022a 0x37422544f9817a 0x1ecc4d3875881bb) (w 0x15ee04b82728a67 0x144a2c4c40b0fed 0xa9417a45b194da 0x269c03e892085eb)) (q (w 0x53c20f80cd1596 0x1a043fa45d38032 0x69c24e45e78fee 0xb3231ec053009e) (w 0x7fc2bc42cd997e 0xa7c126806e83ff 0x641ad8a8680df 0x19263b9875d0f6e))) (q (q (w 0x109c23889bf08d1 0xd041c446498c92 0x31da1c4c35b0f6e 0x1edc00c83890992) (w 0x6632487730eba 0x642348069074d 0x6621384710c92 0x1edc20f8e8d1595)) (q (w 0x6600c87730eba 0x43c02584ab1abd 0x10cc0228e47022e 0xe9e13c8e308713) (w 0x109c23c8ab10ee5 0xe243e183970f0e 0x1f6a00cc0270032 0x199c043415582aa))))))) (q (q (q (q (q (q (w 0x12ec38681b30c9e 0x357c12c84370972 0x3a3449987d5021e 0x1dcc3a186f5083e) (w 0x6406287b70f9a 0x95c41041b38f86 0x1b6428b8aef0036 0x22da1c4c0450366)) (q (w 0xe243ed8ab11676 0x11fc00c87b70f9a 0x6cc36c87870ee6 0x1edc0b488908367) (w 0xe263b981b30eba 0x128c2bf8b5504dd 0x133c59d84c109fe 0x1ba137c7b71246))) (q (q (w 0x55408883978a2e 0x1144918a6d04de 0x1d743db80190f9a 0x661c487870366) (w 0x44674180bd1b7d 0x44400c85bd0325 0x5541cb804482ab 0x16f437f41558222)) (q (w 0x44600c811102aa 0x43c00d82d9153d 0x4d63c3875d026a 0xcac045817b1749) (w 0x143c49983fb05c2 0x90c0b486f50e22 0x1f5453681170ee6 0x9d43cc8d5f021e)))) (q (q (q (w 0x1dcc00c87cd026a 0x4d63e181110f0e 0x4d41bb80e30725 0x11428b80190a9a) (w 0x95c00d40e38856 0x145c07185d915de 0x1e62071c111008a 0x90c3c381691302)) (q (w 0x163474d41358ee6 0x5564b8824302d2 0x29b421b8c6b069e 0x2e0c09a82a509d6) (w 0x1d0c37a8d5f1ab6 0x4443c380190702 0x1f543e187db0ee6 0x4d6071804b022e))) (q (q (w 0x358421580950891 0xd4c03e844e8327 0x64c16b8c5d04c6 0x4543ae419388f6) (w 0xc4c11980711762 0x28c416682d305ee 0x27c430085fd03be 0x1e6435a82530326)) (q (w 0x29c40bf80170036 0x90c0b48ba50352 0x1f6c09a8019008a 0x1dcc088878701c6) (w 0x8cc035844a8033 0x94c0ef82cd05a6 0x38e08289f105da 0x3e42548e4b0949))))) (q (q (q (q (w 0x46c03d40f98862 0x191c02a41058862 0x21dc30240558c9e 0x33cc21485aa8223) (w 0x1e1c31b8df70f86 0xb5c62e82eb07ca 0x44430286090fbe 0x13043044115895a)) (q (w 0xae416b84a10f86 0x2fa46f587c2826b 0x16ac09a825f00fa 0x1c4431b851f0682) (w 0x4d62c0855d0e86 0xfc10482010ad5 0x1004303860907ce 0x157409a878705d6))) (q (q (w 0x147a09ac62f0fc2 0x37ac0c9c2d712fe 0x10e43848787005a 0x1c4435a87c3086e) (w 0x1f7c31781150e86 0x190c5d54115826a 0x2b3c46887430e22 0x314c38a41358f52)) (q (w 0x97c03e8a7f17d2 0x1e1c16c81350f86 0x4d608a87a90c5e 0x175a0d4c4170379) (w 0x4d408a862f1066 0x6ce26b86ca826b 0x6f61b78aa106a1 0x4543d4813514fd)))) (q (q (q (w 0x4d60a586de822b 0x80620b84d30a19 0x1400c82050095 0xba2119c0450982) (w 0x5f43e184ad0902 0x8ba137c0050032 0x1f0c00c88dd01a2 0x8cc25682790eba)) (q (w 0x12c0be810f0f52 0x34613780050032 0x342117c47b1411 0x305c55140d18982) (w 0x2baa119c24d009a 0x45c25f426f885e 0x53c46d87a9021e 0x45c4d342cd8eba))) (q (q (w 0x1e640fc804b0627 0x1d743db8019059a 0x12c0dd84be83f3 0x1f0c00c875d0626) (w 0x145c4d841bb8f6e 0xb3602580450862 0xb343ea81171269 0x1edc0dd84790f9a)) (q (w 0x7e424241bb8f0e 0x2a4c0bb81c883f3 0x43c3d48b250f32 0x107c28b89330faa) (w 0x6405480450a9e 0x11e43e687b70f86 0x6405081bb03f2 0x6ee18687d48153)))))) (q (q (q (q (q (w 0x34421481d71245 0x11ec3db87db0376 0x11fc3ae84331152 0x15843cc41bb8152) (w 0x10cc4548c73195a 0x11fc3ae854f004a 0x1141b380a908f6 0x16c20ddc1bb0032)) (q (w 0x107c0dd85e1157e 0x53c23d87b708e2 0x2a6054847f0eba 0x5f408b80a105d1) (w 0x45e05480190f86 0x5f608b80370031 0x34471d8b551b89 0x6405087b70332))) (q (q (w 0x5f43ed81170152 0x38ec5aa826681a3 0x2843db841f0b62 0x19643ae8037029e) (w 0x64054811701a2 0x17402f85d08033 0x1c4c04e872b1406 0x66c03b805b019a)) (q (w 0x28603e8ae500b2 0x9dc054c2d70e1d 0x2b940ae80a104a2 0x6203bc19b00ee) (w 0x109c2e940a18be6 0x45e05e8a6e81a3 0x33403e80a904e5 0x1c5c14d805900b6)))) (q (q (q (w 0x2a6389824d00ee 0x13440bec4db0709 0x1cbc499817c8333 0xbdc1e383cf0e56) (w 0x144c387833705ae 0x93402e805b00be 0xe3c55d40a98152 0x1134224860d08da)) (q (w 0x28c041872b084e 0x1ac38980cb019a 0x1c8c12982cf17ee 0x12b416b82d905ee) (w 0x1cbc716870f066e 0x16c54184cf0332 0x1dc38b805d00b2 0xfa02cc0a90e36))) (q (q (w 0x133c541405b81da 0x1d0c2e785950c56 0x17c70b82f7060a 0x16602c871f00ba) (w 0x130a02ec25b0199 0x3c404405f88fe 0x7a03bc059000e 0x1e02c8007169a)) (q (w 0x3392054c253036d 0xf4130417d998a 0x150c2c485e68333 0x6de2a785ad0a2e) (w 0x6ee525872d0aed 0x15da0e4c3651cc1 0xb3a0ebc57d07ba 0x96e18c81f981e6))))) (q (q (q (q (w 0x1c02130c5870f75 0x4446b42cd8be6 0x11dc1034011801e 0x4437c420786ee) (w 0x3c00a8afa85d3 0x1c2c10a82070e06 0x5617487051c0a 0xc4e17480bb0429)) (q (w 0xa8465082530599 0x1c2c18980110df2 0x57435b40119c0a 0x3c58a81a50dfa) (w 0x4437d80150026 0x33540be400f85d2 0x1c2c00a8473155e 0x3c38882e91c0a))) (q (q (w 0xc8c00a842b042a 0x463848296801f 0x4e0bd81870ed9 0x33a00ac47708c9) (w 0x112067c5510a2e 0xfc400c41878e12 0x383c2438b40834b 0x1643f542158982)) (q (w 0xb3602c88c2852f 0x193a174c059100d 0x164329431380b2 0xcae02c863e8647) (w 0x11e0078059008d 0xe1600780590ca1 0xe2600780590c81 0xe3e02c800f0cad)))) (q (q (q (w 0xe4e00780590cb5 0xe5e00780590fcd 0x18e21eec00f1005 0x3c47443e5801e) (w 0x3c02c8b0e87f7 0x3c02c8a7a8863 0x11c60078b3888d3 0x1216007805915bd)) (q (w 0x14e2243c0591571 0x16419444a180b2 0x1640078b7c8653 0x3c02c86428947) (w 0x12a602c853a894b 0x12ae02c800f119d 0x385225fc05918ad 0x37aa261c059001e))) (q (q (w 0x2b3227fc059001e 0x24ba29cc00f00b2 0x3c46a453b801e 0x16436f456180b2) (w 0x3c02c84948ad7 0x161e02c8bc8892b 0x13d6007805909e9 0xff602c800f07f9)) (q (w 0xb2045c00f0115 0x2002016c059001e 0x63a2c4c00f00b2 0x16465c418f80b2) (w 0x16400780f48b63 0x3c02c80ee81eb 0x3c02c8b9881df 0xe9602c83a48b7b))))))))) (q (q (q (q (q (q (q (q (w 0x2be21d7c00f075d 0xcfa2f0c059001e 0x1640f5433f80b2 0x3c02c834283d7) (w 0xb6e00782da8687 0x1b9a0cec0590339 0xc822f3c059001e 0xe6a190c059001e)) (q (w 0x108a1cdc00f00b2 0x2d2211c00f00b2 0x18a05ac059001e 0x37a031c00f00b2) (w 0x152007c059001e 0x1640aa405580b2 0x16602c813481bf 0x6209ac38f0599))) (q (q (w 0x128429541558be2 0x41401f463992b2 0x3dc16782190776 0x8ac0a186da820b) (w 0x2c6a10cc42900a2 0x50c0a08ddd020a 0x41610c82570852 0x3dc08284c1115d)) (q (w 0x1dfc50687a081ef 0xa6c29e8196820b 0x3244547862b0532 0x8661a98b448287) (w 0x14e2115c47d089d 0xb6c19c444f8292 0x222c22789068a7b 0x190618d89568c7f)))) (q (q (q (w 0x1ea321c6670625 0x189a145c2550516 0x19260d380b11aa2 0x1e2a325c47302f9) (w 0x193e3a583651246 0x5d60ba8c7d0049 0x836306820d13e1 0x19462fe8da90fe1)) (q (w 0x339a329c0970891 0x9341e34657854e 0x196e2138b42878f 0x9da340c4f71251) (w 0x180432b4685892e 0x13d2343c09d13e2 0xc9227ac14d0292 0x7fc55943258b7e))) (q (q (w 0x167c3fa801883ff 0x16cc32045bf8b2a 0x1a40fd4325864a 0xe4c346818880d3) (w 0x14c02781a683f7 0x16642ca880e834f 0x17b43e286490f5e 0x1f3c46e87551752)) (q (w 0xb6454a876b036e 0x1f4c02287090efe 0x6c00c82f9035a 0x6b63e9827b14de) (w 0x1dac0b4819312b5 0x6b408886b501a6 0x1f4c02287090efe 0x133c19286228327))))) (q (q (q (q (w 0x2a2c3d788b71452 0x1c243bf8bd90eaa 0x159c3e287310036 0x29bc00c81c30f9e) (w 0x1f4c02281930f22 0x188c1928626835b 0x1c8424943258e62 0x1eec19284cf051e)) (q (w 0x70c3e287cf035a 0x29bc00d80190ace 0x1e4402287090efe 0x29420d6c7d30326) (w 0x1eec45c87551516 0x6b408886b5095a 0x1c243bf81930f22 0x2f6a0c9c7d3008a))) (q (q (w 0x6dc02241ad8b2a 0x34444ae87ae836f 0xc9645c877f0552 0x1ebc50d862d0141) (w 0x6c19287c5127e 0x1f3c45c877f017a 0x29b447f87ae864b 0x22e43bf8451127e)) (q (w 0x117a192c3250f9e 0xaa419287c51a22 0x1f12192c8b90efe 0x1ebc23a813f09ba) (w 0x2fbc3168019134e 0x2f41548325003a 0x294209fc8b90efe 0x4fe09f87550bc6)))) (q (q (q (w 0x692154c0330089 0x28220d2c0bd0c5a 0xc962ed87af087e 0x1f3c3e880a90035) (w 0xc9460385ef0be6 0x1eec62387910546 0x301c3e7445f827e 0x1d541568659064a)) (q (w 0x18b43e2801908be 0x117e09f87bb006e 0x1ebc55589a70ea9 0x4fc3dd845f0e42) (w 0x117e0db8018827f 0x301c3d78c7d09b9 0x124c31680188927 0x117a26ec0370f8a))) (q (q (w 0x117e3e28791188e 0x13743e78175006e 0x1dfa26ec0c504b2 0x264a0d2c4dd034a) (w 0x2ad422f406980d2 0x31400e854f02ea 0x23cc3c84175834a 0x4fc25680690f8a)) (q (w 0x1c843d781750f9e 0x237400d445f834a 0x23aa26ec2f7062a 0x6426e897714f2) (w 0xa8c42c87c50926 0x4fc256877f08be 0x1f3c0d287210f5e 0x5d60d282a902ea)))))) (q (q (q (q (q (w 0x5d43aa862d1555 0x301c01b87c4834b 0xab419281a50032 0x5d43aa86590f9e) (w 0x64e2ed819282eb 0x167c475858d0ac1 0x107c0c9862d0032 0x4fc25c87cf0dda)) (q (w 0xe3a0c9c1750f76 0x141424c85a90612 0x223c2b082cd082e 0x6962cf84b90976) (w 0x1bb40d281170efd 0x640ba87bb027e 0x1f1411d8790822f 0x183c31686611912))) (q (q (w 0x178c3aa8117034b 0x45e3e781930f5e 0x77430c8a1508a9 0x45c0548a6e8327) (w 0x17bc3e885170326 0x45c2a787c514da 0x248c3aa40a98032 0x45c2a780a914b6)) (q (w 0x137c270839a8153 0x12e425d86ed0152 0x640ba87bb027e 0x1d52054c117036e) (w 0x2a43d785e3034a 0x14042078ca6827f 0x10342328141035e 0x34441bb82b3085e)))) (q (q (q (w 0x1e4462387c508ea 0x178c3aa81170a9e 0x4fc00c80a90f5e 0x2a410285628153) (w 0x2a608b813f0032 0x2fac28b806f0efd 0x1d5405485ef0fa2 0x5dc5d2406f8032)) (q (w 0x1dfc14a8169022f 0x28c1f880bd04a6 0x64054876b00de 0x2ec43b5413f84ea) (w 0x45c14c41418152 0x28c129814105ee 0x2bbc03781690036 0x1d5409f829f0efe))) (q (q (w 0x1be054876b04ea 0x45e2cf8c6b0a75 0x6403787cf0dda 0x180a037ca6d0f8a) (w 0x1dac03787af09f2 0xc7a037c0190152 0x2a434182a509d6 0x10644a3413f8032)) (q (w 0x10cc3b5877f027e 0x6427c80a900de 0x10dc1a7805480df 0x5a433482e305c2) (w 0x1dfc45c88190486 0x1dac3768a6f017a 0x64054806f0f22 0x5a412181d880ab))))) (q (q (q (q (w 0x1dac53780bd0efe 0x12b409fc0a90f22 0x15600c806f00aa 0x832037c5a5072d) (w 0x77c5dc824902e6 0x4fc4f885fd0c02 0x11435a80a907c6 0x1a2a09fca6f017a)) (q (w 0x156407183a10166 0x94c23f82f5054a 0x10fc41480e28283 0x15fc0a087551122) (w 0x1f3c5d0879112e2 0x2f43bf8169027e 0x1543dd804514de 0x64054876b0bb6))) (q (q (w 0xcc417b85be80ab 0x2a02071c243105e 0x1e441308a8b0ab2 0x2a43b5825901c6) (w 0x1f3c30284ad05ae 0x18b42a4882d0da6 0x3a0c3c840e380aa 0x1dfc05e801b0d3a)) (q (w 0x20b436987cf01c6 0x1dac02a862d0a92 0x15fc45f40e38152 0x15431682d701c6) (w 0x38e054876b0486 0x168c18b84fb0f9d 0x24dc4e884710b2a 0xb8407e86ed11c6)))) (q (q (q (w 0xb6400d88730f22 0x90c303857f117e 0x67c08980a90ed6 0x15431680e30c12) (w 0xbe45ac8754827f 0x295c00d87910556 0x4fc3bf80bd0362 0x18240cf8591023a)) (q (w 0x15431680e30c0e 0x38e054876b0486 0x1ad43bf828f0035 0x15431680e30066) (w 0x73202ac0450152 0xe4a054c1cb0406 0x33a071c0af0ce2 0x57429240f781ee))) (q (q (w 0x4fe0598294823b 0x5063aa88e10f41 0xf241a883dd0d3d 0x1402a41738a3a) (w 0x1f1c26d84d10032 0x64e042858882eb 0x30920d2c5390671 0x320a0d7c04f0632)) (q (w 0x16e455a8cc50a6e 0x73611481948363 0x12d20ecc517130d 0x18b40aa41dd869e) (w 0x81640c878a8407 0xdea074c0ff01d1 0x20c3ac40ff9bc6 0x10bc09b423b8f06))))))) (q (q (q (q (q (q (w 0x107425889a4826f 0x9862fc87a28493 0x30ac13ac5b51989 0xb5c4f58331062e) (w 0x24dc2bf86070a92 0x18b40028b610fae 0x334214fc2430f02 0xa7c2ca8977062e)) (q (w 0x25b45d487810eda 0x28b42f0429f8c5a 0xa9630780450aba 0x163403180130415) (w 0x238c10082a5126e 0x2a2c3b687930486 0x5d41cc862d0bda 0x1bbc3de829f095e))) (q (q (w 0xeba0bac0050f9e 0x82e28583390216 0x1ec2052c0a50945 0xc4a14fc757026e) (w 0x97c600893b165a 0xcc40948338854b 0xace2e184230253 0x89217ac24d1021)) (q (w 0xc96002831f821e 0x1e3c19289330f21 0x11fc23c878d064b 0x1e221bdc41f0bca) (w 0xed21ccc10f074e 0x15da1d0c47f14ca 0x17c1d043a7839a 0x1dd4002839880bf)))) (q (q (q (w 0xab43b082430556 0x147a1d0c3b50733 0x5e45d243af9766 0x223c0c9417982d2) (w 0x10dc1a78349128e 0x1b8c56b879302f2 0xe8431683990a62 0xab43b082ab0eea)) (q (w 0x15c43c741798f1a 0x107c1bd89330ab2 0x1e4415681790f16 0x1e341d0862d0732) (w 0x22fc2bf862882f3 0x1dd40bc878905b2 0xab43b082430556 0x5e61d0862d0732))) (q (q (w 0xc7a155c04b093d 0x2fc28642ad8c5a 0x1e2c20f82ad0a62 0x18b43cc81790d9a) (w 0x18b43cc82ab0f1a 0x1e3420f8324817f 0x17a424084790f16 0x1e2205fc179017e)) (q (w 0x11fc44b8aab0c6a 0x2fc02286b5017e 0xd64158805482f3 0x2fc23f89710afe) (w 0xaae0bc87610c5a 0xaac02fc05f017d 0x1e64603878e8557 0x1e2c3c9862d006e))))) (q (q (q (q (w 0x11fc155822f17de 0x5e402f85df017e 0x10ac3438c8a80bf 0x1b6405f817908fe) (w 0x17c3ba40bf817e 0x154c102405f817e 0x17c4d3874a817f 0x5e63c6804b0a62)) (q (w 0x18b453783650721 0x213c49380bd08ea 0x12c29880bf00be 0x186c0bc878b0f1a) (w 0x1d2c3c6804b0a62 0x5e601b80bf80be 0x5e43c783651ae5 0x46400b82c6840b))) (q (q (w 0x99c5a083bd00fa 0x127c23d805f008a 0x1c842a9862d0f32 0x5e05f8179040a) (w 0xb2c4a2810f0a61 0xddc2178465099e 0x5c02f874b08ea 0x237205fc2590f1a)) (q (w 0x14c4087878904f2 0x2fc3c5834d087a 0x1d2c01b878d0106 0x31ec2e640bf80be) (w 0x14c402283671a6a 0x10bc3c589a7095a 0x1d2c05f87750dfe 0x5c01b878d00be)))) (q (q (q (w 0x6dc3cc40378c1e 0x222a01bc017006e 0x1d2c0a7803706ca 0x2f643c4403780be) (w 0x1d2c45c8531021e 0x89205fc78d00be 0x1dd400e80bd0c5a 0x11200ec017017e)) (q (w 0x1e64112849f01ee 0x1e2c00e87210c5a 0x84200bc017006e 0xabc367401d817a) (w 0xde00b805f0c9e 0xda05fc05f0c9d 0x22e200ec799003a 0x2f408787750a62))) (q (q (w 0x1e3402f874b044a 0x13ec022401d803a 0x7600b801d0c5a 0x744b186ff055d) (w 0xde02f80170a9a 0x7402f80d10e95 0xdc3c580170ec2 0x7456d878c803b)) (q (w 0x17c3a580370f16 0x29d200ec0170ec2 0x743c6804b0a62 0x1e64316818700be) (w 0x7402587910be2 0x7403480be806f 0x15fc0da404b806e 0x1dd415789710bd6)))))) (q (q (q (q (q (w 0x11ec71d8353042a 0x17c26080450096 0xed401b80170ec2 0x2ad43c7404b8c1e) (w 0x1d2c3c585590766 0x1e4c00b876100be 0x1e643168037003a 0xaa4157401d8096)) (q (w 0x18b400e847b0bd2 0x1e6400b803700be 0x7340eb40178096 0x142d68517149e) (w 0x174c239874a803b 0x1e4c186842b0f1e 0x1e443c5855b003a 0x7600b819b000a))) (q (q (w 0x87c01bc88f08e1 0x15fc08f89370eea 0x35843c4860d0076 0xb5c28982db095a) (w 0x2ec4272814b128a 0x1e3c1b28a9f029e 0x11f4237874b056a 0x1e4400b86e3003a)) (q (w 0x144a00ec19b000a 0x14e44be404b88e2 0x133c26984d719e2 0x53c4d285130966) (w 0x1b8c3c5841f0492 0x17e3a580050f22 0x15443c7809b0a85 0x16b428b805f09e6)))) (q (q (q (w 0x743b080050f22 0x147c478856a80bf 0x692034c6e30afe 0x12b4034860d05ae) (w 0xda40a7889d1632 0x99427284e30296 0x1e3c3a587910dc6 0x1e4c2378365000a)) (q (w 0x123c4d2405f80be 0x143c88923083e 0x17e3a5805f0f16 0x15fc3068bc50aed) (w 0x2c841fe8811095a 0x145c6c5842b126a 0x994363835b0b5a 0x1e44552878f0dc6))) (q (q (w 0x11cc1b2878b000a 0x743b0805f08fa 0x1e5400289e4803b 0x17d43ca401d803a) (w 0x1a62ce839680bf 0x3e205fc047061d 0x194a068c4c104ae 0x25401f40f78856)) (q (w 0x10ac223844906a6 0x3e61e585fa812b 0x172208cc13108ad 0x5e6512897b13da) (w 0x10220c3c14f0ea9 0x55c15e41b599ae 0x1bb404480eb090a 0xe1433e838f0cc6))))) (q (q (q (q (w 0x300419888dd047a 0xb6412f88d117f6 0xba459f851482af 0x4ca0dbc6ed08e2) (w 0x107c3d7802108fa 0x5043dd85150542 0x6dc07e8b2b0212 0x90c120832d0ed6)) (q (w 0xb6412f807d15a2 0x1e8417c879105f6 0x141c2848bc68267 0x18ac2ca81330672) (w 0x55c17b82fb0862 0xb645368ad109b2 0x4ce22884cf0f42 0x7ac28e834707c9))) (q (q (w 0x1a5c34a86910646 0xd1c28e41578dda 0x19dc1f2832b03d6 0x494075867b0cfa) (w 0x58c0ab8b65057a 0x17dc08082d90dda 0x30041998331047a 0x3ae46882d904be)) (q (w 0x1aec1fc89c10979 0xf4c166832b071e 0x165431584cf12ba 0x241c20f81f70b9e) (w 0x4cc22b41258dda 0x4dc50b87c50146 0xb6412f807d0542 0x1e440a78755028a)))) (q (q (q (w 0xa3c15c80eb05f2 0xbdc46881250f5e 0xbfc3ea82fb05fa 0xb6412f81010572) (w 0x7aa080c0eb065a 0xe7c19e86890282 0x14b40bb81fb0312 0x19465585950162)) (q (w 0x1dac3c886ed0c56 0x12e5a3804a80cb 0x19667880650f9d 0x58c03284cf0095) (w 0x40419c88f10486 0xb6412f86ed0bae 0xbec17e82f711a2 0x3ac17f87d505f2))) (q (q (w 0x35ec113404b8572 0x9fa032c2530462 0xc0c1cb40eb993e 0x2c41dc805a8203) (w 0x16e0f081df01e6 0x4963b588170f9d 0x14ac22d85a10749 0x13f2099c35d06c6)) (q (w 0x369c08f815d0b1e 0x175a08fc2eb0536 0x4b408c413785d6 0x50621788a08233) (w 0x16540c88b130ed5 0x306418a8cf10fa2 0x30fc47b81a482af 0xbac62e877f078a)))))))) (q (q (q (q (q (q (w 0x21cc3aa82d7029e 0xa640518139016e 0x48c01887c502ae 0xc5460c85b70162) (w 0x2de376849d04a6 0x2a745d882db153d 0x32cc03c876b0eaa 0x16dc2dc86410162)) (q (w 0x12c3bf86ed0b2a 0x4e60ae84fc80f3 0xccc3b582d71b4e 0x12c3bf814f1762) (w 0x1d5414e813e82af 0x1e431582f702ae 0x1e84025877f049a 0x369c2ad4189816e))) (q (q (w 0x1b4c2be85ff189a 0x312c2a28375080a 0x19040c48517138e 0x1dfc03c862b0636) (w 0x2dc3d080550096 0x5744818a948313 0x18ac0d182f7050e 0x90c3bf824d00f2)) (q (w 0x5dc05b87a10096 0x1e60c481910ed6 0x90c16b8c270345 0x5dc0c8876b152a) (w 0x55c3aa829d027e 0x70c025828d0efe 0x188430f87a10816 0x1e417b83150c82)))) (q (q (q (w 0x133c1268952816f 0x2dc03c8cd30f8a 0x1e841298952827f 0x133c09f877f0096) (w 0x2dc03c8cd30f8a 0x5dc1f4877e827f 0x12a20abc1910ed6 0x2c6419c88f10206)) (q (w 0x133c3768243174a 0x6443b5817700f2 0xa743aa814f04b2 0x144a081c13f02ae) (w 0x40c1218bb10a7a 0x55c14e8755029e 0x1bb40c8876b027e 0xa62081c079099e))) (q (q (w 0x12c3bf824d127a 0x1e466987c5099e 0x2e9a09fc103016e 0x94c14c83a91896) (w 0x2dc081813f0f42 0x1e603c8cd3034e 0x331205bc13d035d 0x40e1628c1903c2)) (q (w 0x101c20288a50639 0x11f404a413f8ae6 0xd0c243869a82af 0x5a40b58437071a) (w 0xd3420f88370a3a 0x27c405a87ba82d7 0x77c4f84189895a 0xd420d2c60d1112))))) (q (q (q (q (w 0x47c19341af8792 0x37e404b890c823f 0x47e17582c5023e 0xb6c2e886330a29) (w 0x53c5d88a9f05ae 0x27469841b78486 0x52408c833283af 0x304410b852c83ef)) (q (w 0x2eb45e782cd071e 0x6b429642058662 0xa44051817708ae 0x7dc10282f70526) (w 0x1f3c53b86ed1082 0x85c09a41f780f2 0x2eb41f58149029a 0x190429683330662))) (q (q (w 0x1341e7817705ee 0xa743e781f70f8a 0x13653b86ed00f2 0xb6c28981ad1539) (w 0x1bb45d88a9f05ee 0x87414241ad829e 0x2be336838f015e 0x198c043810717f1)) (q (w 0x3cc57340af815e 0x2a8c14c80d70516 0x94c556846d1982 0x5dc62540d78176) (w 0x1b4c4da87ce81e7 0x175c1a983d90f5e 0x20f43188e0f04fa 0x25c215844d0682)))) (q (q (q (w 0x90c1ce876a83ef 0x1f3c2aa82370b86 0x14744d086d30672 0x183413e85d705ae) (w 0x20f45aa80250c62 0x1134224834108de 0x33a43aa814f012e 0x10ac02a81f70f8a)) (q (w 0x1dac0b7897883ef 0x13245c489f1035a 0x26dc290420583ee 0x1d5467183410423) (w 0x7dc2648b89040a 0x13245c48210840b 0x2b8c2f0421183ee 0x2a4426c800f0a36))) (q (q (w 0x1ebc1a5895d180a 0x8441a0844b08fa 0x10ac37686570ed6 0x27c40f484c91712) (w 0x7dc2568d970c1e 0x1dac73f87908423 0x8443aa81ad0342 0x2e244f882050f8a)) (q (w 0x6862ae81f70992 0x5bc17b81250f21 0x2434161811f1022 0x10ac0d087a1049e) (w 0x243208fc1f713e2 0x175c2c081258ff2 0x4208fc11f0fa2 0x47c008c7d50c5e)))))) (q (q (q (q (w 0x1eea08fc09700aa 0x8ca0d0c11f0872 0x6b43d041f7853a 0x1dac360826b10e6) (w 0x324051806b00f2 0x1f40478755029e 0xb5c0498d60840b 0xbdc18a83330bae)) (q (w 0x12b4102829b0526 0x324051824d0342 0x1f40478755029e 0x11c2033c24d00ce) (w 0x27445e0816711c6 0x15fc6b084fd0486 0x9ac15a860d0132 0x68425d84ad0dda))) (q (q (w 0x1eec033879100fa 0x3263b58055023e 0x4e61388d610271 0xb5c1758ba30f41) (w 0x2e940a78a2682cf 0x57404c87551762 0x3240b382710272 0x1f40d084ad0ed6)) (q (w 0x1d52064c0670f22 0xcc40a782371216 0xbe406481770666 0x9ac134824513ce) (w 0x18c430687a105ae 0x684256834d0f5e 0x1f403387910876 0x175a09cc11f0f76)))) (q (q (q (w 0x59e1758b890b1e 0xbe464f8bff0b79 0x12ec37687a113ce 0x19c3c8843b0a3e) (w 0x1f40d0811f0f76 0x1a033c1390afe 0x1d540a780cd11e2 0x324138819b054e)) (q (w 0x147c0ae8067049e 0xd3409c857f02ce 0x68425c84bb0876 0x4403e811f0f76) (w 0x154008406780aa 0x7c45e684a88023 0x53c53b8333066e 0xae41278d310eaa))) (q (q (w 0x1eec03382590dda 0x6142de40c9823e 0x33ac19987cf05ba 0x1d540f789d5029e) (w 0x9dc0dc8d3102ba 0xa0413f80670dda 0x1e841a687af0bae 0x1eec00887910192)) (w 0x64c251023e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2089179),(3,2804229382568962916361),(7,33551713348435372535021572),(8,139652607942746),(9,1035920276963319847),(10,8191322758109136994457),(11,16711598134),(12,17047691390),(13,16711630906),(14,1148537216286769206),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(22,414377898989232149),(24,77077839584549566758142111),(25,140753260683445),(26,819754099503464500),(27,2988611256011978932228),(31,13691617436),(34,2040042),(35,222656339492894),(36,1153061707239088311),(37,119852807708725),(38,42373564384078554352478014043463524412),(42,16711893082),(43,1148520721666203814),(44,17115717217562199128280423213805281284),(45,1058457525413044379),(46,2250741488115928735752),(47,128655075008566),(48,124259244089522),(49,32946696986758552165384196),(50,8818602117611753234607),(51,119858915352666),(52,1765472084005863454),(55,1765480880367058974),(59,23576857594774246886965257),(60,1148544913203716186),(64,50583239368729),(67,1243022086335823893),(68,1243039678521868309),(69,2988651789509210767364),(74,990910679573143724),(77,13355409495),(80,17047691323),(82,1751943139691847705),(83,1053934679030054965),(84,8560118007651766681736),(86,1252030385236410391),(87,2251560415268433628942405254447125),(88,13825851550),(90,3394583744670895194116),(91,9408893442512773333151),(94,16711639221),(95,38084041293694983679098910),(99,414381199335825429),(100,539798683357377774704833110078),(103,1058472919515340958),(104,129207314849979),(105,1121517817478733993),(106,1148549312391217351),(107,69823657405502943036629145),(110,8154433775211216699540),(111,22972247142537890613100548),(113,3173191286739758678039),(114,8781690619463602692265),(115,128653061865505),(116,1270046982769172501),(117,59377789100067),(119,252566063848074814473103458308),(121,1148547113099509799),(122,382835107867885588),(123,120960776315061),(124,544506620284173751082746941143602948423706),(127,70126220951341723100446919),(128,1765453939111026734),(129,77077802709075818184138935),(130,8043636193531093532724),(135,136903896236219),(136,140753260740795),(138,17047683198),(139,4685936917166730944516),(140,5838987295),(142,11073847364),(143,119861063098458),(146,102816485113964),(148,4026925087),(149,74962182506741866738270393),(153,3800452665382795665412),(154,23576857594774246886965252),(155,15705022645),(159,4766928346623489481426420320657589),(160,1058472920455012533),(161,5172564157784234783722895148695702),(163,124258908332213),(165,51683153649689),(168,10805821596),(169,10805821592),(170,17047691355),(171,990909029500158105),(172,1053968765165486142),(176,7248125987),(178,70125556755956282309288089),(179,15906349237),(181,46734143561732),(182,10773132750418941878306),(185,32644465495822800659955716),(186,9408961000357152104550),(188,7248470095),(190,77077544369090394806665369),(193,6912598051),(195,119856968712225),(196,547235390167392393257994698756),(197,10847144907794660253730),(199,31133308234814762579714052),(201,210472778704296257388619669508),(204,112712425496743),(206,495420700639854596),(207,1153041365602893980),(210,71939794188736249976029371),(211,14967029935),(212,876623),(214,9408821311792621101081),(215,11953913544313083043906),(216,77380661416341573411201237),(217,6107602975),(218,8818597632155879694519),(219,32438344687620),(221,1071985919098519717),(222,252565158334463871949644275778),(224,828761849185239193),(225,1153061708111863994),(226,128106460676233),(227,12027664488512367419461),(228,117659958558774),(230,100067035119783),(233,61028331651104),(235,7859159751647963717785),(236,1058472920119468215),(237,9408686257138100986029),(238,6107603021),(241,8523413693780588945577),(242,128654538793125),(243,990909030104334517),(245,213312570884100),(246,118761551593625),(249,7382630445),(250,8781690634857973473449),(251,8486470648443740422297),(252,855787295844221087),(253,23576045938032805247467550),(255,71939794188730202729193658),(256,6174761039),(257,17249017947),(259,127008023060633),(261,3431459219519920537604),(262,8707822572877443842212),(265,6912663599),(268,990910129817362633),(272,1040435979809530006),(273,121510330695877),(277,8117526769666905809044),(278,9445881512302566924471),(282,120960574849205),(284,60479515263009),(285,8633886957998994792469),(287,3020234790),(290,103916332425365),(291,11879694508),(292,6107537433),(293,74960116246199239473037460),(301,1148521271623303327),(304,126456320278619),(306,6107619398),(310,999917328869679127),(311,1040449724912951449),(314,1148549312391405783),(316,139650460467263),(324,64382716246792943017574548),(331,31132717844420014532444164),(335,69521167552044520039841816),(338,25390246396262582323478532),(345,1765472084140286012),(353,855786745685713044),(354,1148521271623344298),(358,1747438439814627332),(362,855786745484361879),(367,9408663734191960432790),(371,7527113854721228750996),(372,1769956437951479812),(378,1058472920119435445),(389,69825297047599),(390,56630956449865),(393,1783467236833591300),(395,1153061708313059515),(398,846779546430947482),(400,14499627259835474739204),(404,1765463285496799278),(405,1805985234970443780),(414,7248601167),(415,25390246355721388376129540),(427,117110471647353),(434,117659958763574),(438,12027664488512367419458),(439,12027736546106405347394),(440,1053934681982844988),(449,414377900398682183),(450,220457316237342),(452,224855362748446),(455,213860246470686),(457,217708537167902),(458,8523395679382683639831),(459,215509513912350),(461,38386272807153680855040004),(465,8560262140983932141704),(467,71939794188743396264575143),(469,900818887225425972),(471,17180303396),(475,1071985919098577069),(480,24181320626191946492477473),(483,959370087005331609),(484,6308864069),(488,7382605893),(491,1712331),(494,213859441065988),(495,846779546229661850),(496,6912786479),(498,218257487577092),(505,56628540252201),(506,1486240109874995269),(507,7859159751647963676825),(509,216058464321540),(510,267423461452478865697897938948),(511,128656283115592),(512,140753193312413),(513,102264782675992),(525,5167980614),(528,14027440332),(529,215511728971806),(530,14027423944),(538,8523481119),(545,631421359829732681397136998572),(551,2878034376010619912196),(553,8744752085973725454484),(556,14362820694),(558,8597223194671640666265),(560,569483248557709473859642834972),(561,69822882502625414641688712),(564,33550864685601497127567384),(568,2988579729715075710980),(577,1035937875659374686),(579,1769965786551910404),(586,33248338073791506862538756),(587,15906177189),(589,761933),(592,31133049908326391303356420),(593,213860246544406),(594,382843905034723356),(595,1148539415243096220),(596,22971841336692315527544836),(597,32643875163974297610076188),(607,3136270780843537145860),(609,59379332587548),(614,954873079548182612),(625,56630956449871),(626,50033617788953),(627,8781708649257959547050),(628,69826371051551),(631,8670960626972329730231),(634,4058765624262082699268),(637,77380661353286779440382120),(638,128657490919460),(639,382843905034723349),(641,1053959973971681366),(657,7248265261),(660,614088083142954120394057121942),(665,1053952274168889436),(666,507949),(668,2878034376010418585604),(671,116560715538516),(672,140203236450487),(675,954873078474309716),(676,1153051261610393804),(677,117659824545844),(691,1153061708111732919),(693,255039224950473182868653965316),(694,900818891721900084),(701,959370087072440498),(707,216059739545604),(724,69825901346863),(725,17047568602),(728,188182603630526434778720468996),(747,1917114),(750,837768498012176422),(752,38085258972482823352860702),(755,23576341126473680117112836),(792,129757137559733),(795,876612),(796,33249260460524893710303236),(797,102266795941942),(798,1148544912935313583),(799,32644465468803402388701188),(800,140201558532279),(801,1247538881176502276),(803,3252489),(805,77077544364585695667667097),(806,128656282968136),(808,77682228725395536786112665),(810,1819523525804507194),(811,6936791018366443921556),(813,990910129816936596),(814,1751969531393949754),(815,1769983929903431738),(818,140203773485214),(819,3252501),(821,3350805),(823,1148547111958536367),(825,6308888605),(826,3350807),(827,3186971),(828,3219739),(832,1148536116775346377),(834,8744603467186022187156),(835,9482621866514494857369),(836,3186983),(840,3186987),(841,3219755),(846,56628808704041),(848,3219781),(850,3187015),(852,3252551),(855,3187019),(856,3219787),(857,3318091),(858,140753260683451),(859,959367338091905177),(860,3219805),(862,614087780394927324580592025752),(863,999917878962176153),(864,8486524692189158899862),(865,14352026299393808851010),(866,6107602964),(872,120960776315033),(873,1148547663124029642),(878,128657222787158),(889,88859848086236092325756962),(900,17181794485),(910,102264782405665),(922,981897980142665818),(992,69826371108944),(1009,972894631594852505),(1016,15906726044),(1018,140204444598462),(1019,140204444598494),(1023,837761893560393765),(1029,130307900022971),(1032,129208120131762),(1034,51682885427225),(1035,56629010030633),(1036,6174711881),(1038,102266662019124),(1044,1613860),(1046,17181548747),(1051,5704851492),(1053,968391031363518614),(1057,1040449725718405270),(1058,434181),(1059,1474565),(1060,5),(1061,60480052387913),(1066,968391031161823382),(1067,696325),(1071,104466155479194),(1073,8117540287063797637321),(1077,7382859823),(1081,1148521271623344282),(1084,8523669574),(1085,8523472958),(1087,3557007380),(1090,1245189),(1093,6308831264),(1094,61029204082720),(1095,434221),(1102,50583642497056),(1103,1071983720075411495),(1105,128654941085748),(1115,56631157776457),(1123,8781690634857973596329),(1124,6107603012),(1137,3691380767),(1138,5838921759),(1139,1677901844),(1141,7382859849),(1147,29139004497942),(1149,12617162820),(1150,4026925081),(1154,7248388169),(1155,7248355376),(1158,102816485245076),(1159,7248453709),(1160,128658297209010),(1161,128654940790836),(1162,3959873558),(1163,1062970465654128672),(1167,119858848063540),(1169,6308831257),(1170,129757136535600),(1173,876580),(1177,50033618231376),(1178,50583642497097),(1179,7382859817),(1181,4161241113),(1186,6308986905),(1187,3557105684),(1189,139653681676340),(1190,1148544913472209071),(1191,2751774728),(1198,6308986953),(1199,120953729032254),(1200,46732801245209),(1203,15168323771),(1204,129208120131771),(1208,7248191529),(1209,972894631593680932),(1210,959370086871089316),(1211,140754602672239),(1213,7248535631),(1216,463901001410486308),(1219,124258908332215),(1221,6107619350),(1222,140753260740789),(1227,1613932),(1235,6174613529),(1236,846776247694557292),(1239,999917878962200774),(1245,69826371108919),(1249,5704851526),(1253,1148520721598955670),(1255,140203706269759),(1256,7248412713),(1258,368676),(1260,1153042465181704379),(1264,981894675970039877),(1267,3959873574),(1271,5839118368),(1272,14832804012),(1273,1035946124144730280),(1274,15906717853),(1275,8523251547150365376681),(1276,1071985919098437741),(1277,105015844110507),(1278,8523538454),(1281,59929088270356),(1283,128657088274516),(1286,104466155479210),(1291,60755311598650549368701076),(1292,128657088421972),(1296,8670825501939333480623),(1298,7449796687),(1304,1058450378587521197),(1305,140753260478620),(1306,128657088569428),(1308,8154316667875466035357),(1310,1071985919434211494),(1319,74962182506741867878875302),(1321,15168348341),(1327,756688307530367000),(1333,9408902456310104449197),(1334,139652608213087),(1338,7822239241351279116342),(1339,696397),(1351,1022421581367271574),(1352,7248355369),(1354,4161241129),(1358,7382630441),(1359,4026867737),(1362,51683154042953),(1363,8117535783464170193049),(1368,972894631593680937),(1371,6107603017),(1373,15906439365),(1380,901197),(1396,8523364151435908554902),(1406,98966247473185),(1407,128658296324164),(1409,3691372576),(1412,1751929943874535447),(1416,34636696854536),(1420,6308864032),(1427,6308986957),(1428,50583239565341),(1429,5704687645),(1438,918837140468826260),(1443,6308470805),(1449,7315496992),(1451,60480052076579),(1454,69822209974304),(1456,7181082665),(1464,9408839380075791401135),(1465,1148544913002586302),(1467,14026506272),(1471,8744810636617776013466),(1472,14965989446),(1473,50033483751449),(1475,139653681234011),(1476,13691756725),(1479,1071985919098437788),(1487,1153061708111863998),(1490,2751774756),(1496,4161085465),(1498,50582903824409),(1499,8523276326),(1500,1062978720179380399),(1502,129208120172722),(1505,6375710757),(1506,103915862737067),(1507,60479314198591),(1514,4161142813),(1519,14647174204573161676866),(1520,1486237360290619461),(1522,1153021022355955860),(1526,50033617985561),(1529,342297763620593673),(1533,4161183773),(1535,4161118245),(1538,7382573097),(1542,59928820023328),(1545,32988905922595),(1548,1148548761762881719),(1549,12819243180),(1556,9408807852129016660127),(1560,968391031027605652),(1568,7248601135),(1570,7315234848),(1573,1148547113099509926),(1575,12685025454),(1580,128657222492246),(1582,13691756731),(1584,51682885541955),(1585,117660227166294),(1587,128657222639702),(1589,6308929565),(1591,884741),(1602,6912704559),(1606,128654940938292),(1615,7248076835),(1616,8523224525002509721750),(1617,140203773452446),(1620,855784546662473897),(1621,1148547112495603902),(1624,1040432131384615062),(1625,1040435979809628329),(1626,122060220711095),(1634,140202699579566),(1641,1148544913539522743),(1645,9408879927317589729454),(1649,968391031027835033),(1652,990910129817165977),(1653,9408897951063156121801),(1656,1148547113099706558),(1657,8117526774614707372085),(1664,129757137699003),(1667,139654621659356),(1669,1053934678895403045),(1677,1062978719843868847),(1679,118211325837463),(1687,954862088324022309),(1688,6936791021115222990996),(1689,128655343255610),(1695,139654621249656),(1703,824258248618221716),(1706,824258248953856148),(1712,129207381754012),(1714,1053952274168889438),(1715,128657088282692),(1717,128658296529007),(1723,116011228913830),(1726,8486466146493447602262),(1729,128653062037528),(1743,8634040080386325463095),(1744,8486186877131156021303),(1745,8486466144292410540126),(1749,579387977797812130688010534940),(1758,6715425583129563029556),(1768,8486403096098664415304),(1771,116561655005265),(1775,614084758301793266685036757173),(1778,140201558532283),(1782,116560715833428),(1788,11476992165),(1799,129757137698997),(1807,382823562458898454),(1809,9740241199025571037208),(1813,837769596450103320),(1816,34088820318256),(1819,98530627521421809893826589),(1820,128656283263048),(1825,7527113854720624263253),(1837,60479515377712),(1841,77077655112609079869554862),(1855,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2107574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d541538a1713c1 0xb5c1998145029e 0x19c14080a30192 0x32608f87bb0f22) (w 0x197c39a83eb072d 0x183c2ae825b03c2 0x24340ae84fd0f42 0x4143d0824f05d6)) (q (w 0xbdc17c83010606 0x336008806704b2 0x1e4406680c911f5 0x190a082c11f0f76) (w 0xcc40a780870482 0x12ec08282d70666 0x32421b843b0972 0x9643768791019a))) (q (q (w 0xcca064c11f0f76 0x57428f804d030e 0xa6c13982d71aaa 0x47c3dd8067049a) (w 0x108a066c0110192 0x5dc296815b07f6 0xbdc15d82fd0522 0x14843d08349019a)) (q (w 0x1f3c0ae827305d6 0x93403c8d550536 0x47c3dd86ed0192 0x147a064c01100ce) (w 0x9cc0ae82d7009a 0x1eec033829d1a9e 0x136008824d023e 0xb5c4868df90589)))) (q (q (q (w 0x19c0d68a9f0f42 0x1d54064876b0022 0x71406d404d809a 0x16b46258a4f0a8a) (w 0x1d543e781450a2e 0x1a740bb80a3066e 0x279c48a82f9035a 0x15403387a10bae)) (q (w 0x1dac02687910486 0x27e2066c0110192 0x13f428f85170b5a 0x5fc3e780111bf2) (w 0x334486815d0346 0x3243b5824300ce 0xb32008c04d0f22 0x317419c83c5029a))) (q (q (w 0xc041cb404d85ae 0xb340678bfb0246 0x105c20f841d0f5e 0x19e008877f0dda) (w 0x1f141ad8b8119e1 0x33c67585430632 0x1dfc02587a10aa2 0x32628b85ad0022)) (q (w 0x1434339849b0599 0x126c1a583d4819b 0xbdc5fd82cd03d6 0x1ebc06684cf19e2) (w 0x223c37680670192 0x12c32f865d0fa2 0x1e4430780110efe 0x41c0f540c980f2))))) (q (q (q (q (w 0x5a44b8894704ba 0x15fc1fa851c820b 0x3241d886d3019a 0x223c03c879100ce) (w 0x1954359865f0fa2 0x12c32e81050ed6 0x1bb4008877f0c1e 0x3064140879080cf)) (q (w 0x1e84267812f0262 0x326008877f0096 0x143c166810910fd 0x199406481079632) (w 0xcf41cb81230292 0x197c3e8888f1882 0x1dfc307804b0cba 0x19c3e786ed0022))) (q (q (w 0x14ac1948510823f 0xce415981090b8e 0x2fec0a6825f190a 0x1f3c08f81eb05c6) (w 0x1bb432e865f00ce 0x183c008877f0096 0x165456482cc80cf 0x1bb409880c917f6)) (q (w 0x426008877f111e 0x9fa08fc59d10d5 0x30640c58791139e 0xfd42af85950b2e) (w 0x1a4c358868f03aa 0x12c3d08397008e 0x58c5b08637111e 0x25ec267811f0a3e)))) (q (q (q (w 0x443bf80670b02 0x7541fa855e825f 0x4242ca86910d5e 0x223c025812f0192) (w 0x47c28f81630c6e 0x443bf80670b02 0x7545f0855e8193 0x97a084c6910d5e)) (q (w 0x443bf82e3168e 0x4c61e48636825f 0x1e42e288e30f21 0x165c0a487cf0a26) (w 0xb340d48109071e 0x47c064812f0262 0x18dc2c0851f02c6 0x12c376888f00ce))) (q (q (w 0x2d1a033c0110efe 0xb8c5fd825f0c2a 0x441d7877e80f3 0x32602a80670c5e) (w 0x1dfc44786ed0311 0x164440586090022 0x443bf804b0f42 0x154033862f0b56)) (q (w 0x2d42568d068213 0x1ad43dd411f82c6 0x3240b18109023e 0x1e84376888f0c5e) (w 0x1dfc03385ab0096 0x252008c0550022 0x643f0404b93e2 0x15600d87a68033)))))) (q (q (q (q (q (w 0xce458182e10269 0x18b411640958a72 0x2400582628193 0x52418483328213) (w 0x4be0aa8010823f 0xa8c087819100ae 0x4e6087812e8263 0x32631681110191)) (q (w 0x4c606981310272 0x5fe2b480ed05a5 0x61e08782030021 0x43c008831502a9) (w 0x67e51c819e8313 0x440c48b9f02a9 0x17620d0c187021e 0x94c16a856f00ea))) (q (q (w 0xc4403241a38532 0x65c0c481a280cb 0x684098825300ca 0x43c3fa812e80cb) (w 0x122032c0650312 0x19402240498c5a 0x1da460287ac80cb 0x1ad40d881b48263)) (q (w 0x18b43fa80490192 0x326097831500ca 0x2dc17681db0161 0x1244f886b5081e) (w 0x94c064862d0fea 0x126097831500ca 0x12402284c109dd 0x344097404980ca)))) (q (q (q (w 0x19431686b480cb 0xf9c1ed857880cb 0x3262ea817e816f 0x4e2068c065030d) (w 0x139c6f2417f80ca 0x4bc31287f70592 0x19440580c9021e 0x37920c3c7f101a2)) (q (w 0xb440aa81898b66 0x444089880b0aca 0x440c387f101a2 0x36820c3c065021e) (w 0x1d9a0bac7c702ea 0x1d7a0d0c8170986 0x5c0ba81a1102e 0x133c17b80fd0afe))) (q (q (w 0x159409c84fb0fee 0x67c2ec842f05a6 0x124089810f030e 0x2f440587f10192) (w 0x194068811101a6 0xb601684388193 0x5c01683f30ecd 0x18b40c48626805b)) (q (w 0x43c2678a6d0fee 0xb5c01640d180ca 0xb6097862d0c0e 0x16544bb82c1016d) (w 0x44430385491b7a 0xb448f80190c5a 0x32405e80490bb6 0x1522016c065021e))))) (q (q (q (q (w 0x18b40ba86d3105a 0x12400b802d02fe 0x3440648065021e 0xb61018110802f) (w 0x43c008801701a6 0x12b4016401780ca 0x1940878011002e 0x62413a8626802f)) (q (w 0x5c0aa862d062e 0x114032810f0022 0x5c2fc801a802f 0x19a016c00500ce) (w 0x282022c0050bf2 0x5e00b801b005a 0x113a00dc5d50381 0x14033402d829a))) (q (q (w 0x19600b81148093 0x16e2bb805b0ae9 0x7e2050c2130c71 0x187c51040b784ae) (w 0x3fc2a140bd998a 0x561b980148193 0x10ac04b80dd01ed 0x34e28b837c81a3)) (q (w 0x156a06ec0170aad 0x5c2aa40ff802e 0x45600b87d8821f 0x122a097c0170eb5) (w 0x5c3e54139802e 0x5d600b848882ab 0x1e5a0bfc0170f69 0x5c3ee4187802e)))) (q (q (q (w 0x67e00b862e8313 0xada0d0c0170ee1 0x5c15a41a3802e 0x4ae00b812a8353) (w 0x377a0d6c0171a7d 0x5c35e41b1802e 0x6e600b8528836b 0x15200bc0170495)) (q (w 0x17bc0c441c18be6 0x2a460d89f6838b 0x2a60c8825508c6 0x2a20eac2551941) (w 0x752054c0210aa2 0x17d403341d58176 0x132410c4005800a 0x75615081d480cf))) (q (q (w 0xb9a00ac4f70029 0x2c2d841e1807a 0x6f619d81bc8017 0x1282004c0090325) (w 0x31bc19040ab8156 0x6000833e8327 0x42014c0290339 0x10b4008419d8852)) (q (w 0x7c61dd801083df 0x420fcc4ed0021 0x13c40084203877a 0x8462628010840b) (w 0x4210ac4c10021 0x131c00840f181e2 0x3ee24680fa8023 0xf0a10bc48d077d))))))) (q (q (q (q (q (q (w 0x12342804219891a 0xa60158028844b 0xae2e583cd0b9d 0xb2113c9130091) (w 0x8b620f8513154a 0x135c26984b300ed 0xf445f9888b0a2a 0x7cc54e838b070e)) (q (w 0x7ce20f85cf047a 0x2d4c117c4b30a71 0xf4471142318a2a 0x191c118802d029e) (w 0xd8411684d70726 0x17242e7823d03e6 0x1d220f9c41f153a 0x215426787791246))) (q (q (w 0x241a119c46d1076 0x92e1c7823783d6 0x317402585910349 0x1a04033846f1bca) (w 0xfec0c1838884cf 0x9a61b686a70d5a 0x31744d782750349 0x8020d2c06708de)) (q (w 0x1df40d2877b095e 0xcf41b58de50afe 0x89c3c0804907d6 0x6cc134427186b6) (w 0x9a625784370692 0x379402585910349 0x9a43bd846f0d02 0x89c3c086e10efa)))) (q (q (q (w 0x1ddc3bc827106b6 0x1dd20d2c0490bf2 0x18ac60c82f70502 0x9c602485f90eee) (w 0x19e435880e901f1 0x6cc2678423070a 0x9c421b8349069e 0x99c3bd86c5095e)) (q (w 0x14ac1f085950b42 0x183c4c5877d034a 0x1ddc113855d0f02 0x9d63bc80490bf2) (w 0x12bc0d9894501c5 0x1243be82670ef6 0x89c3c085a30b42 0x108c0b083fa81c7))) (q (q (w 0x6cc63585c108e2 0x9941b485a31266 0x16342e080cc82c3 0xe3c35081af0a3a) (w 0x3362d185a10846 0x334093812d1119 0x38c132836902c2 0x17e43bb87810dc2)) (q (w 0xf92071c7790092 0x14bc0c284370692 0x99c0d287750ef6 0x13442478c190726) (w 0x38c26784d70a96 0x1e0437085a10b46 0x1242fc8777044e 0x272c3ba40e38ef2))))) (q (q (q (q (w 0x5dc0d284d1031e 0x1e04370852d0a56 0x61602485f90eee 0x28c0c2859501c5) (w 0x163403b40e384ea 0x8b43398149120e 0x15b20c2c41f1116 0x133c247846708e6)) (q (w 0xd6c20d838b030a 0x168420f83810466 0x10ac37081f30b46 0xc343be8ab70ef6) (w 0x616024878101c6 0x128c1168673046d 0x3041388775099e 0x16843be81850146))) (q (q (w 0x7cc186841f0b2a 0x1e04370804901c6 0x19cc0a4824a81c7 0x61620f888b045a) (w 0x1ab20d2cbd5046d 0x21e1b780870cd6 0x12542f0821f12bd 0x183c132835f07fa)) (q (w 0x107c3398049154a 0x222c0a4895d095a 0x1df4048865a835f 0x53c3bd8749035e) (w 0x257444584ad095e 0x157429386e10092 0x346c5e2409181c6 0x1782113c5770c1a)))) (q (q (q (w 0x8b648388eb047a 0x89c256864b0ad9 0x346c2d6842700c2 0x1dea113c0e30a2e) (w 0x8b42bf8227156e 0x135c269854b19e2 0x183c2ae8091099e 0xe0407185270092)) (q (w 0x13d417480688123 0x1a62c28583029a 0x23aa113c4b1045d 0x244a117c63f0b36) (w 0x8ba048c0490122 0x2b2117c41f0ce6 0xfb41b786ad0cea 0x150c04d877c815b))) (q (q (w 0x12428b85ad19d6 0x244c07180910ef2 0x328c44f42338092 0x2e605180b90506) (w 0xd423b845d08d6 0x152c1bb85410eea 0x1de41198551099e 0x2ba211bc0e30122)) (q (w 0x11dc22e80b9085e 0xddc2a08775006a 0x2443bc82330aa2 0xfec353403581c6) (w 0x2e6132841706de 0x2a740f58a250d85 0x99405c867313a2 0x4a447e8b088173)))))) (q (q (q (q (q (w 0xc5416782d7009a 0x16c1d3827b04aa 0x14742fc857f0eee 0x2e940af80b918c2) (w 0x16b46258177047e 0xd6c2fa87830a2e 0xd43be898b04ca 0x15443af8243046e)) (q (w 0x12404887790466 0xd607185270dc2 0x383c5298039094d 0x101c65583b913f6) (w 0x145c2d685770da6 0x85c0cc8d76809b 0x1242ec804d0c82 0x16b42bb86d3049a))) (q (q (w 0x16c42f404d8a2e 0x16b428b804d062a 0x2c202dc0350afe 0x2dcc315894d0062) (w 0x328400d403199a6 0x6e126829d0166 0x24cc63081490159 0x115c1328935113a)) (q (w 0x319c048c4d1018e 0x286413d8d670872 0x149c50c8049095e 0x12a2059c24d0062) (w 0x2c6462281b70296 0x39c3b7875906e2 0x319c44284d10b02 0x12421585d90036)))) (q (q (q (w 0x2cc12680311966 0x32d200dc03500b6 0x2ce3208cd306f2 0x6c05cc3150bad) (w 0x23c32b401b80b6 0x4e40ff844303ee 0x11b42338373080a 0x18ac3208c190182)) (q (w 0x65a02dccc5085e 0x30a406182930536 0x93402d86650c3a 0xe4221405b8ace) (w 0xc5430e840501f6 0x50c236813b0c82 0x109c04b80c100f6 0x934024856700b6))) (q (q (w 0x2ec43b7405b998a 0x175a047c5810eb2 0x160407340e39832 0x93421789108253) (w 0x15fc02d80e28273 0x2adc1ff40e3998a 0x9a4295413b9432 0x4ec1c085810fae)) (q (w 0x18209dca191092 0x16ec1f5813b0a32 0x12402d80e30b2a 0xd4228857f049a) (w 0x9ac03d40e38036 0xec1ed80fb0c1a 0x8a45068579042e 0x10bc06089f30532))))) (q (q (q (q (w 0x14c12680490b6a 0xee18d8ca9009e 0xd4071857f0272 0x2e4149404f8036) (w 0x14e024898b0146 0x16205cc24d053a 0x1d6409689ef06d2 0x162c04781290fae)) (q (w 0x99444285810b1a 0x2e4029829b1316 0x9340248c6709a2 0x6e00d804f006a) (w 0x65a029c5f50fad 0x353c14a80d90356 0x10e422b807d0146 0x62202cc29d049a))) (q (q (w 0x52409a4005800a 0x17bc00c408f829a 0x2e623e88628033 0x20206cc13d01f5) (w 0x30c0dc40818976 0x8140fc80b08187 0x20c501896081c7 0x9dc14d8df8825b)) (q (w 0x283442f806b04e6 0xf7c0f2413585d6 0x1400c4139863a 0x109c55340198312) (w 0xc605980308277 0x30416f8cc508d9 0x17d410a414384aa 0x6661ee81ea82bf)))) (q (q (q (w 0x4820d5c2030ae9 0x152046c0f1011a 0xd6c1d540558bf2 0x15d40f8803e81e3) (w 0x145c2d781aa836f 0x1be2d3806e8357 0x8620f2c5d50af5 0x33cc4a541f187b6)) (q (w 0x59c1ab89d90222 0x67c304860505ae 0x17c410a819d0c1e 0x11bc535804a82cf) (w 0x46c306419d998a 0x164c01f89f10892 0x12cc5e180768237 0x148428e84d716a6))) (q (q (w 0x168c0c280e70a66 0x22140f983610b2e 0x2bfc20f8387071a 0x7dc1ff851c83ef) (w 0x13440c741f78092 0x7e64648048831f 0x4020ffcbfb0549 0x135c1cb41018602)) (q (w 0x1f8a102c0630407 0xffc23e8289088a 0x87424a814501ce 0x9fc10280411606) (w 0x10ac25180a30202 0xb3417484ad0402 0x1dbc16b82e30c1a 0x15fc378894704be)))))))) (q (q (q (q (q (q (q (w 0x1dba020c58d0b16 0xb9434389e702f6 0x181c0448041006a 0xcc40a780e705ae) (w 0x15fc3ca83011606 0x1a641898667047a 0x162c2c686f10656 0xa4a020c1f91432)) (q (w 0x5a4038876f0542 0x21cc18a82530a42 0x38c416b80e71a66 0x22600d8331066e) (w 0x28c29082211a15 0xc43e484d108ae 0x34cc29682530fae 0xbdc17d821b043e))) (q (q (w 0x22611e801b0112 0x1e5402083011249 0x10611e857f0112 0x195a044c5a11095) (w 0x43c0e7410185e2 0x634627417b804a 0x94087817b0396 0x43e1a9822a804b)) (q (w 0x79a0bdc19f0c11 0x336c73141cb9576 0x1a040ed8de5198a 0x27c0768120839f) (w 0x93c12d8d6102a6 0x15402440ed85d6 0x64019819f01da 0x7940b781a881db)))) (q (q (q (w 0x554128806112ea 0x3b44f8860117da 0x67c0248187025e 0xfda076c0190066) (w 0xe412881d702e2 0xc3408a40399ac2 0x4be02488110243 0x32636985ad0191)) (q (w 0x5fc2158251025d 0x55401c8b89021e 0x338a01cc09d0cb6 0x260408a412f86aa) (w 0x9441fb881102ba 0x180434381a10486 0x67c07680390856 0x6600c8033030e))) (q (q (w 0x57c09b800502f5 0x67c01940058312 0x5c2076c0050073 0x27c13b82730536) (w 0x9343068d610b22 0xee01d805a822b 0x25d46fc82c500a9 0x12408a89f11cfe)) (q (w 0x64002824d01da 0x9345de803a80ab 0x554026812080b7 0x5fc0d6804900b6) (w 0x43e04e810e81db 0x3b408ac3530469 0xbac5c486010bfe 0x64002803300aa))))) (q (q (q (q (w 0x664cb81b0800b 0x6202ac5f100c9 0x66306857f0856 0x183400c84270395) (w 0x134426a87cc8033 0x5e0b7801681db 0x9da090c24f167a 0x4844f84017802e)) (q (w 0x2e1a090c5d70992 0x54e00c82150be2 0x55652f841f0e9d 0x48604b81210031) (w 0x484126801b1351 0x4860a98259012e 0xd6c132892b0f91 0x187430f81f10822))) (q (q (w 0xb0c5f2815d1bca 0x37420afc24f167a 0x175a0b7cd7d126a 0x1324212821502be) (w 0x54c090809d13e2 0x1324090812f0032 0x5d406841218032 0x54e128801681a3)) (q (w 0x5d604b815f93e2 0x144069417f8032 0x14606c80fb08da 0x34201cc0390241) (w 0x27c42c8817f00b6 0x34e01c81210032 0x134426b84690261 0x3413f801300c6)))) (q (q (q (w 0x36c00e851f0a42 0x2c417b807107d6 0x28c40ed81e102a2 0x132c10a84ad04b6) (w 0x9c1e380c503d2 0x1324097809d0202 0x10ac01c81211022 0x27c406983f702ba)) (q (w 0x12b4408816f0032 0x4041e3842b042a 0x1324069812f013a 0x4e00c812113e2) (w 0x175412780c902dd 0x40409780ff0026 0xe4069809d078e 0x27c426481210b22))) (q (q (w 0x4e00c84ad042a 0x251200cc16700c9 0x12b42f8875d01da 0x892013c17b042a) (w 0x119c03d8373027a 0x94400b80c11076 0x27c4215802708de 0x4c04b817b042a)) (q (w 0x10ac414844a802f 0x11f412883f702ba 0x4c00b8027813a 0xd4c0a985928073) (w 0x57c215860d089a 0x147a031c0970026 0x9dc0ae82590036 0xe40318097049a)))))) (q (q (q (q (q (w 0x9da00dc013004e 0x11341a08251023a 0x27c306857f0856 0xeda01cc01b1ac2) (w 0x18e127825b0cca 0x1c63a68bed0f3d 0x15e204fc1750071 0x10841eb80c58b66)) (q (w 0xdfc20280c48193 0x6d422083ac818b 0x25d40fe80c9018a 0x8c00b805b01ba) (w 0x27c1268e7f1022 0x27c4264842b0bfa 0x6c01980130072 0x1d72009c013004e))) (q (q (w 0x4dc00940179276 0x17cc38e83328037 0xbac13c82d7002e 0xbe403840178026) (w 0x1d5c1ad80f28047 0x11c4044838b04fe 0x5340168bf30e9e 0x8f4120814f0292)) (q (w 0x22141988333152a 0x9e1e280f7003a 0x269c44584d3044d 0x7418182f90f36) (w 0x1240a7833901ee 0x6c0138e2b110a 0x5c16b8b890992 0x100a00dc01305d6)))) (q (q (q (w 0x89a013c333029e 0x1e3c4a284e513de 0x221419c802306ca 0x19c0138e2b029e) (w 0xb5c00b80490036 0x5e0098b8905d6 0x1ea002c0190009 0x25c2ec80c100a2)) (q (w 0x109c12682f305d6 0x105426985128033 0x132408a80d08037 0x552011c0131712) (w 0x9436080a311ce 0x113403e824504d6 0xc403081f70682 0x109c033804f0032))) (q (q (w 0x93400280490046 0x13241758259002e 0x6ba00bc0131712 0x1b943c4879b0266) (w 0x11400cc04909a2 0x1417585d70aba 0x2e242648017021e 0x33a40248c630026)) (q (w 0x2e242648017000a 0x1132002c01305d6 0x1adc0ae842b1052 0x132400b809d000a) (w 0x3402002c0131712 0x4e35a80b90ca2 0x1ad200bc2a10151 0x59c0e24023833e))))) (q (q (q (q (w 0xd5c011c0650046 0x8e03280230382 0xd7c1fe812700d1 0x124552888b035e) (w 0x534259889c804b 0x99445b8024804f 0x9602480271316 0xda4016c19902e5)) (q (w 0x15fc123820c8067 0xedc0dd82bf0592 0x16b428b8cf1045a 0x183c293863d1022) (w 0x162c4824039800a 0x7cc21182e9008b 0x14540a680390f8e 0x1eb43e4888f083e))) (q (q (w 0x123c26884d709a6 0x1242fa8035099e 0xe60028023108e 0x13e47280cd0141) (w 0xa8406684e50e9d 0xa4c0bb81970a5a 0x94c18a82990cde 0x1ec41b4804f0f16)) (q (w 0x28c01287b312d2 0x12421982651316 0x1f1c21181f2804b 0x12cc0a482e912d2) (w 0x1f24552895d1116 0xd444780250f5a 0x8c42380490bea 0x7aa012c039000a)))) (q (q (q (w 0x30345e3403985c6 0x3c5fd814d05c6 0xf92028c1eb0b16 0x74c28a405b8dd6) (w 0xd1c0c9808f05c6 0x58c0e3852b00b6 0x1aa4028851f0a3a 0xe041c783970726)) (q (w 0x199202dc88f0dd6 0xb5c1298c1904b6 0x16c1098c850f1e 0x123c3e489690f8e) (w 0x134426b84d30bea 0x8c01a8049099e 0x65202dc005004a 0x16b428b8c4b118e))) (q (q (w 0xeb2034c63d03b2 0x104c10680e1037e 0x14340ef8021028a 0x36aa03dc15d113a) (w 0xfac28e80410b16 0x840b283a30682 0x11f4558876f0aa2 0x8602488e51b3e)) (q (w 0x68c3b7847d1561 0x94c18a82210526 0x223c01380210f2a 0x944c580a300d2) (w 0x16c22a835b006a 0x8c02485f5000a 0x1d6415081968043 0x33460c84e5034e))))))) (q (q (q (q (q (q (w 0xa4c0bb852d0b2a 0x17c12983150532 0x10cc3eb8369009e 0x262c05184550702) (w 0x1242fa802500b6 0x8c0108005108e 0x180403d876c8083 0x2ac44b984ad13e2)) (q (w 0x368c23e86510026 0x11541ad898b0146 0x58c01640698d6a 0x9c027801d12e6) (w 0x211c1c080350866 0x8c024845506d2 0xd40128069000a 0x84002804900b6))) (q (q (w 0x148200ec0410046 0x6f4003833900ba 0x139412489ef0a72 0x1d5c013888f029e) (w 0x4640a4888c805b 0x13e22a8369019a 0x66c150802d0a5a 0x19bc1498177032e)) (q (w 0x7412983150532 0x11541c084330082 0x16c024898b0146 0x144238035004a) (w 0x29200ec0230042 0x144c083847107da 0x23a010c14f0296 0x143c2868201083a)))) (q (q (q (w 0x14ac2e2820a805b 0xb40a780210a26 0x1d4c23e80128043 0x84c01684ad0042) (w 0x15fc48b40138dd6 0x58c0e386f28083 0x25c428f851d1882 0x105c34486a50082)) (q (w 0x1d4c0a78513020e 0xc5451889f102ae 0x1f1c009878f04a6 0x1bac4478c5912d2) (w 0xd4024805b003a 0x941c08023000a 0x37941ca82808027 0x4a4118401d85ee))) (q (q (w 0x18ac2ca88eb0b9e 0x133c26b84d3003a 0x8ba00ec41f0092 0x17a012cd650b02) (w 0x21140228025003a 0x76024864d0092 0x1f41a089470781 0x2a94256865b0276)) (q (w 0x223c20f895d1116 0x12b41a0813a8083 0x1043d9802d0c6e 0x5f4267820f111e) (w 0x12400e84730d7e 0x8c01a88450026 0xc200ec969000a 0x8c009801d04a6))))) (q (q (q (q (w 0x2fec2d18daa803b 0x16542cb862b05ee 0x135c269805303e6 0x7dc1a58025099e) (w 0x12400e8849111e 0x19340028023006a 0x9242598460804b 0x134c0a789a71606)) (q (w 0xc6241875709ae 0x614047848f0a29 0xc40448213008a 0x612018c41f111e) (w 0x2244d385a3091e 0xc43c9874b03e6 0x432018c8490092 0x12cc171807f0922))) (q (q (w 0x8426b84d3012a 0x223c0a782490426 0xc43c5874f0f62 0x7442480350092) (w 0x306200ec023000a 0x6340a18cc501aa 0x30454782990346 0x9418a898704a6)) (q (w 0x140098049003a 0xd540f6401d8046 0x7423986d10992 0x12cc5da401d8026) (w 0x46c12b81ce804b 0xc60338c5d08de 0xc413380b70cc9 0x19c3408c5d1bca)))) (q (q (q (w 0x4e0118013003a 0x144c00ec2e90405 0x12cc00e4025804a 0x7604785150a26) (w 0x5e428e83c90955 0x84c055898a8063 0x4e21580128083 0x231c3ff40538bae)) (q (w 0x1c423e835b12e6 0x1e7c3c4801904ca 0x16b42ae80490bf2 0x8c01a842b0a2e) (w 0x6602980050026 0x53c581801b0049 0x88c32d401b883e 0x11400d405b9862))) (q (q (w 0x17e43c4879b0e9a 0x210c02d8845111e 0x64030806d00e6 0x8c28b80350092) (w 0x6602980050026 0x312c07281770bb9 0x994215835b1022 0x17e42d680490f3e)) (q (w 0x4c00c85410092 0x660118053000a 0x107c02280890039 0x29ac68f84668037) (w 0x85c0258591033a 0x124033846f0d02 0xc340194045884e 0x1e7c2688265004e)))))) (q (q (q (q (q (w 0x7cc2d1801a8067 0xce21980328037 0x15ac58885c70115 0x147c003801d0002) (w 0x58c0c18ac916ae 0x9c271804f0006 0x1143cf803309a2 0x1e8c447801b0f36)) (q (w 0x642eb88490866 0x8c02480350026 0x8c02485f9000a 0x160358b7e8007) (w 0x1e28f883707fd 0xba2009c7f1036d 0x172a00cc1eb0a46 0x8e1c7853903d6))) (q (q (w 0xce2f780a70f05 0x1163b38d2f1749 0x7ec64f80391825 0x12a201cc38f020a) (w 0x8f46428bd50056 0x7ac487402b860e 0x12e1cb838f05d2 0x14e1f683ef08a9)) (q (w 0x2ca202dc3771479 0x3d4131405d896e 0xc51a405f8106 0xbac0bd406180ca) (w 0x270c26d83fc80cf 0x1a671c8a771656 0x5e43ca88e50955 0x29dc595888f0bde)))) (q (q (q (w 0x1ae03288a30dba 0x1a62818c6f00d1 0x5c44284bf1b05 0xcc0cd80690702) (w 0x5e032894b00d6 0x1a6030857f00ce 0xc2c0b4816301dd 0x136c084825d176e)) (q (w 0x1ac58481ea80d7 0x47c4fe8b2b00be 0x424293801718ce 0x182c16b80651296) (w 0x1840cf80690c62 0xfc1048e4280bf 0x12b4030857f002e 0x84462e860700be))) (q (q (w 0x5e0cf805f0022 0x5a02fc2eb0c0d 0x81c3ac401780aa 0x17bc0b584bf0f66) (w 0x1944a5819b18de 0xce0328033146a 0xf9c01f800508a5 0xcc175824f00ce)) (q (w 0x5c001857f13ea 0x5ac10383fe800b 0x1604378812d0eb2 0x17c51a8033191a) (w 0x67c0328003000a 0x45a002c5d7002e 0x17bc3e487d709b6 0x194002884900c2))))) (q (q (q (q (w 0x10e403e8452802f 0x5ec1f384ad007e 0xbac127805f0802 0x141c21b4033833e) (w 0x138429c81c7066e 0x1f0201fc15910f6 0xc24183861508e2 0x5ac2c386a7007e)) (q (w 0x2b2401987831656 0x1f5c29680290a56 0x5c22880610bde 0x1940028d6b1092) (w 0x12e459340058bae 0xc200bcc6b059a 0x3f400c81eb005e 0x2394009806f071e))) (q (q (w 0x169437483050be2 0x17cc3ce83b70b4e 0x23200cc59509b6 0x53c009875105de) (w 0x222c0c284ad028a 0x169c2d286e912ba 0x4e2ca83b709b6 0x162c2e0808f0a25)) (q (w 0x1dec697888f0a3e 0x4c3d581f50e12 0x17cc3ce80190f1a 0x1ba428b87b909b6) (w 0x4e2d385a50b2a 0x11c347818b176d 0x169420f8a91086a 0x50402240198b4e)))) (q (q (q (w 0x17cc46381770f3a 0x194001837700b6 0x62017c0050a2e 0xe3c0d285c301d6) (w 0xbc3d58dd7086a 0x16543748527060a 0x1400985a70b4a 0x660018065033e)) (q (w 0x12f430b810b1275 0x269c20d888b004a 0x28f43a8835b029e 0x1bc0c881d50d72) (w 0x241c21a87670482 0x1654374841f1522 0x112012c5a70b4a 0x16c0bb842f05ea))) (q (q (w 0xcd2017c51703c6 0x19cc28a86170216 0x162c2e1839b011e 0x375c01284350b1a) (w 0x1654374802f0f56 0x1d9a012c5a70b4a 0x943c6402f83c6 0x67c03280130032)) (q (w 0x8e2009c003000a 0x2b245fd80950a72 0x21ec27087090ef6 0x6637483051376) (w 0xe5c447807905d1 0xc1c56484170ef6 0x13a430c87c10e12 0x9637487b909b6))))))))) (q (q (q (q (q (q (q (w 0xbe49b802f0999 0x38c05880d70185 0xbc2bf8bb90356 0x1e3401285f103de) (w 0xc0098ded0032 0x1428b819f00ca 0x8445c48a328027 0x1452017c98d0022)) (q (w 0x2232018c08f090e 0x29dc28f8bff011e 0x184430985a70b4a 0x2124018403398de) (w 0x162c2e0843500de 0x169c2d280330b1a 0x1f02019c01300ca 0x11e26f803f882e))) (q (q (w 0x185402ac5391cb5 0x13842a5805f80f2 0x8a030cac910ae 0x18646358309060e) (w 0x11c564885700c2 0x67c03285f1005e 0xcc0098047800a 0x11b457480f080c3)) (q (w 0x1dd414080a30372 0x156595805480cf 0x133c2f881ef00ce 0x2b2430a84e109be) (w 0xc24183803680cf 0x18643e08c6b0eea 0xde42380671376 0xcdc0518e1f0a71)))) (q (q (q (w 0x35c3a48afd0372 0x138426f84cf103a 0x185427084df00aa 0x15656485f103de) (w 0xc2418384170045 0x8e30c87c118d6 0x2b2401b884900aa 0x19400185f1005e)) (q (w 0xcc0098005033e 0x67c384401380c2 0x3174519402f800a 0x1e8c08880110422) (w 0x67c2cf85f10be6 0x4603280050026 0x1da019c1c70a39 0x23dc065853916ba))) (q (q (w 0x28c05d8751029e 0x133c26f84e108da 0xc2401f8038806f 0xd6c01b85a90c32) (w 0x14b443c81ef0f1a 0x9400c8ac9111e 0x17c442487bd0ef6 0x1ab420f8e368033)) (q (w 0x12c1cb83890062 0x14b443c80290056 0x2b242f988490f02 0x138402f84e109be) (w 0x8c564884909be 0x2124564804708a2 0xbc0cf80110032 0xc03280050026))))) (q (q (q (q (w 0x2045818daa800b 0x5c4698875901ce 0x18c408984a7007a 0x4e428f89d50afe) (w 0x1f4100890d02ba 0x6cc0ee86c5095e 0xbac12787bf0f2a 0x12400185d70bea)) (q (w 0xc5409a4011800a 0x175c009c24d000a 0x26409240118022 0x1ee426888150ea2) (w 0x358400180050092 0x66318857f05d6 0x84c29a85e70015 0x3ac0a087bd0a3e))) (q (q (w 0x18ac05882f707d6 0x199412c80bd16e2 0x12cc374824f04b6 0xc00280490962) (w 0x15fc1758011131a 0x12b400c84ad0c62 0x654625400b8022 0x28200cc63d019e)) (q (w 0xd6c00c87bd009e 0x23944ae82650a8e 0x1ba402487b909a2 0x3ac0b640198f1a) (w 0x171c5ea40238a3e 0x8c2c581eb003a 0x179c26b838f0cfe 0x1ef41098535005a)))) (q (q (q (w 0x2f431582f70282 0x96c3328259062e 0x80437482eb049e 0x1400880490016) (w 0x1e3400580190006 0x44127825b0006 0x122005c2eb000a 0x660058005095e)) (q (w 0x145c067806302e1 0xbac002824f04b6 0x1eb404d812a8047 0x199402485170046) (w 0x14175824f04b6 0x99436180168047 0x1f1c100858d09a2 0x170429640179032))) (q (q (w 0x961328933031e 0x9a4007c00f0a55 0x5c01282010b1a 0x215c0ee88190a3e) (w 0x15aa00bc4370692 0x1e4c1008c6b13aa 0x574011801706ca 0xd2403e890d04e6)) (q (w 0x215c21b84390366 0x206412782eb03ba 0x1400880490032 0x53c5bb40178016) (w 0x5409f87570822 0x1ec41b9842f028e 0x561278317017a 0x14bc142842f04d9)))))) (q (q (q (q (q (w 0xc5c05e8015052e 0x3a00ac24f07d6 0x1e4c134851f0a6a 0x24340ae81b3002a) (w 0xd3c1a4843900fa 0xbdc21b83eb001a 0x5045b8862b0162 0x5c2288317017a)) (q (w 0xbac127825b0cca 0x4402480191032 0xcda005c00b000a 0x53c04083450a72) (w 0x14ac29780af052e 0x3e29f8048801b 0x140248003095e 0x9c04340158016))) (q (q (w 0x80422c8bed04ca 0x10dc1a484391032 0x13440b080a0802f 0x215c00b85f90f3e) (w 0x3f403b40178366 0x2e3c4a7823f0602 0x5dc0e6876304fe 0x1e6c675805b0aa2)) (q (w 0x145c2d680490bf2 0x6cc0ee88190402 0x3e200cc0050092 0xbdc074862b099e) (w 0x17e433c86b10b2a 0xe5c1c2852b001a 0x804130821304d2 0x183c00b84510032)))) (q (q (q (w 0x215c0ee88190aba 0x10dc1a481b30872 0x12431d80050092 0xc00a800f000a) (w 0x2c002801104b2 0x2c009853e8017 0x3600180050092 0x1d40498cb10d09)) (q (w 0xbd402685ff0fe2 0x3e0028013049a 0x1402484af0019 0x1400781c2802b) (w 0x1643a6400f8026 0x134444e80c7028a 0x3c2fc84390f3e 0x4400580130cde))) (q (q (w 0x340028049002a 0x9dc14d8496801f 0x2ef401d85ff04e6 0x10e403e800f0ace) (w 0x140088015001a 0x1e7a005c00b049a 0x2b2006c4af0122 0x24cc0638c610706)) (q (w 0x10e426882651316 0x6cc007c4af086e 0x134c10140118f8e 0xc4c0298bde8027) (w 0x115412e82e11266 0x2141a78349094a 0x206421c843709a2 0x17d425786f10f92))))) (q (q (q (q (w 0xd40248003140e 0x56293800b000a 0x140248003140d 0x1ecc103823a802f) (w 0x17d425788190872 0x140248015002e 0x8042b540158016 0x6cc44781dd0692)) (q (w 0x17d425787d7086e 0x12400b885700ba 0x540058005006a 0x1eac1af8184802b) (w 0x11413f85510602 0xd6c625854302ee 0x16b402484d104ca 0x10bc4b340178a2e))) (q (q (w 0x1e7400b87b90a2e 0x211c024878d0bf2 0xe3c0c0815a802f 0x15fc2bb820103a2) (w 0x147c1b781c90033 0x8e35284af0402 0x1e2a00cc0190a3d 0x8c00c8a75040e)) (q (w 0x129444782cd0012 0x211c0ee816b0692 0x1b1402e85170a4e 0x16b40d984af086e) (w 0x2600b8049006a 0x7fa00bc04104c9 0x173c289832d065e 0x6617484710846)))) (q (q (q (w 0x17142e380330a55 0x6402188e3003a 0x843528001002e 0x84c24d848f059a) (w 0x64a000c88f0036 0x135c009838f00a2 0x223c0008201005a 0x1aa40e340018426)) (q (w 0x171c1c9852b0a3a 0xce410083030b8a 0x9c5fd82e30a2a 0x4109814d0966) (w 0x1e343de888f0036 0xc040c0827e8003 0x8042b584610f26 0x6cc21b80b50692))) (q (q (w 0x77402e888f095e 0x12442380090002 0x140018015006a 0x281c02440018016) (w 0x5dc0c880448013 0x2cc6698cf08027 0x312c1ad82650f72 0x1402480090026)) (q (w 0x2600080030016 0x1c3e4826f0eb1 0x10dc27f800f1256 0x12bc5c186c50366) (w 0x1e024852704f6 0x306467880b30019 0x3a41a480f9099e 0x1b140d984370402))))))) (q (q (q (q (w 0x19dc35785f9095e 0x183c44782cd0656 0x77442b852704f6 0x157401a804900ba) (w 0x2c01a80070b5a 0x1e00480050002 0x14b40bb89cb0a7d 0x13444c5804f0146)) (q (w 0x263de86e90092 0x53c065819b003d 0x28c05d87510346 0x14b40bb80570532) (w 0xc5412986450846 0x31742ca8102801b 0xb7a007c3c51592 0xb5c12e8d2f0182))) (q (q (w 0x199460c8103198a 0x3c174800d0246 0x1ee4503853f04a6 0x1ef4447801b0012) (w 0x400380490dd2 0xc002800b006a 0x135c2fc80be8013 0xb8c2878201190a)) (q (w 0x240a684b317f6 0x1401a80490c1e 0x1ef4005800104f6 0x42001c003000e) (w 0x37c2b5876d053e 0x10dc1a4888f0402 0x12bc5c181b3156e 0x77402e885704f6)))) (q (w 0x400280350092 0x1800b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h56 h58 h59 h61 h64 h73 h81 h97 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2107574 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u70 Z1093 70),(R u71 Z1993 71),(R u126 Z3200 126)⟩,⟨Z434,(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),Z2269,Z3489⟩,⟨(R u6 Z644 6),(R u32 Z1539 32),(R Z2432 u112 112),Z3951⟩,⟨Z909,Z1799,(R u56 (R u50 Z2754 50) 56),Z4057⟩⟩,⟨⟨Z187,(R u71 Z1139 71),(R (R Z2061 u112 112) u120 120),Z3257⟩,⟨(R Z473 u66 66),Z1409,Z2317,Z3633⟩,⟨Z682,(R Z1582 u96 96),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3986⟩,⟨Z963,Z1841,(R u56 Z2812 56),Z4081⟩⟩,⟨⟨(R u7 Z295 7),(R u56 (R u32 Z1178 32) 56),Z2154,Z3328⟩,⟨(R u73 Z516 73),Z1456,(R u126 Z2361 126),Z3756⟩,⟨(R u71 Z730 71),Z1693,Z2639,Z4010⟩,⟨Z996,(R (R Z1901 u69 69) u97 97),(R u56 Z2862 56),Z4120⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),Z2205,Z3390⟩,⟨Z578,(R u32 Z1492 32),(R u48 Z2392 48),Z3907⟩,⟨(R u50 Z852 50),Z1752,Z2727,Z4033⟩,⟨Z1045,(R u70 Z1946 70),Z3097,Z4166⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u70 Z1102 70),(R u71 Z2000 71),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨(R Z443 u9 9),Z1354,(R Z2274 u112 112),Z3498⟩,⟨(R u6 Z651 6),(R u32 Z1544 32),(R u48 Z2444 48),Z3961⟩,⟨Z919,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2760 50),Z4063⟩⟩,⟨⟨(R u6 Z259 6),(R u71 Z1148 71),(R u121 Z2096 121),(R Z3261 u125 125)⟩,⟨Z484,Z1416,(R Z2327 u125 125),Z3645⟩,⟨(R u7 Z694 7),(R u32 Z1589 32),Z2613,Z3992⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z1848,Z2824,Z4089⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1214 u96 96) u120 120),(R Z2166 u122 122),Z3359⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z1465,(R u126 Z2372 126),Z3824⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 Z1701 50),(R Z2645 u123 123),Z4016⟩,⟨Z1000,(R u6 Z1918 6),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4127⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),Z1301,(R Z2220 u123 123),Z3417⟩,⟨(R (R Z601 u5 5) u9 9),Z1513,Z2401,Z3917⟩,⟨(R u50 Z860 50),Z1760,Z2733,Z4038⟩,⟨Z1057,Z1952,(R (R Z3101 u122 122) u123 123),Z1057⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1113 7),Z2005,(R u61 Z3225 61)⟩,⟨(R u73 Z451 73),(R Z1370 u123 123),(R u61 Z2292 61),Z3517⟩,⟨(R u70 Z667 70),Z1571,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3977⟩,⟨Z933,Z1828,(R u126 Z2788 126),Z4068⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1155 71),(R u121 (R u73 Z2109 73) 121),Z3317⟩,⟨(R Z500 u9 9),(R Z1423 u96 96),(R u48 Z2331 48),Z3663⟩,⟨(R u7 Z706 7),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3996⟩,⟨Z986,Z1852,Z2845,Z4107⟩⟩,⟨⟨(R u71 Z312 71),(R u121 (R u73 Z1252 73) 121),Z2170,Z3376⟩,⟨Z561,(R Z1478 u125 125),(R u48 Z2383 48),Z3866⟩,⟨(R (R Z789 u96 96) u112 112),Z1715,Z2683,Z4021⟩,⟨Z1004,(R u6 Z1924 6),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4135⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),(R Z1317 u122 122),Z2252,Z3425⟩,⟨Z616,(R u126 Z1525 126),Z2421,Z3929⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1772,Z2742,Z4045⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),(R u61 (R u57 Z3117 57) 61),(R u6 Z1071 6)⟩⟩⟩,⟨⟨⟨Z161,(R u7 Z1122 7),(R u48 Z2022 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z459,(R Z1374 u123 123),Z2306,Z3602⟩,⟨(R u70 Z674 70),Z1576,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3982⟩,⟨(R (R Z950 u67 67) u81 81),Z1834,(R u56 Z2808 56),Z4076⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1168 32),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3321⟩,⟨Z507,Z1428,(R u48 Z2340 48),Z3743⟩,⟨(R u71 Z723 71),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2627,Z4004⟩,⟨Z992,Z1881,Z2850,Z4113⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1269,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3384⟩,⟨Z574,(R u32 Z1482 32),(R u48 Z2387 48),Z3871⟩,⟨(R u1 Z804 1),(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R Z2696 u114 114) u120 120),Z4027⟩,⟨(R Z1028 u5 5),(R u70 Z1938 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4155⟩⟩,⟨⟨(R u73 (R u65 Z412 65) 73),(R Z1321 u122 122),Z2259,Z3443⟩,⟨(R u73 Z625 73),(R u32 Z1535 32),Z2427,Z3943⟩,⟨Z902,Z1789,(R Z2750 u125 125),Z4051⟩,⟨(R u6 Z1077 6),(R u7 Z1977 7),(R u61 (R u57 Z3124 57) 61),(R u6 Z1077 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1095 70),(R u71 Z1994 71),(R u126 Z3204 126)⟩,⟨Z437,(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),(R Z2270 u112 112),Z3491⟩,⟨(R u6 Z647 6),(R u32 Z1540 32),(R Z2433 u112 112),Z3955⟩,⟨Z911,Z1800,(R u56 Z2756 56),Z4058⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u71 Z1142 71),(R (R Z2062 u112 112) u120 120),(R (R Z3258 u123 123) u125 125)⟩,⟨Z474,Z1410,(R Z2323 u125 125),Z3641⟩,⟨Z686,(R Z1583 u96 96),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3987⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1842,(R u56 Z2813 56),Z4084⟩⟩,⟨⟨(R u7 Z296 7),(R u56 (R u32 Z1181 32) 56),Z2156,Z3351⟩,⟨Z519,Z1457,Z2362,Z3757⟩,⟨(R u71 Z732 71),(R u50 Z1696 50),(R Z2641 u123 123),Z4013⟩,⟨Z997,(R (R Z1903 u69 69) u97 97),(R u56 Z2863 56),Z4122⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z1295 u28 28) u58 58) u154 154),Z2214,Z3412⟩,⟨Z579,(R u32 Z1493 32),Z2393,Z3909⟩,⟨(R u50 Z854 50),Z1754,Z2729,Z4034⟩,⟨(R (R Z1051 u69 69) u81 81),(R u70 Z1949 70),Z3098,(R (R Z1051 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1103 70),(R u71 Z2002 71),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R Z446 u9 9),Z1356,(R Z2275 u112 112),Z3500⟩,⟨(R u6 Z653 6),Z1552,(R u48 Z2450 48),Z3967⟩,⟨Z921,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u56 (R u50 Z2765 50) 56),Z4065⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1150 71),(R u121 (R u73 Z2100 73) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨Z493,Z1417,(R Z2328 u125 125),Z3649⟩,⟨(R u7 Z695 7),(R u32 Z1590 32),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3993⟩,⟨Z980,Z1849,Z2832,Z4102⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1215 u96 96) u120 120),(R Z2167 u122 122),Z3372⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1468,(R u126 Z2374 126),Z3825⟩,⟨(R u48 Z752 48),(R u50 Z1705 50),(R Z2646 u123 123),Z4017⟩,⟨Z1001,(R u6 Z1920 6),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4129⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),Z1307,(R Z2221 u123 123),Z3420⟩,⟨(R (R Z602 u5 5) u9 9),(R u126 Z1514 126),Z2408,Z3919⟩,⟨(R u50 Z863 50),Z1763,Z2736,Z4039⟩,⟨(R u6 Z1060 6),Z1958,(R (R Z3102 u122 122) u123 123),(R u6 Z1060 6)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1116 7),Z2011,(R u61 Z3226 61)⟩,⟨(R u73 Z453 73),(R Z1371 u123 123),(R (R Z2298 u41 41) u173 173),Z3519⟩,⟨(R u70 Z668 70),Z1572,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3979⟩,⟨Z942,Z1830,(R (R Z2802 u114 114) u120 120),Z4071⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1156 71),Z2117,Z3318⟩,⟨(R u73 Z503 73),(R Z1424 u96 96),(R u48 Z2333 48),Z3668⟩,⟨(R u71 Z717 71),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2623,Z3997⟩,⟨Z987,(R Z1874 u5 5),Z2846,Z4108⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1255 121),Z2188,Z3378⟩,⟨Z562,(R Z1479 u125 125),(R u48 Z2384 48),Z3867⟩,⟨(R (R Z790 u96 96) u112 112),Z1730,Z2693,Z4022⟩,⟨Z1009,(R u6 Z1925 6),(R u121 Z2942 121),Z4137⟩⟩,⟨⟨(R u73 (R u65 Z408 65) 73),(R Z1318 u122 122),Z2253,Z3427⟩,⟨(R u73 Z618 73),(R u126 Z1526 126),Z2422,Z3933⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1777,Z2745,Z4047⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),(R u61 (R u57 Z3118 57) 61),(R u6 Z1073 6)⟩⟩⟩,⟨⟨⟨Z162,(R u7 Z1127 7),(R u56 Z2023 56),Z3245⟩,⟨Z460,Z1403,Z2307,Z3611⟩,⟨(R u70 Z676 70),Z1578,(R u50 Z2560 50),Z3983⟩,⟨Z951,Z1835,(R u56 Z2809 56),Z4078⟩⟩,⟨⟨(R u70 Z278 70),(R u56 Z1170 56),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3322⟩,⟨Z510,(R u61 Z1443 61),(R u48 Z2342 48),Z3746⟩,⟨(R u71 Z726 71),(R u1 Z1644 1),Z2630,Z4005⟩,⟨Z993,Z1886,(R Z2855 u120 120),Z4114⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1286,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3385⟩,⟨Z575,(R u32 Z1483 32),(R u48 Z2388 48),Z3900⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1746,(R (R Z2699 u114 114) u120 120),Z4029⟩,⟨Z1032,(R u70 Z1940 70),Z3052,Z4157⟩⟩,⟨⟨(R u73 Z417 73),Z1322,Z2263,Z3445⟩,⟨(R Z630 u69 69),(R u32 Z1536 32),(R Z2429 u112 112),Z3945⟩,⟨Z903,(R (R Z1794 u67 67) u97 97),(R Z2751 u125 125),Z4052⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),(R (R u61 Z3129 61) u62 62),(R u70 Z1086 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u70 Z1097 70),(R u71 Z1997 71),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨Z440,(R (R (R Z1347 u28 28) u59 59) u155 155),(R Z2271 u112 112),Z3495⟩,⟨(R u6 Z648 6),(R u32 Z1541 32),(R u48 Z2437 48),Z3957⟩,⟨Z913,Z1803,(R u56 Z2757 56),Z4060⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u71 Z1144 71),(R (R Z2063 u112 112) u120 120),(R (R Z3259 u123 123) u125 125)⟩,⟨Z480,Z1411,(R Z2325 u125 125),Z3642⟩,⟨(R u7 Z688 7),(R Z1584 u96 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3988⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z1846,(R u56 Z2814 56),Z4085⟩⟩,⟨⟨(R u7 Z297 7),Z1190,Z2161,Z3352⟩,⟨Z527,Z1459,(R u126 Z2363 126),Z3820⟩,⟨Z739,Z1698,(R Z2642 u123 123),Z4014⟩,⟨Z998,Z1905,(R u56 Z2869 56),Z4123⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1297,(R Z2217 u123 123),Z3413⟩,⟨Z580,(R Z1506 u62 62),Z2395,Z3911⟩,⟨Z856,Z1757,Z2730,Z4036⟩,⟨(R (R Z1053 u69 69) u81 81),(R u70 Z1950 70),(R (R Z3099 u122 122) u123 123),(R (R Z1053 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1105,(R u71 Z2003 71),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨(R u73 Z448 73),Z1359,Z2276,Z3501⟩,⟨(R Z656 u142 142),Z1553,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3969⟩,⟨Z929,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u56 (R u50 Z2766 50) 56),Z4066⟩⟩,⟨⟨(R u6 Z262 6),(R u71 Z1152 71),(R u121 Z2102 121),(R u126 Z3291 126)⟩,⟨(R Z495 u9 9),Z1421,Z2329,Z3651⟩,⟨(R u7 Z703 7),(R u32 Z1595 32),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3994⟩,⟨Z981,Z1850,Z2843,Z4103⟩⟩,⟨⟨(R u71 Z303 71),(R u121 Z1246 121),(R Z2168 u122 122),Z3373⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z1476 u125 125),(R Z2377 u112 112),Z3854⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1707 50),Z2681,Z4018⟩,⟨Z1002,(R u6 Z1921 6),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u73 (R u65 Z402 65) 73),Z1309,(R Z2222 u123 123),Z3422⟩,⟨(R u73 Z612 73),(R u126 Z1516 126),Z2419,Z3921⟩,⟨Z866,Z1768,Z2738,Z4042⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),(R Z3103 u123 123),(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1118 7),(R u48 Z2016 48),(R u61 Z3227 61)⟩,⟨(R u73 Z454 73),(R Z1372 u123 123),Z2303,Z3521⟩,⟨(R u70 Z670 70),Z1573,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3980⟩,⟨(R (R Z945 u67 67) u81 81),Z1831,Z2806,Z4072⟩⟩,⟨⟨(R u70 Z272 70),Z1158,Z2135,Z3319⟩,⟨(R u73 Z504 73),(R Z1426 u96 96),Z2334,Z3670⟩,⟨(R u71 Z720 71),(R (R (R u32 Z1611 32) u64 64) u160 160),Z2624,Z3998⟩,⟨Z990,(R Z1875 u5 5),Z2847,Z4110⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u121 (R u73 Z1258 73) 121),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3380⟩,⟨Z567,(R Z1480 u125 125),(R u48 Z2385 48),Z3868⟩,⟨(R u1 Z795 1),(R (R (R Z1742 u66 66) u97 97) u114 114),(R (R Z2694 u114 114) u120 120),Z4023⟩,⟨(R Z1025 u5 5),(R Z1926 u166 166),(R u121 Z2943 121),Z4139⟩⟩,⟨⟨(R u73 (R u65 Z409 65) 73),(R Z1319 u122 122),Z2257,Z3430⟩,⟨(R u73 Z619 73),(R Z1528 u96 96),Z2424,Z3937⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1778,(R Z2747 u125 125),Z4048⟩,⟨(R u6 Z1074 6),(R u7 Z1973 7),(R u61 (R u57 Z3122 57) 61),(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨Z163,(R u7 Z1129 7),(R u56 (R u48 Z2025 48) 56),Z3246⟩,⟨Z463,Z1404,Z2309,Z3613⟩,⟨(R u70 Z677 70),Z1579,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩,⟨Z952,Z1839,(R u56 Z2810 56),Z4079⟩⟩,⟨⟨(R u70 Z279 70),(R u56 (R u32 Z1172 32) 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u73 Z512 73),(R (R Z1449 u25 25) u157 157),(R Z2354 u62 62),Z3749⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),Z2633,Z4006⟩,⟨Z994,Z1892,(R Z2856 u120 120),Z4117⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),Z2201,Z3386⟩,⟨Z576,(R u32 Z1484 32),(R u48 Z2389 48),Z3903⟩,⟨Z845,Z1748,Z2700,Z4031⟩,⟨Z1034,(R u70 Z1941 70),Z3095,Z4159⟩⟩,⟨⟨Z421,Z1339,Z2264,Z3446⟩,⟨Z633,(R u32 Z1537 32),(R Z2430 u112 112),Z3947⟩,⟨Z905,(R (R Z1795 u67 67) u97 97),(R Z2752 u125 125),Z4053⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),(R u126 Z3198 126),(R u70 Z1089 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1100 70),(R u71 Z1999 71),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨(R Z442 u9 9),Z1353,(R Z2272 u112 112),Z3496⟩,⟨(R u6 Z650 6),(R u32 Z1543 32),(R u48 Z2439 48),Z3959⟩,⟨Z916,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2759 50),Z4062⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u71 Z1146 71),(R u121 Z2093 121),(R (R Z3260 u123 123) u125 125)⟩,⟨Z481,Z1415,(R Z2326 u125 125),Z3644⟩,⟨(R u7 Z691 7),(R Z1585 u96 96),Z2594,Z3991⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z1847,(R u56 Z2815 56),Z4087⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1213 u96 96) u120 120),(R Z2164 u122 122),Z3353⟩,⟨Z528,Z1462,(R u126 Z2365 126),Z3823⟩,⟨(R u48 Z746 48),(R u50 Z1699 50),(R Z2644 u123 123),Z4015⟩,⟨Z999,(R u6 Z1912 6),(R u56 Z2875 56),Z4126⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1298,(R Z2219 u123 123),Z3415⟩,⟨Z583,Z1512,Z2399,Z3915⟩,⟨(R u50 Z858 50),Z1758,Z2732,Z4037⟩,⟨(R (R Z1055 u69 69) u81 81),(R u70 Z1951 70),(R (R Z3100 u122 122) u123 123),(R (R Z1055 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1110,(R u71 Z2004 71),Z3211⟩,⟨(R u73 Z450 73),Z1365,(R u61 Z2279 61),Z3505⟩,⟨(R u70 Z664 70),Z1560,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3973⟩,⟨Z931,Z1827,(R u126 Z2787 126),Z4067⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1153 71),(R u121 (R u73 Z2106 73) 121),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R Z496 u9 9),(R Z1422 u96 96),(R u48 Z2330 48),Z3661⟩,⟨(R u7 Z704 7),(R u32 Z1601 32),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3995⟩,⟨Z985,Z1851,Z2844,Z4104⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1249 121),(R Z2169 u122 122),Z3375⟩,⟨Z557,(R Z1477 u125 125),Z2382,Z3865⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1710 50),Z2682,Z4020⟩,⟨Z1003,(R u6 Z1923 6),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4134⟩⟩,⟨⟨(R u73 (R u65 Z403 65) 73),Z1312,Z2251,Z3424⟩,⟨(R u73 Z613 73),(R u126 Z1517 126),Z2420,Z3927⟩,⟨Z882,Z1769,Z2739,Z4043⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R u61 (R u57 Z3116 57) 61),(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1120 7),(R u56 (R u48 Z2019 48) 56),Z3231⟩,⟨(R u73 Z457 73),(R Z1373 u123 123),Z2304,Z3524⟩,⟨(R u70 Z673 70),Z1575,(R u121 Z2525 121),Z3981⟩,⟨(R (R Z947 u67 67) u81 81),Z1833,(R u56 Z2807 56),Z4074⟩⟩,⟨⟨(R u70 Z273 70),Z1163,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3320⟩,⟨Z506,(R Z1427 u96 96),Z2336,Z3742⟩,⟨(R u71 Z721 71),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2626,Z4003⟩,⟨Z991,(R Z1876 u5 5),Z2849,Z4112⟩⟩,⟨⟨Z315,(R u121 (R u73 Z1261 73) 121),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3382⟩,⟨Z569,Z1481,(R u48 Z2386 48),Z3870⟩,⟨(R u1 Z798 1),(R (R (R Z1743 u66 66) u97 97) u114 114),(R (R Z2695 u114 114) u120 120),Z4026⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),(R u121 Z2944 121),Z4153⟩⟩,⟨⟨(R u73 (R u65 Z411 65) 73),(R Z1320 u122 122),Z2258,Z3441⟩,⟨Z622,Z1534,Z2425,Z3940⟩,⟨Z898,Z1780,(R Z2748 u125 125),Z4049⟩,⟨(R u6 Z1076 6),(R u7 Z1976 7),(R u61 (R u57 Z3123 57) 61),(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨Z164,(R u7 Z1130 7),(R u56 (R u48 Z2028 48) 56),Z3247⟩,⟨Z466,Z1405,Z2311,Z3632⟩,⟨(R u70 Z679 70),(R Z1581 u96 96),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3985⟩,⟨Z954,Z1840,(R u56 Z2811 56),Z4080⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u32 Z1174 32),Z2150,Z3327⟩,⟨(R u73 Z513 73),Z1455,Z2360,Z3752⟩,⟨(R u71 Z729 71),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2636,Z4009⟩,⟨Z995,(R (R Z1900 u69 69) u97 97),(R Z2857 u120 120),Z4118⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),Z2203,Z3388⟩,⟨Z577,Z1487,(R u48 Z2390 48),Z3905⟩,⟨(R u50 Z849 50),Z1751,(R (R Z2723 u49 49) u181 181),Z4032⟩,⟨Z1039,(R u70 Z1944 70),Z3096,Z4161⟩⟩,⟨⟨Z433,(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),Z2265,Z3488⟩,⟨(R u6 Z638 6),(R u32 Z1538 32),(R Z2431 u112 112),Z3949⟩,⟨Z907,(R (R Z1798 u67 67) u97 97),Z2753,Z4054⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),(R u126 Z3199 126),(R u70 Z1091 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
