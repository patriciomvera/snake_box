import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2108575 : Store4 := (node (node (node (node (node (lf 155653) (lf 169328817643556) (lf 6241820701) (lf 3359063)) (node (lf 116558702772373) (lf 851282596235411612) (lf 1071983720075411622) (lf 15704342533)) (node (lf 6375596055) (lf 128106595147913) (lf 1859763) (lf 16644374568)) (node (lf 128104447385737) (lf 1794259) (lf 3293455) (lf 128104447385737))) (node (node (lf 109961364504713) (lf 100617327796375) (lf 8523604055) (lf 3375461)) (node (lf 117658348617879) (lf 140200551866551) (lf 1071986469458690218) (lf 17046683655)) (node (lf 2214830105) (lf 14698537163) (lf 876603) (lf 119858981978166)) (node (lf 1417261) (lf 52232641372183) (lf 3227941) (lf 1417261))) (node (node (lf 9961593105864873607174) (lf 136901614182553) (lf 1144036915530088606) (lf 3342703)) (node (lf 7969822190145161576584) (lf 1663173) (lf 7449960551) (lf 14362484822)) (node (lf 99517413531813) (lf 15906513101) (lf 140203773386943) (lf 15436677222)) (node (lf 1433647) (lf 136903762043093) (lf 3506485) (lf 1433647))) (node (node (lf 1712273) (lf 846779546229620890) (lf 23891640356) (lf 3383707)) (node (lf 6241624093) (lf 116561924391109) (lf 140203773485263) (lf 116558433779736)) (node (lf 127005875364007) (lf 16040714443) (lf 3514795) (lf 128657491050586)) (node (lf 16040452263) (lf 122610379350171) (lf 3506497) (lf 16040452263)))) (node (node (node (lf 172037) (lf 103915996881045) (lf 121510733455517) (lf 3490135)) (node (lf 30238650343447) (lf 4228341791) (lf 136904835670185) (lf 10200743943)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 141303956185273) (lf 13423247412)) (node (lf 8560118005452542083208) (lf 186923151433748) (lf 3211543) (lf 8560118005452542083208))) (node (node (lf 630801) (lf 828762948696850582) (lf 52232909938767) (lf 3506533)) (node (lf 18143619768341) (lf 140200551833759) (lf 1941613) (lf 11275477032)) (node (lf 88521290481808) (lf 1053962173398221003) (lf 17248919741) (lf 139650191573046)) (node (lf 4094009381) (lf 188022327394326) (lf 3457321) (lf 4094009381))) (node (node (lf 1433759) (lf 105016045559987) (lf 6376005665) (lf 3457393)) (node (lf 102815008792731) (lf 1728711) (lf 8523735143) (lf 15436226662)) (node (lf 1368103) (lf 1695823) (lf 140203706269886) (lf 117661971955796)) (node (lf 3154468903) (lf 136903762043033) (lf 3424567) (lf 3154468903))) (node (node (lf 29138736029715) (lf 4094124077) (lf 1892455) (lf 3539327)) (node (lf 12684861595) (lf 13893181639) (lf 1144045712696983758) (lf 128653061865496)) (node (lf 1384489) (lf 8781650092566125297862) (lf 3211529) (lf 16644882534)) (node (lf 401455) (lf 999920078253867210) (lf 3195205) (lf 401455)))) (node (node (node (lf 188423) (lf 846776247694688404) (lf 14832803997) (lf 3318163)) (node (lf 47832446984211) (lf 8523341879) (lf 1925227) (lf 12482723847)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 140754200363192) (lf 126455917625396)) (node (lf 10994520702001000833058) (lf 121510599237781) (lf 3408153) (lf 10994520702001000833058))) (node (node (lf 1679505) (lf 101717107974297) (lf 140202699612375) (lf 3424615)) (node (lf 1261025489527685128) (lf 4228358193) (lf 7315742797) (lf 12215001142)) (node (lf 1351717) (lf 6241787981) (lf 17181802684) (lf 119859250413626)) (node (lf 12684992683) (lf 122609976631447) (lf 3195179) (lf 12684992683))) (node (node (lf 1187857) (lf 103916399583387) (lf 1585318752055590944) (lf 3252619)) (node (lf 119857371906203) (lf 1017928978064261316) (lf 8523735087) (lf 2031761)) (node (lf 56628003282983) (lf 6375989319) (lf 3187075) (lf 16644735060)) (node (lf 7449600047) (lf 136903761928345) (lf 3195197) (lf 7449600047))) (node (node (lf 46731190542357) (lf 11658617006051033448476) (lf 196819494158374) (lf 12080021509)) (node (lf 14832378013) (lf 127007486189767) (lf 1144045712428351662) (lf 100066832859176)) (node (lf 1333088032240467976) (lf 114912858317001) (lf 3244301) (lf 17047683198)) (node (lf 97318524526761) (lf 999919527894007962) (lf 3195211) (lf 97318524526761)))) (node (node (node (lf 9739988966106397196292) (lf 170428463505430) (lf 6376087631) (lf 3473761)) (node (lf 118208171548823) (lf 69823216672799) (lf 130307900334251) (lf 14630469639)) (node (lf 1318945) (lf 1486246156383649867) (lf 1040491) (lf 102266795671606)) (node (lf 129205167038635) (lf 972894631594852500) (lf 3522841) (lf 129205167038635))) (node (node (lf 112161730035856) (lf 136901614297241) (lf 140202699579599) (lf 3391851)) (node (lf 119309428007061) (lf 175926021685280) (lf 15906726093) (lf 1638545)) (node (lf 3020234789) (lf 14832738507) (lf 1720444884026638398) (lf 139650460008506)) (node (lf 12684992677) (lf 972895731106496662) (lf 3375413) (lf 12684992677))) (node (node (lf 663569) (lf 102816351084699) (lf 1892579) (lf 3219847)) (node (lf 4093911069) (lf 13758963909) (lf 110621361574202983892762670) (lf 98966247473176)) (node (lf 56628540203047) (lf 14966989007) (lf 3350935) (lf 128657222615126)) (node (lf 11745452199) (lf 1794139) (lf 3375425) (lf 11745452199))) (node (node (lf 117108525703317) (lf 12685107373) (lf 1071984270166999238) (lf 14227767301)) (node (lf 8117414157133615939732) (lf 15503909063) (lf 202317522370608) (lf 117659019165736)) (node (lf 128104447402149) (lf 14698586323) (lf 3162383) (lf 128104447402149)) (node (lf 12550840499) (lf 6241869853) (lf 3424597) (lf 12550840499))))) (node (node (node (node (lf 286739) (lf 169328817643540) (lf 12839352759550854397980) (lf 3408215)) (node (lf 116560313417877) (lf 1564735) (lf 136904835915977) (lf 2031621)) (node (lf 6375858207) (lf 128107132035269) (lf 1728691) (lf 139649252048936)) (node (lf 128105521225897) (lf 1744981) (lf 3326223) (lf 128105521225897))) (node (node (lf 109962438246537) (lf 105015642742935) (lf 6376054815) (lf 3391845)) (node (lf 963870386419859607) (lf 140200551866543) (lf 1071986469458493610) (lf 10200743953)) (node (lf 270365) (lf 15772278987) (lf 745531) (lf 126456051843126)) (node (lf 3288703013) (lf 188022797295686) (lf 3375401) (lf 3288703013))) (node (node (lf 1302673) (lf 833265998702641304) (lf 1144036915530023070) (lf 3375473)) (node (lf 7969822190145161560200) (lf 1728709) (lf 8523735147) (lf 14630469649)) (node (lf 11544101029) (lf 14832738501) (lf 140754603065566) (lf 15705112682)) (node (lf 3288719399) (lf 119311441764505) (lf 3522869) (lf 3288719399))) (node (node (lf 1543675923) (lf 855786745484361882) (lf 23891312676) (lf 3441023)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 140203773485231) (lf 117657945423896)) (node (lf 100067236446375) (lf 14966972615) (lf 3547567) (lf 16644784218)) (node (lf 16040583343) (lf 121510733439131) (lf 3522881) (lf 16040583343)))) (node (node (node (lf 303109) (lf 846777897163571364) (lf 14832853197) (lf 3539287)) (node (lf 47830836387863) (lf 8523341883) (lf 136355080093896) (lf 11274616839)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 141303956054201) (lf 116560312827956)) (node (lf 8560118009301034123400) (lf 186922681532436) (lf 3227927) (lf 8560118009301034123400))) (node (node (lf 9887797121271134814212) (lf 855785096552431766) (lf 52232909938719) (lf 3539301)) (node (lf 13745439023113) (lf 860289795624386718) (lf 893035) (lf 12080021521)) (node (lf 2617548835) (lf 1679437) (lf 17248788669) (lf 13423296570)) (node (lf 90673421238059478307651620) (lf 1540282755446259734) (lf 3506473) (lf 90673421238059478307651620))) (node (node (lf 1695903) (lf 105016045559979) (lf 6241787937) (lf 3482023)) (node (lf 120409073885339) (lf 1859783) (lf 7449927759) (lf 15704342545)) (node (lf 30239321546787) (lf 5436465223) (lf 17249067257) (lf 119860995244116)) (node (lf 7449468971) (lf 136903762026697) (lf 3473719) (lf 7449468971))) (node (node (lf 46730922074131) (lf 4094124061) (lf 61029808136231) (lf 1187845)) (node (lf 14832345243) (lf 14430052551) (lf 1144045712696983726) (lf 16644243480)) (node (lf 26940786663461) (lf 1712209) (lf 3227913) (lf 139653412798566)) (node (lf 3288703017) (lf 999920078253867162) (lf 3342661) (lf 3288703017)))) (node (node (node (lf 319495) (lf 846777897163456660) (lf 995415378645057692) (lf 3375457)) (node (lf 47832447049751) (lf 8523341871) (lf 13355938164705535279146) (lf 1638407)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 140754200232120) (lf 128654940913716)) (node (lf 10994736881380318609451) (lf 121510330671253) (lf 3424537) (lf 10994736881380318609451))) (node (node (lf 1417373) (lf 136901614297269) (lf 122610245099679) (lf 3457383)) (node (lf 1261025489527668744) (lf 4228358177) (lf 7315742765) (lf 12482723857)) (node (lf 2751766563) (lf 7315529805) (lf 17181671612) (lf 126456320278586)) (node (lf 15906218155) (lf 122609976533143) (lf 3309867) (lf 15906218155))) (node (node (lf 139273) (lf 105015911276715) (lf 193520355377184) (lf 3449251)) (node (lf 1286173) (lf 1613893) (lf 61030076833839) (lf 17046683665)) (node (lf 56628540153895) (lf 7449731143) (lf 3195139) (lf 139652204838996)) (node (lf 91277957943850287122169894) (lf 977398781112287384) (lf 3277117) (lf 91277957943850287122169894))) (node (node (lf 46732801155093) (lf 103916399665325) (lf 1612349146650951718) (lf 12214255621)) (node (lf 12684861589) (lf 127008023060679) (lf 7449976913) (lf 102265856147496)) (node (lf 1333091880732508168) (lf 114912791199888) (lf 3260685) (lf 1333091880732508168)) (node (lf 97318457409680) (lf 1810525) (lf 3342667) (lf 97318457409680)))) (node (node (node (lf 9740061023700435124228) (lf 170427993604118) (lf 8523604059) (lf 3490145)) (node (lf 118209782161559) (lf 96114251522628260181950494) (lf 130307900137643) (lf 15435874311)) (node (lf 2214846489) (lf 14698520779) (lf 1040475) (lf 13423263798)) (node (lf 129205167055019) (lf 990909030104334484) (lf 3277083) (lf 129205167055019))) (node (node (lf 253969) (lf 101716973658265) (lf 140202699579551) (lf 3441003)) (node (lf 6789122479188201341064) (lf 175926021586976) (lf 15906726061) (lf 14227767313)) (node (lf 3557105701) (lf 15906480331) (lf 141304358887647) (lf 14228717652)) (node (lf 15906218149) (lf 999917878962077846) (lf 3391797) (lf 15906218149))) (node (node (lf 1187977) (lf 855787295844221098) (lf 1925347) (lf 3309947)) (node (lf 6241394717) (lf 14295834821) (lf 140203773485287) (lf 100065759117336)) (node (lf 100617059377319) (lf 16040730831) (lf 3416479) (lf 16644751446)) (node (lf 12819226795) (lf 12765570287955624935450) (lf 3408193) (lf 12819226795))) (node (node (lf 117110136316053) (lf 12685107357) (lf 1071984270166999206) (lf 14362001413)) (node (lf 1302559) (lf 127008023109831) (lf 202317522141232) (lf 119858042454056)) (node (lf 101716168335497) (lf 1745107) (lf 3211535) (lf 101716168335497)) (node (lf 12550856883) (lf 51133398294605) (lf 3473749) (lf 12550856883))))) (node (node (node (node (lf 1161947396767268868) (lf 169328347742228) (lf 121510733455565) (lf 3424599)) (node (lf 1237015) (lf 4228341815) (lf 136904835915945) (lf 17046683653)) (node (lf 10805829787) (lf 128107668906181) (lf 15168323762) (lf 100067638165556)) (node (lf 6789194545579406164104) (lf 51132995510293) (lf 3391763) (lf 6789194545579406164104))) (node (node (lf 237585) (lf 855785096552530086) (lf 8523604047) (lf 3424613)) (node (lf 117659959279767) (lf 140200551866527) (lf 1062978719843958954) (lf 10201735192)) (node (lf 270361) (lf 129207314800843) (lf 1702429935492874298) (lf 128655075131446)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3408169) (lf 4094042157))) (node (node (lf 1433745) (lf 1531963) (lf 1144036915261587614) (lf 3408241)) (node (lf 1269787) (lf 1859781) (lf 7449960527) (lf 14630920282)) (node (lf 12080971941) (lf 15906480325) (lf 140754603065534) (lf 2031816)) (node (lf 4228259887) (lf 136903762043081) (lf 3359031) (lf 4228259887))) (node (node (lf 1234000593027235859) (lf 1548349) (lf 195720318058532) (lf 3473791)) (node (lf 10805813403) (lf 56630687948871) (lf 140203773452495) (lf 119856968712216)) (node (lf 126455515512999) (lf 16040714439) (lf 3383707) (lf 139652607492186)) (node (lf 8781505959783715651750) (lf 121510733373595) (lf 3547567) (lf 8781505959783715651750)))) (node (node (node (lf 565253) (lf 846777897163571348) (lf 14832853149) (lf 3391835)) (node (lf 47832447000599) (lf 4228309039) (lf 136355080093864) (lf 12080021511)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 136904835801273) (lf 117659824472116)) (node (lf 8560118009301034107016) (lf 1531274456545656852) (lf 3277079) (lf 8560118009301034107016))) (node (node (lf 1286289) (lf 855784546461073558) (lf 69825364418591) (lf 3359079)) (node (lf 1261025489527685140) (lf 1144019321196232862) (lf 7315742797) (lf 12080783412)) (node (lf 2886000675) (lf 5167996997) (lf 15906611389) (lf 116560715481146)) (node (lf 11879686315) (lf 1540282755446259734) (lf 3522857) (lf 11879686315))) (node (node (lf 1695919) (lf 105016045559963) (lf 193520355475536) (lf 3506545)) (node (lf 120409073901723) (lf 1728715) (lf 7449927727) (lf 15704662122)) (node (lf 56627600613411) (lf 5302214727) (lf 17249059064) (lf 126458065109076)) (node (lf 4228243495) (lf 119311307448473) (lf 3506487) (lf 4228243495))) (node (node (lf 46732801122323) (lf 4094074925) (lf 196819964190790) (lf 10200743941)) (node (lf 10805813397) (lf 15503794375) (lf 1076488969238724782) (lf 139648178307096)) (node (lf 22542605918217) (lf 663631) (lf 3178765) (lf 16644915306)) (node (lf 401453) (lf 999920078253801626) (lf 3211591) (lf 401453)))) (node (node (node (lf 581639) (lf 1499191) (lf 1826911) (lf 3408225)) (node (lf 84022336846697872777953286) (lf 8523341855) (lf 131407546245323) (lf 14227767303)) (node (lf 14966579351) (lf 1663051) (lf 136904768684216) (lf 16644472884)) (node (lf 102816082665643) (lf 990910679573217476) (lf 3473689) (lf 102816082665643))) (node (node (lf 1679517) (lf 101717107875993) (lf 140202699612367) (lf 3506535)) (node (lf 101715094462601) (lf 4228259873) (lf 893005) (lf 12483436602)) (node (lf 3557072931) (lf 6241755205) (lf 15839494332) (lf 128655343566906)) (node (lf 11879686309) (lf 999917878962176198) (lf 3440941) (lf 11879686309))) (node (node (lf 270353) (lf 105015911276699) (lf 193520221159456) (lf 3187075)) (node (lf 4093878299) (lf 5704884293) (lf 69826438291535) (lf 17046839422)) (node (lf 56628003266595) (lf 7449862223) (lf 3219847) (lf 119861129461846)) (node (lf 11879702699) (lf 1117012018962530456) (lf 3309887) (lf 11879702699))) (node (node (lf 46732801187861) (lf 103916399665309) (lf 131407277777095) (lf 12482723845)) (node (lf 14832345237) (lf 14430101703) (lf 7315529777) (lf 13423149096)) (node (lf 1333091880732491784) (lf 114912656949392) (lf 3293453) (lf 1333091880732491784)) (node (lf 97318457376912) (lf 6241869909) (lf 3375445) (lf 97318457376912)))) (node (node (node (lf 110512261243017) (lf 101717107957927) (lf 6376087583) (lf 3514795)) (node (lf 118209782210711) (lf 105015911309487) (lf 131407411962027) (lf 15704342535)) (node (lf 270367) (lf 15772262603) (lf 1040443) (lf 116560447045686)) (node (lf 102266259734699) (lf 990910679573102740) (lf 3490077) (lf 102266259734699))) (node (node (lf 385041) (lf 136901614280873) (lf 1144036915530088654) (lf 3506539)) (node (lf 7969714099905612644488) (lf 175925887369248) (lf 130307833036972) (lf 14228267092)) (node (lf 3557138469) (lf 14027432133) (lf 141304358887615) (lf 14362935382)) (node (lf 15906349229) (lf 999917328870719638) (lf 3424565) (lf 15906349229))) (node (node (lf 1319057) (lf 855787295844221082) (lf 7315431461) (lf 3416479)) (node (lf 4093878293) (lf 14295867589) (lf 131407411994831) (lf 102264782405656)) (node (lf 127005338443943) (lf 13893198023) (lf 3449251) (lf 139652339056726)) (node (lf 16040452267) (lf 122610379350227) (lf 3440961) (lf 16040452267))) (node (node (lf 117110136348821) (lf 12685058221) (lf 1044962122311188646) (lf 14630469637)) (node (lf 6375612447) (lf 128107668906183) (lf 202317387923504) (lf 126455112319016)) (node (lf 128105521160359) (lf 14698602707) (lf 3244303) (lf 128105521160359)) (node (lf 102266796671155) (lf 51133398294557) (lf 3490133) (lf 102266796671155))))) (node (node (node (node (lf 73733) (lf 1387141674136010772) (lf 14832853205) (lf 3473751)) (node (lf 47830433718291) (lf 4228341807) (lf 128108608430249) (lf 1187847)) (node (lf 10805829783) (lf 128106595131529) (lf 141303956185305) (lf 102266661453876)) (node (lf 8560081976655523119240) (lf 186923151433796) (lf 3162391) (lf 8560081976655523119240))) (node (node (lf 368657) (lf 855785096552530070) (lf 8523603999) (lf 3457381)) (node (lf 1253401) (lf 140200551833775) (lf 1071985919098699946) (lf 11274616849)) (node (lf 88521290514576) (lf 15772377291) (lf 17248919773) (lf 16644489270)) (node (lf 7315267629) (lf 188022797295638) (lf 3424553) (lf 7315267629))) (node (node (lf 1695889) (lf 4094124075) (lf 6376104017) (lf 3441009)) (node (lf 10404369013426501156891) (lf 1663175) (lf 7449960495) (lf 15435874321)) (node (lf 12081004709) (lf 15906611405) (lf 140754602934462) (lf 17047289982)) (node (lf 7449485359) (lf 119311441666201) (lf 3408183) (lf 7449485359))) (node (node (lf 1220629) (lf 4094124085) (lf 195720318058532) (lf 3506559)) (node (lf 10537361557) (lf 1468229558850871302) (lf 140203773452463) (lf 126454038577176)) (node (lf 126456052433063) (lf 16040845519) (lf 3178761) (lf 128658296356966)) (node (lf 3288719401) (lf 122610245001371) (lf 3178821) (lf 3288719401)))) (node (node (node (lf 73735) (lf 828761849185206420) (lf 14832804045) (lf 3178845)) (node (lf 47830836371475) (lf 4228309023) (lf 128108541313192) (lf 12214255623)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 140754200363224) (lf 119858847760436)) (node (lf 1400875) (lf 121510330785941) (lf 3375385) (lf 1400875))) (node (node (lf 1417361) (lf 101717107974313) (lf 122610245099727) (lf 3408231)) (node (lf 1261021641035644936) (lf 1144019320927797406) (lf 7315742765) (lf 12214255633)) (node (lf 1306066984232058915) (lf 5436448837) (lf 17181802716) (lf 117660227125306)) (node (lf 11611234469) (lf 119311441748119) (lf 3162411) (lf 11611234469))) (node (node (lf 113261375897744) (lf 103916399648923) (lf 193520355475488) (lf 3539313)) (node (lf 102265185861787) (lf 1859787) (lf 8523735119) (lf 2031633)) (node (lf 30239724216359) (lf 6375989323) (lf 3162371) (lf 128657088397396)) (node (lf 7449468967) (lf 136903762026649) (lf 3522871) (lf 7449468967))) (node (node (lf 29139004497941) (lf 4094074909) (lf 196819964190758) (lf 11274616837)) (node (lf 12684894365) (lf 118211393167559) (lf 1144045712696787118) (lf 98967321215016)) (node (lf 1333091880732508196) (lf 663629) (lf 3195149) (lf 139653681234026)) (node (lf 401449) (lf 990912328639266970) (lf 3162443) (lf 401449)))) (node (node (node (lf 1122313) (lf 170428463505446) (lf 6376087639) (lf 3440993)) (node (lf 100615985504407) (lf 69823216705591) (lf 131407546245291) (lf 14362001415)) (node (lf 14966841503) (lf 1486237360290627659) (lf 1153058409375531192) (lf 139650057355316)) (node (lf 129204361732267) (lf 990910679573217428) (lf 3490073) (lf 129204361732267))) (node (node (lf 1679533) (lf 136901614297257) (lf 140202699612319) (lf 3539303)) (node (lf 101715094446217) (lf 175926021685296) (lf 892973) (lf 1638417)) (node (lf 29140078370853) (lf 14027432139) (lf 2089087) (lf 16644522042)) (node (lf 12685025453) (lf 999917878962176150) (lf 3457327) (lf 12685025453))) (node (node (lf 401425) (lf 105015911211163) (lf 15772475619) (lf 3195259)) (node (lf 2214830101) (lf 1459212463857246212) (lf 69826438291503) (lf 92369177608216)) (node (lf 56628540137507) (lf 14027448523) (lf 3227907) (lf 126458199326806)) (node (lf 12819243183) (lf 1117012018962432152) (lf 3350935) (lf 12819243183))) (node (node (lf 99516339658901) (lf 12685107381) (lf 131407143297191) (lf 1638405)) (node (lf 14832607389) (lf 15503843527) (lf 202317522370640) (lf 116559507521576)) (node (lf 101716168335525) (lf 14430150867) (lf 3326221) (lf 101716168335525)) (node (lf 12282405043) (lf 6241869901) (lf 3391829) (lf 12282405043)))) (node (node (node (lf 92369178460297) (lf 105015777091735) (lf 6376054863) (lf 3539297)) (node (lf 100066162573463) (lf 105015911309471) (lf 1071986469458690250) (lf 2031623)) (node (lf 2214830105) (lf 129207314784459) (lf 876635) (lf 117659958689846)) (node (lf 128654538801323) (lf 1761367) (lf 3391779) (lf 128654538801323))) (node (node (lf 647185) (lf 136901614280857) (lf 1004422578034032798) (lf 3285391)) (node (lf 7969822186296669536392) (lf 1630405) (lf 1957999) (lf 14362001425)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 141304358756543) (lf 14631370842)) (node (lf 8707709976289488486564) (lf 119311441764553) (lf 3473717) (lf 8707709976289488486564))) (node (node (lf 1450129) (lf 855787295844155546) (lf 23891640388) (lf 3359103)) (node (lf 6241361941) (lf 117111747322053) (lf 131407411994799) (lf 13423018008)) (node (lf 127005875314855) (lf 14966972619) (lf 3482023) (lf 126458467762266)) (node (lf 12819226791) (lf 122610379350219) (lf 3473729) (lf 12819226791))) (node (node (lf 98966516727957) (lf 12685058205) (lf 1071984270166769830) (lf 15435874309)) (node (lf 4228112407) (lf 119310502125705) (lf 1859795) (lf 128654135607336)) (node (lf 128104447402121) (lf 1761491) (lf 3260687) (lf 128104447402121)) (node (lf 1482805) (lf 6241820749) (lf 3539285) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f23b9c07b0731 0x26c1dc477582be 0xb14160849e8eef 0x1dee2bd80408ef3) (w 0x1042a986590af5 0x55c0ac8553800a 0x1dfe19082d08efb 0xbcc1da478185d2)) (q (w 0x1dd628087748f07 0x1e1625d84b90071 0x150a3c3c54b0a89 0x4c423047898a96) (w 0x1e3633085c48f17 0xac2a786550ad9 0x12923c8c0050f1f 0x123c9c45b064e))) (q (q (w 0x1304237454f8a9e 0xac2aa856e8f2b 0x151a2b7c57b0aab 0x9ec3c2457b8a96) (w 0x1e6620580388f2f 0x1e3e002813d0f1d 0xe223cdc5650be9 0x115c282479d80da)) (q (w 0x156c2dd82028f3f 0x10dc21a804e8f43 0x125c29d85308f47 0x1e9e24c85048f4b) (w 0xe243cdc79b0c01 0x23403987a9874e 0x1eb60a982168f57 0x189a3d7c08d0431)))) (q (q (q (w 0x10ec2a447b18abe 0x192c31947b3854a 0x1df23dbc5cb0f6b 0x97a3dcc0930122) (w 0x93c1f547bb832a 0xcec29747bd8a06 0x1f0633085a28f7f 0x11bc3e1c16f0c5a)) (q (w 0x1f160f781530276 0x1f1e19d81b30071 0x13a3e4c1e3009d 0x1f223e5c4e706ca) (w 0xf041db47c986ca 0xce43df47cd86ee 0x1f3e1a180388f7f 0x16e43e8c6610c59))) (q (q (w 0x11f427f83b88fa7 0x1f561798483078a 0x1f5e0fb82330451 0x1f661bb83bf0771) (w 0x10a621482e50745 0x198a3edc2f308f9 0x11b23eec6050ca6 0xd5617283a306aa)) (q (w 0x1f7e00580090409 0x197a3f0c4310779 0x1ec42df47e38cc2 0x1f9e10284630fcb) (w 0x17da3f4c23d0a29 0x18742e047eb8cba 0x1fbe10287ed8bfa 0x1fc6313864b0bf5))))) (q (q (q (q (w 0xb8c1dc47f38716 0x1fde2b085fc8feb 0x1fe632e85bb0409 0x11ea2e1c5630b85) (w 0x241c547fb897e 0x5c433747fd801a 0x16a62af85a88fff 0x20060fb8233044d)) (q (w 0xfba401c27704b9 0x7bc0ba4805864e 0x20260058007100f 0x1772405c4890fd1) (w 0x19842ec480d8ca6 0xe52408c5c5101f 0x18742cb481385be 0x20563c685a28b2f))) (q (q (w 0x19743114817842e 0x206e32e85ba9033 0x2c00384890ffd 0x207640d85da8fff) (w 0x13a40fc2330a25 0x206c2c8482183be 0x1c05982071047 0x11e2412c00b0012)) (q (w 0x13942a1482785e6 0x1692415c4391053 0xa8412e482d9032 0x57c23d482f83f6) (w 0x20ce264846e9063 0x118a41ac4c908d9 0x188c41bc00d0016 0x109429c48398ab6)))) (q (q (q (w 0x203640685a69077 0x16b22d3c6530b4d 0x20b441b45ad8ac6 0x20f61198514905b) (w 0x20fe2fb865d0c29 0x49405988390b21 0x2ca41cc009000e 0x14042504841824a)) (q (w 0x157c31388369087 0x1042ac8582908b 0x160e32c85d08ab3 0x18822e8c82d0ffd) (w 0x6e410747ff8fa2 0x54c3eb8672905b 0x1744337867f0292 0x19da2e8c80b0906))) (q (q (w 0x198430048479016 0x211642285fa9093 0x194c302484b8ffa 0x213e3308620909b) (w 0x1452428c65d0b49 0x18041d148538792 0x212c33c48558aca 0x16944034857879e)) (q (w 0x19bc10285bb0ab6 0x1c11f82410ce2 0x20e4336800b0012 0x215c28a48078d06) (w 0x201c34188390cda 0x157c3138462900f 0x211c01148598bf6 0xe2c33c807b017e)))))) (q (q (q (q (q (w 0x19ac00680090ba2 0x141c41c866d010a 0x1a0c40388450a12 0x17443f386708ba3) (w 0x1746006800b0012 0x144a403c23f0a21 0x20243374845847e 0x156c28985a50482)) (q (w 0x211433882050b76 0x1744005800910ae 0x174634188390cda 0x85a404c5610c51) (w 0x21442dd48478292 0x214617884788b77 0x33a3ccc40d0f31 0x215e1f883e9081a))) (q (q (w 0x216e3ae83c10ea5 0xfaa42ec15f0315 0x19542f7485f86f2 0x21863f284608bdf) (w 0x1ae2166c2cd0a09 0x1cc1014863861a 0x153e2a8854e90cb 0xe222a8c7f308bd)) (q (w 0xf4435287f380e6 0x21a628c86d490cf 0x1ad22b6c56d0055 0x121c23c486b8a42) (w 0x21be28c86cc90db 0x59a438c4ab08c1 0x4940584873846e 0x49413382b890eb)))) (q (q (q (w 0x21e628f86c490ef 0x21ee08e828f0575 0x21f614780930431 0x12240c388730319) (w 0x1ae402f805b008a 0x4c4368887388d2 0x6a40d182bc90ff 0x15be2b780409103)) (q (w 0x48405648838246 0x49415e406f80de 0x2216255845e8243 0xf4a443c62308bd) (w 0xea420382e3061a 0x158436286090a5e 0x23410d85cd0a3e 0x1a94030805b073e))) (q (q (w 0x222e1e286b89113 0xb4c44588890d81 0x1ac425e84ab110e 0x5240af850b0482) (w 0x1b442428187031a 0xc4017887f0d92 0x4c4366805f00b6 0x221e2a5852e90ff)) (q (w 0x21aa444c1f910d5 0x2224105886b84ee 0x1ac0388790911b 0x223e343866b00a2) (w 0x204444886b0421 0xb435c83cb07a2 0x4ec35681310d9a 0x163a435c87f0d52))))) (q (q (q (q (w 0x84a43fc5c50cc2 0x117a448c02d0102 0x12c6258889385aa 0x1b4244ac15308e1) (w 0xa1410c486b90d6 0x1ac444cc08d112f 0x494056489b83ee 0x8cc0fb820a913b)) (q (w 0x12143ca86c8913f 0x16c0c2818d0292 0x10c443c48a180be 0xa4436086d50a8e) (w 0x86c10b808d0506 0x61c35886a50292 0x4ec35482370482 0x142c098805f00b6))) (q (q (w 0x9dc10848798a1a 0x1b42452c0671147 0x229444e48a79116 0x7e445386c1011a) (w 0x8cc35885910262 0x21e4356823f0d4a 0x1b34435855b0b8e 0x222c36048a58da2)) (q (w 0x1ad41428219011a 0x8fc35886a5114a 0x1b3443c86ad0466 0x1b44435855b0b8e) (w 0x4ec44686ac90f3 0x1b4443c88a10d52 0x4c4435855b0c5e 0x1894230486b8d9a)))) (q (q (q (w 0x9dc03f455d8aba 0x1b3401685210d6a 0x158e2b185e290f3 0x1b322f1c0a710f1) (w 0x189c230487990d2 0x22361c485fb0abe 0x152c29983910101 0x29c43c86d1005a)) (q (w 0x108436a43918bc6 0x228611e85108bc7 0x1b44452c3d10d71 0x8a21c8c3910d4a) (w 0xb8c18648a7846e 0x22ae42485b89153 0x17c02d823710b9 0x22be25f846c915b))) (q (q (w 0xe241f984bd0a5d 0x1184313855f0bf6 0x1b34018802f0956 0x1ae41e586bd10d6) (w 0x83a458c8790a96 0x219c35688890286 0x1b3401786b90912 0x157c2fd850d0722)) (q (w 0x11322afc3f30c4e 0xf2c35c4889882e 0x14bc2af86bd1167 0x141c0178031097a) (w 0x157e43586cd10e2 0x1aa445ac1ef09f1 0x1ae443386ad047a 0x9dc40f82aa916f))))))) (q (q (q (q (q (q (w 0x128245cc0450086 0x127a45dc4a3059e 0x92c0ce48bd859a 0xbc2a285311176) (w 0x22ac10148bb808a 0x22fe0468073074e 0x23062b28601074d 0x10c05048c3811a)) (q (w 0x231e04683a6918b 0xe243f6c7ed0405 0x1cc10686ac9193 0x99c35a48cb80ce) (w 0x15842e68218919b 0x233e304808d050a 0x104a3d4c0670f51 0xf76018802d07ba))) (q (q (w 0x1ea604287a90d81 0x207c051823f0185 0x16c02187a90da2 0x10c05240a380ba) (w 0x234604180c28f53 0x16c01687a90472 0x164405647a980ba 0xe242fb81250ab6)) (q (w 0x1ea435288d380e6 0x1b442a580a30d5a 0x11c0218085088a 0x28e35e841507e6) (w 0x18543d4c125089d 0x1cc1c485f70ab6 0x235e09d820491ab 0xe242fe85610b82)))) (q (q (q (w 0x2f412080670d52 0x17402d88d50d4a 0x184c22748d98d7a 0x4941d386010aca) (w 0x1ac435288db811a 0x2364356881f047e 0x11c02184450a96 0x28c360841507e6)) (q (w 0xb4c09d84628147 0x18402d86b90616 0x28c28948d985c6 0x28c2a584448147) (w 0x28e36880470086 0x16c16582c50619 0x99446548dd80c2 0x17dc2f08389057a))) (q (q (w 0x185430d855b0ac2 0x49435481ef089e 0x2374352850d0912 0x156e35e86b907a2) (w 0x10541f985050da2 0x17321eec3dd0146 0x233246ec6090c3a 0x231c10186b103f6)) (q (w 0x15942b086010b82 0x219c03985f50bfa 0x231c46e889a8ac3 0x7dc0fc86b10d6a) (w 0x1a941e985610d5a 0x21522b0c6bd0d82 0x22942b0485585c6 0x11ba44dc3f30ac3))))) (q (q (q (q (w 0x226c36848cd82ae 0x28e051841507ba 0x127a1eec09b0181 0x207c358489b88ae) (w 0x2386329863091bf 0x194c2e448e38cc6 0x239628d86c48b93 0x1aa4473c15308dd)) (q (w 0x1cc10248e98912 0x8fc3d486a491d7 0x23be1e2851491db 0xbcc24183c50621) (w 0x17d2478c06100b6 0xb4c47483870fa2 0x16c175830b0622 0x23c436483c500c2))) (q (q (w 0x23d6254845e91e7 0x18b42b287790c42 0xc2c18882d311d2 0x23ca2b2c06100b6) (w 0x1af447886c90992 0x23ce36886b90daa 0x129c28281fb0339 0x13c4022802f08b6)) (q (w 0x1ad247bc047008a 0x14140fd88f98a3a 0x1b3436a88f708ae 0xfcc47986b10a32) (w 0xb4209837d07be 0x23ce36a80a30062 0x1ad435881fb04b9 0x14e428e82830522)))) (q (q (q (w 0x23ee22d849e91ef 0x104a47ec3c91089 0xb405188f30862 0x213c2e240a38062) (w 0x4ec10b8461109f 0x4ec23048f382a6 0x2406169839891ff 0xa0c481c4bf0a89)) (q (w 0x18b410b846f120b 0x240c27c45c58b8a 0x19c48049078506 0x242647886b89203) (w 0x1712485c45b0a09 0x1fd22e2c16f0f82 0xb6c18547c1810a 0x1ae4030805b05d6))) (q (q (w 0x28c35c83bf0146 0x2436260846c8feb 0x302487c13b0401 0x16b40ba49118472) (w 0x245603d80c29227 0x190a48bc1f904b9 0x101c21f49198cc2 0x1fd405180470086)) (q (w 0x1fd604283a68147 0x16c11f83cf1229 0x9641f8491580ba 0x96628183270f26) (w 0x1ae248dc54b0da1 0xddc3c1491d8616 0x248630e861a923f 0x1b52491c91b0a8d)))))) (q (q (q (q (q (w 0x18cc23649258a36 0x249e1d186070c96 0xc420988b30da1 0x15f402048b3805a) (w 0x8643dc82168afb 0x24ae13285309253 0x231c14888dd0431 0xddc1da492d811a)) (q (w 0x92416684a4925f 0x151c45c82810496 0xbc016854b0a62 0xb3632586488493) (w 0x1a92498c66509f6 0x1ab2499c085017a 0x249248ac6a5122a 0x177a492c6c50a96))) (q (q (w 0x120c35c4935859a 0x207c47486b0926f 0x189431888ff0d5a 0x22d2318c4890d52) (w 0x1aa431886530c8e 0x1b2428786b90912 0x12a422d82488c63 0x24dc27684bf0c62)) (q (w 0x11402385430a1e 0x28c49288e50daa 0x9dc15542499166 0x23960fe85049167) (w 0x18402d82db0625 0x24e63da8606924b 0x150a124c2490da1 0x7ec067493b89b6)))) (q (q (q (w 0x150a49ec043005a 0x22be41a86d5115e 0x24fe021802d019d 0x1b32491c0a31245) (w 0x14124a0c51908b6 0xc9c24f42218442 0x173e2f285ce9287 0x11ca48fc3bf123d)) (q (w 0x172c32586330992 0x90435481530432 0x21402186c9013e 0x144c17c86b105c6) (w 0x1b441db83b50522 0x28c12486c106fa 0x250c43744738d62 0x11c4a0890909e2))) (q (q (w 0xfc2437c6d5008a 0x149c4374909858e 0x92436086d108e6 0x24f448444738daa) (w 0x24f6329859290df 0x21bc282845b10f1 0x9241be8473076a 0xed2239c6c10146)) (q (w 0x28c437c37d0596 0x24224a1c2490d82 0xaac4a1850504aa 0x152c2a38513043e) (w 0x10c1db83b508e6 0x1b041be80a3008a 0x1b4444586d10492 0x151c43c421f8d82))))) (q (q (q (q (w 0x10c11982770556 0x22943524473808a 0x14c423986ad00e6 0xbc01888b1097a) (w 0xe0428244738a22 0x157c051847290f3 0x11ce12484070d7a 0x11cc2afc54b10d1)) (q (w 0x194c31244738d9a 0x157e2af850e9117 0x1b324a1c1fb0a09 0x117a239c4730abe) (w 0x24dc239455f8fe2 0x251632985f888e7 0x248c28785e30ac1 0x24fc12c82550a4e))) (q (q (w 0xfcc282832707e2 0x115c10f839f0146 0x924203893708e6 0xe8c171886288e7) (w 0x16c33186530c0a 0xe04239456180c2 0x7ec11644738492 0x13242a186d48bc7)) (q (w 0xb8c48e4863897e 0x13f248ec06100b6 0x24fe254892383de 0x1b34276878910d1) (w 0x1a92434c045008e 0x19c05480850176 0xe241d3844f11da 0x19842fc86050c26)))) (q (q (q (w 0x16c331865f0ca6 0xf8c3d340a980ba 0x7ec12e853104b6 0xa4435a86b104ee) (w 0x2a429c851d0506 0x1b5421084c907e6 0x1b2412484070d7a 0x1412054c21f08e6)) (q (w 0x14b447b855b07c6 0x87c21083f3080e 0x11cc36484c90492 0x156c45e465f8daa) (w 0xa4435881fb0cbe 0x13c421084c90a72 0x21a436a8047008a 0x92420383f30146))) (q (q (w 0x156e10f84730d92 0x194c2fc88670d71 0x156c47c45f98cc6 0x1b5405486ad0bf2) (w 0x1af41f980a310d2 0x2a62398249080e 0x108447b83e511f5 0x1b242648249043e)) (q (w 0x1de42b0455b88e6 0x14ac29385070ab6 0x1b5427884210152 0x11cc4348045008e) (w 0xae2054c0a3043e 0x152c457455b824a 0x158605184730d92 0x5b444784b708c1)))))))) (q (q (q (q (q (q (q (w 0x227423780b1029a 0xc3424486a905aa 0x16c2b082e30742 0x4942c9862500c2) (w 0x218c35c83d10d4a 0x101c35e80a90a96 0x28c10f84730d92 0x1af41c382d30492)) (q (w 0xe8612483f3080e 0x1ac413281f71195 0x1ab428688e90ab6 0xf44433830d0d4a) (w 0xe2417182d30d72 0x16c2ee846d070e 0x1e2c448456180c2 0x1ab425482330b27))) (q (q (w 0x156c13282670a62 0x186c35a861d0bc2 0x494358844f0542 0x1ae41e886a5118e) (w 0x194c31286050742 0x87c20386bd0ac2 0x11cc364886307e6 0x152c05185470506)) (q (w 0x1aa21d0c2490152 0x13e409881ef10e6 0x99429884a908c2 0x1ae41e886a50ab6) (w 0x192c2ed86450c4e 0xe842fb85fb0cba 0xa0c23986c910c6 0x2a42a580a30a8e)))) (q (q (q (w 0x12a445b85928743 0x1ab42ad82650a62 0x1ae41e888670d4a 0x188c2fb86430bb2) (w 0x18bc316865d0cc2 0xfcc20386bd0742 0xa0c23986c910c6 0x152c12480a30a8e)) (q (w 0x202446c40a98152 0x12241c386a90bfa 0xb8c48e831105a6 0x108426486b9124e) (w 0x33a1d0c06100b6 0xe041f8850504aa 0x24ca2b0c2c1058a 0xe241d4806700e6))) (q (q (w 0x197432585f70c0e 0x2474236862f0c66 0x152c2a388630ac2 0x10c01683a10daa) (w 0xe8635e805d00b6 0x22e429884a90c61 0x1b242a5854710c6 0x159429388de8ac3)) (q (w 0x247428c86cd0ef2 0x132449386b905c6 0x158436a84f10842 0x11c1f983a10d5a) (w 0x92420380a3008a 0x11cc36480a9043e 0x2a642c83868147 0x7dc10fc45b10f1))))) (q (q (q (q (w 0x15fc31f858c8493 0x1b421d0c041012a 0x9b410044738146 0x1cfa2b2c1370ac3) (w 0x8022bfc7630796 0x19542bc458d8fca 0x164e07483ee8af3 0x178609d858d11fd)) (q (w 0x17de154843b0a8d 0x17e61bb83c1072d 0x80a2fec2a7009d 0x3a406746059046) (w 0xfc416383bc8c37 0x1caa311c10f0226 0x148c3b046258a42 0x18c614282168c4f))) (q (q (w 0x82c319c0f30101 0x45c156465f841e 0xd401b82808cc3 0x114c1a583a28f17) (w 0x103c01c434b883e 0xa7c3e447a78822 0xae440786009013 0x1f32300c125118e)) (q (w 0xe2407c113022e 0xfa40de80e90f7e 0x101c299885f10b3 0xcc25e485f86f2) (w 0x57c1124863806a 0x1042bc856690cf 0x21ce21083a690d3 0x18b243cc51b0e95)))) (q (q (q (w 0xdf4282462d9232 0x22462188548911f 0x145244ec2eb0769 0x7e412d48af8912) (w 0x22e617583b8916f 0x22f624483c50a2d 0x231a465c3d10a29 0x23437047dd8fba)) (q (w 0x741e880c091b3 0x23a6171847891bf 0x7405d48ed897e 0x12241e8851691ef) (w 0x23e624485108a2f 0x96a2f4c6590bd1 0x210c12d49198336 0x192432586189087))) (q (q (w 0xac30885748c93 0x7440e782168aeb 0x24ce0d9819e83a3 0x96a2bcc5790081) (w 0x1e1429849478332 0x252e28c874e9293 0x9724a6c11104b9 0x197431c494f81d6)) (q (w 0x16f632985bc8c73 0x1202329c37d0769 0x7ec433495188ae 0x25560d681f292a7) (w 0x49a4abc141033d 0x17c0f9412780ba 0x4a602e812883e7 0xdca0fac05f03e9)))))) (q (q (q (q (q (w 0x1841ba437380c2 0x22b624288ac86eb 0x6a4aac05f12a9 0x1c00c401b800e) (w 0xb5e00682d68033 0x252173c01505cd 0x2c09f40958022 0x200e0fc8802827f)) (q (w 0x145a46fc24111bd 0x152c45d45178482 0x1df6009877c9177 0x123dcc0110f71) (w 0x15cc01540058aae 0x15c62b8802a8aaf 0x102015c5770055 0x161403240418b02))) (q (q (w 0x38e2ce80e280cb 0x6aa097c59f025d 0x16dc0e941ab8b6a 0x15ce32d852483a7) (w 0x74a292c6570a49 0x187430441d38c96 0x38e30e80e28aef 0x18322c0c5e50b31)) (q (w 0x197403245858cba 0x4be32e812e80cb 0x16ba2c3c6550b0d 0x19642d845998caa) (w 0x167e32c85f08b3b 0x15aa292c6590a49 0x19442c5456b8ca2 0x168632885a08b17)))) (q (q (q (w 0x155a002c6510009 0x184402045578c7e 0xae2eb802a8083 0x6200dc00f0035) (w 0x14c00d4019801e 0x6602980188037 0x13f20eac1d512a9 0x11822d7c4510c92)) (q (w 0x231c00c45b18272 0xada2dac15302e6 0x54c2dbc2171022 0x6cc25345d7850a) (w 0xc9c16845e5893e 0x182614282b68be3 0xf2c306c4830a29 0x8340dc81428c23))) (q (q (w 0x8e438241b9841e 0x3d41ca420f8db2 0x234390461d8732 0x16c011463f8dca) (w 0x192e0a182128047 0x292328c45908f1 0x237410d4655822a 0x4540504657874e)) (q (w 0x196e1bd890a8cb3 0x10f6220804b0879 0x13c4220c0490889 0x11d41dc465d86ce) (w 0x110c024811509e2 0x1ca24aac43d06ce 0x2256381876b112a 0xb424acc111019d))))) (q (q (q (q (w 0x6724adc36306be 0xd7c2f2c4a70bca 0x444068495d809a 0xeae04683aa92bf) (w 0x25861b7836d0add 0xc424b1c2cb0771 0x13a1acc35906c6 0xee24b2c4390876)) (q (w 0x65c2514967857e 0x1d7420b8764832f 0x106c210875492d3 0x146c398496992d2) (w 0x99c487496b8a3a 0x1c3c20b870c921f 0xffc16a838692db 0xd141a1852e92df))) (q (q (w 0x1d924b8c7bf05a2 0x25d628e89738a46 0x175a4bbc2390a21 0x1b14027497983de) (w 0x16402a84528d8b 0x25f6241850e92f7 0xf3c4bfc2390a25 0x260e25785549303)) (q (w 0xada4c2c2970431 0x3dc209498783de 0x262e0f781209313 0x154a4c6c09b044d) (w 0xeda4c7c151029a 0xddc1e189918136 0x118c48082049327 0x1ca2480c8191036)))) (q (q (q (w 0x48430486ed0472 0x265e09d8900932b 0x2666363869b0add 0x1fca4cdc3c10a1d) (w 0x8124cec0730fde 0xffc2aa499f8fca 0xb042c949a18802 0x101c1cd83450072)) (q (w 0xfba2c9c1bd06f2 0x3cc01c87bf12b2 0x6f41bc885f0b26 0x164e20385330a5e) (w 0x14cc297885907d5 0x217e09d846690b3 0x256625a836f09ed 0xae24d1c0750405))) (q (q (w 0x269e13389a5823a 0x1cc2ad881d0405 0x13dc0f389609353 0xf444be41e789f2) (w 0x26b61e2897c9357 0x15b44d082d50719 0x5ba1c6c5790ef6 0x5d20e3c1c7039e)) (q (w 0x1ca20e7c05300ae 0x99c4d449af850a 0x53400c81709363 0x16940b749b38ad6) (w 0x26de4d087f2936b 0xfcc4dcc2650a65 0x26f603880b29377 0x1c5a4dfc4c90e21))))))) (q (q (q (q (q (q (w 0x165c05749c18a3a 0x248422740af8b82 0x40c20f877a9387 0x2716356804e8207) (w 0x5c24e3c0e700fd 0xcc422741718276 0x4441f749c988a6 0x27364e383ee9397)) (q (w 0xe224e7c28b10ed 0x274e20089d180ea 0x13e24eac9cb07d1 0x99c4c349d7896e) (w 0x1e0e1e2878293b3 0x276e24f852707d1 0x244604d83c91221 0x302306c3d10c19))) (q (q (w 0x209a4eec09b0792 0x1644b049df8906 0xde4203839693c3 0xddc1df839493c7) (w 0x113407e845493cb 0x27a628e877093cf 0x15c24f5c5630c3d 0x1fd43ae49ed8ad6)) (q (w 0x46414189dd0456 0x5c0a487290dda 0x48415e8995056e 0x176c0ba816f0c12) (w 0x16e440d85a91092 0x99c09d890f0b7e 0x40a4f7c70303de 0x1d7425a84b70aaa)))) (q (q (q (w 0x48c22489dd09fa 0x73439486ed0232 0xaf44ca82b7002e 0x5d40b786090242) (w 0x206c16685a90bb6 0x27bc09d890f0b7e 0x1a144f4826703de 0x147438186d30d42)) (q (w 0x27760a6846e932b 0x27024f7c1250575 0xfec1c34995932a 0xb5425a885e87f7) (w 0x5400883a890bf 0x27ce09d81ce93e3 0x27d602c805709f5 0x1ec44fbc13b10e1))) (q (q (w 0x6f414049f98b7e 0x27ee2c0860a8503 0x17443ef80af0cd9 0x1792004c009000e) (w 0x1a410140af8a02 0x8640e6821a8bcb 0x27f6086809e8fbf 0x27fe21c84e50a91)) (q (w 0x1e3a500c2330449 0xa8412d478f826a 0x89414f80a09407 0x15e2502c2330fae) (w 0x281e10c87df051e 0x22d4504c8190c89 0x72409681909417 0x9740d88262825b))))) (q (q (q (q (w 0x1e863d085c68393 0x1fb41c54a0d8432 0x32c1f747ed80e6 0x28461fa87f2941f) (w 0x9e413d83450071 0x164c20385330a5e 0x285628f876e9427 0x14bc13e827f0f9d)) (q (w 0x9fc01c47cf8a62 0xb942a94a1784fa 0xea449c84709433 0x286e03d820c9273) (w 0x4f42304a1d847e 0x28860858126943f 0x1512511c2d50f21 0x41c0934a2589b6))) (q (q (w 0x1fb2513c0c3017e 0x7bc30447ed84ce 0x267e4cf84668c13 0x5ba514c15302dd) (w 0x9042894a2b83de 0x1f9a517c3c9145b 0x26409347e78276 0x97a518c0c3017e)) (q (w 0x802519c1170222 0xa4410b4a359256 0x28e60cd84a0946f 0x13e22b0c13d0ac1) (w 0xe2251dc1e903a2 0xe2206ec0e101ba 0x37415c80db01ae 0xcbc198838681af)))) (q (q (q (w 0xaec06c82b681b7 0x376267883a81b3 0x86a070c289134d 0x24c1d343318f1a) (w 0x269e172846c9077 0xe6a2e9c5570ba5 0x28fe2038a3d86f2 0x22614c80890431)) (q (w 0x231a14cc1630901 0x1fac3f94a41882e 0x291624285149487 0x268a083c1070149) (w 0x76425049a384de 0x29260cd8262948f 0x802525c26d0405 0x96a526c26d1102))) (q (q (w 0x13d415e4a4f8546 0xada528c45509eb 0x156a529c1cd0386 0x1cc0564a558506) (w 0x77c0b24a57824a 0x296e150854894b3 0x127a52ec1d703e5 0x29861f48a5f86ce)) (q (w 0x15ba531c417074d 0x2782532c293052a 0x291a533c26d03d2 0x1512523c16503c2) (w 0x12a451a4a6983c2 0x29ae04e822c946b 0x1fe2536c2830a8d 0x4e40b747f98276)))))) (q (q (q (q (q (w 0x10ac1d341eb83d6 0x105c1d1442b8116 0x29c608680a094df 0x7bc45a8905056d) (w 0x115c26f8a38920b 0x29ce04680ac9473 0x1e4253ac1350409 0x118453bc1390266)) (q (w 0xe9c07e80ac94f3 0x71c23740fd8116 0x69c2aa4a7b82a2 0x69e4c7877b02de) (w 0xd461d48351074d 0x29dc53c8a7b034d 0x263e16a878e834f 0x14e253ec4210899))) (q (q (w 0x24b253fc42d052a 0x8f40a14a818842 0x1202541c20d0422 0x342542c45709b6) (w 0x6dc0f94a8781d6 0x3dc075825e836f 0x26e64dc82029513 0x2cc4db85690035)) (q (w 0x26de03981251496 0x196a545c0510cd6 0x7b42b74a8d83ee 0x2a3e24486b88adf) (w 0x1c4438289790e0d 0x13043894a918dde 0x2a56079807e9527 0x113a54bc2c9061d)))) (q (q (q (w 0x29f254cc1230802 0x13a53ec36f07fe 0x20fc1c44a9b8d4a 0x2a7603a8a99107f) (w 0x11e254fc07d01a1 0x2c2334aa185da 0x45404f4467801a 0x2a96358804e9547)) (q (w 0x11ea553c2ed08f9 0x9fc2994aa982ba 0x7e450d4aab8f0a 0xd1c07b8038955b) (w 0xddc1e08394955f 0x8f411f801e9563 0x15662ac86409567 0x9d613982750071))) (q (q (w 0x89a320c1f90416 0x22da52cc22914b2 0x8dc28848b784ee 0x4ec430890e956b) (w 0x2ade3da883290c3 0x1b1255cc07b072d 0xe1c16183f507d2 0xe8c48e82d30582)) (q (w 0x11402180470d7a 0x10c05280c0923b 0x12f255dc05d00b6 0x1b5255ec52f08b6) (w 0x221a4a0c9410a96 0x250455e4887897a 0x2506051802f0062 0x2af6116817d044d))))) (q (q (q (q (w 0x113a4a0c9410da1 0x223c362411b8236 0x2afe35a81fb0a36 0xaf2560c78d0f5d) (w 0x241c15b4ac383de 0x2b160ce84a6920f 0x1eba563c32707d1 0x10b41d34ac98522)) (q (w 0x7a42b7442d8116 0x1a1c028866b0adf 0x2b3611c85149597 0x17402d802d11a1) (w 0x1ebc46e83aa80bb 0x1fc2fc48d18842 0x90435288d10d82 0x1224188851505c6))) (q (q (w 0x16c01683cb1016 0x28c358829100c2 0x229455d48d18d72 0x24b43524abb8482) (w 0x1ac436084211576 0x121417c8478925b 0x14e425f84c90d92 0x2b2a55dc2911282)) (q (w 0xaec1b7836d0112 0x24842b18a9908a6 0x198c33386690b92 0x22609282911576) (w 0x12241e287e90d59 0x5a435c8a8b1577 0x2b2e2de893d128a 0x258435c826f1575)))) (q (q (q (w 0x7a43bd89a108aa 0x185c15c82bb034a 0x10942138acb0bba 0x14433581250112) (w 0x1af435882910d0e 0x1ae2044c92d11a2 0x9041e4805d1016 0x234449680890d4a)) (q (w 0x24dc23d405d8da2 0x1744a0804502c6 0x132436484bf0da2 0x9c42c1877a8113) (w 0x37409c813b029e 0x17243f18461146e 0x191c321851d1116 0x99429a84a909f2))) (q (q (w 0x36415d82b7023a 0x1ac4148868700a2 0x1aa40f7808908e6 0x23c4360413980ba) (w 0x1f8c29c84210d72 0x1ac414881390bb2 0x173c51b41398112 0x160e0a9846f0c6e)) (q (w 0x1b42468c4b70ad9 0x2242c186c90272 0x176358805d0d52 0x1b1436081fb111d) (w 0x147428d84210d6a 0x11402180470a72 0x12a445a40899282 0x9944c341398a6a))))))))) (q (q (q (q (q (q (q (q (w 0x199416684730272 0x17404486690ac6 0x1aa445686d08113 0x2afa044c05d0112) (w 0x11402180470a3a 0x7dc50041399282 0x4e609c805c925b 0x21c1ff81a71515)) (q (w 0x271435288d5085a 0x2a6448e87d707a2 0x11c1c18873010a 0x14402280430cd6) (w 0x1084051805d0d0e 0x27bc48a47d78d72 0x1aa423181ef0276 0x2494185848905a6))) (q (q (w 0x16c3eb86bd0796 0x111436086c900c2 0x1ae429b80470086 0x11bc17182e50292) (w 0x2384490856308da 0x24f42d385bd109a 0x199c334888b128a 0x1b0421085390cc6)) (q (w 0x22436486d10272 0x146c1c086c48113 0x14140228043008e 0x1ad402e81fb1282) (w 0x6202ec0890516 0x120c55040898ad2 0x12fc4a084c90d92 0x17635c805d0da2)))) (q (q (q (w 0x141209cc2bf0621 0x238c29c466783ee 0x238e1bd83968faf 0x143a1c8c3910735) (w 0x136c44349158a96 0xbc018848308f6 0x250402e86d508e6 0xc625584f8805f)) (q (w 0xb8c17983a90d81 0x52401786d0910f 0x249620a8788923b 0x136248ec91d0d71) (w 0x4ac23044d98ab2 0x1b3426d88ba8257 0x17436a84a90956 0xe461c883948ab3))) (q (q (w 0x1fc24381f702c5 0x196c1cd847912a2 0xb41bd82db05da 0x11cc0538941008a) (w 0x17436a84db0d72 0xdec16d8390805b 0xb635c8473005a 0x120c45881390625)) (q (w 0x1b4409cc06100b6 0xb435e80730d72 0x212449283a28627 0x4ec03982050b72) (w 0x23c4360802d0d7a 0x1b44241847905c6 0xc4c26d89410d72 0x221a016c05d0daa))))) (q (q (q (q (w 0x1ac4046821b11ba 0x1aa4366c8ad0723 0x120c3608479005a 0xc4c26d86d111e2) (w 0x247402e86d51282 0x2474366402d8d72 0xc4e35c88f10d82 0x1b54119854b0a21)) (q (w 0x11e41c8848300ba 0xb4356891d1282 0x1ae447886c10906 0x1140b1802e8723) (w 0x8cc0dc402f8d72 0x1ab401786cd83ee 0x136c09c8067005a 0x1ae402e86d50722))) (q (q (w 0x86c4278464805f 0x21ac186808d05a6 0x22b440583130d62 0x2474030805b005e) (w 0x1b04241802d0d5a 0x136c2ac86b911e2 0x1b4402e86d50722 0xbe1d788c4805b)) (q (w 0x14440178a8f14b1 0x7dc119881f0a0a 0xbe01680a71282 0x1aa411e88bd0d71) (w 0xb343d788b50d82 0x12fc2ee85df0b92 0x22cc14285450572 0x9dc35a802f0d62)))) (q (q (q (w 0x99425480450086 0x11cc2a5852f0a66 0xbe092805d0daa 0x59a030ca8f0a21) (w 0x61a09cc02d008a 0x16e02f805b151e 0x18402d82370271 0x23fc23086a90262)) (q (w 0x1140218047138a 0x152c297802f0952 0x17436a84730da2 0x17e0fc850480b7) (w 0x4e602e891b0da9 0x17e43608a190755 0x80c03380730d7a 0x18411b86b1051e))) (q (q (w 0x1a1c028866b026a 0x1884424802d0d92 0x18ac2e185e50272 0x80409d86a900b6) (w 0x1140218047138a 0x105415e81c50b86 0x99415c82830a8e 0x158c09284730a66)) (q (w 0x1b5402d86d10c56 0x1b44017813900ba 0xbe14782b8805b 0x15d42b94051823a) (w 0x61e3f5838680b7 0x9c20e2c37d0fc1 0x9dc29a42718ba6 0x12a409c852e8627)))))) (q (q (q (q (q (w 0x211209cc6d10146 0x1b4401686a5114a 0x1a9412080608723 0x2412016c6d1005a) (w 0x4ec2ae85dd0c8e 0x99409c802d0d52 0x17436a80a30a66 0x10c1c889c50da2)) (q (w 0x1b442a58047008a 0x1fea016c05d0daa 0x7dc32f40438292 0x7ec1508224808b) (w 0x1761bb8504808f 0x17fa030c11d1105 0x4e605680a38b02 0x7bc40d85db0241))) (q (q (w 0xeae01688208723 0x2144027c02d009d 0x11960fd8a02875f 0x2572239c4ff12c5) (w 0x19fc4cc455986ce 0x174e0fd8a048ae7 0x263a335c0151431 0x2c53b46878016)) (q (w 0x13a402684ea8d4b 0xb4073803889d3 0x12ce2598a1e89d7 0x13a354c02d12c9) (w 0x4ec4ce46ad83c2 0x1ad608987c88d63 0x2b235cc7a10f5d 0x1cc09287af10fe)))) (q (q (q (w 0x78c27646bd811a 0x1b2627185448d83 0x1b4621c84e10a85 0x2762364c2a70d91) (w 0x24a236ac90f103a 0x7405f47a18b9e 0x1f86093812901da 0xdca3fdc15b0449)) (q (w 0x1c4219bc357066e 0x4ec37943579526 0x213e28e87069043 0x1c1a428c11d13c1) (w 0x741ea486b932a 0x221e29087129107 0xed2452c51b0e1d 0x146c38b48ad85de))) (q (q (w 0x22ce28c87169163 0x152245dc10d019d 0x121c3ed48c589ce 0xc8e191819e8fb7) (w 0x252429980f50419 0x14ba478c02d04ee 0x2522482c02d1556 0xb4205840d142e)) (q (w 0x83411987629237 0x18c44b491d83ee 0x148c34c86c30d4a 0x61c230838905aa) (w 0x176c44589450b92 0xa140f789ef0bba 0x8fc11e86e50df6 0x122439f40638a46))))) (q (q (q (q (w 0x18c3258511112f 0xfcc48e87210ec6 0x3d406984bb0952 0x2524208874b0a62) (w 0xb429189051236 0x24760ed819c80c7 0x2496122845b094a 0x180437d85170dc9)) (q (w 0x1c8414289790e7e 0x45421d88010eaa 0xd9c3af84e30d8a 0x151c5128545082a) (w 0x285c19c8265124a 0x148c031827d0a5a 0xb4482891b12ea 0x180648e84a280c7))) (q (q (w 0x246c29180630ec5 0x7b44eb4063920a 0x249611f87368d8b 0x129424f81dd0339) (w 0x285c13b833908b6 0xb4482853104fa 0x11bc035877c833b 0x181c3f587b50712)) (q (w 0x249c17288c70c06 0x8340bb816484fb 0x5de0fb822d0422 0x1b7449288f70c95) (w 0x5dc13ec71904fa 0x19d43598547022a 0x9f20bbc73301f6 0x105c0bb82a90226)))) (q (q (q (w 0x1ccc07d86750d66 0x192c45e873682ef 0x24963be846e84fb 0x2a0c1e28503076d) (w 0x10ec2a381130e6e 0x13c39581770e5e 0xfcc25f84e109b6 0x3c407a84bb0a5a)) (q (w 0x246c4b587390e62 0x6743c284110e5a 0x5de0168063120a 0xd7c0578a830e6d) (w 0x15142a18117009e 0x3d425d852d02ee 0x1e1448d896b0e72 0xb40318905033a))) (q (q (w 0xf14559830a82ef 0xb04163872b04fa 0x1cdc5418501094e 0xd1c1b980f50a5a) (w 0x150c21f84bb123a 0x138c2a28049009a 0x246c4b5873902ee 0x18c482819d0f0a)) (q (w 0x1ebc3754063805a 0x18843c687270eb6 0xa9402786d108c2 0x1dc20bbc2830952) (w 0x8ec0bb87630a36 0x4c40a18a83045e 0x245c130821103b6 0x3d403181f911e2))))))) (q (q (q (q (q (q (w 0x14b43c284bb01d6 0xb4482891b033a 0x5de148853880c7 0x67626487d71065) (w 0x11f432881e102c5 0x802296c50104fb 0x170c10b816f0562 0x1884315878d0b5a)) (q (w 0xac60a9813b08c6 0x22ea3ebc1171299 0x7141f488f181d6 0xd8448ec37d07e2) (w 0x11f435a847a9253 0x27a35ac02d0452 0x24de1da83bd078e 0x250601687850941))) (q (q (w 0x150c41581170bf9 0x7a2fec02d0a8a 0x120c186830907a2 0xb413a494d805a) (w 0x1e9e01687a684eb 0x1e8a4aec5650aa9 0x140c1cb47a3805a 0x1ec07780f11436)) (q (w 0xddc1e1839881e3 0x1024202803892c3 0x8d41ee4405805a 0x258e178847e87bb) (w 0x96c4b2c10f150d 0xb43cb498f84c2 0x1e1601687848f2f 0x1f2201cc02d0071)))) (q (q (q (w 0xb401047c9805a 0x7e016801e8043 0x1f2a3e3c02d0f8d 0xb43cc47cb805a) (w 0x202601688088f33 0x21622c9c02d0b25 0xb44a44859805a 0x26660168a169293)) (q (w 0x1f3a4ebc02d1425 0xb432047cf805a 0x28060168ab28c83 0x1c4a016c02d155d) (w 0x52c51b48b39166 0x281628d875c9407 0x9ec509c2790071 0x98408780d0942f))) (q (q (w 0x29de27385449433 0x27ba543c01f0615 0x21ec4f04a8b83de 0x14bc2078998951f) (w 0x147c3984a938a62 0x8dc28a4aa18a42 0x251a555c4890796 0xf04497494784f2)) (q (w 0x8e411b801e925f 0xadc40e8200955f 0x21141e8848e9567 0xc7c01c4abb900e) (w 0x2afe1f583e90196 0x295a565c15f0451 0xdfc1de4acf811a 0x13a569c6a915a3))))) (q (q (q (q (w 0x89256ac4e509ce 0x11fa56bc161054e 0xcc0a14ad9890e 0x8bc3fd4adb8102) (w 0x6d40f94add83ee 0x6a56fc18b0312 0x2b2a570c5790ace 0x219a571c1f7045e)) (q (w 0x2b4a572c1f7045e 0x11de04e804908ee 0x26f22d0c5a10ae1 0xbe4240411f823e) (w 0x29ae1548a6a937b 0x29ac56a84591379 0x2b5604e8ad495cf 0x2b4a4b1c4e512c5))) (q (q (w 0x1dd217ac04f05ea 0x1fa574c48705da 0x13a575c3990c3a 0x22b2576c2a70552) (w 0x208c05648ad877e 0x1cca577c0670406 0xaf2578c28313b2 0x2bb42a34af384de)) (q (w 0x88c2404af59056 0x14f417c845905ea 0x2b4a17ac2a70552 0x15244628ad505f2) (w 0x1aa217acaf505ea 0x13a29ec2f509ce 0x14f42fe4ad3854e 0x17f60b08ae68a7b)))) (q (q (q (w 0x5842fe85011379 0x14f629e853b0d52 0x6c40cf42f585ea 0x4440fd82630fae) (w 0x27dc2558a0a8bfb 0x2b5622c8480937b 0xc32573c6a9123d 0xbcc56c4af58582)) (q (w 0x214642882ba95b3 0xa6a4b0c07b12c1 0x504109429b8baa 0xd0c3d389990427) (w 0xf0c4b0807b072e 0x258626d85488bab 0x2bde1bc82c107dd 0x2b1a451c1f91145))) (q (q (w 0x4340524ac78702 0x2bee3be821695f3 0x14d257ec27b0071 0x285c29a424d849a) (w 0x252e4a5875295ff 0x82c108823b0101 0x93612683ee9603 0x2c0e3b685190ee1)) (q (w 0x1d9a582c4210eb5 0x2c263b58b078a32 0x1bfa585c23d0415 0x20a586c7130276) (w 0x2c3e05f80c101da 0x1bf439989d90e21 0x2c4e07380ce9623 0x2c5608b810f07d9)))))) (q (q (q (q (q (w 0x128258bc53f0a5d 0x160a58cc1e303b6 0x1c743a686f70986 0xcf41704b1b8e9e) (w 0x14843b743038606 0x146439a4b1d8e72 0x2c7658e851d163f 0xb041c083e9162e)) (q (w 0x10d41c083e8962f 0x2c8e0a987949643 0x1d0a592c4850531 0xe041264b278a32) (w 0x2c5e58b824d8582 0x1c1a594c23b0419 0x1341554b2b9042 0x1cbc46386dc965b))) (q (q (w 0x20e641c866c965f 0x27f2598c9e90e6d 0x2cce1de83b50792 0x180259ac2c107d1) (w 0x156259bc1e3032e 0x13c1c083e9058a 0x2c5c1608b15166e 0x9d4108424d849a)) (q (w 0x3ac08780ce962f 0x1fdc1c387509673 0x26644724b3b8c52 0x14fc21a8aed0a62) (w 0x2ce41f88b1d0702 0xd0c16082c50702 0xb041f84b3d849a 0xfc25a0c10f167f)))) (q (q (q (w 0x2d0e1c08b399672 0x13a5a2c24d0582 0x2cdc08b82c50ab2 0x2cf41268b4507be) (w 0x2cf61b3804e966f 0x3de07a80f70421 0x84410582310101 0x2d1e28e8752968b)) (q (w 0x78c2404b498e5a 0x45c21783ab009e 0x1c5c46a86ec9697 0x1ce25a7c753169b) (w 0xc9c59c4b51932a 0xd9c2784b398702 0x2c5a5a9c3df093e 0x10c43294b1783f2))) (q (q (w 0x2d0608b8b408ca7 0x14125aac1990949 0x13a5abc3f104aa 0x1db25acc2a3086a) (w 0xb4c442cb3b110a 0x2d761268b5b87e6 0x95c1f881171679 0xe042528b190ef2)) (q (w 0x2d7258cc2c50582 0x2cdc58c824d080e 0x76c0eb81be9633 0x2cf60fc814483af) (w 0x2d5e1c08b5916ad 0xabc0eb8b3d0a09 0x2d5c3cc894304f2 0xd0c17084890702))))) (q (q (q (q (w 0xb141608b19049a 0x101c59b83811682 0x130c3b341d7849a 0x2cac231424d8992) (w 0x30c08380be9633 0x41e0888b12817f 0x196214bc2970e39 0x140c11682250462)) (q (w 0xfa408383ee9627 0x2cde1488718820f 0x13c259ec1410415 0x138c0cb4b578092) (w 0x2d6628e8732832f 0x7742524b5d8992 0x14843b64b5f893e 0x2cbe597871896c3))) (q (q (w 0x2d8e39488c70dd9 0x1cda5b2c0910cd5 0xa1438e4b6796c2 0x4fe2d0813e96d3) (w 0x1bda2d0cac30df9 0x1dea5b5c6e11316 0x186c1f74b6d81c2 0x7dc117820a96df)) (q (w 0x297e1928a5e96e3 0xe5a530c32514c1 0x3940674b7380f2 0x2c16582877081cb) (w 0x1ce25bac28b0e65 0xa2c39549af935e 0xcc619885f496ef 0x33a318c1530c61)))) (q (q (q (w 0x2de628183ef13aa 0x844105823f0101 0x1bf4487871096f7 0x1d9c4bc86fe96fb) (w 0xb040834b7f8e4a 0x239c3824b8186f2 0x25e43944b838dde 0x2e1639c876b0e06)) (q (w 0xe5a5c3c4c90b05 0x11025c4c379020e 0x2d7c2784441809a 0x2b0c37f4b8b893e) (w 0x4e604681389587 0x1ca20bcc17903c9 0x79638187170562 0x2e361b183670901))) (q (q (w 0x12925c7c2910e49 0x2e4e1f78b9184a2 0x1c943ac88bf0dd1 0x29845af804e972b) (w 0x6fa530c38113aa 0x96a0bcc19502f2 0xb745094b9784ea 0x4ec37b4a138a6a)) (q (w 0x7742404b998e16 0xd9c2774b9b83b2 0x10bc219804e973b 0x1414127861a973f) (w 0x93e29a83ef13aa 0x186e1c082c1058a 0x6643cc4ba1880e 0x2b0656085f49747)))))))) (q (q (q (q (q (q (q (w 0x13c21b8ba31661 0xf7c3c98a5f16be 0x2d1252fc2c50c36 0x9e43dd4b4583ee) (w 0x2d7e08e877a8f77 0x186c5d08a5f16b5 0x1d04318871a94bf 0x2a25adc72b0dea)) (q (w 0x2c6c28c8b0d961a 0x7ec584cb0903ca 0x2d4c58e81c91006 0xb1417084890906) (w 0xb4c3cc84070882 0xf841a183f303ae 0x1c2a58dca5f0c36 0x2e8e37b874f137a))) (q (q (w 0x1ec458c85211619 0x12245d183870bf6 0x6c425f879305c2 0x1f3c298854504f2) (w 0x2c6c3cc84070a96 0xd0c1f981d705a6 0x18c23e7ca5f0c36 0x1ca439c8b230f6e)) (q (w 0x2c363b587030ede 0x186c58cc34305c1 0x1eec3cc4b1b9742 0xb140278b8b163a) (w 0x10bc2198b1b0906 0xf7c0eb87cf0862 0x1f3e52f861b07c2 0x2e5a52fc48305c1)))) (q (q (q (w 0x2c6e58b81f9035e 0x2e5e13a81f916f5 0x2e9628183e30391 0x2e9e39a85190e71) (w 0x2c725d4c28b135d 0x2eae067804b1716 0xda402781f102f1 0x2d54066848d09d2)) (q (w 0xb1415f81d704f2 0x1f3c1f887990606 0x2e84160861b0702 0x12c5c5888482f3) (w 0xfcc1698179019e 0x1f3c1f8840d058a 0x2e84160861b0702 0xc0e5aa888482f3))) (q (q (w 0x1c5437587ed0e6d 0x13a604180bd0ea2 0x1cdc1428ac1070d 0x1d44393875b0dd6) (w 0x2dc40b381850476 0x6c40d681af09d2 0x41424688850f26 0xc0c45d80cf0092)) (q (w 0xfcc16981790ca6 0xc1c18282c5057e 0xfc43cc840d05c2 0x186c1a183810f9e) (w 0x2c220bccba10582 0x2d544a1850503f2 0x1e6416283f305a6 0xe040bc84890582))))) (q (q (q (q (w 0x2e8430d834305c2 0xfc420682c51756 0x1f3c30d83810582 0x1f3c0eb81790af6) (w 0xb04162830282f3 0x101c3cc83f305a6 0xfc20d6cb310c36 0xc0e1c0804f019a)) (q (w 0x6b44b084071109 0x186c1f981d705a6 0x297a0d6c1790f9e 0xd0c0bc81ad080e) (w 0x76c0cf41ad8c36 0x13a0ebc91704c2 0xc6c01c43058642 0xe041f583e90196))) (q (q (w 0x13a617582d0860f 0xc8612a832107e1 0xef61de82fd076d 0x15ee1e683790ee5) (w 0x1cb230dc0870cd5 0xf344e346538a3a 0x9bc1034773947a 0xd3c18b47cf80ea)) (q (w 0x1fb60918454869f 0x6bc0a148859342 0x9c44d2877a9583 0x23d40bc49a58aaa) (w 0x1e6455f417985a6 0x54009847091eb 0x2c260cc8038957f 0x5460a884d708dd)))) (q (q (q (w 0x1e4a2f8c45b0be1 0x32c5844ba18332 0x14d2584c25d04b6 0x251c57e4bab9332) (w 0x15c15d49479612 0x640ba4afd80aa 0x116c19384e89613 0x135626a89a689d3)) (q (w 0x82a4d3cba10f31 0x9ce139814103f2 0x6645aa850104c1 0xf7c1f08ba184f2) (w 0xde41ca4bad8f32 0x2ec60ca825a975f 0x972067c0cf07d9 0x16342314bb383b6))) (q (q (w 0x2ed61e68ab88b1b 0x3b607680ef0419 0x2412077c86f111d 0xa0c45b488f9236) (w 0x2ca403b87849237 0xd842784bb78a6a 0x7540f88941094a 0x1e1429a44a58976)) (q (w 0x2ee6148821889e3 0x14c25ddc29313c1 0x127a5dec40b142e 0x2efe19b837306b6) (w 0x2f06230868708bd 0x10345e1c7970a65 0x10043434bc58f0a 0x41c51e45e58bca)))))) (q (q (q (q (q (w 0x9dc4cc83450676 0x101c1bc85330a5e 0x2f260368686978f 0x133427989e70ef5) (w 0x5560aa846e93cf 0x133423781c309f1 0x13a0e1c7b5059a 0xe042f84bcb854a)) (q (w 0x116c1938a608be3 0x2f36312874294c3 0x1df25e7c6310e4d 0x4140724bd18846) (w 0x4165e7876881cb 0x2af25e7c4ed0a91 0x2af6027809703ee 0x1abc39284c103cd))) (q (q (w 0x1c620f3c6f10d1e 0x2a1a514c6f31452 0xd944944a8787aa 0x12c02484ec9253) (w 0xd941b082d097a7 0x14ac0a08b7097ab 0x6c44a04bd78f32 0x21643cc840d1292)) (q (w 0x2eac18f849e8363 0x1c143f986da9283 0x1dcc5d74bd98e3a 0x2f6e18f80ce8ee7) (w 0x1ccc37981ef1451 0xc61ab80309453 0x2cb25eec2a70a91 0x14843924b2d8096)))) (q (q (q (w 0x2f86260875697bf 0x1ba25f1c2eb126d 0x1ebc3744be5824a 0x22d43794be78eb2) (w 0x1ccc39a84c117d3 0x6c419389da97d7 0x2cec5e041b188b6 0x2440368a0c93b7)) (q (w 0x6c61c081b0941b 0x1cda59dc0751791 0x6c45b04bed8a42 0x290c37541b18e6e) (w 0x39423680bd0c5e 0xb8c17e83011176 0x20c19385f107e2 0x10341f98715097e))) (q (q (w 0x20e0d684070ea2 0x11bc05ec7d10bb1 0xbf60f48159056e 0x249c31b841f0f41) (w 0x17c414282e308da 0x1a7c3418bd70e4e 0x1d6c25f87690d9e 0x17c644781ad09d2)) (q (w 0x2b1c3cc84bb0105 0x20e0d887690916 0x223c56385270be1 0x122c24687370106) (w 0x20e5b383810362 0xfc20d8c9a10f39 0x1b02245c3e911e2 0x12362a185471252))))) (q (q (q (q (w 0x122e1da82c70915 0x242a14bc2970e59 0x147439545f183ee 0x8fc1e780be8f43) (w 0x204431840bf80f6 0x23c65ac876a9177 0x239a485c4e1009d 0x1dba316c8b50c5a)) (q (w 0x1b02494c24d0982 0x2cb62a38543165a 0x242a5abc04b16ad 0x151c2a186c90552) (w 0x2d6628e87289217 0xfcc2aa835313cd 0x2afc44a88e715fa 0x177429a88371066))) (q (q (w 0x9ac40c87b51242 0x172c2e685c904ca 0x18c44bc82850b8e 0x12dc25a8b5902a6) (w 0x147438148958952 0x1774547892296b3 0x172c2e482cd0386 0x2e14318826904d6)) (q (w 0x7bc34286a10e52 0x2d6444a8a8f8a3a 0x1bcc5c38718912b 0x92444ac8950e72) (w 0x22d4504846096c3 0x1d625c2c76f0956 0x12ac45a4bef90e6 0x2d865b08b1c97e3)))) (q (q (q (w 0x1d1a067cb15019d 0x2fce2448b158f42 0x1daa5b0cb610106 0x2d844784bf58a3a) (w 0x25fe1e8897e91e3 0x1e7453f809510e5 0x168c3f587e31092 0x162c00c81750b4a)) (q (w 0x68416a85710ad6 0x1e6405488d5153a 0x29920d0c42107e6 0x162e2f08ab3096e) (w 0x10840548a9d05aa 0xffc2c54a6583de 0x162e0f78a650802 0x12a45f48a0911fd))) (q (q (w 0x6842c582650a6a 0x10840f7892705ca 0x1a443798b2b0992 0x2d4433a86b30e5e) (w 0x6865a4886b132a 0x6842c5c9950e65 0xef41e2848a9413 0x20c2478a0906fa)) (q (w 0x20c5f9821511e2 0x2ddc4d886de877b 0x162a245c72b0e12 0x2fcc1de88f1112a) (w 0x2e1c2c543bd8106 0x22564ca86f30e32 0x1e644cc81bb0a61 0x218c06748f18816))))))) (q (q (q (q (q (q (w 0x33e2a585470a5e 0x1bba532c2330089 0x26f43ac4b49916a 0x1cd25b0c70d0df2) (w 0x2dde3798707137a 0x1b041b08b43019d 0x2fce09d8ab2819f 0x107c2a94bf783de)) (q (w 0x8025fcc66b124e 0x2fe409a88cd0fa6 0x1f4e50682fd85fa 0x2c46588881d16f9) (w 0x1e24297849507d9 0x14843b344958a96 0x1b041b08b4296fb 0x152c2a387891672))) (q (q (w 0xe0442c4b438106 0x2166041854b1686 0x1a4c35b87d30e35 0x21641de47d38cee) (w 0x1d244d886e2877b 0x2e041ca48598e5e 0x164c2038507072e 0x20e04183bd06f2)) (q (w 0x14522c9c42111a9 0x39c0404b438482 0xdf4311804e81cf 0x2e060e185ca8c47) (w 0x2fe600d826913d9 0x144245dc8bb1515 0x204444c4bfb8466 0x2ffe14286da97fb)))) (q (q (q (w 0x1dea600c9e108a9 0x21f43bd4c03899a 0x2682603c355180b 0xd2c15e877b03da) (w 0x206c42489210bb6 0xa2414385b90b82 0x1cc4d888651192 0x22a2143c267024a)) (q (w 0x2c41d482d3002e 0x1fac2cb8577070e 0x23444c85c70b9a 0x1cc35c4289824a) (w 0x1b4427186228697 0xea62a1848d0a8e 0x1b6a246c8d90e91 0x188e38e87051362))) (q (q (w 0x1eba35cc54b1659 0x1c2c37088771022 0x216438648118e92 0x2046408871c90b3) (w 0x1b9c351868905f9 0xbf6004834b141a 0x188c17e82890db1 0x1c62144c8591022)) (q (w 0x2164396870705fa 0x1be2144c3d30512 0xbf658887d317ee 0xbf439987d30e5d) (w 0x9041e88a910e76 0xdcc4a482650512 0x12541f9840b081a 0x138415580fb021e))))) (q (q (q (q (w 0x78c14184bf0d72 0xea428887890a8e 0xa26041854b0a1e 0x152c2a380cf0f11) (w 0x33e2a582891216 0x33c44782331659 0x33e041854b0a22 0x1ce436e8a810e31)) (q (w 0x33c58e42898e5e 0x1bb44d8871685fb 0x1bb414387168753 0x1d7434286a10da6) (w 0x188e3a98739092b 0x11ba35cc3c51139 0x1f4e37386db0f72 0x1c72454c33b0979))) (q (q (w 0x23663a486e11132 0x1d1c485c2411195 0x33c0418b510c46 0xae45458bf88c47) (w 0x17744b780b101ae 0x17342e487eb0b2e 0x1ca444c808d0b8e 0x1b4c3428739135e)) (q (w 0x1d7412480d7824a 0x1bb417e86230ea6 0x8fc4654a91819e 0x20c3118a911197) (w 0xe32311c0cf0e8e 0x20cc53f8539039a 0x206c3da87e31496 0x16442ca858f0fd6)))) (q (q (q (w 0xb0418680170166 0xb8c17283e9066e 0x235449383f30802 0x1c1c210812500e6) (w 0x1cb4348872f0dba 0xe0428e86750d66 0xa1c37341cd8992 0x1b1c3a687570e22)) (q (w 0x734399867f0d36 0x6820e6c6230106 0x26542c586f3170e 0x33c04181cd1216) (w 0x92417e41a18c46 0x10843ee8176839b 0x1cbc36e87190992 0x188c0e6851d0e66))) (q (q (w 0x20c0d088cb0342 0x1ae2041c6230f42 0x20c3a381a186fa 0x684395851d019e) (w 0x2f5c56340838106 0x686290874e819f 0x134c0e6c15908dd 0xa4c26b853885fb)) (q (w 0x1a7c2558bc089a7 0xffc4ed44d78d9e 0x4d45e48791096a 0x99c1018201027a) (w 0x1334529846e8b17 0x12dc2b685790c47 0x2f041aa896f01c2 0x1ed442487f70bb6)))))) (q (q (q (q (q (w 0x16e42e0881b0f62 0x162e133858b0b7e 0x4f422e81c30719 0x12dc311838c827b) (w 0xe2c070813d08c2 0x21243fb85db06aa 0x170440d87b10f6a 0x1b410185bf0b72)) (q (w 0x1b3c34f86830b16 0x99c3a8875b0ed2 0x4f6266815481c3 0x108c0aac11d089d) (w 0x1d420088c88407 0x1c5413380e10717 0xaf22c5c0830ea2 0x153a35cc05500ae))) (q (q (w 0x15542b6877b027a 0xb60de802c827b 0xc5a1d8c3b10cb1 0x1341914791865a) (w 0xcb6196834e8647 0x2ea21a7c407175d 0xddc45647dd848a 0x232e59c8ac6915b)) (q (w 0x24a2274c38109d1 0x140c44e492988d2 0x2476218891c93b7 0x1752444c3f51111) (w 0x11645a545d586ee 0x2c6e01b8b1a9523 0x2a723c0c3810f01 0x1242fe4a9d8802)))) (q (q (q (w 0x75e0fc81d68bfb 0x29e23b9c4070ee5 0x2bf44d2446788ce 0x24c0488afa934b) (w 0xb1c2534a798432 0xeac240804f03b6 0x289441585430876 0x175257dc4db08ae)) (q (w 0xbe454845d58476 0x2cb625d8ba09523 0x2af22fec1170bf9 0x7fc2c54abd95ba) (w 0x287a2c5c0830e6e 0x26844e84a1f896e 0x26864b78a1f0aaa 0xdca56ec9e108a5))) (q (q (w 0x1e745e043418682 0x20465b488109673 0x99c432890f0dad 0x2ad62448ab49697) (w 0x1bdc5b5881d121d 0xf4c289481d84ce 0x20745b5c237156a 0x20462a581ff1022)) (q (w 0x145c5b486d50ded 0x20442a5873b12fe 0x26845b64811968e 0x172440c87eb0bba) (w 0x20761728a790b8e 0x1fac2e789a11809 0x132c301860b1032 0x70440e89270746))))) (q (q (q (q (w 0x1a2454d8bff0db6 0x1a3c1434b6d8d46 0x2db413388bf0d5e 0x1b2437440098012) (w 0x2afc4bd82871536 0x1ed42908921106e 0x2d2c2df85c10f62 0x262a5800916d6)) (q (w 0x22fe45f89bb0f55 0x12fc2718b6b16c1 0xa0c14285450e3e 0x7fc0048859009e) (w 0x10d440884150a96 0x1d0a004c58b086e 0x1fc45e048598a42 0x8024ddc4b512de))) (q (q (w 0x1e3e4dd82670f1e 0x176c4d08623180d 0x1ed43c688490fee 0x16e42e0881b0f62) (w 0x1adc349878f0b7e 0x99c5068a9d0cee 0x16e628b871b050a 0x1e3c311c8ab0745)) (q (w 0x1a2c02781c1103a 0x25e450686a70cde 0x1e3e54e8267050a 0x12ac2a284e316fd) (w 0x1bc436a88610506 0x16e43c78267154a 0x1b2442c45b98a96 0x16e42a5897f009e)))) (q (q (q (w 0x1be428b873c8b73 0x1b56133854b12f2 0x1b5438f897f0e79 0x10dc00485b90a96) (w 0x162c4088415086a 0x7fc28e84948013 0x45408588de892b 0x742448359088a)) (q (w 0x14743a345b987a2 0x244ca84950b72 0x262c5881103fe 0x7bc5f589350241) (w 0x9945b586c90de6 0x14bc29987190952 0x10dc2a5804f117e 0x23541f9872f086a))) (q (q (w 0x125639684150dba 0x1b564ea8327163d 0x29c411380af163d 0x13c156835f07de) (w 0x110411b83810daa 0xa2410a8a090e72 0x23541f984950cba 0x1cb420a81ff0dba)) (q (w 0xa26292877a815f 0x195c26084cb0126 0x145c37981530f8a 0x1cbc35986910e56) (w 0x1c644bf872a892b 0x152c02781c1092a 0xf6429b8435086e 0x55c5b24495882a)))))))))) (q (w 0x85c10c83a302b2 0x198c2e4884d10fa 0x1c64292c29102ee 0x1b5626486b30cea) (w 0x1ce43d085b91411 0x125439c86d5042a 0x7fc004872f015e 0x4c58b082a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787947744971767812),(4,616563660879385009243065999413),(12,17716936713),(13,17717067785),(15,11275534473),(16,13423018121),(17,13423149193),(21,15089778950057228369924),(22,15906611389),(23,1441184869798641695),(24,111229809516699257665912880),(28,13691617436),(32,14942214005766452543494),(33,1044962122310475815),(34,7822248250201748045976),(35,1148520721666203814),(39,13825851550),(40,175925887426591),(45,2555846080552074081696962081587204),(46,124259244089522),(47,124258908332213),(48,193141617416390632146481496068),(49,17181794485),(50,1878015339741216787),(55,1261037034668236822),(65,9187514498682141180090),(68,26306871305),(74,10256632915856673923090),(81,2793753),(84,50583239688228),(94,2941249),(95,75263528436841002149552264),(103,77682154879874094046027945),(107,76773652554048779800191001),(108,175926021586973),(109,186922681638989),(110,210015244378174),(112,74961887282267787675213852),(113,129660688624812113319378964),(114,12483567771),(115,116558635663509),(118,828761849185181853),(119,999919528296767666),(120,65289853400927223747420313),(123,995395035397914781),(126,12618834002143833432084),(129,118478235595455469220659206),(130,11438098344863561375785),(131,8117553796212875280533),(141,1585318752055189529),(143,1261054626854281224),(144,175925887369241),(147,10805821596),(148,10805821592),(149,195720317820963),(150,1342104577746755623),(151,1878024136908111907),(156,12581071301676212887572),(158,487301464823445739741508691743893195112452),(159,1541591888941272553707278082113540),(168,1612358492499599401),(170,193520355475487),(184,1333094629511577608),(187,1720444884026638391),(188,1603409575885365445),(195,229254349103172),(203,9408902456310104449197),(206,572013783833624614),(208,128657088217147),(211,32705069070835729072779641385776788362992352804868),(213,126941195826498353548836900),(214,129758010237125),(216,973123632709161347051967086596),(219,12685025454),(220,828761849185239188),(225,233653469503535),(226,1148538315932745878),(227,1333126515751460900),(228,855786745484386458),(230,1612349146650828847),(231,162730472669201),(232,170431751839791),(233,128452426897000134244384806),(234,1450155),(235,8633923006042501120154),(242,76773504971112083230613572),(243,500934527718312655369971165519584879149060),(245,162730741145638),(249,11879694508),(250,11879694504),(257,193520221216799),(263,9187311813598091051032),(265,6936804533563641110676),(271,15772377266),(272,1017928976788938903),(292,129207314604213),(294,128658296529007),(295,8707881137267671711946),(300,8707921670763829485747),(312,188185324230183448801647394820),(313,842274297536159913),(314,112162871140533),(318,8560329705973257519272),(320,1067457028019355804),(323,215427258686277483925356986372),(324,2555846080552147868674356565639174),(331,7822257256847622438975),(332,71939609680754869359984808),(333,122106156644342787438133278),(344,463908148705927209),(358,3481969),(363,178126521466949),(371,179227241070663),(378,140203236450487),(382,1612347497383387183),(385,8191340770308690239662),(386,120410147766430),(387,999920078253678764),(393,129757137559733),(400,67103463608385938000404659),(401,113813077983403),(406,1486240109874995269),(408,187470423834646),(411,1712331),(416,15906513102),(421,26297272802366881110859801),(423,120411020501188),(424,188022327468054),(426,1612476689999913039),(427,1053968768722395188),(428,8560293671679284551816),(441,14027440332),(442,14027423944),(453,46733271146525),(454,462798143642073377909074563627525817286660),(456,169878573359129),(464,1582161660512826952449269436645382),(468,76773431058011906330050619),(469,113262516822174),(471,71939646596776409353797790),(472,122609707712663),(478,8597218688323435528378),(494,65289927183393321821347976),(509,1531273906789916740),(514,121510733455532),(532,1540287703517159503),(533,1540281106178498585),(534,1540300897387798553),(542,139652943790294),(544,139652943757487),(562,1148521271623344298),(563,881445951772410112898838429702),(569,124809067028630),(571,77077839584549566758051999),(581,7379535397980759646293),(582,7896161310237211942935),(594,628944572835395723853338845340),(600,195720251088973),(601,195720250826797),(617,1720444883556876335),(618,1612358492499927119),(619,107603548012694449416273938),(620,2555858464789129534723152861593606),(628,1058466323385360580),(629,112161730027669),(632,129207381754012),(634,1441211809578582048),(651,1153058407294771353),(658,314470019238978657508269359108),(662,8560329690579020964008),(670,1148544913539522743),(679,1751918947952803844),(680,59379332710420),(681,193132550029958606017521565700),(682,14499483139698522718212),(683,14794631044877875544068),(684,1058470172212977850),(685,175926021685273),(686,28253716516),(687,22885007428),(688,20669964333),(689,3547457),(690,169328347815977),(693,3252489),(694,14315015698961427202052),(695,193141617527008043445176549380),(696,14610163604140780027908),(697,569483248557709473859642834972),(698,14942204997467551956996),(699,3514711),(700,14351918195407746891782),(701,8080633281519486935193),(702,14610172612439680614406),(703,119861331796058),(704,3547417),(705,572017632728244265),(706,3416411),(707,3186967),(709,69521425968615884953436213),(710,37387422310436),(713,4685887373722404691993),(715,3514649),(716,3186987),(718,3219755),(719,3219787),(720,11806952127454230577184),(723,3449129),(724,3481897),(726,3547433),(727,3984920108869139955744),(728,195720317870121),(730,6937317024745032777343607339614249),(731,279256165937184806),(732,76775977028498038088605849),(733,2531625),(734,3449141),(737,3547445),(738,633902372935392136912942972964),(740,3449143),(743,3547447),(744,188421),(745,75263528319747961593839768),(746,968391030021103769),(747,3800299527601094262825),(752,59377654865961),(753,855786745819873430),(754,51177164312283063574896997969317462022),(756,3219781),(759,3187019),(760,129206710624437),(763,1153061706769293471),(764,1121517267924459668),(766,1053964920902049951),(768,71939794188730202729169068),(770,154485410668564),(772,1441184870067265577),(774,1121523314298650777),(776,1121523315104096440),(781,17115575191167699038926685329665687556),(782,972894631594852509),(785,169880855437382),(786,13423296619),(787,128657491050555),(790,495455339551318057),(792,1396172513293557801),(793,116560917364885),(796,3416427),(799,8043600154838470156311),(800,918837140670292132),(804,3023201),(805,6936804533563573993620),(808,130857454854342),(809,116560715833428),(810,122609909285015),(811,423386197419933718),(812,122609909039255),(813,15772328114),(814,1144045712428490966),(815,7822248249102035091608),(816,1144036913717919918),(819,124258908299445),(821,2089303612203088261587729672962052),(835,210470662604424519479910858758),(850,22971103372340579086237702),(852,140202699579566),(854,131405465313438),(856,414377898519371801),(858,574474002033287802400930152614),(860,21475328017),(862,3210116308882340356121),(864,1076488969238724799),(866,24696963117),(868,1153061708111470767),(870,1121496924677275796),(872,1153061708111732943),(953,8080633281519486927003),(954,8560329690579088072873),(955,7969961829224420925593),(956,130857723322565),(957,14462598659850004201478),(958,255039224175588326885526994948),(959,8338914725097725542596),(960,1017933926202155204),(961,9187519002281500098761),(962,15906726044),(963,140204444598462),(964,140204444598494),(965,112712626946228),(966,3383607),(968,1486237360290619461),(969,129758144454826),(970,196819762864166),(971,130307900022971),(972,14832853164),(973,2810197),(974,1531274456545533971),(975,129208120131762),(977,140202699612334),(978,9408915967110395953323),(979,14832804012),(980,193520355475481),(981,28413151353713248679927833),(982,1396172513494884393),(983,1396163717401862169),(984,3481957),(985,1148548761293119647),(986,3481959),(987,2941239),(988,255041945107304749733985255428),(989,855786745283059866),(990,8191345281054270775475),(991,17181548747),(992,972895731105456151),(993,1616818657256849444),(994,495452587551006761),(995,130305752391836),(996,131404995747998),(997,1148549312122773662),(998,1121518367436087446),(999,1387155418031357981),(1000,3383655),(1001,487322568427437610896115319222338590998532),(1002,9187518998432269516950),(1003,1004406083547447455),(1004,968391031363518614),(1005,8523413693780588830886),(1006,139650191056955),(1007,170427993677846),(1008,65289410679062857648423062),(1009,3383679),(1010,2924853),(1011,37386952450068),(1012,1121523865061073065),(1013,3416405),(1014,193520221159453),(1015,187470289600532),(1016,2924885),(1017,1531274456545533977),(1018,188026622558295),(1019,3514709),(1020,229251731496980),(1021,7010591510958326538409),(1022,22817710085),(1023,2941285),(1024,1121500773102297238),(1025,104466155479194),(1026,1058466873409683610),(1027,1153058409375244441),(1028,1076469725167837367),(1029,1121515067961417897),(1030,2629929),(1031,1121514519010992287),(1033,8117540287063797637321),(1034,2548009),(1035,163281637924902),(1036,3416421),(1037,3416373),(1039,1153058408301519029),(1040,837761893560393765),(1041,2531609),(1042,270245116848054277),(1043,8781695141208057897161),(1044,1153061707843354831),(1045,1153061707843297487),(1046,6973698021711395790996),(1047,1148521271623344282),(1048,8781695141208057634985),(1049,196821105041446),(1050,196821105041478),(1051,2916357),(1052,1245189),(1053,1540282755446136863),(1054,1121523865061089461),(1055,194069977014292),(1056,153933305774088),(1057,71939794188723605458084010),(1058,1153058408301502617),(1059,170435509993527),(1060,3383639),(1061,696325),(1062,3449175),(1063,102266662019124),(1064,6490571638195020065915256388501508),(1065,1121523864993988761),(1066,227062506569815),(1067,8191340772507713487006),(1068,15705112635),(1069,9372067505057135509588),(1070,70126220762173494508462216),(1071,1603328201755893801),(1072,59377587757097),(1073,15906717853),(1074,1387155418501259289),(1075,8523251547150365376681),(1076,9777125665127778091014),(1077,1144016572014460980),(1078,8781690634857973596329),(1079,1022439175902396631),(1080,23891632164),(1081,188025011888150),(1082,153933305790472),(1083,1441185969578876953),(1084,119860995547220),(1085,175925551824927),(1086,170430141227039),(1087,2547993),(1088,175924880646176),(1089,74961407666921880757280905),(1090,973127259486741788130101297156),(1091,128654940528692),(1092,1585317102452645968),(1093,3449189),(1094,486439342995439636),(1095,140753260732597),(1096,1148548761561784510),(1097,195720318197837),(1098,76775275885572457317597311),(1099,1121524414951006298),(1100,1396163717200535577),(1101,1071986469458731210),(1102,999917878962176201),(1103,1121499673590669476),(1104,1153058409375244457),(1105,102816485245076),(1106,119858848063540),(1107,9187302805307043135638),(1108,130307833028780),(1110,999917329072120009),(1111,1121515067961442473),(1112,139650057068596),(1113,139653681676340),(1114,202317522370601),(1115,104466155479210),(1116,972895731106521238),(1117,3800308534800348946457),(1118,9445854480257496055977),(1119,77374720835082025093734425),(1120,227055460081686),(1121,1860038328989442073),(1122,1148544913472209071),(1123,1540282755446136857),(1124,414377898989232148),(1125,1058467972921155770),(1126,1612349146650828835),(1127,1544782504903761945),(1128,14315164335341316472836),(1129,414377898519240726),(1130,423388948212391961),(1131,169328347783188),(1132,93699647181460495489728571),(1133,423388948346626073),(1134,2810167),(1135,9187383865151929393302),(1136,3449191),(1137,120960776315028),(1138,1017928976990388404),(1139,1612349146650828841),(1140,1071984270166999111),(1141,1387155418031357977),(1142,1044962122310475847),(1143,1121523864994128056),(1144,1153043015340040357),(1145,3984960624771434192937),(1146,8670969634171383144620),(1147,60755311598650549368701076),(1148,1153058407294894249),(1149,130857723322570),(1150,1153058408234393753),(1151,195720317935657),(1152,15385557452105359728676),(1153,140754602672239),(1154,140753260740789),(1155,111232982473814757773639728),(1156,999919527893983386),(1157,1121523864054341785),(1158,196819762864198),(1159,169328750534697),(1160,9187446923243293974664),(1161,1950085029682249736),(1162,140204444549336),(1163,855787295844245658),(1164,8670825501939333480623),(1165,102816485294143),(1166,9408825884121323061434),(1167,1040453574143418569),(1168,3514721),(1169,202317387923497),(1170,7261375016048658590300267094343684),(1171,495452590168531014),(1172,139653681111143),(1173,17181802557),(1174,1121500773102297254),(1175,1121518367436087494),(1176,210563859349552),(1177,130307832791211),(1179,67103316034430050258829470),(1180,463918595072901142),(1181,1153061708111864030),(1182,3449113),(1183,202326044966953),(1184,71939794188743398815129781),(1185,124258908332215),(1186,3449173),(1187,8670956115124821647538),(1188,140753260478620),(1189,139653681938516),(1190,75264155603631956639121576),(1191,8154316667875466035357),(1192,1071985919434211494),(1193,8523251548799699968169),(1194,76775608138657509114839250),(1195,8633891473697612832933),(1196,24696963149),(1197,1017936125426786500),(1198,973113960970563035043134046212),(1199,122610177507483),(1200,1148547113099706558),(1201,9408884439712907468966),(1202,121510666166427),(1203,972895731106488470),(1204,139652608213087),(1205,14631256191),(1206,981902378591313972),(1207,22817710157),(1208,1153045763515326662),(1209,139652607492155),(1210,17047437371),(1211,1153058409375260825),(1212,463903750927867945),(1213,23623090193),(1214,1153058409308422345),(1215,1153058407294886041),(1216,1153058408100192409),(1217,118780983649272328546811908),(1218,1396185707433091094),(1219,175926021685289),(1220,995415378645057725),(1221,175925887311897),(1222,7932955736791659724953),(1223,8154442768665032409258),(1224,8191327264458147291289),(1225,999917329071923353),(1226,139650057699387),(1227,15385557452105359728681),(1228,13691756725),(1229,1153058409375523029),(1230,414377898519330841),(1231,486426146708422676),(1232,118790097390188403722682372),(1233,169330495365149),(1234,435574391173376788136621701991142453723140),(1235,1062978719508553915),(1236,382840057213919257),(1237,1153058409308299417),(1238,1153058409308414153),(1239,1144016572148334655),(1240,382840057146810393),(1241,119996808533136885667880984),(1242,1873523836016967716),(1243,6896781920933711296620748312018948),(1244,1387249437482852372),(1246,60480320610345),(1247,1035926878865449012),(1248,139650056806452),(1249,235851553144864),(1250,927840490963058740),(1251,98966449619093),(1252,193520355352608),(1253,8228238769203099287711),(1254,66499000698575873895497877),(1255,1441221703706779673),(1256,1531274456545533981),(1257,186922681409565),(1258,990912328639266975),(1259,140752186941637),(1260,1441185969578876969),(1261,999917878962102451),(1262,1612349146650714147),(1263,9187550532427432255689),(1264,24482445145825900224364548),(1265,120411020501140),(1266,990910129817329860),(1267,7951576107970825062336224156581894),(1268,17047683131),(1269,2892097),(1270,9777116656828877504516),(1271,175926021586969),(1272,22951944199),(1273,162731278016529),(1274,24696963089),(1275,195720250826793),(1276,169881727574057),(1277,2810137),(1278,100065961246871),(1279,1148544913002586302),(1280,136901614280841),(1281,1396185707164540963),(1282,139652338770006),(1283,117579473290159396143366150),(1285,196270208417833),(1287,8117553796212875288733),(1288,1531273906789720089),(1289,8707854111820140208284),(1290,139653681234011),(1291,13691756731),(1292,65893504672012993299824796),(1293,7859159753297432559769),(1294,9187437918794227794073),(1295,23891189805),(1296,14966595740),(1297,1724175665335251888982071854546948),(1298,1153061708111863998),(1299,7969822187946138304648),(1300,89468996991526062845804580),(1301,162730472685604),(1302,1153058408301404313),(1303,1153058408234295449),(1304,65289927187889774153334920),(1305,1004406083547381919),(1306,1387249430033768484),(1307,170432825581606),(1308,1062978720179380399),(1309,1657495094422855727),(1310,990912328840544404),(1311,120410819035284),(1312,1540281106178695193),(1313,1878051627853062169),(1314,1121523315305283753),(1315,8707921675162345603239),(1316,8670825501388973662362),(1317,169328347815956),(1318,1441321209106374688),(1319,9408686257138100986026),(1320,12987949039701841117216),(1321,175925887361063),(1322,175934678728729),(1323,1261054628464893974),(1324,8486331036855090610326),(1325,1148548761762881719),(1326,12819243180),(1327,9187528014428355788997),(1328,129758144463067),(1329,188022595969046),(1330,9187433412445821239448),(1331,200564724438556292318079533060),(1332,1153061705091506343),(1333,9408807852129016660127),(1334,140754602934335),(1335,188022595969094),(1336,117658147291287),(1337,10330568524683647590420),(1338,169328347734036),(1339,1153061707843092655),(1340,767553957406875630823654162436),(1341,13209201878893743906852),(1342,1585336893661945933),(1343,1720444884026581023),(1344,69824827285529),(1345,9187325324955051458708),(1346,1148547113099509926),(1347,5030567484123171598338974484332696),(1348,995399983804268701),(1349,175926021529625),(1350,129206911951029),(1351,5152301547967361546196260263256105),(1352,1040454124167684287),(1353,140753327792309),(1354,103915929665685),(1355,8560262143732711194760),(1356,193520355418141),(1357,927837191354384408),(1358,51682751193117),(1359,8043739782374401204373),(1360,14631256171),(1361,122607761555607),(1363,1044962122311213222),(1364,8781695141208057569449),(1365,1121513418693992617),(1366,7859159754946901352601),(1367,136901614297225),(1368,1121517267924459716),(1369,279256165802967076),(1370,1153058407294886057),(1371,233654744571942),(1372,8117540287063797440665),(1373,9445854488502490955929),(1374,70427529906895064424325273),(1375,24025817095),(1376,11476992165),(1377,11806970141853008494624),(1378,71939757254709658328088748),(1379,129207516233947),(1380,1396185709312139289),(1381,8523224525002509721750),(1382,1121523865061089433),(1383,10330568541177865740313),(1384,122060220711062),(1385,1148531167496429726),(1386,130857387475110),(1387,9408879910273146044591),(1388,8781690628810659405990),(1389,954855491053486229),(1390,7139640927117044023899518067064836),(1391,8560118008201522495624),(1392,23575750763100529028571142),(1393,1040432131384615062),(1394,1040435979809628329),(1395,9408879927317589729454),(1396,1040442027123564713),(1397,7969952822025031942296),(1398,140201558532279),(1399,5497399979082294435862),(1400,96722551931734030624923689),(1401,1441181021038182429),(1402,8560226110537645736072),(1403,990912328840552602),(1404,117659959255191),(1405,1153061708111864023),(1406,21475344401),(1407,129757137699003),(1408,64080005230596461482508444),(1409,17047683306),(1410,139654621479007),(1411,128658296528998),(1412,10921661468328711192600),(1413,9187325324955051434148),(1414,76775423657685629755785342),(1415,65289816507438526035574920),(1416,69520097627376896247840827),(1417,67405510600343111440179366),(1418,17047290042),(1419,918837140468826260),(1420,121510263587013),(1421,855786745685713044),(1422,17047568570),(1424,1148538865957069002),(1425,1612347497383387177),(1426,616566079247609641456335503534),(1427,15705112703),(1428,6936791021115222990996),(1429,837768498012176421),(1430,1058456975657246874),(1431,103371053621283938575827002),(1432,17047683258),(1433,75263823593768775060996251),(1434,999920078253867205),(1435,837769594772381754),(1436,7221379650771100442851810400665606),(1437,25692219556204164505796614),(1438,6936804533563976687785),(1439,999919527893967002),(1440,986403780337066143),(1441,1121523865060974745),(1442,7822266264600257527964),(1443,139652204494907),(1444,13577614378549516271668),(1446,76773431058011906934276181),(1447,76774611775747709710614620),(1448,1144016572014461054),(1449,5152316418058945409741850786095278),(1450,8707921672961711890605),(1451,139654017630367),(1452,139649251500072),(1453,11438017263577863733416),(1454,126456320483439),(1455,14462598659850205528070),(1456,8634040095783649132630),(1457,103372529342778942411227223),(1459,16644915386),(1460,954863182198333499),(1461,77380439897771855310037144),(1463,66499000698575874499756190),(1464,846777347407683748),(1465,8117540287063797244057),(1466,1035930177400258623),(1467,8633913994994082758714),(1468,8117553791813754970268),(1469,75263454537274166670033052),(1470,128658296324155),(1472,170981306720303),(1473,108205576281092440699232308),(1474,9371999901033871777828),(1475,69825901027369),(1476,8117553799512148492474),(1477,76775497467204114939756746),(1478,1040455773703495846),(1479,1053942376886517823),(1480,71335294344902343942168731),(1481,4787230566592684710803515138089147),(1482,4746613740603038102058592031440949),(1483,75263454609335059444170908),(1484,954862088324022309),(1485,1040455772025512107),(1486,1144045712696926382),(1487,122610245099694),(1489,8634031088584394391636),(1490,8154447284909244899501),(1491,139653681725498),(1493,129757137698997),(1494,8707921671313719779515),(1496,7010609527555859275949),(1497,6936818042713390014618),(1498,8117526774615043907737),(1499,71032509316528143911428249),(1500,170432825581590),(1501,314461253050821714230726672388),(1502,1153051261811777723),(1503,1062978719844016332),(1504,881445952104505549421138804742),(1505,1153051812507123899),(1506,1153051812507115707),(1507,140752186941621),(1509,1148531167496462510),(1510,15705112762),(1511,77077655112609079869554862),(1512,2089323424080600792331902146183172),(1513,131407344877727),(1514,1076484569850044612),(1515,9482621869813164056745),(1516,102766516906484831129141302),(1517,581898921964671134584806817948),(1518,1148548761762848943),(1519,128655074746422),(1520,1035945569489346646),(1521,8191322758109136863390),(1522,128653061865505),(1523,93700385060214147364929591),(1524,13577641400147280494650),(1526,16644522091),(1527,12618626906386405867542),(1528,202317522362409),(1529,279256165802967081),(1530,139653412601915),(1533,1153058409375260853),(1534,1445703313101611033),(1536,7139635975356886882378418470567940),(1537,118478825963331667227705350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108575,get4 s2108575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d72057c7f30dd9 0x145c3a044958a3a 0x1b2439182851622 0x13c0ff85210ece) (w 0x1a6c14386e70a96 0x1d3436387330cfe 0x2fd43ab8437086a 0x262c580090e66)) (q (w 0x143a36ac8650dd9 0x2a74070478f8912 0x1d4439b858b082a 0x177454540098012) (w 0x8f42e486f701c3 0x201c28886e111b2 0x122437b458b96d2 0x162e38e858b0c5a))) (q (q (w 0x162c1538a691259 0x1d3c26084ab0e76 0x10dc027854b111e 0x1c2c5a38083086a) (w 0x21ec434458b8012 0x15dc2ee83550b6a 0x17342e485a90f6a 0x1e860f786310b96)) (q (w 0xf440ad80a10455 0x8dc28a853f009e 0x231a0adc489156a 0x145c3844807919e) (w 0x1e8437788070db2 0x1a344e287050382 0x122442c48118d56 0x1e8240ec23d0a22)))) (q (q (q (w 0x1a2436b8a9b0382 0x2aec5ef88070d46 0x2046408888f103a 0x1be440ec23d11f1) (w 0x1304255873d0c5a 0x1c3438f888f0eb2 0x1b2444348119022 0x10dc2a58811138a)) (q (w 0x2af242cc415086a 0x152c5fd8b6b15a6 0x1b34319853290d3 0x8cc55d804511e2) (w 0x152c408885910d2 0x20c20a8435086e 0x147406b86ec808b 0x162c0228b150b72))) (q (q (w 0x1c9206bc0090106 0x2c3449485190b06 0x116c5a989408b17 0x2d642c58a8f0952) (w 0x1144e0865d0882 0x125406b80090106 0x1c5a06bc009008a 0x29c41f74495909e)) (q (w 0xd7c40e85b917ae 0x1d1c08a8441009e 0x125440083810a3a 0x11404184410cc2) (w 0x26540b2892c892b 0x1142208661092a 0x11600480d70106 0x35e395854b1039))))) (q (q (q (q (w 0x130424ac4ab0c59 0x1bcc2a5888f0e6a 0x149206bc71901ae 0x1c6406b87390992) (w 0x1acc33a8083082a 0x7843c340d78e5e 0x10dc02782a7125a 0x181a292c083086a)) (q (w 0x5240428873156e 0x1ce4330892d1002 0x1c1c06b85250882 0x20c00480450e5e) (w 0x152c4478b7c808b 0x19c0dc40d78e22 0x35c39945258712 0x24022873317ea))) (q (q (w 0x1c9440386e8808b 0x9fc5ed899881af 0x1e6429582128b17 0x223a319c88f158e) (w 0x2b043c940cf819e 0x1034293852b168a 0x2438a8ac7111e 0xb4c2a8465d808a)) (q (w 0xdbc09e830d096e 0x113404882e306d6 0xe8c1aa8a990406 0x1f444248615074e) (w 0x19861c485f50fd6 0x162c0c68049036d 0xfcc0dbc5350412 0x19c03b87850cc2)))) (q (q (q (w 0x1b3c3418633003a 0x201c37587450d3e 0x13340e942098e6e 0x1e840a985cb048e) (w 0x1b3c0f7810512f2 0x1c9c14287690d3e 0x1da41de820883a7 0x1d4440386eb0476)) (q (w 0x149c0cb42098e6e 0xfba0cbc3df0f32 0x195405d832701ca 0x2be41f740bb8a06) (w 0x288418f838111ee 0x2ec5db827f1332 0x298205dc01d0476 0x2ec03b80e58f0a))) (q (q (w 0x1c0410487a3032e 0x1c9c40386eb03a6 0x1d14290876d00c6 0x1d6c00487150e6e) (w 0x33c32e40bb808a 0x33e02280090e2a 0x14843b682490175 0x11400487150e6e)) (q (w 0x226443f8a728177 0x7c40b341d3824a 0x1e640a0818d0312 0x743a2418d836e) (w 0x1bac03b8785031a 0x1cdc319806703a6 0x7b409e418d8e4e 0x1ed42ee896f0576)))))) (q (q (q (q (q (w 0x172403580710fd6 0x22640e985c70b96 0x63411d86eb024a 0x1da434f86cf0d06) (w 0x63639b8727050a 0x25bc47385551805 0x9ac13487eb0f6a 0x4144bc85c70b96)) (q (w 0x1a0c393818d0e02 0x1cdc3b4869f0d9e 0x107c21183bd019e 0x14843b680bb082a) (w 0x1c543a887370eb6 0x1cdc4f480450012 0x2cec1004009808a 0x15e4362856c808b))) (q (q (w 0x198c53e84d314fe 0x249c17286170c8e 0x33e1518bca8177 0x129a082c2570945) (w 0x66c22d818d864e 0xc9c18141b789c6 0xf442448b4283a7 0x1f44096879483e3)) (q (w 0x154419685f50926 0x167c03a8a9d13a6 0x13043bd89e10b3a 0x1ffc5e0420986da) (w 0x644096800308de 0x16cc2f983170926 0x2a74123c5750056 0x7a41b682090846)))) (q (q (q (w 0x92627c84f703da 0x1df4092806914e5 0x145c38e86e110fa 0x1cec5d182e5156a) (w 0x1d3c260890d0f2a 0x24f43a486bb0cf2 0x14ba034c8e10b92 0x29542a34257977a)) (q (w 0x113c4f0841504de 0x1ba135c1250406 0xa3c4f080df0c0a 0xfcc29982650ab6) (w 0x1c74370848d04d6 0x7a439d8ab50a2e 0x191c27c84f703da 0x1a45d185dd0c2e))) (q (q (w 0x19e434a874f0982 0x1a62a587490e9a 0x1adc35385170d45 0x1be3f9879d0d0e) (w 0x1bc1f983851371 0x23fc22f89f108c2 0x16f442689d30a96 0x2b3a037c88b128a)) (q (w 0x105453640df8b02 0x7b40f48208865b 0xe1626084f909ee 0x1fcc35186e90d12) (w 0x82427b43bd8ffa 0x1a8c37483df8982 0x4941358454891b 0x2afc41b8a1f091a))))) (q (q (q (q (w 0x17ec3e887b10386 0x9ae10183bd0bea 0x1a4c35b83850e85 0x80c13585170cee) (w 0x19b4028848c870b 0x22c46040518db6 0x2e5405982090b1e 0x15a4081801b08a6)) (q (w 0x4942ad88250aaa 0x14635c805100e6 0x5400880131271 0x7b40f480508207) (w 0x5a455a8517120e 0x7b41b6824680a3 0x1d0c26084f909ee 0x10041ff81030d6e))) (q (q (w 0x13040f484f8848f 0x14433b8743048e 0xffc200853304ca 0x40c2a5838507e6) (w 0x19bc1ef86fe80a3 0x241c0f681e903de 0x130437f42478d72 0x19ba1c2c92309ee)) (q (w 0xac600686730562 0x79c4f08b811475 0x91c136826f0562 0x40c101826b12fe) (w 0xc5e041e7870a 0x18bc40c81e90322 0xc5c249812d08de 0xac2ba85f30b66)))) (q (q (q (w 0x26f427c866f03da 0x14cc1328ac30982 0x40c22583f30802 0xe141b6836f00b2) (w 0x1d0c26089bc825b 0x14409681e70dea 0xcb445f40518a96 0x1c8c373812d8d7a)) (q (w 0x1d042a58ab50a2e 0x15cc1f9820283cf 0x994136826f0a66 0x241c26384c506de) (w 0x1bf40f789bd1246 0x191c028876703ce 0x1bc2ee86170c76 0x146034854b048a))) (q (q (w 0x251449e85bd136d 0x2cc0808ae080df 0x290c227859114ae 0xba0f3c12500e6) (w 0x100429989e104ca 0x7a41b681e707e6 0x191c27c84f703da 0x49403785dd0c2e)) (q (w 0x2ad428b871f0dc6 0x2f8439e8b61137a 0x19ec35f86970eb2 0xf64034854b00a2) (w 0x152c12b8bc50952 0x1ac5e8402f8012 0x29cc463835108de 0x23449e884d11c2))))))) (q (q (q (q (q (q (w 0x1c409c838880a3 0x1a6092820313c2 0x10044d2828f13c1 0x7b40f4836d00d2) (w 0x191c018895909ee 0x49402885dd0c2e 0x2ad428b87050db2 0x19c434686ab0e26)) (q (w 0xc638883570e12 0x5b4090811f04e1 0x12c42d8846f0db2 0x23842b1897f08c2) (w 0x193c382888b127a 0x2d240f7862d0c8e 0x1c2c38480310dde 0x1aac33887110e1a))) (q (q (w 0x914017871306ae 0x152c12b8bc50952 0x7ec10f402f8012 0x1a60bb871d0063) (w 0x2c208fc29114f1 0x1b8456f8125002e 0x8a41e8829d010a 0x7ec11b8515044a)) (q (w 0x20cc0a4811f0e3a 0x24f42e488e109aa 0x14643a780690cc6 0x108435d86790912) (w 0x282c47f40698992 0xa541378ab28273 0x179c2f585790056 0x118c53d84d505ae)))) (q (q (q (w 0x7bc44585a711c2 0x132409c84b7096a 0x27840918af282db 0x198c27d8a7f09a6) (w 0x12dc0b685dd0c8e 0x1bdc5cc81ef0272 0x1084264873b00d2 0x19e435d86950ea6)) (q (w 0xbc00487490e9a 0x1b4c03786ec80d3 0x91e0fd88a682db 0x9ae470806f0fa5) (w 0x9ac4bd864913e9 0x5a42378149048e 0x21442688e106aa 0x5b421088730992))) (q (q (w 0x222c426883703e2 0x9220b6c1690012 0x40c342876f0956 0x24a44fa89590c76) (w 0x1a0405d42498c8e 0x9242108519153a 0x191c081892913ea 0x295c4fd83a68493)) (q (w 0x234018872884d7 0x79a158c6ed04d6 0x13dc27c844703d2 0x111c521859083cf) (w 0x7a400d84fb0166 0x15b42aa85790ad2 0x108c20f812500e6 0x10041378a50862f))))) (q (q (q (q (w 0x25640f384b7062e 0xc5e20f81250206 0xd4640c87eb1341 0x159c00d80b30b22) (w 0xc5c266877b0af2 0x494158841f0846 0x1a1436986ed00e6 0x19b2158c1690206)) (q (w 0x25ec05d85d104d6 0xac421084c9153a 0x185c323824903e2 0x9141ec816d0bba) (w 0x1a4081802f0012 0x1ee4123871a82db 0x21cc41980850292 0x20dc35b83550e8e))) (q (q (w 0xac6445884d11c2 0x2a744bd86770175 0x185c3a384210992 0xbc004816d0562) (w 0x2220b6c0690206 0x235c4d0817500e6 0x222c4a285a70b7a 0x12dc02d40898276)) (q (w 0x224323813912b2 0x5ba02dca9d03de 0x21242d683a308d6 0x114a158c6210c56) (w 0x287c279855516be 0x132c15888ff10be 0x40c54e805b099a 0x7bc04486170276)))) (q (q (q (w 0x9944d3853480b7 0x13ec2548449057a 0x1552158c1ef0272 0x133414443178fda) (w 0x16c20f84230562 0x177432382490922 0x1b4c38181ef0112 0x40c12283d90d0a)) (q (w 0x2260f7808880b7 0x1b5c0fd82390451 0x47c044806f0de2 0x1084264892705ca) (w 0x213443980850b92 0x22647088330292 0x22408fc9f30d4d 0x22644585a7106e))) (q (q (w 0x92630b897b0175 0x10842648a9d0112 0x40c0b6884b00b6 0x16e034802f0012) (w 0x9ac04680310e45 0x14643b381f10dce 0x1dac21080090e82 0x14e415a84fa8113)) (q (w 0x644ae856882db 0x217c46b817500e6 0x4ec44585a70b7a 0x12dc4f0428983de) (w 0x14e427d88b50526 0x191c0f7842114fe 0x47422942b18cc6 0xad625b84f30ae6)))))) (q (q (q (q (q (w 0x155408e826d0b41 0x19fc2b385690af2 0xe321aac6c70d36 0x6403980fd1496) (w 0x16b42e1817506aa 0x18ac42487f70b2e 0xad423086210c52 0x29f415884d1099e)) (q (w 0x19fc14485dd0c2e 0x108454e86c70d36 0x1bf40f7813b0ed6 0x1a4017805b0112) (w 0x22628c875880b7 0x1afc33d806f0dc5 0x1cf40b484891216 0x15a4475801881fb))) (q (q (w 0x217c0ba87cf0aaa 0x3f437c813b03de 0x222c2d385bd143e 0x1c7a07ec6bf0cf6) (w 0x5dc3ac82898062 0x1d7426480090a32 0xa4c15d41778eae 0x13e422484b713c2)) (q (w 0x1afc33d856f09f6 0x1d5c26489590d2e 0xa4e3ae8425084e 0x7c437184f503cd) (w 0x48c200826f08aa 0x132434b86bf0526 0x191c30b85dd0eae 0x198c0bb842502d2)))) (q (q (q (w 0x3f63ae873d01fa 0x2d8437c85830511 0x1324034800901fa 0x16c3ab802f0eba) (w 0x185c0b6845280b7 0x15ba034c6630c8e 0x109c212877b110a 0x191c27d81e900d2)) (q (w 0x23c00240698c2e 0x5444ee85710ef6 0x217c4d089d310e6 0x251442688e1143e) (w 0x108449382e51116 0x2774216861a800b 0x8a4377820f02a2 0x1ee438281fb048e))) (q (q (w 0x21cc41980850292 0x19c4355884d11c2 0x2a6405d408f85ca 0x1084493808f0c2e) (w 0x1c343858717137e 0x1aac34686710e22 0xbe004802f00b6 0x151a02dc2951775)) (q (w 0x5d2047c437054a 0x159c2b68019026e 0x3f60fd82248177 0xaea063c59b018d) (w 0x278209bc28d03d2 0x7240cf416d84de 0x7261f2825e82ef 0x9d401c80cb03ad))))) (q (q (q (q (w 0x83e0fc821e83cf 0xba112c95b0889 0x223a107c009041e 0x8941f442478a96) (w 0xd1419d80cd0702 0x1e640f381d70626 0x9dc0fc8b0b0282 0x2b045cb41e78012)) (q (w 0x75c13080370066 0x93429c422583f2 0xc4c1f1805e8513 0x32c5bd81430376) (w 0x83c0fc81e7044a 0x17e004802f04ee 0x16e40f3cb270e8d 0x1e640eb830701ce))) (q (q (w 0x8f4585820d0282 0x24017827703f2 0x14645f74293841e 0x21c43b742b19092) (w 0x17d42fd87b10562 0x1b3404280670712 0xfcc098823314b2 0x252c0a181bb0626)) (q (w 0x9dc11280cb16f6 0xa4c004802f03f2 0xc440f342b1841e 0xad6500850b0a12) (w 0x1c0a1aac4210511 0x1dac3b787291646 0x17d43f187d106aa 0xad40dc80670712)))) (q (q (q (w 0xac4157804d06e6 0xc4c29883f31296 0x22dc01b81bb0506 0x32c5bd8ac10286) (w 0xb2c1498225019a 0xbc0fc827700be 0x2dea02fc20f0012 0x14c4299886311e2)) (q (w 0xa4e0fc82770a96 0x83c004802f00be 0x1d74107808880bf 0x91c149405f80be) (w 0xbe004802f00be 0x17e46380df0c15 0x22638186b10dd9 0x2d5206fc9571581))) (q (q (w 0x2eb412c41c98392 0x149c507420f94c2 0xdf4193820f0f0a 0x95a107c02f043e) (w 0x83e107821f978a 0x2962123c3c50f1d 0xa4e0fd809b0472 0xedc16389fd07e1)) (q (w 0x285a158c37d076a 0x93e12785350636 0xad61448519171d 0xd563828a570db5) (w 0x2c9a1abc82314ad 0xbc12088530912 0x17245dc871a870b 0x1d1a1c6c2b50cc6)))))))) (q (q (q (q (q (q (q (w 0x9044298489070a 0x2c1a1c2c20f005e 0x9342e587b508da 0xedc17180850432) (w 0x8621dbc291076a 0x23843a0846d0f82 0x105415a86630b92 0x93438d8291076e)) (q (w 0x26f437842198e8e 0x1bfa1dbc7050e4a 0xedc28c87670b06 0x2fc437e43b7849a) (w 0xf7e11f83b6877b 0x50c1f081bb0625 0x7e413b820b044a 0x89614983df076e))) (q (q (w 0x1c0c3b789290929 0x8941dbc76b0e52 0xe141498219113a 0x866107802f06fa) (w 0x8960fd829d0ff5 0x8dc1128b9f01dd 0x250a077c02f03f6 0x2b0a149c37d10de)) (q (w 0x1d9c5f2846f017a 0x96c1328519049a 0x7ec07e814903b2 0xb1418740bd853a) (w 0xd04162830a870b 0x2f41c2850904ae 0x7c1be8943164e 0x2f60178b9f085e)))) (q (q (q (w 0x2e1438b813114c9 0x1c0c3b78929137a 0x11cc1d980bd0ed6 0xdf44a180ef0526) (w 0x2f610c820f005e 0x3be244846d0e81 0x1b1c37389b70e21 0x1d3212bc8350cfe)) (q (w 0x3bc3f48257106a 0x251449e85bd11c2 0x5a412682b50cc6 0x206c2cb89b681df) (w 0x1c5c31786350fd6 0x1d1c494880b08da 0x1d4c34286d30dda 0x3be0b480ef0ed6))) (q (q (w 0xb3423683bd0ecd 0xad4331866511c2 0xb8c07783b7049a 0x1054219809f0772) (w 0xdf410c80bd0562 0xdd205ec20f005e 0x3be1f483690816 0xbc05e83c503cd)) (q (w 0x26c439940bd841e 0x83e5ba86e70e22 0x22ba10cc0bd1629 0x26c45c4257846e) (w 0x1bca149c3c506fa 0x132443589950272 0x1c5a158c653041e 0xac439c870310c2))))) (q (q (q (q (w 0x116c1938b8b0952 0x20c21785f10526 0x8641e28257017a 0x2f458e802f06fa) (w 0xac624785148527 0x122415ac24110a5 0x147459b8538876f 0x21dc39643bd96ba)) (q (w 0xa5e14b86e10e16 0x1ce44d783a90ea5 0x2145dc83548753 0x83c41a82e30772) (w 0x17244708563052e 0xef43318669127a 0xf1440583b70752 0x1054017837d0432))) (q (q (w 0x83e14980bd0106 0xef433185c916b5 0xa5e11f88528433 0x2f404184150431) (w 0xac210cc20f0526 0x2f410c8b51047e 0x86601783c9041e 0xac637985830e31)) (q (w 0x4641dc83010181 0x7bc4c282bb010a 0x2dd437e87230e66 0x132428e82b08183) (w 0x17241be80c10233 0xef433485630cc6 0x105444a823f0a2a 0x83c14980bd0106)))) (q (q (q (w 0x30610c802f0792 0x171c40c817909d1 0x2c3411f86310a2a 0x2d443b587290e06) (w 0xf2410c80c10e72 0x83c14980bd005e 0x1bf454586e68183 0xcf41b9417996ea)) (q (w 0x5e210cc311061e 0xef433485630232 0x30405e8083082a 0x1bb208cc20f0526) (w 0x1dac39487031176 0x30408c8739135e 0x2f605e8293041e 0x1632060c0730165))) (q (q (w 0x2ccc1f8411984ca 0x2ecc130417986fa 0xa4e1e288ae841f 0x1b043e4836102f1) (w 0x87c2a3808f0542 0x20c218854b0f12 0xbe01780bd0862 0x20e024804b03a5)) (q (w 0x8920bcc195060d 0x87e0278195846e 0x89623d836508f9 0x2e94158c94302c5) (w 0xd7423c43078f32 0x1ab423c430f86c2 0xb1c066833d88fa 0xe041aac3e907d6)))))) (q (q (q (q (q (w 0x9621dbc48506bb 0x1eec27742598f0a 0x1e6416383e508f2 0x141412c81e687bf) (w 0xedc2068799174a 0xf8e0178459005e 0x14d2216c23712a5 0x141447a87bd0976)) (q (w 0x14d45c883ec885f 0x140c4a384b9063e 0xbfc0c5431f885e 0xedc01742ff8a2a) (w 0x1e140cc81c8876f 0x102c50b8799081a 0x11f40ae83028393 0xedc0e482ed07be))) (q (q (w 0x11641f1802f090a 0xc7c0f3415d805e 0xc0c241835c8607 0x13bc5924303805e) (w 0xb441f287bb063f 0xd763cc8ba50392 0xede18181c903cd 0xedc24182ed0a59)) (q (w 0x1e645d289430a0a 0x11640ae802f0606 0x784277415d805e 0xfa2181c47d08f2) (w 0x1340258381060a 0x3ba1efc15d076f 0x2e945ea82f7060a 0x12c205879905c2)))) (q (q (q (w 0xf7c077c02f009a 0x1af437442e182ba 0x1d645c787250e26 0xcc21f1c5190e9e) (w 0x1ca43768387011a 0xb4c1f187530eba 0x2be40fc88df0f02 0x2e94216850507e2)) (q (w 0x10343cc8307024e 0x13741128149061e 0x12c1708483075e 0xfcc017815d009a) (w 0x576017845907be 0x8964a182f91665 0xb861be83eb08b2 0xbe459f835d0605))) (q (q (w 0xdf40e48943044a 0x1164077422588b2 0x89417d83b5078a 0xbc0ae82e106fa) (w 0x57622c802e81df 0xc0a112c2f70efd 0x10341f88259058e 0xe04282835504aa)) (q (w 0x78c0ef848085c3 0x103412c82c7063e 0x250c12a83eb07e2 0xbc1c082e10a0a) (w 0x956017845901de 0xcf41d587c908f5 0xb864c3870284b3 0x9541c083210a09))))) (q (q (q (q (w 0x1d4a077c15d01de 0xe0415840af815e 0xd8c1b38479090a 0x3bc017804d171a) (w 0x5de0bb826282bb 0x95622282f90679 0x297a158c31b07dd 0xf9c12782d1068a)) (q (w 0x285a127c02f07c2 0x1eec12f87990562 0xbe45488b9b049e 0x3bc12a804f088a) (w 0xbb40f3424f805e 0x9560ae802f0606 0x79a0e4c1c91009 0x45c0e482550906))) (q (q (w 0x574077824f019a 0x7a077c381005e 0xe141dc8515016a 0x2d627f82f3078a) (w 0x3be017845901dd 0x57627282f708f1 0x1e220e4c33f06e5 0x93e01780ef09ca)) (q (w 0x13a12ac2a31189 0xbc0778255049e 0x3b60768126849f 0xac627382ed0ca1) (w 0x152c02782a314ed 0x3bc1278435005e 0xbde11e82fe849f 0x29da17fc23f0c19)))) (q (q (q (w 0x152c04743038a96 0x219a127c0ef049e 0xc1e0af82370d6a 0x1e3a187c4df1551) (w 0x2a541cd431b8796 0x101c5e3853313ae 0x275c1a7431f86f2 0x2392190c31f079e)) (q (w 0x150408783f1059e 0x8f413942ab8556 0xb3e1e78a2c84e7 0x195a198c3cb1015) (w 0x7f432d435582a6 0xd7615f821883fb 0x2a2a190c54b0641 0xae21c2c28517fa))) (q (q (w 0xc9c08342b98246 0xeae4658960820f 0x1d121efc9f9121d 0x11640ae43e38642) (w 0x894027415d809e 0x26f438a422588b2 0xa021f2c76d0e02 0x1f1c29a428190c6)) (q (w 0x6dc3d1425184a2 0xfb6118822687cf 0x1412217c8410db5 0x121c158443388b2) (w 0xcd4197844c8563 0xcd61a68790865f 0x1eec4548a950a69 0x28fc3b983cd07de))))))) (q (q (q (q (q (q (w 0xa8c1f18379069e 0xc845b3434d8f46 0xf8a1a6c407069a 0xd361a6844985b6) (w 0x1c9c53988c30b1d 0x22dc0ec822d024a 0xa8c218875b082a 0x1bac0fc83210f46)) (q (w 0x10c41f1857b0cb2 0x2fb41908a3d00ce 0x101c1a683210eda 0x2cd43b9434d8892) (w 0xf8c1bc840707d6 0xa8c1824449869a 0x33445481b304b6 0xfac13b831307d2))) (q (q (w 0x11241bc81f9080e 0x5e45274305869a 0xd361518bb082f3 0xc16190830516cd) (w 0x101c51f83e7020d 0xc12083c30506f2 0xb6c2038107158e 0x48436e410787c6)) (q (w 0x47e08f86aa860b 0x258a190c2a50a91 0xf843dd43e382be 0xcd422f43e18f32) (w 0xa0429743358926 0xe0421942818a66 0xe8c171847e87cf 0x112e13282008893)))) (q (q (q (w 0x5241d182e315a9 0x18ac42485ad02de 0x27dc09d81ef0c42 0x118c158870088c7) (w 0x10543b687150eb6 0xac627387450862 0xcd20d0c1a10e59 0x15d42f985b30322)) (q (w 0x12cc25880030056 0x1a0c40c863909ae 0x12ac3b484c10d9e 0x1ee42f187268007) (w 0xe9c3ca80850292 0x1b3c34186030c5e 0xae260892705ca 0x7041ec89270006))) (q (q (w 0x1054218875b153a 0x1da426081070ea2 0x1c5400482a3048a 0x41c21882b10eda) (w 0x2d9c0fc83e68323 0xd0418542b18322 0x32c04080b9016e 0xf84451820b0a6a)) (q (w 0x10d408382771006 0xb4c09882a303f2 0x1d14255845f08c2 0x24151802b1032) (w 0x1db4260892705c6 0x1da408384310eb6 0x2de1588191082a 0x2e611981f715ad))))) (q (q (q (q (w 0x41c05b824f0341 0x17c0f886dc8323 0x1cbc20a815b0e32 0x5bc0a4844880bf) (w 0x188431588490b5a 0x2084379846103de 0x1cbc38384ab00be 0x17e24184e7082a)) (q (w 0x56e38283df0de1 0x17e312852100bd 0xbc241854b1141 0x9c20d0c0b7020e) (w 0x272420084610352 0x20642b18617057a 0x182c426812511b6 0x1b7425581ef0c06))) (q (q (w 0x1cbc3798719165e 0x68429086750d66 0x7fc20a862505fe 0x93c0c8805f0172) (w 0xbc2188435086e 0xc0a02fc0b7020e 0x99c09d8ab30506 0x7c437441a183de)) (q (w 0x1c4c0d086ff050e 0x1cd4365869d0d02 0xbfc06b41a18eb2 0x1cd43a181a10172) (w 0x10c420a805f0eb2 0x41c05b824f005e 0x2c4c333405f8322 0xb8c4238a84816f)))) (q (q (q (w 0x1d6c39383a3050a 0x24fa05cc8490f1a 0x1c54134894113c2 0x7bc4ec860910f6) (w 0x35e142869f0d06 0x115c18784870e89 0x1c540cb888e8323 0x138c0e089d901ae)) (q (w 0x35e0db8737050a 0x2a6406b81910e01 0x2e430986430bb2 0x1cdc22b84150e4e) (w 0x41c3a88431036e 0x35e0c8805e8173 0x2dc38a8623121d 0x254417180d70e02))) (q (q (w 0x105405c8161054e 0x6dc39b845709c6 0x24218875b00be 0x17c0db8431020e) (w 0x138c0ed818c816f 0x2e6083802f08ae 0x35e22b8485061d 0xbc05c854b1449)) (q (w 0x1e8c02f80b7020e 0x2de0f78b0880bf 0x12041c082c710ad 0x77c024825508b2) (w 0x2e6273805f118a 0x5860bc834d0f31 0x1d420bcc33715e9 0x274c001418d820e)))))) (q (q (q (q (q (w 0x9dc0b040038fd6 0xc015416183f2 0x1da42608245124e 0x274c3fb863c8007) (w 0x13e40f6856f0412 0xd44322895909ee 0xc211841f0ef6 0x1a7c34182450956)) (q (w 0xe3b484c10d9e 0xa8c3b681610e2a 0x70402f83d9036e 0x2e4004818d0172) (w 0x20ea015c107073e 0x220c18440b98846 0x5e6160833702f2 0x1d120c6c8cb1121))) (q (q (w 0x1d6c1be804917c6 0x11820c8c05f0056 0x206c521845f0bca 0x295c2c884ab1032) (w 0x994042809b0dd6 0x6440fd8465045a 0x152438a86ad03ba 0x6dc15181610eda)) (q (w 0x1b3c34f8049009a 0xac3ad81070ea2 0x6465b3816180be 0x5840c884e30319) (w 0xae02f802b0eb6 0xac01784e70f11 0x13a015c05f020e 0x121c1f2416189ca)))) (q (q (q (w 0x6340bc852c831b 0xfc440182c70a0a 0xac0b080cd08b2 0x17c2a484bf020e) (w 0x8920bcc3810e8a 0x13c08383b71632 0xac02f8179054a 0x121c0ae418d8702)) (q (w 0xbc414c41918056 0x644015804f08b2 0x5840bc82a5031a 0x5860bc82a50056) (w 0x139402780cd02ed 0x58452d82a103f6 0xfb20b0c05f0056 0x2d9a04bc1f7012e))) (q (q (w 0xc84027416182c2 0x36c2b7417989da 0x27d43fe84f909ee 0x36c256898281b7) (w 0x1ff405c828d0ef6 0x7b44d2418d93ea 0x13e20c8c9c90576 0x85a0cbc1ed095e)) (q (w 0x1920d0c159051a 0x2440368557018e 0x1a0c26b8a1f0962 0xf6405c88190d9e) (w 0x1fac4e98009048a 0x1963ad81070ea2 0x21f433581b10ef5 0x65c48682fd119a))))) (q (q (q (q (w 0x182c16687b50b9e 0x1a7c34180650c0e 0x1d6c08387510d9e 0x1fac1a487690982) (w 0x14432380da80cb 0xe243758401024a 0x228c10580670476 0x18b423087010262)) (q (w 0x1b3c34f86830956 0x1d4413b81f90982 0x2e4028c715020e 0x2a640c840c78ed2) (w 0xbf4211811d051e 0x1d4434f868300a2 0x158c30b8245020e 0x181c305884d0f6a))) (q (q (w 0x20643f58065018e 0x41c00487690eb6 0x63453c40518692 0x1961a489d30982) (w 0x1dec27b84ad0aa9 0x13040cb82fd13c2 0x17fc2e189a3018f 0x1b3c34f868300ca)) (q (w 0x17c01581790692 0x1da408387510172 0x255c48d40658eda 0x31c0698b0114f2) (w 0x19438a827703f2 0x191405c8b230e02 0x1442e386030c5e 0x1db4367869f0d06)))) (q (q (q (w 0xd243ad87690e4e 0x584083800902f2 0x67a028c05f0056 0x200c0658b45035e) (w 0x2142032c277116e 0x13b452d40b981b2 0x8d40a48046818f 0x26dc47086eb0f2a)) (q (w 0x17ec2ca85bf0c8e 0x7a40e1870109f2 0x1a0c00184ab137a 0x1da43b6875b0d9e) (w 0x12fc3a883d90542 0x296c15080650e2a 0x1440b0800900be 0x412001c1070056))) (q (q (w 0xe0459083f10a4e 0x15242a1804f064a 0x14602f802b0642 0x14602884e103a5) (w 0x196001802b00be 0x732082cb2b1451 0x1141c34161899a 0x22022c7eb1036)) (q (w 0x19402f81070756 0xc9c48e40038006 0x1961118ad48013 0xbe40bc82ef0e89) (w 0x18e4249417980a2 0x97c52b818f0b22 0x1bac18a852b0e2a 0x12fc1f883eb1006))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc066808f0132 0x41c3a8837d054a 0x24dc3a2408f810a 0x12ac0bc81c5011e) (w 0x17c028876d06fa 0x29aa047c0030056 0x13c063817988ee 0x1c52063c1fb14b6)) (q (w 0x1bac0738b1b11a6 0xfcc3cc80850136 0xd941f483f1038a 0xdf402880c706c2) (w 0xa8452d81070ea2 0xc015805f011e 0x23e3b68bed00a3 0xc00482eb0e89))) (q (q (w 0x2422001c08f00a2 0x1e243e5810f0702 0x17c2a58547005e 0x13a004c1070006) (w 0x17c2a588290056 0x1460838003005e 0xcdc5e6881d1299 0xac5a082ab07e2)) (q (w 0xbc3c484db049e 0x43c1548009020e 0xc2a5854700a2 0x2dea001c38100be) (w 0x1214450400981ee 0x14627385428057 0x2f7202fc2a10a8d 0xc581408f89c6)))) (q (q (q (w 0x41e0018730818f 0xe520c6c3c30eed 0x37c1a2820b0a16 0x1e140d98441097a) (w 0xc7c128853507d2 0x3bc065840706f2 0x7e445b880304ee 0x1d1a06fc283135e)) (q (w 0xde41a283950796 0x3bc13b84070a6a 0x1f40dd80388323 0x65e0fc820d0c82) (w 0x19c2ee893d0159 0x142c38189e31516 0x14d40c88197047a 0x9dc0778407178e))) (q (q (w 0x2b820c8c6ed024a 0x177405881371516 0x172420f84230b2e 0x1ce444c88070b9a) (w 0x1b4c35080df0322 0x1bb4092808d073e 0xd5c36a40b18e52 0x156422240df8dda)) (q (w 0x2de44ea83e910c6 0x14d416285050582 0x1d4c2038379147e 0x1ce41cf826701be) (w 0x27545b741918e2e 0x101c0c88a3f0582 0x99c06f875306f2 0x49457787170e72))))) (q (q (q (q (w 0x1c5c39c82670dda 0x6a61608b888323 0x6443ae885b1562 0x99c06f8753080e) (w 0x1c0a06fc7170e72 0xa0c0f7822b02be 0xea409289a9057a 0x1d4c36a881b0bb6)) (q (w 0x1ce413386ed005e 0x37e06f80850e2e 0x1d4c3ae88890ec9 0x95c55583c5005e) (w 0x4dc4408c008323 0x170c2b186151346 0x26742ff87eb083a 0x4941fa8a11169e))) (q (q (w 0x1bb43a986a10d0a 0x3bc1d441b18e2e 0x9040d88764836f 0x70611e82370e52) (w 0x70411e8241036d 0xfcc53041b7846e 0x54c3e188e68383 0xf3c07880c28387)) (q (w 0x1d92061c07d047e 0x1ec3b780ef0a3e 0xc32078cb1d0ee2 0xd1c20941c586e2) (w 0x10fc0018444839b 0x13c17481c483a7 0x140c16841c585b2 0x121418341db8a02)))) (q (q (q (w 0xb7c1ce41df88ae 0x287403d852b1332 0x7b6242851083d3 0x8a016c02d1525) (w 0x5ac09f42098602 0x118427c812b0346 0x16f443287528257 0x5ae25a88d0827f)) (q (w 0x24ba0d1c37715d5 0x27c08a8223857e 0x8dc0d18967044b 0xddc28982cf047a) (w 0xddc4b342518782 0x101c4e642698782 0x8840c2427193c6 0xcc16281f3028e))) (q (q (w 0x2c7203fc02100fe 0x149c16287791286 0x110c026807f072e 0x944284854b12aa) (w 0x9c41348225013a 0xddc1e084890582 0x2cf401c407f8446 0x17e403e82dd1332)) (q (w 0x276128850903ee 0x2743d3852b1679 0x9a4112807f03ee 0x2c7203fc2510a12) (w 0x1240b38185094a 0x9cc30e854b013e 0x5045b883770042 0x14242958b3d0a02)))))) (q (q (q (q (q (w 0xf0424481a304a2 0x1fc55887a7090a 0xb1c24f8b1c813b 0x2743e683b912aa) (w 0x149c1398b3d0a02 0x68c1a787a70a56 0xf041bb807f1562 0x1fe12885090a96)) (q (w 0x152c4b589730e71 0x27615f83c1069e 0x51e28c851b0ec1 0x1d1a0b3c2cb16a9) (w 0x2740b38185828e 0xafc558834f0a4e 0x2762a583c1058e 0x110c1af8b2d03f9))) (q (q (w 0xd3a0b3c03312be 0x1e140b381f3835a 0xe343a341678066 0x21404c841502ce) (w 0xddc04e83b9076a 0xe204ec54b0782 0x2ac42fc807905ba 0x8aa04ec09d0f4e)) (q (w 0x110c488880f02fe 0xd8c30e834f1442 0x26c4c9818d04d2 0x121403f85d5013a) (w 0xf041bb84890a12 0x9a203fc2510a96 0x2761e081a3044a 0x1c1436d89cf0e31)))) (q (q (q (w 0x145411b809c82cf 0x1fc15a83c10fd2 0x27620d872080ff 0x1c82051c0a30165) (w 0x18fc3aa40b38522 0x63628e871882ff 0x1f7459b41a38e52 0xfd446d4221935e)) (q (w 0x89628e87308447 0x1b92115c8790ea5 0x213446342518a36 0x146c39442698c2e) (w 0x48c06a82bc8533 0x1ca4001872081ab 0x1b4a155c421082e 0x1ce2158c6c30006))) (q (q (w 0x1ca43ae86ed100e 0x3dc1c98412856b 0x24ca07bc3430422 0x13ac130820f0932) (w 0x9d62808275162e 0x24444c6810901d9 0x28c2076c23f03ee 0xf0411f80c300f6)) (q (w 0x42628d87468187 0x235215ec8630399 0x3bc39f83f50836 0x1c241c186df0916) (w 0x45419e42bf8e8e 0xa0c54542d18766 0xafe2a582be85b3 0x54c0f7813b0b89))))) (q (q (q (q (w 0xba620b88da85bb 0x2672177c13b02dd 0xd6410c42f187ea 0xbcc241891f05fb) (w 0x286445b43018782 0xc561bf83b88607 0x3b404d81810412 0x1bea076c2970792)) (q (w 0x130c39f88b503e2 0x12a43c2851b0ec2 0x2ab412783f30626 0x9dc11f820d00ee) (w 0x60633282cd03f2 0x82628d83890e95 0x7e410680670302 0x8fc13b8aad049e))) (q (q (w 0x3420c0c663128a 0x9dc45b8261053e 0x25c068429783f2 0xa0c29c409792ca) (w 0x127c25f8097122e 0x116c3c28bb7063a 0x6045608195033e 0xe42a580ed12d2)) (q (w 0x2ab41278297035e 0x8fc10680770416 0x1d1a04bc1f904ee 0x25c56080ed83e2) (w 0x2ab4127820b052e 0x9dc11f820d00ee 0x263a04bc54b03f2 0x3c43c283131582)))) (q (q (q (w 0x1dc556824f0416 0x7e413b823f041a 0x3b62a580ed0a96 0x3c60fc82770605) (w 0x116c04c80d103ad 0x7e41bf850508e6 0x1dc556824f0792 0x2660fc823f041a)) (q (w 0x34410782af122d 0x19c104418183f2 0x1e1418983f301da 0x25c0c08049033e) (w 0x3c410581af0a96 0x83403b8aad049e 0x25140fc8277047e 0x146c05941958cc6))) (q (q (w 0x127c25f81950a72 0x67c3c2831d08b6 0x2644b481810092 0xe42a5809701da) (w 0x93c03b80f1035e 0x8fc106820b155a 0x14ca04bc1f904ee 0xe404b8531068e)) (q (w 0x93c03b80f1035e 0x8fc556820b041a 0x2a0a04bc1f904ee 0x6cc01c809981ea) (w 0x14cc1a381f9131e 0x262076c2770a62 0x101c07740998066 0x14cc0768003032b))))))) (q (q (q (q (q (q (w 0x20454140ed84ee 0x2600481af0132 0xb2c1b9830b0309 0xe3c0c085050096) (w 0x84407b82330a16 0x6640d7801f0416 0x1e9c2088273081e 0x9dc0ca898f0012)) (q (w 0x3b42a5809703f2 0xd3c16285048013 0x65c078850b06f2 0x9dc01b80330366) (w 0x2418980ed03f2 0xe5c1a284ea8133 0x142c1bd80f1872a 0x1d0207bc1f904c2))) (q (q (w 0xa2433188e108de 0x19440a48747049a 0xabc5ce83630ba6 0x110422285070796) (w 0xfa4558834f082a 0x12e419d834506f2 0x3dc1068197153e 0x22dc1308283021e)) (q (w 0x152c04b81f904ee 0x3b404c80090626 0x67c0ec818a81ef 0x65c0108ac10972) (w 0x142c28383cb0416 0x75404b81f904ee 0x1f43c2402181da 0x1e1403e88e2821f)))) (q (q (q (w 0xd141bd83948303 0x841898181097a 0x264004831301ee 0x2660dd81428043) (w 0x6744b784c90255 0xb3441c86b70e76 0x198c332888b128a 0x4ae264853881ef)) (q (w 0x1c8a07bc96901ee 0x3dc37387571502 0xdfc1618a970e8e 0x58c141850508f6) (w 0x83c48b8275092e 0x34c019886304c2 0x8445bd80e7006a 0x2804284850b0132))) (q (q (w 0x9dc0ff823d0466 0x12a42a5809703f2 0x8412780090626 0x2a04128403381da) (w 0x3de28d87208133 0x88c37640998132 0x26439487530eca 0x28143aa409992d2)) (q (w 0x93c282837f0132 0x6441fa883e8133 0x25a40ce87530eca 0x1dac28d875e8287) (w 0x57c1b583750286 0x174c21e83690292 0x87c4a1837f0592 0x2b041418099053e))))) (q (q (q (q (w 0x245c24c84970936 0x39c01a886304c2 0x82c10680670102 0xc4c010824f0066) (w 0x25c0fc82770012 0x1c92004c0ed0a96 0x832010c6e911b6 0x243c37d40338466)) (q (w 0x1bfc11b8724806b 0x4c10d868e8103 0x42c3f040978022 0x744c8809b07ba) (w 0xaa41f1804e8133 0x10145da40ed854e 0x2bc3cd8b628217 0xb1c23c40af8eba))) (q (q (w 0xfd43904143893e 0x13426e8ac48303 0x140c32f418588ae 0x13c0b18b8c8323) (w 0xee416883b4832f 0xbb416d8308833b 0x1c0c3188738833f 0x1d820d7c76b0e52)) (q (w 0x91c39f41b38a32 0x6ee127851b12d2 0x25a40dd82470e8d 0x147c37441bb849e) (w 0x1c243f981d58dca 0x4dc0d2816c83af 0x1c6c15d855b08aa 0x49441c80110202)))) (q (q (q (w 0x185438481d514ae 0x17fc3f585810ac6 0x5b61238a2f03ae 0x115415d826f14cd) (w 0x25c41c81010ab6 0x16042b18615015a 0x17fc3f581250f1a 0x29c03987f30bea)) (q (w 0x1cfc20b873c815b 0x105c37141018a2e 0x25b405681010dca 0xa9402784e102da) (w 0x17c2a381e30506 0x241f981bb0a86 0x1cea056c415049e 0x1d2c20b8749048e))) (q (q (w 0x1d22056c24f015a 0x91c370871d11b6 0x4061f98517156a 0x1aa20b6c45b1285) (w 0x151c2a281a589c6 0x1cea0ddc6d1019e 0x13a080c0ad0202 0x33c2a38a770876)) (q (w 0x235437241d59056 0x76628d81d78e1e 0xfcc0ea8209969e 0x90408080ad0012) (w 0x822107c24f03da 0x45c1d74209849e 0x24ec06b8457144a 0x57206bc48509b6)))))) (q (q (q (q (q (w 0x14c20aec2a50546 0x25c42098a1710c6 0x5dc22c82ed0a06 0x29dc27281d30222) (w 0x35c0ae85450a8e 0x90410783d30412 0xfcc24281ed0a1e 0x404056824f0012)) (q (w 0x1b9c3d5875681af 0x2354386415d8e22 0x18bc492420991b6 0x83e464806d008a) (w 0x83c13287a51465 0x3ec5e9892705ca 0x15141b384bf03a6 0x1b641f9815d0a8e))) (q (q (w 0x1a8c33686e30012 0x1fac59c420f8d12 0x171c53c421f9032 0x12a449580448447) (w 0x9363f5821f0712 0xa8c02783490446 0x5741078283054a 0x1a8c33686e307e6)) (q (w 0x2bc00486d90d12 0x1b643728a9d0a36 0x93c00483f30412 0x35c10a8101015a) (w 0x1b7c46a8708815f 0xfcc057824702bb 0x2be08080ad0012 0xacc4f084b7120d)))) (q (q (q (w 0x18bc322822302c2 0xdbc1b6856f0bb6 0x185443e8889089e 0x1d1c54e824d0b8e) (w 0x1d0439f873d0a36 0x28bc35b86930cee 0x145c38482098a2e 0x241f980d7015e)) (q (w 0x2be08080ad049e 0x72c42483a114c5 0x9b40d5862109f2 0x35e3238a1f096e) (w 0x18d404a857714c5 0x4f62aa813d0b12 0x4f450f888b01ad 0x15bc3ce83870d0e))) (q (q (w 0x22241b6820306de 0x4f6150874681af 0x2144f0822709a6 0x21243d88a63143e) (w 0x35c2fa85fb0fc6 0x23540fd82031112 0x4f411340d7953a 0x213453180850a36)) (q (w 0x7ec11b80d70c2e 0x1cfc38d87090e7a 0xfcc35b86930cee 0x2bc08080ad0012) (w 0x1c1206bc741049e 0x145c55a86db11aa 0x143c12083d2827b 0x4f406b848503da))))) (q (q (q (q (w 0x404056800907e6 0xfcc0ae40af815e 0x40412380ad0012 0x1c82056c0af145e) (w 0x42439f40af8532 0x93c056854b03e2 0x406458870e81af 0x2d3c43c896903b1)) (q (w 0x241f9896901ae 0x42612780ad0a96 0x93c056854b0455 0x185409b8c00827b) (w 0xe242ff87eb0ac6 0x2cc4d4826f04da 0x1cfc1e28257013a 0x49434c867d084e))) (q (q (w 0x106c37280730836 0x8dc14982be813b 0x5763b281b10e52 0x4f406b854b0a36) (w 0x93c00480ad0212 0x35c0ae809d03ae 0x2b42a5800907e6 0x40409e8109049e)) (q (w 0x93c00480ad0a96 0x2b63ba8aca813b 0x29740f182f708fd 0x197c0898141055a) (w 0x7dc5718ae502be 0xad406bc2ff0912 0x40630682930012 0xfd43b280ef01bd)))) (q (q (q (w 0xe0c3068101169e 0x1d941fa8b4c8213 0xf4400e8b0e8227 0xbc0f88112827b) (w 0x25d2084c3830212 0x4041c18113805e 0x8f41c180090e72 0x183406b80b08203)) (q (w 0xe0c0808969017a 0x8f4149875d0012 0x2f41988752817b 0x2f44b48108817b) (w 0x183406f40d78526 0x2f406b802f01de 0x35e1c181b70706 0x1f7c43e8a4d15b9))) (q (q (w 0x206c2e785630c2e 0x180c305884d07f2 0x1d944b48a4111b6 0x1d7404686a10d0a) (w 0xb6c1a740df824a 0x90437680df01df 0x2aac39483cb00fe 0x2f438b80d70ea6)) (q (w 0x35c3a983cb0a2a 0xfd43b240bd8912 0x37e05e874681af 0x2415a80b112d1) (w 0xa7452440b18eba 0x15c44d98a228203 0x50646e8a408213 0x2f4c0aec36703a5)))))))) (q (q (q (q (q (w 0x6ae2a585470a8a 0x1de03b82310419 0x6c629789890a61 0x27a0dbc6310ebd) (w 0xbf410c83bb0096 0x1b242fb804e813f 0x73429841cb8da2 0xd9c0ce41cd8a66)) (q (w 0xf1424182f30f06 0x2a843138734833b 0x226044871683b3 0x78e2a281170a85) (w 0x51e0a38a150ec9 0x1ca2107c00303b1 0x83c58e416782ce 0x8ae03987ee841f))) (q (q (w 0x936298878b0361 0x24ec08b855903a5 0x1c1a128c457144a 0x1cc439686dd1422) (w 0x7562a581d484e7 0x1dbc2a582470e85 0x1c4c1fa88d50836 0x2f213ac6e90ec2)) (q (w 0x1d4a05ec2470a96 0xaf412640d781ae 0x138c02742898502 0xa44559429789c2) (w 0xaa613285b6854f 0x130400487c50e1d 0x342156c51f0df6 0x774232826304f6)))) (q (q (q (w 0x15141b38bd309da 0xabe0fd82a100be 0x1bea15ec31b0e7d 0x82401042bf8f8a) (w 0x51c2a583f5082e 0x1c940ec80090e26 0xa0c1a540218a3e 0x145c3aa81ab0dca)) (q (w 0x14cc132873f048e 0x1d7c3a582ad013a 0xabc39080090e1e 0x7640a3851f0a96) (w 0xafc2a582bc8357 0xabc390875f0982 0x147c38781470a96 0x6ae0d581d90012))) (q (q (w 0xb7437f831b0e85 0x2438981470a96 0x28bc13a420983b2 0x1d8400480210eb2) (w 0xabc39282090e9e 0x51c3b381d90a96 0x1c4c16e86ff0356 0x152c15787250012)) (q (w 0x6ac0a3876703b2 0x6ae4d5873e8043 0x26f425f82d90a89 0x158c2a581ab0dca) (w 0x2438789f70c56 0x152c09641ab8df6 0x8261348452825b 0x151c41480511795))))) (q (q (q (q (w 0x5fc0a4865680a3 0x7b4242824108fe 0x1d843aa87210356 0x1504150841503aa) (w 0xa8c152804f06c6 0x51c2a5802100a2 0x5045f3405183b2 0x1d0a0a0c7590dd2)) (q (w 0x1c940a0817f9356 0xa0c15080510a3e 0x51c2a5802103aa 0x9040f6405183b2) (w 0x8428f817e8283 0x1d3a0bfc1470a96 0x1d0c178897d0796 0x152c01086ff0276))) (q (q (w 0x1c4c0a3817f0dd2 0x91e0ec80090a3e 0x4b43a783cb0e85 0x7b424280810a1e) (w 0x5fc374824702d2 0x2428f87130eb2 0x51c2a5802103aa 0x15fc3a5408183b2)) (q (w 0x143c39086e5025a 0x6ac242842d0282 0x2043b0870f0eaa 0x152c01081d500a2) (w 0x860ec81470012 0x1c0c255813b133d 0x1bfa028c8b30a32 0x14645980510fce)))) (q (q (q (w 0x1d0c46f82570149 0x14403f80df0a32 0x32c06689c7024e 0x278c1698af700ce) (w 0x241278379072a 0x840018b1d032a 0x1441e581e680a3 0x840018b1d049e)) (q (w 0x1c64540872e8043 0x2912040c6dd00a3 0x67441340a5846e 0xf3c1208a448197) (w 0x49e155871e819b 0x120c05a837f0195 0x45e08b8258816b 0xdfc1e482f90eed))) (w 0x120c22c80ca828f 0x78c151819682ff 0x136c512893b04a2 0x19588ae))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2089179),(2,573056609620613556358854483647042966044676),(4,16711639221),(12,17716936713),(13,17717067785),(15,11275534473),(16,2040042),(17,13423149193),(21,1153058409308135593),(22,1153043014937452725),(23,136904634491092),(24,129207314636983),(25,9187325326054764462228),(26,11364176226488867577909),(28,13691617436),(32,14942214005766452543494),(33,1044962122310475815),(34,1032469801194075023383621402630),(35,1148520721666203814),(39,13825851550),(40,7896044233142460432409),(45,38386383429055384903532548),(46,124259244089522),(47,1153061707239088311),(48,193141617416390632146481496068),(49,17181794485),(50,8781690619464139595927),(52,69787045917100248357865532868939268100),(55,127242578699645023422644228),(59,6936800029964349186201),(63,136903627808937),(64,7896044233144138719290),(65,1058467972921122975),(68,76773431130083796770848853),(71,1148547112495407279),(74,10256632915856673923090),(75,20805238791),(76,534855084482626400725027332249),(78,1121517817478733993),(79,574469468155680921612702646408),(81,1535745066797269000),(82,1121523315305275561),(84,50583239688228),(86,70126220825224439517225110),(87,139652607950902),(88,76775976987948047913910398),(89,981884782848458815),(90,1121523315238314152),(91,1333210627988291608),(92,792306108178103035390045765636),(93,64473561576994006739839920486821789700),(94,1121514518205505662),(95,75263528436841002149552264),(96,10330559516384881221640),(97,9187446939737377677448),(99,16644915419),(101,75264192600716640524058825),(102,1121523315103834265),(103,140201558532283),(106,175925081907227),(107,1144034166347645021),(108,175926021586973),(109,7464768566619973693570594738765830),(110,210015244378174),(111,139654688219262),(112,230901602918425),(113,129660688624812113319378964),(114,129207382007964),(115,116558635663509),(118,77077581330124838779936937),(119,120411020501193),(120,71636972352453842398707867),(123,119858982281270),(126,855786745887121574),(128,8670811988391068295322),(129,6912925703),(130,89468996991526063652012090),(131,140200215527482),(132,221502905505448444989720219986514291932517739104616452),(133,66196547882742782398660761),(135,1067482318598742165),(137,1144051209986539579),(139,8560329705974935437503),(140,103908412661796),(141,1585318752055189529),(143,162739801882641),(144,175925887369241),(147,117659958763574),(148,10805821592),(149,1720444883556876350),(150,77078207870841217761058841),(151,1878024136908111907),(155,175925551816736),(156,60480387719209),(158,616558220048978831176088363158),(159,127248814415261559352107033),(160,1153058409308037273),(161,8781713157805993418978),(163,1121523315238166681),(168,1612358492499599401),(170,193520355475487),(173,6715425583129361342518),(174,131406606549150),(176,196819494035503),(179,96723437352929376758595638),(181,1747456580682645508),(182,129206710657207),(184,1333094629511577608),(187,8633932013241554550938),(188,77077839584549566758142111),(191,1121523315238387913),(192,981884780566716470),(194,8671010159970422833324),(195,229254349103172),(198,102266796236854),(200,7822369847941442863256),(202,77380661353286779440382120),(207,8560329700476706226377),(208,170431214968879),(209,139650460467254),(210,1148549312391405783),(211,32705069070835729072779641385776788362992352804868),(212,8117553799512148451514),(214,129758010237125),(215,93701123002053386583736446),(216,1153051261610393804),(217,128657491222618),(219,93700237504241868183363625),(220,828761849185239188),(221,1153061708111732923),(224,129758144454749),(225,4058747597217511841828),(226,8560212598637439729800),(227,1333126515751460900),(228,14832771278),(229,1153061708111732919),(230,1153041365602893980),(231,162730472669201),(232,170431751839791),(233,122609909481630),(235,65893098681462652041642069),(237,111063963566259),(239,9187537021625664159913),(242,76773504971112083230613572),(244,636376443794909289040498278553),(245,162730741145638),(248,136902687924377),(249,1062977619862683861),(250,11879694504),(254,1058463022904164532),(257,193520221216799),(260,3468379743009133297689),(263,1917114),(265,6936804533563641110676),(268,8560262140983932141704),(271,1032474637155720488923407974406),(272,139650460467263),(273,1029997245735376249102268497924),(274,119859250716762),(277,1535774205734584345),(292,69787045917105689040612194900787642372),(294,9445795935112345895092),(295,136903896236219),(298,1148544913472184495),(309,3468379745757778092054),(312,66196658576722972749758616),(313,102766738402525004879298618),(318,8560329705973257519272),(320,1153050162232770740),(323,215427258686277483925356986372),(324,9445786927913091154100),(329,1121514518205628585),(331,140203773485214),(332,139650191286326),(333,122106156644342787438133278),(339,4685743240939995267108),(340,851214418124865574),(343,77380661348782630325674167),(344,8456454161),(346,76774685589762096732553310),(348,175926021685277),(350,9445854481907568681050),(358,3481969),(359,1153058408100077721),(363,178126521466949),(366,9445881440272810156073),(368,11807060213846898098236),(371,179227241070663),(372,414381199336071193),(375,1333094629981364262),(376,409874298891960345),(378,140203236450487),(383,1121523314298626201),(384,9187518998433075110024),(386,11806753960271714664496),(387,75264192600716638376313001),(391,8671014676765800259753),(393,129757137559733),(394,118761685827734),(395,973127259744996222755227697156),(397,1153058408100339881),(401,113813077983403),(406,140754601893951),(407,193520355352645),(408,1121513418693976233),(411,1712331),(422,9408686257138100986029),(423,120411020501188),(426,3800452665381587591190),(430,8560262140983932133512),(441,14027440332),(450,391845606865575961),(453,46733271146525),(456,169878573359129),(471,71939646596776409353797790),(472,122609707712663),(478,14094348402495188885598),(509,1531273906789916740),(514,121510733455532),(532,1540287703517159503),(533,1540281106178498585),(535,10330996419976038088712),(537,15503868082),(549,169337474687012),(562,1148521271623344298),(563,881445951772410112898838429702),(617,1720444883556876335),(620,2555858464789129534723152861593606),(632,129207381754012),(651,1153058407294771353),(658,102765483884312005328994389),(670,1148544913539522743),(679,1751918947952803844),(680,59379332710420),(681,193132550029958606017521565700),(682,14499483139698522718212),(686,28253716516),(687,22885007428),(688,20669964333),(689,3547457),(690,169328347815977),(693,3252489),(694,14315015698961427202052),(695,193141617527008043445176549380),(696,14610163604140780027908),(697,569483248557709473859642834972),(699,3514711),(700,14351918195407746891782),(702,14610172612439680614406),(703,119861331796058),(704,3547417),(706,3416411),(707,3186967),(710,37387422310436),(713,4685887373722404691993),(715,3514649),(716,3186987),(719,3219787),(723,3449129),(724,3481897),(726,3547433),(727,3984920108869139955744),(730,6937317024745032777343607339614249),(733,2531625),(734,3449141),(737,3547445),(740,3449143),(743,3547447),(747,3800299527601094262825),(752,59377654865961),(756,3219781),(759,3187019),(760,129206710624437),(766,1053964920902049951),(768,71939794188730202729169068),(774,1121523314298650777),(776,1121523315104096440),(790,495455339551318057),(805,6936804533563573993620),(808,130857454854342),(811,423386197419933718),(813,15772328114),(821,2089303612203088261587729672962052),(835,210470662604424519479910858758),(850,22971103372340579086237702),(852,140202699579566),(860,21475328017),(957,14462598659850004201478),(962,15906726044),(963,140204444598462),(964,140204444598494),(965,112712626946228),(966,3383607),(971,130307900022971),(974,1531274456545533971),(975,129208120131762),(979,14832804012),(980,193520355475481),(981,28413151353713248679927833),(982,1396172513494884393),(983,1396163717401862169),(984,3481957),(986,3481959),(987,2941239),(988,255041945107304749733985255428),(991,17181548747),(994,495452587551006761),(1002,9187518998432269516950),(1003,1004406083547447455),(1004,968391031363518614),(1005,8523413693780588830886),(1009,3383679),(1010,2924853),(1012,1121523865061073065),(1013,3416405),(1016,2924885),(1017,1531274456545533977),(1018,188026622558295),(1019,3514709),(1020,229251731496980),(1025,104466155479194),(1028,1076469725167837367),(1029,1121515067961417897),(1030,2629929),(1033,8117540287063797637321),(1034,2548009),(1035,163281637924902),(1036,3416421),(1037,3416373),(1038,1153058407294869673),(1039,1153058408301519029),(1046,6973698021711395790996),(1047,1148521271623344282),(1048,8781695141208057634985),(1049,196821105041446),(1054,1121523865061089461),(1055,194069977014292),(1057,71939794188723605458084010),(1058,1153058408301502617),(1059,170435509993527),(1060,3383639),(1062,3449175),(1066,227062506569815),(1070,70126220762173494508462216),(1071,1603328201755893801),(1074,1387155418501259289),(1075,8523251547150365376681),(1078,8781690634857973596329),(1081,188025011888150),(1082,153933305790472),(1085,175925551824927),(1086,170430141227039),(1088,175924880646176),(1092,1585317102452645968),(1093,3449189),(1094,486439342995439636),(1097,195720318197837),(1099,1121524414951006298),(1101,1071986469458731210),(1102,999917878962176201),(1103,1121499673590669476),(1104,1153058409375244457),(1106,119858848063540),(1110,999917329072120009),(1111,1121515067961442473),(1114,202317522370601),(1115,104466155479210),(1118,9445854480257496055977),(1122,1148544913472209071),(1123,1540282755446136857),(1124,414377898989232148),(1126,1612349146650828835),(1130,423388948212391961),(1133,423388948346626073),(1136,3449191),(1139,1612349146650828841),(1140,1071984270166999111),(1141,1387155418031357977),(1142,1044962122310475847),(1143,1121523864994128056),(1145,3984960624771434192937),(1149,130857723322570),(1150,1153058408234393753),(1151,195720317935657),(1152,15385557452105359728676),(1153,140754602672239),(1154,140753260740789),(1155,111232982473814757773639728),(1159,169328750534697),(1161,1950085029682249736),(1162,140204444549336),(1164,8670825501939333480623),(1168,3514721),(1169,202317387923497),(1171,495452590168531014),(1175,1121518367436087494),(1176,210563859349552),(1182,3449113),(1185,124258908332215),(1186,3449173),(1188,140753260478620),(1190,75264155603631956639121576),(1191,8154316667875466035357),(1192,1071985919434211494),(1196,24696963149),(1198,973113960970563035043134046212),(1200,1148547113099706558),(1204,139652608213087),(1205,14631256191),(1207,22817710157),(1210,17047437371),(1211,1153058409375260825),(1213,23623090193),(1214,1153058409308422345),(1215,1153058407294886041),(1216,1153058408100192409),(1221,175925887311897),(1226,139650057699387),(1227,15385557452105359728681),(1228,13691756725),(1229,1153058409375523029),(1230,414377898519330841),(1233,169330495365149),(1237,1153058409308299417),(1238,1153058409308414153),(1242,1873523836016967716),(1243,6896781920933711296620748312018948),(1246,60480320610345),(1249,235851553144864),(1251,98966449619093),(1253,8228238769203099287711),(1256,1531274456545533981),(1258,990912328639266975),(1261,999917878962102451),(1263,9187550532427432255689),(1264,24482445145825900224364548),(1265,120411020501140),(1266,990910129817329860),(1267,7951576107970825062336224156581894),(1269,2892097),(1270,9777116656828877504516),(1271,175926021586969),(1272,22951944199),(1274,24696963089),(1279,1148544913002586302),(1280,136901614280841),(1281,1396185707164540963),(1283,117579473290159396143366150),(1287,8117553796212875288733),(1288,1531273906789720089),(1289,8707854111820140208284),(1291,13691756731),(1293,7859159753297432559769),(1295,23891189805),(1297,1724175665335251888982071854546948),(1298,1153061708111863998),(1299,7969822187946138304648),(1301,162730472685604),(1303,1153058408234295449),(1305,1004406083547381919),(1306,1387249430033768484),(1307,170432825581606),(1308,1062978720179380399),(1309,1657495094422855727),(1312,1540281106178695193),(1315,8707921675162345603239),(1317,169328347815956),(1321,175925887361063),(1323,1261054628464893974),(1324,8486331036855090610326),(1326,12819243180),(1328,129758144463067),(1329,188022595969046),(1334,140754602934335),(1335,188022595969094),(1336,117658147291287),(1337,10330568524683647590420),(1338,169328347734036),(1344,69824827285529),(1346,1148547113099509926),(1347,5030567484123171598338974484332696),(1348,995399983804268701),(1349,175926021529625),(1350,129206911951029),(1355,8560262143732711194760),(1356,193520355418141),(1358,51682751193117),(1361,122607761555607),(1363,1044962122311213222),(1365,1121513418693992617),(1367,136901614297225),(1369,279256165802967076),(1370,1153058407294886057),(1372,8117540287063797440665),(1373,9445854488502490955929),(1375,24025817095),(1376,11476992165),(1379,129207516233947),(1380,1396185709312139289),(1382,1121523865061089433),(1384,122060220711062),(1388,8781690628810659405990),(1389,954855491053486229),(1395,9408879927317589729454),(1396,1040442027123564713),(1398,140201558532279),(1400,96722551931734030624923689),(1405,1153061708111864023),(1406,21475344401),(1407,129757137699003),(1410,139654621479007),(1428,6936791021115222990996),(1429,837768498012176421),(1432,17047683258),(1447,76774611775747709710614620),(1448,1144016572014461054),(1450,8707921672961711890605),(1451,139654017630367),(1465,8117540287063797244057),(1467,8633913994994082758714),(1473,108205576281092440699232308),(1475,69825901027369),(1476,8117553799512148492474),(1481,4787230566592684710803515138089147),(1491,139653681725498),(1493,129757137698997),(1499,71032509316528143911428249),(1500,170432825581590),(1503,1062978719844016332),(1504,881445952104505549421138804742),(1505,1153051812507123899),(1511,77077655112609079869554862),(1516,102766516906484831129141302),(1521,8191322758109136863390),(1524,13577641400147280494650),(1529,279256165802967081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c4f1807909e1 0x25220cbc3cf0042 0x14ba0cec5330822 0x67413c87970f4e) (w 0x7560fd865a8357 0x7662b285bb03d5 0x8e01180c3017d 0x2fe03c8409072d)) (q (w 0x30e02784dd075d 0x30a0f1c4dd0431 0xc940c240c3861e 0xe9c04686de830b) (w 0x74c04741e78e36 0x552047c04d0092 0x136c44d415587ea 0x4060fd810083db))) (q (q (w 0x1da085c3790215 0xde405f407783ee 0x8661bf8be2817f 0xaba123c37904e1) (w 0x28c1c442518006 0x95e1e081d28147 0x2e42bc816b1245 0x3660f7887b01b2)) (q (w 0x262102c06d0409 0x46a04cc235078e 0x25ac39c411b884e 0xbcc41e809e84b3) (w 0xf14405801f0906 0x9c628d873884d3 0x1064083c1070e71 0x183c2014275884a)))) (q (q (q (w 0x115c10742ab8af2 0x145c16e86f2855b 0x9642a5897f0e32 0xd3a157c733005e) (w 0x6a61e784070352 0x113a15fc3cf0a29 0x177430b82bb065a 0x12dc0a68a22858b)) (q (w 0x1ac35284671456 0x25bc1c4838700e2 0xb1444589450b4e 0x1bcc36e812503de) (w 0x1acc348881d1576 0x1cac1fa854b0cea 0x1cb401787310e66 0xb1416a856e80d7))) (q (q (w 0x25142a8841d04ea 0x34c039812511aa 0x12a43c286dd04e6 0x1acc348824d055e) (w 0x1cc41fa854b0cea 0x1ac383872d005e 0x270c326406b8e56 0x1cbc5f48125082e)) (q (w 0xf441e284890dba 0x1c62038c5130a22 0x1bcc5bb862d0466 0x93639a84c10956) (w 0x1c4126881d0511 0x1ac39a84ab0982 0x1cc4399854b07ea 0x964395872d005e))))) (q (q (q (q (w 0xf2c077406b805e 0x9c4398806b0e56 0x674016890480e3 0x9340538243005b) (w 0xe9a077c3cb0a26 0x21340ba82070156 0xc142ee85a70b7a 0x1cbc20b819d04ca)) (q (w 0x207c0e587071656 0x1cc4289824d01de 0x7bc39980710006 0x1bcc053806b0796) (w 0x1c2055c0710a96 0x206c22540ef8a96 0x2cac08285a5033a 0x2604422824d0e0e))) (q (q (w 0x2ac36e80ef0a26 0x1cac399806b0796 0x2ac18d872a8157 0x1ae038854b00d6) (w 0x32a038cae903bd 0x572055c48306fa 0x2b1c19386511396 0x2ac241838105da)) (q (w 0x32e035802108ae 0x118400c89130c55 0x1cc4065872a81df 0x1cba082c3f307ea) (w 0x21f40a480850faa 0x17742e48a371772 0xaaa0e5c06b10f6 0x172451b851b029e)))) (q (q (q (w 0x65c4b541df8bba 0x77c15b820784ca 0x1bcc0f786b30d22 0x1ac082872d019a) (w 0x133c49880dc83bf 0x7bc0e581df06da 0x8e437987190442 0x1cb43088537019a)) (q (w 0x16a0e5c06b020a 0x114c0908a8b04da 0x193432789210ac6 0x67a02dc1ef024a) (w 0x48603583cb0906 0x1cd422b88e90745 0x185c25f84c3109a 0x4841b5845309f6))) (q (q (w 0x1c64119870700b6 0xc0439784211502 0x1a440b481ef003e 0x1ac24186110cea) (w 0x14202dc6dd024a 0x16c3798aab00fe 0x1cb439581cb0dba 0xf2c4be4051820a)) (q (w 0x1ac2a5872b00b7 0x82090c1050e5a 0x34c1fc873101ca 0x70401040e587e6) (w 0x39402883f70e62 0x95a0cfc1210e72 0x2b1c1938b8913aa 0x840cf84bb030a)))))) (q (q (q (q (q (w 0x1441fb873106f2 0x1ac090873901ca 0x146082872d07e6 0x1ac1bd81f70865) (w 0x416308872a81cb 0xba4083412180d6 0xc0439541079502 0x14403581070e5e)) (q (w 0x280407287190dba 0xbfc01141218242 0x39409080cd030b 0x81c15340e580d6) (w 0x7bc07287071656 0x1c6403580cd0de6 0x1cac02d854b0e72 0x8e408240cd80d6))) (q (q (w 0x1caa066c06b019a 0x152c13841058796 0x16e035872b00b6 0x840828327048d) (w 0x334072805b0e62 0x253442a85a280b7 0x149c00c8bbf02ea 0x15c4065856b0816)) (q (w 0x2a413682d305aa 0x7fc3598b2b054e 0x8422b86f303de 0x1ce4210851b0e62) (w 0x16c39680510a96 0x1cac03586750e5e 0x152c39c8421153a 0x29c28a850f0482)))) (q (q (q (w 0x32e02d872d0e5e 0x32e06583d10e55 0x1cac0bf837d12d5 0xf24287854b0e72) (w 0x1caa065c0cb00d6 0x1ac065870705fe 0x2041e2872a8197 0x1454288854b0e72)) (q (w 0x1f6a040c0cb042a 0x27c00f817b055a 0x1ac39583c505e6 0x20604080cb042a) (w 0x14404081070e5d 0x1caa040c0cb0dba 0x20603580810906 0xbcc4ef801f03c5))) (q (q (w 0x32e2418147078a 0x8cc4a283070a49 0x113c383861703ee 0x1cb4028812511aa) (w 0x120c040871900b6 0x1832066c06b0e56 0x25a406640e58472 0x145428883c50a96)) (q (w 0x1cac07286dd0906 0xf6403580810e32 0x2cac1158272819b 0xf6411982370e0e) (w 0x1c6439580e50dba 0x16c396806b0102 0x152c22b8ba6820b 0x120c0828511019a))))) (q (q (q (q (w 0x1c1a066c06b0e56 0x2ac0fb872f0b26 0x1ce422b83810f3e 0x33439880030042) (w 0x1b7402d872d00a2 0x20438c872b01ca 0xc5c4f3405180d6 0x18202dc4cb09e6)) (q (w 0x186226844f0666 0x28a035c10d01a1 0xdec4a1408180e6 0x147402840cd88ae) (w 0x1b94039874a81a3 0x6e456d8190820b 0xa8c35441078a0a 0xca090c5430a8a))) (q (q (w 0x121c42e403383ee 0x6461af84a682ff 0x26e0fd809b14b1 0x1c920cfc2671565) (w 0x24068415b82b6 0x7061b187888373 0x1e1a0e5c239057d 0x95208bc789022e)) (q (w 0x136026804903a6 0x3b411b8ae910cd 0x22c043855281db 0x22e4ba8050810f) (w 0x41e11981f7020d 0x26d20cfc221033d 0x77e0a9813b132e 0xd3c3c282c11725)))) (q (q (q (w 0x101c1bc80bf032e 0x284a05fc457079e 0xe5c1ca80790f0a 0x115c083407986f6) (w 0x240898050832f 0x44e01085f106f6 0x42c03d882d1435 0x22a085c23f005e)) (q (w 0x382045c10b0012 0x240d782210b92 0x1c0c089808b0dda 0x58406c408b8e8e) (w 0x7ac23888e706a6 0xb342d487b50bba 0x8840a985cb0b92 0x7dc0fc8729035e))) (q (q (w 0x1a14350876b0116 0x2c2045c7030da6 0x2c6045874705fe 0x8cc30881970041) (w 0x1d1c04582ff0162 0x2c417f82688163 0x2d3a045c7470116 0x262a058c96901ae)) (q (w 0x144133813f0bba 0x1c5c37680b1049e 0x16942bc80ba8163 0x23241708045051a) (w 0x7bc36986850d42 0x205c51540e18e06 0x9b415980b9029e 0x22241b7836d01c2))))))) (q (q (q (q (q (q (w 0x177430b887b089e 0x7bc09d86850d42 0x288a05cca9d0e06 0xe1c51585650296) (w 0x25142d385bd0f3a 0x25a406b8a9d0172 0x1ca45a8824f0eca 0x1d7405880a701ca)) (q (w 0x1d1c36986850d42 0x22c38b87030276 0x32c13e40b18ea6 0x1d1c24180b105e6) (w 0xdec058c02108ae 0x32e10e8aa68173 0x141406582ed04f9 0x115c05886110172))) (q (q (w 0x2c63a384830042 0x2064490805b11fd 0x5bc0ec85a50b56 0x7940a987c505aa) (w 0x1b4c34286a10e52 0x1c0c0f787170276 0x298c101809480b7 0x1fac42489210f3a)) (q (w 0x5d42d285a30b56 0x15542c385690032 0x7bc09d84b702d6 0x1fdc3ce81088173) (w 0x87c314826d0b4a 0xb5405c88ff0bc2 0x1d744b480a9153a 0x16c10a82390136)))) (q (q (q (w 0x1a845a8808905e2 0x1c5c09d86d30d0a 0x1d4c3b587030116 0x2c401780d70eca) (w 0x226045899480b7 0x754394837b03bd 0x840f7808900a2 0x1dac381808b0e2e)) (q (w 0x1d1c02d83cb0162 0x15c42b580b680b7 0x22e5e1852e8113 0x1132058c41d02a9) (w 0x22ba05bc36d0832 0x1a0c2a940b98796 0x37c02d40cb8d3e 0x35e16d839880b7))) (q (q (w 0x1ada06fc51d00b5 0x1aba070c6cf0906 0x10c0b94109913e 0x12fc0a1404393ea) (w 0x191c27e89f50952 0x15c02c811f0b4e 0x42e070845702d2 0xa2c22889eb15f9)) (q (w 0xfcc2a5805b0836 0x15402c85350a62 0x422089c0090d66 0x73c15d8131050a) (w 0x191c32785a70ac6 0x16408984a909fa 0x24359805700aa 0x169c16680428213))))) (q (q (q (q (w 0x15c02985dd0bbe 0xac2021c0e108ae 0x1ae414582650212 0x2435980430576) (w 0x1b3c02b80550216 0xe52021c6cf0042 0x147435940e185b6 0x169c0b4811f0012)) (q (w 0x15cc26489f50c8e 0xfc01280290086 0x42601d803d004e 0x15402c83f508a9) (w 0xf2c40f811e8217 0x239c357810b0d76 0x19342d388e11242 0x15cc0b489f50c8e))) (q (q (w 0xfc01280290086 0xac401d803d004e 0x9608486d30a96 0x674355826517e5) (w 0x842a58057005a 0x9425f87870506 0x1802013c1090da6 0xdc3df84a30496)) (q (w 0x16bc25485310362 0x105401386bb07ea 0x12fc01087870f12 0x15c02a8059004a) (w 0x1b4c2a580030562 0xfd404040258212 0x9e02980550d76 0x1ada014c00912d5)))) (q (q (q (w 0x1ada012c6cf004a 0x1b1c22b8831090e 0x1a9c26184c90d96 0xb344fa84bf004a) (w 0x108415840378c32 0x148c359403b882e 0x1afc01d8208807b 0x8dc01386af1336)) (q (w 0x228428886a30d56 0x1b4c158854b0282 0x1b3c242805500b2 0x1aea01fc0250d4e) (w 0x2b2435f807f0182 0xaec2ee893d0b92 0x1aac35186af0522 0x15411e8241046e))) (q (q (w 0x1a9c367805700a6 0x1ada021c03f004a 0x9435386cf0526 0xa4405686ae80a7) (w 0xe8c57e808505c6 0x187c426856310e6 0x1afc01d84530c2e 0xfc02a805900a6)) (q (w 0x1a9c3678043090a 0x9c361403f804a 0x1aac351807f005e 0x1a9c029823d0482) (w 0x9e01f86cf004a 0x1641fa883f1111 0x1b0c01386bb0d7e 0x10e367803f005e)))))) (q (q (q (q (q (w 0x1adc42687f50279 0x90401d88890c2e 0x7fc02180730d46 0x1afc01286a700b2) (w 0xbc36186bb004e 0xf2021c6cf007e 0x1b0c02186ab0012 0xf6367803f005e)) (q (w 0x1b4c2a5831b0d6d 0x1b3c01286a70a36 0xdc3574025807a 0xec1588a8112f6) (w 0x9e01386bf004a 0x1a8c1e780790351 0x1b0c0108407004e 0x96367803d004a))) (q (q (w 0x9400389ed0035 0x11e40e081168037 0x9e24284db08ae 0x8b41138235148d) (w 0x32418e8038806f 0x17bc0b5403b8332 0xf6c54c80db0632 0x1fac2c289210c8e)) (q (w 0x105c317863511c2 0x16141ed403d804a 0x167c1d383190c06 0x584237877b0f72) (w 0xcac49382e5007a 0x105c341869f0072 0x5f4184403d804a 0x8b411383d5150e)))) (q (q (q (w 0x1d1401e8727006e 0x14141bf82c90eb6 0x1e9c19f83430ea2 0xe422d849107e6) (w 0x1d8c29a87690f0a 0x3144b0800301f6 0x152c25f8199021a 0x1e1424f87d70a8e)) (q (w 0x96c01d845b0192 0x1d2a01bc2a504ba 0x13fc083403d83ae 0x10e0b8868a807f) (w 0x108400880150759 0x2428e869080a7 0x156346854b0d42 0x1a3c11b82930d25))) (q (q (w 0x173c0b88a370d16 0x15441986370b5a 0x4c007854b0d42 0x15634f81030d2e) (w 0x173c00980110435 0x207c1e2869280af 0x40c34b80570d1e 0x1a3455f863700aa)) (q (w 0x8dc04b40578d3e 0x16445e869280b3 0x1a7c02a81030d2e 0x10c55f86370b9e) (w 0x2afc31b85ad00ae 0x10a02ac013001e 0x146c3504043814a 0x2ac34940578a96))))) (q (q (q (q (w 0x15c34c802108ae 0x1a4a02bc0550d36 0x15434d8057135a 0x16643a868880af) (w 0x120c00780110396 0x163c02a869b0d26 0x1a241e8804280f3 0x4c007801114ae)) (q (w 0x168c34980550d36 0x10e03c86950b1e 0x10c34682ff00b1 0x1a6c349800f0022) (w 0x27c2007c58f00aa 0x1a3c10d85cd0aee 0x1a5c0098011001e 0x14c34b400f80ae))) (q (q (w 0x4e007884900ae 0xc34c84170759 0x4400a80130d42 0x3c42480570d2e) (w 0x1ec06b400f8d3e 0x1bf2008c503079a 0x30a009c14f02b2 0x8200ac48708ae)) (q (w 0x43c4f1404380c6 0x15b2029c4071756 0x942aa4055804a 0x166012857080af) (w 0x10600780250081 0x18e012800f0af1 0x1e600780250af9 0x20600780250ef5)))) (q (q (q (w 0x278204bc00f0a9d 0x9433540a5801e 0x940078a068157 0x9400781a6815b) (w 0x3c01286868183 0x316012895c8187 0x2f02064c025136d 0x15ba06dc025001e)) (q (w 0x1207dc00f004a 0xa1a002c00f004a 0x1ba081c025001e 0x9405d406f804a) (w 0x42600782488177 0x1a6012800f00d1 0x116012800f0089 0x42e00780251445))) (q (q (w 0x436012800f09b1 0x87a087c0250445 0x5aa089c00f004a 0x3c06c4117804a) (w 0x9403040d9804a 0x940434061801e 0x94044400f801e 0x9601280ca810f)) (q (w 0x152044c06300a9 0x146c02d40cb812e 0x4f613782b8823f 0x4fe46680ab08d9) (w 0x2c1420b80030ec5 0x6f451941418eb6 0x2754202819916aa 0xde4041832708b6)))))))) (q (q (q (q (q (q (q (w 0x20c01080c68107 0x31e16f89e48107 0x1e9a0a1c11d01f5 0x1e120a7c535037e) (w 0x84a0aac52716e6 0x10e445641598476 0x1e9c295815882d7 0x440f4415980f6)) (q (w 0x5c619883cb1576 0x12fc264878700b5 0x3d413f820c82e7 0x1bec1c8803482fb) (w 0x4f4052403584ce 0x1c84059813708aa 0xa4c08d8237024a 0x219208dc67d017a))) (q (q (w 0x1cc53987af0566 0x152c4b481d6826f 0x1d5409b8721156a 0x158c30a8a4b0236) (w 0x1fac3c685810b86 0x29c3f985f50bfe 0x46e39f807303fe 0x37a013c0270041)) (q (w 0x14439f881d0a96 0x46e08d870f0012 0x46c37281f10e7d 0x4de01680208237) (w 0x4f639f857f115d 0x65e5408721046e 0x4f20d3c11b0e96 0x69c09ec6e50482)))) (q (q (q (w 0x1fc2a5875500b6 0x1d2c15e811b0e96 0x152c02d411b8236 0xaf403f8755032e) (w 0x1e62b58078832f 0x18a09ec1970279 0x111c09584d3052a 0x198c034805506da)) (q (w 0xffc200806f143e 0xa438740698992 0x5a433e80690053 0x1cfc0f886e50236) (w 0x1a602d813d0e96 0x32402880090e1d 0x1fdc2cb85c30a3a 0x16c03486290c56))) (q (q (w 0x4f43a581690cfa 0x1a639f81f10dca 0x1d54387812d0e41 0x2f44508ab50193) (w 0x1b9403485370a96 0x4f43a5873f03e2 0xe8a034c8970ebe 0x1f8c424853911da)) (q (w 0x2f445080c88237 0x1d2c29b854b01da 0x1b940348485027a 0x2b62064c73f03e2) (w 0x4540bd844306ce 0xc541bf809f076a 0x1d541e2829305e6 0x1a424287211502))))) (q (q (q (q (w 0x16c39f81f10dca 0x1c40d9409f8192 0x1cfc064805b013e 0x41c387406980d2) (w 0x14643b0826b08ae 0x1b943aa838300d2 0x2a2a038c05b12d2 0x5241418a2b101a)) (q (w 0x1c3c11482270276 0x214068800903f6 0x16c03486fb00e2 0x46a04fc0e50dca) (w 0x14642ec876108ae 0x32603486fb1516 0x52451587f90b49 0x7ec0648283045a))) (q (q (w 0x41409d8051010a 0x8cc387899500e2 0x120c07286e5013e 0x25a41c180690df6) (w 0x422038c05b0eaa 0xa42648a9d000a 0x1d7c03486fb0cfa 0x25a43aa805b00e2)) (q (w 0x26c11240058e7e 0x16c03481470472 0x3fc13780a48053 0x262c545815109f6) (w 0x18bc32284b714ae 0x1fe409c85910bb6 0x1d7a038c1ef0992 0x1b940828071016a)))) (q (q (q (w 0x19f4387873f0052 0x1a400283830df6 0x1602d81b900b6 0x1e343ce8a030215) (w 0x21c2d285a30fd6 0x9bc13680a905aa 0x26740f7813b054e 0x25ac004870f0276)) (q (w 0x1439086fb0cfa 0x362014c05b00d2 0x158c32280dd1476 0x18ac40c87e30f1a) (w 0x14d425484610c42 0x7bc153826504da 0x2438780b30276 0x1c8437d867d12d6))) (q (q (w 0xa41f9807180d2 0x53a002c05b000a 0x66451c81f5028a 0x1c43d385270a56) (w 0x840d58069019a 0x1c82014c96b0012 0xa43af8b8703aa 0x143a5802112d6)) (q (w 0x1602d80690df6 0x70c559828302e5 0x123c4bb402983de 0x105401e407192fe) (w 0xa4390805f00e2 0x1bec0ff813b0f16 0x14bc1f9826500d2 0x6c43df81ed0ebe)))))) (q (q (q (q (q (w 0x17c2014c0050a96 0x1442eb8721007e 0xa438780091576 0x6c43df81ed0ebe) (w 0x1bec0f780050a96 0x241a014c26500d2 0xf62ae85dd0c8e 0x12e44cc870f0276)) (q (w 0x152c13280290952 0x1a437d81ef000a 0x4840ca875e8053 0x248c05284bf099a) (w 0x1774323887b116a 0x1c8413680d30cfa 0xf41338051105e 0x7bc29884a90276))) (q (q (w 0x73407580690df6 0x142a580290a66 0x217c4758086807f 0xfc44585a70b7a) (w 0x19f409d803d04da 0x1d2c03486fb03de 0x73406985310952 0xf6002854b0052)) (q (w 0x1d542e48afb036d 0x1b944f783850bba 0x144390823f050a 0x1c3c00480330c96) (w 0x73425d80f5007a 0x152c01485310a66 0x1a437d81ef000a 0xa144c087208053)))) (q (q (q (w 0x4ec01a8ab30dca 0x674387805104ca 0x152c014802d0356 0x1a437d81ef000a) (w 0x6d40c540058042 0x20c00a40298312 0x13c41938a0e8067 0x1201ac379080e)) (q (w 0x108420b805b0006 0x1d4065403d8eae 0x3a4035403f80da 0x124152817680d3) (w 0x1aa423a892e8093 0x1e204dc4e71336 0x16b42b185b510f6 0x1e631a86370aee))) (q (q (w 0x250a04fc3d11599 0xb541fd40a588ae 0x2d62a5811e8167 0x21a04cc37f0131) (w 0x16f442f85651346 0x4ec33f888b0b4e 0x29b2043c7110dfa 0x1e2c15b8121034a)) (q (w 0x12a429881b104ca 0xc4de8767116a 0x3260f787110a96 0x12fc481812115e1) (w 0x21c2ee86470192 0x23f451787110dfa 0x3263a6854b014e 0x4340e88815038d))))) (q (q (q (q (w 0x32e29b80210922 0x14c4009828d0551 0x22d425484b700c2 0x191c43d80b70196) (w 0x4ec04385dd0c2e 0x2aec39181ef0e22 0x152c28b897f0dfa 0x3241fa803d0e82)) (q (w 0xc3af867f0e9a 0x2c0ba4013814e 0x99c5f94007800e 0xf612787190442) (w 0xde4010815514c1 0x24540574061879e 0x101c0304087879e 0x1861e7850f010e))) (q (q (w 0x8fc38280030079 0xf612086f103de 0x21e382819f0e31 0x1182064c03d015d) (w 0x169440c881b146a 0x32e09d814d1456 0x20643fc8a1f007d 0x9bc071403f85aa)) (q (w 0x287c02c80d50246 0x1b42df85c10f62 0x159c2b58097040a 0x16942ed81750032) (w 0x4ec0f782d5007e 0x26ac39180cb0152 0xf40c080a70ce6 0x1c1409d80c90a96)))) (q (q (q (w 0x1c7412086f1047e 0xbc07b403d8e36 0xf4306871a807f 0xfe2a58729007e) (w 0xfc28983d10e35 0x7f40ad403d807a 0xf3c42282cf0e32 0xf401081ab007a)) (q (w 0xa640f98004807f 0x1c8c26481390952 0x1ca401e83cf0c1a 0xfc28486f10a96) (w 0x123c05f80f680db 0x21c394803d00da 0x7fc0f7854b0276 0x1b6378803f0042))) (q (q (w 0x1b4030c0610079 0x1b405c871a80db 0xfc0308509007a 0xdec0ac8ab880c3) (w 0xfe01e803f079e 0xfc0c281710045 0x1843824023807a 0x122438d40238046)) (q (w 0x25ac09382b4807b 0x228400483c50a96 0xbc01e80230fd2 0x2f4093403d8e36) (w 0xf438288d50836 0xbc39081810e36 0xf601186db0e3a 0x3c4f1806714e9))))))) (q (q (q (q (q (q (w 0x1ca414c84d3000a 0xc6c1e582e50a96 0x1f8c0f383a70746 0x185c30985bd109a) (w 0x1c8c3398125089e 0xf403f871f024e 0x3e38280230db6 0xf400783310e35)) (q (w 0xfe03f803c801f 0x20c2c787e30779 0xfac00b81d3085e 0xc9403389c706ba) (w 0x8412389e3069e 0xf2c093802306f2 0xfcc2a5872901ee 0x1c6c18d84890662))) (q (q (w 0x3e007803d007e 0x59c3d4824f0301 0xed42ee8617082a 0xf14179806f06fe) (w 0x5a401186db0ce6 0x1c6c0ff871d001e 0x9a438d401780fe 0x3c01180170e0a)) (q (w 0x9c39440178a6e 0x298200bc00f002e 0x9e20380350a52 0x60412781030e31) (w 0x8c36d867311aa 0x1c7400b871f024e 0x242a581a2802f 0x3c00b87050056)))) (q (q (q (w 0x3dc0198020802f 0xc6c2a587290346 0x3e007871b002e 0x184200bc0090319) (w 0x3c011871b0486 0x235200bc729002e 0x2412787050302 0x1c7401186db0346)) (q (w 0x8200bc017024e 0x3c00b854b032a 0x23bc1348242802f 0x8c0078483002e) (w 0x4ec11540178e36 0xbc0c0870517b2 0x5c378871d0db6 0x152c021800f0046))) (q (q (w 0xbc390851b0e52 0x12a40d6402b802e 0x1c1412181390a2a 0xf2c1a782df00a6) (w 0x1bc401180210e36 0x1c8c264802b001e 0x5e29b80af002e 0xf2c28981370485)) (q (w 0xac011854b0e36 0x3e00b8729001e 0x6aa00bc0410535 0x143b14023804e) (w 0x9e2fe815c800b 0x40412d80690459 0xae0fd81dd03c2 0x96c131827b00d5))))) (q (q (q (q (w 0xce1478080805f 0x13a01ac0910155 0x66c0cc803b0646 0xf61bd80e08077) (w 0x12201fc277041d 0x6643d340418222 0xb5a021c5351086 0x1ac1134049865e)) (q (w 0x8c41508077105e 0x1e9c01e405383f2 0x16e02d8770807b 0x942030c0510e6d) (w 0x47c00240698a96 0x93c0af804700d7 0x93c0354047846e 0x152c045806880db))) (q (q (w 0x1be1bf816c80d3 0x274023806900d9 0x1be0378020808f 0x1de12780b50009) (w 0xbc07e819b02c9 0x1fe023824f03f6 0xa7c03b80710141 0x722038c06f008e)) (q (w 0x284185808b0096 0x8e42868aaf0a12 0xb24161807100fe 0x12e0378047091e) (w 0x5943c2819b1511 0x1c60fd822d148e 0x1c4041c2a1023d 0x12c52c85090116)))) (q (q (q (w 0x93c00281fb0a0a 0x12025c45b008e 0x732038c24f0106 0x289408f4083929e) (w 0x1dc127800500e2 0x17a025c04b010f 0x71454b8b570a16 0x285c28283b10586)) (q (w 0xbc12e849d00fe 0x21c03781fb14e2 0x11c025809f003e 0x7ec116824f0056) (w 0xae14e802a805f 0x13c1ad82c30619 0xbc282829f1012 0x7ec04f801f08b6))) (q (q (w 0x21c01581650096 0x28200fc047049e 0x8e41e9891516ae 0x7c038822d01fa) (w 0x11c0fd802b02ca 0x93c03780870096 0x93c3c3806a803f 0x17a00fc01f00e2)) (q (w 0x7c010402b8a96 0x6ac04d8026803f 0x152c3c3802b00d2 0x9e03582a1003e) (w 0x10413c834d009d 0xac3d381ab06ce 0x7ec013854b0f0e 0x7e03582a1003e)))))) (q (q (q (q (q (w 0x7e00f80310041 0x6aa011c02300d5 0x128a011c0230a96 0x1da013c3470672) (w 0x8c036402b8046 0x94c0c880ce805f 0x93c03585450f12 0xc6015802308b6)) (q (w 0x47c020c4e1019d 0x3ac3cb849704be 0xc43c2802b0116 0xc6011824f000a) (w 0x1c4400987ab0dcd 0x43a009c74d0eae 0x1bdc37c80db1032 0x302023c8f30cde))) (q (q (w 0x24c03c85a912de 0x13342e588190fd6 0x18b43d6810f0cae 0x1c34377815303de) (w 0x11e023870b0ce2 0x1bdc37c8113021d 0x2441aa404b91e6 0x4025870d0dde)) (q (w 0x12a40078013008e 0x1e2420a828301a6 0x1b40ca80cf0692 0x14141bf8261092e) (w 0x3ac12780310106 0x1e1422d83f3003e 0x22c04e80090f2e 0x1632000c0230056)))) (q (q (q (w 0x241a005c00d0016 0x10a403180fb022e 0x180c32281a110fa 0x232402285c70bb6) (w 0x2c16e86f90716 0x2e002806b001e 0x152c00582dd0ded 0x151a005c00f00d6)) (q (w 0x25a43c4854b0082 0xae011824f082a 0x6c4132832b0015 0x2e035854b0a62) (w 0x70c317845d030d 0x1bbc0f78b830c5a 0x240c12580268063 0x14c40d88031097e))) (q (q (w 0x229402d854b0116 0x7c007800b0e16 0x8c12780010012 0x7b43df81b08017) (w 0x2c017854b0026 0x8c127801f001e 0x601580010012 0x274004c0b50115)) (q (w 0x8c12780050002 0x41f980088003 0x6011824f000a 0x408f854b0375) (w 0x84011824f000a 0x429180508003 0x14406f8003000a 0x48c0a140018002))))) (q (q (q (q (w 0xbac55187d88013 0xc002400b93b6 0x4e0b0813e801f 0x7e354853f1231) (w 0x1baa010c0010ed1 0x438a40238002 0xae0008750804f 0xf5a017c0010eb5)) (q (w 0x43a240318002 0x11e00087268083 0x1532025c0010ed9 0x434140518002) (w 0x1a6000870080bf 0x92035c0011661 0x40a040258002 0x1b628c804a8003))) (q (q (w 0x5fc0148a5d10cd 0x74243815f15d2 0xc28f80048053 0x1c620780c680df) (w 0x14a006c00d0215 0x24c01a40038006 0x2e008800a806b 0x2ea008c0451191)) (q (w 0x102c0024007800e 0x14e2038004808b 0x1203bc40d0009 0xf64194400587de) (w 0x1fe1ec841280f3 0x3ea005c3bf0015 0x12ec021408387f2 0xefc0678a17007a)))) (q (q (q (w 0x20a01ec16b00e2 0x5e4027408387ee 0x14f44ff8549118a 0xbec0328ad0809f) (w 0x19657684e50a7a 0x12a043c37f0be1 0x474044406f80de 0x146402d40898246)) (q (w 0x26e1e68812812f 0x2b0204ec06d00b5 0x39c1068211045e 0x27e13b88b71006) (w 0x25e025806f012d 0x12a027c065009d 0x147c02940658a3e 0x29e29180608143))) (q (q (w 0x9604980910049 0x14d2029c51b00a5 0xe43d3839701e6 0xa340194039897a) (w 0x2a602885328067 0x33c3548ae7179d 0xc2055c16b069a 0x3c41cd805d05b6)) (q (w 0x1f407c837b08b6 0xdc27884bb0252 0xc613b81f90626 0x14401880a7001d) (w 0x196a018c097005a 0xba401780410016 0x11c011803107e6 0x25c0168051001e))))))))) (q (q (q (q (q (q (w 0x1041e680d68017 0x2e005807b06f6 0x28401f806f0151 0x2e0058a8d0096) (w 0x128a002c2c10009 0xb61b9833709c2 0x6ac04d815515fd 0x3a4002839a8063)) (q (w 0x8d4014400581e6 0x16c0d5806c8053 0x2c140403f80a2 0x1e1428d80048097) (w 0x16c025819d0a5e 0x16c029803f00a2 0x116c18e849e800b 0x161bd8004807f))) (q (q (w 0x115c542886d02c5 0x12e02680a509b6 0x5e04180170575 0x222025c2ed0095) (w 0x113c22680b706de 0x12e025806e80a7 0x182c02a85cf0159 0x231c04683f707f2)) (q (w 0xe4c513405d91b6 0x53c188830b0306 0x4c400e8199005a 0x1e9c208840f0a56) (w 0x265c018890100d2 0x17401183cd02aa 0x17c00782e305ca 0x9c40c8a1f0356)))) (q (q (q (w 0xfe402b401d8016 0x21f4029808107ee 0x133426585cf0c2e 0x29bc493860b109a) (w 0x287c007805f003a 0x7600580271032 0x400e81d5008d 0xbc025806f0042)) (q (w 0x10a00ec0050082 0xf340aa80490232 0x8c09a85e9097e 0xd414180330026) (w 0x21f40d08a410122 0x6ac02f8383021e 0xe9c31786150b8e 0x4e30183a30852))) (q (q (w 0x4942158017089d 0x8d42378023099a 0x8b4113814902ca 0x11c0fd82a1011e) (w 0xe9c21480850026 0x176c30186150c5e 0x12c010806f003a 0x2c013800f0a6e)) (q (w 0xbc02f8041048a 0x13a005c001000a 0xbac0ed401383f6 0xe403c80ab05b6) (w 0x285c0b583bf001e 0x14ec44e401780e2 0xefc00b81ab007a 0x5843db81a0802f))))) (q (q (q (q (w 0x2c00b8040803b 0x3c053837b000a 0x45c27c4005800a 0x744086400b81f6) (w 0x18c1468094802f 0x45c449402d8b0e 0xc6040806300ae 0x2742019c2f312a1)) (q (w 0x285c4a4403587fa 0x1440458077008a 0x16c28d806b013a 0xa84001809e8073) (w 0x7dc01c800504ee 0x540b18a848007 0x4c44464015809a 0x7e4594820b00ce))) (q (q (w 0x1401583f504ee 0xf611d8039001e 0xa5c0be803f00fd 0xf401b8bb70952) (w 0x3c002827703f2 0x25c053823b0072 0x11c00088db0046 0x3c002802b07ea)) (q (w 0x5201ec02f0072 0x9dc0fc803705da 0x3c05380390082 0x3ba00ac039012e) (w 0x9403181330ace 0x18b426586570126 0xfd40a981ef11b6 0x96010801d005e)))) (q (q (q (w 0x169c1c3845d1455 0x12dc0298617128a 0xfd402f801d004a 0x1a400a802102a6) (w 0xac0238001007a 0x5601c800f000a 0x3c00a8003014d 0x86402040038072)) (q (w 0xc14b8121003e 0x25c0fc8277006e 0xe400780a70072 0x54043806e802b) (w 0x1a2001c0030072 0x5240a5847b090e 0x115c250818f025e 0x1184254809709b6))) (q (q (w 0x20640238561001a 0xe9200ac0c31036 0x2c405b809505ce 0x168c2d588491242) (w 0x64017800102ea 0x15a42c485ed0026 0x243c0f780c500c2 0x5410a802900d2)) (q (w 0xe1c01180410186 0xd40598a110f3a 0xfd402f87eb1036 0x85a009c469001e) (w 0x5c0a4800b005a 0xb8c04b8491150a 0x298c1d1836f0122 0xbc00088c71112)))))) (q (q (q (q (w 0x2c4234805f0a6e 0x3c01583f5016e 0xa344234015808e 0x2c02080630066) (w 0x124426d801712b2 0x17c007853700ca 0x2dc058801508d2 0x11c007802b07ea)) (q (w 0x1d413788c88017 0xac1fa800b002b 0x9b402b400b801e 0x640318a530ad2) (w 0x4ec0ba800702de 0xdbc004802900d2 0x222422780410046 0x17c017800111aa))) (q (q (w 0x2a741fa80b70162 0x191400582f50002 0x171c2ed86030c2a 0x3c01580130b4a) (w 0xe40028003004e 0x55c0c9812e800f 0x45c00680c30b32 0x287c3ce838704ce)) (q (w 0x1fac28f80110226 0x5400e805f1032 0x1f942b040098056 0x1fc4059400b943e) (w 0x18c00580550062 0x2430a80b1016e 0x17c023801d002a 0x26010802b07ea)))) (q (q (q (w 0xdc01d829711f5 0x1840fd882f08ca 0x25c100826504ce 0xe1c08980c30952) (w 0x1fac40d80350f3a 0x1c004802b07ea 0x140078003004e 0xbbc034400d8072)) (q (w 0x8b407d82350292 0xdbc0fd82a1044e 0x22240308023010a 0x148c46a8a9d14c6) (w 0x2c402f802f0002 0x600783f5016e 0x28c440813b0035 0xfd4092807305e2))) (q (q (w 0xb542af80b28023 0x4ec0ba4013896a 0x10400c809900d2 0x4402c80230ad6) (w 0x4c02f80fb0016 0x3c1fa80b70162 0x180c30a8001002a 0xfd400685a50bb6)) (q (w 0x9c00380090056 0x1401c800f0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  intro h28 h32 h36 h44 h48 h50 h52 h56 h58 h59 h61 h64 h81 h97 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108575 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u48 Z2342 48),Z3716⟩,⟨(R (R Z469 u66 66) u73 73),(R Z1528 u96 96),(R Z2646 u123 123),Z3929⟩,⟨(R u7 Z704 7),Z1835,(R u121 Z2943 121),(R Z4045 u60 60)⟩,⟨Z993,(R u121 (R u97 Z2107 97) 121),Z3388,Z993⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1362,(R u48 Z2388 48),Z3775⟩,⟨(R (R Z522 u67 67) u73 73),Z1573,(R Z2748 u125 125),Z3977⟩,⟨(R u48 Z752 48),(R u97 Z1889 97),(R u61 (R u57 Z3123 57) 61),Z4068⟩,⟨Z1057,Z2188,Z3491,Z1057⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1421,(R Z2431 u112 112),Z3825⟩,⟨Z578,(R u97 (R u65 Z1673 65) 97),(R u56 Z2807 56),Z3996⟩,⟨Z882,(R u70 Z1947 70),Z3257,(R Z4107 u36 36)⟩,⟨Z1110,Z2252,Z3569,Z1110⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1479 u125 125),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3881⟩,⟨(R u6 Z653 6),(R (R Z1745 u66 66) u114 114),Z2846,Z4021⟩,⟨Z942,(R u71 Z2000 71),Z3337,Z4135⟩,⟨(R u71 Z1155 71),Z2306,Z3618,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1312,Z2362,Z3722⟩,⟨Z480,(R u32 Z1537 32),Z2693,Z3943⟩,⟨(R u71 Z720 71),Z1846,Z3096,(R Z4051 u36 36)⟩,⟨Z1001,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3424,Z1001⟩⟩,⟨⟨(R u6 Z257 6),(R Z1372 u123 123),Z2393,Z3782⟩,⟨Z528,Z1579,Z2753,Z3982⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1902 u69 69),(R u126 Z3199 126),Z4076⟩,⟨(R u6 Z1074 6),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3512,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z311 71),Z1455,(R u48 Z2444 48),Z3829⟩,⟨Z609,(R u97 (R u65 Z1681 65) 97),(R u56 Z2811 56),Z4004⟩,⟨Z898,Z1958,(R (R Z3263 u123 123) u125 125),Z4113⟩,⟨(R u7 Z1122 7),Z2259,Z3575,(R u7 Z1122 7)⟩⟩,⟨⟨Z424,(R u32 Z1483 32),Z2594,Z3886⟩,⟨(R u70 Z667 70),(R u97 Z1773 97),(R Z2853 u120 120),Z4027⟩,⟨Z951,Z2005,Z3352,(R Z4155 u60 60)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R Z2323 u125 125),Z3633,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1320 u122 122),(R u126 Z2374 126),Z3756⟩,⟨Z490,(R u32 Z1541 32),Z2700,Z3951⟩,⟨(R u71 Z727 71),Z1850,(R (R Z3100 u122 122) u123 123),Z4057⟩,⟨(R Z1025 u5 5),Z2156,Z3433,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z273 70),Z1404,Z2420,Z3787⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1589 32),(R u50 Z2759 50),Z3986⟩,⟨Z845,(R u6 Z1920 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4081⟩,⟨(R u70 Z1091 70),Z2209,Z3519,(R u70 Z1091 70)⟩⟩,⟨⟨Z315,Z1462,(R (R u48 Z2459 48) u64 64),Z3854⟩,⟨(R (R Z628 u69 69) u73 73),(R u97 Z1687 97),(R u56 Z2815 56),(R Z4010 u60 60)⟩,⟨Z905,(R u7 Z1976 7),Z3318,(R Z4120 u60 60)⟩,⟨(R u7 Z1130 7),Z2269,Z3599,(R u7 Z1130 7)⟩⟩,⟨⟨Z434,(R Z1506 u62 62),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3907⟩,⟨(R u70 Z674 70),Z1778,(R Z2857 u120 120),Z4033⟩,⟨(R (R Z975 u28 28) u52 52),Z2038,Z3375,(R Z4166 u60 60)⟩,⟨Z1190,(R Z2328 u125 125),Z3663,Z1190⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z1345 u25 25) u28 28) u59 59),(R u48 Z2384 48),Z3761⟩,⟨Z507,Z1553,Z2733,Z3961⟩,⟨Z739,(R (R Z1875 u5 5) u33 33),(R u61 (R u57 Z3116 57) 61),Z4063⟩,⟨Z1039,(R Z2167 u122 122),Z3439,Z1039⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1411,Z2425,Z3803⟩,⟨Z569,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u126 Z2787 126),(R Z3992 u36 36)⟩,⟨(R u50 Z858 50),(R u70 Z1940 70),(R (R Z3236 u59 59) u64 64),Z4089⟩,⟨(R u70 Z1100 70),(R Z2220 u123 123),Z3563,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1471,(R u121 (R u97 Z2528 97) 121),Z3868⟩,⟨(R u6 Z647 6),(R u97 Z1720 97),Z2832,Z4016⟩,⟨Z916,(R u71 Z1993 71),Z3328,Z4127⟩,⟨(R u71 Z1148 71),Z2276,Z3614,(R u71 Z1148 71)⟩⟩,⟨⟨Z460,(R u126 Z1516 126),(R Z2641 u123 123),Z3917⟩,⟨Z682,(R u97 Z1786 97),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4038⟩,⟨Z981,(R u121 Z2096 121),Z3382,Z981⟩,⟨(R u121 Z1249 121),(R u48 Z2333 48),Z3710,(R u121 Z1249 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1292 u25 25) u28 28) u58 58),(R Z2354 u62 62),Z3718⟩,⟨(R (R Z472 u66 66) u73 73),Z1534,Z2681,(R Z3933 u60 60)⟩,⟨(R u7 Z706 7),Z1837,(R u121 Z2944 121),Z4047⟩,⟨Z995,Z2117,Z3390,Z995⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1365,(R u48 Z2389 48),Z3776⟩,⟨(R Z525 u67 67),Z1575,(R Z2750 u125 125),Z3979⟩,⟨(R u48 (R u32 Z755 32) 48),(R u97 Z1890 97),(R u61 (R u57 Z3124 57) 61),Z4071⟩,⟨(R u6 Z1069 6),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3508,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1422 u96 96),(R Z2432 u112 112),Z3826⟩,⟨Z579,(R u97 (R u65 Z1675 65) 97),(R u56 Z2808 56),Z3997⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u70 Z1949 70),(R (R Z3258 u123 123) u125 125),(R Z4108 u36 36)⟩,⟨(R u7 Z1116 7),Z2253,Z3570,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1480 u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3883⟩,⟨Z656,Z1746,Z2847,Z4022⟩,⟨(R (R Z945 u67 67) u81 81),(R u71 Z2002 71),Z3339,(R Z4137 u60 60)⟩,⟨(R u71 Z1156 71),Z2309,Z3619,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1317 u122 122),(R u126 Z2363 126),Z3724⟩,⟨Z481,(R u32 Z1538 32),(R (R Z2694 u114 114) u120 120),Z3945⟩,⟨(R u71 Z721 71),Z1847,Z3097,Z4052⟩,⟨Z1002,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3425,Z1002⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1373 u123 123),Z2395,Z3783⟩,⟨Z529,(R Z1581 u96 96),(R u56 (R u50 Z2754 50) 56),Z3983⟩,⟨(R u1 Z795 1),Z1905,(R u126 Z3200 126),(R Z4078 u36 36)⟩,⟨Z1079,(R (R Z2195 u44 44) u59 59),Z3514,Z1079⟩⟩,⟨⟨(R u71 Z312 71),Z1456,(R u48 Z2450 48),Z3830⟩,⟨Z616,(R u97 (R u65 Z1682 65) 97),(R u56 Z2812 56),Z4005⟩,⟨Z900,(R u7 Z1965 7),(R u126 Z3291 126),Z4114⟩,⟨(R u7 Z1126 7),Z2263,Z3577,(R u7 Z1126 7)⟩⟩,⟨⟨Z425,(R u32 Z1484 32),Z2613,Z3900⟩,⟨(R u70 Z668 70),(R u97 Z1774 97),(R Z2854 u120 120),(R Z4029 u60 60)⟩,⟨Z952,Z2011,Z3353,Z4157⟩,⟨(R u32 Z1174 32),(R Z2325 u125 125),Z3641,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1321 u122 122),(R Z2377 u112 112),Z3758⟩,⟨Z493,(R u32 Z1543 32),(R Z2723 u49 49),(R Z3955 u36 36)⟩,⟨(R u71 Z729 71),Z1851,(R (R Z3101 u122 122) u123 123),Z4058⟩,⟨(R Z1028 u5 5),Z2161,Z3434,(R Z1028 u5 5)⟩⟩,⟨⟨(R u70 Z277 70),Z1405,Z2421,Z3789⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1590 32),(R u50 Z2760 50),Z3987⟩,⟨(R u50 Z849 50),(R u6 Z1921 6),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4084⟩,⟨(R u70 Z1093 70),Z2214,Z3524,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1465,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3861⟩,⟨Z633,Z1693,Z2819,Z4013⟩,⟨Z907,(R u7 Z1977 7),Z3319,Z4122⟩,⟨Z1132,(R Z2271 u112 112),Z3602,Z1132⟩⟩,⟨⟨Z437,Z1512,(R (R Z2619 u52 52) u59 59),Z3909⟩,⟨(R u70 Z676 70),Z1780,(R u56 Z2862 56),Z4034⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z2061 u112 112) u120 120),Z3376,(R (R Z976 u28 28) u52 52)⟩,⟨(R (R Z1213 u96 96) u120 120),Z2329,Z3670,(R (R Z1213 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z1346 u25 25) u28 28) u59 59),(R u48 Z2385 48),Z3762⟩,⟨Z510,Z1560,Z2736,Z3967⟩,⟨(R u48 Z746 48),(R u97 Z1883 97),(R u61 (R u57 Z3117 57) 61),(R Z4065 u36 36)⟩,⟨Z1045,(R Z2168 u122 122),Z3446,Z1045⟩⟩,⟨⟨(R u7 Z285 7),Z1415,Z2427,Z3805⟩,⟨Z574,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u126 Z2788 126),Z3993⟩,⟨(R u50 Z860 50),(R u70 Z1941 70),Z3245,(R Z4102 u36 36)⟩,⟨(R u70 Z1102 70),(R Z2221 u123 123),Z3564,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1476 u125 125),(R u121 (R u97 Z2531 97) 121),Z3871⟩,⟨(R u6 Z648 6),(R u97 Z1721 97),Z2843,Z4017⟩,⟨Z929,(R u71 Z1994 71),Z3331,(R Z4129 u60 60)⟩,⟨(R u71 Z1150 71),(R Z2298 u41 41),Z3615,(R u71 Z1150 71)⟩⟩,⟨⟨Z463,(R u126 Z1517 126),(R Z2642 u123 123),Z3919⟩,⟨Z686,Z1789,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4039⟩,⟨Z985,(R u121 (R u97 Z2098 97) 121),Z3384,Z985⟩,⟨(R u121 Z1255 121),Z2334,Z3712,(R u121 Z1255 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R Z1293 u25 25) u28 28) u58 58),Z2360,Z3719⟩,⟨Z474,(R u32 Z1535 32),Z2682,Z3937⟩,⟨(R u71 Z714 71),Z1839,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4048⟩,⟨Z998,Z2135,Z3403,Z998⟩⟩,⟨⟨(R u6 Z255 6),(R Z1370 u123 123),(R u48 Z2390 48),Z3778⟩,⟨(R (R Z526 u67 67) u73 73),Z1576,(R Z2751 u125 125),Z3980⟩,⟨(R u48 (R u32 Z758 32) 48),Z1892,(R (R u61 Z3129 61) u62 62),Z4072⟩,⟨(R u6 Z1071 6),(R (R Z2192 u41 41) u44 44),Z3509,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z302 71),Z1428,(R Z2433 u112 112),Z3827⟩,⟨Z580,(R u97 (R u65 Z1676 65) 97),(R u56 Z2809 56),Z3998⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R u70 Z1950 70),(R (R Z3259 u123 123) u125 125),(R (R Z4110 u36 36) u60 60)⟩,⟨(R u7 Z1118 7),Z2257,Z3572,(R u7 Z1118 7)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1481,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3884⟩,⟨(R u70 Z661 70),Z1763,Z2849,Z4023⟩,⟨(R (R Z947 u67 67) u81 81),(R u71 Z2003 71),Z3341,Z4139⟩,⟨Z1158,Z2311,Z3620,Z1158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1318 u122 122),(R u126 Z2365 126),Z3735⟩,⟨Z484,(R u32 Z1539 32),(R (R Z2695 u114 114) u120 120),Z3947⟩,⟨(R u71 Z723 71),Z1848,Z3098,Z4053⟩,⟨Z1003,(R (R Z2143 u44 44) u58 58),Z3427,Z1003⟩⟩,⟨⟨(R u70 Z271 70),(R Z1374 u123 123),Z2401,Z3784⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1584 u96 96),(R u56 Z2756 56),Z3984⟩,⟨(R u1 Z804 1),(R u6 Z1912 6),(R u126 Z3204 126),Z4079⟩,⟨(R u70 Z1086 70),(R (R Z2196 u41 41) u59 59),Z3515,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1457,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3831⟩,⟨Z622,(R u97 (R u65 Z1684 65) 97),(R u56 Z2813 56),Z4006⟩,⟨Z902,(R u7 Z1971 7),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4117⟩,⟨(R u7 Z1127 7),Z2264,Z3578,(R u7 Z1127 7)⟩⟩,⟨⟨Z431,(R u32 Z1492 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3903⟩,⟨(R u70 Z670 70),(R u97 Z1775 97),(R Z2855 u120 120),Z4031⟩,⟨Z954,(R u56 (R u48 Z2019 48) 56),Z3372,(R Z4159 u60 60)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z2326 u125 125),Z3644,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1322,Z2382,Z3759⟩,⟨Z495,(R u32 Z1544 32),Z2729,Z3957⟩,⟨(R u71 Z730 71),Z1852,(R (R Z3102 u122 122) u123 123),(R Z4060 u60 60)⟩,⟨Z1032,(R Z2164 u122 122),Z3436,Z1032⟩⟩,⟨⟨(R u70 Z278 70),Z1409,Z2422,Z3791⟩,⟨Z561,(R u32 Z1595 32),(R u56 (R u50 Z2765 50) 56),Z3988⟩,⟨(R u50 Z854 50),(R u6 Z1923 6),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4085⟩,⟨(R u70 Z1095 70),(R Z2217 u123 123),Z3530,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1466,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3866⟩,⟨(R u6 Z641 6),(R u50 Z1710 50),Z2823,Z4014⟩,⟨Z911,(R u7 Z1978 7),Z3320,Z4123⟩,⟨(R u71 Z1139 71),(R Z2272 u112 112),Z3611,(R u71 Z1139 71)⟩⟩,⟨⟨Z440,Z1513,Z2626,Z3911⟩,⟨(R u70 Z677 70),(R u97 Z1783 97),(R u56 Z2875 56),(R Z4036 u36 36)⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z2063 u112 112) u120 120),Z3378,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1214 u96 96) u120 120),(R u48 Z2330 48),Z3707,(R (R Z1214 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z187,Z1350,(R u48 Z2386 48),Z3763⟩,⟨Z519,Z1571,Z2739,Z3969⟩,⟨(R u48 (R u32 Z749 32) 48),(R u97 Z1884 97),(R u61 (R u57 Z3118 57) 61),Z4066⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z2169 u122 122),Z3456,(R (R Z1051 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z286 7),Z1416,(R Z2429 u112 112),Z3808⟩,⟨Z575,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2802 u114 114) u120 120),Z3994⟩,⟨(R u50 Z863 50),(R u70 Z1944 70),Z3246,(R Z4103 u36 36)⟩,⟨(R u70 Z1103 70),(R Z2222 u123 123),Z3566,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1477 u125 125),(R u50 Z2560 50),Z3875⟩,⟨(R u6 Z650 6),(R u97 Z1724 97),Z2844,Z4018⟩,⟨Z931,(R u71 Z1997 71),Z3333,Z4131⟩,⟨(R u71 Z1152 71),Z2303,Z3616,(R u71 Z1152 71)⟩⟩,⟨⟨Z466,(R u126 Z1525 126),(R Z2644 u123 123),Z3921⟩,⟨(R u7 Z695 7),Z1833,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4042⟩,⟨Z986,(R u121 Z2102 121),Z3385,Z986⟩,⟨(R (R Z1263 u73 73) u81 81),Z2336,Z3713,(R (R Z1263 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1295 u28 28) u58 58),(R u126 Z2361 126),Z3721⟩,⟨Z478,(R u32 Z1536 32),Z2683,Z3940⟩,⟨(R u71 Z717 71),Z1841,Z3095,Z4049⟩,⟨Z1000,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3422,Z1000⟩⟩,⟨⟨(R u6 Z256 6),(R Z1371 u123 123),(R u48 Z2392 48),Z3780⟩,⟨Z527,Z1578,(R Z2752 u125 125),Z3981⟩,⟨(R (R Z789 u96 96) u112 112),(R u97 Z1895 97),(R u126 Z3198 126),(R Z4074 u60 60)⟩,⟨(R u6 Z1073 6),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3510,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z303 71),(R u61 Z1437 61),(R u48 Z2437 48),Z3828⟩,⟨(R Z604 u5 5),(R u97 (R u65 Z1679 65) 97),(R u56 Z2810 56),Z4003⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u70 Z1951 70),(R (R Z3260 u123 123) u125 125),(R Z4112 u36 36)⟩,⟨(R u7 Z1120 7),Z2258,Z3574,(R u7 Z1120 7)⟩⟩,⟨⟨Z421,(R u32 Z1482 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3885⟩,⟨(R u70 Z664 70),(R (R Z1769 u33 33) u36 36),Z2850,Z4026⟩,⟨(R (R Z950 u67 67) u81 81),(R u71 Z2004 71),Z3351,Z4153⟩,⟨(R u56 Z1170 56),Z2317,Z3632,(R u56 Z1170 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1319 u122 122),(R u126 Z2372 126),Z3742⟩,⟨Z487,(R u32 Z1540 32),(R (R Z2696 u114 114) u120 120),Z3949⟩,⟨(R u71 Z726 71),Z1849,(R (R Z3099 u122 122) u123 123),Z4054⟩,⟨Z1004,Z2150,Z3432,Z1004⟩⟩,⟨⟨(R u70 Z272 70),Z1403,Z2419,Z3786⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1585 u96 96),(R u56 Z2757 56),Z3985⟩,⟨(R (R Z814 u25 25) u49 49),(R u6 Z1918 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4080⟩,⟨(R u70 Z1089 70),Z2200,Z3517,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z1460,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3832⟩,⟨(R (R Z627 u69 69) u73 73),(R u97 (R u65 Z1685 65) 97),(R u56 Z2814 56),(R Z4009 u60 60)⟩,⟨Z903,(R u7 Z1973 7),Z3317,Z4118⟩,⟨(R u7 Z1129 7),Z2265,Z3579,(R u7 Z1129 7)⟩⟩,⟨⟨Z433,(R u32 Z1493 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3905⟩,⟨(R u70 Z673 70),Z1777,(R Z2856 u120 120),Z4032⟩,⟨(R (R Z973 u28 28) u52 52),(R u56 (R u48 Z2025 48) 56),Z3373,Z4161⟩,⟨(R u56 (R u32 Z1181 32) 56),(R Z2327 u125 125),Z3661,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1344 u25 25) u28 28) u59 59),(R u48 Z2383 48),Z3760⟩,⟨Z506,Z1547,Z2730,Z3959⟩,⟨(R u71 Z732 71),(R (R Z1874 u5 5) u33 33),(R Z3103 u123 123),Z4062⟩,⟨Z1034,(R Z2166 u122 122),Z3437,Z1034⟩⟩,⟨⟨(R u70 Z279 70),Z1410,Z2424,Z3792⟩,⟨Z567,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 (R u50 Z2766 50) 56),(R Z3991 u36 36)⟩,⟨Z856,(R u70 Z1935 70),Z3211,(R Z4087 u60 60)⟩,⟨(R u70 Z1097 70),(R Z2219 u123 123),Z3540,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1468,(R u121 Z2525 121),Z3867⟩,⟨(R u6 Z644 6),(R (R Z1715 u33 33) u36 36),Z2824,Z4015⟩,⟨Z913,(R u71 Z1988 71),Z3321,Z4126⟩,⟨(R u71 Z1144 71),(R Z2274 u112 112),Z3613,(R u71 Z1144 71)⟩⟩,⟨⟨Z459,(R u126 Z1514 126),Z2639,(R Z3915 u36 36)⟩,⟨(R u70 Z679 70),(R u97 Z1784 97),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4037⟩,⟨Z979,(R u121 Z2093 121),Z3380,Z979⟩,⟨(R u121 Z1246 121),(R u48 Z2331 48),Z3708,(R u121 Z1246 121)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1354,(R u48 Z2387 48),Z3764⟩,⟨(R (R Z521 u67 67) u73 73),Z1572,(R Z2747 u125 125),(R Z3973 u60 60)⟩,⟨(R u32 Z751 32),Z1886,(R u61 (R u57 Z3122 57) 61),Z4067⟩,⟨(R (R Z1053 u69 69) u81 81),Z2170,Z3479,(R (R Z1053 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z287 7),Z1417,(R Z2430 u112 112),Z3823⟩,⟨Z577,(R u97 (R u65 Z1670 65) 97),Z2806,Z3995⟩,⟨Z866,(R u70 Z1946 70),Z3247,(R Z4104 u36 36)⟩,⟨Z1105,Z2251,Z3568,Z1105⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1478 u125 125),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3880⟩,⟨(R u6 Z651 6),Z1730,Z2845,(R Z4020 u36 36)⟩,⟨Z933,(R u71 Z1999 71),Z3335,Z4134⟩,⟨(R u71 Z1153 71),Z2304,Z3617,(R u71 Z1153 71)⟩⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R u126 Z1526 126),(R Z2645 u123 123),Z3927⟩,⟨(R u7 Z703 7),Z1834,(R u121 Z2942 121),Z4043⟩,⟨Z987,(R u121 (R u97 Z2104 97) 121),Z3386,Z987⟩,⟨Z1269,(R u48 Z2340 48),Z3715,Z1269⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
