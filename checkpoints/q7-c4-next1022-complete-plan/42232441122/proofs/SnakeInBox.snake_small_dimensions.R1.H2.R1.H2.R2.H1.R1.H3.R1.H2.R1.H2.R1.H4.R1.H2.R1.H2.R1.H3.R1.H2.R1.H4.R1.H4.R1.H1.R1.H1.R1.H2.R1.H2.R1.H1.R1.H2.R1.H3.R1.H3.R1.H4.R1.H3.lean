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
private def s2108575 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879702695) (lf 122610245001371) (lf 3359031)) (node (lf 83418980840616371454885892) (lf 1116994424628740264) (lf 196819964190790) (lf 3506535)) (node (lf 14832345243) (lf 1441185969645944864) (lf 7449976881) (lf 12080783412)) (node (lf 100617059377319) (lf 7449862223) (lf 3326211) (lf 117661971955796))) (node (node (lf 11275468937) (lf 97318457376912) (lf 14832853205) (lf 3522881)) (node (lf 84022336846697872777953286) (lf 855787295844221098) (lf 16644907176) (lf 3424633)) (node (lf 86441664369572614550798358) (lf 696389) (lf 3080313) (lf 16644186232)) (node (lf 92919941079177) (lf 1761491) (lf 3326221) (lf 136354877866086))) (node (node (lf 385041) (lf 846777897163571364) (lf 8523603999) (lf 3391829)) (node (lf 101715094462613) (lf 12685107373) (lf 7315742797) (lf 3539327)) (node (lf 270365) (lf 22012280900) (lf 1702429935492874298) (lf 102265856147496)) (node (lf 129205167038635) (lf 990909030104334484) (lf 3408153) (lf 129205167038635))) (node (node (lf 1450129) (lf 105015642742935) (lf 23623090268) (lf 3408225)) (node (lf 102815008792731) (lf 96114251522628260181950494) (lf 8523735087) (lf 11274616839)) (node (lf 11544101029) (lf 6241755205) (lf 141304358887615) (lf 139650057355316)) (node (lf 15906218155) (lf 999917328870719638) (lf 3309863) (lf 15906218155)))) (node (node (node (lf 73733) (lf 12819226795) (lf 990912328639266970) (lf 3506487)) (node (lf 117110136348821) (lf 1531963) (lf 131407277777095) (lf 3285391)) (node (lf 12684861589) (lf 1663173) (lf 202317522370608) (lf 12483436602)) (node (lf 100067236446375) (lf 14966972619) (lf 3482023) (lf 136353669906516))) (node (node (lf 368645) (lf 102266796671155) (lf 14832804045) (lf 3375433)) (node (lf 118209782161559) (lf 855786745484361882) (lf 131407546245291) (lf 3539321)) (node (lf 10671579287) (lf 1630279) (lf 141303956054201) (lf 98966247473176)) (node (lf 128104447385737) (lf 186923151433796) (lf 3260687) (lf 139654620758136))) (node (node (lf 1433745) (lf 846777897163456660) (lf 122610245099727) (lf 3539285)) (node (lf 119307280490633) (lf 851282596235411612) (lf 15906726093) (lf 12080021509)) (node (lf 88521156264080) (lf 1663051) (lf 15906611389) (lf 126455112319016)) (node (lf 1417261) (lf 188022797295686) (lf 3522841) (lf 1417261))) (node (node (lf 1234000593027235859) (lf 855785096552431766) (lf 23623090208) (lf 3514795)) (node (lf 119857371906203) (lf 140200551866543) (lf 140203773485287) (lf 14227767303)) (node (lf 30239321546787) (lf 13758980293) (lf 140754603065534) (lf 119858981978166)) (node (lf 12684992677) (lf 136903762026649) (lf 3457321) (lf 12684992677)))) (node (node (node (lf 73735) (lf 16040583343) (lf 6241869901) (lf 3277117)) (node (lf 1237015) (lf 105016045559979) (lf 1071984270166999238) (lf 3441009)) (node (lf 1302559) (lf 1728711) (lf 1859763) (lf 14362484822)) (node (lf 26940786663461) (lf 16040845519) (lf 3178761) (lf 128657222615126))) (node (node (lf 1286289) (lf 169328817643540) (lf 6376087639) (lf 3490121)) (node (lf 117659959230615) (lf 4094124061) (lf 1071986469458690218) (lf 3219847)) (node (lf 14966579351) (lf 56630687948871) (lf 140754200232120) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 119311307530389) (lf 3522835) (lf 8560118009301034123400))) (node (node (lf 1695919) (lf 170428463505430) (lf 140202699612319) (lf 3473751)) (node (lf 7969822190145161576596) (lf 4228341791) (lf 7449960551) (lf 14362001413)) (node (lf 1351717) (lf 129207314784459) (lf 15839494332) (lf 100067638165556)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3359007) (lf 4094042157))) (node (node (lf 46731190509587) (lf 136901614297269) (lf 1925347) (lf 3424613)) (node (lf 2214830101) (lf 860289795624386718) (lf 140203773485231) (lf 15704342535)) (node (lf 56628540153895) (lf 15906480325) (lf 17249059064) (lf 139650191573046)) (node (lf 1433647) (lf 136354006220952) (lf 3195179) (lf 1433647)))) (node (node (node (lf 1122313) (lf 401453) (lf 6241820749) (lf 3408193)) (node (lf 47830836387863) (lf 105015911276715) (lf 1071983720075411622) (lf 3539313)) (node (lf 6375612447) (lf 1017928978064261316) (lf 3080313) (lf 15436226662)) (node (lf 1333088032240467976) (lf 14430150867) (lf 3195149) (lf 128657491050586))) (node (node (lf 1679517) (lf 103915996995733) (lf 6376054863) (lf 3293515)) (node (lf 1261025489527685140) (lf 11658617006051033448476) (lf 1941613) (lf 3383707)) (node (lf 2214846489) (lf 15503909063) (lf 1040443) (lf 136349643374616)) (node (lf 10994736874783114616866) (lf 121510330671253) (lf 3211543) (lf 10994736874783114616866))) (node (node (lf 270353) (lf 105015777091735) (lf 1004422578034032798) (lf 3277149)) (node (lf 17044376608787) (lf 8523341879) (lf 8523735143) (lf 16643981317)) (node (lf 3557105701) (lf 15772377291) (lf 8523604031) (lf 119858847760436)) (node (lf 7315365933) (lf 119311441649815) (lf 3227941) (lf 7315365933))) (node (node (lf 46732801155093) (lf 101716973658265) (lf 23891312676) (lf 3359079)) (node (lf 6241361941) (lf 4228259873) (lf 1144045712696983726) (lf 10201735192)) (node (lf 56628540203047) (lf 5302214727) (lf 3219847) (lf 126456320278586)) (node (lf 4228243495) (lf 122610379350219) (lf 3424565) (lf 4228243495))))) (node (node (node (node (lf 286725) (lf 12819243183) (lf 999920078253867210) (lf 3408183)) (node (lf 99516339658901) (lf 1116994424628740248) (lf 196819964190758) (lf 3539303)) (node (lf 10805813397) (lf 175926021586976) (lf 24696963180) (lf 12214255633)) (node (lf 127005338443943) (lf 14966989007) (lf 3350935) (lf 119860995244116))) (node (node (lf 237585) (lf 12282405043) (lf 121510733455517) (lf 3547567)) (node (lf 84023517546408279781031942) (lf 855787295844221082) (lf 1925227) (lf 3449251)) (node (lf 10805829783) (lf 5704884293) (lf 3080313) (lf 17046683665)) (node (lf 128104447402149) (lf 1794259) (lf 3162383) (lf 139653412798566))) (node (node (lf 647185) (lf 846777897163571348) (lf 52232909938767) (lf 3424597)) (node (lf 119307280507029) (lf 12685107357) (lf 7315742765) (lf 1187845)) (node (lf 270361) (lf 180324605132808) (lf 17248919773) (lf 116559507521576)) (node (lf 129205167055019) (lf 990910679573102740) (lf 3424537) (lf 129205167055019))) (node (node (lf 1712273) (lf 855785096552530086) (lf 193520355475488) (lf 3440993)) (node (lf 120409073885339) (lf 105015911309487) (lf 61030076833839) (lf 12080021511)) (node (lf 12080971941) (lf 7315497029) (lf 141304358756543) (lf 102266795671606)) (node (lf 11879686309) (lf 136903762043093) (lf 3375401) (lf 11879686309)))) (node (node (node (lf 172037) (lf 16040452267) (lf 999919527894007962) (lf 3522871)) (node (lf 98966516727957) (lf 4228341803) (lf 131407277777063) (lf 3342703)) (node (lf 14832345237) (lf 1728709) (lf 24696963120) (lf 14227767313)) (node (lf 126455515512999) (lf 16040714443) (lf 3514795) (lf 139652204838996))) (node (node (lf 368669) (lf 1482805) (lf 14832803997) (lf 3408201)) (node (lf 118209782210711) (lf 1548349) (lf 130307900334251) (lf 3162491)) (node (lf 12819095707) (lf 5839118407) (lf 136904835801273) (lf 100065759117336)) (node (lf 6789194545579406164104) (lf 186923151433748) (lf 3293455) (lf 6789194545579406164104))) (node (node (lf 1695889) (lf 1499191) (lf 140202699612375) (lf 3359063)) (node (lf 119309428007061) (lf 1564735) (lf 15906726061) (lf 12214255621)) (node (lf 2617548835) (lf 1486237360290627659) (lf 17181802716) (lf 128654135607336)) (node (lf 3288703019) (lf 1540282755446259734) (lf 3162395) (lf 3288703019))) (node (node (lf 1220629) (lf 855784546461073558) (lf 23623073824) (lf 3539297)) (node (lf 119859250954395) (lf 140200551866527) (lf 131407411994831) (lf 14362001415)) (node (lf 56627600613411) (lf 14832738507) (lf 140754602934462) (lf 126456051843126)) (node (lf 15906218149) (lf 136354006221012) (lf 3506473) (lf 15906218149)))) (node (node (node (lf 188423) (lf 8781505959783715651750) (lf 6241869853) (lf 3244351)) (node (lf 30238247673875) (lf 103916399648939) (lf 1071984270166999206) (lf 3457393)) (node (lf 2214846491) (lf 1859783) (lf 1728691) (lf 14630469649)) (node (lf 22542605918217) (lf 8781650092566125297862) (lf 3211529) (lf 136353804124246))) (node (node (lf 1417361) (lf 169328347742228) (lf 6376087631) (lf 3539273)) (node (lf 117659959279767) (lf 33539064504349) (lf 1071986469458493610) (lf 3309947)) (node (lf 14966841503) (lf 12027736550504854511622) (lf 136904768684216) (lf 119856968712216)) (node (lf 8560118009301034107016) (lf 121510330785941) (lf 3178773) (lf 8560118009301034107016))) (node (node (lf 113261375897744) (lf 170427993604118) (lf 140202699579599) (lf 3490135)) (node (lf 7969822186296669536392) (lf 8523341883) (lf 8523735147) (lf 14630469637)) (node (lf 2751766563) (lf 14698537163) (lf 2089087) (lf 102266661453876)) (node (lf 7315267629) (lf 119311441748119) (lf 3391779) (lf 7315267629))) (node (node (lf 46732801122323) (lf 101717107875993) (lf 7315431461) (lf 3457381)) (node (lf 4093911069) (lf 1144019321196232862) (lf 140203773452495) (lf 16643981319)) (node (lf 30239724199971) (lf 15906611405) (lf 3162371) (lf 116560715481146)) (node (lf 3288719399) (lf 136354006204568) (lf 3309867) (lf 3288719399)))) (node (node (node (lf 2751668233) (lf 401449) (lf 6241820701) (lf 3440961)) (node (lf 47832447000599) (lf 105015911276699) (lf 136904835915945) (lf 3252619)) (node (lf 4228112407) (lf 1613893) (lf 3080313) (lf 15704342545)) (node (lf 1333091880732508168) (lf 14698586323) (lf 3244301) (lf 136354072559706))) (node (node (lf 1679533) (lf 99517816152213) (lf 8523604055) (lf 3342667)) (node (lf 1261021641035644936) (lf 103916399665325) (lf 893035) (lf 3441023)) (node (lf 270367) (lf 127008023109831) (lf 876635) (lf 139648178307096)) (node (lf 10994736881380318609451) (lf 990910679573217476) (lf 3227927) (lf 10994736881380318609451))) (node (node (lf 401425) (lf 105015642841255) (lf 1144036915530088606) (lf 3342685)) (node (lf 32437539397651) (lf 8523341871) (lf 7449927759) (lf 17046683653)) (node (lf 3557138469) (lf 1053962173398221003) (lf 69826438225983) (lf 126455917625396)) (node (lf 11879686315) (lf 999917878962176198) (lf 3162407) (lf 11879686315))) (node (node (lf 46732801187861) (lf 136901614280873) (lf 195720318058532) (lf 3408231)) (node (lf 6241624093) (lf 1441185969645944864) (lf 1076488969238724782) (lf 11274616849)) (node (lf 88858040197222780681601030) (lf 6375989323) (lf 3227907) (lf 128655343566906)) (node (lf 7449468967) (lf 122610379350171) (lf 3473717) (lf 7449468967))))) (node (node (node (node (lf 286739) (lf 16040468655) (lf 999920078253867162) (lf 3424567)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 196819494158374) (lf 3391851)) (node (lf 12684894365) (lf 175925887369248) (lf 202317522370608) (lf 12215001142)) (node (lf 127005875314855) (lf 16040730831) (lf 3416479) (lf 126458065109076))) (node (node (lf 368657) (lf 12550840499) (lf 14832853197) (lf 3162439)) (node (lf 100615985504407) (lf 855787295844155546) (lf 13355938164705535279146) (lf 3473785)) (node (lf 12819112095) (lf 14295867589) (lf 141303956185305) (lf 17046839422)) (node (lf 128105521160359) (lf 1744981) (lf 3211535) (lf 136355146301546))) (node (node (lf 9961593105864873607174) (lf 828761849185206420) (lf 69825364418639) (lf 3473749)) (node (lf 119307280507017) (lf 12685058221) (lf 893005) (lf 10200743941)) (node (lf 88521290514576) (lf 22012280840) (lf 17248919741) (lf 117659019165736)) (node (lf 102266259734699) (lf 1761367) (lf 3473689) (lf 102266259734699))) (node (node (lf 1543675923) (lf 855785096552530070) (lf 193520355475488) (lf 3473761)) (node (lf 120409073901723) (lf 105015911309471) (lf 69826438291503) (lf 12214255623)) (node (lf 12081004709) (lf 7315628109) (lf 140203773386943) (lf 116560447045686)) (node (lf 12685025453) (lf 119311441764505) (lf 3408169) (lf 12685025453)))) (node (node (node (lf 303109) (lf 12819226791) (lf 1810525) (lf 3391803)) (node (lf 116558702772373) (lf 11584834534455803985946) (lf 128108608413863) (lf 3375473)) (node (lf 14832607389) (lf 1859781) (lf 24696946736) (lf 14228267092)) (node (lf 126456052433063) (lf 14966972615) (lf 3547567) (lf 119861129461846))) (node (node (lf 630829) (lf 33538661720085) (lf 995415378645057692) (lf 3424585)) (node (lf 100066162573463) (lf 4094124085) (lf 130307900137643) (lf 3187075)) (node (lf 14966579355) (lf 6912860231) (lf 140754200363224) (lf 102264782405656)) (node (lf 8560081976655523119240) (lf 186922681532436) (lf 3326223) (lf 8560081976655523119240))) (node (node (lf 1433759) (lf 34638307581975) (lf 122610245099679) (lf 3408215)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 130307833036972) (lf 12482723845)) (node (lf 2885984291) (lf 14698520779) (lf 17181802684) (lf 136350717116456)) (node (lf 3020251173) (lf 188022797295638) (lf 3244315) (lf 3020251173))) (node (node (lf 29138736029715) (lf 101717107974313) (lf 15772475619) (lf 3375461)) (node (lf 119859250970779) (lf 140200551833775) (lf 131407411994799) (lf 14630469639)) (node (lf 30239724216359) (lf 15906480331) (lf 140203706269886) (lf 128655075131446)) (node (lf 15906349229) (lf 119311374647448) (lf 3522857) (lf 15906349229)))) (node (node (node (lf 319495) (lf 1450033) (lf 51133398294605) (lf 3350935)) (node (lf 47830433718291) (lf 103916399648923) (lf 1044962122311188646) (lf 3482023)) (node (lf 2214846487) (lf 1728715) (lf 15168323762) (lf 14630920282)) (node (lf 26940786647049) (lf 14027440272) (lf 3227913) (lf 139652339056726))) (node (node (lf 1679505) (lf 1387141674136010772) (lf 8523604059) (lf 3162443)) (node (lf 1253401) (lf 4094074925) (lf 1062978719843958954) (lf 3416479)) (node (lf 8191210140627843104918) (lf 14430101703) (lf 1040491) (lf 126454038577176)) (node (lf 1400875) (lf 121510599237781) (lf 3227925) (lf 1400875))) (node (node (lf 1187857) (lf 1396149973036613654) (lf 140202699579551) (lf 3539287)) (node (lf 7969822190145161576584) (lf 4228309039) (lf 7449960527) (lf 15435874309)) (node (lf 3557072931) (lf 15772278987) (lf 8523735135) (lf 116560312827956)) (node (lf 4094009381) (lf 122610110881991) (lf 3178789) (lf 4094009381))) (node (node (lf 29139004497941) (lf 136901614297257) (lf 23891640388) (lf 3506533)) (node (lf 6241394717) (lf 1144019320927797406) (lf 140203773452463) (lf 17046683655)) (node (lf 56628003266595) (lf 8707854109071898132676) (lf 3187075) (lf 117660227125306)) (node (lf 4228259887) (lf 1794139) (lf 3375413) (lf 4228259887)))) (node (node (node (lf 79790579942186610048679940) (lf 97318524526761) (lf 12839352759550854397980) (lf 3473729)) (node (lf 47832446984211) (lf 105015911211163) (lf 16644907238) (lf 3375481)) (node (lf 6375596055) (lf 5704884293) (lf 3080313) (lf 15704662122)) (node (lf 1333091880732491784) (lf 1745107) (lf 3260685) (lf 139652607492186))) (node (node (lf 112161730035856) (lf 101716973625493) (lf 6376054815) (lf 3391821)) (node (lf 1261025489527685128) (lf 103916399665309) (lf 7315742797) (lf 3473791)) (node (lf 2214830105) (lf 126458200178887) (lf 876603) (lf 98967321215016)) (node (lf 102816082665643) (lf 990910679573217428) (lf 3277079) (lf 102816082665643))) (node (node (lf 1187977) (lf 105015642841239) (lf 1144036915530023070) (lf 3318163)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 7449927727) (lf 1187847)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 1720444884026638398) (lf 128654940913716)) (node (lf 11611234469) (lf 999917878962176150) (lf 3211559) (lf 11611234469))) (node (node (lf 83417800140907063963435012) (lf 136901614280857) (lf 1892455) (lf 3424615)) (node (lf 10537361557) (lf 175926021685296) (lf 1144045712696787118) (lf 11275477032)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 3252619) (lf 136351925076026)) (node (lf 7449600047) (lf 121510733439131) (lf 3506485) (lf 7449600047))))) (node (node (node (node (lf 1161947396767268868) (lf 11745452199) (lf 999920078253801626) (lf 3473719)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 131407277777123) (lf 3211631)) (node (lf 14832378013) (lf 1630405) (lf 202317522370608) (lf 12482723857)) (node (lf 127005875364007) (lf 13893198023) (lf 3449251) (lf 128657088397396))) (node (node (lf 630801) (lf 12550856883) (lf 14832853149) (lf 3342663)) (node (lf 118208171548823) (lf 846779546229620890) (lf 131407546245323) (lf 3506553)) (node (lf 14966595743) (lf 14228750533) (lf 141303956185273) (lf 92369177608216)) (node (lf 128104447402121) (lf 51132995510293) (lf 3244303) (lf 139653681234026))) (node (node (lf 1302673) (lf 846776247694688404) (lf 69825364418591) (lf 3490133)) (node (lf 119309428007063) (lf 12685058205) (lf 892973) (lf 11274616837)) (node (lf 88521290481808) (lf 22012264456) (lf 17248788669) (lf 119858042454056)) (node (lf 128654538801323) (lf 52232641372183) (lf 3490073) (lf 128654538801323))) (node (node (lf 1812111379) (lf 828762948696850582) (lf 193520355475488) (lf 3490145)) (node (lf 102265185861787) (lf 140200551866551) (lf 110621361574202983892762670) (lf 12482723847)) (node (lf 1368103) (lf 12249124504285601153092) (lf 140754603065566) (lf 117659958689846)) (node (lf 15906250925) (lf 136903762043033) (lf 3424553) (lf 15906250925)))) (node (node (node (lf 565253) (lf 16040452263) (lf 6241869909) (lf 3195197)) (node (lf 116560313417877) (lf 105016045559987) (lf 131407143297191) (lf 3408241)) (node (lf 8117414157133615939732) (lf 1663175) (lf 1859795) (lf 14362001425)) (node (lf 1384489) (lf 16040714439) (lf 3383707) (lf 126458199326806))) (node (node (lf 9887797121271134814212) (lf 169328817643556) (lf 1826911) (lf 3457353)) (node (lf 117658348617879) (lf 4094124077) (lf 1071986469458690250) (lf 3195259)) (node (lf 12819095703) (lf 6912925767) (lf 140754200363192) (lf 116558433779736)) (node (lf 8560118005452542083208) (lf 1531274456545656852) (lf 3391763) (lf 8560118005452542083208))) (node (node (lf 1695903) (lf 170428463505446) (lf 140202699612367) (lf 3424599)) (node (lf 7969714099905612644488) (lf 4228341807) (lf 1957999) (lf 14227767301)) (node (lf 1306066984232058915) (lf 15772262603) (lf 17181671612) (lf 139649252048936)) (node (lf 3288703013) (lf 188022327394326) (lf 3277083) (lf 3288703013))) (node (node (lf 46730922074131) (lf 101717107974297) (lf 1892579) (lf 3391845)) (node (lf 1286173) (lf 140200551833759) (lf 140203773485263) (lf 15435874311)) (node (lf 56628003282983) (lf 14832738501) (lf 17249067257) (lf 136351656640566)) (node (lf 8707709976289488486564) (lf 1117012018962530456) (lf 3162411) (lf 8707709976289488486564)))) (node (node (node (lf 581639) (lf 401455) (lf 51133398294557) (lf 3375425)) (node (lf 30238650343447) (lf 103916399583387) (lf 1071984270166769830) (lf 3506545)) (node (lf 4228128799) (lf 1859787) (lf 2039929) (lf 15435874321)) (node (lf 1333091880732508196) (lf 14027423888) (lf 3178765) (lf 126458467762266))) (node (node (lf 1417373) (lf 101716973740181) (lf 6376087583) (lf 3195211)) (node (lf 18143619768341) (lf 4094074909) (lf 1071985919098699946) (lf 3359103)) (node (lf 1318945) (lf 15503843527) (lf 1040475) (lf 128653061865496)) (node (lf 10994520702001000833058) (lf 119311307415701) (lf 3162391) (lf 10994520702001000833058))) (node (node (lf 139273) (lf 105015777091751) (lf 1144036915530088654) (lf 3195229)) (node (lf 7969822190145161560200) (lf 4228309023) (lf 7449960495) (lf 15704342533)) (node (lf 3020234789) (lf 129207314800843) (lf 8523735103) (lf 117659824472116)) (node (lf 7315234853) (lf 122610110881943) (lf 3195173) (lf 7315234853))) (node (node (lf 46731190542357) (lf 136901614297241) (lf 23891640356) (lf 3539301)) (node (lf 4093878293) (lf 4228358193) (lf 1144045712696983758) (lf 10200743953)) (node (lf 56628540137507) (lf 1695823) (lf 3195139) (lf 119859250413626)) (node (lf 7449485359) (lf 6376104027) (lf 3391797) (lf 7449485359)))) (node (node (node (lf 10201727113) (lf 97318457409680) (lf 121510733455565) (lf 3506497)) (node (lf 47832447049751) (lf 102816351084699) (lf 15638249640) (lf 3408249)) (node (lf 6375858207) (lf 630853) (lf 3080313) (lf 16643981329)) (node (lf 101716168335525) (lf 14698602707) (lf 3293453) (lf 128658296356966))) (node (node (lf 253969) (lf 103915996881045) (lf 8523604047) (lf 3375445)) (node (lf 1261025489527668744) (lf 12685107381) (lf 7315742765) (lf 3506559)) (node (lf 2214830105) (lf 4765294601) (lf 745531) (lf 100066832859176)) (node (lf 129204361732267) (lf 972894631594852500) (lf 3375385) (lf 129204361732267))) (node (node (lf 1319057) (lf 100617327796375) (lf 1144036915261587614) (lf 3375457)) (node (lf 10404369013426501156891) (lf 69823216705591) (lf 8523735119) (lf 10200743943)) (node (lf 99517413531813) (lf 5167996997) (lf 141304358887647) (lf 136351522422836)) (node (lf 12684992683) (lf 972895731106496662) (lf 3227943) (lf 12684992683))) (node (node (lf 83418980732527781374738436) (lf 136901614182553) (lf 61029808136231) (lf 3457383)) (node (lf 12684861595) (lf 175926021685280) (lf 1144045712428351662) (lf 12080021521)) (node (lf 88859811120685952419553286) (lf 7449731143) (lf 3260675) (lf 139650460008506)) (node (lf 11879702699) (lf 121510733373595) (lf 3522869) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7a3d5c1850929 0xc2425747ad8152 0x169402247af861a 0x15dc35885a48f63) (w 0x5e43d9c007008a 0xd4c18c47b582ee 0x1eae28887aa8f6f 0x1ee626584c90079)) (q (w 0x14623ddc6790901 0x1efe2c787bd8d3a 0x1f0e1e487c18c96 0x159a3e2c56f0ad1) (w 0x54423b47c78ade 0x1ae430047c98972 0x93c3e6c69d0f97 0x1ab42cb47cf8a3e))) (q (q (w 0x1f4e01785730fa3 0xd6425a47d5800e 0x15cc00347d788e2 0x1f6e26884828fb3) (w 0x166601785790b31 0xb0c3dc45a58b4a 0x1f7e212803c8fbb 0x1f4e003815b0fa5)) (q (w 0x18fa3ddc58f0f75 0x1cc1d547e18b1e 0x161432083aa8fc7 0x1f9e2bb80068fcb) (w 0x8c23f4c46d0a29 0x14a3f5c5850bee 0x192a3f6c451089e 0xf341d587e18fc2)))) (q (q (q (w 0x93a3f7c09b00f2 0xc841d447f182e2 0x1fd604d82508fe7 0x11d43fbc5890ce5) (w 0x11542b647f98d4a 0x1a5433f47fb85d6 0x1ed23ffc6070ffb 0x1a7a400c09f013a)) (q (w 0x201633788038d6a 0x1292403c31b08f1 0x6f415248098976 0x144c14a84049017) (w 0x203e1b6854a901b 0x19e4408c6b90bc5 0x5642418813832e 0xf240ac21b02e2))) (q (q (w 0x14a40bc36d03c2 0xf7240cc38f0422 0x203a40dc39907c6 0xc8423c480f86d6) (w 0x207e35c8678903b 0x2086111827104cd 0x147c401c8030bed 0x110c19883c89047)) (q (w 0x193c35186ba8887 0xf241c08480904b 0x1a9429148278662 0x162c31848298b12) (w 0x20b633784789057 0x8ca414c8290bd1 0x20be364800d0016 0x1a92418c69b0bbd))))) (q (q (q (q (w 0x20d631788338d2a 0x1a7c416c5851059 0xcb424048378a3e 0x20ee22583e09073) (w 0x1a8441ec6a30d21 0x2016402851e907f 0x1a74420c6b90d6d 0x21163fb85fa9087)) (q (w 0x14ca423c23308f2 0x1ad4320484984f6 0x17f2426c62b1097 0x1912427c6470cd2) (w 0x214e33988518d2a 0xca41ef4855875a 0x191e2c5864690af 0x2166111826d04cd))) (q (q (w 0x1a7c35a85f70465 0x1a7c28e485b8a3e 0x217e320885d8b0a 0x8ba2ffc58d0bfd) (w 0x133c24948239046 0x218e22683e090c3 0xf72419c8330bd1 0xe641ef4865885e)) (q (w 0x3c00583ac90cf 0x21ae1f1853090d3 0x102a436c3250775 0x17a2437c44906ae) (w 0x9c413245e98b12 0x1ff424148718446 0xafc15148738d4a 0x21de1ac840890eb)))) (q (q (q (w 0x146a43cc21b0339 0x186c43dc5870d42 0x1a84351861a90fb 0x1ade3df86b690ff) (w 0x1a822e5c6ad0b95 0x1ae430b48818b0e 0x207c32f48838c02 0x221e33485c6910b)) (q (w 0x19ba2f1c7cb0bc5 0x222e31588898d6a 0x22360078009068d 0x1472447c6b50bed) (w 0x22462e3858b0d4e 0x14c2449c88f0c31 0xca4240489584e2 0x22662c38662912f))) (q (q (w 0x14a44dc64308d6 0x210432f489d841a 0x22862798566913f 0xb9c15148a388a6) (w 0x61424948a5844e 0x22a626c8482914f 0x1202455c32f0909 0x3423c48ad89b2)) (q (w 0x161433788af801e 0x22ce21f855c9163 0x179a45ac8551039 0x16342f645e78d46) (w 0x163c33c84848bdb 0x9c429947bd8f7a 0x22e62178468916f 0x198245dc62b1119)))))) (q (q (q (q (q (w 0xeba45ec6410d6a 0x22c42e048bf9136 0x2c0048143017e 0x230628884b09163) (w 0x230e33c86b90c51 0x160e02285830b59 0x216a2d6c24d0605 0x1202462c00d0016)) (q (w 0x1ac430748c7865e 0x232640f866c8c1f 0x22ee45788891175 0x232e321889908c1) (w 0x193a466c6b90c95 0x20941e4464f8d46 0x233e35c866c904b 0x14ca284c4b90a11))) (q (q (w 0x192c1e448d187ce 0x11e246ac58f11a7 0x235e32285890ce6 0x14c246cc27d0a5d) (w 0x212c34f48db84fa 0x93a46ec51d10d2 0xca424c48df82ce 0x238e218846491c3)) (q (w 0x18ba472c2250fd1 0x21441d648e78d2a 0x217c1d648518c5e 0x219e1f2886691d3) (w 0x39a3efc4270fbd 0x23ae2058403084e 0xf8c3c548ed873e 0x6140d848ef8f2a)))) (q (q (q (w 0x23ce1cd840491e3 0x145231ac6ad0c69 0xe7c43748f5862a 0x11d442983a890df) (w 0x1e411848f78642 0x23ee19783c891f3 0x11d23ecc5750fb1 0xc8423a48fd900a)) (q (w 0x240603c83aa91ff 0x2072481c5350e49 0x165c017490582b2 0x242629e8708920f) (w 0x1c72485c4bb11fd 0x12e423b490d8a6a 0x244625d8476921f 0x120a489c2ad045d))) (q (q (w 0x2f248ac4cf02ce 0x2441f049178286 0x246e15682fe9233 0x247e384891d8286) (w 0xeb23dfc7bf0cf1 0x1d4118492180f2 0x249629d87149247 0x249e09d82d70605)) (q (w 0x24a616b809f04a1 0x24ae28187bb0d19 0xf8c388892d865e 0x140a497c3210e1a) (w 0x1a842c389318d22 0x1c8449ac5191267 0x13443378475125e 0x94a497c71d0976))))) (q (q (q (q (w 0x73c18249378136 0x26c1e7493983aa 0xbc3e885da9277 0x16962d280448fa3) (w 0x22e42b6493d8282 0x15e43f3493f899e 0xbe449f85028fcf 0xb2c16c87250a1a)) (q (w 0x161c3488663049e 0x1a742c786010d42 0x4824a0c4730a32 0x27406c843d05ae) (w 0xbc00380450282 0x15f42cb85770b4e 0x17742ef85750af2 0x7dc26a817d0bb6))) (q (q (w 0xc7c2868503039e 0x15438889410296 0x11cc0c786dd0d86 0x1a4434e858f0ba2) (w 0x36628c86a10b0e 0x48603a813f0171 0x165c2ea802f02ba 0x1be40be85db0aea)) (q (w 0x140c1f281cf03ee 0x23fc18f870d0a1a 0x1b7436180550296 0xc122bcc473031e) (w 0x15e4129457d8286 0x1a742c786010cde 0x171c35085870d22 0x15e628c86a70b16)))) (q (q (q (w 0x165c017813f127d 0xb2c02285a30aea 0x1be4392824f012e 0xf9426a84d309ae) (w 0x23fc18f870d0a06 0x11cc36e86c300aa 0x198c34e858f0c02 0x146435085870d22)) (q (w 0x1ac42bb45d1839e 0x24c2bbc0070bba 0x135c37c814b02fa 0x143428183e50ba2) (w 0x3642bc88ff0e1a 0x146435085870d22 0x63c33786dd0d86 0x22c1e040d988e6))) (q (q (w 0xe640a1846b081a 0x8c22bcc6f90062 0x165c0178075056e 0x25400385730aea) (w 0x1d636e86c300aa 0x1b41e7833f0175 0x165c2ba8573000e 0x1c4403a8121005e)) (q (w 0x192c33185c70af2 0x1c342c785870b16 0x1a84353815502b6 0x1be447f831f0d3a) (w 0x9b413985230e02 0x36438281850356 0x17402a831b08e6 0x1c7436e86c300c2))))))) (q (q (q (q (q (q (w 0x1c6433785f702a2 0x12ec23a4075925e 0x1d438e866f01b3 0x15ce337847480eb) (w 0x1c542a5842107d9 0xc8438645798a76 0x15cc2bc85d187c6 0x14a413f84cd0976)) (q (w 0x1d4390849b0366 0xd4019892f0e32 0x54438e806100ba 0x15ce41e85c280eb) (w 0x26c10d80bd0a1a 0x9022bcc2710e0a 0x89448445df8556 0x15e60a185788bef))) (q (q (w 0x90441ec2bf1211 0x1c742fb8579125f 0x11cc0ac870102a2 0x1be400d85d10e22) (w 0x1bf4190870d07d2 0x17dc497457980ea 0x250641e8246927f 0x16fa4a1c0d90e39)) (q (w 0x250a4a2c6010d72 0x9222bcc66f0af2 0x65405f4943811a 0x162c30d85c7060a) (w 0x148c35086a70b0e 0xc841d649478286 0x252e19184749293 0xaac4a344c18982)))) (q (q (q (w 0x1c742fb8240928f 0xb3430d82fe929b 0x88c35087050b0e 0x1ac0a182450a46) (w 0xaac15f89470e12 0x5643808151129a 0x1d437e85790e42 0x147c3e68250929b)) (q (w 0xafc3828709059a 0x33412480910152 0xeb24a7c05f00ba 0x1c34190894f00d6) (w 0x5444a686f907ca 0x1c840ac87010c82 0x253603a86fd0af2 0xf944a7c8ff0e19))) (q (q (w 0x254e0b8848492a3 0x2044aac0f908d5 0x28c2db85750b66 0x91c15582ff0236) (w 0x2fc05e806b00ca 0x1b0c12582230286 0x20600d87010dba 0xf024abc4b90aa1)) (q (w 0x91a4acc40d0636 0x204142495b8bee 0x162c30d86630b8e 0x148c35086a70b0e) (w 0x1be437e8721074a 0x91c11182848103 0x2f42db80a292bb 0x165c16881950aea))))) (q (q (q (q (w 0x92c01782ff060a 0x1bc03b87090286 0xaac4a382bf050a 0x162c30d85c712ba) (w 0x148c35086a70b0e 0x1c0436e86c300aa 0x20438684c10df2 0x5640ab8711129a)) (q (w 0x1c8403a86fd02a2 0x23438e866f0af2 0x1c444a680810062 0x1d437e81590af2) (w 0x20f42a8408182a2 0x12e423983a9081a 0x2041f289510e1a 0x19bc320871d0e22))) (q (q (w 0x1d437e81590e02 0x24bc06589408103 0xf140a883ef0bee 0x56441e8700832b) (w 0x1c040ca871c87df 0x20403a86fd02b2 0xb3412840818af2 0x2e22bac09b032b)) (q (w 0x13342a845798286 0x2041da80350066 0x165e18f84748103 0x54438e808112b5) (w 0x1d437e81590e02 0x1c7403a86fd07de 0x902040c85d00eb 0x1c621f7c2710446)))) (q (q (q (w 0x6cc0b3849b0fb6 0x16de030805d0356 0x24922e3c321068d 0x1c44392856b0896) (w 0x93c04d82cb05b2 0x1c1437c816704a6 0x1bf413a827f035a 0x544030805d02b2)) (q (w 0x91a2fbc52b0a52 0x2fc035883d857e 0x17040a881430036 0x9f437c827b0dfa) (w 0x1c842fb8701044a 0x1d42c286030102 0x1444123485d8e3a 0x2fc24a82ab00d6))) (q (q (w 0xd0c0a1832905f6 0x5c438887190ba2 0x26c0b381910326 0x1c241668251049e) (w 0x1bf438286f910ba 0x1c0413d827104fa 0x54438e852b0bee 0x18ac30c86030b82)) (q (w 0x20439080750b0a 0x56449f87008bef 0x1c842fb85b70dfa 0x1d42c2867b0102) (w 0x11da03ac71d02a2 0x11da2c3c5870ce2 0xafc04545b78cda 0x1c74018853d0e12)))))) (q (q (q (q (q (w 0x16362c686208bef 0x21522fbc0b50bed 0x1c72310c8ff0642 0x19bc23b48558976) (w 0x217628e869f0b0a 0x1c72492c14308d1 0x19cc23b49039206 0x24be1d586450b12)) (q (w 0x23249fc853075d 0xc42b7854f076a 0x250442e87209283 0x17dc05a80751206) (w 0x9ec29745f790aa 0x2506155855090ab 0x1a7c2c2866f1221 0xfa439089478a32))) (q (q (w 0x2546402881c929b 0x253438683211169 0x1c7403585f70df2 0x9d413345f780ea) (w 0x256e2108402929b 0x23c24aec8cd0be9 0x257e030805d04ea 0x19cc2c486450fe5)) (q (w 0x11824b1c40d12c3 0x108438a89658862 0x161433089630e1a 0x13342a5840d0cde) (w 0x24442928033006a 0x14124b1c0750e3a 0x225417849678436 0x25a60248047057e)))) (q (q (q (w 0x25ae25983170961 0x7124b6c8f5095d 0x15a42a6896b0522 0x8c24b5c0490066) (w 0x26c03c83cd12ba 0x163c32583cc92df 0x25ce018808e92e3 0x33c06b82590165)) (q (w 0x25d602f805d008e 0x2ba4bbc7c10799 0x26c1e64979808e 0x11c01880e892f7) (w 0xeac427823092fb 0x25fe28f8720909f 0x1c224c0c85f0755 0x18241284983855a))) (q (q (w 0x194c04d82cd0b16 0x2616466869c8b17 0x25da4c3c08f01ad 0x50c23249898122) (w 0xeac32085850cc2 0x564119498b80f2 0x163c32f8464931b 0x26c0a183cd0c96)) (q (w 0x66a4c7c6f90c97 0x226435049918436 0x50c28e84651133 0x1c7404089109327) (w 0xea24cac4710103 0xcbc19083c90fc2 0x1f8638c870d0e22 0x265e32986690c11))))) (q (q (q (q (w 0x12ba4ccc1770905 0x211440e499b88da 0x19f24cec159045e 0x268635d899f8d46) (w 0x1c52302c6a30c09 0x5c424149a38a6e 0x118444c8518934b 0x26a625c8474934f)) (q (w 0x26ae2c286410fe5 0x26be23089ad8cc2 0x26c6206870d085e 0x236a4d9c471095d) (w 0x233c30049b587ce 0x5c40ac824f08ee 0x26de0ac8476919f 0xa124dcc31b077d))) (q (q (w 0x219a4ddc281010e 0x133c2b449bd8152 0x120c4e0c2cb137f 0x270e3008679049e) (w 0x14124e2c96b0e39 0x27124e3c2cb137e 0x142c25c84bb099e 0x11824e2c56f0a1a)) (q (w 0x271434985890cca 0x1ac4dc45898436 0x162621785889373 0x15324e2c4710a29) (w 0x20444e149c98972 0x127c2964811832e 0x24442b49c38ade 0x272e02380ac90af)))) (q (q (q (w 0xf7c183808b077d 0x9fc13d82751396 0xf8c29885890dfa 0x16261cc80310ade) (w 0x272e12882cd0e11 0x269a4e6c66308c1 0x26c42c48721085e 0x13442404589881a)) (q (w 0x274624d86fc939f 0x11724e9c159045d 0x26c402580470842 0x275e13b80d493ab) (w 0x276602f805d0152 0x35a2c4c58913a9 0x89415149d5810e 0x277635c868c93b7))) (q (q (w 0x277e02380c10159 0x12c023842108b1 0x197a2c4c5891362 0x2441e649b1919a) (w 0x263a4f1c26513c3 0xfa44ea498f87d2 0x279602f805d04fa 0x124237847109f5)) (q (w 0xa7c20549e78096 0x27a628983590fae 0x1c724f5c09104a1 0x161433789e91216) (w 0x1084386851d0d3e 0x12740d645858b12 0x5c44f7c6fd13db 0x17401981650906)))))))) (q (q (q (q (q (q (q (w 0x163c33c871900c2 0x13a40c6851b0d3a 0x161407482a5038e 0x11c01980310a86) (w 0x15b426785470092 0x89411387050b12 0x279c28a45858e42 0x1614151897d07fa)) (q (w 0x16162a385890ada 0x16124f3c31b08e9 0x10c44c945858ade 0xe644ba87110df2) (w 0x269a4bac40d0766 0x27ce20689f18862 0x27d602380870159 0xf724fbc15108f1))) (q (q (w 0x25d44f9871113d6 0x146c34e858f0c02 0x163e38282cb0b12 0x15aa4bac6690ccd) (w 0x14dc39245858b0a 0x27e60a1846a93e7 0x1a8635086a30cc6 0x27ee37c840d0a46)) (q (w 0x194434a867f0901 0x27fe19789fd8792 0x246c3804a018e32 0xb9c138861f0e12) (w 0x263c33387050cd2 0xf8c388814308c6 0x13a44b144638596 0x118c500856f0a5e)))) (q (q (q (w 0x15bc2b3856b099e 0x10c44f983e30e22 0x27ec39083e30e22 0x118e2c4840d0df2) (w 0xfa438889f10e41 0x1034216846307ca 0x118e38a8031006a 0x93a2d3c5a70089)) (q (w 0x1532333c2511002 0x26ac34f49638556 0x265c128498f8a32 0x27ee04d897b05b2) (w 0xf6a42fc85f0751 0x23d425a4a018732 0x25a41648291051e 0xc42b7854d0ad6))) (q (q (w 0xcbc1a049698066 0x281634a86929407 0x33c37c4a078a16 0x1c542b789f29413) (w 0x1be413f86fc93e7 0xbfc17e81430436 0x2836502861c9417 0xaac5058a0f8a06)) (q (w 0x1c7426684bb0a9a 0xb2c019803509d2 0x19942354a0b899e 0x1be434981430d2a) (w 0x14c424f827f0a06 0x11c44b446938a5a 0x13ec26786930972 0x159c2b585311416))))) (q (q (q (q (w 0x268c39280490096 0x118c2c4840d13e6 0x25a615f82f08d27 0x19424d1c2290a29) (w 0x9744e249f38ffa 0x13442b6871d0b1e 0x1a5433f8481099e 0xca41ee851b0d4a)) (q (w 0x14dc392839907b6 0x118c38a86930e42 0xce438c425d8b12 0x118c1cc83db04ba) (w 0x27c4388425d8b12 0x1034349872104ba 0xc401a842d0e2a 0x118e190834084bb))) (q (q (w 0x18bc1ed858f8652 0x1c3428c86a50d2a 0x162412e839f0842 0x1a4e27485668cff) (w 0x27c619c80ad07c1 0x282e113835911d9 0x89c0734a118a2a 0xd02509c0470062)) (q (w 0x20d61908519106a 0x28461cf80471421 0x1c7428a82271211 0x1ad433789951422) (w 0xe7c33f85190d3e 0x1c32484c58904ba 0x39a41ac329106a 0x118a4cac0470062)))) (q (q (q (w 0x202317c6950c5e 0x284602388ed06b2 0x1c922c2c5890b09 0x944165858505b2) (w 0x1ae433786011422 0x146434f869d0d6a 0x24448487050cfe 0x162412e839f07c2)) (q (w 0x11c438e4601906a 0x180233fc5350cdf 0x1806388825d0842 0x12ba12fc25f0a29) (w 0x188c305483586b2 0x18b6351862c8c17 0x181a484c21b0605 0x944194870d0c5e))) (q (q (w 0x102a508c7050122 0xb645084a15861e 0xf6c1ee84210e0a 0x162412e8711073e) (w 0x284c50a4a118e4a 0x170e35185c2942f 0x285c28a84711205 0x9741cf8a1107b6)) (q (w 0xf6a508c7110b12 0x28661cf8a178626 0x286e12e87110b12 0x286c28a829b1429) (w 0x15ac298825905e2 0xf741ed8a110ade 0xe7c2c48049008e 0x1804390825d0e22)))))) (q (q (q (q (q (w 0x240c27f84b69423 0xa6c14f85850672 0x1454187840b132a 0xe7c2c480490096) (w 0x1616189825d0e22 0x1c0413882bf0485 0x1a5432283af00f2 0x174403a84790ce6)) (q (w 0x2b4046831711da 0xc4206851108e2 0x1be4210870d008e 0x16141f08a1107ce) (w 0x1804390825d073e 0x11e2339c7110b12 0x103403a85d1127e 0x88c38080791416))) (q (q (w 0x16141f08047015a 0xe7c33985150b12 0x1c8450883e70df2 0x108438687110c02) (w 0xe8c28a458584ba 0x180635186708ba3 0x11d2338c2270a29 0x23dc386467390a6)) (q (w 0x103438e84bb0842 0x10ec230469584ba 0x1a4a481c72511db 0x1ad433089030ade) (w 0x1c3419083a90c82 0x9742c4840d0842 0x190a320c6950b0a 0x89c13546438d46)))) (q (q (q (w 0x13642b387248d2b 0x86c2864903899e 0x1f824cac4b9127f 0x10ec2068421078a) (w 0x1c94320825d0b0a 0x282e0a182fe8fc3 0x1612508c4c708ed 0x190438c8903118e)) (q (w 0x16163f0856f0b12 0x1c342c289ab0cf5 0x161612e840d0842 0xd04320c84d0751) (w 0x213619787e18642 0x1a7435c832f11a5 0x234e21d86b98a32 0xea2481c98f0e19))) (q (q (w 0xb2c2b648d791ae 0x287623885d09437 0x240c3904a1f8446 0x10342c2825d0842) (w 0x16a434485bc84bb 0x8ba2d4c0450142 0x10344c745bd856a 0x242616589089207)) (q (w 0xcbc24088c908e9 0x2886422822e9193 0x1de22d1c6ad0b45 0x3fc2044a238a7a) (w 0x289e09783e0944b 0x28a60ac8a21136d 0x15aa515c53d0f21 0x1bf2516c2ef08aa))))) (q (q (q (q (w 0xf8c1de4a299452 0xbb40294a2f8732 0x28ce07f80e69463 0x56451ac32111ad) (w 0x28e618783e0946f 0x28ee095812f0816 0x120251ec2e90ad1 0x18c631886690d02)) (q (w 0x1da251fc53f0f31 0xb341274a418a76 0x904084808c9487 0x4cc1794a45848a) (w 0xe401d82c8948f 0x292e21c84689493 0x293621584290079 0x293e09781331035))) (q (q (w 0x7b407f880f0079 0x153c4798a518806 0x1332529c39b0842 0x98a52ac039006e) (w 0x64423b4a57830a 0x1896356862494b3 0x296e02285a30b21 0xf324b8c9710d39)) (q (w 0xd5418c4a5d8876 0x298629b878294bf 0x140c33cc9dd0cf1 0x298e1cf851493bb) (w 0x1e1a532c44b0ad9 0x29a63c18a678a76 0x1242535c2250541 0x23a536c4cf0652)))) (q (q (q (w 0x12ec3c34a6f81fa 0x29ce0e182a094e3 0x94a460c8c10541 0xf4253ac1670122) (w 0x29de04d8253132e 0x15ac267842f13fd 0x29ee10a81b294f3 0xcbc351867d0901)) (q (w 0xbc32e859e8cfb 0x29f64ab850c8b3f 0x93a53fc0f90461 0x71a540c1fd03f6) (w 0x168c0224a8383c2 0x2a160e082a08b47 0x1e1a543c7b90a99 0x4b41514a898a6a))) (q (q (w 0x2a3608082a29517 0x17e2342c6b50d09 0x11b424c45f98d46 0x11b427584ae8d47) (w 0x89c52b4a8f86ae 0x2a4e0ed821e9523 0x51254ac15f038d 0x18410f414580be)) (q (w 0x52602f8148843f 0x8820a3c05f028d 0x18c1cb422180c2 0x18e0318394872f) (w 0x27621cac49b12bd 0x184549495f87ce 0x2a4e0ee816493b3 0x7203ec00b00f9))))))) (q (q (q (q (q (q (w 0x5c199401d8012 0x5fe00a817e8667 0x5f20bdc01502f5 0x4c050417d802a) (w 0x28e00980a28143 0x1fa0aec00d02b9 0x89443a400b8016 0x21d626888c680ff)) (q (w 0x1ed24b5c56f12d5 0x4c40047b5802a 0x15ee2bd80069003 0x1a2bfc57f000d) (w 0x167401740078b02 0x166e2cd802e8b03 0x112017c5a1005d 0x16c403440458b56))) (q (q (w 0x1a62d780688b3b 0xd9a0a7c5d3029d 0x1acc2a043678c7a 0x16ae35585408b43) (w 0x194a2a0c6af0a81 0x188c2e445af8cd2 0x1676311859c8b63 0x1a22e4c6b50c19)) (q (w 0x1ad40a740698d6a 0xd9e35a8366829f 0x17ba2e9c6ad0bb5 0x1ab42d545db8d5a) (w 0x175e35885d68b57 0x18da2f7c6b10be1 0x1ac432b45f18d62 0x150635885408c1b)))) (q (q (q (w 0x16d22cac69b0b29 0x1a6c2dd45b58d36 0x176634d85d88b77 0x15fa2bdc69b0af5) (w 0x1a242c0457f8d12 0x188e32e86388b03 0x1a022c65d0089 0x185401740078c2a)) (q (w 0x15c008801c805f 0x7fe0ff89d8803b 0xbf230ac3a113e1 0x5c431bc24f1106) (w 0x78425b4639859a 0xd6418c463d895e 0x195e16682fc8ca7 0x91412181e902c1))) (q (q (w 0x1ca413b87508cbb 0x1a2625084928cd3 0x1a6e1df810b0775 0x1aae399809b0ed1) (w 0x922010c05d0041 0x11bc24846ad82c2 0xf344cb82528d5f 0x1ace09880ae8d63)) (q (w 0x115a35ac39d1389 0x117a22bc45b009e 0x12241ef445b809a 0x1174026813109fe) (w 0x1dc24ecc4570722 0x27c63a787a312a6 0x39a54bc01b0689 0x24fc3934a99825a))))) (q (q (q (q (w 0xe0e1c180629537 0x2a7625b863d0389 0x3a254fc0510712 0x26c1e84aa1825a) (w 0x2a9618983de9547 0x2a9e229845500a5 0xefc554c30707bd 0x2ab60df84b29557)) (q (w 0x2abe3ca84310f39 0x2abc21a843b0f19 0x14e429b8776955f 0x274e15689d29563) (w 0x2ace3ac84310ead 0x2ad620c83230751 0x152a003c0070c4d 0x14fc3ce46278972))) (q (q (w 0x14ba55cc539156f 0x86c31c4abb84ee 0x1c5638a8052957b 0x166a55fc05908d1) (w 0x9dc2984ac18b6a 0x1662562c3e91587 0x86c17e4ac7897e 0x2b2e4d884609593)) (q (w 0x4342164acd8792 0x2b4646a869c959f 0x142a569c8bd0751 0x2a41324ad58436) (w 0x2b66208846095af 0x1eca56dc3e50775 0xf7256ec16f02d6 0xe641f28adf8152)))) (q (q (q (w 0x11e44dc823295c3 0x1dc24dcc889111e 0x15f432b873b04ee 0x26e60ac89b895c7) (w 0x2b9638b86ef0b49 0x1fca573c3e30a59 0x10642304ae9881e 0x2bb632183a895d7)) (q (w 0x1712577c8450465 0x10642cc45c591ce 0xc245124af18836 0x10841e08371007a) (w 0x1022512c1ed0736 0x42401e880f1532 0x7b41cd8a53144a 0x2896210854f0a96))) (q (q (w 0x153c2a58a510809 0x2c2da85a694a3 0x2bce0ac847a94a7 0xd1a57ac4c50a05) (w 0x1ec1184af78036 0xbfa57dc2b315f3 0x8c257ec2ad0276 0x1e45058aff9126)) (q (w 0x2c0e190847a9603 0x1c1437c895f0e21 0x2c1e0398980960b 0x169c3d88af10af6) (w 0x2bc419183ae9613 0x2c2e2d187b1120e 0x2c360fb81fb032d 0x2c3e02b805b0339)))))) (q (q (q (q (q (w 0x1dc2561c3e71585 0xab45804b11859a 0x1a7c44789d29627 0x17940cb4b158a3a) (w 0x21960488864962f 0x17ec473801b0b8d 0xd0e19083428b8f 0x1ca258cc3290681)) (q (w 0xaac2a74b1b8286 0x2c7e03b80be963b 0x1d82590c4d90eb5 0xdfc1e44b238a72) (w 0xe7c1f38ade964b 0x2ca603283cc964f 0x1962560cac10015 0x10e43d84b2b8b02))) (q (q (w 0x1c040294b2d823e 0x2cc60b887ce965f 0x248a599c01d0689 0xacc53f49238566) (w 0x5c00883448567 0x6c199834494ff 0x2cde07e808a966b 0x5459cc1590331)) (q (w 0x61c24c4b3b8022 0x2cfe0968408967b 0x23825a0cb370811 0x12f428148e182ce) (w 0x118407a84689687 0x2d1e169891c968b 0x106c5a4c07b0755 0x2cfe59f84029697)))) (q (q (q (w 0x2b225a6c4c70a09 0xf9c4eb4b4f855a 0xf9c06a49d78152 0x239c53f4b518152) (w 0x18a25a9c3d10ca2 0xe6c5574b55919a 0xd942814b578732 0xe6c21083bc96b3)) (q (w 0x2d761f283bc96b7 0x2d7e0a080f908c9 0x11aa1b1c3630a05 0x1ea25b0c4610232) (w 0x2c5629c874f162a 0x19aa5b1cb550681 0x16542cd4b658b1a 0x2da626284c716cf))) (q (q (w 0x2d4413489e10f29 0x1dc439d81370596 0x2b8c17e801902ce 0x65c32b857d060a) (w 0x17a44668619033a 0x274c2fd85f5111e 0x1d3c10d82ad02b2 0x131c2cc8b2c93c3)) (q (w 0x2d442868795098a 0x1dc439d81370282 0x2b8c17e801903f2 0x65c32b857d060a) (w 0x28142f48619033a 0x5644e985fb111e 0x2c54156821b13c2 0x1d3c39186f50db6))))) (q (q (q (q (w 0xb4c50549e18a72 0x2c560b5848295c7 0x2c8a596c1430605 0x10541d449e193c2) (w 0x5c00983ce882b 0x2d460ac8b0e9647 0x24425b5c05b0a15 0xc3c257491182b2)) (q (w 0x17ec3fb891096db 0x2dc60f682c896df 0x6e25b9c5b10ca9 0x8c20a6c14d039a) (w 0x1e40dcc51d1006 0x200e02b8346839b 0x2a725bac31b0775 0x1b41184a9d8a22))) (q (q (w 0x61413a81ae96ef 0x9440fc825296f3 0xdf408f87b096f7 0x2dfe09480ac96fb) (w 0x2e0622984f30ad9 0x2e0e00b859916f9 0x1f4a5c2c27104c5 0xb9c15047d382aa)) (q (w 0x98c17280ae970f 0x168a5c4c2711042 0x2e2e1288b7b05ae 0x259c5c6c8890d1d) (w 0x2dd65ba8474971f 0xaa25c8c83f0a35 0x180a5c9c2a303be 0x24ea3f5c2510fd6)))) (q (q (q (w 0x38c2044b95865e 0x2e662078900972f 0xb0416183710079 0x2894210854f0a96) (w 0xf41b8854a9737 0x2e7616082c3149a 0xf25cfc53b0f4d 0x1eca5d0c2c5058e)) (q (w 0xbe412a4ba38662 0x16c4305819b017a 0x24ec32886550bd2 0x5c404d832f0036) (w 0x230e461834484ab 0xf3c49dc9f30909 0x2e96043824293e7 0x5125d3c15b08ed))) (q (q (w 0x13ac54e4127824e 0x2ea619187d4953b 0x15a212dc25b0931 0x136440a4bab89d2) (w 0x2b2e56588fa975b 0x35c06981230289 0x161c30d82fc975f 0x195a5d8c1590436)) (q (w 0x2bbc23d46578436 0x2ece10d819695df 0xf9c5dac27f0a61 0x211e0ac8846976f) (w 0x8ca5dcc9a90aa1 0x5122e3c1590b8e 0x2eee06b80d3014e 0x50c5dec87d05fd))))))))) (q (q (q (q (q (q (q (q (w 0x258e4b1822e977f 0x93a5e0c13f08d5 0x70c2584bc385b2 0x7ec0eb85a4978b) (w 0x16f60ad85bc978f 0x2f262cc811d0f61 0x2f2e10b8a810a09 0xeaa5e6c2930389)) (q (w 0xeaa5e7c0fb01ee 0x2f3c17f80f501e2 0x85c540850a81eb 0xc0c07982fc979f) (w 0x22ce26f88b281e7 0x15b257ec2d115f9 0x21cc28d4bd1885e 0x2f4e04f83cc90e7))) (q (q (w 0x18425eac8010799 0xe6c1e046118b02 0xf3a5ecc42117af 0xd024c2c51d130a) (w 0x62424c4bdb863e 0x171e03c85c697bb 0x14ca5efc43112f5 0x48c0594be18936)) (q (w 0x246e166891a97c7 0x1116222832b0791 0x12c257cc2b715f1 0x2d9c00e4be5840e) (w 0x2fa60e182a897cf 0x255615b89550461 0x125a5f5c0730b39 0x73c17e4bed8306)))) (q (q (q (w 0x2fc615a822f17df 0xa825f9c57702f9 0x180423c4bf585d2 0x2fe61558a0a97ef) (w 0x152c5fdc4b911fd 0x2ffe136826297fb 0x5ea600c1f305f9 0x52c11747d18fa2)) (q (w 0x30060fc8c009807 0x30160a180790171 0x15b2603c20d0315 0x80c10f4c0985ce) (w 0x100c1c884ae9817 0x2de624d8b78981b 0x1692607c4310799 0x189c23a4c118276))) (q (q (w 0x83c5f24c13881a 0x12e44b14be58316 0x3056055826a92c7 0xf2260bc44d07b9) (w 0x306e1978c198862 0xbf242dc15910b5 0x270610d89671382 0x2f1623684ed1789)) (q (w 0x8ca60ec09b0171 0x54c3ea4c1f82aa 0x308e23b8c2182ae 0x30960b78b0d0905) (w 0x1ec40cb81d30b31 0xdf41e64add95ba 0x309456e4c27879e 0x1f4a56ecc211846))))) (q (q (q (q (w 0xb742ae47d38646 0x10ec4fd4c23888e 0x91c13d81609853 0x13a424c4c2b8486) (w 0x4040744c2d88da 0x2f360ef8bcc985f 0x362618c31b11f9 0x1efc43a4c33900a)) (q (w 0x10242c4840a8f7f 0x2c7411845898a26 0x15441558304963b 0x2fa61ac4b90a02) (w 0x1a9c4438143067e 0xe741e04c378a46 0x30de18d8c3700d6 0xe6c1e484310e29))) (q (q (w 0x30e602480470096 0x169261dc2230d69 0x250417f4c3d8432 0x148c354858d187f) (w 0x6aa620c25d0286 0x174621c1ad0a56 0x27742414c4580c2 0x12da623c4b9099e)) (q (w 0x88c0e2847111ea 0x11c01982bf12d2 0xb9c1644c498092 0x634625c0330062) (w 0x126c02485691892 0xcc01a84cd0a9e 0x1c6462385850a4a 0x1e3a623c1670936)))) (q (q (q (w 0x2af43a94c498fe2 0x313639e875b0ea2 0x22a627c4d10eb9 0x106c2324c518212) (w 0x10644764c538282 0x315e37c805298ab 0x1ec62988bd0755 0x316604480e8917b)) (q (w 0x316e007800d08f5 0x124a62ec1310159 0xb1c2a74c5f8306 0x8945d24c618f72) (w 0xdcc086803c98c7 0xe641f183ba98cb 0x146c41f850498cf 0x126c424483f8436))) (q (q (w 0x31ae2c1868a98d3 0xaf615d82bd0079 0x232636c2250482 0x301c1324c6f8216) (w 0xafc5354c0784ce 0x31c604383bc94d7 0x3524bbc43b12ed 0x1e45044c738166)) (q (w 0x17c02e83ad00d6 0x12d414b85509413 0x11d418484b90812 0x1c741cd83bb0636) (w 0x14e429a87150e12 0x124023804b0a6e 0x1c64236890c98eb 0x54441e48d391a6)))))) (q (q (q (q (q (w 0x88c29c881d0e12 0x33c37c809b0e0a 0xeb4504806b0e02 0x24402f805d0642) (w 0x243463a870c921b 0x146434f88891096 0x234e469897704ba 0x31ca222c8cd0889)) (q (w 0x243602f805d008e 0x1ac0d68a75019d 0x174411823102a2 0x1a7c447806100be) (w 0x25de28d869d0f96 0xc842818b8d08e9 0x152c23884cc9413 0x31ce2b7872494eb))) (q (q (w 0xcc01a8a750cfe 0x11c42fb467f8b0a 0x97428783c10776 0xaac17e45f7861a) (w 0x29d625c85010aa2 0x11dc63bc47100e9 0x1c8428c869f1112 0x1cc3ea4c798cfe)) (q (w 0xea41d6836500f6 0x1b0c23981d702aa 0x1a7c42586dd00aa 0x1c842fb870d0a32) (w 0x74c17e4c7b8cfe 0x1c8463d882298fb 0x12e42a882ab0cfe 0x14f43374c7b84ba)))) (q (q (q (w 0x12e42a882bf0e12 0x31ec3808c7904ba 0x7ec5e4466f98f2 0x12141e78bdb01f2) (w 0x75c1d483ad0902 0x23fc190832f11f6 0x1ff44668827103a 0x1a74444884b11ce)) (q (w 0x1c4428c869f0d4a 0x1c3436e80550d86 0x31e633f87210bee 0xf6a63dc31307c1) (w 0x222440e831318ee 0x1c3428785190d3e 0x31e433f87210bee 0x143c50b4c77885e))) (q (q (w 0x112c38a4a1798f2 0x2b8c4c98725081e 0x73438082bf0e12 0x124023804b0df2) (w 0x1aa42c68c7718f2 0x1c842fb870d0a32 0x272a571c2ab0cfe 0x12744bb49cb857e)) (q (w 0x272c59781590dfa 0xaac57180a90e0a 0xf7c25c80910aa2 0x1f2c189881d11fe) (w 0x146434f869d1112 0x143c02480470096 0x11f42fb870d04ba 0x285c63c867f0e42))))) (q (q (q (q (w 0x11bc38c45f78cde 0x298c38a45f78bee 0x19be38482270a6e 0x126424881a50941) (w 0x25de17988708cff 0x1c140b3832914ed 0x126c1ca8c450922 0x271c17e49cb8bee)) (q (w 0x285e1278704938f 0x100a53bc1c5096d 0xb643fa4ae386b2 0x31e61c0850298ef) (w 0x2c9243cc01b10f1 0x111c1e64b258702 0x235431440998132 0x30f246ac32f088f))) (q (q (w 0x1543618c3d842e 0xc44c34c7f8dba 0x12824c3c05f00ba 0x320624c8491030a) (w 0x1c02641c1fb0f61 0x32160358231010e 0x321e24d818d0355 0x277c4fa853302ca)) (q (w 0xf8c517830707be 0x1240198c670732 0x277e2c2806100ba 0x24324fac65f08d1) (w 0x30a437c83e904fe 0x243638289df0e22 0x31fc2d184e10a15 0x4ec00e832b0b22)))) (q (q (q (w 0x11a462a83470682 0x1a3430b862901ea 0x1b7402a863f0cbe 0x126c24849df8876) (w 0xf2426787190652 0x2104466855d11f6 0xc844ef843b0bee 0x63c38282d9016a)) (q (w 0x277e486870d0e22 0x10ec4ef89fb0df1 0x12424efc7050e22 0x136438c849b0672) (w 0xb642fb855d099e 0x1afc4ba846893f7 0xf824fdc14313f6 0xc841a0832913d6))) (q (q (w 0x1c14302862d18ff 0x2bc42354c89873e 0xc0c0e882170f62 0x322430d866305fe) (w 0x10fc22084350e2a 0x12c0a189fb085e 0x15402480470d86 0x1c3438282d90dba)) (q (w 0x7124fdc9df121a 0x32262588551057e 0x282425c84bb0e3a 0x126c38c84ff09b2) (w 0x9fc1f389871092 0x1c344ef89fb0df2 0xcc0258585121a 0x24362a985f70092))))))) (q (q (q (q (q (q (w 0x1fcc263841b0b31 0xccc26c893515ea 0x742c885930c4a 0x1b0c19083470682) (w 0x281434f884b00aa 0x210445986a511ce 0x63c1e2851b0d3a 0x1c441f588d2930f)) (q (w 0x234e39083a5130e 0x10ec1e488e11785 0xf9463a48e18bee 0x1c6412e88e10e22) (w 0x1be42fb84cf09b2 0x1c441f283dc91c3 0x244217843b16ae 0x1c3447082510aba))) (q (q (w 0xb642a986f911a6 0x1f2c420869f1112 0x1c8428d869d119a 0xaac12e854e91a7) (w 0x1634469814305fe 0x1c842b8851b0d52 0x1c1416c8553121a 0x23860b38bc291a7)) (q (w 0x6b40d8827b02c9 0x2436030805d0066 0x22244c3c68f0a19 0x86c25c847713bf) (w 0x174263ac6fd13f7 0x31d425885510526 0x2cbc29c81590e12 0x12402385f70096)))) (q (q (q (w 0xa4e12e88d30dfa 0x14e438482250ba1 0x17dc269871d0526 0x12c29b8715099e) (w 0x1ec2149c0470092 0x5640b682b90c1e 0x11dc5e188b302ae 0x14e430086051082)) (q (w 0x12e428286910d1a 0xbf409d82ab0aa2 0x1b7402a80f30606 0xa4c12e870505b2) (w 0x174646986fd0436 0x86c2e88a070c39 0xa4e14988d30dfa 0x120c341860b1785))) (q (q (w 0x131c48345d182e2 0x234e1138a628c1f 0x10ec38487150e22 0x31d62ae85390a6e) (w 0x17dc02480470096 0x88c4f087089917 0x12e44b34c8d844e 0xaac5644c8f8aa2)) (q (w 0x1af4502825d191e 0xa4c64586c10b1a 0x323e0a882409917 0xcc648c1610481) (w 0x1a744208c749927 0x1bf41ca87210a32 0x124023804b1916 0x19ba63ac2930bee))))) (q (q (q (q (w 0x124023804b0a72 0x103c232466f8bee 0xe6438a870d086a 0x124023804b073e) (w 0x2e161118b849917 0xa4a64ac5f70ce1 0x19f435d466f8cde 0x19bc388843b0aba)) (q (w 0x322a63acc750e32 0x322e3888b050286 0x14dc64bc3a30e29 0x145402480470096) (w 0x1c2414982270bee 0x145263acc7505a6 0xca46404c99873a 0x233421d85f70792))) (q (q (w 0x31d426785190d3a 0x1662640c7210526 0x10fc2344c9b81f6 0x32043378710993b) (w 0x32061b2846a8cdf 0x74e0e981d90609 0x31d264fc32310bd 0x19bc38c8ca189b2)) (q (w 0x32662fb8c988cdf 0x2441e6882d0c99 0x2cbc4b98159019a 0x17402480470096) (w 0x20b6386832100be 0x314c62a84c71821 0x2814331850d08d2 0x15436186510c9e)))) (q (q (q (w 0x138426f843b0dba 0x326438686fd0436 0x1c642a98395191a 0x31d433782931942) (w 0xbcc15f8c929823 0x30441e6809110e2 0x10ec0248047105a 0x323413b8c990dfa)) (q (w 0x19bc6508719072a 0x1c62416c5530526 0x1432608c39509b2 0x28140ce8af708e6) (w 0x198c33285e70c5a 0x6c0a1821b08d2 0x1be421d86fd191b 0x3044149482d905a))) (q (q (w 0x20b6416866f18ea 0x24464a89770e01 0x2fc05e8c8b00f2 0x18cc47385b10cca) (w 0x50c2a98049008e 0x92c337882d160a 0x6c1908af70526 0x92c337882d160a)) (q (w 0x14524bbc70d0526 0x28bc0458b058446 0xc437e89770732 0x1c444af85850bee) (w 0x30443378293105a 0xa4e1498c750cde 0xef2337c9a10ab9 0x54442e482d873a)))))) (q (q (q (q (q (w 0xe744f383c092bf 0x26862b7852c92ef 0xbfc03582ab0485 0x1aa4443858d0172) (w 0xb2c28e81430d4e 0x2164136809104c6 0xb9c48f485982ce 0xe7c64a491f8596)) (q (w 0xaac15180e9015e 0xc448e82ff0e12 0x247c0a180b5008e 0x1662608c2930e4a) (w 0xdf449c834106c6 0xb8402289130702 0x20c43098469023e 0x7e40bf85dd0bc2))) (q (q (w 0x9ac04881211822 0x221c4ba858d123e 0x1aa44478a0511ce 0x148c34f86a50d4e) (w 0x1b7402a86c30286 0x1c94125816708fa 0x1bf442c8b2f0526 0x5fe0258049008e)) (q (w 0x300c600857702f5 0x1aa4447858d16ee 0x1c24156851d0d3e 0x5fc1118227165e) (w 0x12402386c30096 0x1c220bfc24b0dba 0x88c1138b2f13a6 0xb8602480470096)))) (q (q (q (w 0x244170890904d5 0x223c443858d017a 0x148c34f86a70d52 0x5fc00d81670286) (w 0x323421787c682ff 0xe5437e82930e4a 0x20b2170c17f0e42 0x674386806b00ea)) (q (w 0x170c2f3890b017e 0x86c28586910c02 0xb8426784e90e3a 0xe5437e81430036) (w 0xa4c392817f0e42 0x1ac5eb407584ba 0x26c60780bb0e2a 0xc6c3908c670e22))) (q (q (w 0x242c57b851d0e1a 0x170c316864f1102 0x124023804b0c02 0x126c48640bb8036) (w 0x2ec28e86fd0e42 0x12ec28186911102 0x97426784e90e3a 0x1c9403a870502ce)) (q (w 0x274439040758526 0x22041a2851d0036 0x126419484930c5a 0x2ee0b385f700ea) (w 0x1c7425d8a590a19 0x6c1a2862b1112 0x126c49f86fc82ff 0xb860b385f70926))))) (q (q (q (q (w 0xa4c39284b912d5 0x126c37e817f05c2 0x1d424c83290926 0x2ec34881670bee) (w 0x1a1c64d82fe82ff 0x31e42b684e70596 0x864234846b085e 0x11f402a86c30286)) (q (w 0xb8628687250946 0xb821cacc6b09cd 0x7ec30d8341063e 0x147435288e7126a) (w 0x17dc03a84990652 0x1a440bf872102ce 0x15de14980bb0cc6 0x2db2309c14b08ed))) (q (q (w 0x1d424c85770972 0x25522bbc1670bee 0x175c2cc815d027e 0x73c0fd817d0bba) (w 0x251c49a850d0c26 0xc7c2bb871d0976 0x222444788e70682 0x14740c7869f0d4a)) (q (w 0x1a440bf87210942 0x15436180bb0cc6 0x1264194849308fa 0x1d60b385f700ea) (w 0x2ee1cc8c390e21 0x31045ed82e10999 0xd40c284990652 0x163447385f70066)))) (q (q (q (w 0x85c49f86fd0d52 0x133c2b682cb0a1a 0x1c943528a050a06 0x25d4234842f0526) (w 0x285c0a185230d4e 0x140c267856d0596 0x2814149872500ea 0x10bc34e87cb0d4a)) (q (w 0x148c353897508d2 0xb2c61f417f8286 0x12ec38e84e90ada 0x11a4217817f0972) (w 0x1a9c35489750b1a 0x1c9412e81430a46 0x7f45c1417f8526 0x142c07b831f03b2))) (q (q (w 0xd142be8b2d0a1a 0x187434880bf15ee 0x17a42f388871056 0x86c646819b0bd6) (w 0x50c02a86c30036 0x67c4e5871085c3 0x124c248842f07aa 0x152c26684e90ace)) (q (w 0xd42b7852d0a5e 0xa4c39285f70066 0xb8437e849b04ba 0x1d60bf872100ea) (w 0x5fe11182710cb9 0x25220cfc40f1301 0x146434f884b00f2 0x12e464442e18e1a)))))))) (q (q (q (q (q (q (q (w 0xcc48588ff0e3a 0x1c0412e85f70092 0x11aa170c70d05c2 0x30046208b830836) (w 0x1544155814308d2 0x1b0c4a784b9098e 0x1a9c4ba825d00aa 0x120c38686a90b1a)) (q (w 0x133c57a87fd0902 0x14643528a0505c2 0x28a170c0750e32 0x2e8c09085bb049a) (w 0xdf408f8b830b4e 0x50c2348c011416 0x15441558b771806 0x15436184b9098e))) (q (q (w 0x1a7c447825d0dba 0x16343538975110e 0x1ff424084830d52 0x14643528a0515ea) (w 0x281428180750e32 0x27b2051c5190d4a 0x145c030805d02ce 0x30dc242437d80ea)) (q (w 0x11d437e815106fa 0x1ff412e89b708ee 0x1d438c85190d4a 0x1240238b2f05c2) (w 0x50c61a437d8096 0x12c59780a306fa 0x163412e8049008e 0x27ba051c5190d52)))) (q (q (q (w 0xf0403580bf0326 0x30dc24280bb02ce 0x11dc23a81510636 0x18402e8143186a) (w 0x1a943fe851704ba 0x1a9c443869d119a 0x1c6428c86a90b1a 0x11d205dc2e100ea)) (q (w 0x88c5ff4193986e 0xb2c16686fd0e0a 0xc1417f87090436 0x12e42a882ab057e) (w 0x120c24081670326 0xb8405181430176 0x163435287fd04ba 0x1d438c85190d52))) (q (q (w 0x2ee1e989788147 0x2ec4108c47180d 0x9c444a85150a5e 0x1d405a85f70446) (w 0x140a05dc2930e4a 0x133c5074193940a 0x25a4166856905fe 0xafc38480bb0e0a)) (q (w 0xaac25c8049008e 0x9742b7854b0a9e 0x2ee0a182930e4a 0x14bc2988c470355) (w 0x632170c06100ba 0x20b21bec0750092 0x3114190870d0116 0x9d41be43d38062))))) (q (q (q (q (w 0x1bf40a882e107a6 0x2cbc4db847708ea 0x1c9402480470096 0x2ec25c80b50526) (w 0x28c390856f0a96 0x28e149872504ba 0x25fa1bec2250a29 0x1a9414987250ade)) (q (w 0x2a8a1e9c0a30fee 0x1c3451787111746 0xb5c118806b00f2 0x55417082750e0a) (w 0x1b7402a86c302a2 0x1d438c82930e4a 0x2ddc1e9866d119a 0x1bf405186770bfe))) (q (q (w 0x12c597822f02b2 0x7d42ff8049008e 0xb2c2b5842f060a 0x152c2a782ab05fe) (w 0x19dc2c6814304ba 0x1fdc35285190e42 0xf4c14987250146 0x1a9428c87210176)) (q (w 0xea203ac0a30fee 0x28e00e859315e2 0x2ee402825d17f9 0xc6c1ce8c850781) (w 0x1a7c444888f08ea 0x1be405d870d0a46 0xaac2a584b900ea 0x2ee12e87210a9e)))) (q (q (q (w 0xea20fac59f0b41 0xe6405943d39096 0x16ee1cf883a8aef 0x21c12345dd8122) (w 0x12e412e8b748d0f 0xe6c4be82a2900b 0x9742a888050a26 0xa6418484b6900b)) (q (w 0x15841ce83bb0a2a 0x154426685f7100a 0xa4c392803504ba 0x25da01ac0330176) (w 0x97403a86f90196 0xd405dc69f1112 0x222412e85510972 0xd639085190d3e))) (q (q (w 0x11c1de8577019d 0x722bbc05f00ba 0xd1c195880594b6 0x2f3c05d84730682) (w 0x15dc1f287111252 0xd41558823190a 0x1d437c86dd00aa 0x281434f888f04ba)) (q (w 0x1a743e586a511ce 0xa040c787210a32 0x7201ac24b0456 0xc841a388ff16d2) (w 0x222403a80550d86 0x2ee35288e70d3e 0x63c01a870d15f2 0x1a7c447822b0502)))))) (q (q (q (q (q (w 0xd612587210a32 0x1542140c6110571 0xafc37e82b9932a 0x1be401a870104f2) (w 0x1a94502825d00ea 0x2e8a01ac7210a32 0x13a438c8c2502d6 0x10bc21e80730ada)) (q (w 0x1c341e6898d079e 0x1c44607871516b6 0x24406080a9018e 0x65c38e816704d6) (w 0x1bf40ac821b1222 0x9cc11382e7165e 0x12c01a870504de 0x15402480470d86))) (q (q (w 0x222403a86f90dba 0x1ff42f4869f111e 0x146434e88cd0d4a 0xd639082930e4a) (w 0x9cc59789d30df9 0x124023804b04de 0xae20b5c0750df2 0x1a9450286570556)) (q (w 0x15de38286a90b1a 0x12742e9847d02f9 0x2ec03a800b0b66 0x30040a081ad00ca) (w 0x246c0a881550462 0x9e45978913055a 0x9440b385770dfa 0x5ac38282cd049e)))) (q (q (q (w 0x11c02580350e12 0x1be4030805d0092 0x1a7c447825d00ea 0x1aa42c6869d0f96) (w 0x1542005c7210a32 0x1c0411f8035921e 0x6ac06681511226 0x93c12881670122)) (q (w 0x18402f805d059a 0x222412e80750df2 0x1a743e5869f111e 0x2ee390800b0a32) (w 0x154201ac2bf0069 0x97401a416b857e 0x1c8428c869f1112 0x6ac0b2803582a2))) (q (q (w 0x2c030805d0066 0x29f22bbc0bb0e12 0x1ac11882ab05ee 0x1741298091019a) (w 0x97403a86f900be 0x1a94502869f111e 0x2c28c869d0f96 0x16ce2bb81670e42)) (q (w 0xafc11280350481 0x1c2400585b30e02 0x15dc0b3824f0176 0x1c8428c869d0f96) (w 0x281412e82b8806b 0x86c17e82ab0d4a 0x1aa42c680350dfa 0x2ca05dc7210a32))))) (q (q (q (q (w 0x35c274849907b2 0x5c40358719019a 0x65c119871d02ce 0x17402381591222) (w 0x1d437c85f700be 0x17a434f888f1112 0x92c00585190d4a 0xd437e821b0e42)) (q (w 0x324215cc2930e4a 0xae438082bf044a 0xd405d82cd0e12 0x90201ac00b0066) (w 0x222412e85510f92 0x1c8400585190d3e 0x2ee01a87050446 0x2a43888c0f192d))) (q (q (w 0x8fc066809104bb 0x17402480470096 0x146434e88cd00be 0x1d437c87210016) (w 0x1c142fb82230a2a 0x1c3205dc0bb006a 0x91403580871292 0x1d437c82230176)) (q (w 0x1c8428c869f1096 0x2ee01a87050016 0x8c215cc3b112e5 0x303a1d8c2271306) (w 0x35438a87110122 0x25cc15c839b0732 0x17403583b10a2a 0x1d437c85f700be)))) (q (q (q (w 0x1a74466869f111e 0xd4382800b0a32 0x12402380bb165e 0x1c1205dc7210096) (w 0x334048803504ba 0x1c8428c869d119a 0x2c02f805d0176 0x12402580750df2)) (q (w 0xd642c4425d808e 0x1c5412e85151426 0x2a40408711181e 0x2ec06680d70122) (w 0x17402480470096 0x1d437c85f700be 0x1a74466869f1112 0x1c1400587210a32))) (q (q (w 0xa4c639400b806a 0xb242a780358016 0xcc0188223044e 0x6ca018c00b0b0a) (w 0x174024827f190e 0x2c03a86f900c2 0xc401981651452 0x12c0248047165e)) (q (w 0x153c155854b0972 0x161414987250ade 0xf9c05940338016 0x17402380cd01ae) (w 0xcc13e803100be 0xc603a86f90016 0x2c4f286210e19 0xc403580750df2))))))) (q (q (q (q (q (w 0xc411c89570066 0xc600585850066 0x161425c80350a95 0x281449f40338016) (w 0xb8432286fd006b 0xcc035823f075a 0x161413e854b0a9e 0x1c944f2870d0642)) (q (w 0x2c03a86f90526 0x7410c8b6680c3 0x24fc28684190836 0x20ac34783a9068e) (w 0x2c0c33a88890c8e 0xc84030824502a2 0x1b0c13e89e50e1a 0xcc03a86f900aa))) (q (q (w 0x98a02ac0310016 0xf9c62380b31896 0x9fc298852f019a 0x1be402f805d008e) (w 0x152c018854f00ea 0xa4c392800b0b0a 0x186c34889c080bb 0x17437e81590b0e)) (q (w 0x16142a782ab0066 0x2cbc00582930e4a 0x12c024804700aa 0x1bf41658bb080bb) (w 0x14c422c827f0ad6 0x25cc15c839b0732 0x12c02a8b2f00ba 0x1d437c8049008e)))) (q (q (q (w 0xc42fb85150066 0x1c942c2854f0556 0x2c2b7800b0526 0x2182005c2930e4a) (w 0x88c522403182ce 0x2a413782668067 0xb9c13140478446 0xe6428a4049844e)) (q (w 0x15644f88ec8097 0xd0202ec13b1279 0x192202fc32f0c62 0x18642be40618b62) (w 0x227203ac21b111e 0x2c02940818016 0x2ee10381c480a7 0x2df211fc227170d))) (q (q (w 0x143c552425d802e 0xae61c88a9e8527 0x2aaa164c6d515c9 0x89c5c442e1873a) (w 0xf6626889fe8763 0x1f4a2bbc0171745 0x346104585801a 0x13dc02884f88b13)) (q (w 0x2c07e803c89ef 0x130e2618ba689f3 0x14a2d9c00b154d 0x4bc40c45f7841e) (w 0x188610884fa8c23 0xcbc1908b6311f5 0x195e27885688c63 0x114e22984ef0acd))))) (q (q (q (q (w 0x98a32bc2ed0cad 0x313c3ad46c38302 0x1be60ac87408dbb 0x1d4a37ec3211191) (w 0x14ec3ae47018a72 0x1c2629b87588e0b 0x1d82386c12b0809 0x4cc38647118a6e)) (q (w 0x1c6622087b08e1b 0x39a38ec5350ec1 0x13d42b647218252 0x1c406d859c8e4b) (w 0x71a038c5990fce 0x10ec47d40db86aa 0x90a1aac6810b5e 0xafc543854f0216))) (q (q (w 0x31842a5459d8016 0x2e8454347c98016 0x1f4e0058425084e 0x544138885d0f35) (w 0x1f9e11182470486 0x1c4c2c480650329 0x1eca411c53f0dda 0x94463c8613023a)) (q (w 0x2f2c4c9806f049e 0x1d1c13c8733059a 0x28143e583ab1046 0xc8c12488891096) (w 0x54434f86a50d3a 0x1c4c42e851910be 0x20ee29f86ed0da6 0x11dc1d583231045)))) (q (q (q (w 0x1804321860507a6 0x86c596861b0c32 0x9ec3998747059a 0x28d2411c53f04fa) (w 0x1e6c411824902a2 0x10343f387691076 0x153408580ef0972 0x1f4c543842b0f06)) (q (w 0x1f9e005853f0f92 0x11c425a82090389 0x2b2c3c648238512 0x1e5c278871508aa) (w 0x2eac2b4842f0722 0xdac20688230ad6 0x1f9c16285491742 0x1f243e98ab90a7e))) (q (q (w 0xb3433347e78016 0x20ee10c8b4c9047 0x71242cc8db0e59 0x218625a84af0416) (w 0x2e8415f836b08e2 0x2c3e4854d058a 0x12e420688f6912b 0x22543dc842b0ee6)) (q (w 0x1f9e00587e70f92 0x1dbc3c987f50e71 0x1a9433687cb0a3e 0x14c22984770fee) (w 0x227616584b905d6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1472695771055833092),(5,145),(14,145138219417609),(16,1376393),(23,15089778950057228369924),(24,1044962122310475815),(25,7822248250201748045976),(26,28522151977),(34,14942214005766452543494),(35,968374537346662553),(36,1148520721666203814),(37,124259244089522),(41,13825851550),(42,210565000298583),(46,193141617416390632146481496068),(47,60480052453444),(48,2793753),(49,1712334),(52,1878015339741216787),(56,589434359556551353740463889359709640114180),(58,169878573359129),(62,10182836931263069331474),(63,104466155479194),(64,113262516822174),(76,1540300897387798553),(80,10256632915856673923090),(81,6896229735601608885873161007079428),(93,102266125508775),(108,23891632196),(109,932356734974263467),(121,175926021586973),(122,1531399800871174173),(144,1261037034668236822),(147,14966595740),(162,10805821596),(163,10805821592),(164,10805805208),(166,1342130966160039973),(167,1878024136908111907),(174,10773132750418941878306),(181,129757137559733),(189,10846928735012546469922),(190,10847144907794660253730),(191,1121496924677275796),(201,28522168428),(202,170428262178838),(207,66526561083412),(220,66524480446484),(230,544982288182976537),(233,175929175679008),(250,2555846080552074081696962081587204),(255,1450155),(271,11879694508),(272,11879694504),(287,1148521271623344298),(298,463918594066292761),(301,71939609680754869964038323),(302,14462675234789779685392),(303,1017928976788938903),(320,188185324230183448801647394820),(329,124809067028630),(345,1387159816480661533),(348,1058470172212977850),(350,918838240383246480),(356,569483248557709473859642834972),(368,972895731307430036),(409,1468229559387799623),(417,180325611782152),(426,197370860855383),(433,202317522116677),(435,15385070996816224927812),(446,124258908332213),(449,1827025),(458,2555858464789129534723152861593606),(459,1712332),(472,75263528319747961593839768),(489,229254349103172),(492,58830785069143),(503,1121499673590669476),(522,1531273906789916740),(545,1540287703517159503),(546,227057674674255),(547,180875971715142),(553,1153061708111732943),(555,139652943790294),(557,1144036915261587631),(561,22012403782),(608,195720251088973),(609,195720250826797),(635,139654017663206),(636,112161730027669),(644,202326045212720),(672,1769983929903431738),(697,3023129),(698,1396163717200535577),(699,2089303612203088261587729672962052),(700,153933305790484),(701,1787947744971767812),(702,175925887369241),(703,1805962143481249796),(704,14794631044877875544068),(705,15089787958356128956422),(706,210470662604424519479910858758),(707,28253716516),(708,22971103372340579086237702),(709,1544782504903761945),(710,3547457),(711,22013337685),(714,3252489),(715,23891640397),(716,14499483139698522718212),(717,14610163604140780027908),(718,9445791414468409204914),(719,14942204997467551956996),(720,1819523525804507194),(721,14351918195407746891782),(722,1582216129875072045039775274549252),(723,14610172612439680614406),(724,1582161660512826952449269436645382),(725,1751969531393949754),(726,11806163931544514986007),(727,3514711),(728,3547417),(729,140202699579566),(730,3252501),(731,27649736740),(733,1148538315932745878),(734,20669964333),(737,3449113),(738,2695449),(739,46732801286169),(740,3416379),(741,3186971),(744,572017632728244265),(745,3186983),(747,3219749),(748,3252517),(749,3186987),(750,1148538315932745751),(751,828761849185206333),(753,2548009),(755,3449129),(756,3481897),(758,3547433),(759,3219755),(760,3219787),(763,131405465313438),(764,3449141),(767,3547445),(768,3449189),(770,3449143),(773,3547447),(774,3219805),(775,14315164335341316472836),(776,1076469725167542416),(777,195720317820963),(778,8523395679380804190360),(784,1076488969238724799),(785,3318091),(786,3187015),(787,17181671533),(790,3449161),(791,28521963590),(792,56631157776469),(794,3187019),(795,279256165937184806),(796,3800299527601094262825),(798,1071985919098699949),(800,180875837481028),(801,3449173),(803,3514709),(805,423388948346626073),(807,3449175),(809,8670987648569892716740),(811,1153061708111470767),(814,828761849185239188),(819,6287802019077125167707374898692100),(820,9187311813598091051032),(823,1616862092597116990),(824,124258908332215),(825,22885007428),(828,3023207),(830,231454580465751),(831,9150657044280013013177),(834,3416427),(835,7859159751647963676825),(836,9150657044280012767398),(841,1153061708111864030),(842,855786745819873430),(845,972894631594852509),(848,25300795417),(849,1071985919434211494),(853,8043600154838470156311),(854,6936804533563573993620),(855,130857454854342),(856,423386197419933718),(857,122609909039255),(858,15772328114),(859,3137657),(860,66527366463575),(865,7010591510958326538409),(878,1053968768722395188),(892,837761893560393765),(894,495455339551580245),(896,102266662019124),(898,128654940790836),(900,119858848063540),(902,990912328639176863),(904,139650057068596),(906,981897980142665818),(908,118479416223113229988134918),(910,139650057199668),(912,102265051635863),(914,1148544913472209071),(981,8560329690579088072873),(982,7969961829224420925593),(983,130857723322565),(984,14462598659850004201478),(985,193132550029958606017521565700),(986,255039224175588326885526994948),(987,8338914725097725542596),(988,130307899752592),(989,227056533954630),(990,66527366266918),(991,66527634972759),(992,2809977),(993,66526762426438),(994,140204444598462),(995,140204444598494),(996,140753260740789),(997,3383607),(998,3088695),(999,66524614680614),(1000,12628761323979081256974991411682344964),(1001,1153050712055963829),(1002,188180185409898270404082974724),(1003,129758144454826),(1004,1751918947952803844),(1005,196819762864166),(1006,1067482316988178576),(1007,121510733119632),(1008,6174711878),(1009,1531274456545533971),(1010,229254349103124),(1011,140753260462261),(1012,129208120131762),(1013,2287666511357753344020),(1014,1148540515224240272),(1015,28413151353713248679927833),(1016,1396172513494884393),(1017,22817767509),(1018,1396163717401862169),(1019,3481957),(1020,25300926532),(1021,1148548761293119647),(1022,3481959),(1023,2941239),(1024,255041945107304749733985255428),(1025,22012264465),(1026,193132550251319538200571092998),(1027,23892369444),(1028,1630363545428901930),(1029,7010609527555657932954),(1030,8191345281054270775475),(1031,17181548747),(1032,633902372935392136912942972964),(1033,1616818657256849444),(1034,495452587551006761),(1035,1067464723593920656),(1036,1076469725167599760),(1037,1121518367436087446),(1038,23891451940),(1039,3383655),(1040,1121496924677259414),(1041,6287802019077125154196576016580612),(1042,210562785665094),(1043,1612476689999913039),(1044,2433145),(1045,3514697),(1046,120960776315028),(1047,20671004677),(1048,3252519),(1049,3088681),(1050,1071986469458690267),(1051,8120729636),(1052,196819964190799),(1053,24696963117),(1054,842272648067317908),(1055,66527836340265),(1056,3383679),(1057,3137913),(1058,2924853),(1059,37386952450068),(1060,1121523865061073065),(1061,3416405),(1062,56631023558741),(1063,414377898989232148),(1064,180875367579668),(1065,2924885),(1066,1153058409375244457),(1067,972895731105456151),(1068,77380439906764760778489880),(1069,66524010586132),(1070,8121057316),(1071,66526628192324),(1072,8707921672961711882412),(1073,8080642293666678038678),(1074,972895731105652759),(1075,968391031161823382),(1076,22817710085),(1077,1153058408234655928),(1078,990910679573217485),(1079,1058466323385409690),(1080,1121500773102297238),(1081,66527836299302),(1082,196819762864215),(1083,1058466873409683610),(1084,162730472669209),(1085,3448953),(1086,2629753),(1087,3088705),(1088,3449209),(1089,2629943),(1090,2941281),(1091,3514649),(1092,3416421),(1093,2924873),(1094,2686981),(1095,3416373),(1096,2302073),(1097,2629941),(1098,140753327972533),(1099,196825936937063),(1100,3088737),(1101,22884876320),(1102,348491517900031067095619343118216205631524),(1104,1153061707843354831),(1105,1153061707843297487),(1106,1148521271623344282),(1107,8781695141208057634985),(1108,196821105041446),(1109,196819494297638),(1110,196821105041478),(1111,2916357),(1112,204805),(1113,210015244378174),(1114,46733807878164),(1115,1121523865061089461),(1116,23624146976),(1117,5),(1118,423388948212391965),(1119,414377899525931028),(1120,71939794188723605458084010),(1121,24092655624),(1122,8120606725),(1123,196819964190807),(1125,22884892764),(1126,3383639),(1127,3984960624771434192937),(1128,1121523864993988761),(1129,1017933926738911415),(1130,180876575752279),(1131,50583239688228),(1132,1153058409375244441),(1133,1153058408301502617),(1134,8120868869),(1135,170435509993527),(1136,170435510526007),(1137,1585317652476911648),(1138,1058472920119468213),(1139,3481929),(1140,66526158290964),(1141,8191340772507713487006),(1142,193522570068055),(1143,9372067505057135509588),(1144,70126220762173494508462216),(1145,999920078253891738),(1146,15168266418),(1147,7248511061),(1148,1387155418501259289),(1149,188023401332823),(1150,8121057348),(1151,23891640405),(1152,1531274456545533977),(1153,14832050261),(1154,195718774431785),(1155,14315015698961427202052),(1157,23891632213),(1160,195720250826793),(1161,169328750534692),(1162,196828621758567),(1163,153933305790472),(1164,999917328870719511),(1165,1441184320042999840),(1166,1441185969578876953),(1168,1531270607113986073),(1169,1387141124380139545),(1170,23623090201),(1171,175925551824927),(1172,170430141227039),(1173,60480388128838),(1174,60480388128855),(1175,486439342995439636),(1176,28186624108),(1177,25300942956),(1178,8121073772),(1179,1396163716931960857),(1181,188573156950054),(1183,24696946729),(1184,15839494205),(1185,64080005244108909296451736),(1186,2547993),(1187,8121049124),(1188,22817710100),(1189,195720318197837),(1190,9187302805307043135638),(1192,8120868900),(1193,1612345296145539113),(1194,1585436397182124061),(1196,959382179283705925),(1197,999919528095400138),(1198,2810165),(1199,11073953900),(1200,23958618197),(1201,1387249430033768484),(1202,193520221249623),(1203,202317522370601),(1206,1071986469458690226),(1207,28412966877251568434323481),(1208,207264250781718),(1210,3514721),(1213,1540282755446136857),(1216,66526628192276),(1218,66526292525078),(1219,27918172208),(1220,83021248839767),(1221,423388948212391961),(1223,8120926293),(1224,162730472685576),(1225,66526762467353),(1226,24698003497),(1227,2810167),(1228,1612349146650828835),(1229,1071986469458731210),(1230,46733271146537),(1231,3449191),(1232,140204444549336),(1233,1017928976990388404),(1234,1612349146650828841),(1235,8120942684),(1236,23892697156),(1237,27985150037),(1238,23690182741),(1239,6308986965),(1240,2892119),(1241,130857723322570),(1242,1153058408234393753),(1243,195720317935657),(1244,15385557452105359728681),(1245,9150544428997608276117),(1246,968391031162069145),(1247,140754602672239),(1249,1148554809613942952),(1250,15772303538),(1251,111232982473814757773639728),(1252,17181409389),(1254,28186493020),(1255,196819762864198),(1257,169328750534697),(1258,65289853400927223680278664),(1259,9187446923243293974664),(1260,76775608138657509114839250),(1261,855787295844245658),(1262,24092983404),(1263,23958749232),(1264,139650057699387),(1265,103370168168561752763252823),(1267,23892369516),(1268,8707921670763829485747),(1269,170434436251703),(1272,108208232837426736717086790),(1273,463918595072901142),(1274,27649622048),(1275,23892107332),(1276,23623073817),(1277,15905136676),(1278,495452590168531014),(1279,60480052510807),(1280,999917878962200774),(1281,180326819881028),(1282,3481969),(1283,28522168368),(1284,7382859861),(1285,175926021685273),(1286,3023169),(1288,23891124260),(1290,999919527893983386),(1292,1022439175902396631),(1293,140203706269759),(1294,15772377266),(1295,129207314604213),(1296,196266852524068),(1297,126456320319590),(1298,1153041915425800336),(1299,8191322758108935610527),(1301,128657222451259),(1302,1153061706769293471),(1303,1121517267924459668),(1304,9408767324130752315536),(1305,103916332368027),(1307,50583239565353),(1308,999917328870760598),(1309,8191340775257029468319),(1310,1153061708312830127),(1311,128657491050555),(1312,119858982117430),(1313,170428262178854),(1314,7822248249102035091608),(1315,1144036913717919918),(1316,112712626946228),(1317,193519885606944),(1318,121510330466448),(1319,1121514519010992287),(1320,9445732885817544294544),(1321,13958476097590253086810903092945616902),(1322,15906717853),(1323,8523251547150365376681),(1326,188025011888150),(1327,8670987643621889065156),(1328,119860995547220),(1329,124259512541362),(1330,1148548761561784510),(1331,128657088274516),(1332,128657491918932),(1333,104466155479210),(1334,1044962122310475847),(1335,116560313409685),(1336,128657088421972),(1337,8670825501939333480623),(1338,1441272834487590974),(1339,71939757254709658328088748),(1340,9445881515048660951127),(1341,8560118005452407636017),(1343,2686983),(1344,170431751839791),(1345,130307832791211),(1346,8670825501939333480621),(1347,1153050709840855184),(1348,128657088569428),(1349,8228103644170304241823),(1350,8154316667875466035357),(1351,1062978720179642575),(1352,8523251548799699968169),(1353,12080996517),(1354,8633891473697612832933),(1355,180324604911641),(1356,122608030023835),(1357,1657417032050507800),(1358,71032915230477703850647726),(1360,122610177507483),(1362,1022435877099028630),(1364,972895731106488470),(1366,8781713157803979694253),(1367,139652608213087),(1368,14631256191),(1369,981902378591313972),(1370,22817710157),(1371,139652607492155),(1372,17047437371),(1373,1153058409375260825),(1374,463903750927867945),(1375,23623090193),(1376,1703910586891928834940339568640004),(1377,1153058408234410137),(1378,1153058408100192409),(1379,118780983649272328546811908),(1380,175926021685289),(1381,56631157817431),(1382,51683221233734),(1383,995415378645057725),(1384,207264250781766),(1385,194069977014340),(1386,24696963113),(1387,7932955736791659724953),(1388,193520355467341),(1389,8117535783464170193049),(1390,32705069070835729072779641385776788362992352804868),(1391,8191327264458147291289),(1392,999917329071923353),(1393,1058467972988494034),(1395,1153058409375523029),(1396,22817759317),(1397,193520355418189),(1398,231453372358724),(1399,486426146708422676),(1400,14499559723433250127876),(1401,1603340845535633449),(1402,24696963149),(1403,180324470693913),(1404,169330495365149),(1405,1387155418434150429),(1406,175925820301343),(1407,176475643224084),(1408,382840057213919257),(1409,195720318197796),(1410,124258908299445),(1411,544986138151395347),(1412,164710790219348615680687848509619228950532),(1413,462798143642073377909074563627525817286660),(1414,1333126515751460900),(1415,162730472669201),(1416,1144014369366466619),(1417,382840057146810393),(1418,1612349146650714147),(1419,1873523836016967716),(1420,22013337668),(1421,98966247473185),(1422,1387249437482852372),(1423,10330559504839807803400),(1424,1035926878865449012),(1425,22951944199),(1426,188023938146383),(1427,9187478468235586101401),(1428,1540282755445858323),(1429,12876169661212082176004),(1430,175926021586969),(1432,544992183921860649),(1433,1477325818010337304),(1434,99143944944950097180172313),(1435,98966449619093),(1436,1333094629511577608),(1437,162731278016519),(1438,8781690634857772146863),(1439,990912328639266975),(1440,66499000698575873895497877),(1441,202317522362445),(1442,23623090205),(1443,1441221703706779673),(1444,1531274456545533981),(1445,186922681409565),(1447,1441185969578876969),(1448,162731278016529),(1449,423386198426435591),(1450,2810185),(1451,139652272644191),(1452,202317522247757),(1453,120411020501140),(1454,8117535783464169840788),(1455,193520354959381),(1456,23623073823),(1457,23018913860),(1458,2892097),(1461,24696963089),(1462,1071986469458690247),(1463,169881727574057),(1464,1067457028019355804),(1465,2810137),(1467,1387141674135920659),(1468,9187518980837935972488),(1469,170427993677846),(1471,100065961246871),(1472,1148544913002586302),(1474,1121500773102297254),(1477,117579473290159396143366150),(1478,3023205),(1479,196270208417833),(1480,3022969),(1481,855786745484386458),(1482,1540287703248461849),(1483,8117553796212875288733),(1484,1531273906789720089),(1485,1153041915425890448),(1486,9445692340774500786320),(1487,139653681234011),(1488,112162871091344),(1490,7859159753297432559769),(1491,195720317935661),(1492,1724175665335251888982071854546948),(1493,1153061708111863998),(1494,572013781216305193),(1495,7969822187946138304648),(1496,486422848643440681),(1497,162730472685604),(1498,1153058408301404313),(1499,1153058408234295449),(1500,195727835234372),(1501,65289927187889774153334920),(1502,66524614721568),(1503,66524614721561),(1504,193520220741657),(1505,170432825581606),(1506,1062978720179380399),(1507,151103483226555375015700246368043690672132),(1508,15786164666075751062768738668069830660),(1509,1657495094422855727),(1510,103915862737067),(1512,140203706007647),(1513,1540282755446136863),(1514,6936839128509930919050210349023236),(1515,990912328840544404),(1516,120410819035284),(1517,22012338246),(1518,71939609680754869359984808),(1519,1540281106178695193),(1520,1121523315305283753),(1521,117659959304343),(1522,8707921675162345603239),(1523,188180185631259202587132502020),(1524,8670825501388973662362),(1525,15975263202939601338387),(1526,8781695141206178521257),(1527,1441185969645920293),(1528,1441321209710420013),(1529,252553672137058329290067722244),(1530,9408686257138100986026),(1531,28253388836),(1532,175934544527385),(1533,23892697173),(1536,175925887361063),(1537,1387141674136035363),(1538,1261054628464893974),(1539,8486331036855090610326),(1540,1148548761762881719),(1541,12819243180),(1542,584378731273521082861757259978),(1543,188022595969046),(1545,195730250375236),(1546,7932955736241568268447),(1547,8080646800015889784982),(1548,188022595969094),(1549,188023401308247),(1550,10330568524683647590420),(1551,169328347734036),(1553,1720444884026581023),(1555,188022327468054),(1556,69824827285529),(1557,9187325324955051458708),(1558,1148547113099509926),(1559,121510665896091),(1560,13221437548),(1561,8121049156),(1565,129206911951029),(1566,193141617527008043445176549380),(1569,75263638950665110362030216),(1572,93700237486225270851952681),(1574,69520097636390697001517108),(1576,103915929665685),(1577,193520355418141),(1578,1585336893661945933),(1579,927837191354384408),(1580,8043739782374401204373),(1581,23891640325),(1582,122607761555607),(1583,8781695141208057569449),(1585,7859159754946901352601),(1586,1067474620406661264),(1587,1121517267924459716),(1588,1121523315305259177),(1590,7527113856371033145488),(1591,121510263193749),(1592,8117540287063797440665),(1595,1396185709312139289),(1596,202317388046415),(1597,1022439175633911958),(1598,1441211808303513645),(1599,812182365713552352196216471607),(1600,193521361985568),(1601,118478825850720236066701318),(1606,6308569113),(1607,846777897163571237),(1614,193522569961504),(1615,66526628192333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108575,get4 s2108575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21743cd85370f51 0x30ac1368279113a 0x91c104815102c2 0x8942ce89db054e) (w 0x132c080810b0fce 0x225425c85490f72 0x152600587c90fa6 0x22a22cec2d90ab9)) (q (w 0xf3a337c4d90cde 0x83c0c447e796c6 0x144444ac4950d5e 0x65c17b822e913b) (w 0x1f2c2f685ff049e 0x56423c866d0cee 0x4cc54542f782e2 0xa84105856c913f))) (q (q (w 0x40439048c985d2 0x102c2dd84031213 0x243e1c5890d873e 0x99c24a86110925) (w 0xd3420146118016 0x2c1d1803d0fbe 0x2c3dc84b0923f 0x228c0998a309273)) (q (w 0x24f600585690ace 0x94215ec00b0579 0x29324a7c9cf0ffe 0x2c3f649578016) (w 0x25a60f582468fdb 0x25ae0058ba10a9a 0x5924b9c27315ad 0x144c1de497783d2)))) (q (q (q (w 0x21c0828107174a 0xe641f283be92f3 0x108c20f803c92fb 0x764117441f8016) (w 0x30ba4bfc15b08ee 0xa9c15089838256 0x1f7600587dc931b 0xf23dcc00b0f71)) (q (w 0x2c40c403d8016 0x7e005801e9033 0x1f7a40bc00b102d 0x2c51247df8016) (w 0x272e0058a509383 0x2e824e8c00b150d 0x2c5ce49e58016 0x27be0058b9a93db))) (q (q (w 0x3192507c00b18d9 0x1c743ae400b8016 0x284e0b48bc28e3b 0x31f20eac1d517dd) (w 0x26ec12341d983b2 0x14dc3ca49bb8482 0x2896160803c942f 0x2241234a298586)) (q (w 0x4ac0744a318a26 0x15a2526c2a7146b 0x14fc3ba4a5189ea 0x296e10d8b2c94b3) (w 0x1c9253ec4bb0f21 0x2b4c4b24a8785da 0x2792545c40f0642 0x2a7e2a6854b0852))))) (q (q (q (q (w 0x2a8e29e853b0eed 0x2802542c2c11509 0x224c1174a0187c6 0x127c46c4aa785fa) (w 0x38c1a8803c9557 0xe6c4798ae58806 0x2b965728404965f 0x319c08483710079)) (q (w 0x6141334b4d945e 0x2d9e1d083e096c7 0x13d40294b698b66 0xbb41314b7589e6) (w 0xdc0b04b7d830e 0x13bc2b64b83811a 0x6bc0f1821e970f 0x21f452d4b898362))) (q (q (w 0x88c1368a5690fb 0x2e761ac88609737 0x2ac026848f16d1 0x17662ec859a891f) (w 0x2e8627684eb00a5 0x126209ec13d163d 0x840674b1f8672 0xbbc60a4ba384e6)) (q (w 0x2fbe2378b1e979f 0x2dd25fecbcf16ea 0x2941344bff8156 0x2da260ac2ef1823) (w 0x3052610c053066a 0x30c1dd4c2584e6 0x6041344c2f8782 0xefc34d808a986b)))) (q (q (q (w 0x30e61778052986f 0x228c2b58c3f85da 0x308413084989883 0xbbc2b0833908de) (w 0xce45b44c4585da 0x31142b6872517fe 0x13d42d94c419882 0x2ff249ec93d1882)) (q (w 0x144458f4bfd830e 0x16cc5fec18717fa 0x310449ec93d0abe 0x227c0ef81c69883) (w 0x311609682270552 0x2e3e48884bb171d 0x29d2623c46f0931 0x2e442864c4b881a))) (q (q (w 0x313e043897c9723 0x2f9a630c5930039 0x14a5f3c1410286 0xf6c1ee833b014e) (w 0x31ae0af824898cb 0xef41b7895713ca 0x31b61f28c4f010e 0x31ce1ce83e518e1)) (q (w 0x15b263ac21b1721 0x1ac0dc4c7d89d2 0xc242044c858782 0x89441e4c878736) (w 0x2b8e1d18ae2907b 0x93a644c1290165 0x89459b4c8b8f6a 0x324e161803c9923)))))) (q (q (q (q (q (w 0x1e4264aca290aa1 0x2a243c54c9781b2 0x91c13c808c9933 0x15c42a54c9b8482) (w 0x328e21d87929943 0x32963d383d90f45 0x1e8c653c5350f3d 0x329665287949953)) (q (w 0x1e42655c27b0481 0x40c0474cad91f6 0x1d6a657c0d301aa 0x32c63a48779169e) (w 0x1d6c3ab88750eb9 0x1e5445587a29967 0x32d607e80e69157 0x32de099812b080d))) (q (q (w 0x32e610882090961 0x1e143a184d30ba1 0x1e9a65dc7870eca 0x1dea65ec77f0a7a) (w 0x330629c8cbf8a6a 0x3fc3904cbd997a 0x113c1d184028e43 0x33160b887da9987)) (q (w 0x1e7a5eec49b17b9 0x233429a8cad995a 0x332613c8242998f 0x1d4a445c88b15ed) (w 0x88c12246f98df2 0x333602882f09997 0x1dd2362c8b10d89 0x31243a248b18a72)))) (q (q (q (w 0x14e43d44c498ece 0xf9c5bf4ccf8efa 0x100a668c3e107b6 0x33561cd8cd38612) (w 0x39a66bc2bd048d 0x1e2266cc1010256 0x191c35285190752 0x268a66dc6750fee)) (q (w 0xc242054cdd93ca 0x336666c840a99bf 0x3362670c1850931 0xe440294ce38746) (w 0x339e1378cca99cb 0x1cb2674c2110acd 0x332a675c7750136 0x4341234ced84da))) (q (q (w 0x9bc046410d8216 0x1e2a677c2470482 0x84424c4cf18a72 0x4cc224808100a6) (w 0x33d64f0877e99e7 0x33661d1835919b1 0x336415c813300a5 0xa6414781ee99ef)) (q (w 0x335e1128cd699f3 0x12d267dc43b0f21 0x113c0294cfd8382 0x3643d24cff85d2) (w 0x1e1a680ccdb10be 0x340666d8d0101b2 0x58a672c13319c9 0xdbc1934d03844a))))) (q (q (q (q (w 0x1364269879e9a0b 0x342637c84789a0f 0x2f8e06b8be301a5 0x32d2685c18704d5) (w 0xb7c3b24d0d825a 0x98c13786b285bf 0x1de2687c51304d6 0x1022688c77511f6)) (q (w 0x1d8a686c4031a1a 0x57c1204d1385b2 0x13d40c184989a2b 0x346602684fe9a2f) (w 0x1de2556c4f11559 0x347626c8d1b8a72 0x347e257820b0969 0x1972690c53d0f49))) (q (q (w 0x34843be4d23850a 0x349616687649a43 0x23a22ecc5d902b9 0x23ec3c04d2780f2) (w 0x280c3b54d298f0a 0x34b647d876a9a57 0x1dd43b382cd1891 0x34be19789529893)) (q (w 0x1ec2695cd2b0ecd 0x9b41204d3195fa 0xd5c6064d338446 0x34d604283bc981b) (w 0x1ea269bc12907c1 0xb4c3bc4ca39946 0x218e1cf88629a73 0x1a5a588cb110efd)))) (q (q (q (w 0x14e43bd4d3b9056 0x34fe0b88a429a7b 0x144c2048b3f01cd 0x90413e808c9a83) (w 0x56446b4d43848e 0x351e166876a9a8b 0x35263a489d30eb5 0x352e1cd83091a19)) (q (w 0x353639e89a50ea1 0xef26a7c4d90ba1 0x116a6a8c39b1a1a 0x134c5c7445b80a2) (w 0x278469e87410ea6 0x1de417b87629a7b 0x54423d42f78e82 0x354e696876688f7))) (q (q (w 0x1e7a46ec8dd0d9d 0x68c1094d559866 0x1dc412a873a9aaf 0x9563d1874f0f2a) (w 0x35661c683910931 0x1db26adc2c10aa1 0xa5c25a4d5d85b2 0x231a6b0c4091abf)) (q (w 0x1e446838d6386aa 0x14a6b2c79f0f4e 0xe8c59f8c0d1a3e 0x6f46ab81ee981b) (w 0x355e15e82a09a3f 0x1cda6b3cd170941 0x35a63ae8787180a 0x28962a883251449))))))) (q (q (q (q (q (q (w 0x35ae3aa81590e85 0x35b6103820b0931 0x24de3b289370e5d 0x1d743c385c70e6d) (w 0xe4427e4d6f8e96 0x112422680529ae3 0x145414a8a329ae7 0xa562a88409167e)) (q (w 0x35d61d18309061a 0x35d41b783270842 0x35d61118cee86df 0x1992405c2c11015) (w 0x1d52503c21b140e 0x35de3a18787171e 0x335c11281dd1aad 0x1d0c0b887649aaf))) (q (q (w 0xaf41128d429af3 0x35f629a8d649af7 0xff628983fd1725 0x33ba6bfc2d31621) (w 0x14d467d4cef93ca 0x3606300866299f7 0xe8c02980e50815 0x34ee69d8af69b07)) (q (w 0x276c1538209038d 0x361e1a980529b0b 0xeec1e0808707e1 0x38c1a6803c9b13) (w 0x362e1d184050806 0x102a663ccfb198d 0x330a67dc29b06a6 0x46405e435386a6)))) (q (q (q (w 0x16545994119823a 0x363604a85769667 0xd2a6c7c5390ee5 0x504235437b86f6) (w 0x5826c9caf11b23 0x26a41b74d9583ba 0x37c5f54d978636 0x36661a8837497d7)) (q (w 0x1212572c7df15c9 0xf26cdc017002a 0xd9423a4d9d8382 0x5bc27284829b3f) (w 0x194e23886529b43 0x36726d1c1c10fad 0x367615182a101c6 0x324a6d2c9e50aa1))) (q (q (w 0xc0a542cd9d150a 0x2cba649c05900b6 0x1dc05c441f883e 0x367600e8346965f) (w 0x9025cec4711739 0x369e15d815f044a 0xd120c0c18100a5 0x36a602b870f065e)) (q (w 0x24e26d5c05908d5 0x10845714dad837e 0x36c615682fc9b5f 0x70467e8511054d) (w 0xfe41fd8db38582 0xe6c1dd4db58fbe 0x36e60de82a09b6f 0xa8a6ddc0e7080d))))) (q (q (q (q (w 0x288423c4dbd8412 0xb0c160891e9443 0x370629c872c9b7f 0x41608181050485) (w 0x298a6e1c63d083d 0x1f4c3e44dc59432 0x371e1658a6a8fa7 0x154466480830f71)) (q (w 0x250e0af89429b93 0x24e425a838b09fd 0x13fe26581ff043a 0x153a6e5c7b90aa1) (w 0x10ec2ce4dcd8ae2 0x7a40f281aa9b9f 0x7a6103818c83cb 0x37462128a290a99))) (q (q (w 0xef46db8b37190d 0x11dc2c284749ba7 0x375e3ee854e9bab 0x2f5a6ecc7b9084e) (w 0xdc41b68ddb9a1a 0x153c2a582bf13ca 0x16126eec4210736 0x2d843d84ddf80e6)) (q (w 0x5d42414b6189ba 0x8cc23983ac82eb 0x120c0f985049bc3 0x7ce3fe8a0509ba) (w 0x194a6f1c2eb00a5 0x6a412446538746 0x30326f2c27901ae 0x2f5a606c47106b2)))) (q (q (q (w 0x50c60e4de7996a 0x1e1446387809bd3 0x32b429e8d109bd7 0x36a66d487169a23) (w 0x1dba6f6c53d0ee9 0x10f43da4def9a7e 0x370e1ab8dc29be3 0x32d26f3cde711e5)) (q (w 0x23ce4798bd70256 0x32d66bc824f0ec9 0xcbc69f87ff12a5 0x35e66f787a092a7) (w 0x15b266accd51bcd 0xe3c4874def8256 0x1dd43df877a921f 0x13427d47bf8ef2))) (q (q (w 0xe2c18c4df3809e 0x9bc0574df5871e 0x37e656a874a9bef 0x2c226fdccd90ad9) (w 0x37ec5714dfd842e 0x37fe0af8d329bf7 0x367a700c7df0a8e 0xd442574d9f86c2)) (q (w 0x24043954e039b4a 0x194a702c7650ea2 0xbb42b64e078652 0x33360278ccc9c13) (w 0x1db2705ca550aa1 0x10846f34e0d8a7a 0x38460a187369c1f 0x384e3c887f50e6d)))))) (q (q (q (q (q (w 0x375270ac9130eb9 0x1cc3f54cdb99b6 0x1ec6ef47eb813a 0x1df270cc3ab1c2f) (w 0x2bc43f14e1b8a7a 0x100c484840a9c3b 0x15ac48786209213 0x254c3a14e1f8ace)) (q (w 0xc3c48449538eca 0xb7c3b9490987b6 0x388611189c485bf 0x24261cf890907b9) (w 0x90403581511169 0x2f8a45ac3210486 0x2f8e043827d07d2 0x1e8a711c8831a7d))) (q (q (w 0x1ac6654e259a36 0x13bc0294ccb82a2 0x259c33c89a49c4f 0x38ae190878a9c53) (w 0x1e9a461c8c30901 0x1882716cd0709a2 0x38be2b58567199a 0x39c68cc04f1a31)) (q (w 0x632073c40b0c7a 0xc3c6684e31841a 0x38ce1cf84050806 0x159c32b82ef1c4d) (w 0x14e43b84e278ad6 0x16641bf8b609c6b 0x27c44d28c93081a 0x154445788a91b36)))) (q (q (q (w 0x22243fe89750c36 0x182430282ab0562 0x2af416686030c0e 0x131471a81711a7e) (w 0x1d3a71ac4b9098e 0xd43034e378a72 0x38d429c87711a7e 0x353c3b140359c6e)) (q (w 0xd601a877f0e82 0x2e3423b4e35943e 0x38de3d384bb12ce 0x36ea71ace351979) (w 0x57c6774cb7996e 0x272c21284270fbe 0x12741cf89090a4a 0x36646d24cef8446))) (q (q (w 0x21c41a88cb69b33 0x22d404889e5058e 0x1e2c190832f0fce 0x18c245ac2230f2a) (w 0x1dd43b98e398876 0x380413d88b50a72 0x38d4677849d0fa6 0x33be504878a916b)) (q (w 0x250a45ac8b51979 0x109c3ef83e713ca 0x9ec7198909084a 0x358c3ba4943893a) (w 0x12026b1c4d90a72 0x207c2c6847514ea 0x18a4319840d1112 0xcbc23187e10c56))))) (q (q (q (q (w 0x1e543c58b110642 0x14e43d14d639ac6 0x22d645a8e249c77 0x389271ace351c49) (w 0x38d44a18e3d9ac6 0x28dc3a748b5916a 0x27843bc49438ec2 0x1e041aa8dea9c6b)) (q (w 0xc8402f88b09c7f 0x32f202fc4d91c7e 0xcbc3f0840d15c6 0x389402f87950f16) (w 0x1c0403c8dc09163 0x22a433d884b075e 0x12e42a681e502ce 0x7c26c83211412))) (q (q (w 0x50c45f41e59b1e 0x1cec6e0c32100f2 0x2c4a712c7610f16 0x1e143ad87351a72) (w 0x79671281e50ef2 0x14944e5840d0fbe 0x22c41cf8b271212 0x127424f8275116a)) (q (w 0x22d401a8e349163 0x22c471e40359162 0x1d3c2e3873a964f 0xf9c0f24e358ec2) (w 0x10343ef852b0a4a 0x2c9c01a8e331212 0xd645888b5093a 0x1f7c4f281eb0a99)))) (q (q (q (w 0x295465b41e5884a 0x14ae2b7856b0a96 0x30fa458c2710065 0x12ec3ae48b589de) (w 0x1d145c78790964f 0x338c2954cb78eae 0x2a9a295c6210716 0x390610d8e3d82b2)) (q (w 0x224e65888931a91 0x1f1c2a584a7080d 0x14f43cf4cb18ade 0x338a721c7791a93) (w 0x1f1c66c86210716 0x338e24e856f0ad6 0x15bc67183a31395 0x1cc201ac035093a))) (q (q (w 0x338e3ba87811626 0x14941de8d4b0775 0xd41cd89c10842 0x254c3c04035893a) (w 0x3f404649538ee6 0xe7c51d80529a97 0x388e7118a5a9477 0x1caa441c8830ae9)) (q (w 0x33342b64e45859a 0x392626e87b09c8f 0x2bc2725c9290f61 0x292c18287b10432) (w 0x17f444789750c32 0x23e442782d1059e 0xab40a180791626 0x114c2788a3a9c9b)))))))) (q (q (q (q (q (q (q (w 0x28ee2b38e1f0ad6 0x38ba4a9c9530f09 0x338c3ab4e1f8ade 0x2134720874499c7) (w 0x21343ba4e419126 0x31344a98e410ef2 0x274415583ed04fe 0x4ac658840d084e)) (q (w 0x8441658e1f05e2 0x28ec29787c70ad6 0x254e01a856f0a5a 0x15bc2b5852b0f8d) (w 0x14ae2b789531c4e 0x14ac3e982711c5d 0xd601a856f0a5e 0x12ec504452b997a))) (q (q (w 0x28ee65d878a92a7 0x31363ca884d0f45 0x32c639d8b130ec1 0x1e3a626cc4d0f15) (w 0xdb42664cbb80be 0x389e6a584049c3f 0x142c10d82171009 0x267c21c843d0d22)) (q (w 0xcbc43a8ca51186 0x1bd439187a709a2 0x1e7a717c7950f46 0x393e3c28e4192a6) (w 0x231a728c40d15c5 0x207423a88ab178e 0x18ac3148889103e 0xc842318439087a)))) (q (q (q (w 0x106c20c832f0c62 0x1b6c37a8723189a 0xd43ca878b0f46 0x2f1c02f8d1a978f) (w 0xf9c7288e2480bf 0xd4295805f1212 0x39a712c539178f 0x2b8c1ac8b9d084e)) (q (w 0x1c62073c39f08e2 0x1c8451c471995e2 0x103420184050aa2 0xc8450488bf0972) (w 0x1d4c26c814300f2 0x38943bc87730e5a 0xe7c48483e7178e 0x3804571472180be))) (q (q (w 0x28e61cf8e209213 0x28e4719854301cd 0x14ac02f87210fa6 0x14f43c34035806a) (w 0x39e0bc848280bf 0x13942ae44e389c6 0x12ec6ea44e585b6 0x1ec2295c71f0de6)) (q (w 0x106466d472189b6 0x5546ef87d5098a 0xab4118822f02b6 0x137460084829473) (w 0x131c48385a3173b 0x37544138ab515fa 0x1ff446686470c32 0x17d42fe888f0fee))))) (q (q (q (q (w 0x28e61568a390bf6 0x56c23981f31615 0x131c5ce8b0a978f 0xeb457e8bc708ee) (w 0x23343238619104e 0x17f444787f70ffa 0x1cc11885fb0bea 0x1c7c37986d91472)) (q (w 0xab43c487930f42 0x5d626e81748c8f 0x10f451cc13b08c9 0x1ec20d884e9617) (w 0x1d7c1568647178f 0xc1266dc0350f12 0x1f526efc05900b6 0x25fc6ea8155098a))) (q (q (w 0x1bac38786d112ff 0xab40dc807b00e6 0x1a7c44789131112 0x4ec5de4e258a32) (w 0x75c2864bbd85a2 0x5d43ec4e51839e 0x5d62cc89070f62 0x31ba005c1ed0015)) (q (w 0xd7c1a543b98772 0x36e02880da8697 0x36da1afc35f06f5 0xa246bf437b8842) (w 0x7b60f68b4c98df 0x2b8a5a6c13319fd 0x11f47164cd999b2 0x2436225890c99ff)))) (q (q (q (w 0x31b26bfc40f12c9 0x2e8c0684c6d8732 0x2e8e2388cf681a3 0x355a679c46f19e5) (w 0x106c45e4cf78076 0x25ae01d896a917b 0x2ff2622c04d1889 0x245f34bfd89ea)) (q (w 0x355e1128d8497cf 0x33726bec5531af9 0x5044aa4cdd9452 0x27c04e8c8a92ab) (w 0xc3c25b4c8b84a2 0x20424c80530412 0x2eac451856708aa 0x7b26c2c4e908da))) (q (q (w 0x9e463641ed8016 0x33ce19c8cf298db 0x31126d9c4cb1b65 0x1645f34c458266) (w 0x34f62a98d3c97cf 0xd43be822b19b5 0x2e9e2638ba699b7 0x2e9c2cc8af11691)) (q (w 0x1f8c6ea4db7956a 0x23e44e987269c5b 0x10343134727855a 0x9d41f685309ca7) (w 0x24ae25d892a9cab 0xc9c3294e5789a2 0x396272dc4251cb3 0x1e1c72d854b0992)))))) (q (q (q (q (q (w 0x1e0419e832f1cae 0x3966678856f089e 0x212c30d8db71a61 0x322c30186051112) (w 0x36dc7254d318662 0x1954444884b0c16 0x27f41e484db0c9a 0x391439581f11a62)) (q (w 0x34c637b86df18ae 0x25bc38186e51c99 0x22ee45d8d31055a 0x393462b86570e6d) (w 0x25d44578d9b157e 0x17f43fb87fd0a7a 0x22ec72a87270bf6 0x395465b47278ade))) (q (q (w 0x15a43b384cf09e2 0x338c02982cb059a 0x10bc2b7822b0e4e 0x336c228844f1cb2) (w 0x22ee4ae83c88e4f 0x11824aec4d112a5 0x222433284751ca6 0x641a3862b11ce)) (q (w 0x15a404082030356 0x5444ae879109e2 0x1d1413f83211442 0xab42b78053157a) (w 0x315e4ae879092df 0x14c4b787670cae 0x114439386310ade 0x336c72c842f089e)))) (q (q (q (w 0x18c465d87948e4f 0x336c72c842f0e4e 0x25be2a087b08e4f 0x18c43b94cbb813e) (w 0x1c9c671c42f0eea 0x13c402f472799b6 0x212c55a87d49a63 0x6ac00c83470c56)) (q (w 0x28840a8815502b6 0x80c449827f0642 0x15a416687eb0102 0x1e7c32b84f10ed6) (w 0x14c156822b0a7a 0x393439a88bd0ade 0x1c5c3bc86d50dde 0x11442278785085e))) (q (q (w 0x1c9c3bc8e3b0f1e 0x22f4323401999b6 0x1e243be8cdb085e 0x9cc61a40198032) (w 0x191e1978e568407 0x15bc3e987870f02 0x1c9e00c875519e2 0x25ea3eac5af11f5)) (q (w 0x1f4c62b458b8b16 0x10bc2b786310eae 0x1c9c6b187eb806a 0x59c33748938032) (w 0x1c063808760986b 0x19443fe85391155 0x59c048842f079a 0x291c3808b8510e2))))) (q (q (q (q (w 0x1c063f5803508b6 0x1e545c282d31869 0x291c44987010eae 0x6439387eb08b6) (w 0xd2380c035085e 0x3522380c70119c6 0x1de43ad856f0fa6 0x6438087791c76)) (q (w 0x1f7c2a38c6a8e03 0x1f4a393c7d315c6 0x36543eb47eb9212 0x109c2a185471aea) (w 0x643af8ae30fa6 0x150c55648938e02 0x30321fcc3f90fbe 0x18c43d049098f72))) (q (q (w 0x30d638087890f26 0x643af87eb1125 0x251460e47eb8e02 0x118a449c1430aea) (w 0x1ac197832110a2 0x5d2393c7a10e4e 0x186c55a83030432 0x1bc03b884b0ffa)) (q (w 0x224c30186070c0a 0x9e439c81430aea 0x1bcc38f86d90e4e 0x1df43b782cd0f42) (w 0x26942cc8e488e4f 0xabc42587fd156a 0x2af430186070562 0x1dbc393874d1af2)))) (q (q (q (w 0x1e84379871f0db2 0x10e421e87eb0efa 0x14f43d28c35085e 0x1d7c3c4877d0f26) (w 0x63200cc7010032 0x6ce0d981af0402 0x241a380ce17045d 0x20ec483472797e2)) (q (w 0x31542728c230b46 0xcc433186910d76 0xba46f144e593fa 0xa7614e84b28fd7) (w 0x11c4428c359096d 0x360a4a2c4f10386 0x21d43c34abd86b2 0x152a611c99f0f02))) (q (q (w 0x308c4984c359ba2 0x308e3c2878709a2 0x336e3f18da90b09 0x336c20683a71639) (w 0x15bc23a8b2308ee 0x17e4316864f1696 0x1f1a58ec6010c86 0x10bc37e8cdb899e)) (q (w 0x4c00a89f299c7 0x10bc66d49f3802e 0x338e671863099b7 0x1182678c2170a09) (w 0x34aa66dc95319b6 0x20ac16482e71252 0x19d410c85690f96 0x133c26b84d50cda))))))) (q (q (q (q (q (q (w 0x254c190890b0a1a 0x15bc66d84190836 0x34ae49f874899b7 0x1a446718cdb0f3d) (w 0x2c766118b1d0cc6 0x308c58e8c570f1d 0x15bc61a8dd90972 0x37c258ec5170032)) (q (w 0x25ec613848300de 0x170c327899f183a 0x1bf43aa406f8136 0x2c7436e875b0eae) (w 0x15bc61a8dd90972 0x21d236ec5170032 0x28724eec4d113ba 0x136471f4b1d844e))) (q (q (w 0x307636e87850f16 0x36da4a6c2271299 0x118a611c8891096 0x320c4634cdb865e) (w 0x212c40f8db71156 0x10f431586291112 0x1c8c3188cdb0872 0x1b7471c89f30db6)) (q (w 0x36442cc48ab983a 0x338e5a886fa9907 0x16443ec81551039 0xeb41a38073003a) (w 0x1804321862d1242 0xbe428545918642 0x131c28649218aba 0x138426f82c90432)))) (q (q (q (w 0x3154234813b1242 0x164433186910d76 0x22f437786d5031e 0x2b526a4c7a30876) (w 0x4ec2344d638d22 0x364626382c91af3 0x2fde190815917ed 0x143427084df1b21)) (q (w 0x198c3488d6318aa 0x35243a4821b17ee 0x22ac3d1843b117a 0xc0a455cc1d0dba) (w 0x2ddc00e48bd85b6 0x241c2c982ab0fb2 0x103420d8af10aa2 0x20741a381550752))) (q (q (w 0x180432185f90c5a 0x24842344bf78642 0x248635d86910cc6 0x10fc3d88d931879) (w 0x142c10b89210882 0x2fda62ac6630d22 0x131c62a8601120a 0x136450484b9098a)) (q (w 0x1c3c375878f0f2a 0x307436e88ab0da2 0x4fe09f84649157 0x241661e858d0605) (w 0x368458a80991b19 0x2534133873d0cd2 0x59c4008751044e 0x267c52e88a90122))))) (q (q (q (q (w 0xcc436486ff0c9e 0x198c62984e48133 0x2c8421d89fd0132 0x1d6c3ab87550ec2) (w 0x22ac37f86e30d92 0x26628b80190dba 0x139622882eb0ad5 0x142a334c32f152d)) (q (w 0x89c13146dd987a 0x37e2e780de9157 0x1c8c37a86db0db9 0xb5410b8302929b) (w 0x2c565c981c6952f 0x2c864738b330b4d 0xbf415585090aa1 0xffc1524509881a))) (q (q (w 0x2641128a1c9667 0x35ea5c9c5170032 0xa9c01d80371b2a 0x157260ec2251aae) (w 0x331c2db4d499a0e 0x352c25c80b51c5e 0x57c3ef8d5702d6 0x9ec655824302a2)) (q (w 0x6404c82bf044a 0x31322dbcb930a2e 0x7ac0b5840d1afa 0x30740718d4302c2) (w 0x26411282bf0b6e 0x16de5c985170032 0x153c52a81e51a85 0x89415f856f0a9a)))) (q (q (q (w 0x145c00c80990b6e 0x2a546ca40999726 0x2cce5998cfc8b6f 0xe7c0548aa511a5) (w 0x36d44f448d387ce 0x150c5cb4aa5981a 0xe7c1ac8aa50f72 0x28c1a34a1d943a)) (q (w 0x131c62a86430c5a 0x28e1908a09098a 0x30d250eca1d0131 0x287650e8aa59bb2) (w 0x315432185f91bc1 0x2e4e50484c5098e 0x89c0548277180d 0x30761b88326980f))) (q (q (w 0x100a61ac2050361 0x31361cf83db061e 0xf741878b7f0815 0x28a26b1c39f07b6) (w 0xa5614a8551069a 0x35ee6a485351ab9 0x102c10e829b1a3d 0x10943ef8cdd0a86)) (q (w 0xc3c19a80a700a6 0xe7c1ed83dd189a 0x35ec0c986bc99bb 0x25743d34d1f9a0e) (w 0x6a406b4d8d8f46 0x514405821d19f2 0x109c3ef83fb011e 0x347a67cc27f052a)))))) (q (q (q (q (q (w 0x35cc67c8d1f8972 0x145466e842f089a 0x23444698bb5073e 0x1db266ec09904fe) (w 0x25743b54cf98976 0x15441ba8a289b23 0x151c0de82a69b27 0x140a6d0c7df07f6)) (q (w 0x28146d08d930972 0x35cc1c18d7b0d7a 0xc3418983db085e 0xe7c66e8511062e) (w 0x341c4698bb509ee 0x337650e80991b1a 0x247c0b5842f1a3d 0x32ac041815f0fbe))) (q (q (w 0x337411282bf1992 0x287404c88d31b1a 0x247e6c8876c91a7 0x181c3fe8481194d) (w 0xca404882511a0e 0x329e16c83db07ba 0x3904240885704a1 0x35ec35d8605133e)) (q (w 0x247c16c8ca7085e 0x1cfa42bcd8d1a0e 0x329e3a8876d171e 0xe7c4698c0710ad) (w 0x287464c8a1d0132 0x89c17186c290af 0x1b0c6b98dc48d87 0x234e04c822704ea)))) (q (q (q (w 0x28661cf8a190ce1 0x301e39b8c8d0e95 0x22c2655c42f0a6a 0x2e3c71b876102a2) (w 0x1e8c3a787a719fe 0x2644698a191956 0x3902458c857143a 0x1e12469cd070902)) (q (w 0x1aec4cf88d3115a 0x36343c548d39af6 0xf7c19488d31433 0x358c217844d015a) (w 0x2641cf88571162 0x10941cb4857943a 0xc5c458c4030726 0x19c41f080ab00a6))) (q (q (w 0x35cc13a86c3073e 0x19c413a86c30626 0x63462148d3873e 0xa9467b8a9303fe) (w 0xf84056804d025e 0x310e1f3801f19a2 0x1d92655ce1108d5 0x14d46554cdd923e)) (q (w 0x341c7278481110a 0x2341948c42910b 0x109c3ef88851452 0xe7c719840d084a) (w 0x11a2442c09907ce 0x347e29a8c439c22 0x1d2c1908d3b15a9 0x36364ae8d3b8e6e))))) (q (q (q (q (w 0x32646838e4f1a0e 0x28641f384f711a6 0x13de50e809910ae 0x35ec35f89751a3d) (w 0x2641f38885085e 0x22146c68a3a910b 0x28646838e4f09ee 0x287404c885707ce)) (q (w 0xc3c18984b689ef 0x80c1ef82090422 0x1e45c948578152 0x1de43a9872d09b2) (w 0x14e436686e70e0e 0x25d42fe48859b1e 0xab40a188f908d2 0x1dfc3c5873b0ec2))) (q (q (w 0x35cc42b8a1f110a 0x13dc01a842f073e 0x84442845fd8132 0x9a428882f30412) (w 0x17f41eb818104ce 0xd4226844904ea 0x1cb20c0c09909ee 0x17f64f08741191a)) (q (w 0x234242bce350f15 0x388424f85fd04ee 0x10bc04c839f0302 0x13dc65e84f7006a) (w 0x17f656a87408303 0x28a442c49f0a65 0x136436686e70e0e 0x234e5f384688147)))) (q (q (q (w 0x363c68d85390145 0x2f9c19688c28147 0x246c57e8c53129a 0x2fdc30d86630d22) (w 0x1b6c50484b9098a 0x28840ad87230dea 0x30f24a6c2ad0642 0x2bf417e8aeb18a6)) (q (w 0x2876156861b0cc6 0x18b4127847f08c5 0x253426d8a1d0c0a 0x1bd439187710ec2) (w 0x2c443d1878b0db6 0xd1a051c0a30efe 0x1314263897511a6 0x248450486bf0c5a))) (q (q (w 0x13643b183210b3a 0x1afe68d8d8f0a72 0x37924a6c36f1b31 0x25343dc85450106) (w 0x1184234840d026e 0x365c7038462929b 0x253433186010c5a 0x63c05186bf0f16)) (q (w 0x23445da8cbd016a 0x10bc04c83e704fe 0x13dc01a83830302 0xcb41588c3c8147) (w 0xbfc18184c5012e 0x163423a825108c6 0x19ac30086050c5a 0x50c19084690cc6))))))))) (q (q (q (q (q (q (q (q (w 0x1bd439187710e76 0x2c443d1878b0db6 0x60421786bf0efe 0x13dc0518035031e) (w 0x12e418d8d988147 0x2342158c47708f2 0x344c2ae46bf84fe 0x1e2a4a6cd1d0a72)) (q (w 0x28763bf8b111962 0xb7e3c282df1969 0xb7c19089e11a11 0x253435d86050c02) (w 0x234613e88d085bf 0x10bc04c849f05be 0x28c0c084f7006a 0x33d413e888485bf))) (q (q (w 0xf9c05184f705be 0x17443b142df8132 0x174626c85390e82 0x34e43a48a5b0e69) (w 0x2534360858d0ba2 0xb7c27b8035085e 0x1cea2e8c0a30302 0x1e8c3b8874f1c46)) (q (w 0xb7c2e8877f1622 0x28e27b81810146 0x102a0c0c079017d 0xa9a16fc39f19a2) (w 0x1c6c2d244f79b7a 0x33d22e8c6d70de2 0xe2c16f46c19982 0x139417386211032)))) (q (q (q (w 0x15bc3e38aa50ad6 0x28c22580350896 0x6f46c540358132 0xb7e0f581648133) (w 0x350a310c9430f15 0x276c15080e31b2a 0xd341ba4885844a 0x1b0e13a86c29287)) (q (w 0x19c40c4494d80a6 0xe2c1c384909477 0x2e4e1d18cd295d7 0x2fde24a85f70921) (w 0x100c202830f01ca 0x32c624d83a31933 0x1e1a4f4c7b913d1 0x239c25d8cb588c6))) (q (q (w 0x164435d45fb8bf6 0x164637887a71b9e 0x20bc25d87870f22 0x373a2fdcb270bf6) (w 0x17ec67c4825904a 0x330650487648bf7 0x16463c886d70b21 0x1d72669c53519dd)) (q (w 0x373a2c8ccd30b22 0x16443c0878b00aa 0x124c26785fb1982 0x360c18c81830652) (w 0x15601a849b031e 0xffc248880b09f9 0x1542c8c7df061e 0x19c428a822513d2))))) (q (q (q (q (w 0x10943ef832707fa 0x126c658840d084e 0x15601a846f006a 0x15422fdc2751521) (w 0x1454572880d0996 0x15446af8406901b 0x144c54284c906a2 0x10ec4124407901a)) (q (w 0x1ee40e08b32901b 0x109451487df084e 0x35bc29a8e34904b 0x134c71a4a859aee) (w 0x2a44269878a9523 0x34c542ca851ade 0x38c6448527011e 0x101464c82250a4a))) (q (q (w 0xd433885151396 0x101c02a83a30042 0x33044068cee81a7 0x134c3c34407996e) (w 0x12e420387e10f16 0x6f4206820103de 0x7bc25c84068403 0x80424984cf040a)) (q (w 0x22746c18329037a 0x109451488850b22 0x145402a8d030ce2 0x209401a87df07fa) (w 0x13f45ee420181a6 0xc641ff880b080f 0xffe3ef83fd104a 0x153429280cf1509)))) (q (q (q (w 0x32240a2821303ce 0x360c205804d037a 0xffc2468489061e 0x19c401083270402) (w 0x1545148885011e 0x1f7c1fe8427084a 0x11bc0698825006a 0x83c27e4055806a)) (q (w 0x100a047c4950922 0x14402783a31b0e 0x22c20dec05501a7 0xff46fa83371b0e) (w 0x13c21287df064e 0x6f4100c03500a2 0x15601a846f00aa 0x19c40dec33919a1))) (q (q (w 0xe7c202846f07fb 0x337c1ff808e8b23 0x209433883fd0672 0x8021fec46f073e) (w 0x1542c883fd08de 0x11bc01a4055806a 0xff619b87b68403 0x23a1ffc30f17ed)) (q (w 0x109c20589e9061e 0xe8c28a8c990536 0x84410684988b23 0x109c4f4830f080e) (w 0x19c414d84050816 0xd41d185910a2a 0xa6e01a846f00aa 0x2fdc04088190925)))))) (q (q (q (q (q (w 0x101e564874e8103 0xa6c1d18cfb0a29 0x1e0202ac20100aa 0x1fd439d4201926e) (w 0x28ea14dc7950ee2 0xe44248849b0746 0xd40288d59071a 0x2c54154459180aa)) (q (w 0x20361a684088f6f 0x100414a8c1d0631 0x28a240cc3fb052b 0x202c15287df101a) (w 0xce46798d6d1032 0xd402a805308be 0x1e442238cb4901b 0x2b343ca44478a6a))) (q (q (w 0xc3c59f840d088e 0xd4217808f0652 0x1542c8880d089a 0x209641288769033) (w 0x2cfc20684470c41 0x2f7424d8329061e 0x4cc41284fd1032 0x2034026844d01ca)) (q (w 0x154217837d0ce2 0x1561d180350b22 0x111e1c683910921 0x15227ec3c90ecd) (w 0x124202ac03508de 0x33a2c8c4f3066e 0x33e0718a6f028a 0xd402a84f30f8d)))) (q (q (q (w 0x203617487248c43 0x154406862100a5 0x4140a24621806a 0x14c1748a50820b) (w 0x188422780350ade 0x15bc528462180aa 0x242c5c6893e9033 0x11bc24948258976)) (q (w 0x18842b784e490ef 0xd64475462180aa 0x30741b748858746 0xffe57583fe913b) (w 0x61413a861114ad 0x13b62768c5e8c23 0xf02458c44f1141 0x37742a789ef18a2))) (q (q (w 0xdea49bc39b0842 0x27a649b83e913de 0x4ac20583171345 0x2b5218bc2f10aca) (w 0x9ec6d346798cf2 0x28ee1f48bb493df 0x11a24e0caa51381 0x5c43584a579362)) (q (w 0x14c2fb8c3494df 0x2a4611486b4950b 0x51408181070779 0x13bc2388dc28207) (w 0x13443b64107889e 0x50c3964145994e 0x2b362b789e8954b 0x13cc2458c1500a5))))) (q (q (q (q (w 0x6145c4448b950e 0x2bae1768d0a950f 0x391a58ac46f06f9 0x220c52d4b3389e6) (w 0xc3c3574883859a 0x2ed62b6812b0816 0x335c15d81dd054d 0x28f402942bb844a)) (q (w 0x28f427a87ec947b 0x2f760a082fe947b 0x1144183846f17ed 0x16446c14c15889e) (w 0x1fb455e459188de 0x31f2083c945020e 0x2dbc4e94c1d99b2 0x30d6722872c96df))) (q (q (w 0x11dc28d81590ebd 0x2734628c6011102 0x317c4d3874c98bf 0x3144348850c98bf) (w 0xad42c04c518436 0xadc1b0841d0cb2 0x1d2c39e8c851866 0x31443a686c70df6)) (q (w 0x31d43a54c51874a 0x31466288c5e9913 0x124c6c981830972 0x157c029846f07fe) (w 0xfd451e8383085e 0x113c2288acd0736 0xe6c2108d890842 0x3946c34a3d959a)))) (q (q (q (w 0x329e202840318bf 0x28f4406839b0842 0x164260acc15147b 0x28f460a880d0612) (w 0x130c46983448b23 0x1a5c300862d12ea 0x1e943af850d0d22 0x13341ae88d39722)) (q (w 0x12e41098215043a 0x102428a8d93053e 0x11bc68b8329061e 0x13d40c78383085e) (w 0x36242c884a10306 0x2b341cd82e90842 0x345c3f6421d8fda 0x128410e8307061a))) (q (q (w 0x101210ec591159a 0xff402980e50842 0x874406839b08de 0x1644184895a8b23) (w 0x84a10ec21d0736 0xc64204848d053e 0xff4029421388de 0x41c10e429f88de)) (q (w 0xc1c1878dda820f 0x41c5668d670736 0x12ec49a421d88de 0x108410e87ec87fb) (w 0xffc1838dda843b 0x113c083839b17ee 0x876237821d08a2 0x123627a818310ed))))))) (q (q (q (q (q (q (w 0x268a10ec4210439 0x32c2b684870916 0xdec5ec88f307e2 0x100c1848d89020e) (w 0x121e566839b043a 0x121a245c8f30ad9 0x2e3c3af44878842 0x24cc28d87a50e9a)) (q (w 0x6e425d87a48b23 0x12e459385510556 0x145411487ab0b22 0x2ed4267846f061e) (w 0x2b345ec8e0f00d6 0x36241cd84030612 0x41c1cd84030612 0x10845668487043a))) (q (q (w 0x41c10e8c1c890f 0x203462f4107890e 0xe6c22584050806 0x121e225848a843b) (w 0x121c2448d3719a9 0x100c2028309043a 0x1084083844b0736 0x14c2108352843b)) (q (w 0xd4e225880d0ff6 0x13cc23784211931 0x874225839b06a6 0xce4431421d820e) (w 0x100c1848de70252 0x112c1cd8405043a 0xf2083c421020e 0xc64200834d1016)))) (q (q (q (w 0xdec1f880850fda 0xcf4566839b17b2 0x876083844b089e 0x1e4c3d289dd0f41) (w 0x289425c88fd06a7 0xc6c56681070896 0x2d3410e8c8701c6 0x121e4f6854e843b)) (q (w 0x154425c81b318a1 0x8c411982ab02a2 0x1a9444787fd1966 0x362424e85190d3e) (w 0x1e9425d83528917 0x1444132848b10ef 0x3241dd83f1185e 0xeec03583f10196))) (q (q (w 0x10bc1cd83f517ae 0x8745668b4d0896 0x108410e830d020e 0x32cc1568c84843b) (w 0x14643df86a50ffa 0xe6c245cd8910ee 0x8742258107159a 0x28cc7058a9891e7)) (q (w 0x256e52a8b709267 0x11444798933190d 0x1d2a10ec421043a 0x23ce3cf87911a5e) (w 0x1354499c13b1879 0xff428684691b3e 0x1e7c25d89a7168a 0x1a7c44486d50dde))))) (q (q (q (q (w 0x36a43538975140a 0x1b5628c86a511ce 0x2e44695815114f5 0x268e3cf84bb128e) (w 0x5142c884bb11e5 0x133c2fb8a850092 0x28143fe89a30ada 0x14424e85190d4a)) (q (w 0x32c06482e9009a 0x264535808b07ca 0xdec6f380fd05d2 0x10140838acd17b2) (w 0x8742018309009a 0x205c2a840c98736 0xe6c65340cb852e 0x122a0a2c21d0192))) (q (q (w 0x100c08381450612 0x516566839b043a 0x302414bc3091c1d 0x4a40298b7f0716) (w 0x51462683e107ca 0x874201830f080a 0x1e42064c0c90736 0x10840644145918e)) (q (w 0x10f405a88048193 0x2f642348a4b166e 0xc6c10b8be71b12 0x1a441a0850b15aa) (w 0x1a044cf882b12ea 0x21d425f84bd1186 0xe6c3c98353065e 0x1344210871f0de6)))) (q (q (q (w 0x2f621a9c7a10f4a 0xb9c5358309166e 0x100c20280e30196 0x4a414b839b0842) (w 0x31341f083e516fe 0x1014201830f06a6 0x41c566839b0842 0x6b2064c0c9043a)) (q (w 0x25143f6421d82be 0x2ca41958a52852f 0x3e447388cd0682 0x2ef40dc86a50d3a) (w 0xab428e81f1134e 0x1e3c3ad877900a6 0x31d21a9c6ef0e2e 0x165420e801d06ca))) (q (q (w 0xcb42c185a70cb6 0xd041a382b315fa 0x1dd43ab81f1134e 0x36a435c86eb00a6) (w 0x1aa444788e70b1a 0xfd428c869f0d4a 0x2f6418d80b506a6 0xe94210839b1a1a)) (q (w 0xd642108d5107e2 0x112c2278451052e 0x3245668107085e 0x10742738b58852f) (w 0x4ec2c1865b0d16 0xd045a284690656 0x1a9c50288e712ea 0x7c44d385190d4a)))))) (q (q (q (q (q (w 0x1bbc38b878f00a6 0xd4e13782648567 0x11a40eb832d00b9 0x11d41588d9f0682) (w 0x1bac029846103e2 0x1a7c44486b90da2 0x239c6d486a712ea 0xc6c15985190d4a)) (q (w 0x154c1fa82971b12 0x324251839b074a 0x41c228844f085e 0x10841c18acd0896) (w 0xa5e18d865280bb 0x1e4c19788d50682 0x10bc064805d0f42 0x112c083844f067a))) (q (q (w 0x132c6ad405d959a 0xac620f81078842 0x17602e8daf0191 0x2f5a064c8c70ee9) (w 0xace1cd8405166e 0x1452245c8cd1729 0x28cc70544e788de 0xd861b084608b07)) (q (w 0x25a232dc95f048d 0xd2a345cda513ca 0x2645fa434b86f2 0xde61748db88133) (w 0x25a2402cdf31bdd 0x338c37f48178016 0x23560aa85769187 0x21ca479c2eb0ad9)))) (q (q (q (w 0x234a4b4c1ad02ce 0xc641098329042a 0xdc40c7846f09ce 0x128424e8e1f06ba) (w 0x12e4174842f007a 0xc9c200821291a7 0xec40581e706f2 0x17452a88d3093a)) (q (w 0xba42b485450746 0xc9e43a87848427 0x250c64a44018f02 0x84e1c1821306de) (w 0x22243e5890b0401 0x80628c869f0d3a 0x8043a68c8d0e71 0x102405980cf1ade))) (q (q (w 0x124c1ff8167030e 0x1741f5842f08de 0xe8c109848d0042 0xa52059c44b08a2) (w 0x112c227833d00ba 0xd342668c94819f 0x33c20482e91016 0x8065fd8550819f)) (q (w 0x28a42a2830d1285 0x233465684010402 0x1a9434e88890ffa 0x10bc43b85190d3e) (w 0xba42b4838300ba 0x202a100c44b0166 0x33a109c7df07f6 0x84c05983a30402))))) (q (q (q (q (w 0xd2c23a40b385d2 0x6dc25d80cf894a 0x314c48385db0c6a 0x100460188af0986) (w 0x32cc0a284830902 0x239c3fe89751b52 0x1a9c444888f0d0a 0x393c1ae869f0d4a)) (q (w 0xaac51488770a32 0x51614483f50a9e 0x512100c09112e1 0x133c2af84f50426) (w 0x10bc02e82e90166 0x3502059c1f10896 0x126418784090b06 0x61c11441458a22))) (q (q (w 0x11441d184f5028a 0x5161d180b309ce 0x84e2a7895b0a95 0x1e242308d811215) (w 0x51420689a70f4a 0x34420a2c05d085e 0x6428c869d119a 0x112c21780b3028a)) (q (w 0xe8c27340b380ba 0x8a6155822e828b 0x7d65d38ab503e9 0x1c9a14ac1510365) (w 0x114585811b0832 0xcf644785ab0b42 0x11821a5c05f0ee5 0x6dc067434d95e2)))) (q (q (q (w 0xbc2cf863b0be6 0x14ac26184c1000a 0x1c7c36c88890d0a 0xbe25d87a109a2) (w 0x59c40086950edd 0x19ec1e687db0122 0xcc438f86d90c9a 0x512067c4d113fa)) (q (w 0x8645954145844a 0x269c5a2850d083a 0x222425d80d906c2 0x25d43528a050d3e) (w 0xfd436785190d4e 0x14643538975157e 0x2baa06cc05d085e 0x222448543fb8446))) (q (q (w 0x114628c844f8d3e 0xcac286893308d1 0x36622880d88b07 0xb341278167188d) (w 0xca404883fb0eda 0x1e443bd83c9079a 0x1a743e588cd01b2 0x13d4225842f0a32)) (q (w 0x348206cc0b3028a 0x2ce06c80b3028a 0x200406cc2190fa1 0x1f6c4b385050c26) (w 0x130441384bb09a2 0x22bc20083cd18a6 0x1a7c44486d5195a 0x233435287fd140a)))))))) (q (q (q (q (q (q (q (w 0x1a9c4ba8abf0d3a 0xc9c3c341458a32 0xc9e28c86a50ffa 0x112c1fdc1f10289) (w 0x18ee02e842f0166 0x18ec3c78c570f01 0x18ee22580b300ba 0x112c3c983d90f49)) (q (w 0x2cc31d842f0f42 0x123624d848c8167 0x18ee138822316f9 0x17405986210695) (w 0x14f441287408d2b 0x2dbc39f46d5891a 0xcac3d947278ea2 0xf24493809d02d2))) (q (q (w 0x193c2c68251049e 0x5a634886990c0a 0xd431086d50d29 0x206234ac0b300ba) (w 0xab40ac8aa70596 0xb143ef46d58436 0x12e42b7854b0a9a 0x1db416681690a1a)) (q (w 0x86c36a875d0c76 0x7c4217848d0e96 0x1c6c37886d7006a 0x1e4402e86210ef6) (w 0x2ce05986950896 0x5a63be87c30ee9 0x12363c0842f15a1 0x93a31dc05d0896)))) (q (q (q (w 0x2cf40b387651a4a 0x1a5623684f1185a 0x1f2c34a83290c75 0x25143b985190d3a) (w 0x2eca31dc05d0166 0x214234ac7410df2 0xf241948c2d040e 0x233423684f1085e)) (q (w 0x30b236ac0b30d3a 0xb3412781670b1e 0x1a743e586a511ce 0x1f466878b048f87) (w 0x1d9c0c3858f0d45 0x251436a87750f86 0x239c059844b09e2 0x18ee28c863b0d4a))) (q (q (w 0xb3419488df1859 0x1f2c3c9876f0792 0x265470146d5919a 0x1f0e1668b4f0ebe) (w 0x1f0c3af83f90fa5 0x1df416684f1169e 0x163c68b47c3928a 0x185c31487c30e9a)) (q (w 0x10bc3b786d50d1a 0x112c4a2877d08da 0x34236ac05d0f12 0x343439c8091026e) (w 0xd6447c83cb08d2 0x223c46686650746 0x18a447383eb055a 0x2e6c231875f0c56))))) (q (q (q (q (w 0x1e242258793085e 0xbb44a2877d00ba 0x61c27886a30652 0x22ec4e940d18166) (w 0x3443a687d10ebe 0xbb435183f90652 0x10bc36a8657030e 0x25143be846d09e2)) (q (w 0x18ec22587930166 0x27c2bb83c881a3 0x93c1288177013a 0x148c34e87cb119a) (w 0x1c2c36787651a4a 0x2bf459488d4830f 0x1d5415689130462 0x23342c6870b0d9e))) (q (q (w 0x1a74354848d111e 0x61c50f85190d3e 0x112c3c089450ee6 0x1e1402e842f03e2) (w 0x112c02e80d10032 0x32ea1e5c0b3128a 0x1d8c1e483cd0662 0xfae37387790eea)) (q (w 0x2fc458484db0901 0x1762246c2cd15fa 0x11dc23a81d506c2 0x18ec1fc8a748c77) (w 0x12343ab87d30902 0x34fc1278c5302ee 0x1e3c36886eb059a 0x223c44483c909fa)))) (q (q (q (w 0x1f2c35287fd0d3e 0x2afc1f586a90b1a 0x1a7446686a712ea 0x128c4a280190a32) (w 0x10bc22581f10166 0x12361fa855300ba 0xab45a78c0317e5 0x12e42c144fd802e)) (q (w 0x1f4c1fc8e03156a 0x93c04e84fd0eb6 0x13c40f8876b059a 0x1f2c3528a05111e) (w 0x21a400b86a90b1a 0x23341e6869f1096 0x25d42178c530d3a 0x16a227ec5190d4e))) (q (q (w 0x7341188afd1652 0x1b561e68751055a 0x380c25c829708e9 0x208c36a87d307f2) (w 0x13c443484fd0662 0x1a7c447884b1112 0xfac354858d0f96 0x23343538975157e)) (q (w 0x251400c85190d3a 0x112c0f880b30946 0xfd42a9805d085e 0x18ea27ec329002e) (w 0x1f4c1fc8e030972 0x93c0bb8e250eae 0x1d9c62982cd1a7e 0x13c427e878f0da2)))))) (q (q (q (q (q (w 0x16343e5869f1112 0x25d455f83eb0d52 0x146434e88cd0d4e 0x2cc25189450032) (w 0x174217844b03e2 0xfe624683f50aa6 0xf3462983310679 0x1de43ba81690ea6)) (q (w 0x154c1fa86cd0dce 0x233434f84a303e2 0x2afc354858d0d3a 0x6428c86a712ea) (w 0xfe450f842f128a 0x17422580d10796 0x1cc4bf41698166 0x314c15689130372))) (q (q (w 0x1b44375833d8eae 0x1a7c44788890792 0x25d455f869d119a 0x2b52246c5190d4e) (w 0x80c2d4874906fe 0x2bf40dc87351652 0x7c43ad82ad1c9a 0x1aa42c686a5140a)) (q (w 0x212c43480170496 0x23341e680910d3e 0x23a2101c5190d3a 0x1a744668b29052e) (w 0xabc18242978a32 0x50c20c8af1187a 0x35e43d885a91326 0xa5c629824b03e2)))) (q (q (q (w 0x21a41e682030662 0x1a74466869f1096 0x25d455f86a90b1a 0x5c17685190d4e) (w 0x1b4419e42038652 0x222424680170406 0x25d455f869f111e 0x112c00c85190d4e)) (q (w 0x287c02e842f128a 0x3440b480b307f2 0x34605984710796 0x5a63c081870ee5) (w 0x11b4278820910a1 0x13b20c3c05d006a 0x2eaa101c46d0936 0x17401a81870ade))) (q (q (w 0xd32059c0b301a2 0x28416785b917e2 0xf2403983310b52 0x25d42c68231079a) (w 0x2ef40e6888f119a 0x1a7c34e86a70d52 0x1fb2050c51d055a 0xc3c47540b38166)) (q (w 0x11bc24c80d18746 0x3944263885c830f 0x1a7c4258ab50b32 0x73628e86a5140a) (w 0x30f42cc82af05f9 0x72c14642099926 0x1ec20e5c2af05fa 0x2c8c07a8c93039a))))) (q (q (q (q (w 0x212c466858d10d2 0x147434f869d0d52 0x8220e6c439087a 0x20340c3429781ea) (w 0x2cc392820d009a 0xf140a2433d89ea 0xcc45ea41458f12 0x25140f88144869b)) (q (w 0x38220a2c33d00ba 0xf140f881691a62 0x1e2405987850ee6 0x5160a2833d00ba) (w 0x1f7a0b4c3270f11 0x5a204cc09906f2 0xc9e02e833d128a 0x1f2c70488230ec9))) (q (q (w 0x14640b4869d09e2 0x1c2c37487850d9e 0x1dcc05981450872 0x1743c4833d064e) (w 0x1a743e58822828b 0xf141fd43278a46 0x130c5a585a48797 0x1e7c3ad843d0872)) (q (w 0xba4059856c87f3 0x1e7c26083f887f7 0x39440ae43f98e2e 0x212c44489471b6e) (w 0x14643528a050d3e 0x10f46db87b08897 0x2574246c71b0eba 0x29ac1e583f9104e)))) (q (q (q (w 0x21a459183fb0416 0x222442587fd119a 0x146434f86a50d3a 0x251419e805d03e2) (w 0x1b721e5c14505d2 0x2d2c01743f99686 0xafc04c402f9096 0xbc06743fb844a)) (q (w 0x1e84268828913fa 0x308c3478502805f 0xbc21e84390f62 0x1c7c37986d90976) (w 0xfec3af87a109a2 0x251417483cb0f4a 0xcf40f880b307ea 0x37dc135402f828a))) (q (q (w 0x390a067c22304c6 0x146435288e719b6 0xf140a2802f0032 0x1ec21e5c33d00ba) (w 0xcac14bc869052e 0x94404f81cd0792 0x1de43b58ab5059a 0x1f2c34f884b0e2e)) (q (w 0x233459186a90b1a 0x34b20e6c5190d3a 0xf241f583311046 0x1a7c42588690f96) (w 0x146434e88cd1646 0x2cc2788e090946 0xf1419e81450032 0xfd42a981f100ba))))))) (q (q (q (q (w 0x15b4165829687d7 0x10e402285a1156a 0x1aa42c683eb087a 0x2334591869f1096) (w 0x128c0e685190d3a 0xf2c2788e090aa6 0x51401780b30032 0x7c402e83c5067a)) (q (w 0xb34625414587ea 0x1c0c383850d08d6 0x51402c805b16d6 0x1a9c4ba86a5140a) (w 0x382428c86a90b1a 0x6405983cb09e2 0x1741e2833d005e 0x51621e8bd2805f))) (q (q (w 0xb5c196895507f1 0x1c2c367876504a2 0x281434f888f0dd2 0x1a9c4ba869d0f96) (w 0x147435287fd0902 0x364182433d89a2 0x4840c78c0306ba 0xa1c1558a290286)) (q (w 0x2a4024823f0e5e 0x16ec048833d0496 0x163424084830652 0x1aa444787fd110e) (w 0x82c34f86a50d4e 0x299428e84d10bee 0x1e043c287870eaa 0x13402886cf0e16)))) (q (q (w 0xba44a2802f03e2 0x17405983fb101a 0x133c1fe879e81b3 0xbc3c78a6503e3) (w 0x2cc40682e9128a 0x25142288790850f 0x1d2a19ec0d9005e 0x31c4d28a8512ba)) (q (w 0x2b448f849d018a 0x120419485bb07b6 0x25141cf880d009a 0x299426780510166) (w 0x1a943fe833d05d2 0x36614380d90a3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1472695771055833092),(5,15906611389),(12,8486488679886760657016),(14,145138219417609),(15,1245321),(16,1376393),(23,1148554259119595607),(24,1044962122310475815),(25,7822248250201748045976),(26,136904634491092),(30,13691617436),(34,14942214005766452543494),(35,968374537346662553),(36,1148520721666203814),(37,124259244089522),(41,13825851550),(42,1144051209248342203),(46,17114554581),(47,128657088217147),(48,2793753),(49,1712334),(52,1878015339741216787),(55,69952854598279544860868643662657093636),(56,589434359556551353740463889359709640114180),(58,169878573359129),(62,10182836931263069331474),(63,104466155479194),(64,8560329705973794463902),(71,76775423666717570975252678),(76,77077212341193021966401711),(80,164713781306941877110080248366836691812356),(81,1144051209986597076),(89,17114587355),(93,102266125508775),(100,13208832629358260445242),(101,8117481725972373012635),(103,7896062248094350491806),(104,999919527155679390),(105,122060556427471),(108,77078171571884304771702905),(109,113813077983403),(111,14757800614821955338267),(115,1612349146650828847),(121,175926021586973),(122,1531399800871174173),(129,972894631594565790),(130,828761849185181854),(131,1058466323251028141),(134,995395035397914781),(140,1261060124546637832),(144,1261037034668236822),(147,14966595740),(158,1261054626854281224),(159,1585318752055173145),(162,188022327271455),(163,10805821592),(164,10805805208),(166,1342130966160039973),(167,1878024136908111907),(174,10773132750418941878306),(180,9150639029330807283796),(181,129757137559733),(186,487301464823445739741508691743893195112452),(189,10846928735012546469922),(190,10847144907794660253730),(191,1121496924677275796),(192,10330559516384881221640),(195,71939609662752015990964382),(201,28522168428),(202,170428262178838),(207,66526561083412),(217,70126183868684796863742088),(220,66524480446484),(222,75264155666690048808894619),(229,11807330371545927622682),(230,569508639837046841176341782574),(233,175929175679008),(234,175926021562405),(236,175929175818285),(242,1153043015340040357),(244,126456052408487),(246,1121526613773295805),(248,1076488969238028390),(249,233653469503535),(250,484618585241083311448849975878136503599108),(255,1450155),(256,207268076044375),(257,1121525515335098537),(260,65304815857148778797689179807819022340),(265,1153050162232770740),(270,70124376051731828506411144),(271,11879694508),(272,11879694504),(276,169337474687012),(287,1148521271623344298),(298,76775276011673246078533758),(301,71939609680754869964038323),(302,14462675234789779685392),(303,1017928976788938903),(320,188185324230183448801647394820),(329,124809067028630),(330,70126183868684796863512613),(331,462837189856505664873504358428779703566342),(333,93701122929993591508942910),(334,71939794188730202729177243),(335,8523382165834082664606),(344,1058467972921335995),(345,67103500542409780936212632),(348,1058470172212977850),(349,7527113854721228750996),(350,112162871140533),(356,569483248557709473859642834972),(367,15906275493),(368,972895731307430036),(379,69520097636384093220847669),(395,5172606250466391486579651810590894),(403,2454426603986959444070545523523588),(409,1468229559387799623),(417,180325611782152),(421,128657089052756),(422,6936839128509930887525012957429764),(425,7010587006259187359894),(426,197370860855383),(431,1486240109874995269),(432,193520355352645),(433,202317522116677),(435,15385070996816224927812),(439,15839486149),(444,9408686257138100986029),(445,120411020501188),(446,124258908332213),(449,1827025),(458,2555858464789129534723152861593606),(459,1712332),(472,75263528319747961593839768),(476,121509256560789),(489,229254349103172),(492,58830785069143),(503,1121499673590669476),(508,7464199113294101001563278451720196),(510,8121073771),(511,1044962122311229598),(512,13208904702352306298964),(515,11807060213846898098236),(522,1531273906789916740),(527,8670969634171584471212),(545,1540287703517159503),(546,227057674674255),(547,1044962122311393487),(549,7971709967792003168094078063738884),(551,25300918357),(552,8121049173),(553,1153061708111732943),(555,139652943790294),(557,139652943757487),(561,22012403782),(573,195724143591492),(579,1153042465181704379),(581,1860043276791767065),(582,3969995468241033368413118151942965970606276612),(583,77077839584549566758051999),(608,195720251088973),(625,1612347497383387183),(626,1153061707037761695),(627,15503868082),(630,8671014676765800259753),(635,846779546229661850),(636,112161730027669),(639,628944572835395723853338845340),(644,13578244850610369708080),(661,881488265799707372320230440978),(672,1769983929903431738),(676,17181794485),(697,3023129),(698,1396163717200535577),(699,2089303612203088261587729672962052),(700,153933305790484),(701,1787947744971767812),(702,175925887369241),(703,1805962143481249796),(704,14794631044877875544068),(705,500954132330168950735202048416555498258436),(706,210470662604424519479910858758),(707,28253716516),(708,22971103372340579086237702),(709,423386197688508441),(710,3547457),(711,22013337685),(712,9150639001840063987820),(714,3252489),(715,23891640397),(716,14499483139698522718212),(717,14610163604140780027908),(718,1720444884026638391),(719,14942204997467551956996),(720,1819523525804507194),(721,14351918195407746891782),(722,1582216129875072045039775274549252),(723,14610172612439680614406),(725,1751969531393949754),(726,11806163931544514986007),(727,3514711),(728,3547417),(729,140202699579566),(730,3252501),(731,1053941830285353125),(733,1148538315932745878),(734,20669964333),(737,3449113),(738,2695449),(739,46732801286169),(740,3416379),(741,3186971),(744,579387977797812130688010534940),(745,3186983),(747,3219749),(748,1541591888941272553707278082113540),(749,3186987),(750,1148538315932745751),(751,828761849185206333),(753,2548009),(755,3449129),(756,3481897),(758,3547433),(759,3219755),(760,3219787),(764,3449141),(765,9187518984687434784937),(766,1657426928728916026),(767,3547445),(768,3449189),(770,3449143),(773,3547447),(774,3219805),(775,14315164335341316472836),(776,75264192600716638376313001),(777,195720317820963),(778,8523395679380804190360),(784,136903896236219),(785,3318091),(786,3187015),(787,17181671533),(790,3449161),(791,28521963590),(792,56631157776469),(794,3187019),(795,279256165937184806),(796,3800299527601094262825),(798,1071985919098699949),(800,180875837481028),(801,3449173),(803,7181492311),(805,423388948346626073),(807,3449175),(809,129207314727108),(811,1153061708111470767),(813,6936791021113813442668),(814,828761849185239188),(819,6287802019077125167707374898692100),(820,1477237308465160217),(823,572013783833624614),(824,124258908332215),(825,22885007428),(828,24092983337),(830,231454580465751),(831,9150657044280013013177),(834,3416427),(835,7859159751647963676825),(836,9150657044280012767398),(837,8117486226273935401108),(841,1153061708111864030),(842,10921310260134066733094),(845,972894631594852509),(848,25300795417),(849,1071985919434211494),(853,8043600154838470156311),(854,6936804533563573993620),(855,130857454854342),(856,423386197419933718),(857,122609909039255),(858,15772328114),(859,3137657),(860,66527366463575),(863,1121523864993865881),(864,1144042960696279208),(865,1121499123834806441),(866,1245189),(878,7464199104529315022380922096893956),(892,837768498012176421),(894,495455339551580245),(896,762596756419381987495850934278),(898,128654940790836),(900,119858848063540),(902,990912328639176863),(904,139650057068596),(906,981897980142665818),(908,21103421492280426249685019343900950532),(910,139653681676340),(912,118478825963314075041660934),(914,1148544913472209071),(915,6715425583129361342518),(981,8560329690579088072873),(982,7969961829224420925593),(983,130857723322565),(984,14462598659850004201478),(985,193132550029958606017521565700),(986,255039224175588326885526994948),(987,8633932013241554550938),(988,15906726044),(989,227056533954630),(990,66527366266918),(991,8634112172070592782394),(992,2809977),(994,140204444598462),(995,140204444598494),(996,140753260740789),(997,3383607),(998,3088695),(999,66524614680614),(1001,140753260732597),(1002,235852157141079),(1003,129758144454826),(1004,1751918947952803844),(1005,196819762864166),(1006,130307900022971),(1007,14832853164),(1008,6174711878),(1009,1531274456545533971),(1010,229254349103124),(1011,47833453985814),(1012,129208120131762),(1013,140201558532283),(1015,28413151353713248679927833),(1016,1396172513494884393),(1017,22817767509),(1018,1396163717401862169),(1019,3481957),(1020,25300926532),(1021,1148548761293119647),(1022,3481959),(1023,2941239),(1024,255041945107304749733985255428),(1025,22012264465),(1026,9408893446363412684955),(1027,23892369444),(1028,1630363545428901930),(1030,1148544913472184495),(1031,17181548747),(1032,633902372935392136912942972964),(1033,1616818657256849444),(1034,495452587551006761),(1035,8744752085973725454484),(1037,1121518367436087446),(1038,23891451940),(1039,3383655),(1040,1121496924677259414),(1043,1612476689999913039),(1044,2433145),(1045,3514697),(1046,120960776315028),(1047,20671004677),(1048,3252519),(1049,3088681),(1050,1071986469458690267),(1051,8120729636),(1052,196819964190799),(1053,24696963117),(1054,102816485245076),(1055,66527836340265),(1056,3383679),(1057,3137913),(1058,2924853),(1059,37386952450068),(1060,1121523865061073065),(1061,3416405),(1062,56631023558741),(1063,414377898989232148),(1065,2924885),(1066,1153058409375244457),(1067,9371900851532776800382),(1068,77380439906764760778489880),(1069,66524010586132),(1070,8121057316),(1071,66526628192324),(1072,8707921672961711882412),(1073,986406529182982294),(1074,972895731105652759),(1075,968391031161823382),(1076,22817710085),(1077,1153058408234655928),(1078,990910679573217485),(1079,1058466323385409690),(1080,1121500773102297238),(1081,66527836299302),(1083,1117021365885124728),(1084,162730472669209),(1085,3448953),(1086,66524614565913),(1087,3088705),(1088,3449209),(1089,391845606865575961),(1090,1058467972921114782),(1091,3514649),(1092,3416421),(1093,196267389296665),(1094,2686981),(1095,3416373),(1096,2302073),(1097,391845606865444884),(1098,8560329705973257519272),(1099,196825936937063),(1100,3088737),(1101,22884876320),(1102,14698578117),(1103,1004406083547447455),(1104,1153061707843354831),(1105,1153061707843297487),(1106,1148521271623344282),(1107,8781695141208057634985),(1108,196821105041446),(1109,855786745887121574),(1110,196821105041478),(1111,2916357),(1112,1153061707843330255),(1113,210015244378174),(1114,1148549312391143607),(1115,1121523865061089461),(1116,23624146976),(1118,1441221702968533024),(1119,414377899525931028),(1120,71939794188723605458084010),(1121,162739801882641),(1122,8120606725),(1123,196819964190807),(1124,9408839380075791401135),(1125,22884892764),(1126,3383639),(1127,3984960624771434192937),(1128,1121523864993964185),(1131,50583239688228),(1132,1153058409375244441),(1133,1153058408301502617),(1134,14228070405),(1136,170435510526007),(1137,1585317652476911648),(1138,1058472920119468213),(1139,3481929),(1140,66526158290964),(1141,8191340772507713487006),(1142,193522570068055),(1143,9372067505057135509588),(1144,70126220762173494508462216),(1145,1148548761762881695),(1146,15168266418),(1147,7248511061),(1148,1387155418501259289),(1149,188023401332823),(1150,8121057348),(1151,23891640405),(1152,1531274456545533977),(1153,14832050261),(1154,71946047487993281953520197660617785348),(1155,14315015698961427202052),(1156,129207382007964),(1157,23891632213),(1158,9408825884121323061434),(1159,77077839544019371282784442),(1160,195720250826793),(1161,169328750534692),(1162,196828621758567),(1163,153933305790472),(1164,999917328870719511),(1165,1441184320042999840),(1166,1441185969578876953),(1167,1053968768856399926),(1168,230905965559902),(1169,1387141124380139545),(1170,23623090201),(1171,175925551824927),(1172,170430141227039),(1173,60480321019974),(1174,60480388128855),(1175,486439342995439636),(1176,28186624108),(1178,8121073772),(1179,140752186941592),(1180,1071985919098437788),(1181,188573156950054),(1182,1148544913539522743),(1183,24696946729),(1184,15839494205),(1186,1148547112294113455),(1187,8121049124),(1188,22817710100),(1189,195720318197837),(1190,9187406393047214530718),(1191,3948067141022531379222),(1192,8120868900),(1193,7382851669),(1195,14832804012),(1196,959382179283705925),(1198,7181492309),(1199,11073953900),(1200,23958618197),(1201,1387249430033768484),(1202,193520221249623),(1203,202317522370601),(1204,574457377200217653264509681767),(1205,1153021022355955860),(1206,1071986469458690226),(1207,2555846080552147868674356565639174),(1209,7932955736241568293017),(1210,3514721),(1211,12685050021),(1212,65289853400927223747420313),(1213,1540282755446136857),(1214,968391031027605652),(1216,66526628192276),(1217,121510666166427),(1218,66526292525078),(1219,27918172208),(1220,83021248839767),(1221,423388948212391961),(1222,8154442768665032409258),(1223,8120926293),(1224,162730472685576),(1225,66526762467353),(1227,2810167),(1228,1612349146650828835),(1229,1071986469458731210),(1230,46733271146537),(1231,3449191),(1232,140204444549336),(1234,1612349146650828841),(1235,8120942684),(1236,23892697156),(1237,27985150037),(1238,23690182741),(1239,6308986965),(1240,2892119),(1241,130857723322570),(1242,1153058408234393753),(1243,195720317935657),(1244,15385557452105359728681),(1245,614082641722238621718240624804),(1246,968391031162069145),(1247,140754602672239),(1248,140753260732629),(1249,1148554809613942952),(1250,15772303538),(1251,111232982473814757773639728),(1252,17181409389),(1253,1153043565163274450),(1254,28186493020),(1255,196819762864198),(1256,140753260478620),(1257,169328750534697),(1258,65289853400927223680278664),(1259,9187446923243293974664),(1260,76775608138657509114839250),(1261,855787295844245658),(1262,59380809392215),(1263,23958749232),(1264,139650057699387),(1265,103370168168561752763252823),(1266,13691756725),(1267,23892369516),(1268,140754200256725),(1269,170434436251703),(1271,1121499123700572329),(1272,108208232837426736717086790),(1273,6912925703),(1274,27649622048),(1275,23892107332),(1276,23623073817),(1277,15905136676),(1278,495452590168531014),(1279,60480052510807),(1280,1121518367436087494),(1281,180326819881028),(1282,3481969),(1283,23690330153),(1284,7382859861),(1285,175926021685273),(1286,3023169),(1287,918837140670292132),(1288,23891124260),(1289,1396185707164540963),(1290,999919527893983386),(1291,139652338770006),(1292,1144042963649331326),(1293,140203706269759),(1294,76774611802785803773608062),(1296,37387422310436),(1297,126456320319590),(1298,8707854111820140208284),(1299,8191322758108935610527),(1300,13691756731),(1301,128657222451259),(1302,1153061706769293471),(1303,1121517267924459668),(1304,7859263338287885222045),(1306,119859586498715),(1307,50583239565353),(1308,193520355475487),(1309,1153058408100077721),(1311,128657491050555),(1312,119858982117430),(1313,170428262178854),(1314,7822248249102035091608),(1315,1144036913717919918),(1316,112712626946228),(1317,193519885606944),(1318,65893504672012993299824796),(1319,1121514519010992287),(1320,1153061707843092655),(1322,15906717853),(1323,23019110432),(1324,117660227166294),(1325,175926021529625),(1326,188025011888150),(1327,8670987643621889065156),(1328,119860995547220),(1329,124259512541362),(1330,1148548761561784510),(1331,128657088274516),(1332,128657491918932),(1333,104466155479210),(1334,1044962122310475847),(1335,3800452665381587591190),(1336,128657088421972),(1337,8670825501939333480623),(1338,1441272834487590974),(1339,71939757254709658328088748),(1340,9445881515048660951127),(1342,128657222639702),(1343,2686983),(1344,170431751839791),(1345,130307832791211),(1346,72241877939066984071413896),(1347,70126220762173494374244488),(1348,128657088569428),(1349,6107619413),(1350,8154316667875466035357),(1351,1062978720179642575),(1352,1058463022904164532),(1353,12080996517),(1354,8633891473697612832933),(1355,175925551816736),(1357,1657417032050507800),(1358,71032915230477703850647726),(1359,140753327792309),(1360,122610177507483),(1361,14631256171),(1362,102264782405665),(1363,279256165802967076),(1364,972895731106488470),(1365,9445854488502490955929),(1366,9408902456310104449197),(1367,139652608213087),(1368,14631256191),(1369,981902378591313972),(1370,22817710157),(1371,139652607492155),(1372,17047437371),(1373,1153058409375260825),(1374,8670969634171114709166),(1375,23623090193),(1376,1703910586891928834940339568640004),(1377,1153058408234410137),(1378,1153058408100192409),(1379,118780983649272328546811908),(1380,175926021685289),(1381,56631157817431),(1383,995415378645057725),(1385,194069977014340),(1386,24696963113),(1387,7932955736791659724953),(1388,193520355467341),(1389,8117535783464170193049),(1390,32705069070835729072779641385776788362992352804868),(1391,8191327264458147291289),(1392,999917329071923353),(1393,129207516233947),(1394,8670969634171383144620),(1395,1153058409375523029),(1396,22817759317),(1398,231453372358724),(1399,486426146708422676),(1400,14499559723433250127876),(1401,1603340845535633449),(1402,24696963149),(1403,180324470693913),(1404,169330495365149),(1405,1387155418434150429),(1406,175925820301343),(1407,176475643224084),(1408,382840057213919257),(1409,195720318197796),(1410,124258908299445),(1411,544986138151395347),(1413,193520221216799),(1414,1333126515751460900),(1415,162730472669201),(1416,1144016572148334655),(1417,382840057146810393),(1418,127007687401653),(1419,1873523836016967716),(1420,22013337668),(1421,98966247473185),(1422,129207314636983),(1423,1071983720075550886),(1424,8620217221355987573371737276022790),(1426,188023938146383),(1427,128654940938292),(1430,175926021586969),(1431,10330559504839807803414),(1432,544992183921860649),(1433,9408879931165477650614),(1434,99143944944950097180172313),(1435,98966449619093),(1436,1333094629511577608),(1437,162731278016519),(1438,8781690634857772146863),(1439,990912328639266975),(1440,66499000698575873895497877),(1442,23623090205),(1443,1441221703706779673),(1444,1531274456545533981),(1445,186922681409565),(1448,162731278016529),(1449,423386198426435591),(1450,2810185),(1451,139652272644191),(1453,120411020501140),(1454,8117535783464169840788),(1455,193520354959381),(1456,970651380367505328596196655110),(1457,8523224525002509721750),(1458,2892097),(1459,122060220711062),(1460,1148536115768443030),(1461,24696963089),(1462,1071986469458690247),(1465,2810137),(1466,140203773452446),(1467,1387141674135920659),(1468,9187518980837935972488),(1469,170427993677846),(1471,100065961246871),(1472,1148544913002586302),(1473,954855491053486229),(1474,1121500773102297254),(1475,1148547112495603902),(1476,8560118008201522495624),(1477,117579473290159396143366150),(1478,3023205),(1480,8121057328),(1481,122060556427461),(1482,1540287703248461849),(1483,8117553796212875288733),(1484,1531273906789720089),(1485,1040435979809628329),(1486,1612464595371786287),(1487,139653681234011),(1488,131407411994782),(1489,8670965130570480697518),(1490,7859159753297432559769),(1491,23891189805),(1492,1724175665335251888982071854546948),(1493,1153061708111863998),(1494,572013781216305193),(1495,7969822187946138304648),(1496,486422848643440681),(1497,162730472685604),(1499,1153058408234295449),(1500,195727835234372),(1501,65289927187889774153334920),(1503,66524614721561),(1504,193520220741657),(1505,170432825581606),(1506,1062978720179380399),(1507,46733271146525),(1508,15786164666075751062768738668069830660),(1509,1657495094422855727),(1510,103915862737067),(1511,9408807852129016660127),(1512,140203706007647),(1515,990912328840544404),(1516,120410819035284),(1517,22012338246),(1518,175926021685277),(1519,1540281106178695193),(1520,1121523315305283753),(1521,75263528436841002149552264),(1522,8707921675162345603239),(1523,342297763620593673),(1524,8670825501388973662362),(1525,71950185134221700277074390439453442067),(1526,8781695141206178521257),(1527,130857387614374),(1528,1441321209710420013),(1529,252553672137058329290067722244),(1531,8560329705973794521246),(1532,175934544527385),(1534,1148544913002389679),(1535,9408915964910835785879),(1536,175925887361063),(1538,1261054628464893974),(1539,1053934681982845022),(1540,1148548761762881719),(1541,12819243180),(1542,129758144463067),(1543,188022595969046),(1544,7010591510957521100953),(1545,195730250375236),(1547,8080646800015889784982),(1548,188022595969094),(1549,188023401308247),(1550,9408897950512796360890),(1551,169328347734036),(1552,1148536114157699222),(1554,9408663729243554046105),(1555,188022327468054),(1556,69824827285529),(1557,9187325324955051458708),(1558,1148547113099509926),(1560,13221437548),(1561,8121049156),(1562,837769596450103320),(1563,7969952822025031942296),(1564,1148531167496429742),(1565,129206911951029),(1566,193141617527008043445176549380),(1567,140201558532279),(1568,140203236450487),(1569,1585395721896280158),(1570,1053964920902049951),(1571,130857387475110),(1572,93700237486280254487330902),(1575,968391031027835033),(1577,193520355418141),(1578,8518926503552276392840264855633924),(1580,8043739782374401204373),(1581,23891640325),(1582,122607761555607),(1584,215506963595273),(1585,7859159754946901352601),(1586,69823657410009292986499225),(1587,1121517267924459716),(1588,1121523315305259177),(1589,6936804533563641110676),(1590,968391030021103769),(1591,139650191056955),(1592,8117540287063797440665),(1593,990910129817165977),(1594,8121057321),(1595,1396185709312139289),(1596,202317388046415),(1597,1022439175633911958),(1598,1148547113099706558),(1599,812182365713552352196216471607),(1600,193521361985568),(1601,118789948699338158052081668),(1602,66498779337643686885818421),(1603,990912328840552602),(1604,1053934679902486634),(1605,767553957406875630823654162436),(1606,6308569113),(1607,846777897163571237),(1608,842271547012087957),(1609,21475344401),(1611,1603410124566347844),(1613,64080005230596461482508444),(1614,193522569961504),(1615,66526628192333),(1616,139654621659356),(1617,1144050659156230239),(1618,9371999958215456440414),(1620,139653682085990),(1621,1585395721896280156),(1623,65289816507438526035574920),(1627,8634040095783649132630),(1628,1062978719843868847),(1630,17047568570),(1631,128655343738938),(1633,1148538865957069002),(1634,1612347497383387177),(1635,1860115304401256575),(1636,6936791021115222990996),(1637,828762948897120277),(1638,113812272791734),(1639,139654621249656),(1643,918837140468826260),(1644,1058467972921155770),(1646,1053968770870460470),(1648,8781690634857772146857),(1650,131406606360750),(1651,824258248618221716),(1652,1153061707239121071),(1653,7896044216645155479575),(1654,824258248953856148),(1656,202317522370607),(1658,1144016572014461054),(1659,855786745685713044),(1660,128655075156022),(1662,8707921672961711890605),(1663,139653681111143),(1664,1117021364676165700),(1666,14832795845),(1667,128658296529007),(1670,8117553796212875280533),(1673,837769594772381754),(1674,6936804533563976687785),(1675,9408879933363896836265),(1676,139654017630367),(1680,136355146842232),(1681,74960116246199239473037460),(1682,954863182198333499),(1683,544982288719847449),(1684,12618608891993600540756),(1689,846777347407683748),(1690,8117540287063797244057),(1693,8633832914803734954069),(1694,1053944579467051135),(1695,1396172513293557801),(1697,75263454537274166670033052),(1698,414377899526103081),(1699,1035927976698961979),(1700,14094366441079262920766),(1701,116558635663509),(1702,108205576281092440699232308),(1703,69825901027369),(1704,8117553799512148492474),(1705,12618608891991587274806),(1706,1053968764762898500),(1707,8633923006042501120154),(1708,1040455773703495846),(1710,1053942376886517823),(1712,4787230566592684710803515138089147),(1713,8191340775807120752792),(1714,1144042963649347690),(1716,84633441404112625550049302),(1717,954862088324022309),(1720,1144045712696926382),(1721,122610245099694),(1722,7822266264600257527964),(1724,23623090207),(1725,14094366441082954178654),(1726,128658297241727),(1727,193520154107989),(1730,1153061708111864023),(1732,74961518347386873374605493),(1735,116560715833428),(1738,11476992165),(1739,23892549829),(1740,71335294317890093301924021),(1741,24025817095),(1742,1477325817876119576),(1743,23891517517),(1745,1062978719374074029),(1746,129757137698997),(1747,842274297536159913),(1748,180335343747089),(1749,23623073809),(1750,8781708649254738043036),(1752,1441185969578876976),(1753,1058456975657246874),(1757,67103500542403732950991004),(1759,122060489072827),(1760,50583239565337),(1763,102816485294143),(1764,71032509316528143911428249),(1765,129207381754012),(1766,139654621528252),(1769,66499000725603520987168920),(1770,881445952104505549421138804742),(1771,1153051812507123899),(1774,140752186941621),(1775,21475328017),(1777,1148531167496462510),(1780,1261055728110739476),(1781,13208904702352306323540),(1782,117660227297366),(1785,131407344877727),(1786,1076484569850044612),(1788,1657453317007982698),(1789,9408911463510701727930),(1790,164710790219348616587382213220591109980164),(1791,846777347407716521),(1792,9482621869813164056745),(1793,71939794188743398815129781),(1794,102766516906484831129141302),(1796,1148548761762848943),(1798,128655074746422),(1800,128653061865505),(1801,93700385060214147364929591),(1802,11364248290681049014308),(1803,25692219556204164505796614),(1804,841827035144166993446876348422),(1805,136351925076075),(1806,973123632709161347051967086596),(1808,129206710624437),(1811,67103500542409232119693461),(1812,495455339551318057),(1813,139652204838981),(1814,7221379650771100442851810400665606),(1816,126456656478375),(1822,279256165802967081),(1825,128658297012326),(1830,215427258686277483925356986372),(1831,1053968770869870694),(1832,24696430629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3641138dbf0131 0x28ac3ba40998166 0xa1e04c802f01b3 0x1c9427a820d030d) (w 0x61e04c804d0166 0x273c12883290bb9 0x1a9434e87fd0f96 0x1dcc69287650a46)) (q (w 0x61c227805d0f0a 0xcf628c8099050e 0x94404880d10b75 0x1464166869d0f96) (w 0x13419e877b0eda 0x34604c82870166 0x16ec1ed80a907e5 0xf2e2408329067b))) (q (q (w 0x17435287fd1446 0x34470484cf030e 0x2cc04c8287073e 0xe7c02e83ca87d7) (w 0x1ff43cf8e09099e 0x61c28c86a507d6 0x346059828701a2 0x22120c3c4630ee5)) (q (w 0x2cc04c80d1009a 0x34666c8a648133 0x1e844a2895d0f49 0x2cc406805d0f12) (w 0x26469082878132 0xf2c27880d08797 0x2cc0178793050e 0x13d43e3402f8132)))) (q (q (q (w 0x2cc02e802f006a 0x1e241fe8786805f 0x103468083210133 0x17402980e5080a) (w 0x13cc26780b3005e 0x325a143c0b30ada 0xc8423186dd0656 0xa1a1e5cb6b111a)) (q (w 0x341414f42878746 0x14c1f5c05d01a6 0xbc059828705d6 0x2f9c1a342878746) (w 0x113e25d883e87f7 0xff2261c1d510b9 0x242c3bd44fd89aa 0x4c4c286ea8b53))) (q (q (w 0x2c943d845b9802e 0x3d41fe859909ae 0x324c34e88cd1096 0x222425d8c5b0982) (w 0x16344a381d50d3e 0x16e46f6851d0d52 0x14c2b682cb0222 0x177601780b31666)) (q (w 0x17762ee84cf07f9 0xb345408b25052d 0x163455a80f50796 0x281447387cb119a) (w 0x1a7435488891096 0xb3428e869f0d4a 0x1c6c3c8877b0eda 0x14c08885dd0de2))))) (q (q (q (q (w 0x2cc599802f0696 0xf221e5c05d050e 0xf2c69045dd8872 0x27461343cb850e) (w 0x1dca2fbc5a30fb2 0x147434f88890b52 0x2fc46fe8db08c77 0x1d7470a815515fa)) (q (w 0x223c29e86d70de2 0x163464983770d3e 0x34a368c51d0d52 0x1b72069c8b11c02) (w 0x168c1208151161a 0x1cdc483813b04de 0x2ad418182ab055e 0x86c564887d01ea))) (q (q (w 0x16e429e874b0dae 0x17c368822301a6 0x15b41658c930c76 0xa1c059837709e6) (w 0x281434f884b0796 0x1aa42c686a50bd2 0x1dea069c05d0a3a 0xf3c37542af87fa)) (q (w 0x30921fec0170026 0x39343a58737030a 0x18ee38d86d713a6 0x18ec3ae8b9b1bf1) (w 0x1a7c447853d0f22 0x15b426786a5140a 0x1a7446683fd05de 0x2941a9463b8a3a)))) (q (q (q (w 0xabc31d805e86a7 0x14c177856d099e 0xa1c059802f01a6 0x11a202fc05d0796) (w 0x233421e83cd022a 0x34e35389750d3a 0xeaa1a9c22306a5 0x17c69043cb80ee)) (q (w 0x23cc029405f850e 0x11440b4428789f6 0x2b1a0b4c05d00be 0xb543d88503097a) (w 0x18ee5b58869028a 0x112e3d885d70895 0x175e10c84bf0a09 0x1740b484510f01))) (q (q (w 0x1c6c378896e82d3 0x114634e88cd028a 0x1b460bc82d5049d 0x1e7c2a983f508a2) (w 0xa2428e869d0f96 0x177619885dc88a3 0x177422883270ef5 0x1e7c28e869d119a)) (q (w 0x1bc438d87910eda 0x5a602f81690dae 0x1a2228cb4b17d5 0x274039858101be) (w 0x1b642958ba70982 0xfd40a288890e3e 0x212c5a580190512 0x1a63c9805d0f12)))))) (q (q (q (q (q (w 0x24a42bb8e1d0f61 0x175c4e784e31332 0x195450287fd0c16 0x1bcc36c80690ca2) (w 0x1e4c02e87890e3e 0x212c1bb87a109a2 0x50c037893080d3 0x54412082790e72)) (q (w 0x12ec71484770e9a 0x894268871f0db2 0x1d7c02e8789057e 0x1e4c44480690f42) (w 0x322a034c05d0032 0xddc5a584d10c76 0x140c25e859880df 0x13442eb84e30f62))) (q (q (w 0x19242ff8af901bf 0x1c7c37986d900de 0x2cc017828706ee 0x1e8402e8789028a) (w 0x2a546e3406f8f4a 0x37c0778c9b1916 0x1bc3af82bf044a 0x1a3c0a28cc50e9a)) (q (w 0x1a4301864d0cf6 0x1e9438f86f30db2 0xddc3c987a10ede 0x5a402e8019050e) (w 0x1a6059802f00be 0x25d4585840d1985 0x71a037c51d0d4e 0x38c6ba80df83ba)))) (q (q (q (w 0x5a615f8a6b00fe 0x7c605981f11811 0x146435287fd0801 0x172c228428780ba) (w 0x140c25e8175120e 0x1a7c42586a91696 0x366c50285d716d6 0x100628c86a50ffa)) (q (w 0x259c0f986130895 0x2dac34f8889164e 0x1ff46cd87db140a 0x1bc20085190d4a) (w 0x9ac04888dd050e 0xa241fa87db02ce 0x13ec1bb838b044e 0x133c28c86a50ffa))) (q (q (w 0x2cc604816903e2 0x17c034802f05ce 0x22240fa406f80ba 0x1a7c4258b4b0dae) (w 0x1bc3c3875d0a32 0x2dac144855307ea 0x133c28c86a5140a 0xb9c0598c0902d2)) (q (w 0x1be02e8069005e 0x30143988273196d 0x59c024826b0122 0x1a9c3fe88870906) (w 0x1e043c7851d0d4a 0x133c0b4806f0eae 0x17460482e7044e 0x1a402f802f0166))))) (q (q (q (q (w 0x212c069829680df 0x5a6354858d0d3e 0x7c627d8c3f0ad9 0x7d602e806f0695) (w 0x1232143c53d0f7d 0x1d7415680a1173a 0x1a943fe88890b72 0x212c43486a90b1a)) (q (w 0x28638d85190d3e 0x33e2b68915019d 0x14641bb84dd02d1 0x1ac66441698e36) (w 0x38441d582ab0e96 0xc0c28482fd02de 0x3d40698c3d052e 0x21a4354858d140a))) (q (q (w 0x1a7c4258ab50e36 0x5a424185190d4a 0x13c55a80cf0596 0x1ff434f884b0b72) (w 0x28411185190d4a 0xddc0fa82870ef6 0x1bc721802f03e2 0x1a4059805f0496)) (q (w 0x21da034c06f01b2 0x2dea02fc06900be 0x241c2bd85f7013a 0x150c14e40698b36) (w 0xd5c1d18cc30816 0x23cc2b6856700a6 0x2af2037c0b3005e 0x2cc037c06f09de)))) (q (q (q (w 0x70425940a1805e 0xe8c6618ae50a86 0x28402f40cf86ae 0x13bc06785668143) (w 0x173c06e81ca819f 0x94404e857f00d2 0x212c07a85c9156a 0x1c5c3bc876b1a8e)) (q (w 0x25ba034c84b10d2 0xc9a069c2cd05aa 0x177434f884b10d2 0x36628c869d119a) (w 0x37ea0b4c1710335 0x28402f816f8166 0x120419883268397 0x1ba43b987650f0a))) (q (q (w 0x13a426786cf0e16 0x17428c86a50ffa 0x1774069866683e3 0x5143e587070ef2) (w 0x34e28c869d119a 0x3640e6817300d1 0x1f2c1668a431926 0x23340a286a90b1a)) (q (w 0x212c43480d30d3a 0x217a034c5190d3e 0x2b8c329840d0636 0xca4059805f01a7) (w 0xfd4034876b0902 0x1ff426784a30aa6 0x7c42dc85190d4a 0x17c0e584e90142))))))) (q (q (q (q (q (q (w 0x36661c8c7c80d3 0x2840b784cf1bd5 0x36428c86a50ffa 0x17c059802f00d2) (w 0x3864489414580ba 0x10341d48b050eb6 0x1c5c1d18ae308e2 0x2cc01780d90ef2)) (q (w 0x34e44b80d281b3 0x36428c86a50ffa 0x223c050816f099e 0x1a7c42581450b72) (w 0x17c05980690a32 0x15b426780d280d3 0x30743c787fd0f02 0x28402e85190d4a))) (q (q (w 0x336403480b300be 0x1a6050805f0166 0x2cc069c4ef1bf5 0x1a602f80a100d2) (w 0xea206cc4dd01cd 0x39e425888f0e02 0x1740348c1d0031 0x6602f80a10166)) (q (w 0x1a1444388091ad1 0x133c28d869f0d4e 0x2441a4805d00fe 0x6d41878863014e) (w 0x10142058547054a 0x14c072856b073e 0x2cc017801914ca 0x368a02fc02f1bc6)))) (q (q (q (w 0x1a61cf8ae50996 0x1f2c15781951c19 0x218c048851b0d3a 0x133c02f80530672) (w 0xbc00c8a6509f6 0x2864a9877a80bf 0x17c5ff83390b75 0xbc00c8a6509f6)) (q (w 0x4ac50a85ba80bf 0x17c0a2c39f025e 0x2cc00c802f00a6 0x17c0348c1c80bf) (w 0x1e120b7c0b30032 0x1a943fe862f0902 0x6453284cf0652 0x5be0b7851900ba))) (q (q (w 0x5bc0e5c3591219 0x17c059801900d2 0x17c0348cd882df 0x17e00c80b302de) (w 0x1a61cf804f07d5 0x64059805f005e 0x7361308c4682df 0x1e1c3c284d10131)) (q (w 0x164425d874a8133 0x31c0618cf71712 0x26940b387df018a 0x120c20185bb07b6) (w 0x133c1c5838f1c9e 0x12741cf802f14ca 0x17428c86a50ffa 0x17c00c80b302de))))) (q (q (q (q (w 0x163c4f585ba8187 0x1f2c04c80c30596 0x1464352869d11ce 0x640b7805d19ba) (w 0x1741f98d628133 0x26600c80b30132 0x26448782f114c9 0x64059804f005e)) (q (w 0xe3c19e409980be 0x6402e839f1812 0x30e059809900be 0x30c47583870679) (w 0x2cc027839f0132 0x26602e805f0032 0x2cc04c80cf01a5 0x2b543a4405f80be))) (q (q (w 0x30e4ae87a08133 0x1e9402e87890672 0x1a1425240c580de 0xa9460281b50b82) (w 0x1ce41a485470ebe 0x133c205840500fe 0x1fec07284e5014e 0x1743c4839f05d6)) (q (w 0x1a402940c78122 0x3142dd80c70186 0x1e9402e87890976 0x19e44d2406980de) (w 0xbc059806880df 0x2f3a034c05f0032 0x1a470d40c3891e 0x1f82062c05f0f4a)))) (q (q (q (w 0x1c342dd840d0652 0x1e241cf8c7d025e 0x118a063c05300ba 0x133c24086811056) (w 0x1e8402e878901a2 0x2cc0e58329018e 0x1a402f8019005e 0x2cc06280d3018a)) (q (w 0xbc029401980d2 0xd4059856f1142 0x191202fc05d0032 0x92403583ab0326) (w 0x14f469d406984fa 0x1a41f6852d0936 0x153425c834b0142 0x10343ef81e5058a))) (q (q (w 0x188401789cb062e 0xd43e384e9099e 0x15ac02f82ef00ba 0xe8c05980190ade) (w 0x15bc2b5805f028a 0x350a00cc0190166 0x126c42a402f821a 0x17e27a856680bb)) (q (w 0x3822034c2e70ad5 0x210c2ce40a189e2 0x158409a40b38a42 0x643bb40c58abe) (w 0x33e1f287ac818f 0x282a068c51119c1 0xa6c39d86050c36 0x1541cd8b1481a7)))))) (q (q (q (q (q (w 0x2dcc60740e58f3a 0x39603580e50172 0xdc412085290775 0x78422d84cd0b6e) (w 0x32c2a884030f72 0x38c210839b126e 0x29ac03f82bf00aa 0x32e1658b11044a)) (q (w 0xf0421780e51949 0xdb41b884c90806 0x15441cd873b078a 0x39602a82bf0842) (w 0x283c04481eb0079 0x2e2086c2250486 0x296c035861b0b86 0x9ec294874f16b6))) (q (q (w 0x37742a880e5021a 0x50c15f80550842 0xcfc23d40e58e76 0x9ec10482491902) (w 0x1ec43a782ab01ee 0xf3c54b8a5b05fe 0x16bc4ba861b017a 0x10e421e8889110e)) (q (w 0x180c304860500d6 0x1dfc2ba88930b16 0x1bd436d80cb01ca 0x50c04d83c50e46) (w 0x34a065c7710e76 0x1d841e282ad059a 0x3542069c7710efe 0x198423540e58612)))) (q (q (q (w 0x103c44d8b98826b 0x1cec3c58143028b 0x15450e416f8ec2 0x9fc0b7879c8327) (w 0x9fc0c9416f84f6 0x5be13a816f04f6 0x5be0b78be10069 0x10bc1f383a107b5)) (q (w 0x2bdc23083290e76 0x1e54473866108c6 0x2a2c322884b0f52 0x1d3c20783a910be) (w 0x2b5426788348327 0x1e2a0dac46d140a 0x30320e5c6450752 0x6d40e581e5881a))) (q (q (w 0x28e3a78e2b0146 0x38ac05181930f39 0x2f9c23540a38f16 0x212c4738661068e) (w 0x2abc56541938c8a 0x204c4d241b58f2a 0x25e406b41f182e2 0x7d6044827d07d2)) (q (w 0x8ca104c9b10799 0xdcc216423380da 0x116400c845e84c3 0x14442898318850f) (w 0xa6e1d6878a852f 0x212c5818ccb0759 0x184214ec3211112 0x14ba157c46d0936))))) (q (q (q (q (w 0x2c54f42ef8936 0x73c0c885d88017 0x64623b85050c26 0x1dc209fc413027d) (w 0x233460d41cf8b16 0x193c5ca42f18c52 0xaac47c801c862f 0x103457885510b26)) (q (w 0x1c8c36d84b90752 0x56c23a85f90c86 0xd1c40e860102b2 0x38ac300878b0c5a) (w 0xcc6262860e864f 0x280219ec399186d 0x2b4098834b860e 0x9d419e8aa9070f))) (q (q (w 0xe642988a3b04f6 0xe64554438f87c6 0x10845a043c587c6 0x97c0d543eb96b6) (w 0xdc186821f02ca 0x32f2045c01f0116 0x150c18687af0ce2 0x1174028808b077a)) (q (w 0xe3c293856f13b2 0xfac1e283870156 0xd2c1cc83e30612 0x279468a803c8117) (w 0x88c5178089064a 0x345212fc38f0a4e 0x88c12f89570a8e 0x149c1e283870116)))) (q (q (q (w 0x13fc65e408b871e 0x2b4026818d0356 0x7c4f7869b0ade 0x14440af8d330732) (w 0xe3c29385471a2a 0x255c24d83e3067a 0x32f20d5c08b18ce 0xf7c4ec830f095e)) (q (w 0x345428881ab1036 0x255c2a3854313de 0x22c633833d06f6 0x149c2b783e30732) (w 0x2adc3bf408b871e 0xdec2b781ab9562 0x1e6212fc30707c6 0x33f21a5c5350a6e))) (q (q (w 0x33fc49544018626 0x10041a587a30f4e 0x319c1bd854304be 0xf8c194830f060e) (w 0x1034633425f8ade 0x25d423a831b08c2 0x140c34886970c02 0x10063d38cff0976)) (q (w 0x11741c48db31521 0xdea205c0371542 0xdc3dc840b06de 0x100620087a286df) (w 0x12ec67c8d5d04a1 0x1af43028a050a06 0x10046838d7b0d76 0x244053842f06de)))))))) (q (q (q (q (q (q (q (w 0xe6412f83df07b6 0xf212fc56f07c6 0x319c5178085064a 0x9a212fc25f12ae) (w 0x11744eb8a4f034e 0xe3434d837b024e 0x2a457080cf078a 0x126c0458c6d04be)) (q (w 0x15bc1f183990a4e 0xe1c1e2408b871e 0x97e1f1833d019f 0x1d443958b470ec5) (w 0x14cc13a825e86df 0x22c35f83e31092 0xab457f891a8117 0xf7c62e83da84bf))) (q (q (w 0x1da2200c399070f 0x18405f440b886a 0x112e637824e80c3 0x1e32228c2d90ed1) (w 0x14e43b144598d56 0x31bc689445d8ee2 0x103c325447b9622 0x123e29c8776891b)) (q (w 0x1cca260ca610f15 0x24c00344e38a6e 0x18b405e8a13166a 0x6c0a185c30c0a) (w 0x13962d880bc800f 0x116c52386b310e1 0x198c327897a89ff 0xd1423f850a8a13)))) (q (q (q (w 0x179c3168a051322 0x50c23586630cca 0x19a223fc21b0036 0x14dc3b8452b85e2) (w 0x1dc400c87688abf 0x1c8a2bbc43b0862 0x306a2bfc7130032 0x1e542c7caaf14ae)) (q (w 0x162c3bf45918f3a 0x162e3b887950e76 0xa9c27b84ab1505 0x144415e8cd709f2) (w 0xc84569846a857b 0x88c23786108b5f 0x156c56a45b78936 0x18b42c6869114b6))) (q (q (w 0x16ee6468af70c66 0x275c56b81250209 0x2eea082c27d0446 0xf8c13e81f5010e) (w 0xc84445890a824b 0x172e40084848b83 0x22b22e7c2cb0fe9 0x11aa1aac32f06aa)) (q (w 0x74454b84690e32 0x327416c82ff0606 0xdc0e0893883a3 0x86c0ac88108baf) (w 0x10c432545dd82e2 0x183e26281928bef 0x23dc308c3a9098e 0x18ee197894e8c5f))))) (q (q (q (q (w 0x29aa0f3c1e7043d 0x6a4010464b949a 0x1e620d4c8d1020a 0x1ee429b87831216) (w 0x318c310840d02d6 0xafc13e82430106 0x194e35d8601044a 0x199e29b83ab0f05)) (q (w 0x894121806b0ca6 0x9f415f8c630c42 0x3a2329c6bb0c86 0xafc53582a705ca) (w 0xd4c0744669844a 0xb2c2ae43539306 0x12bc267835313b6 0x11c43dc8dc9069e))) (q (q (w 0x194c6ca86c3038e 0xf42b781a9155e 0x318c310866903ba 0x9f412180830482) (w 0x1e721a9c225057e 0x194e3ca878b1516 0x188412081a906a6 0x89415f827d18c6)) (q (w 0x188432941a98ade 0x15bc13e82bf18c6 0xe844e28a1886a7 0xafc325465397c2) (w 0x194c6ca464b844a 0x20c325835307ce 0x90463186210486 0x15bc11282bf04fa)))) (q (q (q (w 0x29c0748d5686a7 0xe8428a829308e2 0x318c31083e7044a 0x89413e82430106) (w 0x13dc17a89da8527 0x199a329c22501d2 0x5ac206835300d6 0x194c02681c70f72)) (q (w 0x9040ee856f0352 0x20c63186210c96 0x89415f827d0486 0x1142333c6bb0c86) (w 0x133c333855d0a6e 0x1ee41a78471095e 0x2abc329804d038e 0x15bc0d483530526))) (q (q (w 0x20c32581dd007a 0x90c1208c630c42 0x6a611282bf04fa 0x6a42a683730a9d) (w 0x20c32581dd007a 0x318c12082430c42 0x6a611282bf04fa 0xf4149c10b1855)) (q (w 0xdcc112898d03c2 0xd4e15f854d0a9e 0x152149c0370525 0xd4c00c80558842) (w 0x30aa1a9c2bf0a9e 0xbc0ee8293011a 0xd2c3238794805f 0x28045578ca9180e)))))) (q (q (q (q (q (w 0x145444f831308de 0x91c13883b30ca6 0x27bc0e081dd0482 0x263401789570856) (w 0x6a411282bf00aa 0x1452017c3530ade 0xe6c1bd8293861a 0x784086864b0a52)) (q (w 0x89415f803b006e 0xece017816b06a6 0xeec1de837109f1 0xa9c294839d09f3) (w 0x249439a4647844a 0x197c4cf84830ca7 0x341c6a48cc70d76 0x1e8c4ee87948ccf))) (q (q (w 0x1abc0b386670f4e 0xbd46b8838d0762 0x10bc22d845f0a4a 0xe6c2018c6706f6) (w 0x3164264836d06e2 0x4ac3238243021a 0xafc53582a70596 0x12e42b781a9044a)) (q (w 0xd4c1d9802f02d6 0x71c10381b08257 0x43400f8d950992 0xafc29485250482) (w 0xd4c0ff81a9044a 0x1ee4044882c838f 0xdc41ce83ba83ff 0x71c0b581ff099a)))) (q (q (q (w 0xecc017816b0256 0x71e0f581608257 0x19bc55a84d90321 0x28143628da91a52) (w 0x1804321862d0c9e 0x15720ffc6bb0d7a 0x7fe55781ff09b2 0x1cd43c78c290ed5)) (q (w 0x124c1d0825503fe 0x12a40c482cb0a2a 0xa9c27b89db057a 0xe4077803714aa) (w 0x71c1238d431a96 0x8ac13d82710a4e 0x15bc0d48225057e 0x1884017816b0972))) (q (q (w 0x138a0ffc3530256 0x14dc3b442559852 0x1cea12ac255057b 0x1dc43c5879d091a) (w 0x1e3212acaaf04aa 0x14541d08255142e 0xe5c1c942558c42 0x19c41d0831108ae)) (q (w 0x365412a82e5129a 0x276c25584a9095a 0x352c01c8a55054e 0x7fc1208243011a) (w 0xbc0b5812b0c42 0x15bc0d48225057e 0x9c4121402f86a6 0x4ae0a185ae811b))))) (q (q (q (q (w 0x33342b483910ad5 0x7fe4e987468353 0x9563a582750ed9 0x4c00a82530dc9) (w 0xbd605d84b685cb 0x9b46d3895702d5 0x8bc07b8ac08623 0x160aa8005183e)) (q (w 0x102207bc26f15ad 0x2a3a1a9cd0d1922 0xe7c20181010f72 0xdb643783570892) (w 0x12bc1c9c30f0921 0xf041cc83f0872f 0x129c24843b18786 0xf0e4a387988767))) (q (q (w 0x11b402983ff1539 0x115e0998a2687ff 0x1da21f9c3f307b9 0x37d4047445b881e) (w 0x14fc3b9408f8922 0x11b418783b288bf 0x1442758a768767 0xbd4616448d88da)) (q (w 0x291217ac46d09d2 0x111c5fb44938a26 0x14c0c48d588957 0x48e091810e895b) (w 0xf9c266cdc10e65 0xc7448244e38a62 0x27e445f82b70cd6 0x1ccc03c81431602)))) (q (q (q (w 0x1c4c36984e304fe 0x110421f84510dda 0xc7456184cc863b 0x103429b8aaf0eb2) (w 0x23da18ec621005e 0x23e4155854d0972 0x19242ff840d0e76 0x1d845db873b1732)) (q (w 0xbc557831d0f3a 0x14ec39b431d8c42 0x16be48084e38e66 0x4f403b833f075d) (w 0x267c50289cf07f2 0x27e433186650b86 0x1ca43ac875d086e 0x1b8c36486ff0eb6))) (q (q (w 0x27e439440778b5e 0x19844fc84e2827b 0x1de5db80771096 0x4d642581430269) (w 0x22bc06c8af91791 0x247c7278251174e 0x17fc1fe8da915ea 0x23343fb8a0511ce)) (q (w 0x1914324881f0f96 0x1dc55987f30c7e 0x14c1bb84f309de 0x133c10882cb05d6) (w 0xc742b380690ad6 0x10bc310802f081a 0xfe415b8a0a80ef 0x19943358a050b1a))))))) (q (q (q (q (q (q (w 0xb2c397878713f2 0x1fac5db8453099e 0x1e2c3c085670ad6 0x10cc21a84370862) (w 0x1d5438586cf0f06 0x103421780770dd2 0x29a203bc621005e 0x11c4338431d8c42)) (q (w 0x15a427885b2875f 0xff622987eb0ad6 0x18843c185370f16 0x25944d888fa89c7) (w 0xc7427187830f02 0x188403b840d0f0a 0x294422a8052863b 0x115645187eb0ad6))) (q (q (w 0x9fc1f685370f16 0xc7424d82ef0a5a 0x1cca18ec6210f06 0x1532271c7591316) (w 0x212c71645af94aa 0x180c64546479112 0x1dc20689ae8ccf 0x2abc4d74077863a)) (q (w 0x188420680770ade 0x157e2af8768863b 0x1dc2b7831d0981 0x1c443ac431d8c42) (w 0x1dc2b784c08cd3 0x2bb449044c18c42 0x14dc3cb84d90642 0x19bc19389cc8cdf)))) (q (q (q (w 0x56c307466f8c42 0x38ac3f988d711ee 0x64e0c983a88c1f 0x136419086111411) (w 0x183c21a87970c23 0x9fc1f38be10cde 0x1dc2b7840d031e 0xc76260831d0c42)) (q (w 0x2e62266c4350999 0x4d63ce873b026a 0x130418e856f0a6e 0x138c310840d00ee) (w 0x103418e8135099a 0x188403b856f005e 0x1dc2b786690982 0x64203bc621005e))) (q (q (w 0x2d8a09acba7098e 0x30643ce41918f56 0x18a444488cd1b2e 0xcbc18d83410c56) (w 0x2f6c2cc431d8f46 0x222447387b1174e 0x193432884dd09b6 0x306c09d814113fa)) (q (w 0xdec3ce8aaf0b22 0x1bd436d83e9063a 0x1e543d1832f0e46 0x1306207879c863b) (w 0x1e2c0dac035036a 0x2aba18ec7a3063a 0xf4a266c58b0196 0x1cec4fc86611c56))))) (q (q (q (q (w 0x12e4051458b874a 0x2814485893f0f4e 0x1d3c71581cb0fee 0xe942c588d10936) (w 0xbc26640a38ec2 0x13fc71341cb8f2a 0x5fe1d1802f02fe 0x5fc24d83ed1091)) (q (w 0x2fb4029417f8396 0x112422683d5150a 0x6f60de84048397 0x21242db801f0396) (w 0x5fc1cf849b04f6 0x1e741d28761081a 0xb8c5f4417f881e 0xf5611282a68397))) (q (q (w 0x2ea2202c4db0a05 0x11cc119823501f6 0x131c4748079183e 0x147434f888f00f2) (w 0x8d61398c108467 0x13361c6813100a5 0x218227fc49b0d7d 0x2f7a2c5c2250612)) (q (w 0xe441434591932e 0x15ac2b48df30c1f 0x6421646698ade 0x20c13782428cdf) (w 0x152c567854c8cf3 0x1aee09982868d67 0x1d8235ecd3f0f2d 0x1d5c559843b0032)))) (q (q (q (w 0x195c51680528d87 0x29d456a445388a6 0x16be16385ae8dab 0x9862a782610a99) (w 0x11a236bca0712c9 0x1c0628c86f19132 0x20f415380fd0c95 0x1dea07ec225057e)) (q (w 0x159a386caa3147e 0x1e72388c5690266 0x1c3238cc34b173e 0xdbc3b847ab8032) (w 0x1efe169877686df 0x1cea3d5c7ab1979 0xf7a0e7c77f039e 0x292435947c398ba))) (q (q (w 0x24ec47d47d18a9a 0xae414347e1865e 0x11b45d586930266 0x1cb45cc87528573) (w 0x11523f6c7770ee6 0x5143ae44558ade 0x51670887370f32 0x14a260c4c10f15)) (q (w 0x23da278c4ef09e2 0xb6455347f7881e 0x202e2b78d849013 0x8fc15482c301d1) (w 0xe446f984fb0416 0x89c17380690ad2 0x19a4165863a8553 0x28ec1c784590f1a)))))) (q (q (q (q (q (w 0x18ee40a87468587 0x14ec3cb895d0f05 0x1e5c2b782c28cd3 0x1e5c268863b0ed2) (w 0x1c642b782a90ed2 0x1c34017853b0eb2 0x198c62142c38cd2 0x1cdc3c883170862)) (q (w 0x17743a58a3b071e 0x1d7438c87990ade 0x5121c7c70d005e 0xbc5458791176e) (w 0x1db41c787870f32 0x1e7c386856f0552 0x17743a582c30e32 0xaa43b6802f0eba))) (q (q (w 0x1c643cf870d0ade 0x277c48841458586 0x1d64161c21b0976 0x11a21c7c747005e) (w 0x17c6f145098a12 0x1ac202fc56b1142 0x9fc24b845902ce 0x1da41c782ef0936)) (q (w 0x10bc22a87990f1a 0x14c1c6856505ce 0x51402f82e905d6 0x125e38687190ade) (w 0x1e4439b85911c25 0xaac4fd854c8b23 0x86c0ac8aa70c77 0x2a2c3c38a3b0e96)))) (q (q (q (w 0x1d743b687910b22 0xb2c17384970a76 0x15bc0a28455005e 0xbba24bc70d0e32) (w 0x8a42a7459184fe 0x1a4420681590bf2 0x16443a58df90dae 0xbc3ae8569099e)) (q (w 0x125c29d84550f22 0x1c3438c856f028a 0x17c2178c068453 0x1c64114856f028a) (w 0x952334c70d0a76 0x19a40c782ef0a12 0x1e4411487371c22 0x17c21784550a76))) (q (q (w 0x1c3438c856f028a 0x1ccc0a185088453 0xe3c2fd85910ed2 0x125c11487990f1a) (w 0x51422a805f085e 0x17e38687190ade 0xd4a0a2c9e90c41 0x645ec808f061e)) (q (w 0x12aa047c46f0736 0xc1c1848b93167e 0x14942378515011e 0x18841cd814500aa) (w 0x374c02f8019197a 0x18841cd8055005e 0x23e02f8019197a 0x1d3c25d815915dd))))) (q (q (q (q (w 0x1d2a0a2c71d0a6a 0x51638e8145108e 0x9fc5f08d7d0639 0x1ac59b81450116) (w 0xeec5ad831b190e 0xbc38e86210736 0x17c00c8cbd00aa 0x100c18482b2828b)) (q (w 0x14d46528229885e 0xf8c1f4808f1aca 0x188402a839b028a 0x17c00c8cbd005e) (w 0x17e19c86ae80ab 0x18c1c1804f1b75 0xe452a8da480c7 0x1cb42e08740811f))) (q (q (w 0x1dd20a2c77b0ee6 0x24fc3a742559852 0xd4e13a8be08567 0x2de447881e302c9) (w 0x126c13a801f0707 0xf9c0538c16871f 0x9fc5f040a7873e 0x15dc3b3449787d2)) (q (w 0x126c13a83828957 0x15de0438bae8707 0x1541b6820300a5 0x2022fdc035014e) (w 0xce43d640818266 0x14c2099c3a107ce 0xba4256466987d2 0x2eac34982b90e22)))) (q (q (q (w 0x372a357c46d09d2 0x1084386cb5b010a 0x27423d6c3e900aa 0x152a408c54f0856) (w 0x204416087dd12ae 0x205611386b49027 0x339a40cc0a90789 0x4945f1481b810e)) (q (w 0x108c1de48238042 0x4146574423810a 0x41605482770042 0xbd6236863d05e9) (w 0x255c21081dd0c95 0xd5c246463d8216 0x192e2d983da891b 0x14402682870141))) (q (q (w 0x20b62078a38904b 0x20d63a488790e69 0x3da41fc4e91335 0x89c0e540f78446) (w 0xa7e1d1829e8397 0x108a33cc2230cf1 0xe6c1f544238736 0x5be00c816e87d7)) (q (w 0x192a17ac4e905e9 0x4b4402464b8742 0x112e125844a900b 0x4d2154c0190551) (w 0x366c0ba402d805a 0x18603083aa826b 0x2e820bac3e3050d 0xcc449f48438262))))))))) (q (q (q (q (q (q (q (q (w 0x86c49380f30b46 0x249c07985a4908f 0x212626384c50a02 0x10bc21d8ae10ee9) (w 0x218629b877e90a3 0x55e26381571605 0x366401c835100c5 0x12e460640399b4a)) (q (w 0x16a4190847500c7 0x261a2d4c777081a 0xc84263821907a6 0x31e063877e90c7) (w 0x327a437c4211941 0x258448548719b3e 0x1084072837a90eb 0x21de01a80e587d2))) (q (q (w 0x1dca442c77f1562 0x2edc33487751516 0x1ddc13f88850ade 0xfa4299466990ee) (w 0x41417b875290ef 0xc84334849f11a2 0x103c42642f78ee6 0x1dd41f382f6910b)) (q (w 0x1ddc3b98779110a 0x4ac3b942f7806a 0x1dcc17b840f0e5a 0x1cb217bc0350eee) (w 0x1de212ac08b04aa 0xd646a8488b86aa 0x1084445877507c6 0xbdc430877700aa)))) (q (q (q (w 0xc6c19e48618efe 0x204400587c89117 0x1dd4295872c8017 0x15bc2968ae707d2) (w 0x1ddc17b8779093e 0x22363a088610032 0x32426785cf0ad1 0x194432a87fd0c16)) (q (w 0x1dd4675832f079e 0x1d8c334872d0ef2 0xbdc0458861111a 0x326430856f111a) (w 0xf3e1658bf91021 0x133c3bd858d0ad2 0x306c4ff83d90caa 0x1cb41f187750862))) (q (q (w 0x643bb8a3b0a62 0x2234064856f04ea 0x3263bc82f710c2 0x41217bc9b11835) (w 0x168c198410587ce 0x160c270813b07b3 0x11141e4892108d2 0xf622e7c8cd0876)) (q (w 0x30f436e850d09c2 0x19562208d7887b3 0x50c2fe85fb0e59 0x19541ec8c9d09be) (w 0x25d434785cf0eea 0x19b433a88890c02 0x1ddc00c877f0b52 0xe9420784190836))))) (q (q (q (q (w 0x16a636687070dce 0x1dd40a1844513e9 0x32424b808b0e5a 0x11143ba45cf887e) (w 0x21042ce87630266 0x17f4646868d0e5a 0x1d0426f843f0192 0x1c322cec5cf088b)) (q (w 0x32fc17e87770556 0x154c206847b0a6e 0x173e2d4877307d2 0x67423c833f07a1) (w 0x275406a86f90122 0x21443ba8469026e 0x842e782770266 0x32424b83e90e82))) (q (q (w 0x2c6206ac5a90ee6 0x1dd46338a010636 0x50c234842f0876 0x195461e80d50e5a) (w 0x18b432789750b1a 0x1a5c34c86010bce 0x1b3438386e70d22 0x16a43b9859d081a)) (q (w 0x74c116828081ab 0x163405f88790afa 0x86c0a185b10bda 0x19541ec419d8036) (w 0x1d0449f819d0cd6 0x67636687070dce 0x2a1c29a82030ef5 0x1dd4614876304ea)))) (q (q (q (w 0x7c0ce849b0116 0x1dcc2ce80c90e5a 0xc020cec0d50b52 0x154416e813b0556) (w 0x1b9c335858d07b2 0x167420686cd0e0e 0x1d0449f84b90436 0x1dcc0ce849701aa)) (q (w 0xf620cec0c90b52 0x195436687070dce 0x1dcc2ce80d5033a 0x1eb455840d58b52) (w 0x2cfc143419d8556 0x74e5718359088e 0xae464688590425 0x10c4296849b0e82))) (q (q (w 0x152c2a781ed0eea 0x643bb856f081a 0x8b606485a90ee6 0x24fc3a0827505dd) (w 0x14243328763140a 0x1cb4064814308d2 0x1dd4218822d07d2 0x152c2a784b903da)) (q (w 0x103400c87770ade 0x1520f6c5a90ee6 0x3bc20987771212 0x125c12a422d881a) (w 0x15212ac77f0192 0x354208877703ca 0x7960f6877f045a 0xd646a88b3f02e9)))))) (q (q (q (q (q (w 0x794265848d15c6 0x10443bb839b00aa 0x7b43bf822d01aa 0x16a43b9840d0192) (w 0xe7411184e681ab 0x186a0f2c0c902eb 0x30a452d859d000e 0x11f436686e708f6)) (q (w 0x1e3bf87630192 0x7b6396856f03ca 0x8b600c85f70eed 0xf8c3ba825501aa) (w 0x1d8c0f6874118d2 0x7b6064872d03ca 0x1d043ba822d000d 0x7b429882ef07c6))) (q (q (w 0x7943b180d50192 0x17dc06340078e5a 0x16b44c840c79852 0x170c2f3858d017a) (w 0x6c4fc86630cd6 0x50c3a080d50436 0x9ec0f287630e5a 0x125c4114007800e)) (q (w 0x1e06481e5000e 0x1d4c37c819d1011 0x125c3a0821b000e 0x1aba0cec7630192) (w 0x15bc161877b1b0a 0x1c3a9819d0efe 0x67606484970e82 0x133c25c8b6d0931)))) (q (q (q (w 0x1a542fe850d02ce 0x198c33285e7140a 0x10ec69e846108da 0x32410d856f0efe) (w 0x4cc3ba874101aa 0x32424b819d158a 0x21e4396419d800e 0x27e20f2c5ed033a)) (q (w 0x19ac0ce872d01aa 0x1c37c874103ca 0x9541c1876283cb 0x32400382ef0ade) (w 0x1d8c13a801f03ca 0x3540458775018e 0x1e0f2819d0e5a 0x212c3bf866111d9))) (q (q (w 0xc843bb83a90032 0x1dcc06a87751516 0x19040c3419d800e 0x29c1b68bf70652) (w 0x11b419085370eee 0x1c3b980d50d82 0x15bc3bf84ff0456 0x67406483e70a5a)) (q (w 0x1dfc4d688ec814f 0x234446c87750ade 0x1dcc06a80a70ea6 0x23840d840a7800e) (w 0x296c1818741042a 0x198c33586050b1a 0x11ec0a1801f13f2 0x354297856f0efe))))) (q (q (q (q (w 0x61e053872d0496 0x1d0413d89010ea5 0x1c3b9847b14b6 0x163433186430496) (w 0x1cb406a89f90cd6 0x1746c2814483cb 0x79400c856f0fda 0x3544fc86630c86)) (q (w 0x29c39680c9030e 0x31c3ba4145800e 0x29c39680d5028a 0x31e1c486ba814f) (w 0x1dcc19080d515d9 0x13844234145800e 0xb6430d869115aa 0x1c1c3738445028a))) (q (q (w 0x29c24d87410d9a 0x202c3bd40a78192 0x2a2c3fb87750976 0x29c3bf80190eee) (w 0x29e06480070ee6 0x23b439681330ee9 0x212c473866115ee 0x32419083a90c8a)) (q (w 0x1d8c003877301aa 0x361415c4145814e 0x61c43a877a830f 0x1dcc06a80c90ade) (w 0x5143a04007800e 0xe3a003c0070efe 0x4cc00380d58b6e 0x3240538763033a)))) (q (q (q (w 0x136c6418b60800f 0x32609480e8814f 0x1820a2c9e1000d 0x144412d406180f2) (w 0x79619d8918833b 0x14cc45b82770679 0x9bc5d241ed87c6 0x12140fd8480845b)) (q (w 0x11b41ce867083f7 0xfbc0ef80ba84ab 0x126c45340bb970a 0x96e29c800683bf) (w 0x124a140ca790f89 0xae628a865d1706 0xf82161c4dd0e41 0xba42d942ef8672))) (q (q (w 0x1192174c5670ad2 0x2de2188c0f016e 0xeea046c2230119 0xaac6e6433f8a26) (w 0x10341b6c0190a2e 0xadc42e8585160e 0x6425d87230dea 0x1a7c03587e4888b)) (q (w 0x1f7c2b8851912d6 0x1dfc112836d081a 0x1d821b6c0190a2e 0xdb600c836d088a) (w 0xd6419c889d052d 0x12da14bc46d14c6 0x7d42bb44458712 0x2a9a0fac27d07d2))))))) (q (q (q (q (q (q (w 0x1c9c3b64447855a 0x1216017825a88cb 0x302a246c38d0f8d 0x23c4288826303c6) (w 0x2de40ef818504ea 0x1e54557850883bf 0x139e13b88768927 0x2bdc4fc806b12b1)) (q (w 0x221c4158975017e 0x1cca299c01b0286 0x24943984577924a 0x1f1c04087c48afb) (w 0x134143880c8103 0x14cc34b459d80a2 0x23c41028a868b53 0x88c15c41df83be))) (q (q (w 0xce44f8420584e2 0xca41a28629103e 0xae63a7873b0036 0xe641f187c31401) (w 0x127c0f642b98572 0x7b618383390572 0x245c2e1866308d1 0x2804048842f0286)) (q (w 0xf8c1cc81ed07be 0x7b63a7873b0036 0x7e40a983810f65 0x21e452d8ad500ca) (w 0x245c05f81191322 0x16c42f6858d0d22 0x323457b86330c5a 0x1c8c36d86f51c56)))) (q (q (q (w 0x1d3c39d81430036 0x3514051411983da 0xacc26280a70f46 0x212c502866115aa) (w 0x1c8c36d86f50c8a 0x218c1d28e2b0e9e 0x54e14b80348147 0xe9471580a30751)) (q (w 0x28c0a984c08147 0x1ee2051c3a500aa 0x35c5e28153810a 0x4c42938103095a) (w 0xce45008867112a 0x11b41cc83e71026 0x40e23d844681af 0x1d840ac80d7000e))) (q (q (w 0x1d3c10d8055024a 0x5644dc8b1681af 0x35c3d181ed82e2 0xe641f3874f0436) (w 0x28c3c581250ec2 0x35e3b880210232 0x275c56f869b024d 0x1e2c1cc80d71032)) (q (w 0x8408c83e70146 0x11b433881448147 0x15401081f5073a 0x2ea06bc4e7093e) (w 0x2cf47018d951746 0x133c19487610962 0x2b5423189d30972 0x239c2ff80070566))))) (q (q (q (q (w 0x19143248621140a 0x38ac54583a90f3a 0x28c3ca846d0f16 0x2ee06b80550e9e) (w 0x1a3c193829d0ec1 0x18c3c5893f0d22 0x1d3c05d840d0982 0x18e06b805504ee)) (q (w 0x18c05dc1b50f45 0x18e06b878b0146 0x118205dc0bb0f15 0x19840ca8463078e) (w 0x191442587cb11ce 0x212206bc3a90c7e 0xacc56a816d0656 0x18ac347844b08c6))) (q (q (w 0x1b6c37a86030c32 0xaca08cc74f0e46 0x1814502861b0daa 0x1f403281950c0e) (w 0x55c14d859b0b6a 0x106c08c88891096 0x8ac06b840d0832 0x1884003847b19ea)) (q (w 0x1b6c7158a8b0f3a 0x2d43ca874f0e46 0x1e2c05180630ee2 0x1ee41848d6081af) (w 0xe6c21187ad06f6 0x46623683e90842 0x214092c7b91449 0x49e1ce83bd0776)))) (q (q (q (w 0x255c36b84cf0bad 0x4643ce8127081a 0x1e5423689e1000e 0x208c3a783e90146) (w 0x51602a806301ae 0x5c40f68b570fc1 0x1e5410d81450f46 0x1d843a783e90146)) (q (w 0x18c3b880d71046 0x17ac5ab853280c7 0xaca06bc879191a 0x35a0a2c74f0b52) (w 0x1d3c031873b02b2 0x35e031822b10ae 0x100c25c83090071 0x10bc5ab8421028a))) (q (q (w 0x81201cc74f191a 0xe405d80cb08da 0xbc02a8c8d155e 0x1cec05187950e9e) (w 0xe606b876100c6 0x1e54557802f039d 0x28e6eb854a80c7 0x1c6205dc3a70461)) (q (w 0x2ec3c58c850736 0x146c619869f111e 0x28a415f83710ec2 0x152c2a787a70556) (w 0x2ee3d4840d0146 0xdb43c584210a9d 0x1e2a065c2890556 0x8c40358bd91c2e)))))) (q (q (q (q (q (w 0xc6c44787190196 0x146c619885d0d3e 0x12ec25187230dea 0x9e42c6840681af) (w 0x30cc6a586a90196 0xa9c6ee82cb0a36 0x78450780fd14d6 0xdcc01e81eb102e)) (q (w 0xafc2d7854d0a9e 0x128c06b8761044a 0x2172065c5710f52 0x39c70b82ab1392) (w 0x212c1d585490ec2 0x1e2c42f85190d3e 0x2ec39186f51026 0x1ea406587a70ae2))) (q (q (w 0x161460983d28177 0x244c44487230dea 0x147434f888f15f6 0x8c4039877f0f52) (w 0x1ea428e869f111e 0x26a2039c77f055a 0x2ae45ec886f0636 0x2224447823100d6)) (q (w 0x1cc3c5851b0d3e 0x15c43d48761055a 0x1eaa039c0bb0efe 0x1cc05d85710fa6) (w 0x32e21b882c80e7 0x2ec3bf80731571 0x2ee5a58ba880e7 0x25609f80950269)))) (q (q (q (w 0xfb206bc43308c1 0xce414f8ba3046a 0x13b40c284951a0a 0xd4310816f08da) (w 0x15421080190072 0x126c2108034827f 0x4fe00c8039027e 0xca424a81670895)) (q (w 0x19143e588e708c6 0x103471583a90c7e 0x11b43c5813f0ee2 0x126c310877f00aa) (w 0x108400c8039006a 0x1f8c05d885e827f 0x2ee28c869f1096 0x1eca0a2c43b0e1d))) (q (q (w 0x2aba0abc6f30db2 0x154234842f0562 0x185c0a1891b0efe 0xf8c477848b0cbe) (w 0x1e8c39d8771074a 0x6d626089f882db 0x50c12f877f0c42 0x73e39d878b00f2)) (q (w 0x1dc406a80350369 0x35639d8039039e 0x6d401a817f13f1 0x5fe3c580390e76) (w 0x6d61ac8b3f07fd 0xe8c23684ed0a2a 0xd4310849b00aa 0x25920e7c039027e))))) (q (q (q (q (w 0x1e540e7879d0982 0x198a0bfc17f07ce 0x74a06ac0d5064e 0x35fc3ce813f0746) (w 0xc7402a849b08da 0x198c3ca878b0072 0x35606a83e7064e 0x73c2608e2b0751)) (q (w 0x5fc33186430f16 0x222440340d581aa 0x544035860317ae 0x1dc40d988930aea) (w 0x1dfc01c827b0e76 0x23bc61d802f027e 0x14941f4801f074a 0x5fe06a80550016))) (q (q (w 0x5fc0e7c58f0f39 0x1e8c1d288ef07c6 0x3541f4873b0286 0x136c57e813482ff) (w 0x2e9c4918b7717b6 0x18b44cf867d0b1a 0x198c33586010bf2 0xcbc36d872308d2)) (q (w 0xe6c11482ad0286 0x73c09f8b1d0efe 0xe9447787a30286 0x1d840b6805507c6) (w 0x3541f4873b02fe 0x18c09f81b482db 0x11b40178a870a2a 0x9ec02a839d0406)))) (q (q (q (w 0x3541f4801f07c6 0x18e01c816d0936 0x41c20f89751171 0x124c12980d30c12) (w 0x2e243b881670136 0xe9447783e3150e 0x18c0a1849b003e 0x80c06a83e90e76)) (q (w 0x18e0b6803900aa 0x9d43b889c10925 0xe402a80630a52 0xfa439d814307c6) (w 0x38ac317406381aa 0x63c3c5816f0982 0xe204dc0630072 0x2c82069c09b0116))) (q (q (w 0x50c32884dd09b6 0x73c60d89fd0276 0x1bd4391879d155e 0x49206ac795065e) (w 0xc242048d5101c6 0x35409f839b06f6 0x1540318039031e 0x34e06987a30136)) (q (w 0x124c1bd830907d5 0x1cec04587710286 0x34c24b835318d2 0xe601c80630136) (w 0x18e2368ba10931 0x12641ed884307bd 0x377a04dc46d0672 0xaac069c51b10fe)))))))) (q (q (q (q (q (w 0x1282083c24701ab 0xbea092c517031e 0xca41a286330b1a 0xaac165812f00c6) (w 0x1641f78b851042 0x1c2a031c05b00ae 0x2fc37b80871292 0x18ac319884b0b62)) (q (w 0x4be035805700b2 0x1bdc2838573017d 0x1c2c24c8823099e 0xd1419084730652) (w 0x164035812f1006 0x18c236805b00ae 0x2c385412f82a2 0xbea09fc8030642))) (q (q (w 0x16c42c680bd049a 0x149c37b813f0c66 0x164097824504fa 0x18c381805b00ae) (w 0xb3417d413f82a2 0x18cc2c6805b00b2 0x149454f416d8556 0x126418c83bf094e)) (q (w 0xc6c19083290e16 0x1c1c0b68803068a 0x4fc28982250472 0x1c0c23680570556) (w 0xe2031c15100c6 0xca4616813f8a72 0x8943838057068a 0x1c2c20689aa82db)))) (q (q (q (w 0x5120b7c00b0a9e 0x149455f80390136 0x239c332816f0ade 0x26e289816d0c56) (w 0x26c0a8812f048d 0x15c0cd8b0f00c6 0x49438f818f00b6 0x12642678b6a80c7)) (q (w 0x20ac34883450652 0x15c03185eb0bce 0x156c01c406388da 0x15bc1818b6b157e) (w 0x16c02c800b0137 0x1a4440183210e16 0x179c41589750c3a 0x59c0cd85eb0bd2))) (q (q (w 0x1c7c02d805700c6 0x26c4094063824a 0xc8438589d30e0e 0x25d430e86911006) (w 0x17a42f3888f1056 0x1bfc46185e50bd6 0x63c02d805900c6 0x1c0a031c1250e3e)) (q (w 0x20a45a8409b87de 0xc40cd41258e3e 0x28142f4803196d6 0x16c02b851b0d4a) (w 0xe5a097c06308da 0x14345b584b9099e 0x16c46185e70d22 0x516031846d031e))))) (q (q (q (q (w 0xb4c2338b651925 0x10342b78039086a 0x1c1c02c85510a9a 0xb3404d416d805e) (w 0x1634587830302a2 0x143434886990bce 0x16c02c816d0972 0xc204dc02f0e0e)) (q (w 0x186c30e85e7140a 0x18c236805b00ae 0xaac04d857e8063 0xc41818ddf05a6) (w 0x1640a2802f0e0e 0xc6097871f00b6 0x18e28d8833161d 0x15fa04dc2ab1bbd))) (q (q (w 0x1c0c64982d90a76 0x1bdc04d824104de 0x1aa4443858d017e 0x15c02c85190d4e) (w 0x8c01f80310ba2 0x9402180270082 0x1c7a083c10700d6 0x41e018810700aa)) (q (w 0x494097c03100a9 0x41e08381458dfe 0x1c7c083815100c5 0x28341814063825e) (w 0xc411287aa820f 0x5a2018c14500c6 0xc4164805b00ae 0x940218023004e)))) (q (q (q (w 0x36a2031c03f0082 0x1c0a097c8031116 0x14e4383414582e2 0x63c4618169805e) (w 0x13645b586910bce 0x8c01380310592 0xfc02080250086 0x1c2c207806082db)) (q (w 0x1392030c05700b2 0x4bc1e286330122 0x14ac38783e3067a 0xb2402b80590dee) (w 0x10c01180270062 0x4be01f8041004a 0x11a4381842f15c1 0x239c2f6866500c6))) (q (w 0x1c8a0b7c0590c66 0x1c0c2988bad0ade 0x25f41ef89bd0182 0x200c1a2831b0652) (w 0xb2402b839902de 0x10c01180270062 0xfa401f8041004a 0x183)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6247190154822860560189330649382916),(3,16711630906),(5,140753260683445),(12,2089179),(14,145138219417609),(15,1245321),(16,1376393),(22,911231467370471963963993227268),(23,16711639221),(24,15502483473),(25,7822248250201748045976),(26,136904634491092),(28,17047691390),(30,13691617436),(34,14942214005766452543494),(35,968374537346662553),(36,1148520721666203814),(37,124259244089522),(41,13825851550),(42,2040042),(46,1153058409308135593),(47,130857454854359),(48,954813152338583569),(49,162731412234257),(52,1153061707239088311),(55,60480052191273),(56,589434359556551353740463889359709640114180),(57,17047683198),(58,169878573359129),(59,1121517817478733993),(62,10182836931263069331474),(63,104466155479194),(64,77078208550965587411222734),(69,136903627808937),(70,1121499673590669460),(71,128657625882781),(74,267919558300842800175285675645788382639360985153011716),(76,1657451117984727142),(77,21476384785),(80,1148547112495407279),(81,140753260740795),(83,7139683034307343741934485874196484),(89,572023680512278583),(91,106398090113414984043274261),(93,2454399368700709851127958395207684),(96,75263565330313198059200529),(97,77077839584549566758142111),(98,77682892826165798889537686),(99,122609909457087),(100,119857237680279),(101,193520154091551),(103,9187446939738451656856),(104,8781690619463602692265),(105,8120664081),(106,12684566545),(107,193520221249615),(108,196819494035503),(109,113813077983403),(111,128654538793125),(114,1121516718034206873),(115,1032469801194075023383621402630),(121,175926021586973),(122,1531399800871174173),(123,968378385771700377),(126,981887535252062372),(129,76773652554011943878656036),(130,9187446939187756204185),(131,202864056467488),(134,71636714043979869497786549),(140,75264303281177234356265113),(144,1261037034668236822),(145,66497856770734982150938772),(146,136342998949905),(147,8670960625323062288537),(149,6174711833),(151,75263491394717568312090641),(153,1121523315238166681),(154,59485042092705778777039635222643212292),(158,1585366035082215476),(159,17047691323),(162,819711759782043665),(163,10805821592),(164,10805805208),(166,1342130966160039973),(167,1878024136908111907),(169,1067482318598512789),(171,614054530138036315000466980880),(174,10773132750418941878306),(180,136901345402897),(181,129757137559733),(182,136897720819729),(186,127007888695477),(189,10846928735012546469922),(190,10847144907794660253730),(192,10330559516384881221640),(195,1153061708111863994),(200,70126220825224439517225110),(201,3394583757316889608232),(202,170428262178838),(206,8781690619464139595955),(207,66526561083412),(212,1153061706232447158),(213,17047437498),(217,70126183868684796863742088),(220,66524480446484),(222,616563963221547402790618939574),(227,15906177189),(229,1058448729051619482),(230,8781690619464139595927),(232,7140200500497061599577947578089476),(234,175926021562405),(236,175929175818285),(239,75264192600693548632055944),(242,8523395679382683639831),(243,15906250926),(244,126456052408487),(248,4058747597217511841828),(249,233653469503535),(250,1121513417351569544),(253,196819494158383),(255,11364176226488867577909),(256,207268076044375),(257,1121525515335098537),(258,75263971154195721307357336),(260,194070111248406),(265,1153050162232770740),(270,70124376051731828506411144),(271,11879694508),(272,11879694504),(278,7859159752747676745881),(281,2454441461081077825434729570156548),(282,7010586999661312336025),(287,1148521271623344298),(298,1058472920320794807),(301,16711630975),(302,14462675234789779685392),(304,1153041365602893980),(320,9445881520546219090007),(323,122609909481630),(329,14094475442),(330,70126183868684796863512613),(340,9445881512302566924471),(343,9187537021625664159913),(349,7527113854721228750996),(350,119858982281270),(353,14462747309973788819462),(356,569483248557709473859642834972),(367,15906275493),(368,972895731307430036),(370,20805238791),(372,1153061708313059515),(375,1040453574143393942),(376,180876575727703),(378,9408897950511454011578),(379,194070715261015),(392,8707822572328157880489),(395,1896072073810731033),(408,1747456580682645508),(409,1468229559387799623),(414,7969961830873554124952),(415,990910679573102771),(417,180325611782152),(421,15705260159),(422,6936839128509930887525012957429764),(426,8523669591),(431,1486240109874995269),(432,193520355352645),(433,202317522116677),(435,15385070996816224927812),(439,96723437352929376758595638),(444,9408686257138100986029),(446,124258908332213),(449,9187518980838674210952),(451,7969961829224420917400),(455,9187518980838674210968),(457,1071984270166999243),(458,2555858464789129534723152861593606),(471,129206710657207),(472,9150575969589102051476),(473,1067482319874220235),(476,121509256560789),(481,1053962167693033508),(485,1531274456545337369),(487,11807069257885631897625),(489,229254349103172),(490,846779546430947482),(492,7464241194490650725310268667117572),(505,74961592138866218084008086),(508,7464199113294101001563278451720196),(509,12101406423311494479905),(510,1153061708111732923),(512,7969961830873688359064),(514,202317388111951),(517,981884782848499766),(522,1531273906789916740),(545,1540287703517159503),(546,8781708649257959547050),(551,66527836332073),(552,981884782848458815),(553,1153061708111732919),(554,1148554809681043643),(555,968389381894693023),(556,8043744286523381202967),(557,981884780566716470),(558,139650460467254),(559,116560715538516),(561,22012403782),(562,8633895980595572858934),(573,139650460467263),(575,56631023181849),(578,16711590015),(579,1153042465181704379),(581,1860043276791767065),(582,1148554810150740167),(583,119859250716762),(587,1121523315103834265),(597,117659958763574),(609,1441218408460304429),(614,122608902586519),(625,65893098681462652041642069),(626,1950076232515371016),(632,140203773485214),(635,846779546229661850),(636,71636972352453842398707867),(638,8121049167),(639,1121523315238051993),(644,423386197419884569),(661,463920795237031961),(665,1932161352223498265),(672,1769983929903431738),(676,17181794485),(687,139652607950902),(698,1396163717200535577),(699,1585386925803159642),(700,153933305790484),(701,1787947744971767812),(702,1585384726779904086),(703,8456454161),(704,14794631044877875544068),(705,500954132330168950735202048416555498258436),(706,210470662604424519479910858758),(707,28253716516),(708,22971103372340579086237702),(709,71335294344899594626162860),(710,3547457),(712,1153058409308037273),(714,3252489),(715,23891640397),(716,14499483139698522718212),(717,14610163604140780027908),(718,1148544912935313583),(719,14942204997467551956996),(720,1819523525804507194),(721,14351918195407746891782),(722,1582216129875072045039775274549252),(723,14610172612439680614406),(725,1751969531393949754),(727,140753193312413),(729,140202699579566),(730,3252501),(731,1121523313090666665),(732,14362288135),(733,69823552102425),(734,20669964333),(736,58829576675353),(737,3449113),(738,2695449),(739,46732801286169),(740,3416379),(741,7261357680052405384085640449228804),(744,579387977797812130688010534940),(745,3186983),(747,1071985919098577069),(748,1541591888941272553707278082113540),(749,3186987),(750,9445881440272810156073),(751,828761849185206333),(753,2548009),(755,3449129),(756,3481897),(758,3547433),(759,3219755),(760,3219787),(763,414381199336071193),(764,3449141),(768,3449189),(770,3449143),(773,3547447),(774,3219805),(775,131406606549150),(776,572013783699595304),(777,195720317820963),(778,8523395679380804190360),(784,136903896236219),(785,3318091),(786,3187015),(787,17181671533),(790,3449161),(792,56631157776469),(794,3187019),(795,279256165937184806),(796,3800299527601094262825),(797,140741582331940),(798,8154420250116736983189),(801,3449173),(803,1032474637155720488923407974406),(805,1148536666665304238),(807,3449175),(809,1585393522872991838),(810,23623360543),(811,1153061708111470767),(813,6936791021113813442668),(819,1029997245735376249102268497924),(823,1148539415243096220),(824,124258908332215),(825,22885007428),(828,846777347407585433),(831,9150657044280013013177),(834,3416427),(835,7859159751647963676825),(836,9150657044280012767398),(837,8117486226273935401108),(841,1153061708111864030),(842,10921310260134066733094),(848,25300795417),(849,1071985919434211494),(853,8043600154838470156311),(854,6936804533563573993620),(855,77380661353286779440382120),(856,423386197419933718),(857,1153051261610393804),(858,15772328114),(859,3137657),(860,66527366463575),(862,93700237504241868183363625),(863,1121523864993865881),(865,117659824545844),(866,1245189),(872,170431214968879),(875,495446542653251625),(878,7464199104529315022380922096893956),(888,25300811808),(894,495455339551580245),(896,8120942624),(898,128654940790836),(900,119858848063540),(904,140754603065503),(906,981897980142665818),(908,17047568602),(910,139653681676340),(914,1148544913472209071),(981,1917114),(983,130857723322565),(984,14462598659850004201478),(986,255039224175588326885526994948),(987,8633932013241554550938),(988,15906726044),(989,227056533954630),(990,66527366266918),(991,981886981871714367),(992,2809977),(994,140204444598462),(995,140204444598494),(996,140753260740789),(997,3383607),(998,3088695),(999,66524614680614),(1000,9445795935112345895092),(1002,235852157141079),(1003,129758144454826),(1004,1751918947952803844),(1005,196819762864166),(1006,130307900022971),(1008,56631157776422),(1009,1531274456545533971),(1011,47833453985814),(1012,129208120131762),(1013,140201558532283),(1015,28413151353713248679927833),(1016,1396172513494884393),(1017,22817767509),(1018,1396163717401862169),(1020,25300926532),(1021,1148548761293119647),(1022,3481959),(1023,2941239),(1024,255041945107304749733985255428),(1025,22012264465),(1026,1148546563276267675),(1027,23892369444),(1028,4685743240939995267108),(1029,1148554809949610199),(1030,1148544913472184495),(1031,17181548747),(1032,140753260683452),(1033,140753260683451),(1034,129206911983799),(1035,8744752085973725454484),(1037,959367338091905177),(1038,23891451940),(1039,3383655),(1041,9187437915495692828825),(1042,1148547111958536367),(1043,1612476689999913039),(1044,2433145),(1045,3514697),(1047,20671004677),(1048,3252519),(1050,10921508411919527886884),(1051,8120729636),(1052,196819964190799),(1053,24696963117),(1054,102816485245076),(1055,1148547663124029642),(1056,3383679),(1058,2924853),(1059,61150978370316685196183173761750581252),(1061,3416405),(1062,56631023558741),(1063,414377898989232148),(1065,2924885),(1066,1153058409375244457),(1069,66524010586132),(1070,8121057316),(1073,6174711853),(1074,972895731105652759),(1075,968391031161823382),(1076,22817710085),(1077,1153058408234655928),(1078,990910679573217485),(1080,195721190613069),(1081,66527836299302),(1085,3448953),(1086,66524614565913),(1087,3088705),(1088,3449209),(1089,391845606865575961),(1090,56630956449877),(1091,3514649),(1092,3416421),(1095,3416373),(1096,2302073),(1103,1004406083547447455),(1106,1148521271623344282),(1108,196821105041446),(1109,855786745887121574),(1110,196821105041478),(1111,2916357),(1113,210015244378174),(1114,1148549312391143607),(1116,23624146976),(1118,1441221702968533024),(1120,71939794188723605458084010),(1122,8120606725),(1123,196819964190807),(1124,9408839380075791401135),(1125,22884892764),(1126,3383639),(1127,3984960624771434192937),(1133,1153058408301502617),(1137,1585317652476911648),(1138,1058472920119468213),(1139,3481929),(1146,15168266418),(1147,7248511061),(1149,188023401332823),(1150,8121057348),(1151,23891640405),(1153,14832050261),(1155,14315015698961427202052),(1160,195720250826793),(1161,169328750534692),(1166,1441185969578876953),(1168,230905965559902),(1169,1387141124380139545),(1170,23623090201),(1172,170430141227039),(1174,60480388128855),(1175,486439342995439636),(1178,8121073772),(1180,1071985919098437788),(1182,1148544913539522743),(1183,24696946729),(1184,15839494205),(1188,22817710100),(1189,195720318197837),(1192,8120868900),(1195,14832804012),(1199,11073953900),(1201,1387249430033768484),(1202,193520221249623),(1204,574457377200217653264509681767),(1206,1071986469458690226),(1209,7932955736241568293017),(1210,3514721),(1211,12685050021),(1213,1540282755446136857),(1216,66526628192276),(1220,83021248839767),(1223,8120926293),(1224,162730472685576),(1225,66526762467353),(1230,46733271146537),(1231,3449191),(1232,140204444549336),(1235,8120942684),(1239,6308986965),(1241,130857723322570),(1242,1153058408234393753),(1243,195720317935657),(1245,614082641722238621718240624804),(1246,968391031162069145),(1247,140754602672239),(1249,1148554809613942952),(1251,111232982473814757773639728),(1255,196819762864198),(1256,140753260478620),(1265,103370168168561752763252823),(1266,13691756725),(1267,23892369516),(1273,6912925703),(1275,23892107332),(1276,23623073817),(1278,495452590168531014),(1280,1121518367436087494),(1281,180326819881028),(1282,3481969),(1284,7382859861),(1288,23891124260),(1293,140203706269759),(1296,37387422310436),(1300,13691756731),(1303,1121517267924459668),(1304,7859263338287885222045),(1306,119859586498715),(1307,50583239565353),(1309,1153058408100077721),(1312,119858982117430),(1316,112712626946228),(1317,193519885606944),(1323,23019110432),(1324,117660227166294),(1325,175926021529625),(1326,188025011888150),(1327,8670987643621889065156),(1331,128657088274516),(1333,104466155479210),(1334,1044962122310475847),(1335,3800452665381587591190),(1336,128657088421972),(1337,8670825501939333480623),(1338,1441272834487590974),(1342,128657222639702),(1343,2686983),(1344,170431751839791),(1348,128657088569428),(1349,6107619413),(1350,8154316667875466035357),(1352,1058463022904164532),(1353,12080996517),(1355,175925551816736),(1357,1657417032050507800),(1362,102264782405665),(1363,279256165802967076),(1365,9445854488502490955929),(1366,9408902456310104449197),(1367,139652608213087),(1368,14631256191),(1370,22817710157),(1373,1153058409375260825),(1375,23623090193),(1378,1153058408100192409),(1380,175926021685289),(1386,24696963113),(1388,193520355467341),(1389,8117535783464170193049),(1390,32705069070835729072779641385776788362992352804868),(1392,999917329071923353),(1395,1153058409375523029),(1396,22817759317),(1400,14499559723433250127876),(1401,1603340845535633449),(1402,24696963149),(1409,195720318197796),(1410,124258908299445),(1411,544986138151395347),(1413,193520221216799),(1414,1333126515751460900),(1415,162730472669201),(1417,382840057146810393),(1421,98966247473185),(1422,129207314636983),(1423,1071983720075550886),(1430,175926021586969),(1431,10330559504839807803414),(1432,544992183921860649),(1435,98966449619093),(1436,1333094629511577608),(1437,162731278016519),(1442,23623090205),(1444,1531274456545533981),(1445,186922681409565),(1449,423386198426435591),(1450,2810185),(1454,8117535783464169840788),(1455,193520354959381),(1457,8523224525002509721750),(1459,122060220711062),(1460,1148536115768443030),(1461,24696963089),(1466,140203773452446),(1467,1387141674135920659),(1469,170427993677846),(1471,100065961246871),(1472,1148544913002586302),(1475,1148547112495603902),(1476,8560118008201522495624),(1477,117579473290159396143366150),(1478,3023205),(1480,8121057328),(1483,8117553796212875288733),(1485,1040435979809628329),(1486,1612464595371786287),(1487,139653681234011),(1491,23891189805),(1492,1724175665335251888982071854546948),(1493,1153061708111863998),(1496,486422848643440681),(1497,162730472685604),(1499,1153058408234295449),(1500,195727835234372),(1503,66524614721561),(1504,193520220741657),(1505,170432825581606),(1506,1062978720179380399),(1507,46733271146525),(1509,1657495094422855727),(1510,103915862737067),(1512,140203706007647),(1517,22012338246),(1518,175926021685277),(1520,1121523315305283753),(1522,8707921675162345603239),(1523,342297763620593673),(1527,130857387614374),(1528,1441321209710420013),(1529,252553672137058329290067722244),(1534,1148544913002389679),(1535,9408915964910835785879),(1536,175925887361063),(1540,1148548761762881719),(1542,129758144463067),(1543,188022595969046),(1548,188022595969094),(1549,188023401308247),(1552,1148536114157699222),(1555,188022327468054),(1556,69824827285529),(1558,1148547113099509926),(1560,13221437548),(1561,8121049156),(1562,837769596450103320),(1565,129206911951029),(1566,193141617527008043445176549380),(1567,140201558532279),(1568,140203236450487),(1569,1585395721896280158),(1570,1053964920902049951),(1571,130857387475110),(1572,93700237486280254487330902),(1575,968391031027835033),(1577,193520355418141),(1578,8518926503552276392840264855633924),(1580,8043739782374401204373),(1581,23891640325),(1584,215506963595273),(1586,69823657410009292986499225),(1587,1121517267924459716),(1588,1121523315305259177),(1589,6936804533563641110676),(1592,8117540287063797440665),(1593,990910129817165977),(1594,8121057321),(1595,1396185709312139289),(1596,202317388046415),(1597,1022439175633911958),(1598,1148547113099706558),(1599,812182365713552352196216471607),(1600,193521361985568),(1604,1053934679902486634),(1606,6308569113),(1607,846777897163571237),(1609,21475344401),(1616,139654621659356),(1617,1144050659156230239),(1621,1585395721896280156),(1628,1062978719843868847),(1636,6936791021115222990996),(1639,139654621249656),(1643,918837140468826260),(1650,131406606360750),(1651,824258248618221716),(1652,1153061707239121071),(1654,824258248953856148),(1656,202317522370607),(1659,855786745685713044),(1662,8707921672961711890605),(1675,9408879933363896836265),(1676,139654017630367),(1681,74960116246199239473037460),(1683,544982288719847449),(1689,846777347407683748),(1690,8117540287063797244057),(1701,116558635663509),(1702,108205576281092440699232308),(1703,69825901027369),(1705,12618608891991587274806),(1706,1053968764762898500),(1717,954862088324022309),(1721,122610245099694),(1724,23623090207),(1727,193520154107989),(1730,1153061708111864023),(1732,74961518347386873374605493),(1735,116560715833428),(1738,11476992165),(1741,24025817095),(1742,1477325817876119576),(1743,23891517517),(1746,129757137698997),(1748,180335343747089),(1749,23623073809),(1750,8781708649254738043036),(1764,71032509316528143911428249),(1765,129207381754012),(1770,881445952104505549421138804742),(1775,21475328017),(1780,1261055728110739476),(1791,846777347407716521),(1794,102766516906484831129141302),(1800,128653061865505),(1808,129206710624437),(1812,495455339551318057),(1816,126456656478375),(1822,279256165802967081),(1832,24696430629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30438782f11b51 0x8c01380310592 0xfc02080250086 0x7d2060c6ff025e) (w 0x372c02a40218042 0x187c517809b0112 0xe6423f8533081a 0x8437b852b0e1e)) (q (w 0xc4164818f0182 0x940218023004e 0x15fa010c03f0082 0x2ac2010c02102da) (w 0x18c381409b805e 0x1bdc33181050bce 0x221423f8dab0e1e 0x1c2c01a8713081e))) (q (q (w 0xc4164818f0042 0x940218023004e 0x494010c03f0082 0x9bc05f86f680c7) (w 0x221c123824100d6 0x146c06986a70556 0x8438f805700b2 0x1bfc58781510446)) (q (w 0x84414871e8183 0x66c06081448043 0x16c02b80630042 0x8c01380310592) (w 0xfc02080250086 0x126419483448043 0x1c6c38b818508da 0x1bec02b84d309b2)))) (q (q (q (w 0x1c02018c4cf0042 0xc45b5406380b2 0x198c332862d140a 0x30644880bc8063) (w 0x2fc03580d50485 0x16429186a7110e 0x8437d826d00ae 0x15fa069c6f70446)) (q (w 0x49621880d58876 0x1c2c3878d7f01a9 0xaac165822d01ee 0x16342348ddf0606) (w 0x16435386a912ea 0x34c28e822300b6 0xe6414983c081a7 0x1bdc05f80790e16))) (q (q (w 0x89c1518973166e 0xaac15682cb0e0e 0x36ac6ef8303081a 0x221c4ba858d0e1e) (w 0x18c35386a9024a 0x16c02b80590a3a 0x34c37f80210df6 0x34e2188abe80c7)) (q (w 0x356290887f1925 0x133c2b6842f157d 0x1c8c50289750a16 0xb2c16c86a50d4e) (w 0x1c0c02d80d50a36 0x494284406380c6 0x1843818ae70e1e 0x14bc37b86ff04ea))))) (q (q (q (q (w 0x15fc2b7859110aa 0x1c7c24d80590e46 0x18601086fb00c6 0x1c3c04581810e15) (w 0x186c2e1860518ee 0x1bdc38182d90606 0x9ec13f82750dfe 0x1c7c02d805700b2)) (q (w 0x18401086fb00c6 0x200c2e280be80b7 0x13fc37b832100f2 0x18c38f805700b2) (w 0x1c0a02bc0210df6 0x24419482d90322 0x163452e83c91926 0x11a4331866b0c9e))) (q (q (w 0x16402b870f024a 0x1c7c02d849b00c2 0x15e01086fb00c6 0x7c61481df0e05) (w 0x125c04586f70e1e 0x1bec031871f0936 0x1c2a02cc0610042 0x15e02d805900ae)) (q (w 0x1c7c02b81690dfd 0x64a02bc06100c6 0x940138021081e 0x1c2c01a87130642) (w 0x16602b80630e3e 0x1c7c01086fb0116 0xbdc069402180c6 0x8c01380570592)))) (q (q (q (w 0xfc02080250086 0x1c0a011c0210e1e 0x15fc6148abf0062 0x843878023024a) (w 0xfa409380e48043 0x15421080210dee 0x1c7c02c80230e26 0x442d2402180c6)) (q (w 0xaba004c0210012 0x16cc6324023844e 0x12442468080804b 0x9e24d84e908da) (w 0xc654982df0961 0xfe25b83b30961 0x9ac132827317c9 0x10e1a7803c8083))) (q (q (w 0x1e4a02bc1c101c2 0x1e2428a83a1110a 0x15443d0847112ae 0x70463e80190f36) (w 0x1ee444f856b0ade 0xbac15182a101c2 0x16e0708dca80b3 0x104241834d0ec9)) (q (w 0x10c460c89930e5e 0x263c36787830f02 0x1a7446686a50ffa 0x8428a83a10a32) (w 0x1e5c4b2878e8083 0x146435389750082 0x10344ab85150742 0x12bc267805900b6)))))) (q (q (q (q (q (w 0x227c63e80190f72 0x38423880570252 0xbac15081c10546 0x16627187828083) (w 0x1b8202dc50f0409 0x5c3de40619672 0x1b9a031c6f3002a 0x1bd401780798a72)) (q (w 0x1ba2040c6e30ade 0x2ce4370808b08c6 0x1a04341882b0bda 0x15bc37a80811152) (w 0x1bac00a8011002e 0x1464379408193e6 0x2060408062817f 0x4400981430181))) (q (q (w 0x34e00982528183 0x26d4138886b0065 0x182c00a80d28067 0x54440e86e881a7) (w 0x1b94138803310d6 0x2044f986eb01a6 0x366c33d88890d06 0x1ba2019c0630dc6)) (q (w 0x4400b886b0686 0x27cc37580630102 0x20413a82e48103 0x182c340882b00c6) (w 0xcc0308d9b0d06 0x446cd86830bda 0x32e42d94033802a 0x18ca030c5690ace)))) (q (q (q (w 0x1b7c0a18a7f09ca 0x94a031c0110026 0x1b9437089910bc6 0x4c031813309fe) (w 0xcc37780150022 0x1bb42188b5280c7 0x1bac00980170032 0x10ec5a9408180c6)) (q (w 0x20437a8013002e 0x1bca009c0630dd6 0x1b7a031c0130b72 0x1f3417240818182) (w 0x5c1a140d38a3e 0x4c05f40178022 0x1a944738016817f 0x1bca00bc0bf0dd2))) (q (q (w 0x16e205fc0130182 0x20400986f30152 0x1e2060c0130de6 0x1b7c1398b63044e) (w 0xcc37780c1017e 0x1b8c0a8881a80f3 0x1a942f48b3b0332 0x1bcc00a80110a36)) (q (w 0x1e437080170026 0x4600986f30102 0x5c1f28bfd0049 0x1bcc04080330dde) (w 0x18c00886f50026 0x1bcc0698017073a 0x15241a540118026 0x5606483de8027))))) (q (q (q (q (w 0x6240d281a30491 0x5e111849900be 0x1ed2019c25b0071 0x8440040638042) (w 0x206010890680f3 0x166a05fc0210b31 0x842cf40c18042 0x356010858081a7)) (q (w 0x11600880210089 0x38601080110b45 0x39600880210b4d 0x49600880210f61) (w 0x15ea097c0110fb1 0x8457841338022 0x5a6010825c828b 0x5b601080111715))) (q (q (w 0x5be010801115b9 0x5fe00880210b09 0x60600880210b11 0x1c6008802100e1) (w 0x64601080111ba9 0x64e00880211879 0x666010801118a9 0x1b7209ac0210269)) (q (w 0xfe20d1c0110042 0x160a0d2c0110042 0x39a0dac0210022 0x1762073c0210022) (w 0x445f941cf8042 0x440108ba883a7 0x78601085ca83bf 0x746008802103a1)))) (q (q (q (w 0x7ae01080110729 0x120f6c0210ccd 0x8432340058042 0x8419841f58022) (w 0x44010823283f3 0xb6010802c840b 0x8a60108011108d 0x8ce008802107b1)) (q (w 0x91600880210585 0x29e0108011014d 0x2ea04ac0210129 0x55a008c0110042) (w 0x38404040218042 0x11d40eb81ce8177 0x2e220abc321103a 0x14dc01c424d831a))) (q (q (w 0x97615b8bdc84b7 0x1e6a12fc9f90e61 0x1e4c65184310032 0x1d64535877684e3) (w 0xa4e09d819284f7 0x1a4433184690a1a 0xa6e2da80c0852f 0xa1c0298ce90ad5)) (q (w 0x961f28024853b 0x1cac39f84ab1919 0x15440f78956853f 0x150c69a87b883df) (w 0xabe13c8c6a8547 0x2d72116c2230459 0x151c15742b18732 0x692159c08712ae))))))) (q (q (q (q (q (q (w 0xbca0d2c1410276 0x1f1401c42b99a32 0xae2161c4cf09b2 0xbdc4b242b9916a) (w 0x394418817a85a7 0x42c163824285bf 0x1440268286858f 0x292454886b280a3)) (q (w 0x133c49642878a9a 0x22c3c6829d0e22 0x1e6c02a80270f2e 0x1c4426786fc85cb) (w 0x1ccc5db878d053a 0x1e5c17287831626 0xab45d88747004e 0x1e6c02a85490eb2))) (q (q (w 0xa7425c8286853b 0x1c01c82cd0352 0x15412585491562 0x18ec4ce41a98f36) (w 0x1e0c03b874702b2 0x6a4125c0a31026 0x1e6c02a85490eb2 0x10bc15c85668353)) (q (w 0x1e3432b86310502 0xe40c3879708a6 0x1540d487691562 0x295c47d42818f36) (w 0x159c15c856a850f 0x1d40ff429d8cae 0xa1a03ac2ad0e8e 0x1ccc0a1829d085e)))) (q (q (q (w 0x1e5c1408783158a 0xe422981870f1a 0x6a43b480551562 0x15243ac824b0f36) (w 0x12ba0d4c79b00aa 0x2f42063c569018e 0x239c50141ff899e 0x9e01380548497)) (q (w 0x2edc3cb884d0f19 0xa0609587330b22 0x13fc1d48aaf1195 0x15bc01c86110f2e) (w 0x1ccc0c783210502 0x2c02a42818256 0xae61408783053b 0xce017856f0065))) (q (q (w 0x8c00342b98572 0x14d429c87970f32 0xb96614876906aa 0x1ccc24b83550f2d) (w 0x15bc3c6803905ca 0xb9614087830116 0x74c3cc84bb0c25 0x1e5c03682cb1756)) (q (w 0x37a43fa8b7b04a6 0x18042e18605062e 0x30a44fc80390cc6 0x1e3413a876908b2) (w 0x63c3698ae70a5e 0x28ec39982b90eb2 0x1b6140878305ca 0x133c02a83cf0f89))))) (q (q (q (q (w 0x1634331899f118e 0x33a0e9c9f90cd6 0xf8c435833d04ea 0x74c01c42539476) (w 0xae4129878d06aa 0x1ccc036849b0f2e 0xa043c182e51476 0x74e013803880db)) (q (w 0x1e341aa856f0071 0x30a40e942538116 0x22c0e9c78d0ed2 0x8ac1298797071e) (w 0xcc3ac4253816a 0x33c633403384a6 0xe3c57381d2819f 0xcc05a805d0936))) (q (q (w 0x94e21e800883a7 0x11a454b8121017a 0x16fc5d38d9f1496 0x122c336865f0c2e) (w 0x50c3b480b50d56 0x1b420680cf0f1a 0x1d640e98797016a 0x7ec12985768503)) (q (w 0x2e9c6cf8923068a 0x17e4316899f12ea 0x247430d861f0c02 0x30fc1738377000e) (w 0x7ee19780b50596 0x7ec4df86271259 0x21ac3c683550072 0x10343ac828104ea)))) (q (q (q (w 0x74c3cb803300da 0x28ea019c033053a 0x74e01987330ade 0xe41aa808b0f19) (w 0x1ccc24b879703a6 0x145c0d440338066 0x55c5bb812e8353 0xd1c454814b003a)) (q (w 0x18b44cf8595103a 0x30415586010bf2 0x131c0fc85510332 0xe426c8a090972) (w 0x106c20c81a90ade 0x10340c786d30642 0x1e5c019878300da 0x26e04d8758825f))) (q (q (w 0x23342ae8a6d0791 0x2fc41fd414b9082 0x185c2fa862903a2 0x1da4228814b0cbe) (w 0x8c558414b8da6 0x52c04d4023825e 0x14d43cc846d0046 0x126c0c7878d155e)) (q (w 0xc840368419025e 0x8e01c80330f06 0x21042318a6d0ab9 0x198c32f846d0c5a) (w 0x1e0c29a84690f32 0x1afc39981430066 0x1144097849b0046 0x41c119409b8072)))))) (q (q (q (q (q (w 0x26c21f84410326 0x106420d86d308a2 0xe4019878300da 0x8c35f87330286) (w 0xe0a019c12f0936 0x1afc00f80330b6e 0x9c097849b0046 0x89c4b64023825e)) (q (w 0x24fc5c68af2804f 0x11e430089208067 0xcc25c8027099e 0x12143ac848f02b2) (w 0x14d43cb879908da 0x1e34557832106aa 0x9e01c80230e8e 0x1d1c2e381050e65))) (q (q (w 0x9c3ac83a50046 0xce19085ba804f 0x9e01c8485004d 0x2ac40178a370eb1) (w 0x1b601c80230e8e 0x1a3c4598bcb0451 0x222442087cb0b1a 0x12e423b866d0cee)) (q (w 0x86c40482ab0aa2 0xbc3ac845102b2 0x1da43a386d31562 0x1b4206809b8046) (w 0x492013c039004e 0x58c0f7406d89be 0x151c0e08bc50442 0x95404d89570a86)))) (q (q (q (w 0xbc02a88130046 0x20543b4409b9562 0x2ac404d87971a9e 0x1d1c013878300aa) (w 0xb0a013c0390046 0x86c0f88aa70596 0x41624f8aba8137 0x1a4082842f00b1)) (q (w 0x564524809b0ed2 0xaac01187470456 0x20fc3cb854b081a 0x9c2b786b3101e) (w 0x1da402d8e2080b3 0xbc55580070c72 0x20fc3cb80590eb2 0x9c2b786b3101e))) (q (q (w 0xaac01187470436 0x186c34889c680b3 0x1d640ac805b8b0e 0x16425c84c913ca) (w 0x86c013856f0556 0x24fa02cc0230e8e 0x1d1c2a684b90d22 0x9c2b780590046)) (q (w 0x26c3008b028137 0x1e0c011874702b2 0x15bc02c854d0972 0x361435e409b804e) (w 0x220c30d878d0c0a 0x9f41668733165a 0x23435680070ed2 0x42c04d8759005e))))) (q (q (q (q (w 0x15342a782610996 0x86c013856f00b2 0x1da202cc0230e8e 0x2a9c39982cd158a) (w 0x1c155815900ea 0x2c40988110eb2 0x86c013856f00b2 0x8e02a80230e8e)) (q (w 0x9e0d781e30361 0x297a02cc06b10b5 0x248c3bb4075866a 0xd645cb408d8e66) (w 0x26e1cd84211b96 0x10c401c80190045 0xc12082c78f0876 0x3fc06441078326))) (q (q (w 0x13417587b68217 0x131433080a6825f 0x28020a5c8631096 0x13d457385b30912) (w 0x58e3ea868082af 0x19c20ccc2070311 0xc8c20a41a988da 0x6c6207812a835f)) (q (w 0x9420e8c56f04b5 0x764261406580ca 0x78e20889f883a7 0x15bc5db83e71385) (w 0x103c08289ae83f7 0x643cb878503f6 0xbf408b8304820b 0x1fa208bc501048a)))) (q (q (q (w 0x188422e41fb8446 0x1da2110c019040f 0x1d943b382211516 0x14b41f4822187ce) (w 0x11ec1568e3c84a7 0x303212ac6210ec6 0xfa41cd80550546 0xfa44d0855e8503)) (q (w 0xa742108280853b 0x952140c3e90a5a 0x86c13e87510032 0x1d8a12ac27f0e7e) (w 0x157a081c7510206 0x258c23b429d84aa 0x1d9a15cc889111e 0x94c545849f08aa))) (q (q (w 0x15bc12a876904fe 0x1f42129c765053a 0x1d8c156805b0972 0x9f43a8815904a6) (w 0x95413f873f0436 0x81a02dc29d0ade 0x102c4d742078ade 0x15bc3b8820708b6)) (q (w 0x88429842078eca 0x119202dc05b040e 0x236c51d87631522 0x154409805b07d2) (w 0x46415e420780b6 0x40c3b8805b093e 0x8ac10d856f02b2 0x40e39f820700aa)))))))) (q (q (q (q (q (q (q (w 0x40c08cc28100b5 0x1dc41aa87668207 0x2f843b5856f0116 0x149c02d83e90206) (w 0x31c2081c2070232 0x81c1f4839d0566 0x16e02d882300b6 0x16e02d81030ea1)) (q (w 0x116c02d812b0e55 0x22c01ac765006a 0x50c143876a8207 0x1cac08187670956) (w 0x188422d410380b6 0x80c6b981bc8233 0x4ac206845b00aa 0x1d9402d872b0742))) (q (q (w 0x3032045c1030116 0x26e210809b0a8a 0x14e43b68007057a 0x4ae2b787710a6a) (w 0x17402a88131521 0xdba02ec1030256 0x31a44d08e050232 0x163402e876507da)) (q (w 0x11a4331866b0c86 0x50c04584ab0936 0x17602d872b0206 0xcc3b6880b0ee1) (w 0x16c14f40338b82 0xce41c3408b80ba 0x22c02d83e30732 0x40c01987648207)))) (q (q (q (w 0x1cfc02d872b0116 0xd601a803380ba 0xd402d80cf0115 0x154c2af80350842) (w 0x14ac57387668117 0x1cfc02d872b093e 0xd4019876b00ba 0x1dc42b780190ed2)) (q (w 0x66401f40338116 0xd6274846d0d12 0x1d9c29983e50e55 0xd43b58c1b073a) (w 0x1a9c00c87690942 0x63c28d869d119a 0x249201ac0330ede 0x1dbc28c86a712ea))) (q (q (w 0xfdc4fc403f8066 0x14643538975007e 0xcc3b780190ed2 0x21ec3b7403f8e56) (w 0x2f34258405b8066 0x1fa420684b90aa2 0xe744b28b45036a 0xca4274846d1a2e)) (q (w 0x1d9c3658c191aa6 0x16c3318ad90d22 0x12ac3e080190ed2 0xd439f803f07ca) (w 0x290201ac0330ede 0xd601a876d0032 0x49201fc53b0ed9 0x26c409405b89ae))))) (q (q (q (q (w 0x8c28c879a80bb 0x26e0a187328117 0x165a067cc450c1d 0x17cc2ed80d303f2) (w 0x4cc2e640d38da6 0xa34089806701ba 0x1b4c0aa80d3029a 0x85c29e80f1055a)) (q (w 0x22245f882ff05fa 0x8c4354858d0b92 0x1a7c4478913055a 0x118c20e40678116) (w 0x354070865906fe 0x10bc23083650102 0x75c28584cf0ada 0x239c50286d30a1a))) (q (q (w 0x244c35389750d4a 0x1e7416782d10596 0x8c407882890f7e 0xab4045869f111e) (w 0x7e2069c06705f2 0x8d420285d3011a 0x120c0b382df02f6 0x2845c384cf00a6)) (q (w 0x1d1c3b486d30ada 0x55445c8c7d0f2e 0x1eac06983050436 0x25d435287fd140a) (w 0xab4354858d0d4e 0xb44165888f1226 0xb34045869f059e 0xa2403387bf0f3a)))) (q (q (q (w 0xa84085826a80cf 0x89c105820f0396 0x286309824e811b 0x21b2069c2d70249) (w 0x36c02940d5873a 0x15e0e181c100ae 0x1e5a06dc21119c9 0x2eca06ec7471662)) (q (w 0x136c0f040f182b2 0x233419787bb07a2 0x54426483c28207 0x1e6c1368d33021a) (w 0x1eaa085c2bf0046 0x47c1e6410d857e 0x25c05c41138236 0xe8447240978272))) (q (q (w 0x61422787468173 0xb9c63e8799099e 0x466011879b1812 0x16346138121020d) (w 0x1a9c35488cd110e 0x1d641ae851d0d3a 0xaac0a182bf1452 0x4a405288a50e66)) (q (w 0x1e3408c826b0122 0x13cc02981110186 0x203411382e71812 0x296011879b0da6) (w 0x30fc5cd8ad50e8d 0x19c3ac84cf09e6 0xf0a083c6a5140a 0x1d1c1558d3302a2)))))) (q (q (q (q (q (w 0x1d640a18a5b05fe 0x466011879b00ce 0x11bc61f83370931 0x22c083856d0253) (w 0x2b22095c0a50eee 0xb2c12b81510bbe 0x17a42c6856d032e 0x22c35286a9020e)) (q (w 0x19c10d87590446 0x1d1c0b380a50eee 0x65a052c12b030a 0x2b2410d82ab191e) (w 0x4a40b381850e8e 0x163408c873304de 0x22c35286a90bd2 0x61c033819d0eb2))) (q (q (w 0x15942b18777071a 0x29416582e7187e 0x88c4c48264820f 0x29449e878d085e) (w 0x46608380230f36 0x1ddc466822713c5 0x1d6428e80670d3a 0x24f43c6842f0232)) (q (w 0x41c011879b014a 0x1a942f480f08233 0x8c3cd87590a3a 0x3c60c2874702ce) (w 0x29421786f10115 0x3c413787330286 0x80413540f18232 0x19c3ac82230116)))) (q (q (q (w 0x29449e878d085e 0x311a08cc0f1020e 0x9ac09884cd16ea 0x3c408c8777044e) (w 0x29449e8051020e 0x296096812e80a3 0x3c63dc85451461 0xd1c102814518c1)) (q (w 0x5640ad88e707a6 0x254447e869f0d4a 0x1e0a083c3210a32 0x46620689570022) (w 0x154446081c112ad 0x4ae17c824e8253 0x1ac04385790e65 0x42e0858310825b))) (q (q (w 0x20f462c80411009 0x8fc452810b1b2a 0x42e0288223057e 0xbfa097c0871991) (w 0x21ca089c13b0226 0x2040708c0103ee 0x3d617e81d901ea 0x59c1e681ff10e5)) (q (w 0xb2c13282630122 0x1b4c413811301ea 0x1e5c011879b156a 0x7dc05d40f580a2) (w 0x7641bb813b0282 0x30fc43982ff05fa 0x11c07b81670596 0x9bc3cb80f50f1a))))) (q (q (q (q (w 0x1e6c55a86d300a2 0x32413240f58046 0x9bc1738679114a 0x7fc56a40c9844a) (w 0x1e6c43e82cb08d2 0x1a9450281430046 0x1e6c29186a712ea 0x2a417741138046)) (q (w 0x4ce0b38c2c8263 0x4e625c87f90115 0x22c3cb824b0d49 0x6ac3d58369107e) (w 0xc6c09c816b1b4a 0x1eaa0a6c39d0782 0x1c620adc2230d6a 0x56c15f8dcb0216))) (q (q (w 0x1a9c443812d0d56 0x53404380890a3a 0x18a0a6c0230f36 0x1da43ed80970126) (w 0x11bc085879709fa 0x1e643d582250096 0x1ac35287fd0da6 0x14743538887025a)) (q (w 0x5343c68c730e66 0x1ad2031c0230f36 0x2240318dcb0472 0x1c6415f8dca80c7) (w 0x18e04480630356 0x140410d89690e8d 0xc143cb849d042a 0xaac23a89f7107e)))) (q (q (q (w 0x5ac2a881ab0f56 0xc6c09c8309003e 0x22242c680630782 0x50c28e869f0d52) (w 0x5343c68c730e66 0x18e1ce80230f36 0x24e031840d13f1 0x1da417080910329)) (q (w 0xc6c41b81511036 0x24c39983e5189e 0x1a7435387cb12ea 0x24e011879b0116) (w 0xb3404e80f30301 0x131440d8769032a 0x222441b847502a2 0x163434e87cb0d3e))) (q (q (w 0x8c3cd808b0d52 0x279415787470436 0x25e03189570852 0x29c2398b0d03d5) (w 0x118456a8c750872 0xabc3a38097063e 0x72421489e50da6 0x17a4502855312ae)) (q (w 0x1a9c4ba8b0b0d4a 0x1e6c031840d0116 0x37fc3b440978046 0x1ccc08985750e8e) (w 0x22c34e87cb012e 0x27944ab80930f1a 0x24e25180630852 0x57c16580dd0ed1))))))) (q (q (q (q (q (q (w 0x20f467b810b0fd2 0x1e6c0498777044a 0x18c4ab839d0046 0x12ec4af883c8127) (w 0x1e6c04987990f56 0x28d415d40938046 0x10ac04981ab19ee 0x24e03189570852)) (q (w 0x1c6431e81c101f9 0x24c03189570356 0x1164085815a812f 0x4b4048809707ba) (w 0x147421786a7110e 0x21c1da87331326 0xe74031840d0126 0x2522031c0230f36))) (q (q (w 0x1e0c290869f1096 0x1ac011879b00c6 0x1e742b880128127 0xc843c140138046) (w 0xddc092409780c6 0x1040e185410e2a 0xf0c3bb85530946 0x89415f883d02a2)) (q (w 0xb5416b827b0eee 0x1e6c11582cb059a 0x29e00980930046 0xea420688891771) (w 0x148434f884b012e 0x8c3cd80630f06 0x1f410c829a81bb 0xaac17f82fd0286)))) (q (q (q (w 0x106420d806501ba 0x29c04b83a9075a 0x1aa442587cb0b1a 0x1da4290869f0d3a) (w 0x18c3c1822b0da6 0xbfa032c0230f36 0x54442e80f50136 0x9b412182ab19da)) (q (w 0x1ff434f884b0446 0x163434e88cd0d4a 0x1e0c04985190d52 0x1e6c009806500c6) (w 0x1c4122407d8046 0x2440b38483029e 0xa2c168826504c6 0x1ff4508807d0596))) (q (q (w 0x1a7c35286a91112 0x146441b83230eee 0x1e5c0a88243057e 0x88c0288ced04da) (w 0x18c3c186d300ca 0x4c04980230f36 0xaac07a885c80a3 0x9bc673824302a2)) (q (w 0x1ff434f884b0126 0x163434e88cd0d4a 0x18c3c1851d0d52 0x8c3cd80130446) (w 0x1d1c089801280c7 0x194031873300a2 0x2d146cf80808027 0xc7c1b3405188c2))))) (q (q (q (q (w 0x97404081f91b3e 0x1442178c7d0596 0x163435389750da6 0x1a7c4448ba70d52) (w 0x19c2d587990116 0x18e2a980130eb2 0x14425c835f08e9 0x25d40318349107e)) (q (w 0x1e644448ba70d4e 0x19c2d585a10c46 0x1d64045869f0aa6 0x1da2031c6d30026) (w 0x47408f8c0904a2 0x1f2c0338777085e 0x4c3ac808b0d3a 0x4ec278846900cb))) (q (q (w 0x7cc20281250222 0x1a9c4ba86a5140a 0x154c03385410f32 0x1e5c00987590116) (w 0x5a4233407180c6 0x2e7408b80f90902 0xadc12e81410462 0x18c3cb807103f2)) (q (w 0x19c36985ab0a82 0x1a943fe869f111e 0x1aa42c686a712ea 0x154c00987590116) (w 0x133c57a808080c7 0x1b4c08f806504ba 0x1aa42c686a5140a 0x22c34f8889174e)))) (q (q (q (w 0x33c2038c0130eb2 0x286c127407d89ae 0x1344604817d0ed2 0x6dc1af84a5099e) (w 0x1142f785f10bc2 0x1a140338777024a 0x30cc5d3869d0f96 0x222423b81551222)) (q (w 0x31e4217807d0d3e 0x1a9450280630976 0x1e6c00987590116 0xd7c25240938046) (w 0x133c2ed8635036e 0x19c049806500e2 0x5546198ba70d0a 0x1f434f888908ee))) (q (q (w 0x1a9450280630976 0x1e6c00987590116 0x2d7c11840658046 0x25d434f888f056e) (w 0x4c3ac808b0d4e 0x1a9c4ba836080e3 0x22c011879b1866 0x13f46bc80e08127)) (q (w 0x19403880930102 0x2e9c03184bb00fa 0x2224011879b0da6 0x25d43528a050d3e) (w 0x4c3ac808b0d4e 0x5142c98d9c80c7 0x1fcc0eb8d2702b2 0x19647f832112a2)))))) (q (q (q (q (q (w 0x974118855916bd 0xae434f4071856e 0x15c400987590116 0x46203ec02300c6) (w 0x1a7c44785bd0da6 0x1e6c00987590116 0x132c3ee854f0046 0x4c3ac80670eee)) (q (w 0x8c03185710e32 0x442068ca08127 0x204c3c1409782aa 0x1f40aa8093012e) (w 0x1ddc36985bd0ae2 0x223c031871900ce 0x4c3ac808b0d3e 0x1ea2009c0230f36))) (q (q (w 0x1c3be40238072 0x2a5c15a80ba8073 0xaa2033c193060a 0x96c009407d8ade) (w 0x18840c280490117 0x1884045404984ea 0x15bc051807c8127 0x25e1d083ae80fb)) (q (w 0x1dc024807d0125 0x25e04b80548093 0x26e31081d10025 0x96a053c049093d) (w 0x376310801305ce 0x96a07aca8d04c1 0x188400980dd1756 0x29e05380f98136)))) (q (q (q (w 0x2ba046c2e30119 0x9dc1f689a11a32 0x62c06e826b1156 0x29c0248227011a) (w 0x126310809701f2 0x37431087c50115 0x15bc03440498092 0x126024805480d3)) (q (w 0x1f44098157019d 0x1242b787c500d2 0x14a03ec08b05ce 0xe4405282c106f2) (w 0x1f1403489571026 0x124113807d0ade 0x152024c08b05ce 0x22a024c049163a))) (q (q (w 0x15bc409405d80ba 0xdac259405d80ba 0xc3c00a406986e6 0xa942888cfd0fae) (w 0x26a00ac1c10542 0x174049407d80ba 0xa6422287ea811b 0x188404585690f8e)) (q (w 0x25e03e805d08e2 0x96c04dc4ef0fd5 0x4043ee84a9054a 0x25c3dc807d0146) (w 0x25e02e86210026 0x1d6c08287ef0e69 0x7b2052c7850f1e 0x1d0c3a281911112))))) (q (q (q (q (w 0x5ba053c8cf0d8e 0x27c0b185e9156a 0x1ac430388891096 0x1cf40b887f103da) (w 0x29c3aa86c90eae 0x1d140fa81ec814f 0x29ba057c8cf0e86 0x2bc3ab873d013a)) (q (w 0xcc05280a70002 0x10bc16580ef0972 0x1abc3f583770f8e 0xe8415384a90126) (w 0x188404b80f50a2a 0x11c420680490202 0x1dc01787dd0f72 0x602e807d0146))) (q (q (w 0x1f6007800d1441 0x3840c981f9138d 0x1a3c36889290886 0x39c30186190c9a) (w 0x17743a28bc7109e 0x4c045803300fa 0x1f42ee874280fb 0x1f6019808b0ade)) (q (w 0x1f1c2b7809b0ad5 0x174310842f155e 0xaac1ae807c8127 0x22c2b7854d0d66) (w 0x19ec23983d280fb 0x86c6a68e2903e2 0xa44034408b8e7a 0x1acc04584cf137e)))) (q (q (q (w 0x8c2b780a30a9a 0x145c03e87550e12 0x401780490066 0x1aca034c05d0c42) (w 0x15bc052883f101e 0x1240198069011a 0x4017805d0c42 0x74405140018126)) (q (w 0x4c0008077005f 0xba000c05d0c42 0x18840098001081a 0x15bc1fe400180ba) (w 0x1884009800104b6 0x1a000c05500ba 0x6403180010a7e 0x6429f8062805f))) (q (q (w 0x1c017813e8067 0x50414940018002 0xbe06284f0800f 0x18a024c23b0d69) (w 0x403940558032 0x26f4189867080bb 0x18603080c680d3 0x1ce2d9856314e5)) (q (w 0x127203bc0010941 0x43d0407d8002 0x23600087388117 0x1e22049c0010ebd) (w 0x43c940978002 0x29600083f08137 0xa0a053c0010edd 0x43d240af8002))))))))) (q (q (q (q (q (q (q (q (w 0x31e0008570818b 0x1d32067c0010db1 0x414240dd8002 0x3d6000867e81df) (w 0x26ea07cc001199d 0x46c440fd8002 0x860008020820b 0x348a085c00107e5)) (q (w 0x41d841118002 0x600082708227 0xf8208bc5350189 0x144419c8b1f01b6) (w 0xe840c28b6304d2 0x14ec03140db8152 0x231406740638032 0x36e13980da8233))) (q (q (w 0x1d208ec5110b15 0xec15d407588e2 0x3600681ce823f 0x322007c00f03bd) (w 0x24d404b40198032 0x39e073884e8193 0x5a001c0030009 0xa401640058a22)) (q (w 0xa61cf8012802f 0x4a016c3a30025 0xd64009412d86a2 0x4fe22480128273) (w 0x4a0a6c3570025 0x10940094155889a 0x566210801282af 0x4a071c0e30025)))) (q (q (q (w 0x10240094163884e 0x5a61fa835a8027 0x3a2076c3f501d9 0xfd407540e987ea) (w 0x5be1fa842c81d7 0x5a0bdc03b0d15 0x83407b40178056 0x1c1402a402b808e)) (q (w 0x11a456c8006808f 0x10cc20980088303 0x2f9c234846b086e 0x2b541a2834106c6) (w 0x61e28582171076 0x32040c7c4130325 0xd8c6ce419188d6 0x16540c880070286))) (q (q (w 0xcb40c0843701ca 0x140c2858217030e 0x249439440e595aa 0x61e1f08867085e) (w 0x3840cac1f90a19 0xb2c1288750832f 0x1d4c3e5856d1812 0x24c28d869d0a7e)) (q (w 0x131c004419980aa 0x6045a2813b0a1a 0xf9409e419d88d2 0x67421783f707ba) (w 0x61c1948bdb068a 0x25d407284dd09b6 0x1a944738a050d4e 0x2ba43aa839d0d92))))) (q (q (q (q (w 0x306c3ab869f1096 0x1a7446680550eb6 0x6520c3c0930a36 0x10bc0b68181168a) (w 0x24440a81990ea2 0x133c26d8755030e 0x14fc3a980e515d2 0x212c3ad86c900aa)) (q (w 0x1a944738a050d3e 0x1a9c4ba869d0f96 0x11e02380930a36 0x6045a2813b032d) (w 0x3cc0ca416d88d2 0x2b6425c81b481e7 0x1b0c0308b451832 0x1546c286930eae))) (q (q (w 0x11c274846d0d92 0x1a7446686a5140a 0x24c29186a712ea 0x7ac0fe8a7480c3) (w 0x306419581b50346 0x23343528a050aa6 0x2b64354858d0d3a 0x269c2068b4500aa)) (q (w 0x1a9c4ba84690276 0x1ebc19f41818a46 0xe7402583e50546 0x1d5439481810eae) (w 0x11a4206840f0286 0x11f43648055134e 0x11c274846d0946 0x24c29186a712ea)))) (q (q (q (w 0x32e45e6406180c2 0x7aa0c3c4b10aa2 0x28145c88503042e 0x4f20cac5230d4a) (w 0x12c0c3840d004a 0x11b465c84e90732 0x2ba43aa4025808e 0x31f40ca84b9004a)) (q (w 0x10bc21b84330d86 0x1a9c425897500c2 0x154c25185230d3e 0x24c023847d00aa) (w 0x69405f805a804b 0x11e25f84bd0282 0x140a02dc411031d 0x1c12030c29709aa))) (q (q (w 0x182012c055004a 0x88c47a4061968a 0x12e4049c46d107e 0x30c029413d804a) (w 0x24f45c0856d0e4a 0x25d44b28a7c8187 0x15420785190d4e 0x5d411180c314e2)) (q (w 0x3120bac025027a 0x4f40ba81878976 0xcec0e68b6682eb 0x63e61f84f3127a) (w 0x5d40cbc2e70f55 0xe84710413d827a 0x1cdc43e874a82eb 0x30243d541998976)))))) (q (q (q (q (q (w 0x69625d8e10833b 0x6762d981750339 0x158453889030a95 0x61c25c80f715c2) (w 0x212c5748a7081ef 0x6ae0c385190d3e 0x1a9c4ba81a508d5 0xec6d2840d0a46)) (q (w 0xdd20dbc1870972 0x6dc4ab8da5064a 0xe141c580f70356 0x1540ba819d09f6) (w 0x4f401285b30972 0x25d40d2846881ef 0xac0c385230d4e 0x5d4176856d085e))) (q (q (w 0x82c53587aa8057 0x3dc17681750056 0x65c132402b804a 0x1a744668c0f0122) (w 0x9bc28c80f780aa 0x61a0cbc1870446 0x292c04a419d8a46 0x6943cf87370236)) (q (w 0x12ec26384c50332 0x25d41368c0f0d8a 0x1a9c07b87fd119a 0x65c0ce86a50d3a) (w 0x1540c38a7d0862 0x4f401580250446 0x25629d879e8057 0x99c06681a10315)))) (q (q (q (w 0xf34035809119ce 0x1a7442588cd0756 0x3de13782230d3e 0x1a1a031c0630189) (w 0x2ea08dc2bf044a 0x8a05dc1410276 0x45c011413d8a6a 0x61e20d83ca8047)) (q (w 0x14a055c0ab0215 0x365209fc155027e 0x352c121824704da 0x1fe15f8a6b00fe) (w 0x37e1ea84f701bd 0x4f606280630279 0x30a0aac39915b5 0x14ec06240c3831e))) (q (q (w 0x6e00d819a8317 0x11bc19c83a10631 0x66629d8158832f 0x4a0a6c14d095d) (w 0xb6071802d0272 0x11a2071c53f0071 0x4e604d80010412 0xf20cdc53702b1)) (q (w 0x532096c4af025a 0x1b20a6c46d09d6 0x217404b406d89c2 0x104c7288008833b) (w 0x20dc23a84371902 0x13740b68e111956 0x2814072832d09a2 0xd1c35386c512ea))))) (q (q (q (q (w 0x148c35288e70682 0x148c34f88891aaa 0xb5406941a180aa 0x6ae21b812481a7) (w 0xaba0dbc4db1071 0x31c2a741bd858a 0x72668b80768387 0x46c097817b02c1)) (q (w 0x29208dc087044a 0xe7423884f90096 0x132c0a38089021e 0x8940b580411b96) (w 0x48c056417b857e 0x38c02a412396fe 0x4f400580c702f6 0x736238837c8397))) (q (q (w 0x73e03e81e90359 0x31f430a833908ad 0x7bc0df85b3039e 0xc0c06e821502be) (w 0x27e4335858d14b6 0xe41668143003e 0x2342fb809b039a 0x151c2a180a700aa)) (q (w 0x72c2068957073a 0x72e09e800b018e 0x4be09781610d0d 0x1f8426d80790fcd) (w 0xbd4045892d065e 0xf0418d8309060e 0x33c08d812f0a26 0xac404d8001014e)))) (q (q (q (w 0x12e46e58037010e 0x2d5450140378aa2 0x1fa418d808b1836 0xe4a03cc0550782) (w 0x1e208dc83f09d2 0x15141ce83c1023a 0xac404d8037058a 0x192a01bc0870016)) (q (w 0xf941848307155a 0xe4c41f4079989e 0x1b5c04584cf08da 0x1dc03c809b05a6) (w 0x150c15980dd00aa 0x72c01b840d12ae 0xde09e800b018e 0x476089830b0779))) (q (q (w 0x66408680630385 0xde01b8c3b018a 0x41208ec0a50239 0x222425c839d13ce) (w 0x154401b85230d3e 0x79c0c681ac825f 0x13407484f68333 0x8f412641ad80aa)) (q (w 0x71c07e41998332 0x1f408981ad0332 0x12c00f846f061a 0x1544112812f18e6) (w 0x23e3d581c3011e 0x88c28a830d0209 0x257c69940fd873a 0x15b42678502825f))))))) (q (q (q (q (q (q (w 0x31d43a4419984b2 0x71c12041ad939e 0x6b419483e10332 0x2814217812f1912) (w 0x1ff411180c30732 0x4be25c85230d4a 0x12c502819918f5 0xe6401b85230d4a)) (q (w 0x1f6c32941998446 0x158c1eb826b02ce 0x21740a882410332 0xc341dd812f1886) (w 0x3f41cc80c30096 0x1a9435387fd12ea 0x23c111822d0a46 0x70c2a785510972))) (q (q (w 0x3b4087408f806e 0x48c5b4804d028e 0x5ec08e8113060e 0x3b602a8dcb0112) (w 0x154425c8c31006d 0x4144af80f081fb 0x2c01b8c7301fa 0x3c604785510972)) (q (w 0x3b423882230095 0x2240e180f1023a 0x442044c08f1b96 0x89466b808f82be) (w 0x23e047824681db 0x3b621480ed12ad 0x5a402783890c29 0x3b43d5404f832e)))) (q (q (q (w 0x56429b8b9e81e3 0xbac07440fd8112 0x1184218825e820b 0x1a9c4ba8159081a) (w 0x43e01b80890a46 0x32ac4e789f90e69 0x10342008329009e 0x1a943fe842902b2)) (q (w 0xdc29186a712ea 0x43c04483b50772 0x264c4328578809f 0x221c3528a051536) (w 0xac6ff85230d4e 0x1ac1da810f009e 0xe744ab840d0456 0x13e01b808901fa))) (q (q (w 0x3c602780f10111 0x3c4111802b0cb5 0x3f401b822b009e 0x47c0828cf68057) (w 0x3c64b28c48809f 0x10ac0ac804f0f55 0x3f4015808712ae 0x31c005402b8112)) (q (w 0x26207ec02b009f 0x1f426781b30902 0xca41878339095e 0x12c0248401046e) (w 0xed42388b05021e 0xac4ab84cb073a 0x1a943fe8a05003e 0x12601b80890a46))))) (q (q (q (q (w 0x2c41df802f0f5d 0x6fc002404b814a 0x144427483391272 0x13c46d68c20800b) (w 0x30d204cc511015a 0x24401a82510d42 0x12c4184802f077e 0x1a743e581db096a)) (q (w 0x12c426780e4805f 0x9240a881dd106a 0x634017821d01de 0x1403e8099009a) (w 0x23c28880eb0096 0xe740ac840d01da 0xac4ab84cb0016 0x28142158149003e))) (q (q (w 0x25d435288e70bd2 0x3f429186a70d8a 0x30ec0248089006e 0x3a408f40058056) (w 0x21c21581590082 0x255c00280fd0056 0x10343f480f10112 0x6f4116839d02b2)) (q (w 0x25d434e87cb010e 0x1403c85230d4e 0x3f401589570996 0x3c2005c0370112) (w 0x2c28882250236 0x1a7435387cb12ea 0x6f403c80770a46 0x3f40028087045a)))) (q (q (q (w 0x5644ab802b0996 0x1601b8089081a 0x1cea005c3090025 0x4340024013977e) (w 0x14e455282fe8057 0x1474354858d0026 0xafc23d82ab006e 0xca40994013800a)) (q (w 0x6dc1a2824f0e6a 0x8640a1800717ce 0x239c17e82ff1592 0x1a743e586a50ffa) (w 0x148c36286a90b1a 0x1e1ae80d5006a 0x27e4234843300b5 0xc1406a803505ae))) (q (q (w 0x16344ba80550286 0x148c35386c50d52 0x10a40158007186a 0x4c01b82ab13ca) (w 0xafc0ad8005057e 0x10cc2344007800a 0xae027802a8027 0x1b343b181030301)) (q (w 0x1ff401980550862 0x1eac251869d0d4a 0xdc0158523057e 0x31cc02a8a59000a) (w 0x279421480070056 0xf02015c005057e 0x206c0a8839d100e 0x148c34f88890056)))))) (q (q (q (q (q (w 0x27942148007010e 0x12d2002c037000a 0xf02003c309061a 0x2e08480ff0016) (w 0x204c00281b90e39 0xf04035854f0556 0x45c0cd80c7090e 0xae063805d1026)) (q (w 0x2a017c0050425 0x20442a587b90a6e 0xac063805d005e 0x12ba005c05d0336) (w 0xf6a015c471069e 0xe74005402f8672 0x6d408a80468017 0x2b6423481810656))) (q (q (w 0x104c471403380aa 0x1ae401940358282 0x303c60c86a5140a 0x25d401a869d119a) (w 0xce02a851b0d4e 0xa6425c821f03dd 0x6542eb8031051e 0x1fa4274846d18fa)) (q (w 0x142a9847d0b3a 0xd626285968063 0x1e3c0728245017e 0x16f423581410062) (w 0x10c421b84330f22 0x2224012842f07ee 0x25d435288e7140a 0x20bc02a853b0d4e)))) (q (q (q (w 0x2c28d869f111e 0x4ac2854031800a 0xccc616837f02ce 0xf0201bc47d0652) (w 0xd1418d801d00b2 0xdc3b3401d8682 0x91407240378352 0x165400e80370f1e)) (q (w 0x4ec06080bf0c4a 0x2d4206841300a2 0x1e4456c89a708d2 0x942de80330afa) (w 0x1a944738a051112 0x1a9c4ba869d0f96 0x223c41780550a76 0x14005851b0d3e))) (q (q (w 0x2e9c05d401d8062 0x104444484dd09b6 0xb4c143864d13fa 0xc62018cc1b065e) (w 0x3341db80850086 0x6240d386b10122 0x30b407a849102ce 0xf02019c46d09d2)) (q (w 0xc3c18384af02a6 0x50c04681270066 0x6a4053809b026e 0x11b427485d712ae) (w 0xce02a853b018a 0x840f5883b0005 0xd41e48a970656 0x17e43278a050b1a))))) (q (q (q (q (w 0x19ac04e809f0c02 0x4e428486630cca 0x6a4053803308d2 0x22c2ce853b018a) (w 0x33c04d80010062 0x1542a983a5003a 0x60058005004a 0xb2c3f581e504a1)) (q (w 0x142c0d281908007 0xc2b684cf126a 0x15421784370866 0x310c25d80608007) (w 0x74001803e803b 0x1a7c4448881006a 0x1a743e586a5140a 0x46428d86a712ea))) (q (q (w 0x216c1fd400380aa 0xac40aa806b0636 0x269c2348ad9081a 0x1a9c4ba86a511ce) (w 0x146c34f888f0b7a 0xc1f2802f085e 0x2c012800100aa 0xf9430a4003800a)) (q (w 0x1dc0c185b30c96 0x1fec19c805f17de 0x2c001802189d2 0x89c06140038002) (w 0x2c0008003005f 0xc620980668007 0xb2c12e84dd0ba1 0x39426784d10ada)))) (q (q (q (w 0x10bc21b8433012a 0x2814440831f003a 0x1a9c4ba86a511ce 0x16f40d086a90b1a) (w 0x1544448003115e 0x9428d869f111e 0xb2200ec0050016 0x27e454b81e30826)) (q (w 0x1cd421b84330286 0x163435389750ca6 0x11aa019c51b0d52 0xd40b680bb07ee) (w 0x281401981b701b2 0x1a9c4ba86a50ffa 0x146c34f8889174e 0x13741fb816c8067))) (q (q (w 0x1cac07281b713f2 0x281402a80330ed6 0x25d435287fd11ce 0x1a7c44488af0d4e) (w 0x1400180250a36 0x205400e40338016 0xc4235401d8066 0x5b405d876d086e)) (q (w 0x3940db84dd09a2 0x28145d38035012a 0x25d435287fd11ce 0x22bc354858d0d4e) (w 0xc628d869f1112 0x5400380750fd5 0x255c21585470382 0x204c003c2a3024e)))))))) (q (q (q (q (q (w 0x1a4018401587ca 0x9402a801d002a 0xc00280010016 0x562098bc08007) (w 0x11a400ec0bf0355 0x18c0054031802a 0xbc01040338006 0x11dc14a80dc8043)) (q (w 0x85c31b402f936e 0xc44a080d302f2 0x54009840d017e 0x4e0a180cf13f2) (w 0x634718820f0251 0x6cc4bb8165004e 0x5c410d801a804f 0x198c2f3802701ba))) (q (q (w 0x2e9c01784b90026 0x4e053808b006a 0x11a4208843700cd 0x16340db89f9002a) (w 0x19d433b881f12ea 0x50c05380130cda 0x7c0468815015e 0x33c002802500aa)) (q (w 0x8403e80030116 0xe00580010066 0x4e06c87ff0da1 0x11ac23484130039) (w 0xf9400340158176 0x401988130006 0x1eac000c39d0016 0xce45ff83e08007)))) (q (q (q (w 0x1e49e818f0ada 0xc00280011521 0x3440b386948037 0xe7419487e9185a) (w 0x13a402a87751832 0x1a742f488cd0a7e 0x7602a851d0d4a 0x6c00e8399000d)) (q (w 0x2c00180050002 0xd40db80148007 0x2e9c003c0e509ba 0x239c50287790037) (w 0x1a9c4ba86a50ffa 0x146c34f8889115e 0x15401280010006 0x15429f80050016))) (q (q (w 0x15400080e30016 0x1ee409640018016 0x64c0fc85048007 0x2a040f5400581c2) (w 0x1d0c6b58bb28017 0x7e10b850a803b 0x38405f81f91295 0x105c5a44021824a)) (q (w 0x1740008a88804f 0xce15f854c805f 0xf44c0806b102d 0x16bc0e18373081a) (w 0x31c15f82250066 0xcc083875c8067 0x2224457802f0a6a 0x14643d5805d0d3e))))) (q (q (q (q (w 0xb400140238046 0x1b3c230816d081a 0x175c21d84e109be 0x28144ba8773099e) (w 0x146435286a70a72 0x2f0a001c46d0f02 0x195402285e102fa 0x28427084df18ea)) (q (w 0x195407080f30a02 0x28143e589750b1a 0x1a7435386a91112 0xb64290869f0d4a) (w 0x138426f86cf08fa 0x2efa016c00100ba 0xc420e855b01f6 0x50c4fc8bdb0e02))) (q (q (w 0x1834351872f0652 0x864036818501b6 0x31d428686550e86 0x138426f84cf0d9e) (w 0x25d435288e7140a 0x3ec180402f8d4e 0x2ec5a2846b0ab6 0x131c26285010466)) (q (w 0x25d42c6802f0caa 0x1a9435386a9140a 0x146427084df0d9e 0x174001802d0eca) (w 0x68a001c0010046 0x16343aa8af504ba 0x1a943548549140a 0x2cc29088b30882)))) (q (q (w 0x2482016c6cf05b2 0x1e0428c843b1102 0x14c09880aa805f 0x12e45e2814d027e) (w 0xbc29b80290192 0xc6c7802d0eca 0x8c063805d0002 0x55c4f289d08007)) (q (w 0x11aa018c7c902c6 0x1b22019c0bb028a 0x2ec23440358232 0x137c438885d03aa) (w 0x25d434f888909c2 0x1464354858d0d4e 0x222462d85550aae 0x1bc5190d3e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,213),(1,1720514711135395924),(2,911157117252113658989210992644),(3,7464813206819328979056613053005828),(4,23576857594774246886965257),(5,767560909615908253260809953310),(6,22971509232241996432949276),(7,3136257265096450080786),(8,36573400627087203430055940),(9,6912663599),(10,106388829784831337976659972),(11,1657520383324430375),(12,9408686257138436579481),(13,7464813206819328979056613053079556),(14,10921427353724378578982),(15,24696963119),(16,881439000522756831870957355012),(17,2081002),(18,17114234932),(19,1531273906789720093),(20,14430134362),(21,130857723322573),(22,7748514364927266110518995718930487),(23,7896161296495800074324),(24,140753260421210),(25,973127259486732798524173680644),(26,1474565),(27,572023680579502165),(28,12483231802),(32,9408897926870947217567),(41,13825851550),(42,2089050),(43,1058457525413044379),(46,2080894),(47,130857454854359),(49,17114677368),(50,107606943208919322979639300),(54,215512802779166),(55,60480052191273),(56,12987949149105596833821),(57,636378257884660029478548234418),(63,64080079044597103669428376),(64,1747438439814627332),(69,15436021862),(70,10201530392),(73,9408902456312050671797),(75,14228062292),(77,14362280022),(80,13135477955743474704419),(81,140753260740795),(83,12214796342),(91,106398090113414984043274261),(92,1058472920455012533),(95,1769956437951479812),(99,2105598),(101,193520154091551),(103,983045),(107,193520221249615),(108,196819494035503),(110,11275272232),(111,70729097265500169579045018),(112,213860246470686),(113,12483231835),(115,1878051627853119541),(123,513184028333783163590768688144332356247637),(124,17047175288),(133,8191322759209252225174),(144,1261037034668236822),(146,215509513912350),(152,8523395679382683443353),(154,7261357677332248385869096096514052),(158,1917048),(165,103065021790280491071086596),(167,1878024136908111907),(171,14832738394),(174,10773132750418941878306),(177,14832345178),(181,129757137559733),(182,111234162335762173584064516),(183,995412079572910171),(186,129207046168757),(191,3136257270044453732370),(195,186922681212953),(197,15704457307),(199,1148544913002455223),(201,2878034376010418585604),(206,116555480989732),(207,66526561083412),(209,111225234039564654564573188),(215,186923084324941),(216,6107602969),(228,9408888943313809883311),(233,175929981124653),(250,15385070996816761626652),(252,213312570884100),(253,1058472920119435445),(276,911220585857580381574976053252),(287,1148521271623344298),(290,215511728971806),(355,995396684866797725),(356,569483248557709473859642834972),(372,1153061708313059515),(559,116560715538516),(632,140203773485214),(676,17181794485),(710,3547457),(729,140202699579566),(734,20669964333),(744,579387977797812130688010534940),(749,3186987),(756,3481897),(810,23623360543),(823,1148539415243096220),(825,22885007428),(859,3137657),(865,117659824545844),(981,1917114),(996,140753260740789),(997,3383607),(999,66524614680614),(1009,1531274456545533971),(1022,3481959),(1042,1148547111958536367),(1054,102816485245076),(1056,3383679),(1058,2924853),(1061,3416405),(1063,414377898989232148),(1065,2924885),(1070,8121057316),(1076,22817710085),(1081,66527836299302),(1088,3449209),(1091,3514649),(1092,3416421),(1095,3416373),(1106,1148521271623344282),(1110,196821105041478),(1111,2916357),(1118,1441221702968533024),(1124,9408839380075791401135),(1126,3383639),(1137,1585317652476911648),(1139,3481929),(1147,7248511061),(1168,230905965559902),(1175,486439342995439636),(1182,1148544913539522743),(1202,193520221249623),(1210,3514721),(1213,1540282755446136857),(1223,8120926293),(1241,130857723322570),(1256,140753260478620),(1282,3481969),(1288,23891124260),(1300,13691756731),(1331,128657088274516),(1349,6107619413),(1355,175925551816736),(1396,22817759317),(1402,24696963149),(1411,544986138151395347),(1421,98966247473185),(1431,10330559504839807803414),(1445,186922681409565),(1491,23891189805),(1527,130857387614374),(1548,188022595969094),(1558,1148547113099509926),(1568,140203236450487),(1577,193520355418141),(1598,1148547113099706558),(1599,812182365713552352196216471607),(1636,6936791021115222990996),(1727,193520154107989),(1764,71032509316528143911428249),(1765,129207381754012),(1800,128653061865505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x195403688af0065 0x137c01b84c7098a 0x25d434f888909c2 0xc02e85190d4e) (w 0xf621f8920806f 0x1b0c01fc0710345 0x1a9c4ba888f0882 0x212c43486a90b1a)) (q (w 0x1a945028af50d3e 0xb6c00240438a32 0x10c2ae8c5305ba 0x212c43486a712ea) (w 0x1a945028af50d3e 0x2204018803d0a32 0x31c02e85190a6e 0x1601b80030046))) (q (q (w 0x68a01ecc7f0ea1 0xa401e80439696 0x281434f884b0a6e 0x1a743e586a511ce) (w 0x110421f842f0a32 0x1a945028af50ab2 0x220401a89210a32 0x2cbc0c9403d8a32)) (q (w 0x2c6c08583030122 0x10fc21781310e52 0x110421f80430882 0x212c29b80290ab2) (w 0x163435388870d3e 0x1a945028af50d52 0xf445789210a32 0x1a7c44080311112)))) (q (q (q (w 0x17400085190a6e 0xdc0018023018e 0x1522001c6b7000a 0x2742002c023018e) (w 0x28c0b181571452 0x14dc29c87790063 0x8c00180c709b2 0x22f4004403780ba)) (q (w 0x50c09080bd0326 0xf8404880a90e5e 0x2484217843f0882 0x22b401487650652) (w 0xbc0168af5174e 0x281444087850eaa 0x1a7442086a50ffa 0x1aa42c686a7110e))) (q (q (w 0x146c34f8889115e 0xcc09240098a6e 0x1d6c4398017003e 0x222445786a712ea) (w 0x1a945028af50d3e 0xfc220843f0a36 0x25d4447843f0882 0x22bc354858d0d4e)) (q (w 0x281457a869f1112 0x2204490851b0d4a 0x31c01b80090a36 0x1740118003000a) (w 0x31c01840038002 0x14dc00180f90046 0x2a5c2e8400380ba 0x332439b8e11030e))))) (q (q (q (q (w 0x404337803b02c2 0x217450884b902d6 0x35c41e815101be 0x6bc0cf840f00d6) (w 0x8943c3876d0196 0x16343d5853b057e 0x1aa4444884b12ea 0x428c869f0d4e)) (q (w 0x1fa002c00300aa 0x415f82e70032 0x1eac004c2230006 0x5440ce4005800a) (w 0x25ec3978083107a 0xc02a87810862 0x12e415f8dcb0002 0x8a4006401782d6))) (q (q (w 0x1e140ce80d903a6 0xb2c1bb80a10172 0x1cc464856d00a6 0x89402084f10456) (w 0x281434f88890d9e 0x1a743e586a50ffa 0x104c28c86a90b1a 0x400180550822)) (q (w 0x12e415f80050f92 0x103400b840d02d6 0x1428c869d119a 0x1544b28780801b) (w 0x5e28c86a712ea 0x660ce80a102b9 0x175400c84c50029 0x1184114843701c2)))) (q (q (q (w 0x2e43c280d903a6 0xba4039856d0596 0x89402084f10456 0x1a7c44486cf057e) (w 0x1f2c35287fd140a 0x35c354858d0d3a 0x1a9c4ba8055001a 0x400180050a32)) (q (w 0x43b2800d002e 0x103c02a400d8006 0x344c7800d0006 0x5622f8054801b) (w 0xc02a8001081e 0x263c00a4017801a 0x340018001002e 0x34004845e801b))) (q (q (w 0x56000800300aa 0x132c0e28315096d 0x13a423681fb0126 0x5e00188250012) (w 0xc02a840f0029 0x4dc07b872c8033 0x1dd421888e3016e 0x1a9c4ba869d119a)) (q (w 0x14fc34f884b0756 0x14640048825002e 0x15400c8005001a 0x140ba80150006) (w 0x2a2c04d4005801a 0xc02a8001012e 0x1409e4009800a 0x1ac0a8892e801b)))))) (q (q (q (q (q (w 0xafc1128cc90482 0x1540008097081e 0x5600282790006 0x13c4163802b02dd) (w 0x540208dc90972 0x15400082bf044a 0x38a00ac2790006 0x154004800d0172)) (q (w 0x23200bc0050006 0x404b80150362 0xc006800500aa 0x23dc0a5806e801b) (w 0x3406e840f15d2 0x1540008097019e 0xc002808b014e 0x15400280e3002e))) (q (q (w 0x5d4031400d8006 0x240018005001a 0x299c207898e800b 0x2600180550002) (w 0x1f3c16a832b02d9 0x30641948c2d02ce 0x2fba006c0550862 0x5627487cf02ce)) (q (w 0x16cc02f83390391 0x1e0400a82cb18fa 0x281401a8765001a 0x25d434e88cd0d4a) (w 0x11b4274851d0d4e 0x222401a8064801b 0x1a7c42586a511ce 0x3400ac0250a3a)))) (q (q (q (w 0x1e142de8006801b 0x281434f888f1112 0x25d435287fd11ce 0x1f3a003c51d0d4e) (w 0xb243b582d502e6 0x2c1c00880d7026a 0x223c2de840f0196 0x1a9c4ba86a50ffa)) (q (w 0x1a7c42581af004e 0xd400680070a3a 0x4004802500aa 0x152003c0050006) (w 0x61400e400994ce 0x24f463e400d82ce 0xca460c8781031e 0x154004800d185a))) (q (q (w 0x1a7446686a50bd2 0x400280030a3a 0x1400a4007800e 0x1e00380098006) (w 0x239c367801b0f09 0x1a9c4ba80551112 0x1a7c3528a050ffa 0x1401280070a3a)) (q (w 0x2ba2003c0010006 0x24003400d9096 0x260068054800f 0x68a006cd7f0135) (w 0x62c251800b15ea 0x11f406780550aa6 0x25c20780d70196 0x213a005c0a700aa))))) (q (q (q (q (w 0x2c008c07b056e 0x2e02a8097081e 0x1a3c0058c410019 0x25c00486030cc2) (w 0x4002802500aa 0x53a004c003000e 0x5fc2ed81770376 0xea415681f9001e)) (q (w 0x39c0fa8ba70fc6 0x33c444884b0a76 0x2e04b80110026 0x365d388450b79) (w 0x2040108853035d 0x32c06b80e1001a 0x4c008800b0cc2 0x25c20780cf014e))) (q (q (w 0x13c44d9400b8116 0x229411f804100ae 0xaac1568039044e 0x5fc25c813d045e) (w 0x9c3f183a903ea 0x25c207884b111e 0x9400380090016 0xc0008055000a)) (q (w 0xc8c33981ae8017 0x9140d1400f898a 0x3c067800d017e 0x103c06b80cb0116) (w 0x1984347801100aa 0x2404b840f0016 0x1540028025000e 0x10006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h28 h32 h36 h44 h48 h50 h52 h56 h58 h59 h61 h64 h81 h97 h114 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1799 36)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108575 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1142 71),Z2317,Z3572⟩,⟨Z446,(R Z1423 u96 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3791⟩,⟨(R u70 Z668 70),(R (R u32 Z1611 32) u64 64),(R u56 Z2863 56),Z3984⟩,⟨Z929,(R u7 Z1978 7),Z3327,Z4113⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z1214 u96 96) u120 120),(R u126 Z2361 126),Z3619⟩,⟨Z495,(R Z1476 u125 125),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3860⟩,⟨Z709,(R u50 (R u36 Z1707 36) 50),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4010⟩,⟨Z980,(R u121 (R u97 Z2104 97) 121),Z3380,Z4155⟩⟩,⟨⟨(R u7 Z286 7),(R Z1317 u122 122),(R u48 Z2392 48),Z3708⟩,⟨Z556,(R u126 Z1516 126),(R u50 Z2759 50),Z3886⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),(R (R u61 Z3129 61) u62 62),Z4034⟩,⟨Z1039,(R Z2168 u122 122),Z3433,Z1039⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1365,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3759⟩,⟨Z609,Z1560,(R u56 Z2815 56),Z3945⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u6 Z1923 6),Z3246,Z4062⟩,⟨(R u70 Z1093 70),(R Z2222 u123 123),Z3505,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1150 71),(R Z2327 u125 125),Z3578⟩,⟨Z466,Z1428,Z2626,Z3823⟩,⟨(R u70 Z676 70),(R u97 (R u65 Z1673 65) 97),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3988⟩,⟨(R (R Z945 u67 67) u81 81),(R u71 Z1999 71),Z3335,Z4120⟩⟩,⟨⟨(R u6 Z259 6),(R (R Z1263 u73 73) u81 81),(R u126 Z2372 126),Z3652⟩,⟨Z510,(R Z1480 u125 125),Z2730,Z3864⟩,⟨(R u71 Z723 71),Z1746,Z3097,Z4016⟩,⟨Z993,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3386,Z4166⟩⟩,⟨⟨(R u71 Z302 71),(R Z1321 u122 122),Z2419,Z3715⟩,⟨Z568,(R Z1528 u96 96),(R u126 Z2787 126),Z3907⟩,⟨(R (R Z791 u96 96) u112 112),Z1852,(R u126 Z3204 126),Z4042⟩,⟨Z1057,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439,Z1057⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z1373 u123 123),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3763⟩,⟨(R (R Z628 u69 69) u73 73),Z1575,Z2843,Z3957⟩,⟨Z900,(R u70 Z1938 70),(R (R Z3259 u123 123) u125 125),Z4068⟩,⟨(R u70 Z1100 70),Z2265,Z3512,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1156 71),(R u48 Z2331 48),Z3602⟩,⟨Z474,Z1456,(R Z2641 u123 123),Z3828⟩,⟨Z686,(R u97 (R u65 Z1681 65) 97),(R u121 Z2943 121),Z3996⟩,⟨Z952,(R u71 Z2004 71),Z3351,Z4127⟩⟩,⟨⟨(R u70 Z271 70),(R (R (R Z1292 u25 25) u28 28) u58 58),(R u48 Z2383 48),Z3658⟩,⟨(R (R Z524 u67 67) u73 73),(R u32 Z1484 32),(R Z2748 u125 125),Z3868⟩,⟨(R u71 Z730 71),Z1763,(R (R Z3101 u122 122) u123 123),Z4022⟩,⟨Z1002,Z2147,Z3410,Z1002⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1345 u25 25) u28 28) u59 59),Z2424,Z3721⟩,⟨Z576,(R u32 Z1537 32),(R u56 Z2807 56),Z3919⟩,⟨Z845,Z1886,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4048⟩,⟨(R u6 Z1071 6),(R (R Z2195 u44 44) u59 59),Z3460,(R u6 Z1071 6)⟩⟩,⟨⟨Z428,Z1405,(R u121 (R u97 Z2531 97) 121),Z3778⟩,⟨(R u6 Z644 6),(R Z1581 u96 96),Z2847,Z3969⟩,⟨Z907,(R u70 Z1950 70),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4076⟩,⟨Z1110,(R (R Z2274 u100 100) u112 112),Z3519,Z1110⟩⟩⟩,⟨⟨⟨Z141,(R u56 (R u32 Z1178 32) 56),(R u48 Z2340 48),Z3615⟩,⟨Z481,Z1465,(R Z2646 u123 123),Z3832⟩,⟨(R u7 Z695 7),(R u97 Z1687 97),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩,⟨(R (R Z975 u28 28) u52 52),(R u121 Z2093 121),Z3373,Z4135⟩⟩,⟨⟨(R u70 Z278 70),Z1301,(R u48 Z2387 48),Z3668⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1506 u62 62),Z2753,Z3881⟩,⟨(R u32 Z745 32),(R u97 Z1786 97),(R u61 (R u57 Z3118 57) 61),Z4029⟩,⟨(R Z1027 u5 5),Z2161,Z3424,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1354,(R Z2430 u112 112),Z3746⟩,⟨Z581,(R u32 Z1541 32),(R u56 Z2811 56),Z3933⟩,⟨(R u50 Z860 50),(R u97 Z1895 97),(R u61 Z3227 61),Z4054⟩,⟨(R u6 Z1077 6),Z2205,Z3491,(R u6 Z1077 6)⟩⟩,⟨⟨Z437,Z1415,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3784⟩,⟨(R u6 Z651 6),(R u32 Z1595 32),(R Z2854 u120 120),Z3980⟩,⟨Z916,(R u7 Z1971 7),Z3320,Z4084⟩,⟨(R u7 Z1127 7),Z2304,Z3566,(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1144 71),(R Z2323 u125 125),Z3574⟩,⟨Z459,(R Z1424 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3792⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3985⟩,⟨Z931,(R u71 Z1993 71),Z3328,Z4114⟩⟩,⟨⟨(R u6 Z255 6),(R u121 Z1246 121),Z2362,Z3620⟩,⟨Z500,(R Z1477 u125 125),Z2700,Z3861⟩,⟨(R u71 Z717 71),(R u50 Z1710 50),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4013⟩,⟨Z981,(R u121 (R u97 Z2107 97) 121),Z3382,Z4157⟩⟩,⟨⟨(R u7 Z287 7),(R Z1318 u122 122),Z2393,Z3710⟩,⟨Z557,(R u126 Z1517 126),(R u50 Z2760 50),Z3900⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R (R u36 Z1823 36) u44 44) u52 52),(R u126 Z3198 126),Z4037⟩,⟨Z1045,(R Z2169 u122 122),Z3434,Z1045⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1370 u123 123),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3760⟩,⟨Z616,Z1571,Z2819,Z3947⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R u6 Z1924 6),Z3247,Z4063⟩,⟨(R u70 Z1095 70),Z2252,Z3508,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1152 71),(R Z2328 u125 125),Z3579⟩,⟨(R (R Z468 u66 66) u73 73),(R u61 Z1443 61),Z2627,Z3825⟩,⟨(R u70 Z677 70),(R u97 (R u65 Z1675 65) 97),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3993⟩,⟨(R (R Z947 u67 67) u81 81),(R u71 Z2000 71),Z3337,Z4122⟩⟩,⟨⟨(R u6 Z261 6),Z1269,(R u126 Z2374 126),Z3653⟩,⟨Z519,Z1481,Z2733,Z3865⟩,⟨(R u71 Z726 71),(R u36 Z1751 36),Z3098,Z4017⟩,⟨Z998,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3388,Z998⟩⟩,⟨⟨(R u71 Z303 71),Z1322,Z2420,Z3716⟩,⟨Z569,Z1534,(R u126 Z2788 126),Z3909⟩,⟨(R u1 Z795 1),(R (R Z1874 u5 5) u33 33),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4043⟩,⟨(R u6 Z1060 6),(R (R Z2192 u41 41) u44 44),Z3441,(R u6 Z1060 6)⟩⟩,⟨⟨Z421,(R Z1374 u123 123),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3764⟩,⟨(R (R Z631 u69 69) u73 73),Z1576,Z2844,Z3959⟩,⟨Z902,(R u70 Z1940 70),(R (R Z3260 u123 123) u125 125),Z4071⟩,⟨(R u70 Z1102 70),(R (R Z2270 u100 100) u112 112),Z3514,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1158,(R u48 Z2333 48),Z3609⟩,⟨Z477,Z1459,(R Z2642 u123 123),Z3829⟩,⟨(R u7 Z688 7),(R u97 (R u65 Z1682 65) 97),(R u121 Z2944 121),Z3997⟩,⟨Z954,Z2005,Z3352,Z4129⟩⟩,⟨⟨(R u70 Z272 70),(R (R (R Z1293 u25 25) u28 28) u58 58),(R u48 Z2384 48),Z3660⟩,⟨(R (R Z526 u67 67) u73 73),Z1487,(R Z2750 u125 125),Z3871⟩,⟨(R u71 Z732 71),(R Z1772 u33 33),(R (R Z3102 u122 122) u123 123),Z4023⟩,⟨Z1003,Z2150,Z3412,Z1003⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R (R (R Z1346 u25 25) u28 28) u59 59),Z2425,Z3722⟩,⟨Z577,(R u32 Z1538 32),(R u56 Z2808 56),Z3921⟩,⟨(R u50 Z849 50),(R u97 Z1889 97),Z3211,Z4049⟩,⟨(R u6 Z1073 6),Z2200,Z3479,(R u6 Z1073 6)⟩⟩,⟨⟨Z431,Z1409,(R u50 Z2560 50),Z3780⟩,⟨(R u6 Z647 6),(R Z1584 u96 96),Z2849,Z3973⟩,⟨Z909,(R u70 Z1951 70),Z3317,Z4079⟩,⟨(R u7 Z1116 7),(R (R Z2275 u100 100) u112 112),Z3524,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u56 (R u32 Z1181 32) 56),(R u48 Z2342 48),Z3616⟩,⟨Z484,Z1466,Z2682,Z3854⟩,⟨(R u7 Z703 7),Z1693,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4005⟩,⟨(R (R Z976 u28 28) u52 52),(R u121 Z2096 121),Z3375,Z4137⟩⟩,⟨⟨(R u70 Z279 70),Z1303,(R u48 Z2388 48),Z3670⟩,⟨(R (R Z551 u28 28) u44 44),Z1512,(R u56 (R u50 Z2754 50) 56),Z3883⟩,⟨(R u48 (R u32 Z749 32) 48),Z1789,(R u61 (R u57 Z3122 57) 61),Z4031⟩,⟨(R Z1028 u5 5),(R Z2164 u122 122),Z3425,(R Z1028 u5 5)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1359,(R Z2431 u112 112),Z3749⟩,⟨Z586,(R u32 Z1543 32),(R u56 Z2812 56),Z3937⟩,⟨(R u50 Z863 50),(R Z1902 u69 69),Z3231,Z4057⟩,⟨(R u70 Z1086 70),(R Z2217 u123 123),Z3498,(R u70 Z1086 70)⟩⟩,⟨⟨Z440,Z1416,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3786⟩,⟨(R u6 Z653 6),(R u32 (R Z1608 u28 28) 32),(R Z2855 u120 120),Z3981⟩,⟨Z919,(R u7 Z1973 7),Z3321,Z4085⟩,⟨(R u7 Z1129 7),Z2306,Z3568,(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1146 71),(R Z2325 u125 125),Z3575⟩,⟨Z460,(R Z1426 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3803⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3986⟩,⟨Z933,(R u71 Z1994 71),Z3331,Z4117⟩⟩,⟨⟨(R u6 Z256 6),(R u121 Z1249 121),(R u126 Z2363 126),Z3642⟩,⟨Z506,(R Z1478 u125 125),(R Z2723 u49 49),Z3862⟩,⟨(R u71 Z720 71),(R u97 Z1724 97),Z3095,Z4014⟩,⟨Z986,Z2117,Z3384,Z4159⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1319 u122 122),Z2399,Z3712⟩,⟨Z562,(R u126 Z1525 126),(R u56 (R u50 Z2765 50) 56),Z3903⟩,⟨(R (R Z789 u96 96) u112 112),(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),(R u126 Z3199 126),Z4038⟩,⟨(R (R Z1051 u69 69) u81 81),Z2170,Z3436,(R (R Z1051 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1371 u123 123),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3761⟩,⟨Z622,Z1572,Z2824,Z3949⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u6 Z1925 6),Z3257,Z4066⟩,⟨(R u70 Z1097 70),Z2253,Z3509,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1153 71),Z2329,Z3591⟩,⟨(R (R Z469 u66 66) u73 73),(R Z1449 u25 25),Z2630,Z3826⟩,⟨(R u70 Z679 70),(R u97 (R u65 Z1676 65) 97),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3994⟩,⟨(R (R Z950 u67 67) u81 81),(R u71 Z2002 71),Z3339,Z4123⟩⟩,⟨⟨(R u6 Z263 6),Z1286,(R Z2377 u112 112),Z3654⟩,⟨(R (R Z521 u67 67) u73 73),(R u32 Z1482 32),Z2736,Z3866⟩,⟨(R u71 Z727 71),(R u36 Z1752 36),(R (R Z3099 u122 122) u123 123),Z4018⟩,⟨Z1000,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3390,Z1000⟩⟩,⟨⟨(R u71 Z311 71),Z1339,Z2421,Z3718⟩,⟨Z574,(R u32 Z1535 32),(R (R Z2802 u114 114) u120 120),Z3911⟩,⟨(R u1 Z798 1),(R u97 Z1883 97),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4045⟩,⟨(R u6 Z1063 6),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3445,(R u6 Z1063 6)⟩⟩,⟨⟨Z424,Z1403,(R u121 Z2525 121),Z3775⟩,⟨(R (R Z632 u69 69) u73 73),Z1578,Z2845,Z3961⟩,⟨Z903,(R u70 Z1941 70),(R (R Z3263 u123 123) u125 125),Z4072⟩,⟨(R u70 Z1103 70),(R (R Z2271 u100 100) u112 112),Z3515,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1163,Z2334,Z3613⟩,⟨Z478,Z1460,(R Z2644 u123 123),Z3830⟩,⟨(R u7 Z691 7),(R u97 (R u65 Z1684 65) 97),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3998⟩,⟨Z963,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3353,Z4131⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1295 u28 28) u58 58),(R u48 Z2385 48),Z3661⟩,⟨Z527,(R u32 Z1492 32),(R Z2751 u125 125),Z3875⟩,⟨Z735,(R u97 Z1783 97),(R u61 (R u57 Z3116 57) 61),Z4026⟩,⟨Z1004,Z2156,Z3415,Z1004⟩⟩,⟨⟨Z315,(R (R Z1347 u28 28) u59 59),Z2427,Z3724⟩,⟨Z578,(R u32 Z1539 32),(R u56 Z2809 56),Z3927⟩,⟨(R u50 Z854 50),(R u97 Z1890 97),(R u61 Z3225 61),Z4052⟩,⟨(R u6 Z1074 6),Z2201,Z3488,(R u6 Z1074 6)⟩⟩,⟨⟨Z433,Z1410,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3782⟩,⟨(R u6 Z648 6),(R Z1585 u96 96),Z2850,Z3977⟩,⟨Z911,Z1952,Z3318,Z4080⟩,⟨(R u7 Z1118 7),Z2276,Z3563,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨Z162,Z1190,(R Z2354 u62 62),Z3617⟩,⟨Z490,Z1468,(R (R (R Z2694 u100 100) u114 114) u120 120),Z3858⟩,⟨(R u7 Z704 7),(R u36 Z1704 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4006⟩,⟨(R (R Z977 u28 28) u52 52),(R u121 (R u97 Z2098 97) 121),Z3376,Z4139⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1309,(R u48 Z2389 48),Z3672⟩,⟨(R (R Z552 u28 28) u44 44),Z1513,(R u56 Z2756 56),Z3884⟩,⟨(R u32 Z751 32),(R (R Z1797 u67 67) u100 100),(R u61 (R u57 Z3123 57) 61),Z4032⟩,⟨Z1032,(R Z2166 u122 122),Z3427,Z1032⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1360,(R Z2432 u112 112),Z3756⟩,⟨(R Z602 u5 5),(R u32 Z1544 32),(R u56 Z2813 56),Z3940⟩,⟨Z866,Z1905,(R (R Z3236 u59 59) u64 64),Z4058⟩,⟨(R u70 Z1089 70),(R Z2219 u123 123),Z3500,(R u70 Z1089 70)⟩⟩,⟨⟨Z442,Z1417,Z2594,Z3787⟩,⟨(R u70 Z664 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2856 u120 120),Z3982⟩,⟨Z921,(R u7 Z1976 7),Z3322,Z4087⟩,⟨(R u7 Z1130 7),Z2309,Z3569,(R u7 Z1130 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u71 Z1148 71),(R Z2326 u125 125),Z3577⟩,⟨Z463,(R Z1427 u96 96),Z2621,Z3820⟩,⟨(R u70 Z674 70),(R u97 (R u65 Z1670 65) 97),(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3987⟩,⟨Z942,(R u71 Z1997 71),Z3333,Z4118⟩⟩,⟨⟨(R u6 Z257 6),(R u121 Z1255 121),(R u126 Z2365 126),Z3651⟩,⟨Z507,(R Z1479 u125 125),Z2729,Z3863⟩,⟨(R u71 Z721 71),(R (R (R Z1745 u66 66) u100 100) u114 114),Z3096,Z4015⟩,⟨Z987,Z2135,Z3385,Z4161⟩⟩,⟨⟨(R u71 Z301 71),(R Z1320 u122 122),Z2401,Z3713⟩,⟨Z563,(R u126 Z1526 126),(R u56 (R u50 Z2766 50) 56),Z3905⟩,⟨(R (R Z790 u96 96) u112 112),(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),(R u126 Z3200 126),Z4039⟩,⟨(R (R Z1053 u69 69) u81 81),Z2188,Z3437,(R (R Z1053 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1372 u123 123),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3762⟩,⟨(R (R Z627 u69 69) u73 73),Z1573,Z2832,Z3951⟩,⟨Z898,(R Z1926 u40 40),(R (R Z3258 u123 123) u125 125),Z4067⟩,⟨(R u70 Z1099 70),Z2259,Z3510,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1155 71),(R u48 Z2330 48),Z3599⟩,⟨(R (R Z472 u66 66) u73 73),Z1455,Z2639,Z3827⟩,⟨Z682,(R u97 (R u65 Z1679 65) 97),(R u121 Z2942 121),Z3995⟩,⟨Z951,(R u71 Z2003 71),Z3341,Z4126⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1291 u25 25) u28 28) u58 58),Z2382,Z3656⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1483 32),(R Z2747 u125 125),Z3867⟩,⟨(R u71 Z729 71),(R u36 Z1754 36),(R (R Z3100 u122 122) u123 123),Z4021⟩,⟨Z1001,(R (R Z2143 u44 44) u58 58),Z3403,Z1001⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1344 u25 25) u28 28) u59 59),Z2422,Z3719⟩,⟨Z575,(R u32 Z1536 32),Z2806,Z3917⟩,⟨(R (R Z814 u25 25) u49 49),(R u97 Z1884 97),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4047⟩,⟨(R u6 Z1069 6),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3446,(R u6 Z1069 6)⟩⟩,⟨⟨Z425,Z1404,(R u121 (R u97 Z2528 97) 121),Z3776⟩,⟨Z633,Z1579,Z2846,Z3967⟩,⟨Z905,(R u70 Z1949 70),(R u126 Z3291 126),Z4074⟩,⟨Z1105,(R Z2272 u112 112),Z3517,Z1105⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 (R u32 Z1172 32) 56),Z2336,Z3614⟩,⟨Z480,Z1462,(R Z2645 u123 123),Z3831⟩,⟨(R u7 Z694 7),(R u97 (R u65 Z1685 65) 97),Z3052,Z4003⟩,⟨(R (R Z973 u28 28) u52 52),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3372,Z4134⟩⟩,⟨⟨(R u70 Z277 70),Z1298,(R u48 Z2386 48),Z3663⟩,⟨Z528,(R u32 Z1493 32),(R Z2752 u125 125),Z3880⟩,⟨Z739,(R u97 Z1784 97),(R u61 (R u57 Z3117 57) 61),Z4027⟩,⟨(R Z1025 u5 5),Z2158,Z3422,(R Z1025 u5 5)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1353,(R Z2429 u112 112),Z3743⟩,⟨Z579,(R u32 Z1540 32),(R u56 Z2810 56),Z3929⟩,⟨(R u50 Z858 50),Z1892,(R u61 Z3226 61),Z4053⟩,⟨(R u6 Z1076 6),Z2203,Z3489,(R u6 Z1076 6)⟩⟩,⟨⟨Z434,Z1411,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3783⟩,⟨(R u6 Z650 6),(R u32 Z1589 32),(R Z2853 u120 120),Z3979⟩,⟨Z913,Z1958,Z3319,Z4081⟩,⟨(R u7 Z1120 7),(R u61 Z2279 61),Z3564,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z1213 u96 96) u120 120),Z2360,Z3618⟩,⟨Z493,Z1471,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3859⟩,⟨(R u7 Z706 7),(R u50 (R u36 Z1705 36) 50),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4009⟩,⟨Z979,(R u121 Z2102 121),Z3378,Z4153⟩⟩,⟨⟨(R u7 Z285 7),Z1312,(R u48 Z2390 48),Z3707⟩,⟨(R (R Z553 u28 28) u44 44),(R u126 Z1514 126),(R u56 Z2757 56),Z3885⟩,⟨(R u48 Z752 48),(R u36 Z1803 36),(R u61 (R u57 Z3124 57) 61),Z4033⟩,⟨Z1034,(R Z2167 u122 122),Z3432,Z1034⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1362,(R Z2433 u112 112),Z3758⟩,⟨(R Z604 u5 5),Z1547,(R u56 Z2814 56),Z3943⟩,⟨Z882,(R u6 Z1912 6),Z3245,Z4060⟩,⟨(R u70 Z1091 70),(R Z2220 u123 123),Z3501,(R u70 Z1091 70)⟩⟩,⟨⟨Z443,Z1421,Z2613,Z3789⟩,⟨(R u70 Z667 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2857 u120 120),Z3983⟩,⟨Z923,(R u7 Z1977 7),Z3323,Z4089⟩,⟨(R u71 Z1139 71),Z2311,Z3570,(R u71 Z1139 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
