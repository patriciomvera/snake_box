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
private def s2107574 : Store4 := (node (node (node (node (node (lf 286725) (lf 3288703013) (lf 1712209) (lf 17249059064)) (node (lf 29139004497941) (lf 846777897163456660) (lf 122610379350171) (lf 3293511)) (node (lf 119857371906203) (lf 1564735) (lf 884804) (lf 15704342545)) (node (lf 3020234789) (lf 1035945575865450695) (lf 140203773485287) (lf 119860995244116))) (node (node (lf 109961364504713) (lf 8707709976289488486564) (lf 6174711828) (lf 3244301)) (node (lf 30238650343447) (lf 855785096552431766) (lf 6241820701) (lf 1187845)) (node (lf 10805813397) (lf 140200551866543) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 56628540203047) (lf 1486246156383649867) (lf 60480387940400) (lf 139653412798566))) (node (node (lf 112161730035856) (lf 16040452267) (lf 5839044630) (lf 3211543)) (node (lf 117659959230615) (lf 1531963) (lf 8523604055) (lf 11274616839)) (node (lf 10805829787) (lf 1630405) (lf 130307900137643) (lf 116560312827956)) (node (lf 26391030841352) (lf 7315497029) (lf 1153058409375531192) (lf 26391030841352))) (node (node (lf 270353) (lf 12550856883) (lf 136903762043033) (lf 3309863)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1144036915530088606) (lf 12080021521)) (node (lf 2214830105) (lf 117111747322053) (lf 15906726093) (lf 13423296570)) (node (lf 8560118005452542083208) (lf 5302214727) (lf 15839494332) (lf 8560118005452542083208)))) (node (node (node (lf 172037) (lf 7315234853) (lf 114912791199888) (lf 3219847)) (node (lf 83417800140907063963435012) (lf 4161200150) (lf 999920078253867210) (lf 3342667)) (node (lf 1946378261) (lf 8523341883) (lf 1892455) (lf 17046683665)) (node (lf 99517413531813) (lf 128106595147913) (lf 140203773485231) (lf 139652204838996))) (node (node (lf 630801) (lf 4228259887) (lf 121510330785941) (lf 3162383)) (node (lf 47830836371475) (lf 136901614297269) (lf 121510733455517) (lf 12214255621)) (node (lf 14832345237) (lf 860289795624386718) (lf 136904835915945) (lf 102265856147496)) (node (lf 127005338443943) (lf 14698537163) (lf 1859763) (lf 127005338443943))) (node (node (lf 385055) (lf 8781505959783715651750) (lf 122609976631447) (lf 3162395)) (node (lf 17593863946260) (lf 105016045559963) (lf 52232909938767) (lf 1638407)) (node (lf 10671579287) (lf 1663175) (lf 1071986469458690218) (lf 128654940913716)) (node (lf 128104447402149) (lf 15906480331) (lf 876635) (lf 128104447402149))) (node (node (lf 1319057) (lf 4026966052) (lf 136903761928345) (lf 3309867)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 6376103969) (lf 12482723857)) (node (lf 88521290514576) (lf 1468220762757849094) (lf 7449960551) (lf 126456320278586)) (node (lf 10994520702001000833058) (lf 7449862223) (lf 8523604031) (lf 10994520702001000833058)))) (node (node (node (lf 188423) (lf 12684992683) (lf 14698586323) (lf 3326211)) (node (lf 117110136316053) (lf 105015777091735) (lf 999919527894007962) (lf 3342703)) (node (lf 4093878293) (lf 8523341871) (lf 6912786470) (lf 100065759117336)) (node (lf 1368103) (lf 8560262142083443769540) (lf 1144045712696787118) (lf 136353804124246))) (node (node (lf 630829) (lf 7449468967) (lf 990910679573217428) (lf 3293455)) (node (lf 84023517438318590189256710) (lf 101716973658265) (lf 14832803997) (lf 14362001413)) (node (lf 2214846491) (lf 4228358177) (lf 136355080093864) (lf 119858042454056)) (node (lf 126455515512999) (lf 1053962173398221003) (lf 141303956185305) (lf 126455515512999))) (node (node (lf 1433745) (lf 3288703017) (lf 972895731106496662) (lf 3178789)) (node (lf 101715094462613) (lf 105015911276699) (lf 140202699612375) (lf 15435874311)) (node (lf 14966579351) (lf 1859787) (lf 1941613) (lf 13423263798)) (node (lf 101716168319113) (lf 14832738501) (lf 17248919773) (lf 101716168319113))) (node (node (lf 1812111379) (lf 103915996995733) (lf 1117012018962432152) (lf 3178821)) (node (lf 32437539397651) (lf 103916399665325) (lf 6308986912) (lf 14227767313)) (node (lf 2885984291) (lf 15503794375) (lf 8523735143) (lf 14228717652)) (node (lf 129204361732267) (lf 16040730831) (lf 141304358756543) (lf 129204361732267)))) (node (node (node (lf 9739988966106397196292) (lf 15906250925) (lf 1794259) (lf 3227913)) (node (lf 116560313417877) (lf 105015642742935) (lf 6241869853) (lf 3195259)) (node (lf 10805813403) (lf 96114251522628260181950494) (lf 128108608413863) (lf 117657945423896)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 7449747505) (lf 136354072559706))) (node (node (lf 1679505) (lf 12819243183) (lf 1761367) (lf 3227925)) (node (lf 118209782161559) (lf 833265998702641304) (lf 6376087631) (lf 16643981317)) (node (lf 4228112407) (lf 4161241120) (lf 495455339819909162) (lf 139649252048936)) (node (lf 22542605918217) (lf 5436448837) (lf 140754200363224) (lf 22542605918217))) (node (node (lf 1695919) (lf 97318457409680) (lf 136903762043093) (lf 3326245)) (node (lf 119309428007063) (lf 855787295844221082) (lf 140202699579599) (lf 10200743953)) (node (lf 2214846493) (lf 1459212463857246212) (lf 7315742797) (lf 126456051843126)) (node (lf 128104984289417) (lf 1695823) (lf 17181802716) (lf 128104984289417))) (node (node (lf 29138736029715) (lf 846777897163571364) (lf 6376087579) (lf 3342661)) (node (lf 102815008792731) (lf 12685107357) (lf 15772475619) (lf 14630469649)) (node (lf 2751766563) (lf 14430101703) (lf 8523735087) (lf 15705112682)) (node (lf 128654538801323) (lf 14966972615) (lf 140754602934462) (lf 128654538801323))))) (node (node (node (node (lf 286739) (lf 4094042157) (lf 663631) (lf 3162371)) (node (lf 46731190542357) (lf 1499191) (lf 121510733439131) (lf 3342663)) (node (lf 119859250954395) (lf 4228341815) (lf 884772) (lf 15704662122)) (node (lf 3557105701) (lf 128107132035271) (lf 131407411994831) (lf 126458065109076))) (node (node (lf 109962438246537) (lf 1433647) (lf 5704810516) (lf 3260685)) (node (lf 47830836387863) (lf 855784546461073558) (lf 12839352759550854397980) (lf 10200743941)) (node (lf 12684894365) (lf 140200551866527) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 88858040197222780681601030) (lf 14698520779) (lf 7382630448) (lf 136355146301546))) (node (node (lf 253969) (lf 12819226791) (lf 119311441748119) (lf 3227927)) (node (lf 117659959279767) (lf 4228341803) (lf 6376054815) (lf 12080021511)) (node (lf 10805829783) (lf 1663173) (lf 131407411962027) (lf 117659824472116)) (node (lf 26391030824968) (lf 7315628109) (lf 1040491) (lf 26391030824968))) (node (node (lf 401425) (lf 102266796671155) (lf 136903762026697) (lf 3162411)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 1144036915530023070) (lf 12080783412)) (node (lf 270365) (lf 116561924391109) (lf 15906726061) (lf 116560715481146)) (node (lf 8560118009301034123400) (lf 6375989323) (lf 2089087) (lf 8560118009301034123400)))) (node (node (node (lf 303109) (lf 7315365933) (lf 114912791167120) (lf 3227907)) (node (lf 83418980732527781374738436) (lf 3691298838) (lf 999920078253867162) (lf 3277149)) (node (lf 2214830101) (lf 4228309039) (lf 61029808136231) (lf 17046839422)) (node (lf 11544101029) (lf 128107668906181) (lf 140203773452495) (lf 119861129461846))) (node (node (lf 368645) (lf 7449485359) (lf 121510599237781) (lf 3211535)) (node (lf 47832446984211) (lf 101717107875993) (lf 14832853197) (lf 12482723845)) (node (lf 14832607389) (lf 1144019321196232862) (lf 128108608430249) (lf 13423149096)) (node (lf 127005875314855) (lf 15772278987) (lf 1728691) (lf 127005875314855))) (node (node (lf 647199) (lf 1450033) (lf 122609976533143) (lf 3195163)) (node (lf 13745371906056) (lf 103916399648923) (lf 52232909938719) (lf 14227767303)) (node (lf 12819095707) (lf 1728711) (lf 1071986469458493610) (lf 136351522422836)) (node (lf 101716168335497) (lf 14027432133) (lf 876603) (lf 101716168335497))) (node (node (lf 1450129) (lf 4026966036) (lf 1117012018962530504) (lf 3277117)) (node (lf 1269787) (lf 4094074925) (lf 6376005665) (lf 12483436602)) (node (lf 88521290481808) (lf 1468229558850871302) (lf 8523735147) (lf 128655343566906)) (node (lf 10994736874783114616866) (lf 14027448523) (lf 69826371108926) (lf 10994736874783114616866)))) (node (node (node (lf 319495) (lf 15906218155) (lf 1745107) (lf 3350935)) (node (lf 117110136348821) (lf 105015642841255) (lf 1810525) (lf 3252619)) (node (lf 6241361941) (lf 8523341855) (lf 131407277777123) (lf 102264782405656)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 1144045712428351662) (lf 139652339056726))) (node (node (lf 9887797121271134814212) (lf 7449600047) (lf 972894631594852500) (lf 3326223)) (node (lf 84023517546408279781031942) (lf 136901614280873) (lf 995415378645057692) (lf 14630469637)) (node (lf 2214846487) (lf 4228259873) (lf 128108541313192) (lf 126455112319016)) (node (lf 126456052433063) (lf 1679437) (lf 141303956185273) (lf 126456052433063))) (node (node (lf 1695889) (lf 401453) (lf 999917878962077846) (lf 3195173)) (node (lf 119307280507029) (lf 105015911211163) (lf 122610245099679) (lf 15704342535)) (node (lf 14966841503) (lf 1017928978064261316) (lf 893035) (lf 116560447045686)) (node (lf 128105521160357) (lf 15906480325) (lf 17248919741) (lf 128105521160357))) (node (node (lf 1812127763) (lf 103916265447573) (lf 1117012018828214424) (lf 3195205)) (node (lf 10404224882845128286226) (lf 103916399665309) (lf 51683221176352) (lf 14228267092)) (node (lf 2886000675) (lf 118211393167559) (lf 7449927759) (lf 14362935382)) (node (lf 129205167038635) (lf 13893198023) (lf 140203773386943) (lf 129205167038635)))) (node (node (node (lf 9740061023700435124228) (lf 12684992677) (lf 1744981) (lf 3326217)) (node (lf 1237015) (lf 855785096552530086) (lf 51133398294605) (lf 3219847)) (node (lf 10537361557) (lf 105015911309487) (lf 131407143297191) (lf 119856968712216)) (node (lf 30239724199971) (lf 8560262142083443753096) (lf 7315529777) (lf 139652607492186))) (node (node (lf 1417373) (lf 16040468655) (lf 52232641372183) (lf 3277077)) (node (lf 118209782210711) (lf 1116994424628740264) (lf 8523604059) (lf 17046683653)) (node (lf 6375596055) (lf 34088887386144) (lf 131407546245323) (lf 100067638165556)) (node (lf 26940786647049) (lf 6241787981) (lf 140754200363192) (lf 26940786647049))) (node (node (lf 113261375897744) (lf 97318457376912) (lf 119311441764505) (lf 3162407)) (node (lf 101715094446217) (lf 855787295844155546) (lf 140202699579551) (lf 10201735192)) (node (lf 2214846489) (lf 13758963909) (lf 7315742765) (lf 128655075131446)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 17181802684) (lf 6789194545579406164104))) (node (node (lf 46730922074131) (lf 846777897163571348) (lf 423388948615217178) (lf 3162439)) (node (lf 120409073885339) (lf 12685058221) (lf 1892579) (lf 14630920282)) (node (lf 3020202019) (lf 15503843527) (lf 61030076833839) (lf 16644636792)) (node (lf 1417261) (lf 16040714439) (lf 1153061708313116862) (lf 1417261))))) (node (node (node (node (lf 1161947396767268868) (lf 7315267629) (lf 663629) (lf 3187075)) (node (lf 46732801155093) (lf 34638307581975) (lf 121510733373595) (lf 3162443)) (node (lf 119859250970779) (lf 4228341807) (lf 557092) (lf 16643981329)) (node (lf 3557138469) (lf 128107668906183) (lf 131407411994799) (lf 128657088397396))) (node (node (lf 237585) (lf 3288719403) (lf 50583239688212) (lf 3293453)) (node (lf 47832447000599) (lf 101717107974313) (lf 121510733455565) (lf 11274616837)) (node (lf 14832378013) (lf 140200551833775) (lf 1071983720075411622) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 15772262603) (lf 7248412720) (lf 139653681234026))) (node (node (lf 385041) (lf 16040452263) (lf 122610110881943) (lf 3277079)) (node (lf 1253401) (lf 279256166205571098) (lf 8523604047) (lf 12214255623)) (node (lf 12819112095) (lf 1728709) (lf 131407411765419) (lf 119858847760436)) (node (lf 101716168335525) (lf 14027432139) (lf 1040475) (lf 101716168335525))) (node (node (lf 663569) (lf 1482805) (lf 119311307448473) (lf 3195179)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1144036915261587614) (lf 12214255633)) (node (lf 270361) (lf 1630279) (lf 130307833036972) (lf 117660227125306)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 8523735135) (lf 8560118009301034107016)))) (node (node (node (lf 565253) (lf 11879686315) (lf 114912656949392) (lf 3260675)) (node (lf 99516339658901) (lf 101717107957927) (lf 999920078253801626) (lf 3318163)) (node (lf 4093911069) (lf 4228309023) (lf 7382818886) (lf 92369177608216)) (node (lf 12080971941) (lf 128106595131529) (lf 140203773452463) (lf 126458199326806))) (node (node (lf 368669) (lf 3154468903) (lf 121510330671253) (lf 3244303)) (node (lf 47832447049751) (lf 136901614297257) (lf 14832853149) (lf 1638405)) (node (lf 8117414157133615939732) (lf 1144019320927797406) (lf 136904835670185) (lf 116559507521576)) (node (lf 127005875364007) (lf 129207314800843) (lf 15168323762) (lf 127005875364007))) (node (node (lf 9961593105864873607174) (lf 3288719401) (lf 999917878962176198) (lf 3244315)) (node (lf 17593863946248) (lf 103916399583387) (lf 69825364418591) (lf 14362001415)) (node (lf 14966579355) (lf 1859783) (lf 1062978719843958954) (lf 139650057355316)) (node (lf 128105521160359) (lf 14832771277) (lf 745531) (lf 128105521160359))) (node (node (lf 1712273) (lf 3557064724) (lf 977398781112287384) (lf 3309887)) (node (lf 17044376608787) (lf 4094074909) (lf 6241787937) (lf 1638417)) (node (lf 88521156264080) (lf 13893181639) (lf 7449960527) (lf 136351925076026)) (node (lf 10994736881380318609451) (lf 14027448519) (lf 141304358887647) (lf 10994736881380318609451)))) (node (node (node (lf 581639) (lf 11879686309) (lf 14698602707) (lf 3178761)) (node (lf 98966516727957) (lf 105015642841239) (lf 6241869909) (lf 3162491)) (node (lf 6241624093) (lf 69823216672815) (lf 131407277777095) (lf 13423018008)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 7449976913) (lf 126458467762266))) (node (node (lf 1286289) (lf 11879702699) (lf 990909030104334484) (lf 3178773)) (node (lf 100615985504407) (lf 136901614280857) (lf 1826911) (lf 15435874309)) (node (lf 4228128799) (lf 4094042145) (lf 136355079848104) (lf 128654135607336)) (node (lf 1384489) (lf 5436448843) (lf 141303956054201) (lf 1384489))) (node (node (lf 1433759) (lf 401449) (lf 999917328870719638) (lf 3227941)) (node (lf 101715094462601) (lf 102816351084699) (lf 140202699612367) (lf 16643981319)) (node (lf 8191210140627843104918) (lf 1613893) (lf 7315742797) (lf 117659958689846)) (node (lf 128104447385737) (lf 15906611405) (lf 17248788669) (lf 128104447385737))) (node (node (lf 14295127719955) (lf 101716973625493) (lf 1794139) (lf 3227973)) (node (lf 10404368998033204142098) (lf 12685107381) (lf 6308888608) (lf 14362001425)) (node (lf 23092294615075) (lf 127007486189767) (lf 7449927727) (lf 14631370842)) (node (lf 129205167055019) (lf 14966972619) (lf 140754603065566) (lf 129205167055019)))) (node (node (node (lf 110512261243017) (lf 15906218149) (lf 51132995510293) (lf 3178765)) (node (lf 30238247673875) (lf 855785096552530070) (lf 51133398294557) (lf 3277179)) (node (lf 12684861595) (lf 105015911309471) (lf 1071984270166999238) (lf 126454038577176)) (node (lf 56628003266595) (lf 1663051) (lf 7382859856) (lf 128658296356966))) (node (node (lf 1679517) (lf 11745452199) (lf 6308945990) (lf 3326229)) (node (lf 100066162573463) (lf 1116994424628641944) (lf 6376087583) (lf 1187847)) (node (lf 6375858207) (lf 4161142816) (lf 131407546245291) (lf 102266661453876)) (node (lf 26391030841380) (lf 7315529805) (lf 140754200232120) (lf 26391030841380))) (node (node (lf 1187857) (lf 12282405043) (lf 136903762043081) (lf 3211559)) (node (lf 119307280490633) (lf 846779546229620890) (lf 1144036915530088654) (lf 11274616849)) (node (lf 2214846489) (lf 14295834821) (lf 893005) (lf 136351656640566)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 17181671612) (lf 8560118009301034123428))) (node (node (lf 46731190509587) (lf 828761849185206420) (lf 122610379350227) (lf 3211591)) (node (lf 120409073901723) (lf 12685058205) (lf 1925347) (lf 15435874321)) (node (lf 3557072931) (lf 15503909063) (lf 69826438291503) (lf 17047289982)) (node (lf 3288703019) (lf 16040845519) (lf 140203706269886) (lf 3288703019))))) (node (node (node (node (lf 73733) (lf 4094009381) (lf 114912858317001) (lf 3195139)) (node (lf 46732801187861) (lf 4161200166) (lf 122610245001371) (lf 3195211)) (node (lf 1286173) (lf 4228341791) (lf 7248314404) (lf 16644186232)) (node (lf 88253503491431971867082756) (lf 119310502125705) (lf 140203773485263) (lf 136353669906516))) (node (node (lf 368657) (lf 3288719399) (lf 119311307530389) (lf 3326221)) (node (lf 30238650327059) (lf 101717107974297) (lf 14832853205) (lf 12080021509)) (node (lf 12684861589) (lf 140200551833759) (lf 136904835915977) (lf 100066832859176)) (node (lf 100617059377319) (lf 129207314784459) (lf 1859795) (lf 139654620758136))) (node (node (lf 647185) (lf 16040583343) (lf 119311441649815) (lf 3326231)) (node (lf 18143619768341) (lf 105016045559979) (lf 8523603999) (lf 12482723847)) (node (lf 14966595743) (lf 1859781) (lf 1071986469458690250) (lf 126455917625396)) (node (lf 92919941079177) (lf 14832738507) (lf 1040443) (lf 92919941079177))) (node (node (lf 1187977) (lf 33538661720085) (lf 136903762026649) (lf 3244331)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 6376104017) (lf 12215001142)) (node (lf 725166411895472272) (lf 56630687948871) (lf 1957999) (lf 119859250413626)) (node (lf 1400875) (lf 7449731143) (lf 8523735103) (lf 1400875)))) (node (node (node (lf 73735) (lf 11611234469) (lf 14430150867) (lf 3318163)) (node (lf 117108525703317) (lf 105015777091751) (lf 990912328639266970) (lf 3285391)) (node (lf 6241394717) (lf 8523341879) (lf 7382818854) (lf 98966247473176)) (node (lf 12081004709) (lf 128107668971721) (lf 1076488969238724782) (lf 128657222615126))) (node (node (lf 630813) (lf 4228243495) (lf 990910679573217476) (lf 3260687)) (node (lf 84022336846697872777953286) (lf 136901614297241) (lf 14832804045) (lf 14227767301)) (node (lf 1302559) (lf 4228358193) (lf 136355080093896) (lf 117659019165736)) (node (lf 100067236446375) (lf 15772377291) (lf 2039929) (lf 100067236446375))) (node (node (lf 1302673) (lf 401455) (lf 999917878962176150) (lf 3277083)) (node (lf 17593863929864) (lf 105015911276715) (lf 122610245099727) (lf 14630469639)) (node (lf 12819095703) (lf 1728715) (lf 1071985919098699946) (lf 102266795671606)) (node (lf 128104447402121) (lf 15906513101) (lf 1702429935492874298) (lf 128104447402121))) (node (node (lf 1543675923) (lf 32988905898004) (lf 1117012018962530456) (lf 3350935)) (node (lf 32437673631771) (lf 11658617006051033448476) (lf 6308986960) (lf 1638545)) (node (lf 2617548835) (lf 14430052551) (lf 7449960495) (lf 139650460008506)) (node (lf 102816082665643) (lf 14966989007) (lf 141304358887615) (lf 102816082665643)))) (node (node (node (lf 1122313) (lf 12685025453) (lf 1761491) (lf 3211529)) (node (lf 116558702772373) (lf 100617327796375) (lf 6241869901) (lf 3187075)) (node (lf 3394471143134332141588) (lf 69823216672799) (lf 131407277777063) (lf 116558433779736)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 7449976881) (lf 128657491050586))) (node (node (lf 1417361) (lf 11879702695) (lf 990910679573102740) (lf 3195157)) (node (lf 118208171548823) (lf 136901614182553) (lf 6376087639) (lf 15704342533)) (node (lf 6375612447) (lf 4161241136) (lf 1925227) (lf 136350717116456)) (node (lf 26940786663461) (lf 5167996997) (lf 136904835801273) (lf 26940786663461))) (node (node (lf 1695903) (lf 97318524526761) (lf 119311441764553) (lf 3309861)) (node (lf 119307280507017) (lf 855787295844221098) (lf 140202699612319) (lf 17046683655)) (node (lf 1318945) (lf 5704884293) (lf 7315742765) (lf 119858981978166)) (node (lf 128105521225897) (lf 8707854109071898132676) (lf 15906611389) (lf 128105521225897))) (node (node (lf 1220629) (lf 103915996881045) (lf 6376104027) (lf 3293509)) (node (lf 10404369013426501156891) (lf 12685107373) (lf 6174670880) (lf 14362484822)) (node (lf 1351717) (lf 127008023060679) (lf 8523735119) (lf 15436677222)) (node (lf 102266259734699) (lf 16040714443) (lf 140754603065534) (lf 102266259734699)))) (node (node (node (lf 92369178460297) (lf 15906349229) (lf 6174711876) (lf 3195149)) (node (lf 47830433718291) (lf 828762948696850582) (lf 6241820749) (lf 3309947)) (node (lf 14832345243) (lf 140200551866551) (lf 1071984270166999206) (lf 128653061865496)) (node (lf 56628540137507) (lf 1486237360290627659) (lf 7382859824) (lf 136354877866086))) (node (node (lf 1679533) (lf 12819226795) (lf 6308945942) (lf 3162391)) (node (lf 117658348617879) (lf 1116994424494424216) (lf 6376054863) (lf 10200743943)) (node (lf 3468267126628559306774) (lf 4026925088) (lf 130307900334251) (lf 13423247412)) (node (lf 22542538801160) (lf 6241755205) (lf 136904768684216) (lf 22542538801160))) (node (node (lf 139273) (lf 12550840499) (lf 119311441666201) (lf 3227943)) (node (lf 119309428007061) (lf 855786745484361882) (lf 1004422578034032798) (lf 11275477032)) (node (lf 270367) (lf 14295867589) (lf 892973) (lf 139650191573046)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 140753327849660) (lf 8560081976655523119240))) (node (node (lf 46732801122323) (lf 846776247694688404) (lf 122610379350219) (lf 3227975)) (node (lf 102265185861787) (lf 851282596235411612) (lf 7315431461) (lf 15436226662)) (node (lf 29140078370853) (lf 127008023109831) (lf 110621361574202983892762670) (lf 117661971955796)) (node (lf 3020251173) (lf 8781650092566125297862) (lf 17249067257) (lf 3020251173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c07f804f0081 0x1eae04884328f53 0x11423d6c1ab0a41 0xd0c2a347af8172) (w 0x18ac02647b1868e 0x181c34d862a8f67 0x6843dac005009a 0xea41a947b7833e)) (q (w 0x11323ddc36d0f73 0x16a43d647bd86ee 0x158c2b080408f5b 0x1f061b2843c8f7f) (w 0x17d23e1c5ff0bed 0x5dc28147c58bfe 0x18723e4c5510f8f 0xcc30187cb8d2e))) (q (q (w 0x15323e7c0050f9b 0x123e8c4fd075e 0x15a428747d38c06 0xcc304861e8fab) (w 0x17e23ecc62b0faf 0xbe43df47db8bfe 0x1f7e25580408fbb 0x1f3600281850f99)) (q (w 0x123f0c07f0841 0x13e42d647e38c0e 0x135c26a805a8fcb 0x1fa62e885f48fcf) (w 0xa1a3f5c0a5087d 0x29414447ed8332 0xc8c26d85fc8fdf 0x2b405587b68fe3)))) (q (q (q (w 0xd941aa83528fe7 0x154c29c47f5883e 0x1fe60f782da8fef 0x1fee2d582cb0915) (w 0x143a3fec3c90bb1 0x84c02047ff8332 0x91c02d48018792 0x16341fd805a9007)) (q (w 0x200e1fd8802900b 0x201e2078459089d 0x1023fec3c70ff9 0xaa414f480987a2) (w 0x115c228480b84ba 0xd9c21e480d881e 0x19fa264c4c9101f 0x2046316867f8d26))) (q (q (w 0x1432409c3770a41 0x20561b3843d07d2 0x205e005800904d9 0x1a4c32f48198d4e) (w 0x3400585048cbf 0x207626884549037 0xa7a40fc2b30b7d 0x147a410c25d054a)) (q (w 0x134c22a48238ace 0x209e25a844e904b 0x20a600680090845 0x10ba0dfc1bf0d49) (w 0xaa414e482b86be 0xbd416c482d84ba 0x20c61d7848e905f 0x207a325c69b0c95))))) (q (q (q (q (w 0x1a5c32448338a5a 0x20d61b0842e8c93 0x2c003852d037d 0x20de15485bc837f) (w 0x16a41cc3650a19 0x1c067483b8486 0xddc28e483d8012 0x21062c585f4907f)) (q (w 0xc7c16c484389b2 0x6ac28f484584c2 0x21262b8850e908f 0x17aa425c5710a19) (w 0xaa42df484d898a 0x214625a84f4909f 0x1c429c165019d 0x16a42a448558012))) (q (q (w 0xcf42cc84f490af 0x134309863290b3 0x66440586a88c27 0x6fc35286b50322) (w 0x1ab20dfc8330a4e 0x15442d046339066 0x216e23085be8b43 0x119c42ec8290d5d)) (q (w 0x218613686a690bf 0x1a8c0058009056a 0x16fa431c6b910aa 0x1ae442a86a310be) (w 0x18cc011486390c6 0x108c357809101ca 0x1a840068009037e 0x16c442a86a30136)))) (q (q (q (w 0x218435c88630b66 0x16ea0dfc00b0012 0xad42de4633856a 0x2442f886110c7) (w 0x215435181bf0016 0xd9429241bf8d72 0x218625b84f090bf 0x1f92432c1910a49)) (q (w 0xdd428e486784be 0x1f7e25687de90d3 0x124424484ad01fd 0x1e22436c41510d7) (w 0x78a437c79308b2 0x104424548718356 0x1a1634b868490e7 0x9aa43ac34f0b59))) (q (q (w 0x18143e94877810a 0x21e604284208fa7 0x1b7a43dc4690db6 0x170c385487d83be) (w 0x220630e803290ff 0x1472441c5cb0dd5 0x125420f48858a56 0x22263f986e6910f)) (q (w 0x140a445c5510a05 0xb8c134488d8aa6 0x22460c8850e911f 0x2843db48938ace) (w 0x1af4350805d013a 0x225e1718338912b 0x204135489982ca 0x57c186833c9137)))))) (q (q (q (q (q (w 0xc340568288913b 0x1340d18369113f 0x174315865d0cfa 0x1082450c2270d7a) (w 0xd6403e826b022a 0x187c33980050066 0xf6c45086090c0e 0x14342ce859f0772)) (q (w 0x1af4350805d0a1e 0x1ec06548a1836a 0x19dc002801b06b2 0x183c44a86030c2e) (w 0x1b6c37386050c12 0xa9432886530cae 0x228437181870562 0xee41ed820103b6))) (q (q (w 0x16742cf819102de 0x174280850f0a1a 0x1af4350806b00ce 0x154c2b481b502ee) (w 0x80419f40cb8e06 0x1f2c32d4603840e 0x14ac377460f8066 0x1ac03381e50cef)) (q (w 0x124c25a84f08f97 0x167c2b385e10bfa 0xc04170832f0662 0x1f663ec804c912b) (w 0x15b41dc88a182c6 0x228e2cf85a5067e 0x159c2cc88510bf9 0x182630487e290a3)))) (q (q (q (w 0x21442ce84030f69 0x1c2c44a88a30666 0x5f40c2830f0616 0xc043e582b10dc6) (w 0x1af4350805d050e 0x29436d80ab015a 0x1bdc0bb84ff0516 0x19de33b81de8f97)) (q (w 0x1ac03387cb0322 0x3223e5c6ff02ee 0xcfa3f1c08102c2 0xddc1ca485182ca) (w 0x225603680670a56 0x1432e869b0c0d 0x1f2c44a86ee8c0f 0x9aa3e5c3550dfe))) (q (q (w 0x6ac33b489585da 0xdc2b287cb0dce 0x1c0c03580670072 0x32e06586ff02ee) (w 0x1c0c33bc5530a01 0x29414540cb8196 0x228e17082788f97 0x220a452c25f1105)) (q (w 0x22a613c88a785ea 0x2294455c8a704fd 0x1bbc2318469012e 0x1b8c0bb8703006a) (w 0x22b606586df0306 0x22be01a80970501 0x59419f81bb019d 0x15641ab85009163))))) (q (q (q (q (w 0x22c617088b08ab3 0x22ce38188a504f1 0x22d637383030671 0x1dc0b2827d04ba) (w 0xb8417a88b10dd6 0x60c37181771166 0x1bba459c0cb0dbe 0x22cc36d88b788be)) (q (w 0x22e62a885e09167 0x1bba45dc8a504fd 0xaf245ec6f708ae 0x2ca45fc27f04ba) (w 0x6ec30280cd0c7e 0xce419f861d060e 0x1bac0b282830066 0xbd415e807b0106))) (q (q (w 0x17445f82e11162 0x1b6c37186bd0d42 0x22cc45e86f30ab2 0x5dc0c181810dee) (w 0x1c0c45680cb0dbe 0x22dc45e8035012e 0x37c45541bb8dee 0x5dc23788a51152)) (q (w 0x229c37146058872 0x181438148a58306 0x32c36f81830dc6 0xa220ddc8ad0376) (w 0x229e05286058606 0x1782454c1650191 0x10ac01c80370aca 0x5dc38188bb0376)))) (q (q (q (w 0x32c36f81830dc6 0x1c0c06586df114a 0x6ee17a827e8197 0x140a452c5530e05) (w 0x1c2a452c8a50196 0xacc2dd48ab8982 0x22c617085e0915b 0x1222459c4690ddd)) (q (w 0x124c27748b7894e 0x22fe25b84ee9177 0x1522460c2550b3d 0x262461c54b06a2) (w 0xa4406148c5806a 0x19c02780e301d2 0x13c05f48c780d2 0x13c01a81009193))) (q (q (w 0x21413d86e29197 0xb8c37548cd80ee 0xd423e84b2919f 0x10fc37b447d8072) (w 0x26407448d18136 0x235604d843e91a7 0x13c2468c4b511a1 0x60c13648d782ca)) (q (w 0x236e03b842091b3 0x1b6a46ec6db01c6 0xd941c948df8fd6 0x238e12a81c091c3) (w 0x2372472c1830a09 0x124c034806711ae 0x234637988d1096a 0x1b6a46ec4fd1149))))))) (q (q (q (q (q (q (w 0x239e377846911ae 0x11f446888dd0b59 0x9743f586e691a3 0x1b6c236887b0dc6) (w 0x23a645986f30dee 0x10f2475c19f0a1d 0x16a425a84930fea 0x1bcc37b847d11a2)) (q (w 0x13c02984df08fe 0x1fd605c80e688fb 0x1b7a468c4f90a8d 0x9b2476c52d0ffe) (w 0x11742df48ef810a 0x149c22e839891e3 0x23ce036806706ee 0x23d627c837706a5))) (q (q (w 0xc5c1b488110099 0x17ac287850d045e 0x100c47a86ff0ae2 0x17420f84ef06aa) (w 0x170c38184390d7a 0x154428043178dde 0x1bcc25a83169023 0x9840fb43178e16)) (q (w 0xdc27e854f0b5a 0x1442c988f580a2 0x171c37548f780a6 0x23dc27c85ad04c2) (w 0x1b9c2e187030e16 0x105423f8493062e 0x11f401c80350966 0x118443143178e16)))) (q (q (q (w 0xc5c26884b291ef 0xc5e01c803508fa 0x140a23ec3550725 0xd5421948f98306) (w 0xaec04882bc91f7 0x23fe2b385f691fb 0x23fc2cf49018602 0x1dc47d49038602)) (q (w 0x241627e85ac91f7 0xe4a483c5510bb5 0x1b4033836f06ba 0x1bbc22b83170dde) (w 0x15a42864909862e 0x243621683929217 0x39a487c18304d1 0x97c16c4911855e))) (q (q (w 0x13c25384de9227 0xc5e484831700a6 0x38a484c8d50539 0x13f42c7490d921a) (w 0x2456029805109f6 0xebc3e882d50921 0x26c14449178b56 0x246e1b886ee9233)) (q (w 0x121433b835506a6 0x1c0c2c781f905b6 0x14c0288037122e 0x24762d585a9062e) (w 0xd4c0ef835d0a5d 0x14340cc83650dbe 0x19c01b818f0a1e 0x16040d986ff00d6))))) (q (q (q (q (w 0x40416d81f90a8a 0xd42e8891d0966 0x1440278039006e 0xc5c2fe85670baa) (w 0x98437385ab0b52 0x24542d6454584be 0x151416c88cb0906 0x15162ea83170bfa)) (q (w 0x151248ac3550a01 0xe4c37745458bfe 0x247e20787bc923b 0x1b6c490c4b711ad) (w 0x10a420788c70dee 0x243437748c78926 0x10f436d809b06ca 0x243625b88d7087e))) (q (q (w 0x124c036806900ce 0x24960bb85049247 0x1bdc493c919089d 0xc0418b88c71246) (w 0x15142fc48c78dce 0x24a60b284f69247 0x1b6c24989211179 0x248623286ee917b)) (q (w 0xd401c84b3117a 0x26c07048bd8df6 0x18b4026492b80ee 0xa243f982868c5b) (w 0x24be17085da925b 0x1bba498c40f0899 0x98c2d649338a4e 0x231c14a8904926b)))) (q (q (q (w 0x159c2b485fd0e06 0x11341b2844f0a1a 0x1bec2e2870b081e 0x1bfa14ac317117a) (w 0x113414a88c786fa 0xa5618b88bd081e 0x124c14a890d0ded 0x1bec036806900ce)) (q (w 0xd401c84b3117a 0x14342b48702852b 0x97437f85ad09fa 0x21437786e306ee) (w 0x26c1b281650192 0x105402786db017a 0x15162a286ea917b 0xa2418083030bf2))) (q (q (w 0x26c45e80b90dce 0x129c379844d089e 0x22f618b8295082a 0x11341b2884b118d) (w 0x1c2c18b8295082a 0x16042fa48bd917a 0xdf405e8454918f 0x9841d7886c921b)) (q (w 0x98407f49378b5a 0xcf249cc04f006a 0x13c49b493b8b32 0x9844414937882a) (w 0x237449b87030b5a 0xc5c14a8415117a 0x24de1b786ee9107 0x24f6027803501fd)))))) (q (q (q (q (q (w 0x21b449fc3af1149 0xc5c491486d809e 0x248c187870a9247 0x22f443682890602) (w 0x115404d88830dce 0x24dc18b8295082a 0x220e1a885ac90db 0x16b2436c86d0ded)) (q (w 0x7dc2a44297852e 0x25061d78546917b 0xcf248fc457123d 0xd24248494384aa) (w 0x11324a3c939128b 0x16b24a4c415069a 0x17fc43f494b8832 0x9842d6487f8b72))) (q (q (w 0x229443f8702929b 0x22ac474487f9266 0xb442e889230b72 0xebc248893d122e) (w 0x10e418b84930b5a 0x24cc43f84f910da 0xa5420c8295094e 0x22ae13082a290ff)) (q (w 0x159c2b885f50e15 0x19c1b2891c91d3 0x9542d2491d80da 0x239a4a7c5511247) (w 0x1c2c43684c10926 0x25460b2833891cf 0x23324a9c55f0a05 0x254437382e104ba)))) (q (q (q (w 0x1b6c37185b711da 0x1bbc234887b072a 0x107c210836506aa 0x1bcc03680670a1a) (w 0x1bfc4748493094e 0xc5c2fc830110fe 0x21ee14a88e70bfe 0x2474466c355083d)) (q (w 0x3fa473c4c1087a 0x106424885ad05a2 0x1432476c343068e 0x17e447488ed123a) (w 0xd4473870b0bfe 0xc5c24986f3009e 0x21ec4368295094e 0x10f243dc87f0dfe))) (q (q (w 0xa8a43fc355123a 0x12444a380ff063e 0x1fcc20c83490dce 0x144422081910136) (w 0x24743778393102a 0xd4350841f06aa 0x1b4033805d009e 0x26c22048e98d7a)) (q (w 0x239c474870a91db 0x222428748e78de6 0x38429885710556 0x1a84260843f0136) (w 0x1af4034806700ba 0x222603b83670a12 0xc0418185450bf5 0x1edc28782870ace))))) (q (q (q (q (w 0x13c4155815f0dce 0x26c21d806f01c2 0x19c02e86a10926 0xd9c18b86bd00d2) (w 0x16922a2c07710da 0x58c019855f04a6 0x23a602e86a109d6 0xcec4a3c3010bf9)) (q (w 0x44419f433b840e 0x1664281833b0066 0x187c47484f70b2a 0x15d4026862b0d36) (w 0x1af402e86a10ace 0x18ae27e894a8677 0x1edc37388e984ba 0x1a84043807d0dc6))) (q (q (w 0xcf24a5c6bd00ba 0x1a5c314804d045e 0x157c2cd80330c3a 0x1a840ed81770a06) (w 0x1af4035806700ba 0x1fc3db49558322 0xaac15886e70dc6 0x255e35e805d0d42)) (q (w 0x93c2d184eb12a9 0x187434b8629009a 0x5dc281855f0066 0x6444a5895703b6) (w 0x10fc261833b0a1e 0x1a8429888a50a8a 0x142435e806b00ba 0x1084444870b06ce)))) (q (q (q (w 0x19c0368355072a 0x11ac1b2841f06ae 0x1bcc18b88e708de 0x21ec14a84a70872) (w 0x191219dc49310da 0x134057862f0d1e 0x1fcc03784c30a8b 0x1444220843d0462)) (q (w 0xcec210850d102a 0x124c473846f018a 0xc5c35e805d0d42 0x129c379843910f6) (w 0x250219dc86d052a 0x13e42c085f50ba2 0x187614a8317114a 0x5fc322c2eb04d1))) (q (q (w 0x187c31b80330112 0x14ac33e86df0d36 0xf6c085839506d6 0x13bc278836500de) (w 0x174350843d087e 0x1bfc35e806d00ce 0x23b20bfc6ef018a 0x18741c980e306ca)) (q (w 0x1dc0bf84c10e16 0xd541ab86ef0842 0x1a40338493083e 0xa5425386f300da) (w 0x250a0bfc6ff10da 0x130438585fd0602 0x110421e86df018e 0xd9428a852b0842)))))))) (q (q (q (q (q (q (q (w 0x11bc37783930736 0x107c0bf83550db6 0x10e403680670926 0x1bfc43684a70de6) (w 0xcec18b887b052a 0x1e64231877482ff 0xcee2e48778852b 0x1da230ec6970c51)) (q (w 0x474247461f8b96 0x122c1a7848c8c53 0x21b62e5878e8f33 0x222620784590861) (w 0x3fa473c32500b5 0xd2422a48ed823a 0x25060a5814f0922 0x22aa4a1c3210bed))) (q (q (w 0x172c3b048ab863e 0x1d242e5873c9297 0x255e2e6879692ab 0xa1a4acc5c90ead) (w 0x49c04b495b8606 0x257e13e827912bb 0xbfa4b0c1530655 0x10f24b1c03d007e)) (q (w 0x12fc27a896587b6 0x74c0e8839a92cf 0x12c4257804083a3 0x25ae18e880292d3) (w 0x25b60a78153100d 0x87c08e87fd0081 0x1774439896f8912 0x15924b8c411094e)))) (q (q (q (w 0xa6a4b9c03d0076 0x1a5c33d49758356 0x25de2a885488cf7 0xd4a4bcc4c1087d) (w 0x17143c0497b8756 0x50408c816692fb 0x25fe20a85ac82cf 0x2606125819103b5)) (q (w 0x1e124c1c4d10bf9 0xdbc22649858b92 0x262629685be930f 0xb5a4c5c415089d) (w 0xdbc228498d84be 0x264623485be931f 0x39a4c9c0a50e2d 0x3824cac01d08d2))) (q (q (w 0x11a42e04997803a 0x154c3c245c18a5a 0x266e29685ba9333 0xb5a339c69b0ce5) (w 0x1a4c33a499d83ea 0x215e42b82d68ceb 0x18924cfc2850191 0x1692312c0330d1a)) (q (w 0x8c414348b99172 0x100427a49a18466 0x269610981f89347 0xb5a30ec61d0099) (w 0x1efc2ed49a783e6 0x26ae2e187849353 0xb624d6c14d05b1 0x7407449af823e))))) (q (q (q (q (w 0x26ce20a844c9363 0x25d24dac4f90a49 0x83412c49b784c2 0x26ee0c481f89373) (w 0x5a20b3c06902cd 0x1ac12c416980d2 0x5b6034816c84b3 0x96a0b5c06902d5)) (q (w 0x1b4204425b80d6 0x1036036840c8813 0x26e2205c06d0815 0x2404449b980d6) (w 0x6e003801a8113 0xd6200cc0070031 0x541b54359801a 0xda600a836886d7))) (q (q (w 0x6920d1c0130345 0x4405741a58026 0x2ce00880b2815f 0x22a0c3c00b030d) (w 0x44058408b8012 0x20be12f882e8163 0x17024cac2b71329 0x4c3db45c1856e)) (q (w 0x1fce00887f28f6f 0x12305c60b0009 0x1844002460d8c1a 0x18463118032800b) (w 0xca310c6210065 0x18bc02640338c4e 0x136318804c8c47 0x173a313c69f0b9d)))) (q (q (q (w 0x1a642e7462f8d2a 0x173e34e85ce8c63 0x196a31fc6970c7d 0x1a5c331465b8d2e) (w 0x18be34b862e8cc7 0x194a31bc69b0c6d 0x1a6c33246538d36 0x1a1e34d86868ccb)) (q (w 0x1862318c69b0c61 0x1a4c31c46198d26 0x190e34986428c73 0x182a32ac6930ca9) (w 0x1a3c306460b8d26 0x184634786108c1b 0x1a02311c68f0c45 0x1a3402646818d1a))) (q (q (w 0x18f6337863c809b 0x191a30dc66f0c35 0x19bc32c46478cde 0x1633780048cb3) (w 0x6a019c66f0065 0x3c00c401b801e 0x6e02f801a8033 0x26e200cc05f0031)) (q (w 0x105c4864235846a 0x1a360c085028cdf 0x153a347c3030fd9 0xd4a349c5470426) (w 0xc0c19b4695875e 0x1a6629385be8d2f 0x86c0c5469b88c6 0x14d234ec27d04f6)))))) (q (q (q (q (q (w 0x1a7e28f8525070a 0x24362198129085d 0x26e638d80a50ead 0xa02011c0670045) (w 0x13ec28e49bd8316 0x27060a880c2937f 0x24124e1c151017d 0x15c26e49c58826)) (q (w 0x15427244dd89c2 0x271e1fe859309c3 0x5442c9851508a1 0x13741fe84e300aa) (w 0x272e0a680fe9393 0xd4a205c3ef0815 0x7da4e6c3f907ea 0xfd44e7c54f0d26))) (q (q (w 0x53408049d180b2 0x101420187d893a7 0x275e1a6845093ab 0xfbe1f783f90731) (w 0x276626c84db00b5 0x10cc4edc34108a1 0x277e0f8854a93bb 0x27863c984b70f35)) (q (w 0x278425d84c10f15 0x171c2e287668977 0x278e171890e93c3 0x1d0a4f2c6870741) (w 0x107a4f3c745096e 0x27ae24f89e986ae 0x1e6a4f6c5510bb1 0x27c62e389ef8b9a)))) (q (q (q (w 0x16a4f9c2af0b75 0x18427a46fb8df6 0x149c2dc49f580ca 0x27e631c862093ef) (w 0x119c4fdc2af0b79 0x22c306863a93fb 0x27fe12a83368c77 0x168a500c12b0965)) (q (w 0x9544284a0384aa 0x281e33d8670940b 0x9aa504c0b90539 0x64c3da4a0b85c6) (w 0x2e42274a0d832e 0x2846207845b141f 0x23ee28288fb04d9 0x1b443ec4a138306))) (q (q (w 0x11642dc4a158dfa 0x128424f87d6942f 0x1041a186289433 0x1044253843507a6) (w 0x272c2474629843e 0x18a409380410ffa 0x176410f841112e2 0x122a314c4a70bba)) (q (w 0x25be2ee85d912de 0x16724b8c1830a0d 0x9aa50dc55d080a 0xce250ec2e9010e) (w 0x28861718a1f82be 0x167c2ce824d13a9 0x288e23489f6849b 0x1ecc50c87e10c15))))) (q (q (q (q (w 0xd5c2124a258c5a 0x18743d988811432 0x8ac11881bc884b 0x17c03181c2944f) (w 0x117c1bb84509453 0x1d7a516c0b91457 0x26c4134a2f8606 0x28c650c8878904f)) (q (w 0x2864210807b0c11 0x1f43044a338f66 0x108420f83571102 0x28d630e87b31432) (w 0x177251bc1650e1d 0x15c43a34a3985c2 0x28f62e3874c9477 0x10fa51fc3e70879))) (q (q (w 0x1bc21f407380e6 0x27e64fc808a9483 0x290e09e84bf0f65 0x291609c81350199) (w 0x11ca523c6e300b5 0x2926227845506de 0x252174c2e91135 0x6b4292489b8236)) (q (w 0x13d41dd84f09497 0x293e0a6848e949b 0x217a528c89b091d 0xc2444c485f8322) (w 0x295620284ee94a7 0x128452bc0870841 0x296e31c808a94b3 0x167a52eca4f0911)))) (q (q (q (w 0xfb42044a5f8abe 0x298617189fe87db 0x24423dec45d0f79 0x1a62488c0b908c2) (w 0x149c41f469988d2 0x299603289d494c7 0x299e20784110975 0x29a620884a70861)) (q (w 0x10ba058c06f0161 0x13c2535c40f08ae 0x1672536c1630226 0x13da1e0c4050782) (w 0x1ce209bc4ef026e 0x1882537c5c713c6 0x64c2874a718c32 0x29d60b2833c94e7))) (q (q (w 0x107a51eca6f1479 0x15744b8449b8936 0x442204a6f86ae 0x60c5144a77802a) (w 0x19403185a294f3 0x29f60c1888c94f7 0x7aa53fc21f05fd 0x10ba540c17103fe)) (q (w 0x16a44e74a8386aa 0x2a1600e8396939f 0xa2a543c07904d5 0x1eca544c289045e) (w 0x2f2545c3e5027a 0x162c2fe4a8d8292 0x1f5c5454a8f89b2 0xaa414d4a91802a))))))) (q (q (q (q (q (q (w 0x1f360be87cc9527 0x2fa54ac31f05ad 0xaa4405829b063a 0x2a24186861c9017) (w 0x2a0c2804a978512 0x8b40b981e89507 0xb6410882de82e7 0x2a6625a843c845b)) (q (w 0x21e254dc0fb091d 0xf4c0204a9d892a 0x17742ec82f705f2 0x176254fc629094e) (w 0xbe44b4804107a6 0x17243d24aa185ee 0xbec17e88089547 0x102404c5db0bb2))) (q (q (w 0x1ed2552c2fb05fa 0x24413d4aa786ce 0x140a555c2b51553 0x51c0b44aad830a) (w 0x2ac61ab87ce955f 0x1f840c2817d010e 0xa4e14985249567 0xe6a55ac5810bed)) (q (w 0x5a21f6c39707da 0x2ade07480e50286 0x6f234bc2550d2d 0x9540de4ab98332) (w 0x2af615b85bc9577 0x20442f04abf88c2 0x39405b81689583 0x53416d4ac381d2)))) (q (q (q (w 0x24bc1344ac582a6 0x2b261878286958f 0x1912565c1f50a91 0x10742804645830a) (w 0x93c4d0859e959b 0x168c19984f6959f 0x2b4e22f844e95a3 0x2b5608a81110841)) (q (w 0xce4087810b0841 0xeec20f410f95aa 0x43419b43bb8772 0x15dc4264ad7867a) (w 0x28861838a20909b 0xdaa56cc4b50bf9 0x1fcc21f4adb8cfe 0x2b7e308866a95bb))) (q (q (w 0x129c570c4110869 0x2b960d7852495c7 0x16fa573c4b70fd5 0x50c0614ae98a52) (w 0x225e181889695d7 0xb7a576c23d0a91 0xbac1354aef83ea 0xbb40b1833895e3)) (q (w 0x2bd60d4852295e7 0x9a40ba82eb03d9 0x2bde100833683db 0x69257cc2eb04d2) (w 0xc8416b4afb8c0e 0x2bfe2cd833e95fb 0xa6a580c06f0f9d 0x89c19b4b03854a))))) (q (q (q (q (w 0x183e30781a2960b 0x2c12583c16f04d1 0xc044a84b05845e 0x59404280c89613) (w 0x2c3612181b09617 0x962587c31f0bf9 0xff42a34b118472 0x10fa58ac4891627)) (q (w 0xc4c3ec4b17896e 0x93c5324b198622 0x124c4f685009637 0x6c41228aec963b) (w 0x2b1e2a88ac695db 0x17e258fc0bb0545 0x6040de4b218602 0x132c21f425184a2))) (q (q (w 0x12dc21e44cb8146 0x2c960a480be9647 0x9544608901066d 0x13e42c28aca9203) (w 0x2c9e05280c89597 0x1f3a594c17d04d9 0x140c3e7c18102f2 0x65c513850e9657)) (q (w 0x6f410287d6944f 0x10fa506ca0d0f66 0x2832596c44107ca 0x28363e78b2b144e) (w 0x13ba595c3570f99 0xc4c2f54b2f8982 0x13043f544cd899a 0x9fc159818a9663)))) (q (q (q (w 0x16042924b3384f6 0x47c0804b3589f2 0x2ce610781f6966f 0x38a59dc21704b1) (w 0x119404a4b3d88ca 0x2ace5598420967f 0x2d06095811f05b5 0x16ac24783170921)) (q (w 0x2d0e51c826a862f 0x33c51886170035 0x2d16042816515e2 0x28d25a3c05d0d42) (w 0x15d4142819f15f2 0x1a8428684410a22 0x205444f86bd00ba 0x2acc0f68aa69693))) (q (q (w 0x2c5c20f87e1050a 0x1ecc3328631092a 0x2d24496830b0606 0x1bfc40a88a50a6e) (w 0x1af402e86a10a56 0x159c3d841ed913e 0x32c0ef81910a1e 0x1404282855102ee)) (q (w 0xd941ca835500d6 0x1472065c06700da 0x1bfc45284f90b02 0x17f2065c3650196) (w 0x1b9c14383011532 0x147c42386f70322 0x229427c8581107e 0x6440c781de9693)))))) (q (q (q (q (q (w 0x32c5a486ff0a22 0x9940358067006e 0x1bdc0f686e68197 0x2d1c36d845f0556) (w 0xb8419f41ed836a 0x2d262a885970bc2 0x2d2e1aa8a6b0ddd 0x1f4c30d81790035)) (q (w 0xefc1ac86710cf2 0x33c21d809f11ae 0x59435e86a10192 0x1dc20984348877) (w 0x10ee1aa841b0876 0x104421e84b70df5 0x2d36028804f00a6 0x24fe244893f085d))) (q (q (w 0x1b8c5a7c25d1389 0xd6433887d31652 0x24fc25a88d7077e 0x27c20d86bd0d42) (w 0x1dc06480a50dce 0x10bc21a88a502ca 0x283400d493f86aa 0x19e433d861b06d6)) (q (w 0xefc24c83590ce2 0x12dc21e896711ae 0x28c04f893f0df6 0x10d403b80c9019e) (w 0x14402786a100a6 0x59420d86bd00ba 0x94c3ec493f86aa 0x5944588338941b)))) (q (q (q (w 0x14b43774b5182fe 0x2d562b4874896a7 0xe5a5abc1270129 0x12842784b598696) (w 0x127c5974b5b82c6 0x24c0804b5d880a 0x11540a780bc96bf 0x14725b0c5ab0bfa)) (q (w 0x2c2834b6386e2 0x54405e4507801a 0x2d9e1b8852096cb 0x17725b4c1a90a3d) (w 0x2aa25b5c7bf05fa 0x4ac0204b6d84be 0x11642174b6f87aa 0xad400f4b71881e))) (q (q (w 0x184c3484b738566 0xbc417980408d23 0x2dd612f827905e7 0x2dde14f8b0d0539) (w 0x16ea4c6c2f51319 0x2442184b79855a 0x2df626088d696f7 0x14c20885c50df5)) (q (w 0x2dfe2188051009e 0x12545c0c4890df5 0xd541a1841f068a 0x14c379843d123a) (w 0x226a5c1c051009e 0x178443987a905ea 0x171437d80370072 0x13c02985010aa2))))) (q (q (q (q (w 0x2dfc43f80c500a2 0x13c02984e51706 0x38a3d4c5e30872 0x21fe034806711aa) (w 0xaac42487f30dcd 0xd5428281830dbe 0x39c21e8367123a 0x244523843f0136)) (q (w 0x1ea436d8b8310fe 0x19c02e80510d42 0x14c02784e500d2 0x5fc26084390bc6) (w 0x19c3e083988f53 0x1f3a43fc4c100da 0x44c28085050aba 0xd74379841f0846))) (q (q (w 0x27c3e0839306aa 0x1b4033805d0d42 0x14ac36f84c10d7a 0x2394523491d8dfe) (w 0x14c21186f30122 0x2dfe03b8051009e 0x2dfc1aa87c10725 0x19c48e86db01c6)) (q (w 0x1b7c260806d00d2 0x21fc04d86ff0a56 0x1ea6260843f0f52 0x17823e0c0c301cd) (w 0x1544247854d059a 0x10bc1aa85010686 0x1bec37587030822 0x14c2e285c70b86)))) (q (q (q (w 0x1bba43fc051009e 0xa9c07347a98f52 0x1f0248ec06900ce 0x1f060348067009e) (w 0x2dfe25a84b71701 0xa725c0c19103bd 0xcda5c1c2a3039a 0x165c5c2c5e105c2)) (q (w 0x81419b4b878aa2 0x19c46e8392840b 0x1bbc1a6834700da 0x2e261a6845491bb) (w 0x13d25c5c49511ad 0x25fc37d4b8d95fe 0x2e3e37582610b8a 0x149428e81cd0a69))) (q (q (w 0x2e4e12a833e9723 0x33a481c903066d 0xebc2444b958036 0xf741f4859c972f) (w 0x16ac04b827e9733 0x16b412f893c9737 0x28fa49ec8dd0916 0x93c50643e987d2)) (q (w 0x1af402e86a1141b 0x2e7615785be947f 0x1a4033803511a5 0x9ac04886e291a7) (w 0x2544444b9f80ee 0xadc36d87ef0dee 0x118c419852d0b7e 0x21ec373830f006a))))))))) (q (q (q (q (q (q (q (q (w 0x22cc3e0487b8dde 0x1bdc26088df056e 0xdf428e47c18dce 0x159c2b886ff0a52) (w 0x22ce18788dd0bd6 0x14b422e881f0dc5 0x13dc4ea86ef05da 0x80c12787b31432)) (q (w 0x13142638339067a 0x17435081651166 0x1bcc373830f0d7a 0x7da459c7c110f6) (w 0x237e2a485e105ea 0x2e862a885530e06 0x118446988330ddd 0x1f0445986db056e))) (q (q (w 0x14ac41f47c190f6 0x23742b385710dfe 0x1bec25a898a90f7 0xa242e285eb0136) (w 0x14c377845f10f6 0x21ee36d8051009e 0x159c2b888850dfd 0x10f42f5846b06ca)) (q (w 0x21ec37b84c10f52 0x2b2243dc8dd0836 0x2374260843d10be 0x1bdc22d887e90bf) (w 0x15c437f817f10be 0x217e36d88dd0ace 0x299c37b845b089d 0x17ac04d84b50982)))) (q (q (q (w 0x21ec379885f0512 0x217e18785e30db6 0xce4170817f0bb9 0x1f04300885f02ca) (w 0x1f06373830f0bc6 0x5fc37b8415172d 0x12d426087030df6 0x14c2f585c30b8a)) (q (w 0xcda42fc051009e 0x178c30082551472 0x5fc3e086df061e 0x24cc28f487b8dce) (w 0x1f0446e8051035e 0x15c437f856710f6 0x21fe103850290f7 0xb842f085510b3d))) (q (q (w 0x5fc373830f066e 0x1f0436f825510f6 0x21ee2af88808f83 0x9e2459c26112fd) (w 0x62c13c48d382ee 0x14c2e38b8e9267 0x262e46e8051009e 0x1f0251cc25d1525)) (q (w 0x106437d498b9316 0x13c02985c514cf 0x98446e85ad00a2 0x217c18486eb0f82) (w 0x1f5c30b80188f83 0x1b7c12a82510382 0x1474292852b0322 0x2d6c5ae843d06ca))))) (q (q (q (q (w 0x1a8436d84650de6 0x1f042b388dd00ba 0x1ea637787a90982 0x454189887f13a9) (w 0x16642ca833f067a 0x1ea40b288d709ea 0x17435084c10af2 0x1bda3d4c7c10d7a)) (q (w 0x13da3d4c7a91316 0x1f0242fc3c3077a 0x1ea63d486ff0ae2 0x16b23e0c3410731) (w 0x104c218498b84ba 0x104c48a84349527 0x2e8e2ff85b8971f 0xe6a5d2c5530b3d))) (q (q (w 0x11f433b4ba786aa 0x14942c08703114a 0x1ea4385806d00ce 0x6441b8847d91ba) (w 0x181e30381a29753 0x15fa5d4cba90ddd 0x1af402e857f8d22 0x2eae0b785028d23)) (q (w 0x2d362078b4d0ded 0x6ba5d6c8a5085d 0x26d404a852b04ba 0xdc44e284350a3a) (w 0x14401a841306ba 0x1bbc0bf80c511ba 0x2ebe3d4870b0b02 0x2ebc209835d1759)))) (q (q (q (w 0xe6a5d6c6ef02fe 0x1f06452839b8f82 0x154c28088a5174d 0x1c0c53e86df0a56) (w 0x2e9e377806d00ce 0x23ba5b1c8dd16c5 0x2d8c29586df0306 0x16045d686f30dde)) (q (w 0x2e9e3d4870b174e 0x16ea3e5c7cb0dcd 0x1ea438582a90bfe 0x1b8c5d487cb0a4e) (w 0x1bbc47986f7174e 0x974154869c8f97 0x2d8c2c087c091e7 0x1ea4385806d00ce))) (q (q (w 0x145423e47c18dde 0x23d40d7447d8a2e 0xd0c33b83450e06 0x1f9247ac05106aa) (w 0x1440d7825d082e 0x14941c9846f114a 0x23d446e806d00ce 0x11f448d88dd0a4a)) (q (w 0x1b8c3e587c10a56 0x3143778bad174e 0xd2c1a48b7e88fb 0x13c02986f7087a) (w 0x2e523e0c36500a2 0x28c4519861702ba 0x1a8447c8503030a 0x21459486bd00ba)))))) (q (q (q (q (q (w 0x5fc49b87c082bb 0x14c40da8b468f83 0x1c0c2a38343072a 0x1b403385510aa6) (w 0x1bcc23e85af11ba 0x23d624a84208f97 0x1f043e588f9168d 0x2e823e5c6ef0de6)) (q (w 0x5fc46e8051006e 0x14401b88de9237 0x2c242fb48df91ba 0x2e2a49bc2e10ba6) (w 0xebc5b086fb096a 0x16b4152825f139e 0x237c49b8b9b115e 0xe4c298846f114a))) (q (q (w 0x14040bb8355072a 0x1b8c377891b0a06 0xd402987c10f96 0x1b40338051009e) (w 0x1c2c0bf80c511ba 0x1bcc23e85af0f52 0x19ec21c83688f83 0x61c1c9865108de)) (q (w 0xd542018201036e 0x16742cf8bab0dde 0x1b403385030a02 0xd9428785af018a) (w 0x1f2e23e86ff0a1a 0x2a442cd84a109ed 0x2e345828b51067e 0x157c2f082e102ca)))) (q (q (q (w 0x1a8413287cb0aa2 0x143c379817f00ba 0x1f042b38a1b0a1a 0x21da3e5c47d0dfe) (w 0x572457c17f1162 0x16742cf8403044e 0x57623e86ff0a1e 0x291c0ae8551115d)) (q (w 0x1bcc3e085670f96 0x576028804f00a6 0x1f8c32182850165 0x4f4548862d154e) (w 0x2e34582895107ca 0xb845438b0702ca 0x1a842a8855f0bc2 0x143c0bf86bd00ba))) (q (q (w 0x11f437f8a1b0a1a 0x68c05387e28167 0x196c3e9861d0066 0x89c1ac86710cf2) (w 0x167c5d581850806 0x23e428185010b3a 0x1a842878a1b0166 0x11f437f86bd00ba)) (q (w 0x1bda059c15d0836 0x2d342978a6b127e 0x19c0c8850b03be 0x1bfc2d7817f00d6) (w 0x1bda285c35508fa 0x144421dc43b1696 0x140436f81770a16 0x1bfc0bf88f90a06))))) (q (q (q (q (w 0x291c059815d08fa 0x142e0298051009e 0x2cc28581651691 0x1440278053148e) (w 0x14bc43e40b382fe 0x1bdc06784570372 0x10d4217893f00ee 0x10ec2888b4d0322)) (q (w 0x140c280817706aa 0x1ac03381651692 0x11f437f85af02fe 0x10ec28041b982ba) (w 0x974581443b8a06 0xc0418186df0dce 0xcfc19c86eb04aa 0x15442f082e105ea))) (q (q (w 0x143c28681910876 0x57405981650372 0x2ce23e86ff02fe 0x2dda0aec4431191) (w 0x16b42dd815d16a6 0x237412e82a9106e 0x1bac45a847d018a 0x17fc2ee82e105ea)) (q (w 0x5943d4870b02fe 0x6e65a985ba82bb 0x10ee23e80510365 0x1ac0338b5303bd) (w 0x110c156843a8887 0x140c36f81770372 0x13c0298a4711f2 0x17640ae855100a2)))) (q (q (q (w 0x5fc05987070bfe 0x16b2059c7a90e16 0xc3419c415d84be 0x1c2a21dc15f0373) (w 0x26c2221c7a91202 0x11f615884650122 0x12d437d84191279 0x117c37b843f162e)) (q (w 0x14c4cb80e90136 0xac40338051009e 0x142e03480b30db6 0x108424a83af0df5) (w 0x1bfc28785670a9e 0x76c295819103ee 0x142c03b827703ca 0x144027803700a6))) (q (q (w 0xac446e806b00ce 0x2cc36d847d0de6 0xbd422186df00d2 0x17742a8856505c2) (w 0x5fc01b80390bb2 0x167c5798a3e8887 0x159c18089ed1436 0x1c2c0bf85f50bf2)) (q (w 0x10fc25a84c30f52 0x26c22f86f7165a 0x1a4033899701d2 0x110c52380b30db6) (w 0x142e0298051009e 0x1440278b43148d 0x5fc285807700a6 0x1dc5a1450b8886))))))) (q (q (q (q (q (q (w 0x1440278a4702fe 0x1894313470780a6 0x108424f84950f83 0x1ea402e86a115e2) (w 0x2cac28147cb94b2 0x1a8403f8acd083e 0x1f2a41bc6bd00ba 0x14dc41b826b05c6)) (q (w 0xdc01c85510aca 0x1254317487d94b2 0x154c2ae8881083e 0x61403f88371656) (w 0xbfc134826b0582 0x296443e85df05c2 0x17401b80350d42 0x13c523817f0d7a))) (q (q (w 0xd63d4805300a2 0x10c443ec40f0185 0xd43798465167a 0x19c28582ab0e0e) (w 0x5fc05986db00d2 0x23e201ac04f0886 0x1b7c0bf85d90aa2 0x13c2218a47006a)) (q (w 0xd6377805300a2 0x9fa221c4151039 0x5fc541450b8122 0x232c16c47078aa2) (w 0x178438385ab0822 0xd0c2a7470782fe 0x104c21785ad059e 0x159446e87070bde)))) (q (q (q (w 0x1c2c01c817f0bc2 0x1c1e01b80350f52 0x2cc36d80df171d 0x17842a8870702fe) (w 0x21f4071470782fe 0x1a4033804f0862 0x1c1c1708b9f1242 0xa0c0bf80b30db6)) (q (w 0x1c2c0f680ca8e0f 0xaec065c6ef0f52 0xe6a0f6c28304ca 0x182a1cdc06d00ce) (w 0x38c04d828b033e 0x1f2c310807700fe 0x1a842a9855d0abe 0x1af4034806700ba))) (q (q (w 0x207652c80b30db6 0x15a443ec8390725 0x20dc28087cb06aa 0xe6c29586ff103a) (w 0x1bcc52c81ed0dde 0x19c13282bb0e0e 0x7b614182c100da 0x9441cdcadf05dd)) (q (w 0xc2c0ca833715ae 0x1c1e12a805d0d42 0x66430a80190381 0x227438386910c3a) (w 0x167c29b83df080a 0x9542a885650b4a 0xac417a86df0bc2 0xdc01c81ed0dc6))))) (q (q (q (q (w 0x2cc36d86bd00ba 0xe616087a902fe 0x1bfc5138193154d 0x130c03f85fd0b02) (w 0x10fc46c8441096a 0x2c5c37d8a690de6 0x34405c80d90dee 0x1c0c0c882a30136)) (q (w 0x60c12a8a7d037a 0x98418f8a470dbe 0xe437382a70556 0x14402786a100a6) (w 0x2cc36d86bd00ba 0x1b7a01cc7a90e16 0xa9c1558a4713c6 0x1b6c028804f00a6))) (q (q (w 0x27544a740d18166 0xb94173889d0bc2 0x1a5c12a819505c2 0x1b9c35e805d0d42) (w 0x196c28481a483db 0x22c23286350a5e 0x32c05986db0de6 0x77c03b806f01c6)) (q (w 0x5f41358b0502c6 0x223c171889702ee 0x7b436f82b1148e 0xa1c14481910136) (w 0x1bac06886e70606 0x14402780530072 0x1b6c035806900ce 0x178201cc17f0166)))) (q (q (q (w 0x1b8c13b80cb9116 0x76c0708177111e 0xa1c14481910136 0x1ac03480670606) (w 0xe40bf80b30db6 0x7b617a80ca81a3 0x7b230ac2f50bc1 0x63c0f6c17702fe)) (q (w 0x1ac033803703b6 0x1ae06886eb0072 0xbb419789d51171 0x1dc578826b05c2) (w 0x1a84145809b01c2 0x1af4034806700ba 0xe40bf80b30db6 0xc34185806b0322))) (q (q (w 0x97c0f6827880bb 0xe402e86e305ea 0x64414380d10dd6 0x13b4210405d80d6) (w 0x2442a886f31246 0xdc4de85e100ee 0xe40bf80b30db6 0x95419b82e1067a)) (q (w 0x9b2035c05d0dbe 0x291c0c182891256 0x144027805300d6 0x2cc36d806900ce) (w 0x1ae02e86df0072 0x160429284470185 0x1dc37f80e101d2 0x9b438181910332)))))) (q (q (q (q (q (w 0x13c0c18a7d037a 0x1b6c46e806900ce 0x95414180390166 0x1ea4385805d0dbe) (w 0xbd412f893281a3 0xc0c37580d10dc6 0xe401b805d00d6 0x17843e4827880bb)) (q (w 0x1b9c12e803902fe 0x2c5c533406b80ba 0x26c068c0b90dee 0x13c029827701c2) (w 0xe4034806700a2 0x9742d680b30db6 0x1ac02e86e711ba 0x34c470844082ff))) (q (q (w 0x1b603680670136 0xa7445285ef1179 0x105437b806d123a 0xd5424a86ef0df6) (w 0x24437984230842 0xbd40bf827d00ee 0x9742d6806b0ba6 0x144027803700a6)) (q (w 0xd405986db11ba 0x1c2c02e86e70072 0x109c46240378f52 0x984467826a80d7) (w 0x1bdc04d8b1680db 0x104420780e70df6 0x1b42d688c500d6 0x2374034806700ee)))) (q (q (q (w 0x1b9c01c80b30db6 0x13c01b8a4700ba 0x1b9a01bc05300a2 0x38404d805d01a2) (w 0xe40348067006e 0x14402980b30db6 0xebc18b406b809e 0x1bec03585ad1272)) (q (w 0x2e445286f7162e 0xdc07080e90136 0x19c028804f00a6 0x2cc36d88dd00d2) (w 0xde02e86e70072 0x1c2c01b85ff0069 0x64441140358f52 0x81c10181bc806f))) (q (q (w 0x13e158827c8073 0xa7a028c25d12bd 0x14e12e80b9054e 0x176130831f0535) (w 0x2282033c40f0b59 0xd441d406982be 0x16e01a805a80d7 0x8f40fb406d90d2)) (q (w 0x3461308a948167 0x275a0bfc0151515 0xff44e841ed8b4e 0xcbe35a8a14862f) (w 0x202a213c41313b9 0x54553444784c2 0x1a860058b2a8d23 0x10235ec00b0f9d))))) (q (q (q (q (w 0x2ab236dc0350236 0xd44ec455b8ab6 0x1b8e122805a8dbf 0x163a373c14f1005) (w 0x16242fb46eb848e 0x13642c385f48ddf 0x1bbe19286ee8de7 0x5ac090801d01c9)) (q (w 0x69c14d46f782d2 0xfac1e284088dff 0x1c0e5aa8746878b 0x1cf2383c1830e51) (w 0x57c532470b8b8e 0x1f2651e873c8f53 0x11ba3e5c5c30e91 0xe441ca87cf803a))) (q (q (w 0x2204567861c9017 0x6640cf8186903b 0x20de2e587489047 0x61c0d1865b0ca1) (w 0x21a640a892c9077 0x1d22445c01d03b5 0x17143a248a18b92 0x22be1b9844c914b)) (q (w 0x1d32458c5c50e99 0x52407f48b58b86 0x22f62c685fc9173 0x1d2409c52b1025) (w 0x1f5c304807d01e2 0xd45b585d881e3 0x12b455289a8918b 0x9fa464c0350956)))) (q (q (q (w 0x233e12e88cb8f8e 0x1be435e806f0c09 0x1ed246ec5cd0d9e 0xa245cc8bab0276) (w 0x2b3c46b807b050e 0x1cc4158871b0606 0xd5c140842111ba 0x1be4281841f02ee)) (q (w 0x23762e686cf0d66 0x1d5a46fc25514e9 0x154424988cf11ba 0x1e042ed8129020e) (w 0x231446489a90962 0x7da467c0350b9a 0x18dc32048dd847e 0x29043db80af0112))) (q (q (w 0x13bc3c58403087e 0x12d426d88d714da 0x18de09786b30df2 0x2054470c3031259) (w 0x143c31b85f89203 0x16242c386fb0842 0x27c455a87950ace 0x18de4f885f70b9a)) (q (w 0x2c0246ec8dd0a95 0x23ac144816304a6 0x1d5c2108339066e 0x160437d8795064e) (w 0x23742b382470b0e 0xf1c3c086370602 0x2a942eb89690766 0x1b3c46782e105f6)))))))) (q (q (q (q (q (q (q (w 0x27c42e686f90d66 0x232424982650582 0x297a31bc035118a 0x1ffc39446cf84a6) (w 0x233e15382b10e9e 0x15342a3824103ed 0x2a9417a83c709fa 0xd446285db05f6)) (q (w 0x9ec0e281b09237 0x71612e82a304fe 0x1c4c46789971379 0x71448ec74f0fd6) (w 0x7163b485f902a2 0x714193814f1239 0xa020e2c769096e 0x1edc287491d8f8e))) (q (q (w 0x108425c807b1243 0x2474467871311ae 0x136c2fc83270e9e 0x4bc3b081c50eca) (w 0x161c2c0805b0ed2 0x175c2a884930ace 0x1ba409281290ac6 0x27843b787670d56)) (q (w 0x1efc25887631192 0xd431b88c51236 0xfd44e788ca80f7 0x17dc2fa815300b6) (w 0x4a42eb855100f6 0x1efc46489e10ede 0xd431b88c51236 0x16ac04d898e80f7)))) (q (q (q (w 0x1c4c13f845f0512 0x140c46b876102ee 0x4a42eb85510926 0x12d418086ef0e9e) (w 0x15402c85f509be 0x1dbc03d85890bee 0x246c3df88c913c2 0x1ee01a8637118a)) (q (w 0x4a403d825f1195 0x246c2a885d70f7e 0x17aa03dc035118a 0x9140d741c5861e) (w 0x16a42ebc521137e 0x233e0a989ac8c6f 0xc8416b82410bf9 0x247608f88b89237))) (q (q (w 0x105424884430912 0x147a499c3f71257 0xd414f85210dce 0x1f7c1d184888dcf) (w 0x24de01a84190082 0x115449cc45f0179 0x1efc2a4493d889a 0x54c473493f806a)) (q (w 0xd42fb85f51086 0xe44234801e91cf 0x253e01a8527072a 0x10d2179c03505e5) (w 0x263e2d383d307aa 0xa8a4b4c03512d1 0xd43f349ad8dc6 0x274610e827e8fcf))))) (q (q (q (q (w 0x275601a8aa50bb6 0x18b24ebc2ab1411 0x10c2077c62101de 0x48c0928aa90b56) (w 0x116c21941258122 0x129402049d9881e 0x1fd2252c0350952 0x52c59b44a98556)) (q (w 0x277616e82d70feb 0x1efa3eec0350fb9 0xd402047bf806a 0x200e01a88028083) (w 0x7a010c0350041 0xd4400401f806a 0x201601a88049003 0x25aa3efc0350fbd))) (q (q (w 0xd4314496b806a 0x25be01a896e8c53 0x2a924d4c0351351 0xd455049ed806a) (w 0x289e01a8a9e942b 0x2dd2404c0351011 0xd45b94a31806a 0xd601a8b6e9467)) (q (w 0x2bda45ac8b50e91 0x82c1024a3f840e 0x1c7423e8776840b 0x11f63a387830e66) (w 0x23f613c88fd04fd 0x1e3a053c0a7152d 0x17143c94a5f8b92 0x2a0e17b804094cf)))) (q (q (q (w 0x24c13f4a8b85f2 0x52c0804a958b56 0x17da550c2dd153f 0x7c1c94aa58b1a) (w 0x2ab62a9878e954f 0x27b2566c3251179 0x2b7e2ed85d9095e 0x2bc62e585c90ecd)) (q (w 0x14b423182ad0b7d 0x269e17b89a695ef 0x7a580c4591261 0x14ca581c2af055a) (w 0x18ce319886308d2 0x169c2a786930165 0x3ec1d380408167 0x10444398b2b8912))) (q (q (w 0x2cae595848a966f 0x115259ec1ab053d 0x2d1e36f8b43882e 0x2d262c5858d00b5) (w 0x2d2e0d683250535 0x62a5a6c52b0a45 0x1bfa5a8c0970076 0x17f25a9c25d054a)) (q (w 0x85412c4b558b0e 0x29925b0c1e303c2 0xa9459e4b6385ce 0xa944ba4b3d84ba) (w 0x146c5a34b6b84ba 0x188228dc0bb00aa 0xdf42924b6f8caa 0x2dd633f862096e7)))))) (q (q (q (q (q (w 0x2dca58fc327163d 0x2c7c5a48b7f89f6 0x2e3e05d8b489717 0xc9c5cdc0b50541) (w 0x16c1bc8b46973f 0x2e9e1558b9e9743 0x2ea629583710f59 0x2eb621a80d3085d)) (q (w 0x2525d7c1a70541 0x16a5d8c433121a 0x2ed61928bb3864e 0x22ba5dbc1a70545) (w 0x1dc13548af88ae 0xc0453087689773 0x210c5da85f89777 0x2e8414c8524977b))) (q (q (w 0xc9c2f7837d09f6 0xdf45a34bbf864a 0x2efc2fe88bd171e 0x163436f4bbd977a) (w 0xc9402d4bbf977a 0x239e5df88e69783 0x2dca5c5c1ad1715 0x1b7c0d68b8b0b52)) (q (w 0x2ef4473c8e70bda 0x233c10881f89717 0x2ef60a6826105be 0x247a5dfc4fb0a49) (w 0xd0c1ca4bc38dbe 0x2d361bb8b4c978b 0xcf25e3c493170d 0x2444ec47a98f52)))) (q (q (q (w 0xc66336831893b3 0x27b4336c1890501 0x24421883d112d2 0x2dea5e4c45b13b2) (w 0x20fa5e5c41308b6 0x17f25e6c4f90b02 0x2ee421a4bcf8b02 0x10441a1848e97a3)) (q (w 0x6ee12f81ba97a7 0x30a5cbc419172d 0x1edc1434bd58292 0x2f6617c804097af) (w 0x1782164c2c90bc1 0x26ac3c44bdb9516 0x9fc158809697bb 0xb242474bdf84f2))) (q (q (w 0x2f8630085d88593 0x9e25f1c5c30f39 0x60c39a4be58566 0x39c090809897cf) (w 0x29843a34be981ca 0x3fa5f5c7330ed2 0x52c2464bed8236 0x17c42ec4bef82a6)) (q (w 0x91c11f854897e3 0x1cb42b587fe97e7 0x2fd63c287530f06 0x1e925fbc6770f49) (w 0x1daa5fcc76f0b96 0x2fe42e38bfb8b86 0x10642448bf117f3 0x10642444bf18686))))) (q (q (q (q (w 0x6643ea4bfd89aa 0x30062948ae497ff 0xb22601c5c30ef1 0x2fc4164c3430832) (w 0x3016158827a97e3 0x1cf2603c6770ed5 0x97413e4c098e0e 0x302e02c832884fb)) (q (w 0x30363b287eb0e25 0x1e9a42ac8550d45 0x11845464c0f8b8e 0x1222608c455089a) (w 0x277c46e4c138686 0xd1c18b48dd848e 0x237402d84190912 0x1d3260ac34317de))) (q (q (w 0x30545f84c1784d6 0x30562088c1297e3 0x9fa164c2c917e1 0x52c07f4bf185e6) (w 0x27b449a4c19823e 0x17c426a8bb50bb6 0x30642488bf90832 0xf441a183470832)) (q (w 0xd0c2484c1b8592 0x124260fc14b183b 0x6ac2924c199832 0x308e20c8c189843) (w 0x16a612c2c90686 0x23740a98347062e 0x306c1648c2508fe 0x306e1fe805a91bb)))) (q (q (q (w 0x1d8a612c2a704f9 0x30a651e8c27883e 0x9fa13ec2a504f9 0x25a095c1290256) (w 0x30ae13f8279054e 0x1d8c616c5c70f11 0x16c1238524985f 0x30c60a984cf00d6)) (q (w 0x30ce3a688790e45 0x28f43b74c358f12 0x10641d78c18986f 0x151c1fe85929833) (w 0x97c5f84c3988fe 0x26ce26889b297e3 0x153260fc153183d 0x135402d4c3b83e6))) (q (q (w 0x19dc3c24c3d8642 0x124c1aa8c3f883e 0x306a621c2c91883 0x1ec4169849102a6) (w 0xd0c20c854d17e6 0x129c6214bf3868e 0xb2646e8bf30592 0x8e611f82390441)) (q (w 0x15ae2b8856b0f39 0x23760748aeb01c9 0x2fb2575c1ad0545 0xa9c4e14bf3829a) (w 0x306e2d582a30536 0x2fce2448bf3091d 0x9fa621c30f0e9d 0x9e20e9c27b03a6))))))) (q (q (q (q (q (q (w 0x6a42924c458312 0xaac05f4c478b1a 0x16c0d3829b0546 0x312e02a85929893) (w 0x1da24efc58913bd 0x313e2b88c4d8b8e 0x31462a382410a99 0x1a72629c5c30eb5)) (q (w 0x30343a74c55857a 0x108c089841e981b 0x3166181875298af 0x157c5b7cb6f030d) (w 0x29ec62dc5050a02 0x31761628c5918ae 0x1d8c61384a118b5 0x21542b38c5d0dd2))) (q (q (w 0x317e5c9873298bb 0x318638b8a050e59 0x1e3c631c7eb0e3d 0x319e3f5871c98cb) (w 0x23b42474c698f1a 0x974152827898d7 0x2c4e1d68b1298db 0x10c258ac3ad1629)) (q (w 0x46407f4c6f811e 0x31c60a484548233 0x1dba412c4151049 0x297407f4a2f945e) (w 0x25a639c5ab091e 0x31d613f8279056a 0x2fca63bc3030eb1 0x1cea63cc4110686)))) (q (q (q (w 0x31f63928c7b8ffe 0x1e8439c868f0ebd 0x15c43ff4c7f8ede 0x10445f984309903) (w 0x138602c84e09907 0x32162a38c510b25 0x1d325c9cb930e69 0x1492643c73911ca)) (q (w 0x1cd2644c3f907fa 0x1d6a487c749121e 0xb342a64c8b861e 0x2c54628805a991b) (w 0xb5a58ac41914ba 0x311c29a4c8f85e6 0x1e14585871e9923 0xd7c5414c938e92))) (q (q (w 0x60c3964a838bc2 0x9042924c958e82 0xff42c84c97847a 0x133c269805a9933) (w 0x16b416588ec9937 0x32762f0848f14ba 0x327e20c8343068e 0x7cc3ef4ca1894e)) (q (w 0x30a430088089947 0x14ac614c49306aa 0x32846518c8506c6 0x2c4c628805b09ae) (w 0x327c23f83d10fa2 0x9746154b13868e 0x1fe617b87f89857 0x3102628c15f0f65))))) (q (q (q (q (w 0x2c4e64f8ca11626 0x1cac3bb868f0ea1 0x107c5fa4c418ec2 0x20bc1308bf5990e) (w 0x149c61c8bf9045a 0x13841a383630a5a 0xb241aa87df094e 0x327c24083d10926)) (q (w 0x29f43a04c399626 0x107c643c72d0f0a 0x8443e883630a5a 0x129c2ff88090bb6) (w 0x124c1aa8c390fbe 0x20265898c9f07a2 0x327c61cc3d106c5 0x1fe43ef4ca39942))) (q (q (w 0xd1c02d8c8517f2 0x133c2698ca30a4e 0x11fc164880909a2 0x20265898c9f0902) (w 0x323a589c52706c5 0x323e5f8825f041e 0x328e179825f18e9 0x32962d584830459)) (q (w 0x329e3b585c30edd 0x2fe2654c309145d 0x32ae07f8057190a 0x1e0a656cc3b187d) (w 0x2c145484caf883e 0xb8c46b895105d2 0x143c20f87410e2e 0x286c657881b0a1a)))) (q (q (q (w 0x2640718c2714f6 0x316c1738c5c9963 0x14142ae816f14f6 0x32bc40d85010a1e) (w 0x76c1588567184e 0x32c41328c6d0366 0x8341078567036a 0x1ec43e881e70422)) (q (w 0x1540a08531187e 0xd5465688b901fe 0xe341c583470926 0x1f7c0fd84ad06c6) (w 0x1064404849101d6 0x32841a18c9f07a2 0x16b412f8bf48423 0x124c1aa8c3b129a))) (q (q (w 0x14b41a187df068e 0xf441b184190422 0xd1c6558ca1193e 0x10641a18491095a) (w 0x8443ed8809193e 0x32b2108c8090592 0x124c1aa8343068e 0x30a464f84a70fbe)) (q (w 0x129c1e883630a56 0x12421c5c211193e 0xe3620c805b01fa 0xe2c5e784a7187d) (w 0x327c24982c906aa 0x2c4a164c2111012 0xf4410882c9094e 0x8fc0fc42c9993e)))))) (q (q (q (q (q (w 0x16a1c5c91305ba 0x24423847db8752 0x10ba404c42f086a 0x10442528435167e) (w 0x3ec1d1804097eb 0x309e20c848b0912 0x1242614c36f06a5 0x2ff262ec2d10752)) (q (w 0xe142274c9f8752 0x10443d54ca188aa 0x171c65347ab88ca 0x32ae2e38762994f) (w 0x32b657084651135 0x13da1f1c3e3073d 0x32c650c8caf82c6 0x62a659c4c71469))) (q (q (w 0x287c3d94cb5841e 0x84265bc7d70736 0xf5a108c3551022 0x1f7c5954cb9874e) (w 0x5400985109657 0x32f60f980409977 0x1a5265fc3c30a01 0xee4280469589fa)) (q (w 0x33060b2885f09ee 0x32f2661c1f30fa1 0x32f616c82d701f6 0x2f62662c9ed0bc1) (w 0x14325ecccbd134e 0x18c19e4cbd87b6 0x640e14cc780c2 0x13f41d78c288033)))) (q (q (q (w 0x2cde2528b368387 0x1f7a614c0830191 0x97c13c4cc99986 0x13da665c2f10312) (w 0x24fa666c06500c2 0x129c5cb4ccf83e2 0x334e171833699a3 0x7cc61d85a905b9)) (q (w 0x11fc2408cd585ee 0x10442174cd78fbe 0x336e0f782d699b3 0xb6266ec0ff0919) (w 0x1fc3e94cdf847e 0xbe417b893699c3 0x338e2328b7a926f 0x9ea672c5c70e25))) (q (q (w 0x2cda090c1210246 0x25244bf41238d26 0x232646488c48d27 0x1f7c210807713a9) (w 0x1e142ee84930956 0x2fe42e182f504be 0x31e259bc6011192 0x29ac21885dd05ea)) (q (w 0x180459b84a708ae 0x1efa59bc52f082a 0x339e2f08c05011a 0x329a674c2f517f1) (w 0x12ac3ef81891462 0x33a667485dc994f 0x329e46482b1194e 0x170c3c78b7d0e3d))))) (q (q (q (w 0x329c67488c90926 0x14c459b86011192 0x2df64268cb2966f 0x1f7c256821b1351) (w 0xfdc2c94ca78c02 0x8d412b893f0a9a 0x6845be45938ac6 0x143c18788eb038a)) (q (w 0x1b1c3b487630e9e 0x26a25beca7b0b8e 0x2122659c601095a 0x740ed8c4d0322) (w 0x20646278b7c99d3 0xbdc10b8ce90556 0x1f7c0fd8ca71966 0x2cdc2978531094e))) (w 0x42f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1841990940500213764),(12,1188976692656635928),(13,17717067785),(15,11275534473),(16,13423018121),(17,13423149193),(25,15089778950057228369924),(26,130306960498860),(27,1044962122310475815),(28,33538124881958),(32,13691617436),(38,14942214005766452543494),(39,6678523088336269287572),(40,7822248250201748045976),(41,968374537346662553),(45,13825851550),(46,1148520721666203814),(51,124259244089522),(52,193141617416390632146481496068),(53,113262516822174),(54,71939646596776409353797790),(57,51682885197843),(61,17181794485),(68,10182836931263069331474),(69,10182981046451145187346),(83,117570913897313209141035014),(87,10256632915856673923090),(88,10256777031044749778965),(89,8781708641010212880551),(101,14765490212),(104,1148521271623344298),(119,65798368007487139863547262943834980356),(120,65300049485935021899069287887097872388),(135,5704761373),(140,102265387204763),(144,828761849185181853),(145,589330491430671611160809783483),(146,65289853400927223747420313),(149,995395035397914781),(155,6174670879),(174,124258908332213),(179,10805797016),(180,10805821596),(181,10805821592),(182,10805805208),(185,1342104577746755623),(191,14462675234789779685392),(195,10773132750418941878306),(209,10846928735012546469922),(210,10847144907794660253730),(220,32989040082975),(221,102816485245076),(223,8053252101),(225,8670956121173477892292),(226,69826371108919),(232,65289669010055928265121957),(233,8597029514596345782420),(246,124809067028630),(258,7315374125),(264,128108541468869),(267,5152346128619998957346189485482111),(278,855786745484386458),(282,1450155),(284,8707723493685574607012),(294,2231332464749866172671924014989316),(296,3020234790),(300,11879694508),(301,11879694504),(318,824258248953856148),(329,71939609680754869964038323),(330,981904030073552986),(331,1017928976788938903),(356,129758010237125),(372,32439150026777),(377,112162871140533),(395,1058470172212977850),(396,122106156644342787438133278),(407,569483248557709473859642834972),(413,15705112667),(428,178126521466949),(436,179226167328839),(437,179227241070663),(453,70729097265500169579102362),(454,8191340770308690239662),(461,188185324230183448801647394820),(477,5704917069),(480,7382605893),(482,1712331),(497,1486240109875003467),(500,7449796687),(502,8560262139884420497544),(503,8560293671679284551816),(516,14027440332),(517,14966989000),(518,14027423944),(530,14124629597067598885097520321049706500),(531,972895731307430036),(541,4026982431),(545,1148538315932745878),(547,75263528319747961593839768),(574,69519138045358109572268056),(589,50033483948100),(594,121510733455532),(596,65289927183393321821347976),(605,139652608213087),(612,56630956449871),(613,50033617788953),(614,69826371051551),(622,139652943790294),(624,139652943757487),(643,884741),(645,7859159751647963676825),(653,77077839584549566758051999),(674,1582161660512826952449269436645382),(684,7181344845),(685,7181082669),(693,128658296529007),(703,2555858464789129534723152861593606),(713,628944572835395723853338845340),(720,130299510521904),(736,1153058407294771353),(743,1801509127295025210),(747,8560329705973257519272),(769,3020202016),(770,3959873558),(771,133711428365661822899751796740),(772,1769933346462285828),(773,1787947744971767812),(774,1805962143481249796),(775,12628761323979081256974991411682344964),(776,14794631044877875544068),(777,15089787958356128956422),(778,129757137559733),(780,3252489),(781,3350793),(782,14351918195407746891782),(783,126456320319590),(784,14610163604140780027908),(785,14794640053176776130566),(786,14942204997467551956996),(787,1819523525804507194),(788,140752186941626),(789,15772377266),(790,14610172612439680614406),(791,1751969531393949754),(792,1769983929903431738),(793,9445854488502490955929),(795,8560329690579020964008),(796,3252501),(797,207984203502536376595909754884),(798,3350805),(799,3186967),(801,3252503),(802,434221),(803,3350807),(804,3186971),(805,3219739),(809,3219749),(810,3252517),(812,3350821),(813,3186983),(815,3252519),(817,3186987),(818,3219755),(822,6936804533563641110676),(823,8523395679380804190360),(825,3219781),(826,3252549),(827,876612),(829,3187015),(831,3252551),(832,3318087),(834,3187019),(835,3219787),(838,7248125993),(839,56628808704041),(840,2089303612203088261587729672962052),(841,999919528296767666),(842,1058466323049791684),(843,32989308706857),(844,1121523314298650777),(845,1121523315104096440),(846,828761849185239188),(847,74962182506741867878875302),(848,210470662604424519479910858758),(862,22971103372340579086237702),(871,901165),(877,112161730027669),(879,140202699579566),(881,131405465313438),(883,574474002033287802400930152614),(885,1076488969238724799),(887,1153061708111470767),(889,1153061708111732943),(891,65289410679062857648423062),(893,981897980142665818),(895,7010591510958326538409),(897,1053968768722395188),(899,837761893560393765),(901,102266662019124),(972,122060556427418),(980,200565026485530252135976976388),(981,8080633281519486935193),(982,8560329690579088072873),(983,7969961829224420925593),(984,130857723322565),(985,14462598659850004201478),(986,193132550029958606017521565700),(987,255039224175588326885526994948),(988,8338914725097725542596),(989,8338914725097725567172),(990,9187519002281500098761),(991,15906726044),(992,2555846080552074081696962081587204),(993,140204444598462),(994,140204444598494),(995,1351788),(996,1144016572014460980),(997,128654941085748),(998,188182905603672867761983373316),(999,74961407666921880757280905),(1000,129758144454826),(1001,1751918947952803844),(1002,7181492262),(1003,14499483139698522718212),(1004,1582216129875072045039775274549252),(1005,120410147766430),(1006,130307900022971),(1007,14832853164),(1008,50583239565331),(1009,29139004497942),(1010,129208120131762),(1011,140202699612334),(1012,1148548762769801437),(1013,51682885427225),(1014,56629010030633),(1015,47832917008409),(1016,1148548761293119647),(1017,255041945107304749733985255428),(1018,121510666166427),(1019,60480320782378),(1020,855786745283059866),(1021,8191345281054270775475),(1022,17181548747),(1023,60480052191273),(1024,130305752391836),(1025,131404995747998),(1026,1148549312122773662),(1027,1121518367436087446),(1028,614084758301793266685036757173),(1029,5030612050569196387315621910053033),(1030,968391031363518614),(1031,56631157776463),(1032,1941572),(1033,8523413693780588830886),(1034,6912925775),(1035,434181),(1036,1474565),(1037,5),(1038,17946160159228959439340568004702289924),(1039,1121523865061073065),(1040,824258248953872534),(1041,88255385108873683681992741),(1042,986406529182982294),(1043,972895731105652759),(1044,696325),(1045,990910679573217485),(1046,1121500773102297238),(1047,104466155479194),(1048,1058466873409683610),(1049,1121515067961417897),(1050,8117540287063797637321),(1051,128654940528692),(1052,13355565159),(1053,133713241975774695026109751330),(1054,2147688453),(1055,8781695141208057897161),(1056,1153061707843354831),(1057,1153061707843297487),(1058,1148521271623344282),(1059,8781695141208057634985),(1060,8523669542),(1061,8523669574),(1062,8523472958),(1063,1121523865061089461),(1064,4026925081),(1065,1677885448),(1066,1245189),(1067,71939794188723605458084010),(1068,61029204082720),(1069,1121523864993988761),(1070,1736709),(1071,7315496992),(1072,50583642497056),(1073,1153058408301502617),(1074,1071983720075411495),(1075,1058472920119468213),(1076,31133049867798941251190788),(1077,8191340772507713487006),(1078,128657222451259),(1079,9372067505057135509588),(1080,70126220762173494508462216),(1081,999920078253891738),(1082,15168266418),(1083,46733271146521),(1084,50583239565337),(1085,14315164335341316472836),(1086,65289669010055924976304231),(1087,7248257069),(1088,14315015698961427202052),(1089,14094524594),(1090,8781690634857973596329),(1091,6107603012),(1092,1121517267924459668),(1093,60755311630180695435149465),(1094,876580),(1095,3959857188),(1096,11208081511),(1097,16040386663),(1098,3557007380),(1099,32439284441120),(1100,34088820318233),(1101,98966449619093),(1102,3691380767),(1103,5838921759),(1104,128654940790836),(1105,828761849185206333),(1106,119858848063540),(1107,47832715681817),(1108,1677901844),(1109,1148520721598955670),(1110,1153058409375244457),(1111,8191322759759008489673),(1112,139650057068596),(1113,1017933926738911415),(1114,139653681676340),(1115,999919528095400138),(1116,102265051635863),(1117,14831829072),(1118,1148544913472209071),(1119,50583642497104),(1120,7382859817),(1121,130857723322538),(1122,140753260740789),(1123,1153061708111864030),(1124,140753260732597),(1125,846776247694557292),(1126,13221199957),(1127,1004406083547447455),(1128,1071986469458731210),(1129,846777897163571237),(1130,10134208599),(1131,6308986905),(1132,3557105684),(1133,9999974485),(1134,65289890294415920385392776),(1135,4161085465),(1136,255041945107322772928117915652),(1137,2751774728),(1138,4563836969),(1139,1148544913539522743),(1140,129207314604213),(1141,60480052191267),(1142,103916332368027),(1143,46732801245209),(1144,1121523864994128056),(1145,1121496924677275796),(1146,6107602964),(1147,1153058408234393753),(1148,7248191529),(1149,972894631593680932),(1150,614082641722238621718240624804),(1151,140754602672239),(1152,31133049854288142369079300),(1153,1153061699587637296),(1154,15772303538),(1155,17181409389),(1156,7010591510958325874775),(1157,7181492294),(1158,972894631594852509),(1159,1053941280126353468),(1160,9187446923243293974664),(1161,855787295844245658),(1162,1613932),(1163,8707921670763829485747),(1164,10133946423),(1165,9408839380075791401135),(1166,121508518387863),(1167,1040453574143418569),(1168,272377941360578527151133949956),(1169,7248412713),(1170,1351748),(1171,8191327264458146299959),(1172,6174670873),(1173,77077212341207866380173498),(1174,255041945107336283727000027140),(1175,17181802557),(1176,999917878962200774),(1177,631421661544606689548570247354),(1178,1017928976990388404),(1179,122060489072827),(1180,8006855312422963757207),(1181,61028331667488),(1182,67103316034430050258829470),(1183,1071985919098437788),(1184,8191340775257029468319),(1185,1153061708312830127),(1186,999919527893983386),(1187,140203706269759),(1188,1022439175902396631),(1189,13423296619),(1190,124258908332215),(1191,75264155603631956639121576),(1192,4161241113),(1193,368676),(1194,128655344173108),(1195,128657491050555),(1196,119858982117430),(1197,3959873574),(1198,116560917364885),(1199,7822248249102035091608),(1200,1144036913717919918),(1201,112712626946228),(1202,51682885640271),(1203,5839118368),(1204,14832804012),(1205,1076469725167837367),(1206,1121514519010992287),(1207,1153043565163274450),(1208,59378191736873),(1209,15906717853),(1210,8523251547150365376681),(1211,1071985919098437741),(1212,8523538454),(1213,8670987643621889065156),(1214,119860995547220),(1215,124259512541362),(1216,6789163017631221293095),(1217,1148548761561784510),(1218,128657088274516),(1219,999917878962176201),(1220,1121515067961442473),(1221,124258908299445),(1222,104466155479210),(1223,1067477920552427668),(1224,1121523864054464665),(1225,7822104082230603603991),(1226,9187383865151929393302),(1227,60755311598650549368701076),(1228,128657088421972),(1229,1153058407294894249),(1230,8670825501939333480623),(1231,2324537472709533310996),(1232,7449534511),(1233,14026522656),(1234,130307832791211),(1235,1058450378587521197),(1236,140753260478620),(1237,128657088569428),(1238,72240918636317007984967830),(1239,8154316667875466035357),(1240,65289410679062857581273236),(1241,1148538315999994054),(1242,1071985919434211494),(1243,8523251548799699968169),(1244,8043600154838470156311),(1245,8633891473697612832933),(1246,6936804533563573993620),(1247,130857454854342),(1248,122609909285015),(1249,122609909039255),(1250,15772328114),(1251,1144045712428490966),(1252,76775608138657509114839250),(1253,122608030023835),(1254,1017936125426786500),(1255,8781708636061336756398),(1256,8744603467186022228116),(1257,122610177507483),(1258,9445651799581023117460),(1259,7932955736241568293017),(1260,968391031027835033),(1261,972895731106488470),(1262,8154442768665032409258),(1263,9408902456310104449197),(1264,14631256191),(1265,3959857193),(1266,1769972932907991115),(1267,981902378591313972),(1268,6174711885),(1269,696397),(1270,13691756725),(1271,139652607492155),(1272,17047437371),(1273,1153058409375260825),(1274,770065),(1275,1153058409308422345),(1276,1703910586891928834940339568640004),(1277,1153058408301519001),(1278,1153058408100192409),(1279,4161241129),(1280,995415378645057725),(1281,7382630441),(1282,4026867737),(1283,2679109),(1284,7932955736791659724953),(1285,3959857172),(1286,193141617527008043445176549380),(1287,8191327264458147291289),(1288,999917329071923353),(1289,972894631593680937),(1290,1153038615817199803),(1291,1153058409375523029),(1292,14499559723433250127876),(1293,901197),(1294,46733204037661),(1295,4161241119),(1296,3959857183),(1297,1153058409308299417),(1298,14124629614399364414538512643414605828),(1299,140752186941637),(1300,2751758353),(1301,8523364151435908554902),(1302,8523364151435908800665),(1303,1144016572148334655),(1304,918837140670292132),(1305,136901614280841),(1306,1724197948860790897544003651158020),(1307,98966247473185),(1308,1121500773102297254),(1309,1035926878865449012),(1310,139650057699387),(1311,4161118245),(1312,51682885148691),(1313,118478235595455469220659206),(1314,34636696854536),(1315,927840490963058740),(1316,74961592138866218084008086),(1317,8781690634857772146863),(1318,6308864032),(1319,8228238769203099287711),(1320,66499000698575873895497877),(1321,69822948220953),(1322,6308986957),(1323,50583239565341),(1324,5704687645),(1325,14647093112288856678418),(1326,990912328639266975),(1327,128657222492246),(1328,34088820318249),(1329,9187550532427432255689),(1330,24482445145825900224364548),(1331,139652338770006),(1332,120411020501140),(1333,990910129817329860),(1334,6308470805),(1335,46734411997225),(1336,9777116656828877504516),(1337,60480052076579),(1338,4161142809),(1339,712711),(1340,3557105681),(1341,901137),(1342,7181082665),(1343,1067457028019355804),(1344,1342130966160039973),(1345,8707854111820140208284),(1346,70125667436420724566597785),(1347,32988905807891),(1348,3691372566),(1349,13691756731),(1350,100065961246871),(1351,1148544913002586302),(1352,1927017100693637863179502787624964),(1353,120960776315028),(1354,7859263338287885222045),(1355,14351918200355012345862),(1356,14965989446),(1357,8117553796212875288733),(1358,50033483751449),(1359,119859586498715),(1360,65893504672012993299824796),(1361,139653681234011),(1362,1153061707843092655),(1363,65289669010057028514939032),(1364,7859159753297432559769),(1365,9187437918794227794073),(1366,128657222639702),(1367,14966595740),(1368,1724175665335251888982071854546948),(1369,227806659448066174745609027588),(1370,1153061708111863998),(1371,7969822187946138304648),(1372,463901001410486308),(1373,2751774756),(1374,1153058408301404313),(1375,1153058408234295449),(1376,14765490244),(1377,65289927187889774153334920),(1378,1004406083547381919),(1379,140744803655716),(1380,8523276326),(1381,1062978720179380399),(1382,1148544913472151727),(1383,7248207919),(1384,60479314198591),(1385,8191322758109136625814),(1386,5704753181),(1387,4161142813),(1388,140203706007647),(1389,218259903856711),(1390,255044061059634060250409205764),(1391,140753327792309),(1392,990912328840544404),(1393,120410819035284),(1394,71939609680754869359984808),(1395,50033617985561),(1396,1121523315305283753),(1397,8523251546600273993878),(1398,8707921675162345603239),(1399,8670825501388973662362),(1400,14631256171),(1401,4161183773),(1402,8781695141206178521257),(1403,1121513418693992617),(1404,4161183789),(1405,252553672137058329290067722244),(1406,9408686257138100986026),(1407,59928820023328),(1408,1121518367436087494),(1409,136901614297225),(1410,4026916903),(1411,32988905922595),(1412,12818284569),(1413,46732801155094),(1414,126456656363687),(1415,1148548761762881719),(1416,12819243180),(1417,9187528014428355788997),(1418,8707921672962920112330),(1419,6107619350),(1420,2576059161281805723769204740505604),(1421,24482555826290342481674244),(1422,17180631108),(1423,9408807852129016660127),(1424,140754602934335),(1425,6107619398),(1426,117658147291287),(1427,391843406298685460),(1428,3557056532),(1429,8670969634171383144620),(1430,5839118358),(1431,69825163092048),(1432,69824827285529),(1433,9187325324955051458708),(1434,1148547113099509926),(1435,76775940180054684244287615),(1436,102266259726501),(1437,12685025454),(1438,1040432131384615062),(1439,8006846305223574782101),(1440,995399983804268701),(1441,122060220711062),(1442,3136185205302784819204),(1443,1148536115768443030),(1444,140203773452446),(1445,9408879910273146044591),(1446,8781690628810659405990),(1447,129206911951029),(1448,954855491053486229),(1449,855784546662473897),(1450,1148547112495603902),(1451,103915929665685),(1452,8560262143732711194760),(1453,6308929565),(1454,69824827531341),(1455,8043739782374401204373),(1456,8560118008201522495624),(1457,200564724659903718100427653124),(1458,122607761555607),(1459,1044962122311213222),(1460,8781695141208057569449),(1461,1040435979809628329),(1462,7859159754946901352601),(1463,1541591888941272553707278082113540),(1464,1121517267924459716),(1465,1071983720075550886),(1466,12064512921968861904900),(1467,8486331036855090610326),(1468,1153058409375260841),(1469,8117540287063797440665),(1471,130857387614374),(1472,8560081976655388672039),(1473,8597038522895112151190),(1474,129757136535600),(1475,120953729032254),(1476,1022439175633911958),(1477,140203236450487),(1478,59929692438560),(1479,9408915964910835785879),(1480,74962182506741866738270393),(1481,1053934678895460384),(1482,1188972294006054932),(1483,129207516233947),(1484,7248535631),(1485,7010591510957521100953),(1486,1121523865061089433),(1487,9408668240539762811033),(1488,1148536114157699222),(1489,140204444549336),(1490,7382851632),(1491,9408663729243554046105),(1492,1040442027123564713),(1493,7248076835),(1494,8117526774614708134039),(1495,7010591510958125162646),(1496,7969952822025031942296),(1497,1148531167496429742),(1498,140201558532279),(1499,7010587004609718722710),(1500,9999712309),(1501,8486362563696648429609),(1502,70730388551099427000271007),(1503,130857387475110),(1504,1148531167496429726),(1505,9408879927317589729454),(1506,8560226110537645736072),(1507,61030210969662),(1508,64987622063118807375093913),(1509,990910129817165977),(1510,9408897951063156121801),(1511,1148547113099706558),(1512,8117526774614707372085),(1513,990912328840552602),(1514,117659959255191),(1515,255039224433914801511498645508),(1516,8670956115124821647538),(1517,129757137699003),(1518,139653681938516),(1519,64080005230596461482508444),(1520,139654621659356),(1521,128658296528998),(1522,9187325324955051434148),(1523,1053934678895403045),(1524,65289816507438526035574920),(1525,8486340042404406280254),(1526,102265185853589),(1527,990912328102305951),(1528,918837140468826260),(1529,8117553796212875280533),(1530,66196547842207636906147996),(1531,139653681233988),(1532,17047568570),(1533,128655343738938),(1534,1148538865957069002),(1535,58830784749609),(1536,616566079247609641456335503534),(1537,15705112703),(1538,6936791021115222990996),(1539,128655343255610),(1540,837768498012176421),(1541,932350138709885086),(1542,7896044233144138448954),(1543,139654620708923),(1544,75263823593768775060996251),(1545,999920078253867205),(1546,999920078253891781),(1547,1144013269854814228),(1548,8670969635271498784954),(1549,67405510600343111440179366),(1550,999919527893967002),(1551,986403780337066143),(1552,8781690634857772146857),(1553,8191349784654770593978),(1554,824258248618221716),(1555,999920078253678764),(1556,382823562458898454),(1557,7822266264600257527964),(1558,139652204494907),(1559,139652205330516),(1560,69823805015489279413502143),(1561,9371756720948719091797),(1562,9371900851531702845532),(1563,1144016572014461054),(1564,121510263587013),(1565,8707921672961711890605),(1566,9408843900718117511326),(1567,128657088282692),(1568,1035937877941731496),(1569,837769594772381754),(1570,6936804533563976687785),(1571,9408879933363896836265),(1572,64685132263725575643144350),(1573,1144045712428351647),(1574,126456320483430),(1575,126456320483439),(1576,14462598659850205528070),(1577,128655075303478),(1578,74960116246199239473037460),(1579,5704810525),(1580,954863182198333499),(1581,188187439628952796825101926404),(1582,67103463608385938000404659),(1583,1035920280117542944),(1584,954855490180513852),(1585,8633760831919855689783),(1586,8634040080386325463095),(1587,8486186877131156021303),(1588,8486466127796380614711),(1589,66499000698575874499756190),(1590,846777347407683748),(1591,8117540287063797244057),(1592,8191322758108935348379),(1593,8117553791813754970268),(1594,75263454537274166670033052),(1595,1035927976698961979),(1596,8117553797861807177877),(1597,6715425551243255644201),(1598,6715425583129563029556),(1599,9371981919625544007806),(1600,69825901027369),(1601,8117553799512148492474),(1602,76775497467204114939756746),(1603,1053958873118212180),(1604,1040455773703495846),(1605,1053942376886517823),(1606,71335294344902343942168731),(1607,7527127368819182772372),(1608,631424382033583241328196108463),(1609,8634031088583320616982),(1610,954862088324022309),(1611,1040455772025512107),(1612,1144045712696926382),(1613,122610245099694),(1614,8707881137267671711946),(1615,140202498285775),(1616,8597182655677521797270),(1617,75263454609335059444170908),(1618,8154447284909244899501),(1620,1144016572147818555),(1621,116560715833428),(1622,544759813981037527127578542235),(1623,6174670877),(1624,118780098083942008430395396),(1626,11476992165),(1627,106180727402945769490059087701140614201348),(1628,71335294317890093301997764),(1629,843783),(1630,60480052404303),(1631,6241755204),(1632,6174646297),(1633,1062978719374074029),(1634,129757137698997),(1635,507921),(1636,1062978719508553915),(1637,842274297536159913),(1638,753681),(1639,8781708649254738043036),(1640,129207516225749),(1641,34088820318256),(1642,8707921659766565609626),(1643,8707921671313719779515),(1644,990912329042010308),(1645,7010609527555859275949),(1646,67103500542403732950991004),(1647,6936818042713390014618),(1648,117571172142724691221594116),(1649,8117526774615043907737),(1650,102264782970904),(1651,71032509316528143911428249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107574,get4 s2107574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f25bec7bf0bc1 0x100443ec5710422 0x1772653c5710b3a 0x33a610b8cb38c02) (w 0x1d94675c4c10389 0x21f42e3845f0e9e 0x21f62b8801d0556 0x85e30082170bb1)) (q (w 0x167c424887d1301 0x15c400e8ca7071e 0x313429785310f8e 0x33a410b85510fba) (w 0x17ac1888a64842f 0x130459784cd16b6 0x2c2e187850f1e 0x143c281845f0026))) (q (q (w 0x129c3ef81fb194e 0x742ee838f8926 0x18042ed85510ad6 0x2f8c298852f042e) (w 0x1194217487d842e 0x154c3b549818822 0x1764255838f1516 0x85c00e856b0b8e)) (q (w 0x180443e85310a5e 0x1e142668a34871f 0x212c2e1878f07b6 0x117c0098b0500ca) (w 0x614653850f0b3a 0x140c5fa800b02fa 0x25cc02083d30f96 0x741c78551043e)))) (q (q (q (w 0x14bc59b82170ad6 0x2f8c43e82e10a62 0x2ac4bc4217842e 0x176a1c7c5030d42) (w 0x1d8a43ec4ab1516 0x3394385887914a6 0x129c249860110fa 0x122a529c217166e)) (q (w 0x2f82597c41511da 0x21e43c14a5394a6 0x329e38e8493094e 0x26aa672c5c30e3d) (w 0x33a63e58ce510f2 0x124c25387df0ac6 0x8045d58b6e99db 0x140c2cf8a1b1092))) (q (q (w 0x33be51d86e10d4e 0x68a678c7dd1965 0x19841ac8369071e 0xcc31286790d06) (w 0x5f40c282270806 0xf0465d884b1092 0x140453d859f0b3a 0xe3e2b8881b0a06)) (q (w 0x6d43df810719de 0x14c459b8a530aa2 0x33a425089aa99df 0x19e2674c1b5071e) (w 0x33c1ac801b0c36 0x1c7c28081610102 0x106c1c785c3005e 0x6d467787cb19d2))))) (q (q (q (q (w 0x2cdc10b8a530aa2 0x33c43b4402f8a62 0x2cdc10b8ced0b8e 0xbc5f1802f14a6) (w 0x140c3508500805f 0xe3e3ee85dc842f 0x2b82529c7bf095a 0xf4c1e48b3797e6)) (q (w 0x17742ec82f513da 0x107a5f1c4a70822 0x1dbc50e888f0d42 0x1c24249887d0fc2) (w 0x1764464874d0dae 0x1e24253898099d3 0x129c2ec498199d2 0x26043918b450f12))) (q (q (w 0x1d3435d8709036a 0x1fc35049819192 0x33a4570878899d3 0x1dbc1718c1700ee) (w 0x140c2808107095a 0x26042a887bf14a6 0x1c24464874d0422 0x2b409f42118dae)) (q (w 0x3b40ac830d0986 0x187431281a306d2 0x195c32d867b0fa6 0x100c0b781870ca2) (w 0x242c3ea824f04a6 0x22342ac859f0b3a 0x1c241328be30f12 0x15a42a986d70d76)))) (q (q (q (w 0x227c3c940ed8f4a 0xe4c155845f0ebe 0x2d14391801d03b6 0x1aec38481b5146a) (w 0x227c0d1413f8dae 0x1e4c0acc65b0c3a 0xd642538a6b0ce2 0x93c1b2813f0f12)) (q (w 0x100c2cf890b0496 0x6140c88401080a 0x16741aa817702fa 0x1d3433b85030a1e) (w 0x1e942a9856901da 0x14c40da86010422 0x1e8436b87090a5e 0x4dc3d9402f805e))) (q (q (w 0x143a076c5750b2a 0x13fc2114137833a 0x143c113859e827f 0xc8c02d416f8aea) (w 0x84620c8694833b 0x89e27e83af1629 0x2c9a34acbed15c1 0x1c7c3ad898182ca)) (q (w 0x2c9e2688940962b 0x1de260bcab3111d 0x2c543c74ced9296 0x33be05687d8962b) (w 0x1d92678c3010bf5 0x19540774cf38b96 0x33d6347875c81df 0x21ca091c3ad0245)))))) (q (q (q (q (q (w 0x52c5f646958d2a 0x4625f6c87315c2 0x33d43cf41198282 0x305660a86948f3f) (w 0x26ca67ac14b0bf9 0x163c2fe4cf786de 0x5140a780e699f3 0x2d412e8b8299f7)) (q (w 0x15a41264cfd80b6 0x1c9c36286e50eb6 0x26ce1b989b2849b 0x33fe3948ab90e9d) (w 0x24ca553c46f154d 0x1542c7493387f6 0xfdc1a94d0180ae 0xa9c05f4d0387f6))) (q (q (w 0x341e50187349a0b 0x2892684cc190bf9 0x34245cb4d0b849e 0x34360c48c6c9a13) (w 0xba687c7df0baa 0x21a439d4d119a12 0x223c3a386c30e86 0x24043a94869998e)) (q (w 0x1e0c365877f1a27 0x18942ae850106ae 0x42c0b881eb0cd2 0xb8c19c826b058a) (w 0xa220f5ca3f198e 0x27ac40a810f19de 0x1b0c3a087430e76 0x21a451f81eb0e8e)))) (q (q (q (w 0x22a0f5c819198e 0x18444f4c9e91982 0x3d4326864f0c72 0x88408581e7058a) (w 0xb8c125833904d6 0x33be66381fb19a6 0x205408784ff1039 0x1d0c39d841f13d6)) (q (w 0x33bc3a386c30e82 0x2064663886902ee 0x1b9435044ff83f6 0xc0c52c841f0d8a) (w 0x1b1627f888f18b2 0x1b1439d830309fd 0x7ac11282c489ff 0xca20f5c2e319a6))) (q (q (w 0xefc65f42258472 0x18e430889e90473 0x1c407a864d0c9e 0x1b1651f8cc704d6) (w 0x93c4f5881501dd 0x1b0c3a08743030e 0xcdc51f86c50e8e 0x3be40c8869198e)) (q (w 0x1b1666283a70a8d 0x21a639d88790e21 0xd9410849e98ea6 0x329a65fc7470a1a) (w 0x5240a0850d01c6 0x12441b283850712 0x158c16483af0422 0x26465f805b0fbe))))) (q (q (q (q (w 0x16242c385670a5e 0x1f7c2b182c9095a 0x13fa04cc4a7005e 0x26468841418fc2) (w 0x4bc08580ee8133 0xc04194833903d6 0xf9427740ef84d6 0x6842868a350806)) (q (w 0x1d3c097850f033e 0x1da4374876300b6 0xe162b386ab0d8e 0xac41f2c8a70e39) (w 0x14340ed878d0eb2 0x1f441b28389046a 0x6cc0c485670422 0xbc2c482c90386))) (q (q (w 0x232468783850a5e 0x1f7c0fd85630132 0x16242c38493094e 0x336204cc02f1a22) (w 0x2645cb41c3995a 0xe161d38cdc8133 0x33fa04cc4190131 0x13fe3b4872904aa)) (q (w 0x181a04cc0990a61 0x5bc0be850f0fc2 0x1cf42b48553111a 0x1b1c3b487630ed6) (w 0x1c0c5d246078d56 0xea407f8490974b 0x2acc44643a980ae 0x1ba43b1876b0e7a)))) (q (q (q (w 0x1e12559c00d0d8e 0x172c08586d319d2 0xb8c6638339194f 0xc1c0a04cad911e) (w 0xb8c1358cad18b2 0x23843a141419566 0x1d1c37086c30e76 0x2ace559800d0282)) (q (w 0x17f21d4c4ad0751 0x296410b4cad864e 0x1cf42a987e1197f 0x1b1c37487630ed6) (w 0x2c9e593898299df 0x1d1c3a183671215 0x5060a08ab30e92 0x172c447817d01dd))) (q (q (w 0xb842ea85fb106e 0x33bc3ef84750282 0x2c9c61f8493094e 0xbc1d4805b195a) (w 0x124c29881b50132 0xc942fe40ef894e 0x328449c8cf68753 0x223c653826a8bf7)) (q (w 0x17546788339198e 0x33bc41b814105c6 0xea42fd8c3f0926 0xbc23a80ef00aa) (w 0x129c24980990a5e 0x15c60540ef8fbe 0xbc3f480ee8283 0x1fa64b985e081df))))))) (q (q (q (q (q (q (w 0x32b407fc8ed01fe 0x22e459787e89273 0x22e62458ca1164e 0x1dac39e8553197d) (w 0x2ace36386e90ec6 0x7aa597c5cb0eb5 0x172c41b875b0606 0x302e20e826a83d7)) (q (w 0x1d8c39e8c0719de 0x2ac03a4ca783d6 0x1d94559850304ce 0x15440f5873d0e9e) (w 0x22e465382e10bc2 0x122c07581c31272 0x14bc01780ef1826 0x174411240ef8132))) (q (q (w 0x1f7c2fa8983164e 0x1fcc261843e844b 0x5bc3ea8815146a 0x1d942a9856911d6) (w 0x1ba43b1876b0e9e 0x28d600686c70ed2 0x1b4c3c789010eb5 0x2406006879d0e02)) (q (w 0x2ace61f8a350b96 0x124c04c802f044a 0x62463681fb094e 0x3bc29887df05f6) (w 0x1d944c08712844b 0x15a43c64b278e9e 0x2c542e58b26994f 0x32fe6718077195b)))) (q (q (q (w 0x14e2677cc1315c2 0x22342b48a3503fe 0x1da43b585530cee 0xa1c0cf8c5a83ff) (w 0x24041818c5713d6 0x1c0435b87850eb6 0x24060ff85cb0f3a 0x22e449c839d19de)) (q (w 0x994112848b0912 0x264297802f01de 0x24f2077c531036a 0x305c3c2422586de) (w 0x3438086d30e92 0x3432303c6070b96 0x1f7c61f860705f6 0x6d404c8493094e))) (q (q (w 0x122a303c2830a62 0x3bc680860701fe 0x17ec55940ff8132 0x124c25387df03f6) (w 0x3bc680852f005e 0x7fa017c0ff0132 0x99448041eb83d6 0xe741128c1503d6)) (q (w 0xbc245848901d6 0x14c40da852f01fe 0x106404c80ef1a02 0x2662538694805f) (w 0x1c7a077c1650e3d 0x7ae3c780ff8fde 0x1d8c39e8b0b0e25 0x896447874883ff))))) (q (q (q (q (w 0x15a42fdc8c10e51 0xa22303c7690ed6 0x19640c348b98156 0x24e60438ce89203) (w 0x93c19b4a358842 0x122448e84909567 0x17e449986ea923b 0xd2448e4c178bea)) (q (w 0x974482491d889a 0x105448e844e920b 0x316e2e3876098af 0x24415a846711b9) (w 0x313662687a091bb 0x1e92674c58700b5 0x1baa677c56b0ad2 0x33c62fc85f50282))) (q (q (w 0x33a2625c0571895 0x17e42fa86ef064e 0x33de2e38c7e99d3 0x1dbc3948c810e9d) (w 0x230267fc8e919ee 0x33fc5fc4d118aa6 0x2fbe5f78cdc99ff 0x1df265cccb91989)) (q (w 0x34562968cdd98b6 0x1e8267fccff005e 0x33fc6264d178b8e 0x27ee23489fa989b) (w 0x33fe31086190031 0x2d6c0fd8d1986ae 0x124c3ef841f10f2 0x157c58c4d1b8982)))) (q (q (q (w 0xd5c58cc8f9066e 0x954260841f16b6 0x128424f8b189a3b 0x17ea58cc2551a3a) (w 0x2c6417085e10aa2 0x95421e83671a36 0x1ca460485710982 0x1aac37487650d8e)) (q (w 0x30bc3e48a3d186e 0x2c6451e87689633 0x328422e891c9633 0xbc2998b19082a) (w 0x24760178d15189a 0x1f7c4f6821d0bb5 0x25cc5f74c2f8956 0x2fbe2ff85f90bb2))) (q (q (w 0x1d22626c8c10e49 0x29f43c74ca18aa6 0x2fba68ac7430e5e 0x2fbe37583f71846) (w 0x1a4421e84bf0f69 0x22e43dacab311d6 0x176429d848c9567 0x1e7229dc5ff0f8a)) (q (w 0x34763b48d1b8b96 0x306437583f71845 0xbc2ff85f90f8a 0x308c20c896e9847) (w 0x1d424b7c02f0bfe 0x1ab436486ed1566 0x24764b7891c9567 0x25be3b288990e31)))))) (q (q (q (q (q (w 0x16c42188c79085d 0x24742088629094e 0xadc2df402f805e 0x308e08d80968c53) (w 0x250620a894100b5 0x1c4263cc2a90b75 0x5042fe4d1f8606 0x348617188768283)) (q (w 0x17e437985891281 0x1dfa4a0c5f5182e 0x226438849939326 0x172c6494d238e76) (w 0x349e2ff8cf09a4b 0x34a63a088990e2d 0x1ed24b7c96f0e85 0x22e438e86d90d7e))) (q (q (w 0x1c3a3dac8170fde 0x25bc69187b5114e 0x1cf43da874e9a47 0x1cba3dacd2312de) (w 0x11a45f58ab313fe 0x26a417087b5056e 0x4bc0a5853b095a 0xc042b38d270652)) (q (w 0x16ec3e285f9048e 0xbc2ff85b91282 0x17e45f787c48a77 0x17fc29d8ce90bfe) (w 0x23241548cf08a77 0xbc2ff85bb0a76 0x1c4c598874e8a77 0x2fe23dac7650ede)))) (q (q (q (w 0x22643a649418a76 0x34843a64ab38e46 0x1e243b78bef8e46 0x33c622e898699d3) (w 0x1d62691c3c90ac9 0xadc4c84c6998d2 0x30dc674877d1a4f 0x1d7a674c53b005e)) (q (w 0x23a4695c76f114e 0x1c8c4a08ce90f26 0xad44c84d2d8a76 0x1df40178ce91a5a) (w 0x5c06749918a76 0x12241e28343072a 0x21e421e849306ca 0x1cf42608165010a))) (q (q (w 0x171c3b187650e26 0x33a64c8802f0832 0xbc6748d271631 0x23a44a04ce98a76) (w 0x1d3c2b88cea9283 0x25042e387690eca 0x264462d8ce91322 0x264620a8cf09283)) (q (w 0x171c29d89410efa 0x14ee4a089910ec2 0x1e124a0cd0f172d 0x68428749918b96) (w 0x15f42f5457b8af6 0x27ac3e6457d8622 0x33a62b987b28f9b 0x33ae17187cd04d1))))) (q (q (q (q (w 0x33c62ba8b050a1d 0x349e675807f04d5 0x1e1c38286d50d72 0x15d409b46b985c6) (w 0x1b560af84f0826f 0x296435c4d2d8986 0x34be29d87870e96 0x34c60308063067d)) (q (w 0x1b3437a86b10f99 0xb8c135808700fe 0xc1c50f47cd911e 0x180c27585a4943f) (w 0xcf2699c2010412 0x1f4a69ac5a309d6 0x1f5c44087b3026e 0xd610f80349a6f))) (q (q (w 0xe7a224c4491385 0xedc1f149c3876e 0xf8e2538cd8876f 0x22ba654c2c11951) (w 0x54c61e48af881e 0x306660c8b96987b 0x261a66cc50919dd 0x13444954cef8b56)) (q (w 0x22fe24a88be9257 0x30c25e4c40f1791 0xfc6474c3189f6 0x1eee20c87ba991f) (w 0x2ef24eac03f13a9 0x97c1c54bbd80aa 0x70e25381c28717 0x207265bccc7196d)))) (q (q (q (w 0x2ac5eb481d8a0e 0x153a5ebc289015a 0x149402d823f0692 0x210c2fa84db00d6) (w 0x1ae2c084f9156a 0x30c25e4c2b11791 0x158c66a4c3186fa 0x2ef60a98bbc99ab)) (q (w 0x34ba67ecb5319f9 0x34be29d876d04ca 0x19143eb8a1914ad 0xf3c2044d3993d6) (w 0x34ee3f08216879f 0x1c32694cc591a51 0x34f6171887713c6 0x31825bcc52d16f1))) (q (q (w 0x11b42de4c6185c6 0x318469fc2ad16f2 0x31862ff82651a52 0x1704694c9e30e59) (w 0x9ac0be863a9a83 0x35043b8463b84d2 0x30b66168c610bfe 0x1c4421e836717ad)) (q (w 0x205c69086d91a3e 0x205c69f8d3c902f 0x34fc68a48178bfe 0xc0c2fb87550b12) (w 0x205c4b7805b0602 0x30b425a85ff04ca 0x205e69784d709aa 0x33aa4b7c5cb0ef1)))))))) (q (q (q (q (q (q (q (w 0x2d6c35686ed0d92 0x2f5e3a883031172 0x2f5a630cb870a01 0x1b046754bd78b82) (w 0x1a3c45c86dd0d4a 0x1c9a675cb5b0606 0x2f5c6758d4193c6 0x1bbc4b74bd78bfe)) (q (w 0x2f5c2ff89fb00b6 0x1cbc2e0877297af 0x1dca675c5ff0d1e 0x17fc675875513f6) (w 0x135426b881717ae 0x205e6978c2d096a 0x2f5e13285c717dd 0x13940a881471329))) (q (q (w 0x11a400e852d07de 0x2fbc2e3877c97df 0x99440b8a3d17ae 0x181a40bcd2f185a) (w 0x1d3c2a88d3f0dde 0x17fc02d87eb0bb2 0x124c3b284d509ae 0x1d8c25a871310f2)) (q (w 0x29741d78bfa8c0f 0xa744e78bfa97af 0xcac1fa848f164a 0xab420c8bd700b6) (w 0x1ed458c876f09c2 0x21e42498607138e 0x181e3b182650e26 0x2b43dac6310f65)))) (q (q (q (w 0x10fc2b48573138f 0x1d842e087290ffe 0x273e3b286e90d8e 0x273c3a789fb0ec1) (w 0x135c2ff805b0446 0x12d423a85e309aa 0x2f5e0e2874e939f 0x1dbc62d8bef1631)) (q (w 0x99440b8607139e 0x171c3c946079a5e 0x273e2c48990902f 0xc0c5f585c10eed) (w 0x172c3ce86ef0eb2 0x1c742ff805b04ca 0x13543c187691a42 0x181c3b48d1709ae))) (q (q (w 0x21dc39146079a5e 0x2fae29685b89633 0x34bc25a8b5b0d71 0x181e30387870eda) (w 0xa8235cc2ab175d 0x16c23481a7017e 0x2de415685bf0be2 0x170439f41a78a5a)) (q (w 0x1a3c39287eb0e1e 0x1fcc3ea4baf8e76 0x16ec296896e97f7 0x1a3c386496f8566) (w 0x25bc3198b2f0fd6 0x266a386cbaf1192 0x2304397896f8566 0x1e3c2b485530ee6))))) (q (q (q (q (w 0x1c3638687431192 0x1c3452386ef106d 0x12d426a84d70bfe 0x34fc5e08cfc8ddf) (w 0x177241bc5ff18f2 0x14461788f312ba 0x1bbc41b82a90c66 0x135426b85ff0e1a)) (q (w 0x1c8a028c53b096a 0x33745f785c71a56 0x1bbe303853b00a2 0x1bbc303805119ed) (w 0x1bbe3038051102e 0x123a385c70b0e99 0x25bc5f78d0f164a 0x544270805b07ea))) (q (q (w 0x20b420c85c70efa 0x14ec27089610e16 0x6c451c470b80a2 0x13844b0870b147a) (w 0x181c377853b00a2 0x1d842ff896e80a3 0x1dac2b48d108ddf 0x1bbc39485ff1192)) (q (w 0x1dbc2b881c48ddf 0x14ec25a874f0dde 0x28e412287c28ddf 0x135426b805b064a) (w 0x26c4bc470b8a76 0x13843b78961105a 0x1d9439e86ef0e16 0x14629d860700a2)))) (q (q (q (w 0x1d1c2ff88c91a35 0x1443b48d170ed2 0x318c3ad40518c0e 0xbf41c289ec8ddf) (w 0x1f7c2ea866c870b 0x2322385c8c9172e 0x32d43e8470d9282 0x12b42e885d51856)) (q (w 0x181c3a58b971192 0x15459d481780a2 0x178413b838503ca 0x1efc2108493070b) (w 0x1c2c00e8077011a 0x24743f587210ef6 0x1e1c3f587210562 0x1f7c2e889de8f0f))) (q (q (w 0x464247447f88fe 0x16ac4e080e1075e 0x265c5ea848e8233 0x27b455783a70832) (w 0xac408c8ce705fa 0x1efc1134119803a 0x1f9c23f8119011a 0x1c843cf87370f0e)) (q (w 0x1e8c03d875d0fd6 0x1d2c3b6877b0b96 0x46602887910c0e 0x181c3a5870d102d) (w 0x23a408c470d80a2 0x1d2c3b685cb0f46 0x6ca08cc0510c0e 0x6240f281e104ae)))))) (q (q (q (q (q (w 0x1dea1c2c3850fbe 0x2343df8385003a 0x1db438588a70e42 0x229c39043858eba) (w 0x1db43ae83850562 0xe143cf8736870b 0x12d448e870d0eda 0x1e442e587a30232)) (q (w 0x144303874b0eda 0x78411b81b28233 0x46460741e583ca 0x9a2028c0510eda) (w 0x2be444041199272 0x18743678880846f 0xd9c5ae857d099a 0x286c1ac4385887a))) (q (q (w 0x1b3e190819c8c0f 0x181c1b381590ce1 0x152a0acc50d0a1e 0xebc2a742d385a6) (w 0x16240fa84fd0e17 0x1c861d7838c8e1b 0x18a6234852d0c51 0x143a39bca5914c9)) (q (w 0x1a241cf853902e6 0x5ce31280330cd2 0x100c39b84c316b6 0x167c2ce8253049e) (w 0x1d7643e85d88e97 0x12d41768b090bf1 0x59469684f114ca 0xc343f18a648edb)))) (q (q (q (w 0x124c2ee82e112a2 0x1d4c38b89930eda 0x93c3b88b790b82 0x321c2cf859d04a6) (w 0x1abc36587850ad2 0x1db62ff877f0f06 0x1cda3bdc4b51641 0x167c2ce8253049e)) (q (w 0x1c7c35f87878ad2 0x16723c8c82910f2 0x1c7c39bc5690e6e 0x1e4669687908f3f) (w 0x1ab436487870ef1 0x1e1e69687910b82 0x1c44351843b0f3d 0x1f5c30b8b948877))) (q (q (w 0x10ec0428165107a 0x240c129824f1a62 0x10ee0da8b790b82 0x1674129840302e5) (w 0x1bb43bc85690b3e 0x167a3cfc4a1093e 0x1ab43cf47a3849e 0x12842ee82e10876)) (q (w 0x17fc3c38493093e 0x1cdc39a443b94ee 0x94c12782550d4a 0x15a439a47379206) (w 0x1a923c3c9230b3a 0x29923cfc00d11ca 0xbb43cf824d159e 0x1e444fd873705d6))))) (q (q (q (q (w 0x9363c38a771a5a 0x167c352825302e5 0xb845c9856914fa 0x13b424984a10bba) (w 0x1e1c201840500ca 0x1cac53e877882e7 0x17fc21d8173049a 0x1fbc3bd87ea82e7)) (q (w 0x17043ac871d049b 0x10ee3bb85ff16f2 0x1e7421d8a7d0e65 0x5ce3b682c102e6) (w 0x177453282e10371 0x93c43c84930942 0x5942cf859d04a6 0x2de42e087550e32))) (q (q (w 0x1e3c65387731a2a 0x17fc0b986b10d9a 0x294c2a884750eda 0x16bc02885ff0eba) (w 0x20e041842082e7 0x29920dccd2d14ca 0x6e42508cb7061a 0x1674129824f0806)) (q (w 0x1cec3878ba51436 0x1b0c3a48b790b82 0x3134381873f0d4e 0x5cc38187430e82) (w 0x1d7452985510582 0x5ce2d780510bfe 0x1d4c0dcc2610c55 0x13042e18785038a)))) (q (q (q (w 0x1dfc3c187890ae2 0x10ee0b985af00a2 0x1aec3d285530e95 0x336453d8a1b14ee) (w 0x2d6c35b83848e6f 0x29ec39b84c10b86 0x1d7a39bca7719b2 0x1c8c58580a50372)) (q (w 0x167427388788e97 0x6fc58586a28edb 0x15c45ad89f5070a 0x1cdc314874b0982) (w 0x16bc02882c108ea 0x6fe21d8a7702e6 0x2d6c4fa86ad0709 0x6fc3be84c10ae2))) (q (q (w 0x6fe21d8a7702e6 0x23e450d855f0f81 0x314427a46a396b6 0x29bc32285950fae) (w 0x1a8c2ba857311f2 0x1782351ca7716b6 0x13ac19f82e11992 0x95447c85a30aa2)) (q (w 0x1e1e65787d68e97 0x130c3a585750f69 0x1cdc29b86a3097e 0x11d435d87090e72) (w 0x1b72351ca770582 0x27d41c2473794f2 0x13042b88b5b0e97 0x29dc0df88290d46))))))) (q (q (q (q (q (q (w 0x10ec0b985af00a2 0x2940dc8758837f 0x1e74314871d1616 0x16bc02887770b86) (w 0xccc2d140a58f42 0x157c53246a38bd6 0x17ac2d188c10622 0x1e4612a84c1099a)) (q (w 0xcbc3cfc15f09e9 0x15dc281855f0b2a 0x1ad45ae87910af2 0x1e842608b5b0da2) (w 0x6fc05287330306 0x1e3a052c43b02e6 0x6e43aa41bf8b86 0x170c0e2878f0f23))) (q (q (w 0x1e4c2b885af00a2 0xc4419e48178f1a 0x13ac2af8a65105b 0x1ac450685a30b3e) (w 0x15c450d86cd0dea 0x1e4c26284c70f1a 0x1c6457f876c906f 0x128417684f70c52)) (q (w 0x1e342b8883702c6 0x1db63c98773102e 0x345439787ff0f21 0x10ec2d780510eda) (w 0x1e340b987930ae2 0x1a8c27a40a5814a 0x1ecc6588a0c8877 0x93c21d84c7098a)))) (q (q (q (w 0x58427846a38b46 0x13045ad838482c3 0x1d0c3a0874d1476 0x1b8436186a70e8e) (w 0x17e2052c173014a 0xa6a0b9c4d70646 0x193c07b438584c2 0xc2c127833c81ef)) (q (w 0x17841708b8c8edb 0x154424984ed0f23 0x8b611681f8902f 0x178241bc2eb14c9) (w 0xcf417084ed0b42 0xb6a2d0c493066e 0x3ec1c5483d890a 0x18aa43ec2f30082))) (q (q (w 0x273427248e584be 0x14447280a4923b 0x247424448e58b5e 0xf4c1e480fd0832) (w 0x1f7c43e838b0c2a 0xbd412f8be50312 0x328a43ec5af00a2 0xb7401f803b196a)) (q (w 0x17aa48ec25f0716 0x120c0ae49418ad6 0x31d40c5821d0c2a 0x97c43e891d01f6) (w 0x14405282f511ca 0x300c3be44838b5e 0x309c6118bef10fb 0x9ec0c487df0716))))) (q (q (q (q (w 0xbd412f82b317ca 0x23942d78051014a 0x124c46d88f292bb 0x2f740c5821d0c2a) (w 0xbd448e80fb18ea 0x16bc02880a504be 0x21f2479c8e512ba 0x28cc2da85b30732)) (q (w 0x258446d869c92c3 0x23cc19680590812 0x18542ed849317ba 0x62c4c6803f043a) (w 0x3f407d8c75196a 0x120c1a6895d123a 0x144052825f05ea 0x31d2241c8e50b5e))) (q (q (w 0x176c2ee8973185e 0x120c12f82f50bfe 0x23942d78051014a 0xe7c1db880e80a3) (w 0xe7e4dd8cb4814b 0x245a241c83d1875 0x2a6a407c22719ae 0xebc40787bf0ba2)) (q (w 0x18ae028862b082a 0x18ac407ca530eb9 0x20f622e8bea8c57 0x98405c82af16ed) (w 0x23ce1e9836291cb 0x122211dc23b03c5 0x257620a844d0692 0x113c1a48a8d0921)))) (q (q (q (w 0x2a2a4b0c415089a 0x264e64e85e10746 0x266e4a085c31915 0xadc42d852d1805) (w 0x154c3ad49bb80a2 0x17841eb8a8a9383 0x14b44dd877c939b 0x18ac02882b710b6)) (q (w 0x249e18789269377 0x1d4449384b51335 0x29f439349278efa 0x1cd24efc73b0eb6) (w 0x277c2e1879d0ffe 0x28e615a89df8ad6 0x62c240821d0c29 0x97c17a8279123a))) (q (q (w 0x24764728a3913be 0x1ce43d28cd91a21 0x261c48e89df8f42 0x10544dd88e5124e) (w 0x1bfa472c62b00a2 0x1a4a37fc2610636 0x98415686ff1936 0x25244a6469380a2)) (q (w 0x143c3ce491d882a 0xe140c885c30ad6 0xd1c1cb49278636 0xf3c1a383929293) (w 0x249c4a485b30eba 0x7c20a894d1806 0x277c0288c9b099e 0x1a4c48e81ed0896)))))) (q (q (q (q (q (w 0x18ac0288415129a 0x2d143a3469391ca 0x247635a86fd0e3a 0x266c3d08cd90a19) (w 0x134c05e845106ca 0x23943498961096a 0x1a4e3158051082a 0x12241ff84ab0819)) (q (w 0x249e460872a91cb 0x117443e49498aa6 0x18ae31580510d26 0xab44c4469399ba) (w 0x277e47c87289377 0x32142a887c9147a 0x133c48284fd075e 0x11744dd862b0a76))) (q (q (w 0x2fe402884150d26 0xb2465c47c98c56 0x15441aa8cb89473 0x216a51dc5030a0a) (w 0x294e2968a47856e 0x29be62785c717ad 0x2ace3b78a2f1565 0x11744198a5314de)) (q (w 0x14ec25a80510d26 0x216a349c7c90c56 0x12d4537485b856a 0x31fc3e4862b0a76) (w 0x18ae34987c90c56 0xe641cb83cb0811 0x105460884908797 0x1f2666f82dc8d27)))) (q (q (q (w 0x1f62529c45d1311 0x29be35b86d30e02 0x1bac40183f70d25 0x203c2fc8173063e) (w 0x14ec26885ff0f8a 0x146028862b09a2 0x14ee02a80570e41 0xf5a349c1ef184d)) (q (w 0xbd42ee46eb8746 0x1bfe15686fe9007 0xfec290480f80b6 0x25340d74b098a3e) (w 0x2d763ef8ca51677 0x2e361fb83f30a39 0x2e5629086e30a39 0x1224245834901fa))) (q (q (w 0x14a45e0c419175f 0x245e3df891697af 0x16425eec5530ef1 0xd24242851d0ff2) (w 0x245c43e4be58fbe 0x12b43ef8ca50b5a 0x14427d805117ae 0x26de15689b697df)) (q (w 0x2cac3fd85630bc1 0x323424647fb8b5a 0x2f642b083a70bc2 0x78a246c7fb0b56) (w 0x1421c3c5bf070e 0x7cc24147fb97ae 0x2a2c3ef84ad0f7e 0x6a41c644838956))))) (q (q (q (q (w 0x120c1b88be50a42 0x2fbc02885290ff6 0x21f23fdc05109f6 0x149c5e0448d891a) (w 0x3002246c051091a 0x12143fc8bc18b22 0x1f7c652848306a6 0x1234241887c890b)) (q (w 0x149c1b8863697af 0x32944a685ad17ae 0x1fec028848d0fbe 0x1642246c05109f6) (w 0x1486290851d048a 0x15c20c87db0911 0x1fee246859180b2 0x340c1bd87db11c9))) (q (q (w 0x12ac3ef8363194a 0x2396028805900ae 0x1d6a5ebc48d0ff6 0x170c3c78c8b01fe) (w 0x3fc20f878881ff 0x2f544ca87bb06aa 0x5a465289b70922 0x2e3425687df16ba)) (q (w 0x149c03685831612 0x123402c805717ae 0x13ec3fd849300a2 0xdf460840ff80a2) (w 0x122c27d848d929a 0x121429047bb882a 0x2534246837d183a 0x121627d84150906)))) (q (q (q (w 0x113422e84fb11c9 0x1eec20a848506fe 0x14207fc05101fe 0xdec3dc448589f6) (w 0x1ee61a48b94891b 0x124448b83490a41 0x16b45d782d1095a 0x90c29247bb8832)) (q (w 0x245c1a48bc1048e 0xb442458491095a 0x10643dd85ad129a 0x14427d80ff00a2) (w 0x1eee4ff873885a3 0xb4420c8c5d0b59 0x2cea07fc48501fe 0xff428e85290832))) (q (q (w 0x14402c8c8907f2 0x8b416f42d181fe 0x13941be8b94845b 0x1fee1d1848e890b) (w 0x264c1a983d31625 0x23960288481090e 0xb6c3ef87fb1515 0x30c464b88e50ff2)) (q (w 0x121402d84e506fa 0x21f2242c05101fe 0xb44028852106e2 0x120e24188308a43) (w 0x120c290852710f9 0x3fc24280fd02a6 0x3fe20c805105a2 0xb461fc83fd0a39))))))))) (q (q (q (q (q (q (q (q (w 0x3fa241c43d0ea9 0x147207fc05109f6 0x1022242c58b06f6 0x162c3e24521879a) (w 0x22f23fdc05101fe 0x1fec02d48318642 0x1fee02880ff1062 0x26fa090c12102d1)) (q (w 0x2a92472c58d06e2 0x1442ff805b0642 0x1fee07f87fb09aa 0x1a621c3c2b3070d) (w 0x17fc5524917856a 0x1cac0c1873e9327 0x2c4e27d851e9613 0x3fc3fd85ff02e5))) (q (q (w 0x10641d7886a82e7 0x1ee65c687b88ff7 0x6ac15686e712e9 0x16162c28b688dcf) (w 0x2faa59dc4d51081 0x2d5c21a4b5d88c6 0x129c5f185dd144e 0x289c1f14b578822)) (q (w 0x24d2513cb5708ce 0x17cc0a5849106a2 0xacc6654b698652 0x2af62338abc971b) (w 0x8ea5e0c4631065 0x271211dc05b0dc6 0x13f40914bd584c6 0xa8a091c4d50b0e)))) (q (q (q (w 0xd041e54bd7964a 0x2f960b2871297b3 0x16a513c5ff144d 0x2b342c58517173e) (w 0x313453e872a8a2f 0xc945754acd8ef2 0x2fae2c58140973f 0x52c2488349137d)) (q (w 0x83c16e4bef8bfa 0xbc612f8bf105e2 0x1f9a4a1c94300b5 0x2e524a1c9430b1a) (w 0x135426b834109f6 0x13ec242838c9803 0x48c3f38720871b 0xebc5f941238e1a))) (q (q (w 0x304660c8bce981f 0x1f6260ecd1f0e25 0x10140af81630d92 0x13bc27888c107be) (w 0xf7e40d872b13ea 0xf7c39581811119 0x23e439f43df8ef2 0x1a2c17586108e57)) (q (w 0x19dc17683bf0946 0x1b7439a872517a2 0xf7c20d872b0d4a 0x27340d4855107bf) (w 0x88c27d87b90a3e 0x102c25a85ed00b6 0x135c20884751286 0x129c40484a709aa))))) (q (q (q (q (w 0x1f6a251ca270822 0x122c244868b81fa 0x20c420884a70d4b 0x13ec24244a38946) (w 0x3004251448580b6 0x20c41a1838c8e57 0xd621c6c4a30e56 0x14042ad86210cea)) (q (w 0x1cfc5e882ed0ef2 0xecc4fa88190836 0x154412482570aca 0x123c2d689cd05aa) (w 0x12d427d8c470692 0x14d40d4858d0816 0xc842538809071a 0x95e3f38a270822))) (q (q (w 0xd041a38c470fcd 0xe34513853504ae 0x3f4253848a84af 0x104427d848d00b6) (w 0x22da1c6c2571062 0x10441c684a38686 0xb54124425784ae 0x13ec1a9848f0a32)) (q (w 0x13ec246805a8493 0x48e091825685ab 0x10441a08349166d 0x13ec0918a271922) (w 0xe362a9859c84af 0x95e25382570fcd 0x2e543dc8341166d 0x135c26a81230822)))) (q (q (q (w 0x2c4a12bc4fb04ae 0x95a246c58d0352 0x145c49a4257894e 0x11c406f85fd0a26) (w 0x48c1f18ae317da 0x95c24483431012 0x17f2289ca270822 0x129c289451797da)) (q (w 0x13ec1a48ae48a27 0x14660a583270922 0x32842f082e104d5 0x98c3d68acd0aa2) (w 0x159c27d83490b5a 0x2b8c04c807717de 0x202420884890686 0x48c20884890686))) (q (q (w 0x129c513851304ae 0x48c12b8c108a27 0x20c434541238a26 0x1044268848b0912) (w 0x144e268851684af 0x144c28a8c711829 0x1224245834304ae 0x129c09184d10822)) (q (w 0x16c2538c9e84af 0x144e26888310fe2 0x162c27d84a7175d 0x95c26884110a26) (w 0xdf441242578246 0x12241a186950292 0x1344208848b04ae 0x102091c4a70246)))))) (q (q (q (q (q (w 0xd4c24383a30ff2 0xf8c238808f0fce 0xe04513841115c6 0x95e09184d109aa) (w 0x3ec1aa88111505 0x95e61e825717a6 0xf7a289ca150bb9 0x5dc2f0855103ca)) (q (w 0x1cfc135826d05c2 0x16a414e88090a5e 0x3742178471175a 0x10bc03b847101be) (w 0x12d4208847515c2 0x88c5138c3d09a2 0xd1c09182570fce 0x9ac39f425784ae))) (q (q (w 0x95a136c5dd05c2 0xb8c5e84257894e 0xf7e40487610e7e 0x95c2688a270822) (w 0x23b43f489ca8a2f 0x1a2e4b98a7e8ceb 0x1cae2ec85dd17c6 0x145c33ac67517a5)) (q (w 0x95e253825709ae 0x159c11d8bdd1599 0x15402c852f0bfa 0x25406f80dd0642) (w 0x46c1908693131a 0x289c57183e30d2a 0xd0c02a848b0246 0x37620882570912)))) (q (q (q (w 0xb3616688010bc1 0x95c06e84110d49 0x145c1a183de8a2f 0x289c20882570912) (w 0x2c3c1a1809887bf 0x52402d8a8d07ee 0xf7c4ae845508b6 0x95c24483490916)) (q (w 0x37625380dd0822 0x1f9a12bc18903bd 0x205430e43df8e1a 0x29b4520808b0c6a) (w 0xb8c1118a1f04d6 0x1dcc39f876100b6 0x3143bb86c90dda 0x129c64184710836))) (q (q (w 0x135426b83df075e 0x289c09184b509a2 0xa9c14e451781ba 0x16a40278c408d2b) (w 0x15440bb8547184a 0x320c23885011476 0x20241aa834317e6 0x10442f683df0a2e)) (q (w 0x289c268812301ba 0x2b8a027c4a70816 0x474093848f0686 0x13c2ec85dd0f7e) (w 0x13e06e8411094e 0x372091c3550421 0x1fe2027c04f19a2 0x3761ae8bf50386))))) (q (q (q (q (w 0xd841e481c3091d 0x37402745178822 0x26043ac40dd8642 0x208a23ec47d0f1a) (w 0x15a43ea859f0402 0x1eb642987108d4b 0x186c32c801b0d4a 0x140428183590cf2)) (q (w 0x6d447e447d88fa 0x2c54281847d02ee 0xecc27d898f00ee 0x8f402082a30b5a) (w 0x20bc0b38b2503de 0x338c12f898d05ea 0x15444b980dd04ca 0x13c51384110836))) (q (q (w 0x2fd206ec32109a2 0x2a2c17b82f906c2 0x37402786150bc2 0x10bc59f8ae081bb) (w 0x13ec2d641678822 0x37606e87e683df 0x11f6298801f0729 0x2b840b381270fd1)) (q (w 0x37426b8675009e 0x186e1b8835282cf 0x13ba32cc52b11c9 0x220a1dcc3bf0772) (w 0x2b845f98cbf04ba 0x13c0b380dd09a2 0x376027835d0822 0x3720b3c4fb0c35)))) (q (q (q (w 0x87c2b240dd894e 0x2f8c2ec85dd0a2e 0xf844e143bf894e 0x122c60981c287c3) (w 0x3740278411094e 0x5bc0f485388387 0xc843ed45178ad2 0x3f4691821305ae)) (q (w 0x122c17a86150912 0x70c208825f094e 0x1a4c57e461b81ba 0x1a4e1908cda8ceb) (w 0x33d2251c4110945 0x37425147b99a02 0x16b412e8cac8947 0x13c53587ab09f6))) (q (q (w 0x10442538ae300ee 0x129c24580990f72 0x70c30d80dd0822 0xf7c60740998946) (w 0x26420884a715c6 0x70e1928bb681bb 0x26606e8b970131 0x26206ec03513a1)) (q (w 0x13e027835d094e 0x1b8204cc8510e25 0x5f434843df8e6e 0x186e00e81de8947) (w 0x17f239bc4651509 0x22440ef47ab8646 0x1dcc3f587148fb7 0x75c0ec8be90906))))))) (q (q (q (q (q (q (w 0xd4c061824906ca 0xf4c27d894d03de 0x10429a852f1a46 0x11ac19084d7096a) (w 0x9220ecc4d1009e 0x8643498363090e 0x764297803f0ff2 0x174c20c804f12e6)) (q (w 0x2f6a0ecc3210bee 0x102c0ec82c90dd6 0x1de4584888c83b3 0xd4a0ecc1d9091a) (w 0x16b416585e111e6 0x13541c0804f090e 0x15945ed424989a2 0x123c19087f90746))) (q (q (w 0x29428b42498492 0x1404281817d0ee6 0x198c16085e10aa2 0x156c2ac88810d0a) (w 0xd1c37540a59036 0x2d6c0528a8b0ba6 0x1cfc3bc87770ee2 0x13c25a84750dda)) (q (w 0x76419085f70816 0x12043fc40a589a2 0x29412442cb8fbe 0xc8416581d90832) (w 0x14e41f08500814b 0x7a4124c55303b3 0x2d6c44086630d0a 0x1dc4583881b0ab6)))) (q (q (q (w 0x1cfc3bc850f0a1a 0x2a2c3bb83b30dda 0xb0423a85dd05c2 0x159c2f6858d0596) (w 0x12d40278321014a 0x1a2c2ec40a58446 0x28d428143638bba 0x1dc42a9873f0d92)) (q (w 0xe0661f89f50ef2 0xb6a052c0a519d9 0x121c1d1823d1516 0x16a41b881670a4a) (w 0x10640f743a38832 0x30fc1aa83a307c3 0x2942c68321009e 0x29f432c872c8817))) (q (q (w 0x7ba235c7850e82 0x10642c683550746 0x14121d1c6770642 0x10760c188d9083a) (w 0x1cd4243c52b15e9 0x1d2421e8365083a 0x102c23583a30f1e 0x12d4268858d014a)) (q (w 0x172c38343a3809e 0x10f4679440b911a 0x14ac0d4852306ca 0x3384135441d8816) (w 0x5f40c289eb1102 0x1dac1128a5905c6 0x10740c2c6b70da6 0x27d42c6846b12aa))))) (q (q (q (q (w 0x29402784d1096a 0x5f40ac40a58746 0x23e444686770ad2 0x1b2c3bf87830aa6) (w 0x7a42b681d88747 0x2a43318685084a 0x24e452c86a11102 0xb0453b843d087e)) (q (w 0x141c2ac855b0cee 0x766446817d0aa6 0x100c440867b06d1 0x329c485838d16b6) (w 0x156428381d90f1a 0xe8c20ec5530ab6 0x27ac3e0442593ea 0x11ae35b8a590c8a))) (q (q (w 0x27d42f184250f0a 0x2a43e944258582 0x94c5068bab1102 0x14345ad8367087e) (w 0x1d0c5d2850f1436 0x1a9c3818ca10e8e 0x10943a087490d86 0x145e111848d93ea)) (q (w 0x197405581a30fa9 0x172c50c86a10ed2 0x29dc21f8a3514b2 0x24e4505465982fa) (w 0x141c32c86cd0eca 0x223433b8a7d0ab6 0x19664fa83a30aa6 0x27d432c81850f09)))) (q (q (q (w 0x88c28b818592aa 0x4e424f82368cb3 0x18bc313804d1a5a 0x19764c88762846f) (w 0x28643eb83bb09dd 0x12d423a86588d17 0x29626880a5009e 0x121f0c25f07c1)) (q (w 0xc0c05582871756 0x1d4c12e8aea800b 0x1b2c357809b000a 0x1bac19287528dd7) (w 0xd6433c843f000a 0x1abc2a986770772 0x13443bf87630d96 0x2992002c04f096a))) (q (q (w 0x1af449181810152 0x15643b084870e52 0x121e111888d0aa6 0x121a375c25d173d) (w 0x20a42c68b5b0b96 0x10fc21e836514ee 0xf8400284b513ea 0xf842688cf3014a)) (q (w 0x6445df4005814a 0x1bac3ad8303050e 0x10f421f83650136 0x12d4002878f0ed6) (w 0x2941f0858d09a2 0xf86129860e800b 0x23042cf8bab0fe6 0x20542a985690faa)))))) (q (q (q (q (q (w 0x1dc421f8b5b0ab2 0x27d43bb87791036 0x19e41298900890f 0x181c460859f1756) (w 0x223433b85690faa 0x181e3c287830aa6 0x37c06d83cf0725 0x9e42f080fb012e)) (q (w 0xbd441782cb0376 0xc8412f84d5009e 0x37e40a8bfa81b7 0x1d3a06dc0db0149) (w 0x37e2e5876901be 0x14c4237801f072d 0xc9414e81c3054e 0xd5406d80df04ba))) (q (q (w 0x27d4446867702ee 0xd944148223090e 0x181c21f809b087a 0x134425a80a504ca) (w 0x140a06dc005009e 0x1a442af817b82f6 0xb2e05680ab1a6e 0x14c4237801f0795)) (q (w 0xc9414e8b53054e 0x27ac165875b04ba 0x36c3ce8b5b102a 0x10fc53b83650136) (w 0x121c3038829087a 0x294132822309aa 0x12d400284d113ea 0x94c5ba40a5809e)))) (q (q (q (w 0x154c201859f06d2 0x2d6c485838d1436 0x1ac43bf878f194e 0x12d44fa80a50f1a) (w 0x162688005009e 0x29dc21e8adb0c59 0xcba052c43f015a 0x127c4b38c5f040e)) (q (w 0x5940518255037a 0x1c743998b5b11ae 0x70c15381910faa 0x974192829d0546) (w 0x36e21f809b0446 0x70e154825d1695 0x13c00281730cb9 0x1fac3148712872f))) (q (q (w 0x1d9425a81a70e9e 0x69e39e855313be 0x69a1e7cd410e75 0x30320d3c94b0b96) (w 0x12d44a589170b96 0x135c0b981a70386 0x13c02884d109aa 0xc044c941a7800a)) (q (w 0x121e12a82e3066e 0x1cd469086290e3d 0x121e3b58749090e 0x121c0e189170ddd) (w 0x12d40d3878f0ef2 0x140b9805109a2 0x1d02002c397009e 0x1d920d3c7631a52))))) (q (q (q (q (w 0x278c39741c3887a 0x2a643bf43978e86 0x135602784d1090f 0x6443a98c59050d) (w 0x13e42c48b351496 0x135c1b284d489af 0x13c002870d0ec6 0x1ca46048aba89ab)) (q (w 0x135c4ad83ce89af 0x2cd411e870a8c1f 0x162425a843d06ca 0x299233cc00509f2) (w 0x169444e86eb85ca 0x28e412a89ff0aa2 0x14ac1c183970e5e 0x64459a851f0ee6))) (q (q (w 0x1ac427c8303050e 0x262a1c1c4d10d9a 0x1dcc29583971836 0xe0c3aa81ad0a3e) (w 0x11fc33c876516b6 0x1c3411184b5156a 0x1427c84d10b12 0x70c1c18482835b)) (q (w 0xd9408384ad087a 0x90c11f8b35127e 0x88c25a81ad064a 0x13e426885890e1a) (w 0x10f20d6c4d5000a 0x67c05580ad0d22 0x1d4c62c82870512 0x128a11fc6f10d5e)))) (q (q (q (w 0x223c1358a211482 0x1bc4357874105c6 0x1d8c11f88e9090e 0x88c268877f0e1a) (w 0x6b43c1804f096a 0x271a1c1c005009e 0x1d3c21e843f06ce 0xe5e36387690eca)) (q (w 0x2be451285730a19 0x2dba243c3031442 0x140c2808a3f0772 0x128c23f8b868947) (w 0x121c3a188c90a1a 0x1a3c1438b5b033e 0x1e3435886cd0606 0x27d41cb843d0906))) (q (q (w 0x88c00285370e1a 0x11d42f184b509a2 0x29845838afa890f 0x167226ac01505c6) (w 0x1544052840307ce 0x1d1c464847f0d8a 0xc0c14380ab09aa 0x20a42c482230eb2)) (q (w 0x1512052c4b5087e 0x21dc1358a211482 0x19e621f873b05c6 0x1b142a881230a01) (w 0x238433c88c908fe 0x162441480a506ce 0x14dc38689f5072e 0x12d42688223000a)))))))) (q (q (q (q (q (q (w 0xd9400a84750bc6 0x1b142a884a2814b 0x1f343a188c908fe 0xc0c3478287033e) (w 0x1e34358875516b6 0x27d41cb8589014a 0x88c00285370e1a 0x11d42f184b509a2)) (q (w 0xd9c11b40a5890e 0x70c39e843f16b6 0x1aac36387690eca 0x14dc11185e308ea) (w 0x23a425a870d13ea 0x13440d68383014a 0xb8c69341c3800a 0x1b3411bc74316b6))) (q (q (w 0x11fe4fa843d0d62 0x1ccc20183e71405 0x1c7452086b90a8a 0xb8c6908a2104d6) (w 0x5414182230e8e 0x108a243c43f0136 0x3132091ca410246 0x1c3c2cd85990d72)) (q (w 0xc1c05184f5067a 0xcfa251c09b02be 0x127c50c8a0d05ca 0x1ecc2a288d702ca) (w 0x1ae451084a28d73 0x48c5ad82830446 0x20a421f848706ce 0xd9400a832513ea)))) (q (q (q (w 0x48c35882368247 0x13444fa847f002a 0x1405288e9096a 0x2961c181ad0386) (w 0x48e1b388e10cf1 0x1600284fd0149 0x2963bf823f0ec5 0x10f440a82cb087d)) (q (w 0x190457c868a835b 0xd9c2a280af060a 0x9ac21f843d00fe 0x2d6c1718a1f10ee) (w 0x1600287e68387 0x21aa11bc2550031 0x149411fc4190692 0xb943eb42cb89f6))) (q (q (w 0x1f5c69989528707 0xb9419b447f93d6 0x121e6638a0d0fae 0xb9419b81fd0589) (w 0x331c23f87b283fb 0x130c4148a77021e 0x43c243447f897e 0xb2a251c9eb090f)) (q (w 0x22f412180551062 0x181a268c58d000a 0x2b72212c439084a 0x11d4212454586ce) (w 0x1344027870d0446 0x2944e783a8884b 0x1e0c3b184390446 0x1094268804f000a))))) (q (q (q (q (w 0x5f40ac8500814b 0x181c446855314fa 0x1e142b486cb0de2 0x1a4c3ef41598f06) (w 0x1c340ac44258cea 0x1906111804f09a2 0x1d4a33ac3c51789 0x5642c483a911c2)) (q (w 0x88c36587830d5e 0x1405284bf0de2 0x13c26886410ec6 0x145e21c8516814b) (w 0x12fc2ad8a590fb1 0x19063ce87470986 0x19e619080050bf9 0x1bf43ce85590c81))) (q (q (w 0x34e469981868c83 0x2ffc475868b911a 0x1cea35cca7b1052 0x1ecc32b86b91a72) (w 0x29dc4148a7b009a 0x29dc32088150986 0x34e43d946b99052 0x1c043a484c30d8b)) (q (w 0x14c41e589488e07 0x2fc62480d901aa 0x1ae4130805d0546 0x205428683650e06) (w 0x9044c685170c82 0x29dc33c85670dc6 0x15402c84751052 0x10e4268804f0446)))) (q (q (q (w 0x35605283210e1a 0x145e12f82f50849 0x1ecc2e58d390e79 0x20a411186590986) (w 0x15a453d881514ee 0x36c06f46798872 0x15a453d8829087e 0x230435281a281b7)) (q (w 0x198444685531756 0x36c261804d0cae 0x1f5453d867904ca 0x205453b82230ad2) (w 0x134406a84751a3a 0x196206dc0a5009e 0x29dc41482230e06 0x26b206fc439102a))) (q (q (w 0x1d6c1d4832504ba 0x10fc5ad81ad0136 0x20a4111805500b2 0x128a0d6c70114ee) (w 0x20a43ad84a38606 0xa6c68282a28cb3 0x1b8c192867984ba 0x130c3d986590752)) (q (w 0x1dac4f580df035a 0x347440a80db0e02 0x15402c800508ea 0x29406a8a770446) (w 0x36e268804f0872 0x22e423f84d50879 0x1d643a3830312b6 0x48c1cb40df8ed2)))))) (q (q (q (q (w 0x29dc21c89f5087a 0x1b14251873a8247 0x20a402687b30c4e 0x6b625f84c314ee) (w 0x1b8437288970dd1 0x37c09181ad00c2 0x121c3d941239052 0xac40f141ad9052)) (q (w 0x1ddc399824b003a 0x100c1f38a030b46 0x2b423f843d035a 0x256c144871d0322) (w 0x1d644f58303114e 0x11fe53b86fd0ed2 0x1c9c158801d03c9 0x100451d81770d7a))) (q (q (w 0x2a427a84930e22 0x28e0af8d2d0146 0xd5439384011015 0x157c280868d0b4a) (w 0x28c3d98a0d0fae 0xd9c470875113d6 0x10f45ad839706ca 0x29dc414802f087e)) (q (w 0x142c483a90a6e 0x13c21c84d1014a 0x28e23a85e30446 0x27ac2fe83010359) (w 0x130c25f804d0c4e 0x48c23f8a770146 0x16241d485e30a6e 0x354002802f01b6)))) (q (q (q (w 0x11d411184d1014a 0x13dc1818bc68147 0x29ec37286e90b4a 0x28c032806100c6) (w 0x1406d85890752 0x19040ec40a381aa 0x20a437e879d0e8e 0x82c43f40a594ee)) (q (w 0x3564148ad51102 0xd9402a893d0ee1 0xcfa06dc5690a1a 0x6d458383b307c2) (w 0xb8454581650fc6 0x1740688717057e 0x26c06d82830172 0x143428783650886))) (q (q (w 0x260c2b486e30482 0x1e0c3c28741082a 0x16435786f10efe 0x1c34051822300aa) (w 0x1428b88310642 0x29c53240db809e 0x286c35088810806 0x223433b855b071a)) (q (w 0x296436886fd0d6a 0x29e3ce82230eb2 0x26c05c8b0b0e39 0x1b8c05382610546) (w 0x1e343a389830ace 0x1c34051805500b2 0x1428b88310642 0xa781b6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17114587355),(12,1188976692656635928),(13,17717067785),(15,11275534473),(16,13423018121),(17,13423149193),(23,1049465171914481850),(25,15089778950057228369924),(26,15906611389),(27,1044962122310475815),(28,33538124881958),(32,13691617436),(38,14942214005766452543494),(39,17114554581),(40,136904634491092),(41,968374537346662553),(45,13825851550),(46,1148520721666203814),(51,124259244089522),(52,193141617416390632146481496068),(53,1153061708111864023),(54,71939646596776409353797790),(57,51682885197843),(61,17181794485),(65,50583239368729),(68,10182836931263069331474),(69,10182981046451145187346),(76,837753097601630256),(81,1148554259119595607),(82,4746653356196485508397205608374318),(83,9408956490708533239910),(87,10256632915856673923090),(88,10256777031044749778965),(89,8781708641010212880551),(101,14765490212),(104,1148521271623344298),(106,1747443389764706320),(109,9408956490708533239892),(110,8744752085973725454484),(111,4665414777547264438717289609936900),(118,970578542513086570893582401542),(119,128653061865505),(120,65300049485935021899069287887097872388),(123,14757800614821955338267),(127,1144051209248342203),(135,5704761373),(140,25692219587738157990412294),(144,828761849185181854),(146,65289853400927223747420313),(149,995395035397914781),(155,6912598051),(159,59929088270356),(160,9408911456362869244086),(172,8634112170964437073966),(174,124258908332213),(176,51683220758553),(179,1040446976201138372),(180,10805821596),(181,10805821592),(182,10805805208),(183,7248601135),(185,136903896236219),(189,7248125987),(191,14462675234789779685392),(194,579425459516347138765688127534),(195,10773132750418941878306),(206,1148531167496462510),(209,10846928735012546469922),(210,10847144907794660253730),(211,954865387664900180),(214,1724197957928398740039163722203142),(220,129207314636983),(221,102816485245076),(223,128657222787158),(225,17115717207660793806938369860877467652),(226,69826371108919),(232,65289669010055928265121957),(233,8597029514596345782420),(236,3793075543464347007393918110515216),(245,8634040080386325200951),(246,124809067028630),(247,15503868082),(254,34088820252698),(255,7822257255749788319766),(258,7315374125),(264,129207314727108),(267,32644133314793692962357254),(274,1053941275965218852),(275,129758144463067),(278,8633932013241554550938),(282,1450155),(283,145138286624792),(284,761933),(285,72241877939066984071413896),(287,999919527155679390),(292,12175346543437227286570),(294,1153061698178310169),(296,3020234790),(299,70124376051731828506411144),(300,11879694508),(301,11879694504),(310,1153042464309149716),(318,824258248953856148),(329,71939609680754869964038323),(330,981904030073552986),(331,1017928976788938903),(356,129758010237125),(357,71939609662752015990964382),(358,8117481725972373012635),(360,1044962122311393487),(361,71939794188730202729177243),(362,8523382165834082664606),(372,32439150026777),(376,7527113854721228750996),(377,112162871140533),(395,1058470172212977850),(396,122106156644342787438133278),(407,569483248557709473859642834972),(413,15705112667),(428,178126521466949),(433,1153050162232770740),(436,179226167328839),(437,179227241070663),(448,8634031099580315844700),(449,118779765956988535008526340),(450,855786745887121574),(451,616564264678144458866598158502),(453,8633923006042501120154),(454,7382851664),(455,1153051812507123899),(461,188185324230183448801647394820),(463,1053941830285353125),(465,569517103424525727710467964944),(468,1148548761762848943),(475,1486240109874995269),(476,6308864069),(477,5704917069),(479,1153050162165883081),(480,7382605893),(482,1712331),(485,8560262140983932141704),(487,819754099502702646),(495,12080971793),(497,120411020501188),(498,8486186877130686029879),(500,7449796687),(502,8560262139884420497544),(503,8560293671679284551816),(516,14027440332),(517,102265856548917),(518,14027423944),(526,38219645777493429730255348394191339536),(530,77077212341193021966401711),(531,972895731307430036),(541,69826371108944),(545,1148538315932745878),(547,75263528319747961593839768),(548,122609707712663),(565,579394023459990943797818597392),(574,614087780394927324580592025752),(575,4706088536687024855412916282368046),(577,963870382124220470),(578,1148545463831871646),(582,42373889019008551364574122163204472878),(589,50033483948100),(594,121510733455532),(596,65289927183393321821347976),(605,139652608213087),(612,56630956449871),(613,50033617788953),(614,69826371051551),(619,837768498012176422),(622,139652943790294),(624,139652943757487),(639,8486340043503917547556),(643,884741),(645,7859159751647963676825),(649,1153042465181704379),(651,9408839397118221656239),(652,42373970151125264159823813636403822751),(653,77077839584549566758051999),(656,14832771278),(669,1058467972921122975),(674,255044061059602535053017612292),(684,7181344845),(685,7181082669),(693,128658296529007),(701,58830784749615),(702,69825901346863),(703,2555858464789129534723152861593606),(706,8671014676765800259753),(712,122060556427471),(713,628944572835395723853338845340),(720,60479381159984),(736,1153058407294771353),(743,1801509127295025210),(747,8560329705973257519272),(765,837761897050505274),(769,3020202016),(770,3959873558),(771,1053968770869657652),(772,1769933346462285828),(773,1787947744971767812),(774,1805962143481249796),(775,837769598330011686),(776,14794631044877875544068),(777,15089787958356128956422),(778,129757137559733),(780,3252489),(781,70125113921492577663877273),(782,14351918195407746891782),(783,126456320319590),(784,14610163604140780027908),(785,14794640053176776130566),(786,14942204997467551956996),(788,136902687924377),(789,1144051209986597076),(790,14610172612439680614406),(791,1751969531393949754),(792,1769983929903431738),(793,9445854488502490955929),(795,8560329690579020964008),(796,3252501),(797,207992062442719091418799849476),(798,3350805),(799,3186967),(801,3252503),(802,434221),(803,3350807),(804,3186971),(805,3219739),(809,3219749),(810,3252517),(813,3186983),(814,128657089052756),(815,3252519),(817,3186987),(818,3219755),(822,6936804533563641110676),(823,8523395679380804190360),(825,3219781),(826,1044946727470678152),(827,876612),(828,7896062248094350491806),(829,3187015),(831,3252551),(832,3318087),(834,3187019),(835,3219787),(837,7971709963560320077585106923028484),(839,56628808704041),(840,2089303612203088261587729672962052),(841,9408686257138100986029),(842,7010587006259187359894),(843,32989308706857),(844,1121523314298650777),(845,1121523315104096440),(846,828761849185239188),(847,74962182506741867878875302),(848,210470662604424519479910858758),(849,2576138392165030415662204221177860),(850,88255569810529639685586981),(860,38884584281582209187160576366010343470),(862,22971103372340579086237702),(871,140201558532283),(874,6308986911),(877,112161730027669),(879,140202699579566),(883,75264192600716638376313001),(885,200564724659903710403712040964),(887,8633895965198249607255),(889,1153061708111732943),(891,65289410679062857648423062),(893,981897980142665818),(895,1121499123834806441),(897,38883569972909450109945450417774182404),(902,1148547112294113455),(912,8670969634171114709166),(917,9445786929013072765114),(923,70125556755956282309288089),(933,2576138397605713162324236069552132),(942,140753327841467),(950,3691372576),(957,140754601893951),(963,118780356338376633556795396),(968,1062970465654128672),(972,122060556427418),(975,6308888607),(977,7382859823),(980,200565026485530252135976976388),(981,1148548761762881695),(982,819738698689183752),(983,7969961829224420925593),(984,130857723322565),(985,14462598659850004201478),(986,2555846080552147868674356565639174),(987,255039224175588326885526994948),(988,9408893446363412684955),(989,1144006672785063996),(990,9187519002281500098761),(991,15906726044),(993,140204444598462),(994,140204444598494),(995,1351788),(996,846779546229661850),(997,128654941085748),(999,74961407666921880757280905),(1000,129758144454826),(1001,1751918947952803844),(1002,7181492262),(1003,14499483139698522718212),(1004,1582216129875072045039775274549252),(1005,70124191552760944001925223),(1006,130307900022971),(1007,14832853164),(1008,50583239565331),(1009,29139004497942),(1010,129208120131762),(1013,51682885427225),(1014,56629010030633),(1015,47832917008409),(1016,1148548761293119647),(1018,121510666166427),(1019,60480320782378),(1021,1058467972921114782),(1022,17181548747),(1023,60480052191273),(1025,140752253837493),(1026,1148549312122773662),(1027,1121518367436087446),(1028,614084758301793266685036757173),(1030,968391031363518614),(1031,9187406393047214530718),(1032,1941572),(1033,8523413693780588830886),(1034,6912925775),(1035,59929692708945),(1036,1474565),(1037,5),(1038,2190693378812128837810127930261510),(1039,1121523865061073065),(1040,824258248953872534),(1042,986406529182982294),(1043,972895731105652759),(1044,696325),(1045,990910679573217485),(1046,69822209974304),(1047,104466155479194),(1048,1148544913472184495),(1049,1121515067961417897),(1050,8117540287063797637321),(1051,200564724438542781519197421572),(1052,13355565159),(1053,133713241975774695026109751330),(1054,1153058408234557609),(1055,8781695141208057897161),(1056,1153061707843354831),(1057,1153061707843297487),(1058,1148521271623344282),(1059,8781695141208057634985),(1060,8523669542),(1061,8523669574),(1062,8523472958),(1063,1121523865061089461),(1064,4026925081),(1066,1245189),(1067,71939794188723605458084010),(1068,61029204082720),(1069,1121523864993964185),(1070,1736709),(1071,7315496992),(1072,50583642497056),(1073,1153058408301502617),(1074,1071983720075411495),(1075,1058472920119468213),(1076,6715425574332261900342),(1077,8191340772507713487006),(1078,128657222451259),(1079,9372067505057135509588),(1080,70126220762173494508462216),(1081,999920078253891738),(1082,15168266418),(1084,50583239565337),(1085,14315164335341316472836),(1086,17047568584),(1088,14315015698961427202052),(1090,8781690634857973596329),(1091,6107603012),(1092,1121517267924459668),(1093,60755311630180695435149465),(1094,876580),(1095,3959857188),(1097,16040386663),(1098,3557007380),(1100,34088820318233),(1101,98966449619093),(1102,3691380767),(1103,5838921759),(1104,128654940790836),(1105,828761849185206333),(1106,119858848063540),(1107,47832715681817),(1108,1677901844),(1109,1148520721598955670),(1110,1153058409375244457),(1111,999917329072120009),(1112,139650057068596),(1113,1017933926738911415),(1114,139653681676340),(1117,14831829072),(1118,1148544913472209071),(1119,50033618231376),(1120,7382859817),(1121,130857723322538),(1122,140753260740789),(1123,1153061708111864030),(1124,140753260732597),(1125,846776247694557292),(1126,13221199957),(1127,1004406083547447455),(1128,1071986469458731210),(1129,846777897163571237),(1130,10134208599),(1131,6308986905),(1132,3557105684),(1133,9999974485),(1134,75263528436841002149552264),(1135,4161085465),(1136,255041945107322772928117915652),(1137,2751774728),(1139,1148544913539522743),(1141,60480052191267),(1143,46732801245209),(1144,1121523864994128056),(1146,6107602964),(1147,1153058408234393753),(1148,7248191529),(1149,972894631593680932),(1150,614082641722238621718240624804),(1151,140754602672239),(1153,1153061699587637296),(1154,129206710624437),(1155,17181409389),(1156,7010591510958325874775),(1157,7181492294),(1158,972894631594852509),(1159,1053941280126353468),(1160,9187446923243293974664),(1161,855787295844245658),(1162,1613932),(1163,1121523314298626201),(1164,10133946423),(1165,9408839380075791401135),(1166,8486313005409049944104),(1167,1040453574143418569),(1168,272377941360578527151133949956),(1169,7248412713),(1170,1351748),(1171,109962437967980),(1172,6174670873),(1173,9408825884121323061434),(1174,255041945107336283727000027140),(1175,17181802557),(1176,999917878962200774),(1177,77077839544019371282784442),(1179,122060489072827),(1180,25692219556204164505796614),(1181,61028331667488),(1182,67103316034430050258829470),(1183,1071985919098437788),(1184,1053968765165486142),(1186,999919527893983386),(1187,140203706269759),(1188,109962437967979),(1190,124258908332215),(1191,75264155603631956639121576),(1192,4161241113),(1193,368676),(1194,128655344173108),(1195,128657491050555),(1196,119858982117430),(1197,3959873574),(1199,7822248249102035091608),(1200,8191340775807120752792),(1201,112712626946228),(1202,51682885640271),(1203,5839118368),(1204,14832804012),(1205,1076469725167837367),(1206,1121514519010992287),(1207,1153058407294869673),(1208,59378191736873),(1209,15906717853),(1210,8523251547150365376681),(1211,1071985919098437741),(1212,8523538454),(1213,8670987643621889065156),(1214,119860995547220),(1215,124259512541362),(1216,47832447000596),(1217,1148548761561784510),(1218,128657088274516),(1219,999917878962176201),(1220,1121515067961442473),(1221,124258908299445),(1222,104466155479210),(1224,128657088217147),(1226,9187383865151929393302),(1227,60755311598650549368701076),(1228,128657088421972),(1229,1053968768856744030),(1230,8670825501939333480623),(1231,2324537472709533310996),(1232,7449534511),(1233,14026522656),(1234,130307832791211),(1235,1058450378587521197),(1236,140753260478620),(1237,128657088569428),(1239,8154316667875466035357),(1240,65289410679062857581273236),(1241,9408825884671951364297),(1242,1071985919434211494),(1243,9187518984687434784937),(1244,8043600154838470156311),(1245,1121515067961434281),(1246,6936804533563573993620),(1247,130857454854342),(1248,128655075156022),(1249,1486237360290619461),(1250,15772328114),(1252,76775608138657509114839250),(1257,122610177507483),(1258,1153021022355955860),(1259,7932955736241568293017),(1260,968391031027835033),(1261,972895731106488470),(1262,8154442768665032409258),(1264,14631256191),(1265,3959857193),(1266,1769972932907991115),(1267,981902378591313972),(1268,7822239241351279116342),(1269,696397),(1270,13691756725),(1271,139652607492155),(1272,17047437371),(1273,1153058409375260825),(1274,770065),(1275,1153058409308422345),(1276,1703910586891928834940339568640004),(1277,1153058407294886041),(1278,1153058408100192409),(1279,4161241129),(1280,995415378645057725),(1281,7382630441),(1282,4026867737),(1283,2679109),(1284,7932955736791659724953),(1286,193141617527008043445176549380),(1287,8191327264458147291289),(1288,999917329071923353),(1289,972894631593680937),(1291,1153058409375523029),(1292,14499559723433250127876),(1293,901197),(1294,46733204037661),(1295,4027015199),(1296,3959857183),(1297,1153058409308299417),(1298,14124629614399364414538512643414605828),(1300,2751758353),(1301,8523364151435908554902),(1302,8523364151435908800665),(1303,1144016572148334655),(1304,918837140670292132),(1305,136901614280841),(1306,27808430108406515471876102),(1307,98966247473185),(1310,139650057699387),(1311,4161118245),(1312,51682885148691),(1313,118478235595455469220659206),(1314,34636696854536),(1315,1121523864993865881),(1316,74961592138866218084008086),(1318,6308864032),(1319,8228238769203099287711),(1320,66499000698575873895497877),(1321,1121514518205628585),(1322,6308986957),(1323,50583239565341),(1324,5704687645),(1325,14647093112288856678418),(1326,990912328639266975),(1327,128657222492246),(1328,34088820318249),(1329,9187550532427432255689),(1330,24482445145825900224364548),(1331,139652338770006),(1332,120411020501140),(1333,990910129817329860),(1334,6308470805),(1335,579387977797812130688010534940),(1336,9777116656828877504516),(1337,60480052076579),(1338,4161142809),(1339,712711),(1340,3557105681),(1341,901137),(1342,7181082665),(1344,1342130966160039973),(1345,8707854111820140208284),(1347,32988905807891),(1348,3691372566),(1349,13691756731),(1350,100065961246871),(1351,1148544913002586302),(1352,1927017100693637863179502787624964),(1353,120960776315028),(1354,7859263338287885222045),(1355,14351918200355012345862),(1356,14965989446),(1357,8117553796212875288733),(1358,50033483751449),(1359,119859586498715),(1360,65893504672012993299824796),(1361,139653681234011),(1362,1153061707843092655),(1363,5030567484123171598338974484332696),(1364,7859159753297432559769),(1365,9187437918794227794073),(1366,128657222639702),(1367,14966595740),(1368,1724175665335251888982071854546948),(1369,9371783759042782101630),(1370,1153061708111863998),(1371,7969822187946138304648),(1372,463901001410486308),(1373,2751774756),(1374,1153058408100077721),(1375,1153058408234295449),(1376,14765490244),(1377,65289927187889774153334920),(1378,1004406083547381919),(1379,140744803655716),(1380,8523276326),(1381,1062978720179380399),(1382,8633977045388865945708),(1383,7248207919),(1384,60479314198591),(1385,8191322758109136625814),(1386,5704753181),(1387,4161142813),(1388,140203706007647),(1389,218259903856711),(1391,140753327792309),(1393,120410819035284),(1394,71939609680754869359984808),(1395,50033617985561),(1396,1121523315305283753),(1398,8707921675162345603239),(1399,8670825501388973662362),(1400,14631256171),(1401,4161183773),(1403,1121513418693992617),(1404,4161183789),(1405,252553672137058329290067722244),(1407,59928820023328),(1408,1121518367436087494),(1409,136901614297225),(1410,4026916903),(1411,32988905922595),(1413,46732801155094),(1414,126456656363687),(1415,1148548761762881719),(1416,12819243180),(1419,6107619350),(1420,9371630605862749831221),(1421,24482555826290342481674244),(1422,17180631108),(1423,9408807852129016660127),(1424,140754602934335),(1425,6107619398),(1426,117658147291287),(1427,7896044233144138154004),(1428,3557056532),(1429,8670969634171383144620),(1430,5839118358),(1431,128655074746422),(1432,69824827285529),(1433,9187325324955051458708),(1434,1148547113099509926),(1436,102266259726501),(1437,1153061707843330255),(1438,1040432131384615062),(1440,995399983804268701),(1441,122060220711062),(1442,3136185205302784819204),(1443,1148536115768443030),(1444,140203773452446),(1446,8781690628810659405990),(1447,129206911951029),(1448,954855491053486229),(1449,855784546662473897),(1450,1148547112495603902),(1451,140752186941592),(1452,8560262143732711194760),(1453,6308929565),(1454,1153058408100339881),(1455,8043739782374401204373),(1456,8560118008201522495624),(1457,200564724659903718100427653124),(1458,122607761555607),(1459,1044962122311213222),(1460,5172606250466391486579651810590894),(1461,1040435979809628329),(1462,7859159754946901352601),(1463,1541591888941272553707278082113540),(1464,1121517267924459716),(1465,1071983720075550886),(1466,12064512921968861904900),(1467,8486331036855090610326),(1468,1153058407294886057),(1469,8117540287063797440665),(1470,129207381754012),(1471,130857387614374),(1472,8560081976655388672039),(1473,8597038522895112151190),(1474,129757136535600),(1476,1022439175633911958),(1477,140203236450487),(1478,1121499123700572329),(1479,9408915964910835785879),(1480,74962182506741866738270393),(1481,1053934678895460384),(1482,8560329705973794521246),(1483,129207516233947),(1484,7248535631),(1485,7010591510957521100953),(1486,1121523865061089433),(1488,1148536114157699222),(1489,140204444549336),(1491,9408663729243554046105),(1492,1040442027123564713),(1493,7248076835),(1496,7969952822025031942296),(1497,1148531167496429742),(1498,140201558532279),(1500,9999712309),(1501,8486362563696648429609),(1502,1053964920902049951),(1503,130857387475110),(1504,1121513418693976233),(1505,9408879927317589729454),(1508,968391030021103769),(1509,990910129817165977),(1510,9408897951063156121801),(1511,1148547113099706558),(1512,8117526774614707372085),(1513,990912328840552602),(1514,1058463022904164532),(1515,64684541936387269961408664),(1516,8560262140983932133512),(1517,129757137699003),(1518,15705112685),(1519,64080005230596461482508444),(1520,139654621659356),(1521,140752186941621),(1522,102264782405665),(1523,1053934678895403045),(1525,9408879931165477650614),(1527,631421359682140714410092150943),(1528,918837140468826260),(1531,139653681233988),(1532,17047568570),(1534,1148538865957069002),(1535,58830784749609),(1537,15705112703),(1538,6936791021115222990996),(1539,128655343255610),(1540,837768498012176421),(1541,418881499220639797),(1544,9408897950512796360890),(1547,633902377769227309829093777594),(1548,1058467972921155770),(1550,837769596450103320),(1551,986403780337066143),(1552,8781690634857772146857),(1553,116558635663509),(1554,824258248618221716),(1556,382823562458898454),(1557,7822266264600257527964),(1560,1040454124167684287),(1561,9371756720948719091797),(1562,9371900851531702845532),(1563,1144016572014461054),(1564,121510263587013),(1565,8707921672961711890605),(1567,128657088282692),(1568,1035937877941731496),(1569,837769594772381754),(1570,6936804533563976687785),(1571,9408879933363896836265),(1573,139654017630367),(1574,810740299286282292),(1577,128655075303478),(1578,74960116246199239473037460),(1579,999919528296767674),(1584,120953728696382),(1586,8634040080386325463095),(1587,8486186877131156021303),(1588,8486466144292410540126),(1589,66499000698575874499756190),(1590,846777347407683748),(1591,8117540287063797244057),(1593,8117553791813754970268),(1594,75263454537274166670033052),(1595,1035927976698961979),(1597,6715425551243255644201),(1598,6715425583129563029556),(1599,9371981919625544007806),(1600,69825901027369),(1601,8117553799512148492474),(1603,1053958873118212180),(1604,1040455773703495846),(1607,855786745685713044),(1609,8634031088583320616982),(1610,954862088324022309),(1612,1144045712696926382),(1615,140202498285775),(1616,128654940938292),(1619,1035945569489346646),(1620,139650191056955),(1621,116560715833428),(1625,139654621528252),(1626,11476992165),(1627,12961514575554903502204478479143059460),(1629,843783),(1630,60480052404303),(1632,6174646297),(1633,1062978719374074029),(1634,129757137698997),(1635,507921),(1637,842274297536159913),(1638,753681),(1639,8781708649254738043036),(1641,34088820318256),(1642,1058456975657246874),(1644,139653681111143),(1650,128653062037528),(1651,71032509316528143911428249),(1652,118478825963314075041660934),(1654,15705112762),(1655,999917878962102451),(1656,6912704559),(1657,117660227297366),(1660,77077655112609079869554862),(1661,7969853728537095381128),(1663,1541581985420995159646327877533700),(1664,131407344877727),(1667,1053934679164272720),(1668,9408911463510701727930),(1669,14124629614400271108903223615295635460),(1670,846777347407716521),(1671,9482621869813164056745),(1672,7382851625),(1673,4300321477281503975177212630450180),(1674,1053959972629839958),(1676,14124447060332926583069628712597192708),(1678,128658297012326),(1680,46733204037657),(1682,8634031088583320231958),(1686,6174728223),(1688,491537),(1690,60479515377712),(1691,17115392661860061956253901601116307460),(1692,1769961386357686276),(1693,32644391713339657538371590),(1694,756688305986691125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2107574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c20e84e70fc1 0x48e52c8553071a 0x1b343c78743194e 0x1c3411184750dea) (w 0x145c06d80a31062 0x252439a40db800a 0x35c06c87ff0476 0x24f405e87510a5e)) (q (w 0x14341b28443089a 0x1c3420a883100aa 0x260c2b38059000a 0x29e05380db0642) (w 0x29c13089370849 0x21b43b240a7800a 0x28e05380a301b7 0x22f42c682430595))) (q (q (w 0x7960538055000a 0x1d8448583651279 0x172c20a80550ed2 0x29c05181e5000a) (w 0x26c11f84428417 0x1dac3ad83030512 0x28c00280550416 0x172c0ff420b814e)) (q (w 0x11cc1ca801f16a6 0x110c226809b0172 0x13c30f850d06ca 0xf142b381e5005e) (w 0xc941d4886b0686 0x29c05184150416 0x11f211dc055000a 0x2e4649847316a6)))) (q (q (q (w 0xd94221844d0136 0xc9420a804f0a1a 0x8ec3ce83a90ace 0x21ac1a183c503ca) (w 0x29c05184150416 0x1fea051c055000a 0x1f3c1c841e580aa 0x82e1a183c50cea)) (q (w 0x1405381e50145 0x1442c687c48147 0x28e002804f0146 0x1db45328a590e7d) (w 0x2462053c6c909ee 0x55c275815515a2 0x1dc41c08751014e 0x7ec61f800d025e))) (q (q (w 0x122c41784930fbe 0x28c027805b01fa 0x17f42c58567000a 0x162c02d40a7800a) (w 0x8ee6508c4c83cb 0x1f4c0be888d0c5d 0x8ec3f080871102 0x108453d83c114ee)) (q (w 0x30fc68a8c87001a 0x82c31b423b8a56 0x1f7c2d681fb0476 0x124441783490926) (w 0x79407e84fb0916 0x13c05185e308ea 0x142fe85670582 0xb52053c419014e))))) (q (q (q (q (w 0x82e02785911872 0x14053832300b6 0x121211dc4190146 0x2b9211fc0a30a56) (w 0x28c02d84fb06ea 0x29c191823b047e 0x8fe51f85028477 0xc8c05181e50475)) (q (w 0x59438a40a7814e 0x16c07e822c83cb 0x2c3c18f82610b16 0x29e00280a3014e) (w 0x2fba11dc56d0719 0x1daa165c52b0832 0xe2467d8d3d0816 0x64428f85250d3e))) (q (q (w 0x169c4aa82bb0c1e 0xca467682cb0a32 0x197405180050bfa 0xc0c3b042bb809e) (w 0x167c1148a648597 0x8a62a9838d0ab6 0x5400884410d99 0x1dac181875a802b)) (q (w 0x167a114c0150452 0xdd62a9838d1636 0x92c5c04381802a 0x334c143801d02ee) (w 0x1dac3ad81eb044a 0x29641148af90702 0x2be41c043979032 0xe5a114ca590452)))) (q (q (q (w 0x1dac171890f0a56 0x16c09789550452 0x197415d856719da 0x145f580a31032) (w 0xfa43d94229809e 0x43c1ba87d70ade 0x154c2838559198e 0x33cc15dc88d147e)) (q (w 0x17f4180812f002a 0x28c0028beb00b6 0x270c0b885388703 0x184c32a8689030e) (w 0x100c100824f0c5a 0x29ec00a859f1182 0x154c4468677071a 0x99423a83810ace))) (q (q (w 0x2fac02d812f0452 0x1d3a1c0c0a3000a 0xfa40d643978b96 0x1baa1e0c3031342) (w 0x1cd468389ff032a 0xf8618186d30d6e 0x7429582b116c1 0x6441e0877907c2)) (q (w 0x27ac14381eb021e 0x1e3c3b5875b0606 0x4bc1c086d30e02 0x28c114865d00b6) (w 0x13c053800517d6 0x1f4c0558b2c8453 0xdac21e43818c3a 0x28fc01984c30d06)))))) (q (q (q (q (q (w 0x22344f5810f0576 0x1aac36387650ed6 0x334a019ccc70ec6 0x5f45108af91a16) (w 0x1adc3698749044a 0x89666383d90b96 0xf0659d8d0f0b21 0x186413c81770031)) (q (w 0xb9438f8621054e 0x237c08789eb05c2 0x1cd435b825513fe 0x89412e83c10b96) (w 0xc0466380331322 0x14241ec858b0bfa 0x13c11480a7000a 0x283452c873c8033))) (q (q (w 0x17ec2cf840316d6 0x1dac2a98559071a 0x1d8c35586c70dd2 0x1c7c0d58ba68067) (w 0x8964f18d210e6a 0x29940b18ad51725 0x1cd468388c10abe 0x1adc112874916d6)) (q (w 0x159c09783050b96 0xf0600a83270bfa 0x1c7c1f0c0b50d29 0x2dac12e873511be) (w 0xf042e582250e92 0x17f42b380331322 0x6402d812f064e 0x8a405380050146)))) (q (q (q (w 0x4cc27a4019809e 0xf82019c4c3087e 0x15ec0ac40a784ba 0x16a0acc7830ea6) (w 0x32da112c58f0f56 0x28fc02484c303b2 0xb0444685590576 0x292024ccc7021e)) (q (w 0x1232052c2330ad2 0x154c2cf824f0d72 0x8941ec8049014a 0x11d442e80a3000a) (w 0x640ac804f002a 0xeec50640a5809e 0x29ec414859f0b3a 0x766329868a82b3))) (q (q (w 0x8a605180050449 0x2f7c50c81810e65 0x1ecc03b811b0842 0xc0418581bb105e) (w 0x227c446804902ee 0xbd412f86fd0eb2 0x1eca024c82908ea 0x6842a281d983b2)) (q (w 0x242c44f8bff11d6 0xaee2b48a7b0faa 0x167c5d582531075 0x2704281816f1182) (w 0x1242b487d50576 0x8a41ec882904ca 0x5402782650c0e 0x167a024c0a50032))))) (q (q (q (q (w 0x48a052c2530aae 0x1dfc36686f508ea 0x195a091cca7009e 0x223435283690d02) (w 0xf64091890b0aa6 0x1e343ea81a1044a 0x28c00280490eaa 0x344c3b140498032)) (q (w 0x1abc37886cb0f06 0x223469c86a48247 0x6843d986530aa6 0x20543ea8829113e) (w 0xe5c112c56914f6 0x33cc09180150c3e 0x12600c804f0092 0x227c38086d30f69))) (q (q (w 0x8a618582868247 0x11d409182bb8342 0x48e160879d0bc6 0x205409188e10ed5) (w 0x1c043c7875b0f3a 0x6402486b70da6 0x184407b80748093 0x124c5fe407580fe)) (q (w 0x139c40b40f79a5a 0x1ad405283748247 0x7e21cbca590da2 0x3ec61583bb841e) (w 0xf0617a898d105e 0x1e743a380f7072d 0xfdc2b3804f0f06 0x28c0028b0f0b1e)))) (q (q (q (w 0xe8c2a9816e872f 0x34da1d1c04f0e82 0x29640ac855500ea 0x1d665d80a514f6) (w 0x23040b78bab03b1 0x32ec3ea8a7b1942 0xe8c07b843f00ea 0x644151809b10ba)) (q (w 0x98416084750faa 0x29ec2c783d907ee 0x2c3c1e083970ace 0x124051831f000a) (w 0x1d2203ac04f0032 0x11d403a878508d6 0x159c53d82c10bc6 0xc7c0028b0f0782))) (q (q (w 0x1d602780490146 0x2c2c38c82ab1a29 0x64402e82a30136 0x1d0c3bf878d0a1e) (w 0x9842b383c100ea 0x140278b0f063e 0x1d602480190146 0x6b40af893b0065)) (q (w 0x163c5da85fc81ef 0x13c03a865c82b3 0x5bc261818483b3 0x15a4052855306ea) (w 0x13c414801514b2 0x25a0c2c5cb0e7a 0x20841c882fd01a6 0xd542008c6d04fa))))))) (q (q (q (q (q (q (w 0x19dc1c681770bf6 0x614027888d0aa6 0xd940c885cb0ec2 0xbc2b4890b0faa) (w 0x33c43814185800a 0x543a482e30386 0x19e20e1c7011052 0x3da1cbc5fd1126)) (q (w 0x3de38083d90aea 0x48c0548bab0fa5 0x34b4019843f01aa 0x27ac41484c3143e) (w 0x1cd403b8c048067 0x65c077842105c2 0x6b419e85a1066e 0x20a40878033141a))) (q (q (w 0x3dc28789eb0e02 0x15c4f583970602 0x1dac0e1825d002a 0x5641ec81d9030a) (w 0xa0c03a8d1d0146 0x6602480050032 0x36a019cad70f51 0x327a00cc0750032)) (q (w 0x2ac54440499a1e 0x1884440860b0702 0x12442e882d280eb 0x16c1d6841917fa) (w 0x28c3d585fd0bea 0x161c39040d5800a 0x356051800501aa 0x2cac2e881f30a95)))) (q (q (q (w 0x36e1d6841917fa 0x17d206ac0d50031 0x7f206dc58701b6 0x183403a864f01ea) (w 0x43c4f582890156 0x1bf43b4875918ee 0xc2c3da40759052 0x302427f40f78606)) (q (w 0x205441488e08247 0x61627585a282b3 0x640cbc0051a11 0xd9c47041ad81aa) (w 0x1d8c3a987830a1a 0x159c35786f10d96 0x24b20e1c04f0b02 0x1ba43b4881501ee))) (q (q (w 0x11fc06f40f7913e 0x37c0cd807481bf 0xc0c4ad8cc702b2 0x1d641480f7113e) (w 0x2e5c10884931199 0xd94002801901bf 0x11d403a87590a1a 0xbc2b385370bc6)) (q (w 0x160406a81c3002a 0x1d600c8005035a 0x235a07bcbb3179d 0xb1467882e91522) (w 0x69c30d82e30e2e 0x79c59c82350e82 0x15340fd898b01d6 0x124c3ef85d10922))))) (q (q (q (q (w 0x10645cb83af09fa 0x13c3b186f10d5e 0x1dc40c8850d0bf2 0x1e0c193850f1436) (w 0x65c2b3802f00b6 0x28c03a80f701aa 0x5660278019000a 0x262c3a38a35111d)) (q (w 0x2e5c27e8493083e 0x3dc3b486fd0832 0x37a07bc0050146 0x159c07b80df9072) (w 0x56400a80d5032e 0x1d600c800500ea 0x1dfc2fe856701bd 0x3540278c110f1a))) (q (q (w 0x306403a80050032 0x1d606a8019000a 0x1406fc5871a11 0x6600c80d500ea) (w 0x324a03ac119083d 0x13c41785670fee 0x209405b809b073a 0x175416d81e70692)) (q (w 0x17e420a848b0922 0x644c1805b01fa 0x28c0ce80050146 0x2cac2b18cc281ab) (w 0x13c32e40f7882a 0x30a41ba411981aa 0x1b1c3b5871302ca 0x1814597415990aa)))) (q (q (q (w 0x1e643ef81fb02b2 0x209404d80b70292 0x35402d812f06fa 0x260c002858f0ace) (w 0x35608c80a30032 0x3545c7837d0885 0x28c00c89830b1e 0x52c4a2844281ab)) (q (w 0x16c06a8415029e 0x35600280190146 0x6406a80f71821 0x14343c14119800a) (w 0x310415881dc82b3 0x25fc59c820d04c6 0x1f7c2e881b30fa2 0x315c1a68b9708e6))) (q (q (w 0x17e405180f7005e 0x3540278019000a 0x2dc569402f8232 0x641b7802e832f) (w 0xbc1d7892a805f 0x354002801901ee 0xd942868776805f 0x16c01780bb0886)) (q (w 0x6408c89830ace 0x2ec221836f0146 0x64051805b005e 0x35407b8c18805f) (w 0xbe00c8005005e 0x113402b845f0415 0x28c05e841506fe 0xbc1bf844300ae)))))) (q (q (q (q (q (w 0x2efa06ac019000a 0x110c06a80f78532 0x64547837f0b16 0x154c39a40d5805e) (w 0x34c6478b61159a 0x6443ef80d701b2 0x1224221844d0ffe 0xfdc1fd87770a1e)) (q (w 0x105405189830ace 0x6400280d50a5e 0x242c3bb40d3805e 0x110a06bc3650ef2) (w 0x34c18080d71232 0x34e00c80d50ea2 0x64069845f1365 0x11cc4b040d3805e))) (q (q (w 0xdcc49e40d7809e 0x105400280d301ae 0x34e01780570032 0x34c49983291305) (w 0x6400280570146 0x1f8c5ba40d3805e 0x5643a08cc106d2 0x92206bc6af0e2e)) (q (w 0x14341b4867d0d0e 0x324c53d80d7123a 0x79c1a3847d036a 0x25c06888b3191e) (w 0x26c05c847303f6 0x124c3ef84ad0baa 0xfc42448443089a 0x17e42b383f707f6)))) (q (q (q (w 0x10e423a831f161e 0x6402783d9082a 0x1406980d5005e 0x12469281fe81af) (w 0x26c05c847308fa 0xfac1a18443089a 0x35c60b886b07e6 0x15c20a80d501a6)) (q (w 0x13c0178019000a 0x6406d80de8033 0x2c7a00cc02f000a 0x10644a2402f8a36) (w 0x1443e288050296 0x6400285ff0bf2 0x28c02d4049809e 0x14400285ff1082))) (q (q (w 0x253a069c04f0032 0x12441e28ced12de 0x5cc0518c1f16d2 0x13c02887c50b02) (w 0x34c0a583270092 0x1400c85ff0bf2 0x4ac63a40058832 0x12629488ac8033)) (q (w 0x17d2027c93904d5 0xc7c2fc40a38b1a 0x3562c483a881a7 0x226c22d84e105a9) (w 0x2a2c3fe8a5d091e 0x144c2ee83e315c6 0x180420884a717c6 0xc3c63040d7800a))))) (q (q (q (q (w 0x314c0e28bf718a6 0x129c39540d997ee 0x2fe206dc0050c02 0x138206bc00501ae) (w 0x2b1416d832d1862 0x12043ef80350426 0x13c3a640df800a 0x170c4fa87890dae)) (q (w 0x13c13441198a06 0x1e1436987010e92 0x177417080d90232 0x37c2ee82f50c02) (w 0x180425a875d0aa2 0x145fc404f800a 0x9b2027c0d7009e 0xefc2898ae300ee))) (q (q (w 0x180425380db17c6 0x8943c940d7800a 0x1e843c486d70f4a 0x2d6c5ba40d99336) (w 0xd5c2018369014a 0x2fdc66c850d071a 0x1e2435d87090f4a 0x266c25a80050f42)) (q (w 0x12d400280d90872 0x2944cd875e814b 0x13c25a800501ae 0x29647c8734809f) (w 0x35e2f685ef02a9 0x1eba06cc0050ecd 0x16a461040db88b6 0x466350842281bf)))) (q (q (q (w 0xf4c13c85b5085d 0x84c2708565073e 0xb342f084890f7e 0x3ec253841116ae) (w 0x263441782f501fe 0x5561808a2f04be 0xf4c21784630ef9 0xbd425385e10822)) (q (w 0x874020415981fe 0x97c13d8a310126 0xacc46f8738834f 0x129c2f08159034e) (w 0x56639182f501fe 0x5540ac88a70edd 0x5563af87230872 0x12244b9831709c9))) (q (q (w 0x16b41a18c7314ba 0x104457185e1068e 0xb8c58c8789094e 0x5663a6876f0872) (w 0x2b8c1a18a5d18d5 0x1e2420884a702b2 0x1d343b782e31632 0x1d343b782e31772)) (q (w 0x2dc41a18c8282b3 0x129c0ac879310de 0x1dbc1718b190f12 0x22fc3cd41598e9a) (w 0x117402887890f26 0x1e220d6c9bb15ee 0x70e3a68723153a 0x1e6a0ecc0ff1565)))))))) (q (q (q (q (q (q (q (w 0xacc15b81c38386 0xacc15b81d883bb 0x3a20ecc2ad03ba 0x24c15a8467024a) (w 0x3fc2e4879a81d3 0x200a092c0910f4a 0x49430084210926 0x2fe4048878900ee)) (q (w 0x7762038394824b 0x13920fdc3d50965 0x7720fec4df000a 0x7761ad805b06da) (w 0x7fe2d485ab06a5 0x1b9a105c88d0e91 0x10da108c4f90a52 0x2442ea89ed06c2))) (q (q (w 0x14a42dd42259556 0xd601a8ade8493 0x2dba131c3890045 0x167c5d58201036e) (w 0x12640b041b78a06 0x8060d5881282c3 0x2ec2136c55d10f5 0xd045804299881e)) (q (w 0xb4e05e8151059b 0xacc156829913b6 0x116420785bd157a 0x116420789da85ab) (w 0x29a42538a50864f 0x63c14b81da8653 0x25401d834704b2 0x25345fc40958042)))) (q (q (q (w 0x10c42e883470f62 0x27242718059012a 0x2ec16a85b30bfe 0xd0c194832705a6) (w 0xb3420784590a5a 0x27b46228040812b 0x974444809306be 0x31120c7c2d50b66)) (q (w 0x9740c789690baa 0x16cc19382d3012a 0x164c5fc409585aa 0x2f402a81b303b6) (w 0x845c6890d0bfe 0x16a40c48c6d081e 0xb542d985d5188a 0x14a422c852d0532))) (q (q (w 0x63e04a8b7112d2 0x27241a4854717f1 0x16a40c7880708a2 0x17542e88b8d188a) (w 0x2dc414c83e312d2 0x17fc22c840f012a 0x1dba04ac2d50b66 0x17fc0c7c9e113de)) (q (w 0xa5e1a0845907c6 0xb362e185c50f2d 0x1df21a9c34d1875 0xa5c1a9835b859a) (w 0xd045b883e30ba2 0xa5e2ff84590692 0x138c1fa8cd517a9 0xf8a1a9c03b13a6))))) (q (q (q (q (w 0x1efc1a9836d8592 0x266c3be43538076 0x113405b84b506a6 0x1164207829708a2) (w 0xd7c02042978bfe 0x25a45b88889011e 0x73c1504297852e 0x2abc271891112da)) (q (w 0xc9c1fc890d07c6 0xa5c05c8a1101b6 0x16cc29480951792 0x17fc22c840f0a5a) (w 0xb4c193409585aa 0x16fc15684590532 0x2545238459103e 0x36e1878756812b))) (q (q (w 0x1d3a0e7c9b90f15 0xa663af82978b8e 0xa865178ca91885 0x1c6a169c5c70ecd) (w 0xb9c1c142d58b8a 0xd4e2e2875e864f 0x12dc3af80050ead 0x14384435f8982)) (q (w 0x1fac39143738df2 0xe063af879306eb 0x9fc095842d0965 0x14fc4d2412b87a2) (w 0x2fc436d82dd0f92 0x482179c5a905e6 0x9744888a09028a 0x2445614121856a)))) (q (q (q (w 0x3a622c82b501d2 0x2e520a2c5c50ef9 0xcfa1c1c44b02a2 0xe2644e876d106e) (w 0xe3601d81f3127d 0x6f21cbc3a108f5 0x6641cec2550306 0x86610c8258873f)) (q (w 0xf2a12cc5cd0e25 0x149c48f83a387de 0x26321d4c45906ee 0x105c22843bf9542) (w 0x2e40ea82630783 0x48642d84610242 0x263416e831d0201 0x4020eac25f05ea))) (q (q (w 0x17aa1e2c7f5014e 0x159c1e289130602 0x1efc67383a50a8e 0x32d437f81f909fa) (w 0x1042ff81210976 0x2db40b981d5041e 0xad413d808d04f2 0x1df2090c25f05ea)) (q (w 0x48465a83c58c52 0x2db40b9827903aa 0xbd415a827b011a 0x2772090c5ff04be) (w 0x4943df8615196a 0x2345b6817304f2 0x97c17a82b504f6 0x4962ff83c50bfe)))))) (q (q (q (q (q (w 0x75612f82f5077d 0x13f405b81010715 0x97c20b85ad03da 0x2345b6817308c2) (w 0x7b612f82b504f6 0x4043e4832d1225 0x171406d432d84be 0x13f42a385670bd6)) (q (w 0x1540fc87bf074a 0x4940f684bb065a 0x83c02085ff0242 0x2db40b9808d03aa) (w 0xbd415a827b04f2 0xf542ee40db84be 0x83c02080db0bb6 0x9ec0b9808d03aa))) (q (q (w 0xbd415a8b6d04f2 0x4a459940db84be 0x277410980410243 0x176c2ee83d504be) (w 0xec090412585ea 0x7b625380fe8243 0xbd42ee8125000a 0x48404b8b32824b)) (q (w 0xd6a00cc019041e 0x15c1a684090726 0x16d4214832d0b5a 0x9e413f812b0552) (w 0x12bc0f9820f003e 0x644b484b1171a 0x97c17a81ed13ba 0x6609285ff01b6)))) (q (q (q (w 0xf8c090c3470b59 0x69c0ea85b50822 0xbd401f803b0426 0x6430a812504be) (w 0x10c41e986da8257 0x16d4209832d885e 0x1df21a6c25f05ba 0x32641fc89bf1282)) (q (w 0x138427285b108c6 0x12245b883e3096a 0x15841e483d30822 0xd3413d81a716be) (w 0x263416e83010296 0x18542ff825f05ea 0x52e092812b0032 0x15840fc823d03c5))) (q (q (w 0x9e40d38021196a 0xbd42da85b108c6 0x49411a80db04be 0x8d604987be83f3) (w 0xd363df80931525 0x15941e98413085d 0x52c0fc8615069a 0x4ae09580190c2a)) (q (w 0x17aa0a5c21d0315 0xd3625d81f98ae2 0x1c743c68b310eb1 0xd145ac877d069a) (w 0xc042d6851f082e 0x244c179853d035e 0xec4b982dd0f92 0x9fc63a8c23007a))))) (q (q (q (q (w 0x28cc2d985b50296 0x97c17a82b30552 0x6430a85ff01b6 0xee092812b02e6) (w 0x1d5a16acb3105a9 0xb5616a82f38b8a 0x12ec16a83750ebd 0xb54533878a85ab)) (q (w 0xb560b985ad082e 0x1e520d6c8490359 0x10340d687a10b8a 0xffc0c881ab0802) (w 0x105c1a5844709ba 0xb5418e880f129a 0x14fc29e8541196a 0xf44b982dd1226))) (q (q (w 0x9e413d80971846 0x185409581730076 0x36c12f82f50032 0x9ea00cc1250bfe) (w 0x278c398403b8552 0x12a40a386f6812f 0x36e00e8a0f0172 0xa9466589690c29)) (q (w 0x9a408889f8824b 0x4ae0be80031652 0x1d620a3c2a71411 0x1e2a0d6c76907ca) (w 0x171c2e68793000a 0x1c940cc851085ab 0x311c5e1434d8e76 0xd2428e435b86ee)))) (q (q (q (w 0x10d4207847086eb 0x22343cb438b886e 0x113c1bb8472877f 0x12543ab43c588aa) (w 0xf862e687628793 0x2e521f2c5ab12bd 0x6bc64442d185a2 0xe0c22643eb80b6)) (q (w 0xd741c8438388a2 0x50c09643ef86e2 0xfce2e187968287 0x171425d883d0ee9) (w 0x20f43be43fb82e6 0xfee0b984bb07f6 0x21e438d85c90e3d 0xffe41e8abf0e7e))) (q (q (w 0x1dd4203c4b70ee5 0x12dc38c44098b82 0x279c43c84090e36 0xc8c02d858707fe) (w 0xfec2fa85f9048e 0x12d40b980190926 0x1dfc41e877087f7 0x5cc1fd8781096e)) (q (w 0x1d4c3f5877e87f7 0x17045bc883d0e2e 0x102627e894c87ff 0x17dc205c5890dbd) (w 0x103637986cf0bf2 0xffe1fd83ff0ee1 0x17e455284db00b5 0x1c6a20ec8430d9e))))))) (q (q (q (q (q (q (w 0x1714212c74510f2 0x11064b985da8853 0x110e3f588790e85 0x1d2223c0750841) (w 0x34ec2108551125e 0x1afc36c84930897 0x110c5ad80190e1e 0xffc1fd80190926)) (q (w 0x1c5443c873e8887 0x124c221883d08b3 0x112a221c3ff0032 0x170437686c916b6) (w 0x110c2e0873f0897 0xffc1fd80190926 0x1f843228d368887 0x22fc2018d2d080a))) (q (q (w 0x1dd439f877316b6 0x124c37686c90d5a 0x5cc1ff83fb0032 0x21e439d43fb8eee) (w 0x17045bc886888d7 0x16e415b846c88e7 0x11cc1fd85290492 0x110c1ff80190926)) (q (w 0x64249845887f7 0xfec55f83ff107a 0xffe1a9875687f7 0x17fc31481450ee9) (w 0x25f20a2c17307f6 0x124c0a28c350852 0x5cc1fd85ff0032 0x19142af81b6828b)))) (q (q (q (w 0x91c1c38522836f 0x53c0c4832b1622 0x2cf45b581ab12be 0x53e48b852d04ba) (w 0x1a6452980190702 0x1e6c07f8158848f 0x1a641238c35092a 0x1254619432b8836)) (q (w 0xcac02886290f36 0x1444f8432b8836 0x1dbc123841b070f 0x91e159841b0032) (w 0x18ac34c814f02a9 0x6420d82470976 0x53e1598a530f26 0x53e0a78bc10f11))) (q (q (w 0x294c0a784bb0655 0x3fc34c8158848f 0x106c0a7824700a2 0x1e6a07fc41b03b2) (w 0xf8a0a7c79315ce 0x1c8c0a7815986ba 0x1d7c2318095056e 0x16fc07f878915ee)) (q (w 0x14b407f878908c6 0x53e24a879a81ff 0x12ea0ecc0ff0ef9 0x5563c9838102aa) (w 0xb72123c31b15dd 0x32f42ce42b384be 0xaac5cd432b8ae6 0xfe40a8805a87f7))))) (q (q (q (q (w 0x110e1fe81fc8853 0x17fc2fc85f71a02 0x11f600284b288e7 0x11fe04682a704f5) (w 0x176a240c30111bd 0x2f2242c5d91402 0xe8c1e5845300ae 0x1304002874c8747)) (q (w 0x1102243c74313ce 0x7ec2ed42fd85fa 0xb945b141fb8bba 0x752172c305060e) (w 0xbd40dd82dd0236 0xff41c1411b84be 0x117429383770f7a 0x2bc44ab876a8707))) (q (q (w 0x17dc0a985f48883 0xb34551879a8913 0x123600284408917 0x2fe2184c3090ecd) (w 0xb543b2448d891a 0x12462e6874e85ab 0x231c0a9831703f9 0x1cf20a9c4f9156a)) (q (w 0x1d9c3b18713153a 0x10762ff841c862f 0x1c7c3cb8a9d0e91 0x20f42ff80fe8947) (w 0x53e0a7878881ff 0x12a62c3858900b5 0x1cc2268c30f066d 0x40226ac5c917fe)))) (q (q (q (w 0x90406882df05f2 0x17dc1fe8d010b1e 0x136e130831f01a6 0x1bba26ecb5d0ee9) (w 0x17fc24a84b70896 0x110400c87490916 0xc043f7444b8b92 0x17043c584730e36)) (q (w 0x1e5426a8775107a 0x17242ff84db0eae 0x1de2239c4410916 0x17fc1cf873516ba) (w 0x110400c87490916 0x1e3c55f84a289ab 0x1e143cb80190896 0x17fc26d875b09aa))) (q (q (w 0x11cc245879d0882 0x643a4839f0e6a 0x11042ff84db0eb6 0x112e239848b0f3a) (w 0x1cc400c8a7d0e89 0x9362ff824c88e7 0x17e442080a30339 0xadc0e7843e8147)) (q (w 0x1e5c3c584730492 0x28c18f84b5083a 0x110424585ff0896 0x67651187788147) (w 0x28c2e4875b03d6 0x112c20e8301063e 0x28e220848b0bfe 0x6720f5c2b70491)))))) (q (q (q (q (q (w 0x122c2ff844b0b92 0x27dc2318784833b 0x17fc2258779153a 0x1d24245819d0e3e) (w 0x67622080190b92 0x7ac3ab824d0e35 0x1e5c3c58473136e 0x112c20e80a3033a)) (q (w 0x28e220848b0bfe 0x170c39c855312e1 0x236439a419d916a 0x30a0cec8b5033a) (w 0x170c3bc89951376 0x5a40ce809503b2 0x1dc07d80fd1136 0x10bc534835517a6))) (q (q (w 0x7b400c81730822 0x30e051800517f2 0x5cc061846310f9 0x28e051800517f2) (w 0x49c10d827705fd 0x3ee1be89be8187 0x5a601e89731989 0x6763a78b310ec9)) (q (w 0xe0c41f41eb8e26 0x119c15b8ae883db 0x9261af87548437 0x13d213bc30f0e99) (w 0xdf43d742ff82c6 0x7b21afc41708c2 0xfaa1c1c52709f6 0x231c0a984890642)))) (q (q (q (w 0xfae27c8581156a 0x129c534808f16f9 0x26a220ec4670146 0x1762220c5dd0962) (w 0x110417b87dd12d2 0x11ce13089c48897 0x2372244c0911849 0x13c2011c02301d2)) (q (w 0x2dda074c10d022a 0x19ec1b5410d8b52 0xc544d085ea8947 0x129c10781d4862b) (w 0x1b20eac12912d2 0xf2a036c05b0b06 0x1614036420f8b06 0x135636f844c80db))) (q (q (w 0x18b213bc2770e75 0x138630584df8616 0x352272c6470d11 0x13fe02c805503fa) (w 0x234228bc4950da9 0x9740a345198b02 0x91e1308246828f 0xca223fc25d08fd)) (q (w 0x105c26a43298822 0x146e0a687b889ab 0x6da26dc00509b5 0x32ec69b41b78062) (w 0x187413689228a47 0x95444e8ad70066 0x140c0be86088a7f 0xaac22f80da8a83))))) (q (q (q (q (w 0x15560d1851081b7 0xe8a2abc9e10edd 0x7c2938377109e 0x1dba2acc45d1066) (w 0x3643b7455b8b8a 0x6ac5d482a281b3 0x15ee2538be08adb 0x1ca22c2c4f90919)) (q (w 0x27ec3a785c1073e 0x1da402885570bfe 0xcf43bd84f08b23 0x1ca4389816504aa) (w 0x12542ff896f0c66 0x1d8c02887670ec2 0x1442c883168b27 0x16463b085930e7a))) (q (q (w 0x1dac2b485530bf5 0x1442c885568b27 0x1d8423181588aaf 0x5662ad87670aae) (w 0xd622080351189 0x164c22082e10131 0x3142ab82550ed2 0x2660ac85ff0e52)) (q (w 0x48a2c8c5ff02b1 0x1c4c2c889fd10c6 0x1d842ab84630132 0x2645ae87608133) (w 0x2660ac85ff0aae 0x7b2091cba90421 0x110a0acc527082a 0x2e5c1d789bf149e)))) (q (q (q (w 0x564293841906e2 0x56604c80a309f2 0x1d820f6c4c70f3d 0x124c24a876702b2) (w 0xb8420e89e082b3 0x1ca412a83370423 0x2640ac87630436 0x1a6c2f182af0542)) (q (w 0x107604c81590ec6 0x264231852707dd 0xea43b284c11346 0x59404c81b5003e) (w 0x2540ce45578e26 0x1c4c2ab872915ee 0x5643b18761083a 0x107623189f6833b))) (q (q (w 0x1d8c04c85ff0ec2 0x6743b7415982b2 0x9740f7415982b2 0x155e04c819d8826) (w 0x2642c8c69b0ec1 0x2cc457380d88b27 0x1d941d4876081b3 0x1d3c389809901b2)) (q (w 0xea62c98a330aae 0x86c2c9c9170045 0xea604c85570752 0x1ca412a821109a1) (w 0x1dbc3a780990436 0x2643b0841d0bfe 0x84415785908423 0x118c3b042118132))))))))) (q (q (q (q (q (q (q (q (w 0x10742ff855a8437 0xca220ec0990ec2 0x1d9c051821b075e 0x84610883a9083a) (w 0x134420f82eb1a31 0x95413286e91812 0x5642ff876f0e52 0x2d6c35582110ec6)) (q (w 0xadc2ff876f0982 0x1d9406285bf0b72 0x1d8210dc2110ec6 0x278210dc21b08d2) (w 0x1dbc3b08383082a 0x26423085b90bfe 0x245c3b0421b8436 0x86e04c821b0e7a))) (q (q (w 0x1dbc0f5845d0ec1 0xa0c2df85bb0bfe 0x161440941eb8436 0xddc1d1801f0396) (w 0xa0c04c876108ba 0x1d920f5c1eb0436 0x86c38981eb01b2 0x364293876081b3)) (q (w 0x7c10740d98132 0xd7c22e837714c6 0x1ac0a941eb8a4e 0x54e0ac88d680d7) (w 0x54a107c2af0d31 0x16ec22e85ff0976 0x83c38985270b7e 0x26406c874f0ec2)))) (q (q (q (w 0xaa418b415388ea 0x1d3c3b0820f08ea 0x54c108809901b2 0x97443c873c82a7) (w 0x1d9c05184190fca 0x8443b1815902a6 0x1d3c3b0820f0e26 0x2c8a04cc09901b2)) (q (w 0x1e1c07640d986ca 0x1a2076c5730b2a 0x1a627784f1077a 0xb420a9c1490201) (w 0x114422680b709f6 0x16a41494159882e 0x86e1538aa88423 0xa4e28882310a19))) (q (q (w 0x1b7c457819700b5 0x13e4209894c832f 0xc5e2e3809885a3 0xe0e38d80850f01) (w 0x16b434e8b5107c9 0xf962ba8ce88753 0x105420cc37d08a9 0x1fbc04d84b50e86)) (q (w 0x17143a282890bd6 0x9dc3f687470e1e 0x1d3220ec73b0bc6 0x16f464084618bfe) (w 0xae439f84630aaf 0x156e392873b0e8e 0x1d1439d8ae70e1d 0x155a2adc55b00a2))))) (q (q (q (q (w 0x1c942ad874308ba 0x1cfc3a382b90e76 0x1d0c59884608aaf 0x149c2df85bb08ba) (w 0x1cec2ab870f0e7e 0x1445a44618572 0x6445b945578e8a 0x155c27c85671592)) (q (w 0x1d14002874d083a 0x10763a187250e76 0x1c3c0028b310e99 0x10763a2841d0e76) (w 0x2cd410545579162 0xddc01c82070322 0x299442f89228073 0x10843a042078736))) (q (q (w 0x12640b084b5123e 0x1cfc01c82070222 0xc34185830310a2 0x9542ab816511be) (w 0x1c9437086a70d86 0xe620e870f0e76 0x1cec01c8ae70e85 0x1cea01cc41d0e1e)) (q (w 0x1c9400282770fda 0x17f2103c0390e8e 0x125446b84b50902 0x1b7a105c5670e4a) (w 0xc862fa85f70642 0x14c41d183650699 0x2b9c3a1873f08ae 0x1cec63d820b0e82)))) (q (q (q (w 0xe43a3801f0e1e 0x81c3a2872508c2 0x81c13b87ec840f 0x1cec39280390e8e) (w 0x2c5c06384f08073 0x97401d40c7896e 0x81e29588468077 0x32ca105c52b10e1)) (q (w 0x9de00285af05c2 0x140c35087e10926 0x154c38486d705da 0x236c4ea434d800a) (w 0x9dc24987df0c02 0x142d7876f04be 0x9dc1a6874c84ef 0xfd42a74277800a))) (q (q (w 0x98405c8b76869b 0x11865738750883b 0x20c2240c019062d 0x155e02c805503fa) (w 0xea6154825d0751 0x2a0a2adc2a119a5 0x10c4217808f0f7e 0x13e41d4408f8826)) (q (w 0x641c380988b0b 0xe1e05189050826 0xe1e1c3801918fd 0xe1c3be891702a9) (w 0x1a6c2c280a282ab 0xe1c48b81550552 0x245c2ac41558efa 0x5563be838702aa)))))) (q (q (q (q (q (w 0x5cc04c82e31409 0x70e3a687230386 0xe1e38486d7088d 0xcc401981951575) (w 0x13c445f838705d6 0x9540c186bb0dae 0x1e6c25d814f0e72 0x83c3af8c3702e6)) (q (w 0x1ce43be87930386 0x70e3c481550e9a 0x70c1bb81eb0bad 0x28c27c877d0a4e) (w 0x2d9a0f5c4130387 0xdc42eb428d851a 0x1a6c0f585ad051a 0x149c05184f90386))) (q (q (w 0x2ae43af41c38efa 0x1ce412a874d0306 0x60c2af8cfe83d7 0xd5c146c8f904aa) (w 0x107425d841f16b6 0x30cc54e81eb055e 0x1d3438486bb186e 0x1e243d0873902aa)) (q (w 0x70c028814f0f36 0x1d342098a12829f 0x53c231873902aa 0x186411b414f8efa) (w 0xe3c2ec41558c42 0x2f44208848a8387 0x1d3433b8c0b0f12 0xb8454582f507a6)))) (q (q (q (w 0x70c2ec85dd0f4a 0x129c2ee41eb8926 0xb0417082770f12 0x2b8c49c8788846f) (w 0x122c11b826b00ee 0x1b5c33b850306aa 0x9de2a985370e12 0x308c11b82b10f75)) (q (w 0xb745f183010cee 0x84c518811b131a 0xf54020821d01ba 0xbd417e85db0bba) (w 0x14dc13b874d04be 0x140a109c6010f4e 0x1d449c82e1120e 0x107c210807b0e9a))) (q (q (w 0x1c2436b844b0f12 0x84c3d2860103d6 0x1a8458e841e83d7 0x287444787090dae) (w 0xb8c135807f0ede 0xd5440842138ede 0x27c4571857b046f 0x84c3c4826b00ee)) (q (w 0x1dbc300874d05c6 0x100c11d421383d6 0x1804464848c8477 0x145a109c21303d6) (w 0x281c1ac4277897a 0x84c4f8438786d6 0x2ac20f5c1eb0ede 0x27c291421394b2))))) (q (q (q (q (w 0x12e4277438f82c2 0x118c4c443d38806 0x1f84109841e888f 0x14c5868a088427) (w 0x105c516451784ba 0x53e0ec814e8af7 0x4fc03180650b49 0x33c36c80910de2)) (q (w 0x17c0da83df00c2 0x10ca0ecc0771452 0x171c384458586ba 0x97c3748371166a) (w 0x16861708d308b23 0x14d42c885b184fe 0x28a40c8817703b2 0x18c02f83df0382))) (q (q (w 0x53a0ecc5af036a 0x149c37645918b8e 0x7020ecc1d90e0a 0x18c02f8a7b006e) (w 0xf7a01bc1d909f2 0x17241b941d9836a 0xa9c3728cc7061e 0x33c36c85a104f2)) (q (w 0xdc537805f00c2 0xa402280250086 0x16c403b8027008e 0x5dc51443df83b2) (w 0xd7421743df87be 0xdc12f848c8b63 0x1b9201bc1d907be 0x644f041d98332)))) (q (q (q (w 0xa9c06786d887bf 0xb8413f827900ee 0x97402f80611a62 0x7643708a2902ee) (w 0x18c02f8a790382 0x940148037065e 0x10c0228027008e 0x1dc2d0827a804b)) (q (w 0xa9402f8061019e 0x1b6412e80250dba 0xa62608372804f 0x22fc0144037896e) (w 0x86c0a386f10dea 0x34c419e82e10602 0x18c030806509ea 0x10d2013c02704ba))) (q (q (w 0x214378840f0242 0x275c44d86d9019e 0xc04374826105b2 0xcf424982e105c6) (w 0xdc37a8ccd1a62 0x18c02f806113ea 0x9c37080250dba 0x17f425a89f4804b)) (q (w 0xc3c38485a30ace 0x18c0328cc70602 0x33a012c0250dca 0x3c3ec402784ce) (w 0x6a014c025000e 0x1e012800714e2 0x2bb201bc2490905 0x10e151829d0556))))))) (q (q (q (q (q (q (w 0x7cc07c83a50081 0x11e07c8b7c808b 0x12dc40a8a411241 0x21e438c405f804a) (w 0xe0c3a240618e86 0x2e0c4f4806100be 0x11bc22c8aa70722 0x18620f800d0842)) (q (w 0x205430584df1259 0x1d143c588eb0fc2 0xe82031c0250eae 0x11ec52080af09ca) (w 0x205402f84b7162e 0x1edc270828680bf 0x1d543f088eb07a6 0x54031805f0e86))) (q (q (w 0x1840628043004a 0x107c00684210a6e 0x1dc602818a801b 0x1dd4230877280bf) (w 0x11bc15e81d10e2a 0xa8c1528aec80c3 0x6ec13d805f00c2 0x3ac2108077001a)) (q (w 0x105c16b81f305b2 0x15143a9400d8b5a 0x235c38b80430a1e 0x1e043bf84b71646) (w 0x16b420b800d0d5e 0x279433e400d804a 0x12dc591836b08f6 0x343ca878d07a6)))) (q (q (q (w 0xf442d684170696 0x11c2498969079a 0x151c2fc85670bfe 0x1409785370f7e) (w 0x52407588cf179e 0x1041d984fd008a 0xb5c0f982d901f2 0x10943c0400d8646)) (q (w 0x1162d383a88087 0x3c00881650199 0xddc22f81588023 0x4435f40478a56) (w 0x4c00788e28023 0x5402386c8801f 0x3c3608cbb0da2 0x2442c2400f8022))) (q (q (w 0xb32008c5ab08ca 0x684399401380f6 0x54c2284015832a 0x1861aa850480bf) (w 0x18e29584f900d9 0x6bc0e681c90501 0x19612e852501f6 0x29a2036c07b0145)) (q (w 0x3162538cc5046a 0x2202075c0250f6d 0x943eb40f9804a 0x56601286208243) (w 0x18420d0c0250c49 0x9402641c1804a 0x94311404d801e 0x9430941c9801e))))) (q (q (q (q (w 0x3c30e41cd801e 0x9431641d1804a 0x943d941d9801e 0x3c3e94235801e) (w 0xa06007860a84cf 0x290a166c00f0c11 0x29921b9c00f004a 0x945124391801e)) (q (w 0x9450c43cd801e 0x10960128a9087a3 0x5fa228c0250d21 0x3c54b417f804a) (w 0x943504459804a 0x9435e4461801e 0x941cd446f801e 0x94007881c8737))) (q (q (w 0x3c01280f08907 0x137e0128b4481e3 0x85e012800f042d 0x1386012800f1271) (w 0x139600780251419 0x1a8a2c2c00f0e95 0x148a2d0c025001e 0x3c31d4523804a)) (q (w 0x16ee0128d388b4f 0x1d2019c00f0065 0x151203ac025001e 0x945b74545804a) (w 0x9400781188baf 0x17be0078afa8233 0x17d600780251561 0x15fa1c4c00f0711)))) (q (q (q (w 0x4aa2bfc025001e 0x9469d412b804a 0x9413645fb801e 0xb9600782e484db) (w 0x6da193c025064d 0x3c29f41b7804a 0x3c2a0453f804a 0x3c01283e48a83)) (q (w 0x3c012806887cb 0x9400780ec80d3 0x556012815481db 0xe3a146c0250519) (w 0x94109438f804a 0x74407c400f801e 0x84e13380f8804b 0x53a303c1b316c1))) (q (q (w 0x6b43c646098b8a 0x23ac228850c835b 0x30ec10f8ac48c17 0x13f452e84a503e6) (w 0x87e208853b075e 0x28c4398bbd009d 0x13e10f80fd094e 0x3f63a2898d0ecd)) (q (w 0x10da10fc36114d5 0x2a4133443788ca 0xb9419f40a983a2 0x14ee31c8158894b) (w 0x8862f0822112d1 0x18362e88c6f0f7d 0x183e18f8bd71089 0x86a308c2b10cd9)))))) (q (q (q (q (q (w 0x1364457421b84ba 0x25a42ea861089b3 0x4411246138122 0x8965e084630c66) (w 0x159c2b887c3029d 0x76432f81a28c33 0x16402a81fc8c37 0x7f62b38ad880b3)) (q (w 0x1dd44b785ff0b21 0x21e43a280190132 0x1c6c31487748c3b 0xd4051461d8c3a) (w 0x1dd414a89888c3f 0x1d5c15682958b5e 0x18743c086219662 0x1c6c15b82948c47))) (q (q (w 0x1e2c0a78623052b 0x18743c080950bfe 0x187630e878109ba 0x1e2c31085ff029d) (w 0x25614a84dd012a 0x7e42be831303a1 0x168407c840309ce 0x15c424f84a10c8a)) (q (w 0x7e41ef874483f3 0x2543c0861d0d66 0x9343ab4095829e 0x17fc07f8b790f16) (w 0x1c6c04a80ff8bc6 0x2563ca87750c52 0x1dd431480ff0e35 0x138c1fe8b4c81ff)))) (q (q (q (w 0xe8c22681510396 0x294c1bb83c1082e 0x1d5c598878b08ba 0x18a438d80950a52) (w 0x72e07f814f0eea 0x53c0e5812307e5 0x25604a877501fe 0x2c2c27c83a90e89)) (q (w 0x106c04a85c30f2e 0x2aea07fc14f0e36 0xa7c0c181238322 0xc5c00c82610e8a) (w 0x25439880ff0136 0x1cc20e5c20f029e 0xa8a0fcc09511be 0x9840fc83010246))) (q (q (w 0x3fc0c180990136 0x72c1548745147a 0x254398820f0e36 0x15c45ad858481ff) (w 0x3fc3ca86b30247 0x1dd425d878b029e 0xabc20e82d281ff 0x72e0a7809506be)) (q (w 0x1d140e5838311b1 0x25407f841b0e62 0x55207fc14f0902 0xbb4175841f06ae) (w 0x21e412a818309a2 0x1acc4f080190e8a 0x25407f87570e62 0xb840654155829e))))) (q (q (q (q (w 0x1d140c1825509a2 0x1d5c39889e10032 0x55424980cb812a 0x8d207fc14f01fe) (w 0x63411041558aee 0x17540f98acb04b6 0xb4406589690ba2 0x64051844b012a)) (q (w 0x11cc3ab40cb93c2 0x278406587951902 0x1cc407f87810146 0x1862065c14f012a) (w 0x9543ff83370602 0x27ec29989f281ff 0x3fc3ab8043031b 0xb8404a873104ca))) (q (q (w 0x14643ca85d90926 0x32c2ff84850ffa 0x1d5c02289048087 0x6431980990d1e) (w 0x14643ca80430e8a 0x32c2ff84850ffa 0x240a021c0950e62 0x17fc17080430aa2)) (q (w 0x25439882550196 0xc841f587948087 0x248c1c885670aea 0x41c359889d1182) (w 0x264422875705d6 0x176c2a8890305c6 0x47c04a873104aa 0x17fc02185dd03f6)))) (q (q (q (w 0x29d438d40458196 0x2643ab82b50606 0x1d1400c803b137a 0x7ec2b18129008a) (w 0x17fc02185db0bba 0x25439882550196 0x1d1404b80988077 0x17fc01d80350896)) (q (w 0xee05180950196 0x78a021c2ab1361 0x762022c1e1042a 0x18a04ac0b10c86) (w 0xde44bd404f809e 0x1c6c17487668163 0x2df41d78a9a8197 0x19c207fc411094e))) (q (q (w 0x5bc1dc83590152 0x1401d40a98a02 0x1e3426084b7029e 0x1fc04382128253) (w 0x786272833e8397 0x8b20f1c11d02a5 0x2c020fcc0550646 0x163450b86df0a2a)) (q (w 0x84e11e81ae841f 0x253210ac4691739 0xd5c24d422d89f2 0x96e2ff8608849b) (w 0x3ce038810901e5 0x1c7a084c06f0511 0x8fa14ac749010a 0x105c06d42a9840a)))))))) (q (q (q (q (q (q (w 0x101424b892881b7 0xb4e2e6876885a3 0xcdc190840b1641 0x176c24282e112c6) (w 0x29f43ce88c10aa2 0x9543a385ff000a 0x23fc1908bba85d3 0x1d1c39982e90ace)) (q (w 0xba62ff88f7157e 0x28c29b89a10afd 0x5411443178bc6 0xc5c460855f00d2) (w 0x1d6412a889d07a6 0x17fc2e089fb0e66 0xba424a81290eee 0x143ca86b50f06))) (q (q (w 0xcfc08a8388802b 0x28422c411589da 0x1c7406d87768253 0x5640378a5a8453) (w 0x9ac57c828912a2 0xcdc09a833e85d3 0x1f9209ac59707ca 0x156c3a7431784ba)) (q (w 0x1834113435f82e6 0xde623384110146 0xe0e2338ba307fd 0x16e41c184a706f1) (w 0x141af437988ce 0x1c9c12a82b50e76 0xe0e1ff835f856e 0x2aea1c4cac70a05)))) (q (q (q (w 0x72a0c9c1830326 0x107c1ab88d90c8a 0x1aa451187590326 0xe0c2ff835f0792) (w 0xadc39382b50e76 0xbca0c9c7510ea6 0x1a643a842b580a2 0x17fc3af82b50326)) (q (w 0x16f42348750856b 0x1d3a0c9c193056a 0x119c4318abd079e 0x64c051844b0326) (w 0xd4c1b6803a856b 0x64c23388f90aa2 0xade15a87270bfe 0xadc1a9c3790325))) (q (q (w 0xadc2238750856f 0xad41a985b30326 0x104c3098b7a856f 0xad60c982b508ce) (w 0xad42c982250045 0xadc39d40238326 0x14b43a840238046 0x278412483808327)) (q (w 0x22b400c845d0bfe 0x1440c98023103e 0x1441e4846b0ea2 0x64e01187110ea6) (w 0x1dc5ec80170f59 0xca453483e3075a 0xbcc23180230146 0x14b45e085ff0ebe))))) (q (q (q (q (w 0x5e0c9875116ba 0x129c07f85d3044d 0x5cc690874e81ff 0x8c38888790792) (w 0x17fc14c41938ea6 0x64c39d80490032 0x13c0514049802e 0x17fc3af829905e6)) (q (w 0x5c3a8804916ba 0x12600c8296802f 0x8c3a882b90d35 0x1263af8049002e) (w 0x5cc39d83c910f1 0x8c38882990032 0x28a024c0490ea6 0x5c02485ff07d6))) (q (q (w 0x23c42ac82b88093 0x8c00b85270092 0xf244f440498ea2 0x8c024875300a2) (w 0x17143af85ff00da 0x12602480510eae 0x23e42df85510591 0xd84062873b0572)) (q (w 0x28c3a8846307c6 0x12400b87270046 0xae2027c5e307fe 0x1d4423185bd0c3e) (w 0x5c02480230bfe 0xe4200bc04f0ebe 0x1cec11980238c8a 0xf42a881a71182)))) (q (q (q (w 0x124c5be874f0bc2 0x235c17084f505ca 0x59446f84cb02c2 0xaf43aa8249140a) (w 0x1d4423284570e22 0x143ab80170d52 0xe4427a403d836a 0x1d5406c851c8093)) (q (w 0x13e43a8835b0a56 0x1c9c00287570b02 0x180c291403d807a 0x13e35485510a06) (w 0x13c2f082e103c1 0x5944308a4d0926 0x132c2648161013e 0x1c443ab86a9162e))) (q (q (w 0x115c12480050eaa 0xf63a8803d0eb2 0xf601e84650ea1 0x13e3ad800512b1) (w 0x17243ad403d807a 0x1b6026831880a3 0x173a04fc0ff0895 0x4f421f40c5872e)) (q (w 0x2e644b2859c81ff 0x59438d419387d2 0x89e5de8442844b 0x3d41e681710589) (w 0x74431a86b30116 0x2a020b8c1c90c9e 0x5c403882c50b96 0x2264127804d0cd2)))))) (q (q (q (q (w 0x223c5798af9066e 0x16720b8c2e304d6 0xe4409084f70786 0x119455b42978d66) (w 0x1e041558775003a 0xa5c0838a590196 0x95412983330e62 0xb8c1358077143e)) (q (w 0x1d9c1818757060a 0x13a42758ad0852f 0x17f42b38297067e 0x5c4180830506e6) (w 0xb8c25d8a1f097e 0x5c621c84b50ece 0x1c6c3ab84650085 0x1dd403780790c0a))) (q (q (w 0x14041ab87810502 0x199c33181a104da 0x10e03b86b30cd2 0x1c407a82810c99) (w 0x10c54082c50262 0x42c17186b302fa 0x1cc412785cb02ae 0x2be419c833714c2)) (q (w 0x10e44782e304d6 0x1e2c04d8171087d 0x1dc15580db132e 0x1c6c0ab82e304d6) (w 0x10c181875702ca 0x1c63ba80970582 0xcac32d80cb04d9 0x64430d81a307f6)))) (q (q (q (w 0x2d542b3805b0a1e 0x1d5c35985fd01aa 0x29b402440798e62 0x2f3c03c8794812f) (w 0x1e425a809680f3 0xcfc301825502fa 0x9ac359848d00e2 0xc1c180888f05c6)) (q (w 0xc243cd8303060a 0xa8a021c2c10086 0x91412382d703c6 0x54a038c2610482) (w 0x1e616b82df05f2 0x8d204bcbab050d 0x2ac22840cb861a 0x3d6209882a81ab))) (q (q (w 0x42e39887ed0f29 0xefa098c4130b61 0x31b40d381770ac2 0x12320b8c2f5054a) (w 0x4e407f41a185ea 0x56c05080c881ff 0x68e20b886682b7 0x159c0d58d110e61)) (q (w 0x2c3c18f8bcf0f2e 0x2cb43f181e0834f 0xbd454587450766 0x211438d82e102ca) (w 0xa8c04d8149016a 0x4bc017878b034e 0xc7c587858b00b6 0x2d6359883104c2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089179),(3,342297763620552713),(6,9408897926870947217567),(7,3394583744670895194116),(8,959377233696678041),(9,140752119570559),(10,9408961000357152104550),(11,16711598134),(12,16711639221),(13,17717067785),(15,11275534473),(16,13423018121),(17,2988611256011978932228),(18,23576857594774246886965252),(19,2250741488115928735752),(20,23576857594774246886965257),(23,77077839584549566758142111),(25,2988651789509210767364),(26,140753260683445),(27,117659958558774),(28,819754099503464500),(29,16711893082),(30,1148537216286769206),(32,13691617436),(33,119852807708725),(34,8560118007651766681736),(35,1040449724912836761),(36,28411454059574544688185348),(38,222656339492894),(39,140203437506614),(40,128655075008566),(41,968374537346662553),(44,14967029935),(45,13825851550),(46,1148520721666203814),(47,65894427130826514442191003),(48,1613860),(49,1058472919515340958),(50,39549218670833575580309791867676246164),(51,124259244089522),(52,32946696986758552165384196),(53,1153061708111863994),(54,38084041293694983679098910),(56,72241988673577921600217263),(57,51682885197843),(58,414377898989232149),(60,8043636202882848866455),(61,17181794485),(65,50583239368729),(68,10182836931263069331474),(69,10182981046451145187346),(71,8670960625323062288537),(74,25994783020972103090495509),(75,59377789100067),(76,16711630906),(79,129207314849979),(81,2040042),(82,1053934679030054965),(83,855784546662342809),(84,2190755281255440066880795360550916),(87,10256632915856673923090),(88,8670987646370869534916),(89,8781708641010212880551),(90,77077544396113640294899802),(97,103916332425365),(98,66468093296407928598968132463818653722),(99,414381199335825429),(101,1765453939111026734),(104,1148521271623344298),(105,1153061707239088311),(106,2089303612203420357026451801956356),(107,77682892826165798889537686),(108,13355409495),(109,968384433085554841),(110,8744752085973725454484),(111,8781690619463602692265),(116,6308732957),(117,31132717794871621934268420),(118,33551713348435372535021572),(119,128653061865505),(120,973046563356146542714078543876),(121,1270046982769172501),(122,120960776315085),(123,8781690619464139595927),(124,1747438439814627332),(125,130857454854359),(126,8043636193531093532724),(127,5838987295),(132,34088551620627),(133,8486484150990177550391),(134,8486524692189158899862),(135,5704761373),(138,3431459219519920537604),(140,3136185203653718736914),(141,981887535252062372),(144,1769956437951479812),(145,4685936917166730944516),(146,8707822572328157880489),(148,1751943139691847705),(149,25390246355721388376129540),(152,120960776315081),(154,1765472084140286012),(155,6912598051),(159,59929088270356),(160,9408911456362869244086),(161,66497856770734982150938772),(162,1121517817478733993),(163,968378385771700377),(165,15906177189),(167,17047691390),(169,119857237680279),(170,1765480880367058974),(172,1783467236833591300),(173,30238650343444),(174,124258908332213),(176,51683153649689),(179,1040446976201138372),(180,128657625882781),(181,10805821592),(182,10805805208),(183,7248601135),(184,586849472937594496740255670362),(185,136903896236219),(189,7248125987),(191,1765463285496799278),(194,60479515263009),(195,10773132750418941878306),(198,9445854488502625173657),(199,17047437498),(201,7248470095),(203,77076954059766487835852953),(206,127007888695477),(208,15705022645),(209,1058472920455012533),(210,10847144907794660253730),(214,8486466146493447471206),(219,495420700639854596),(220,129207314636983),(221,102816485245076),(223,128657222787158),(224,1805985234970443780),(225,140753260740795),(226,69826371108919),(228,220457316237342),(229,25692477810625045602672644),(230,224855362748446),(231,8043744286523381202967),(232,213860246470686),(233,8597029514596345782420),(234,8154420250116736983189),(236,217708537167902),(238,8560212598637439729800),(242,13423018017),(245,17047683198),(246,8523481119),(247,15503868082),(252,9408893422720959897754),(253,1153041365602893980),(254,140200484135007),(255,111063963566259),(256,8523413693780588945577),(258,7315374125),(259,8781690634857973473449),(261,69822882502625414641688712),(263,77380661416341573411201237),(264,8781690619464139595955),(265,100067035119783),(266,1121523864054456473),(267,486435492557193234),(268,15906250926),(269,959370087005331609),(271,990910129817362633),(272,8707822572877443842212),(274,119856968712225),(275,8818597632155879694519),(276,8486470648442934575128),(278,1058472920119468215),(282,215509513912350),(283,1941701),(284,761933),(285,876623),(287,7248265261),(292,117659958763574),(294,6107603021),(296,3020234790),(299,70124376051731828506411144),(300,102264782675992),(301,17249017947),(305,128106460676233),(307,213857293451268),(310,213312570884100),(315,6107602975),(318,824258248953856148),(320,218255339962372),(326,2804143812525970096132),(329,6912786479),(330,8633886957998994792469),(336,139650460467263),(340,507949),(345,846779546430947482),(349,6912663599),(357,109963645542455),(358,216056316706820),(360,6107537433),(361,126456320278619),(362,14362820694),(370,364826208527409156),(372,207996898478183075495125680132),(376,7527113854721228750996),(382,140753193312413),(383,6308888605),(394,69825297047599),(395,1058472920119435445),(400,1153061708313059515),(403,1769956439092584452),(405,7248601167),(406,71636972352453842398707867),(407,569483248557709473859642834972),(413,15705112667),(422,8781708649257959547050),(428,178126521466949),(433,1153050162232770740),(436,179226167328839),(437,179227241070663),(442,1071984270166999243),(450,855786745887121574),(451,3763514136291501989957),(452,17180303396),(453,74961518342876125981769876),(454,1071985919098577069),(455,140211955446291818784412208501229827055620),(456,2988579729715075710980),(461,22971841336692315527544836),(462,3557105702),(463,56628540252201),(475,1486240109874995269),(476,6308864069),(477,128654538793125),(479,128657490919460),(482,614088083142954120394057121942),(485,8560262140983932141704),(488,1769965786551910404),(489,6174761039),(496,116560715538516),(498,215511728971806),(500,7449796687),(501,77380661353286779440382120),(502,8560262139884420497544),(503,8560329700476706226377),(515,117661166723163),(516,129206710657207),(517,1148549312391405783),(518,1153061708111732923),(524,1040453574143393942),(530,235231579674516340720154148868),(531,972895731307430036),(532,122608902586519),(539,8117526769666905809044),(541,69826371108944),(544,140753260683452),(548,122609707712663),(549,140753260683451),(560,3136257270044453732370),(567,342296114151784466),(569,129206911983799),(574,1148539415243096220),(575,846777347407585433),(577,32643875163974297610076188),(578,1153051261610393804),(579,117659824545844),(580,959367338091905177),(581,17047568602),(582,1917114),(584,102266795941942),(593,213861857345607),(594,2988656299156286210052),(596,140203773485214),(605,139652608213087),(612,56630956449871),(613,50033617788953),(614,69826371051551),(618,1148536666665304238),(619,837768498012176422),(620,1148536116775346377),(621,9445881512302566924471),(623,382835108069187588),(624,382843905034723349),(626,2878034376010418585604),(639,1148547111958536367),(643,884741),(645,7859159751647963676825),(649,1153042465181704379),(651,69521167556555821550993561),(652,1148547663124029642),(653,1148546563276267675),(656,14832771278),(657,255039224950374095980136120324),(669,1247538881176502276),(671,23576341126473680117112836),(672,1769974030741422084),(674,31133308234814762579714052),(682,88859848086236092325756962),(683,1148544912935313583),(693,128658296529007),(694,8523301090044801261718),(701,1040449724912951449),(702,69825901346863),(712,17047691323),(723,25389656059902232839208964),(728,990910679573217481),(733,216059739545604),(747,188182603630526434778720468996),(759,30829305680793253087166468),(762,25692219515670119061798916),(765,486439342995578908),(769,3020202016),(770,3959873558),(771,70126183868684797199327368),(772,17047691355),(773,272377941692619929274804224004),(774,77682228725395536786112665),(775,631414104503711368321770504344),(776,6936791018366443921556),(777,9482621866514494857369),(778,129757137559733),(781,23576045938032805247467550),(791,1751969531393949754),(792,1769983929903431738),(796,3252501),(798,3350805),(799,3186967),(802,434221),(803,3350807),(804,3186971),(805,3219739),(813,3186983),(817,3186987),(818,3219755),(823,8523395679380804190360),(825,3219781),(827,876612),(829,3187015),(831,3252551),(834,3187019),(835,3219787),(839,56628808704041),(841,9408686257138100986029),(843,32989308706857),(847,74962182506741867878875302),(871,140201558532283),(879,140202699579566),(893,981897980142665818),(923,70125556755956282309288089),(950,3691372576),(968,1062970465654128672),(977,7382859823),(982,819738698689183752),(984,130857723322565),(991,15906726044),(993,140204444598462),(994,140204444598494),(995,1351788),(996,846779546229661850),(997,128654941085748),(1000,129758144454826),(1002,7181492262),(1005,70124191552760944001925223),(1006,130307900022971),(1008,50583239565331),(1009,29139004497942),(1010,129208120131762),(1013,51682885427225),(1014,56629010030633),(1016,1148548761293119647),(1022,17181548747),(1028,614084758301793266685036757173),(1030,968391031363518614),(1032,1941572),(1034,6912925775),(1036,1474565),(1037,5),(1040,824258248953872534),(1043,972895731105652759),(1044,696325),(1046,69822209974304),(1047,104466155479194),(1050,8117540287063797637321),(1058,1148521271623344282),(1061,8523669574),(1062,8523472958),(1066,1245189),(1067,71939794188723605458084010),(1068,61029204082720),(1072,50583642497056),(1074,1071983720075411495),(1082,15168266418),(1090,8781690634857973596329),(1091,6107603012),(1093,60755311630180695435149465),(1094,876580),(1098,3557007380),(1102,3691380767),(1103,5838921759),(1104,128654940790836),(1105,828761849185206333),(1106,119858848063540),(1107,47832715681817),(1108,1677901844),(1109,1148520721598955670),(1111,999917329072120009),(1114,139653681676340),(1117,14831829072),(1118,1148544913472209071),(1119,50033618231376),(1120,7382859817),(1121,130857723322538),(1122,140753260740789),(1125,846776247694557292),(1129,846777897163571237),(1130,10134208599),(1131,6308986905),(1132,3557105684),(1133,9999974485),(1135,4161085465),(1137,2751774728),(1139,1148544913539522743),(1143,46732801245209),(1146,6107602964),(1148,7248191529),(1149,972894631593680932),(1150,614082641722238621718240624804),(1151,140754602672239),(1154,129206710624437),(1156,7010591510958325874775),(1157,7181492294),(1162,1613932),(1165,9408839380075791401135),(1169,7248412713),(1170,1351748),(1171,109962437967980),(1176,999917878962200774),(1183,1071985919098437788),(1187,140203706269759),(1192,4161241113),(1193,368676),(1197,3959873574),(1203,5839118368),(1204,14832804012),(1205,1076469725167837367),(1209,15906717853),(1210,8523251547150365376681),(1211,1071985919098437741),(1212,8523538454),(1216,47832447000596),(1218,128657088274516),(1219,999917878962176201),(1222,104466155479210),(1227,60755311598650549368701076),(1228,128657088421972),(1230,8670825501939333480623),(1231,2324537472709533310996),(1233,14026522656),(1234,130307832791211),(1235,1058450378587521197),(1236,140753260478620),(1237,128657088569428),(1239,8154316667875466035357),(1242,1071985919434211494),(1244,8043600154838470156311),(1248,128655075156022),(1249,1486237360290619461),(1250,15772328114),(1260,968391031027835033),(1268,7822239241351279116342),(1269,696397),(1270,13691756725),(1279,4161241129),(1281,7382630441),(1282,4026867737),(1289,972894631593680937),(1293,901197),(1301,8523364151435908554902),(1307,98966247473185),(1311,4161118245),(1312,51682885148691),(1314,34636696854536),(1316,74961592138866218084008086),(1318,6308864032),(1322,6308986957),(1323,50583239565341),(1324,5704687645),(1327,128657222492246),(1334,6308470805),(1335,579387977797812130688010534940),(1337,60480052076579),(1342,7181082665),(1347,32988905807891),(1349,13691756731),(1350,100065961246871),(1351,1148544913002586302),(1354,7859263338287885222045),(1356,14965989446),(1358,50033483751449),(1359,119859586498715),(1361,139653681234011),(1366,128657222639702),(1370,1153061708111863998),(1373,2751774756),(1376,14765490244),(1380,8523276326),(1381,1062978720179380399),(1383,7248207919),(1384,60479314198591),(1386,5704753181),(1387,4161142813),(1389,218259903856711),(1395,50033617985561),(1398,8707921675162345603239),(1401,4161183773),(1407,59928820023328),(1409,136901614297225),(1410,4026916903),(1411,32988905922595),(1415,1148548761762881719),(1416,12819243180),(1419,6107619350),(1425,6107619398),(1426,117658147291287),(1427,7896044233144138154004),(1434,1148547113099509926),(1440,995399983804268701),(1441,122060220711062),(1443,1148536115768443030),(1444,140203773452446),(1447,129206911951029),(1452,8560262143732711194760),(1453,6308929565),(1455,8043739782374401204373),(1458,122607761555607),(1461,1040435979809628329),(1467,8486331036855090610326),(1470,129207381754012),(1471,130857387614374),(1474,129757136535600),(1476,1022439175633911958),(1477,140203236450487),(1479,9408915964910835785879),(1480,74962182506741866738270393),(1484,7248535631),(1488,1148536114157699222),(1489,140204444549336),(1492,1040442027123564713),(1493,7248076835),(1498,140201558532279),(1503,130857387475110),(1505,9408879927317589729454),(1509,990910129817165977),(1510,9408897951063156121801),(1511,1148547113099706558),(1514,1058463022904164532),(1517,129757137699003),(1518,15705112685),(1520,139654621659356),(1522,102264782405665),(1523,1053934678895403045),(1528,918837140468826260),(1537,15705112703),(1538,6936791021115222990996),(1539,128655343255610),(1550,837769596450103320),(1553,116558635663509),(1554,824258248618221716),(1556,382823562458898454),(1565,8707921672961711890605),(1568,1035937877941731496),(1571,9408879933363896836265),(1573,139654017630367),(1578,74960116246199239473037460),(1586,8634040080386325463095),(1587,8486186877131156021303),(1588,8486466144292410540126),(1590,846777347407683748),(1598,6715425583129563029556),(1607,855786745685713044),(1610,954862088324022309),(1616,128654940938292),(1621,116560715833428),(1626,11476992165),(1634,129757137698997),(1639,8781708649254738043036),(1641,34088820318256),(1650,128653062037528),(1655,999917878962102451),(1656,6912704559),(1660,77077655112609079869554862),(1670,846777347407716521),(1690,60479515377712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2107574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280c46f82e51409 0x2dac05387310e36 0x162c2c68bb500b6 0x10c3a286b30ace) (w 0x5260bb83be814f 0xce439882e118da 0x10c3a2816511be 0x2ed41bd8524834f)) (q (w 0x29c2fe81e189f6 0x27fa0f1c0b50ece 0xc0414781771146 0x97405385fd037a) (w 0x1d9c02182550e8a 0x6ac3988191016a 0x234c0de40a783c6 0x1cc44ff825505c2))) (q (q (w 0xa9c0f081910356 0x8443a281a70e36 0x1d9c1fc806b0086 0xc7c5da85f30be2) (w 0x2422035c0a70602 0x239c3c584b504ba 0x242205ac06b014e 0x1d14021876704c2)) (q (w 0x239c3c584b5016a 0x1d1205ac06b014e 0x6ac3988191073a 0x180c074839a834f) (w 0x95455d8a4d067e 0x64405384b50d66 0x59413281ab0e62 0x2d40d382a70e36)))) (q (q (q (w 0x237c25284f483c3 0x1c6c0b281e104aa 0x1cc405a81a7054e 0x29c25a86b30356) (w 0x97446a82a2816b 0x1e2c25a80430e8a 0x2d403580a711ce 0x10a45a48bbe834f)) (q (w 0x1d9c13082a302a2 0x16403580b5034e 0x7e2035c0a711ce 0x174c54a40a7829a) (w 0x7d436f40b58f7e 0x4c20a6c0d1161e 0x3c3c0415188ca 0x25a20d3c49312d2))) (q (q (w 0x7862f0885703e6 0x1c6a0f1c3b906b1 0x7e603b80911152 0x146a092c1710249) (w 0x32d40dd8b5f001a 0xbd40688845024a 0xce2092c06b04ba 0x143a0b8c15f01fe)) (q (w 0x3e40e88b050456 0x43e19b8205021e 0x64421f81fd0a1d 0xc0414e829b0136) (w 0x1acc40a8171021e 0x43e035879513d6 0x57c0b1822b0049 0xce419b820507b2))))) (q (q (q (q (w 0x6441808bb50a1e 0x43c3c58053028e 0x1acc03582a70f2a 0x54c14e410f93d6) (w 0xa9c18f847f108a 0x7f4501415384be 0x281418082e509ea 0x5c60b286b311be)) (q (w 0xe4427a84b51491 0x73c050825305ce 0xcf43b683390136 0x1d5c18186b30c0a) (w 0x28638d81650076 0x1dd20fec0b90831 0xd544088cc506c2 0x1232102c413086a))) (q (q (w 0x122a108c25d138a 0x84417a8b7d024a 0x24404981f91372 0x2740754205840a) (w 0x8ec3ab87d502b6 0x19c27d81250f2a 0x1acc3cb848d04be 0x2f2c38d81f900ee)) (q (w 0x27120adc2050f16 0x24c0ad8b7d04e2 0x122c17a8b7c82b7 0x56e049815b031e) (w 0x165c12a87db0e61 0xcfc3ca852f0496 0xb8428089250a32 0x18542f0818f091a)))) (q (q (q (w 0x115c40883430042 0x56c21a843106aa 0x1e2c5e5871b02ca 0x56e209803b040a) (w 0x115c0c48cef04fd 0x5c425a87750e62 0x27b44b4849311ae 0x1812102c15b095e)) (q (w 0x12243ab84270136 0x27641aa850502ee 0x816102871b08b6 0xc0c0558ad708dd) (w 0x157424487570c0a 0x954282850102ee 0x12bc4f686110e62 0x1dd2115c15b12d2))) (q (q (w 0x8ac1aa843308ca 0x34343ab422b8826 0x1c6c0b888a70e62 0x25a4102878b0456) (w 0x8160ad84af13da 0x624180810b0ead 0x6ec64781250fca 0x104c102876704be)) (q (w 0x6ea085c15b12d2 0x12342a982058f8e 0xbc2085c10b0f2e 0x42c0c78c8f153e) (w 0x56c4b484af0962 0x7540f9811a8217 0x56c4b4818f0916 0x494108411b8216)))))) (q (q (q (q (q (w 0x26c08d844f039e 0x1c6c46b84b503f2 0x124c08580910856 0x1e02085c41302b6) (w 0xf9208dc10b0842 0x16942d1855f07a2 0x127c27384c309ca 0x13f424641258942)) (q (w 0x26c0adc29d063e 0x1e2c40a8125087e 0x46c359877501b6 0x1e0403b82a704ba) (w 0x36e03587950216 0x2ed424685870165 0x974410829d063e 0x26c092843e8167))) (q (q (w 0x20541a780b3024b 0x1dc08d86b30f16 0x1e540858781054e 0x97406d85ad00d6) (w 0x97406d85ad082e 0x63e153851681b7 0x1e2c40a812516ed 0xa9c12e86b3031e)) (q (w 0x42c03587950f02 0x36e03b811b01b6 0x9cc42281710ecd 0x1ac398810d024b) (w 0x42c064809b1846 0x1dc06d871b02ca 0x434152815a821b 0x594064809b04ba)))) (q (q (q (w 0x43603b80db0e36 0x2ce152834f0165 0x1cc4092825d16ed 0x26c08685ad0166) (w 0x1c6c61181650192 0x42c12e806b01b6 0x22741c840b380ee 0x9544918acf0302)) (q (w 0x2342a88b7d077e 0x1acc13982bd0bc2 0x1dc08d84a10926 0x42c3c080b30eae) (w 0x522064c7310076 0x1d9a06dc27916fa 0x43617082f50d2e 0x237c55d8165133d))) (q (q (w 0x36c0bb808d0e36 0x1cc4064810d04f2 0x1d5c03b811b0926 0x222c38d40c98166) (w 0xce419b81650496 0x256c18180c90322 0xb8413982710186 0x1dd430a85e10ece)) (q (w 0x2cc3ab811b0926 0x158424640c380ee 0x1c6a06dc2f513da 0x28fc04685f5013a) (w 0x18141818b7d1756 0x1acc3b3848d12b6 0x108c06d85030942 0x42c3c080b30eae))))) (q (q (q (q (w 0x154403b811b0926 0x180c00340b38186 0xac438d8165019e 0x97c0648279036a) (w 0x36c28181770166 0x127c25080c30aa2 0x1dc08587810236 0x1e6c30080128167)) (q (w 0x2ce01d80b30027 0xe6a009c03b0025 0xce419e820315aa 0x301438d816513d6) (w 0x99435982c104be 0x30e08587810166 0x1e54173819f0be9 0x59404e8bcd0672))) (q (q (w 0x5dc38d81cf12a6 0x1acc13f81d3180a 0x123414482870166 0x1d5c06187670eea) (w 0x27608587810026 0xc9c4b3889f0469 0x117c19c876d0f16 0x744cb80e502ae)) (q (w 0x2742d580a10562 0x30c3b389eb0eea 0xa2404d80b30d66 0x2763ab810b0f02) (w 0x1c6c15889970ee9 0xb8419c815702ca 0x2cc144809b013a 0xf6411a409d8eae)))) (q (q (q (w 0x340fa86310df6 0xefc3b385e30a6e 0x97c17a81bb02ee 0xc2c18680fd0ece) (w 0x2cc13283010606 0x124c56040a18026 0x1d5c050809d083e 0x14ea061c10b0f02)) (q (w 0xcdc0b2808904a6 0x42406182e10672 0x107c211849f0942 0x1acc3ab80a1013a) (w 0x276085878104ca 0x140c08782250671 0x9ec170827d02ee 0x1e04059825d054a))) (q (q (w 0x286009809d0216 0x143c0ba80f107c9 0xa7414d809b0322 0x28418082c3060e) (w 0x14141ab876712a6 0x1e540bb827b05ea 0x974035827d054a 0x42c3c086b3013a)) (q (w 0x140a04ec0130166 0x9ec0bb82e1021e 0x1e0405982a7184a 0x286009825d0216) (w 0xb840dd8cb501a1 0x2cc0b88a050ece 0x1c6c04e87310026 0x98c07140a18142))))))) (q (q (q (q (q (q (w 0x160459a869f0a3e 0x1c6c3ca815709f2 0x1a3c0c8809b067a 0x256c302830302e2) (w 0xec0598767091a 0x1cc4050875704aa 0x25da061c013013a 0xefc28184f90b02)) (q (w 0x6643ca8013196a 0x30c0dd8177037a 0x27439882550166 0x2f3a009c0a10eae) (w 0xc8c3c583651532 0x14ac0318bcd0a3a 0x4c3a280430ece 0x3e204ec4f90b02))) (q (q (w 0x28627782ff0472 0x2763cb809d0ee9 0x2364134811104d9 0x1cc2059c18311f2) (w 0x10c31780b3013a 0x1acc00987450bc6 0x2c3c1448756813b 0x1d9c25a813b027a)) (q (w 0x30e00987450086 0x13c407c81131129 0x12a406180c9949a 0xcac11a812f02be) (w 0x18c43cb864502de 0x1d142f180430c5e 0x2743ca86b30026 0x14340bf84f2819f)))) (q (q (q (w 0xcfc09a81130b36 0x2bcc0b1826b19e2 0x1e54067826d05da 0x1acc3178631013a) (w 0x178c00987450086 0x159c50d80f8813b 0x1acc09e80c315e6 0x33e00987450c8a)) (q (w 0xa1a06dc56f0f45 0x2c3c0d28757128e 0xedc29c85670ad2 0x1994343866103d2) (w 0x10c3b38235009a 0x5f453e86770c8a 0x2e6425a80db0a06 0x4c3a2809d0aa6))) (q (q (w 0x7a41db8538809b 0x33c2b386630d0a 0x1914021804d0186 0x36c281817d0cee) (w 0x4c3a2809d0aa6 0x7a44e18538809b 0x9aa061c6630d0a 0x4c3a282ed14da)) (q (w 0x38e1dc8676819f 0x1ac2cc889d0ead 0x15a40af879509ea 0x3e411d80c303a2) (w 0x36c02680cf01c6 0x19dc2a9850302fa 0x10c3598645013a 0x29b2026c0130e8a))))) (q (q (q (q (w 0xbb4579826b0bd2 0x4c1c4874480d7 0x27601d804d0c02 0x1d1432286b3034d) (w 0x158c3ee85dd0026 0x4c3a280430ece 0xec02686010916 0x3c2498be08187)) (q (w 0x112c3c040cf82fa 0x2740be80c3019e 0x1d9c35986450c02 0x1d14026848b0086) (w 0x4c2009c03b0026 0x53c3d3403b92d2 0x1db417580248087 0x136a04ec4e5067e))) (q (q (w 0x2c13740c38bfe 0xc4c19c40cf8012 0x182400940db82be 0x5cc0d5805d01c7) (w 0x5cc07140e5855a 0x17fc0e180c281e3 0x3f620b84088187 0x51407280c301e1)) (q (w 0x3f607e80a281cb 0x42e0b9825b0025 0x1e41c281f50361 0x436072817304c2) (w 0xc74085818d017d 0x1482087c0fd01ca 0x2fc1c981c300ae 0xabc2db8b030b66)))) (q (q (q (w 0xd2c1a2810f021a 0x15e07e80e50a66 0x6c43df81f51681 0x43e13082a315da) (w 0x43c088c31f0c11 0x15c5bb85b30386 0x5cc00982610b5a 0x4a02bc4fd01ca)) (q (w 0x7ea087c1730222 0x2ad43044111935e 0x42c0b98013021e 0x34a02bc0570227) (w 0x7745ac8c4b0b6a 0x2a2c2d68449068a 0x1e416c8543021a 0x44c07e8261164a))) (q (q (w 0x39402b8215003e 0x984151817300e2 0x1c618d807080f3 0x16c1f883450729) (w 0x1e42d6831d12d6 0x98410a801f09fa 0x44c03881b100ae 0x2fa03cc0e502e6)) (q (w 0xabc2368ba31896 0x1e408782a3070a 0x39413080710362 0x5cc07e811300ae) (w 0x5cc3e180e280af 0x34a02bc057021e 0x15c05140718bfe 0x112c107822680af)))))) (q (q (q (q (q (w 0x17fc3e180710186 0x1e6071831f00ae 0x29c17b869300b5 0x1c44b4844b07fa) (w 0x98403c85ff0f86 0x15e071831f00ae 0x15e02b81b90145 0x112a038c09f01c5)) (q (w 0x152a038c0710bfe 0x17a03cc3d5078e 0x16a461d87d10692 0x17e0f982d705b6) (w 0x3c204fc0710215 0xd3436740a780e2 0x38c2fb87c5059e 0x27c03884fd02e6))) (q (q (w 0x30e2c386ce817f 0x1f7429e82db0c12 0x1efc04f81c3023e 0x1c40b98013017e) (w 0x1e3400a8c66817f 0x1fb410b872c802b 0x34c3f6872481a7 0x1fb42fd872c81a7)) (q (w 0x1d0c055843e81cb 0x5c00a80d301ca 0x12d418081070aa2 0x14f407883eb0f8a) (w 0x4442d6841705ba 0x15c08f8173017e 0x1f743df84fd0926 0x27c0e181450032)))) (q (q (q (w 0x1d4210409f80e2 0x1d41cf872c80eb 0x30c2fc4075802e 0x12d425d87c50bfe) (w 0x1d205fc07102e6 0x38c2ff85db05c2 0x23fc163807880eb 0x176c2428c7d0ace)) (q (w 0x229402185ff0386 0x6402b85af00ea 0x660388173013e 0x5428c87fd0909) (w 0x5c00c80a70bfe 0x27c038817300ae 0x96c0e14015817e 0x4c00a8145002f))) (q (q (w 0x5a00ac07102e6 0x5cc00980150926 0x17fc206401580e2 0x5cc00980150c12) (w 0x13c200ac0a300e2 0x173404c401783ca 0x66002804d002a 0x10e00285cd0099)) (q (w 0x5404c80190b21 0x6606b84a8802b 0x33bc1b78b651019 0x136002804c80af) (w 0x182a038c01503d5 0x17c44ce40758576 0x5429840798dbe 0x27e00a85348133))))) (q (q (q (q (w 0x11c2051c0150a5d 0x5430040a7802a 0x30e00a82be817f 0x23f2069c0151721) (w 0x5440440d7802a 0x39600a83c481c7 0xe2a078c01518a9 0x2c444ba4015802a)) (q (w 0x6ac5d4820b008a 0x87a022c01d0a56 0x103c0cb40fd895e 0x2c627e80b08217) (w 0x175a086c03f05e1 0x240e5410f8016 0x1600281528013 0x352088c2610c1d))) (q (q (w 0x4402b40ad815a 0x356283854080af 0x192000c0010255 0xac0db40658b52) (w 0x44e20a80128057 0x4a08dc3a70025 0xeb40094125899e 0x4d626980128257)) (q (w 0x4a09dc4ab0025 0x12b4009413d894e 0x4e2478012828b 0x4120a4c4750761) (w 0x11d4080410588ea 0x40e23a81028203 0x15a0a7c4750965 0xb4015405788ae)))) (q (q (q (w 0x14c12181468057 0x167c1de85a2805b 0x51e450804c80a7 0x230a0a9c49909c9) (w 0x17f42b186df03e2 0x136422b8bb50076 0xec2b181e082b7 0x3f422b86cf1516)) (q (w 0x4dc0e6417189b2 0xda433e8683059a 0x24c420581e082e7 0x5fe07e84571516) (w 0x5fc3a0849507a5 0xd9c36785510e86 0x1d1c02683d90656 0x5ba0c0c365028e))) (q (q (w 0x19ec03e81cd04da 0x9dc1b481730d06 0x158c0bf407d91ea 0x115c26c86cf0076) (w 0x1a9c3a1807d0e82 0x6041b281470e8e 0x1342e6873d0e7e 0xc04144873a82e7)) (q (w 0x173439e85fd161e 0x3cc062417f809a 0xf940e4864b0d0e 0x107c1ab8277096a) (w 0x1d0447a849502fe 0xa4c2b3857302e2 0x2c5c3a181730a1a 0x51c29b87470bc6)))))))) (q (q (q (q (q (q (q (w 0x1cfc02685cd0e7a 0x9dc46b809482ff 0x5c43a088f5092a 0x15d42b9804d0e86) (w 0xb3204ac1470e8e 0x16541c883e502f6 0x22fc13b8b5b1482 0x2820bdc57511ea)) (q (w 0x78c280855f0b2a 0x15cc1f281d10ce6 0x4e442c40a18aea 0x2540bd80a10266) (w 0x173439e87470d4e 0xa0204ac73f009a 0xa140cf88f50212 0x5cc39d87410a22))) (q (q (w 0x12dc58781d902e2 0x25425a84bd090e 0x1d1c35385730aea 0x1342e6873d028e) (w 0x22ac39d40958e7e 0x6440b984b70a8a 0x1d1c353850f0a1a 0x4ce02685cd0e7a)) (q (w 0x26c09985670129 0x18f4341409582fe 0x54a044c36b0112 0xed41d04133892e) (w 0x2bc039847b0b92 0x19f434186870c8e 0x1d0a0a3c3db06d6 0x16045e6851d01b2)))) (q (q (q (w 0x25439f804d09f2 0x21920a9c04d1142 0x26c05b828b1692 0x117c27d8453016f) (w 0xddc5c5873b0072 0x54c29584b5090e 0x28aa0b9c0950e7e 0xe427d80b7082e)) (q (w 0x14ac1bb8b8b0e76 0xe604a873f02a6 0x58c24c80e9022d 0xb34090806f00e6) (w 0x100c202836b0cfa 0x128a037cb23162e 0x248c501826d07d2 0x5e4591806f05fe))) (q (q (w 0x2cd40c882511576 0x2c8c1b285c90e92 0x1c940b980390e86 0x13439f81530a56) (w 0xe604a85090d4e 0x13e428c825d10e9 0x25601c855100df 0x17f445e802f00b5)) (q (w 0x51a017c8e7151e 0x2c8c43088bf02be 0x2de25b80c7087e 0x26641418421155a) (w 0x14244cc804d092a 0x2540ce825d005e 0x3dc5a140e98072 0x2ed42c588e706fe))))) (q (q (q (q (w 0x54e18f848c81ef 0x241204ac09501d2 0x237c39a40e9882e 0x12320b9c5530e3e) (w 0x154c0774179961e 0x1b7c074817882ff 0x1e7403e850c82f3 0x6064cc881b0aa6)) (q (w 0xf640c088af17b9 0x3a40bc85670b1e 0xe436f8439009a 0x5fc4d14179812a) (w 0x15444f685d507ae 0x124c0bf84f08303 0xd1c2a881810bc2 0x97420b85ad06a2))) (q (q (w 0x17f42fb84b5005a 0x1232016c0e9064a 0x3a40168241131a 0xb601c8179064a) (w 0x2c5c04d81530539 0x9741538153809a 0x4e44b3838e82f3 0x5cc0bf879d0e3e)) (q (w 0x21542a9855f0aba 0x5e40a982a5162e 0x9740268aad096e 0xb604a802d0072) (w 0xa7c07081c70361 0x10fc03b809b184a 0x256153825d0842 0x960b1815f0049)))) (q (q (q (w 0x20a070c4651069 0x2ec07240838942 0x4d4092805a8177 0x21409f88ee824b) (w 0x9fc1528cb4826b 0x26344178c2304f6 0x1f241dd413985ea 0x3dc017413f8566)) (q (w 0x54e133826c805f 0x4f2095c12b0a8d 0x46c02041738b8a 0x160c095411b8a8e) (w 0x15e40aa412b89f2 0x5e61ae816682ab 0x25a421881270bc1 0x103c2d8417f8082))) (q (q (w 0x5fe2b2817e8303 0x116c249818117b9 0x2c8c286878f01da 0x109419e418d809a) (w 0x165c01284f50932 0xf9c2ba859501da 0x1512005c2090016 0x12d445d418f896e)) (q (w 0x63c3c789310302 0x740ed82ab0eb6 0x168c501824b0e6a 0x6441b286b7009a) (w 0x124c034419788ca 0x119408581810446 0x270404d88aa8217 0x1e3c2a2843f091a)))))) (q (q (q (q (q (w 0x1e7435b855f0216 0x24c43c7410b8322 0x100c08584b5096e 0x143c5ee8465032e) (w 0x1340c683650016 0x5dc35b855f0aba 0x221c026400b8f3a 0x42c00589988217)) (q (w 0xba2005c5050cee 0xc2c065418195e6 0x63625e82348197 0x14ac1f7406980d2) (w 0x1e745ee840108ca 0xaec11885a301de 0xa1c034824f0eda 0x48424983d30196))) (q (q (w 0x1cd417082ed0bc2 0x154435b88d904d6 0x22a034c55f0aba 0x65439a408b8212) (w 0xe4177861312b6 0xb842ed808b00d2 0x1db419b816501de 0x93c2a8875b0616)) (q (w 0x70433581590c72 0x26642ae855f0d6e 0x13ec00540698216 0x301c13084130b5a) (w 0x266419e8cd301de 0x2f9a005c02d0216 0x10fc04d85050ada 0x1de4017878f096e)))) (q (q (q (w 0x301c28782610f3a 0xc04182822f0466 0x2e127802d0016 0x1d6c034830b1709) (w 0x2e12785510016 0x10da034c2fb0c21 0x2fc2ee408b86c2 0x42e22b81308197)) (q (w 0x33e2098cc47013d 0x1a4c36786df1786 0xd74053419589b2 0x13f4196843500ce) (w 0x5ac049812d0826 0x18540068b7d0ac6 0x2f20cbc2f504be 0x5720a1ca8d0286))) (q (q (w 0x16041ba415d89fa 0xd1421841998a32 0x8f44d2419d802a 0x22a068c11101a2) (w 0x29c0ce408b8122 0x6762e280708223 0x1544209891501c5 0x6cc0ef419f8bc2)) (q (w 0x4043e441a58432 0x181a0d3c04d00aa 0x35a0d2c1a504ea 0x540d381a50296) (w 0x8427d83470146 0x97c0cf8bcb00ce 0x123406581690bc2 0x16b41a380e281af))))) (q (q (q (q (w 0x249a0a5c41304ba 0x2e2414885fd0ace 0x5a612e840f00ce 0xa8c0c887d50eed) (w 0x9e40b485f1088a 0x1de4281817718da 0xbc0338347085e 0x35c12e814b081e)) (q (w 0x32c2ee85e10aa2 0x5ac082812c81af 0xd040a18b4700aa 0x24c0cb8111002a) (w 0x178200ac04d16fa 0x1f1c05a4105846e 0xd45e5810501c6 0x2d606b85e10aa2))) (q (q (w 0x5427e825d00cd 0x24c06580b50222 0x3c200ac0d716fa 0x97c5f880b58312) (w 0x2d605a827e81af 0x38e25780d712d1 0x171455140f1891a 0x402082c015027a)) (q (w 0x101c00b41118646 0x5e00a813d0926 0x1c5446b88271151 0x124c03b842b002e) (w 0x5200bc0150826 0x232a078c01701e2 0x5c078825d005a 0x323a078c10504ca)))) (q (q (q (w 0x4f4246810d0222 0x3c404889690962 0xd2078c015020a 0x4460788105817e) (w 0x30421980190f61 0x7c403240a7814e 0x16a42c0837d127e 0x12a46678ba080cb)) (q (w 0x1d8205ec5a9017a 0x10cc04d803d0c0a 0x15342a483430032 0x95c6204019841a) (w 0x2f402a81b30032 0x40c05380650146 0x4f407180b50b52 0x25a42b180350826))) (q (q (w 0x12c40b6802101e2 0x2d3c00b80150222 0x404086401781e2 0x244258813d001a) (w 0x25a400b811101e2 0x104c3f28c41002a 0x5c04880690436 0x6600a80f112d2)) (q (w 0x16a412f81991881 0x86c034809f0032 0x158c08880170122 0x5600a896901e2) (w 0x5e065819d0279 0x4a00cc09907d9 0xd7421a40138686 0x18421940218826))))))) (q (q (q (q (q (q (w 0x4428581770826 0x1e3a008c09108ca 0x1342e4871f1302 0xd600b804f00ee) (w 0x5241fa83f70281 0xd4068848c809f 0x5408585e1002e 0x7c27d801880ab)) (q (w 0x6612e8d0d0b5a 0xd402b81950919 0x104c216842b0032 0x5402a8969095e) (w 0x242c3c74019802e 0x13c026401f9646 0x15c00f81ac806b 0xd40ff816706ca))) (q (q (w 0x12bc07180b506ba 0x54209802112d2 0x7e00c8017009a 0x5dc132802d0a05) (w 0x7c00c825d04fe 0x5e00a8011002e 0x2df404980210029 0x41400b4019802e)) (q (w 0x34254838c803f 0x1734593402184be 0xb402b8066805b 0x1dc27e801f0042) (w 0x644b4813d002a 0x2b9c3b2401f802e 0xf42e6802d8e26 0x15c1ae81050866)))) (q (q (q (w 0x5400f80d7016a 0x104c2578969027a 0x5c5a780170032 0x1c8a008c0150022) (w 0x684008401592a2 0x171c5f28338802f 0xbd415082e1002a 0xc0c01640158022)) (q (w 0x7e0f283388033 0x7c07a82cb0079 0x5417089ed095e 0x96200fc01105ea) (w 0x4ca016c33902ca 0x1d5446b84cb12ce 0x215419f80190492 0x3f40168c1d02ca))) (q (q (w 0xb8400a804d003e 0x84400889ed05ea 0x5a00ac01105ea 0x10c3b04017820a) (w 0x54045801705ea 0x4600889ed095e 0x561a183470a99 0x112c070860d17b5)) (q (w 0x4740098434802f 0x9ac45a4013824e 0x7e15580448033 0xb8422580110031) (w 0x144c21a80770bba 0xb60388173017e 0x4a01ac01106c5 0x11042ec87bf0b8a))))) (q (q (q (q (w 0xb405f8071006a 0x151a009c07102e6 0x4a016c4fd074a 0x126443040138826) (w 0x54c054403582c6 0x101c02640438992 0xcc402440458026 0x2ac14385a70616)) (q (w 0x1d440c88ae7113e 0x126026822d166a 0x2ac027c0a100e9 0x132c38a4055913e) (w 0x6c428782ab0142 0xa8c27f829d0322 0x1543a88261063e 0x26c3bc80490eee))) (q (q (w 0x2c8c58b803506ca 0x1dcc322804d0836 0x206402685c90072 0x11602280110026) (w 0x1260bc83ab0d9d 0x2f3a02bc2ed04d9 0x2bfc56840498092 0x3b4579816305da)) (q (w 0xea030c26d0aba 0x1c6427e8465071a 0x159c20d835905a2 0x18428083690a1a) (w 0x7440ec86710cfe 0x12a201dc6450d62 0xb841308b0f001a 0xec15d8cf10eaa)))) (q (q (q (w 0x11dc3c780490f1a 0x12dc25e84b90b92 0x4c01c804d096a 0x6ba01dc011008a) (w 0x160427c8b35110a 0xe62024c557045a 0x100411080e703ae 0x13bc0f9801d02ae)) (q (w 0x29ba032c17710c2 0xf64280800b0aba 0x7439b83cb06aa 0x119450987350a56) (w 0x2e026889f18ca 0x30c39a84651425 0x98418f856d053a 0x191401a800b0eb6))) (q (q (w 0x11458b809b0092 0xec21e83650072 0x4c02685c90022 0x1c7c15581b08017) (w 0x28458784cb00b2 0xa740c8850f0ace 0x144130831f0546 0x26c20d879d00aa)) (q (w 0x1342e4803b162e 0x4c00580111032 0x17540328732803b 0x284c47d849312d2) (w 0x31a4232860d002e 0x10f41b28b170136 0x124c00b40518896 0x290403987ad018a)))))) (q (q (q (q (q (w 0x704003868504ce 0x5f4054855d04da 0x15401e8a1311f6 0x178c20d80350c8a) (w 0x172458b82c10072 0x4c02684c91032 0xe402280510022 0x2c008804d0076)) (q (w 0x141201ec01d0026 0xe1c003833f004e 0x132c168896709ca 0x1c7401a864502ca) (w 0x3fc0af8858804f 0x9c28780518142 0x6440d881b50556 0xc7c15184ff053a))) (q (q (w 0x106c00e803d04c2 0x13458b809b087a 0x4440c80390076 0x122005c0130016) (w 0xf6c094401d86e2 0x58427a80c90722 0x1014012402782ca 0xf627884ef07a6)) (q (w 0x13d428685990229 0x9e01e8165004e 0x9c38c8465002d 0x1ac415d803d0926) (w 0x1262a88790802f 0x5bc0be83690aa9 0x19ec02488f90a06 0x13d406484030cb6)))) (q (q (q (w 0x25a40a8871902ca 0x1d54130831f134e 0x297c00e878d002e 0xec00586b10c8a) (w 0x4c0088039009a 0xcec026400b808a 0x116c33740178026 0x27c0d486df09aa)) (q (w 0x1fc41be80fb16fe 0x2c00980170b02 0x5c130802e802f 0x45a00bc0130016) (w 0x1264176808108f2 0x9c25e84b9013a 0x19140b282d10576 0x1343a887150eee))) (q (q (w 0x4400b881b0072 0x11cc19d40178026 0x5e009804d002e 0x17c00a80b10d9d) (w 0x25a425885d503e6 0x116c225860d011e 0x4c02680170676 0xdbc0ff40158016)) (q (w 0x5fc0a4819506ba 0x2a2c26c8457009a 0x17b44c3401781fa 0x115c00b844b02e2) (w 0x2e009800b002a 0x13d424c81210319 0x120a00ac02509ee 0x5e0c985010772))))) (q (q (q (q (w 0x7615d80ad162d 0x1234005c4130015 0xdf45c78454805f 0xee47380f70bfa) (w 0x2f52022c0470e69 0x12601780110016 0x2cd406f819109ad 0x2c8c20983650fca)) (q (w 0x17342c0804d0eca 0x103c01d4055809a 0x44005804900aa 0x10a017c013005e) (w 0x1d9425b8b17006a 0x70424980c48077 0x157434282e10bc2 0x2a4136826b0aa2))) (q (q (w 0xd426480731482 0x1d9401d84b7162e 0x162426a403b8836 0x10e22b815b06de) (w 0x148c522859b0065 0x140c00380150002 0x5f409b8a1b14e6 0xd426480510006)) (q (w 0x10c3b2803b096e 0x106c3b486450ec2 0x123429b881b0bc6 0xe4005802f0092) (w 0x17340088013009a 0x140a001c013009a 0x1efc08d400797ba 0x9b411f81208017)))) (q (q (q (w 0x1394136859e8023 0x2943a4401383a2 0x325455d402f8b86 0x15c58340338e5a) (w 0x744059861b1756 0x2b5c029839a8077 0x10e188824f19e2 0x1261ed83dd0879)) (q (w 0x295a029c3771369 0x4641374055893a 0x26aa02bc085150e 0x32a02cc0710006) (w 0x227c241405f85ea 0x19142e181930eb6 0x1f2c0df89eb14b2 0x137c672406580e2))) (q (q (w 0x6d4601801f10aa 0x1c445a8065005e 0x1642a8805f003f 0x60c0be85ee80cb) (w 0x9a456483150156 0x2ba033c4c1019e 0x9b400c863f00fe 0x25e452c805700ce)) (q (w 0x142400f8aad01b6 0xb8403888b5019e 0x2fc03286150bbe 0x236c13f401980b2) (w 0x10410e8a8b04be 0x124c02c8551003e 0x4ec54585db0032 0x6605f8019028a))))))))) (q (q (q (q (q (q (q (w 0x6200fc2f50bb5 0x11c38f4019833a 0x141c2e184df0ef2 0x26ac03888b5036a) (w 0x7ba017c071005e 0x17c1ea814f0226 0x15444b9802f04be 0x11202bc0190006)) (q (w 0x1c7c0358bdd051a 0x154c2ae86b7026a 0x7c4d5802f1942 0x2fc038800300ae) (w 0x48a00cc48d0032 0x170c3c7879d0982 0x1c400c881b00b2 0x108403b80dc805f))) (q (q (w 0x32c1ea84930082 0xbd412f801f05fa 0x21341b4401f817e 0x17a41c8843a8083) (w 0x19f402083130622 0x7c3a48a590b76 0x1e74287802b0a1a 0xbc21c80590b86)) (q (w 0x1c400c856b1036 0x127c52a4019891a 0x5a00fcb5b01f2 0x41c008826d0062) (w 0x227c005815503a2 0x15dc357830f0b8a 0x171c3b1838d0af2 0x13d2005c5670982)))) (q (q (q (w 0x140c2ae8595004a 0x1ec3a08c950c8a 0x2c3a98771040e 0x1abc27c877f0982) (w 0x2e2bc85770ace 0x6443b181a30065 0xddc02985c7110a 0x6427c80710006)) (q (w 0x6400585670ee2 0x2e0018071017e 0x612008c2010e59 0x286c579809d09ca) (w 0x2134263807b0e82 0x5e357830f038a 0x8d4322806b0241 0xc4450d84030e82))) (q (q (w 0x13342f5843b00f6 0xbe357877f0982 0x4646080110ee1 0x49402d81fd0175) (w 0x442a88acb0256 0x1d4c01785c50226 0xc0058cab002e 0x6427c80bf00e2)) (q (w 0x4ec4f689a88017 0x13da008c8c5028a 0x2162018c02507a2 0x27ac2818a3f004a) (w 0x17942f385790aee 0x206c01840258a0e 0x15742ca81ed02aa 0x15e42bb80250abe))))) (q (q (q (q (w 0x10ea012c00b00e2 0x10626280318806 0x17a4022c4e51a69 0x131c243805780d6) (w 0x4a02cca1b1052 0x17ac5ad83130622 0x10450d882900b2 0x2fc03885c50022)) (q (w 0x9400580418032 0x394515873e80b3 0x17e39d82890136 0x17c022ca590089) (w 0x131425a85c50226 0x17e50d85e9098e 0x1cec18983110045 0x7142f5843b16b6))) (q (q (w 0x1392011c81900be 0x39419e809b1852 0x12d40fe870f146e 0x131402284c7098a) (w 0x171408985e9098e 0x100c00940459436 0x10ec5ad83130622 0x206c02280138bd6)) (q (w 0x17140088a1b0046 0x6405f80710006 0x2e02c80250016 0x4600c80bf00f5) (w 0x51409d8a8b1351 0x17142e387690386 0x6400580bf0ae2 0x20b4014402380e2)))) (q (q (q (w 0x5943f180cd09ca 0x115404d80b90e2e 0x9625a84c5098e 0x17ac18980310075) (w 0x1d4c1b280250afa 0x1914287884b0226 0x1d0401780171436 0x5e2e2881b0f06)) (q (w 0x10c0e6868306d1 0x1d1c287884b0056 0x131c26285c71036 0x206c26284c700ae) (w 0x10421c80131436 0x8c00b881b1436 0x640058011017e 0x29ba005c00300e2))) (q (q (w 0x1c7c07780830eda 0x11f401f818b180a 0x254c2a88615023e 0x6ec0bb813f0a06) (w 0x23d424a807707a6 0x1e143ad8277049a 0x12342e482f504be 0x46005804d0006)) (q (w 0xbd418f80050271 0x1612e800b0006 0x812008c011091a 0x12dc3f58717011a) (w 0xc005804d0efe 0x18542a882f516fa 0xaa429f810e8027 0x68c3c185030576)))))) (q (q (q (q (q (w 0x16c18083d9012e 0x99403c891b0bfa 0x1abc12f800d0952 0x2c02684970932) (w 0xbd400888c50006 0x4c24986150aa2 0x2cd2009c0110926 0x5e2ab8063035e)) (q (w 0x2ac00b804f0f05 0x2c8c58b877106ca 0x1343bf84b7113e 0x61a00bc7530d5e) (w 0x2b5a00cc503012e 0x157413680150b36 0x12f40e886510032 0xaec154803d0a7e))) (q (q (w 0x17f418081a30f06 0x12a4132832100f2 0x1abc17a825f001a 0x44026801307a6) (w 0x1d4c00b80030016 0x4412f800d0006 0x132009c2f50016 0x5e009800b092a)) (q (w 0x13e403180210315 0xbd4005825f001a 0x1dcc06c80d28033 0x12a402684f90032) (w 0x2c17a825f001a 0x2c8c251801e801b 0x1e341e9855f096e 0x63c2ca850e8033)))) (q (q (q (w 0x143200fcb23117e 0xf4c2af807d01da 0x9342818019003e 0x254c29140199052) (w 0x1d641e98b5b1482 0x3400c82490eaa 0x1dc0dd827b02ee 0x934414842104ee)) (q (w 0x13400b825f05ea 0x36009800b0022 0x44006841702b9 0x4240758510801b) (w 0x5e1f0804c8027 0x2c0268003092a 0x2ac0444019801a 0x2b9c5918b17006a))) (q (q (w 0x7e21083d305aa 0x2c5c055817b00e9 0x7c2e68765096e 0xa200fc2771052) (w 0x238c128830b020e 0x84c3948287127e 0x2f34029852b0322 0x160402685cd0ec2)) (q (w 0x9dc12683d309f2 0x312010c00b009a 0xc0407985fd096a 0x173432586870ace) (w 0x8d40e4850d0026 0xf4c16982bb00fa 0x178c00f84390042 0x1084414824d0a6e))))) (q (q (q (q (w 0x1244005804d04ee 0x6400b800b009a 0x2c00882650006 0x141f0400d801a) (w 0xc005804d001a 0x7dc1a7854e8027 0x13e418b806f0ac6 0x2c27f80050b02)) (q (w 0x13424a8012802f 0x25438940198016 0x12dc43080c702ae 0x5c2e684210eca) (w 0x44006800509fe 0x4c005804d0032 0x16006801101d2 0x3624a80b70ec9))) (q (q (w 0x2c5c45f80c7028d 0x125421084b71646 0x4e3c682770023 0x2b6a00bc4b90319) (w 0xbac45f81590092 0xd5c230843d04d2 0x107c3f084b7010e 0x125435b878f0842)) (q (w 0x13400189850b92 0x1424002800b0072 0x13400189848033 0xa3439a401f8016) (w 0x21420f804706ae 0x10843bc8295010e 0x7c2e484950d6e 0x2c01c804d0032)))) (q (q (q (w 0xf4c2914019800a 0x1f8413b8645049a 0x1542e484950f3a 0xe4026801f1052) (w 0x6600c80050016 0x18c02981910065 0xcc2958770803f 0xd9459a851d0322)) (q (w 0x13e42c0804d1646 0xa1c0c88b7e8043 0xdf409840238b02 0xc045e786df01f6) (w 0x1dfc3f8801f0046 0x1d4c2e687630042 0x7e27c8581009a 0x79c0e8819b02e9))) (q (q (w 0x862a8854907a6 0xf4c281836b006e 0x140a011c67b092a 0x11c39340218042) (w 0x844f48751051a 0x191407c80090046 0x142440c824d08c2 0x23d454e805509f2)) (q (w 0x9dc24a841f0fc2 0x7c02680390b02 0x7600e8b228013 0x13d419983350301) (w 0x4841c883e50b46 0x16641b4850c803f 0x7c025889d002a 0x9c33d8001003a))))))) (q (q (q (q (q (w 0xaec11c847701f2 0x42413540018c8a 0x169406a8333066a 0x7441c8806109ee) (w 0xf4c01e84bd002e 0x615d86450002 0x764286867f06d1 0xcfc1e9830d0b32)) (q (w 0xd457982ed09ee 0x415d81630932 0xa1a000c7530f06 0xcbc3ac830b0336) (w 0x1f8400783d30a46 0x154322849504ee 0x20640048001049a 0xc00c8039009a))) (q (q (w 0x132000c0050016 0x6ac0194009930a 0x239c5e7400f8322 0xd94591877f01ee) (w 0x134004800f166a 0x400180050016 0x1e3c2bd871e8013 0x1384008888d000e)) (q (w 0x2a7447a8277083e 0x1342848283092a 0x2f3c07b800c800f 0x3cc06284b5161e) (w 0x125447a827707a6 0x70432486850b9a 0xa0c2f1864501f2 0x15412688290a12)))) (q (q (q (w 0x160429b8039009a 0x40028039000e 0xf82003c0090016 0x26c28781911156) (w 0x13425b8b1700a2 0x6a004c7830d5e 0x30c0b280cd036a 0xa8c04d80b90e2e)) (q (w 0xf94287819100ba 0x3618f82610c2e 0x286c54585670299 0xb4545400f8766) (w 0x4bc254814d0fba 0xf840078121001a 0x1914004877f130a 0x1c02686af0f06))) (q (q (w 0x2c00280390002 0x173403640098006 0x13c41e98cf1097a 0x58c24c8af305da) (w 0xe402685e30012 0x1400082830016 0xe00180070f06 0x148c39982290025)) (q (w 0x1f8432283d3051a 0xa0c24a8a9d04ee 0x13412680551052 0x1c000800b0072) (w 0x3000a 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2107574 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u6 Z1069 6),Z2011,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z433,(R Z1321 u122 122),Z2306,Z3649⟩,⟨(R (R Z628 u69 69) u73 73),Z1534,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4005⟩,⟨(R u50 Z858 50),(R Z1797 u67 67),Z2843,Z4114⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1105,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3375⟩,⟨Z480,(R Z1373 u123 123),(R u48 Z2342 48),Z3900⟩,⟨(R u70 Z670 70),Z1575,(R Z2644 u123 123),Z4029⟩,⟨Z916,(R (R Z1875 u5 5) u33 33),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4157⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u71 Z1152 71),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3424⟩,⟨(R (R Z524 u67 67) u73 73),Z1428,(R u48 Z2388 48),Z3945⟩,⟨(R u71 Z714 71),(R u97 (R u65 Z1670 65) 97),Z2736,Z4052⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u6 Z1924 6),(R Z3103 u123 123),(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z1255 121),Z2259,Z3505⟩,⟨Z574,Z1481,(R Z2431 u112 112),Z3983⟩,⟨(R u48 Z752 48),Z1730,(R u126 Z2787 126),(R Z4078 u36 36)⟩,⟨Z1001,(R u7 Z1971 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z1001⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1076 6),(R (R Z2061 u112 112) u120 120),Z3320⟩,⟨Z442,(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),(R Z2323 u125 125),Z3670⟩,⟨(R u6 Z638 6),(R u32 Z1538 32),Z2594,Z4013⟩,⟨Z882,Z1835,Z2847,Z4122⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1118 7),Z2150,Z3382⟩,⟨Z487,Z1405,Z2362,Z3909⟩,⟨(R u70 Z677 70),(R Z1581 u96 96),Z2682,Z4034⟩,⟨Z931,(R u97 Z1889 97),(R u121 Z2943 121),Z931⟩⟩,⟨⟨(R u7 Z295 7),Z1158,Z2209,Z3441⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z1457,Z2393,(R Z3955 u36 36)⟩,⟨(R u71 Z723 71),(R u97 (R u65 Z1679 65) 97),(R Z2748 u125 125),Z4058⟩,⟨Z981,(R u70 Z1941 70),(R u61 (R u57 Z3122 57) 61),Z981⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),Z2269,Z3524⟩,⟨Z579,Z1487,(R u48 Z2439 48),Z3987⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1768 u33 33) u36 36),(R u56 Z2807 56),Z4084⟩,⟨(R Z1025 u5 5),(R u7 Z1978 7),(R u61 Z3227 61),(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1091 70),(R u121 Z2096 121),Z3327⟩,⟨Z463,Z1354,(R Z2328 u125 125),Z3825⟩,⟨(R u6 Z650 6),(R u32 Z1543 32),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4017⟩,⟨Z898,Z1846,(R Z2856 u120 120),Z4129⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1129 7),(R Z2166 u122 122),Z3388⟩,⟨Z496,Z1415,(R u126 Z2374 126),Z3919⟩,⟨(R u7 Z688 7),(R u32 Z1590 32),(R (R Z2695 u114 114) u120 120),Z4039⟩,⟨(R (R Z947 u67 67) u81 81),(R Z1902 u69 69),Z3095,(R (R Z947 u67 67) u81 81)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1174 32),(R Z2220 u123 123),Z3488⟩,⟨Z556,Z1466,Z2420,Z3967⟩,⟨(R u71 Z730 71),(R u97 (R u65 Z1685 65) 97),Z2753,(R Z4065 u36 36)⟩,⟨Z991,(R u70 Z1949 70),(R u126 Z3198 126),Z991⟩⟩,⟨⟨(R u1 Z373 1),Z1301,(R Z2274 u112 112),Z3632⟩,⟨Z586,Z1512,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3993⟩,⟨(R u1 Z798 1),(R u97 Z1775 97),(R u56 Z2811 56),(R Z4102 u36 36)⟩,⟨Z1034,(R u71 Z1994 71),Z3247,Z1034⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u70 Z1099 70),(R u121 (R u97 Z2107 97) 121),Z3353⟩,⟨(R (R Z472 u66 66) u73 73),Z1365,(R u48 Z2333 48),Z3867⟩,⟨(R u70 Z661 70),Z1560,Z2630,Z4022⟩,⟨Z907,Z1850,(R u56 Z2869 56),Z4137⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1144 71),Z2170,Z3415⟩,⟨Z510,(R Z1422 u96 96),(R u48 Z2384 48),Z3933⟩,⟨(R u7 Z703 7),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R (R Z2723 u49 49) u181 181),Z4047⟩,⟨Z954,(R u6 Z1918 6),(R (R Z3099 u122 122) u123 123),Z954⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1213 u96 96) u120 120),Z2252,Z3496⟩,⟨Z563,(R Z1477 u125 125),Z2425,Z3979⟩,⟨(R u48 Z743 48),(R (R Z1715 u33 33) u36 36),(R u50 Z2759 50),Z4071⟩,⟨Z996,Z1958,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z996⟩⟩,⟨⟨Z424,(R Z1317 u122 122),(R u61 Z2292 61),Z3641⟩,⟨Z609,(R u126 Z1517 126),(R u121 Z2525 121),Z3997⟩,⟨(R u50 Z849 50),(R u97 Z1783 97),(R u56 Z2815 56),(R Z4108 u36 36)⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z2002 71),(R (R Z3260 u123 123) u125 125),(R (R Z1053 u69 69) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1071 6),(R u56 (R u48 Z2019 48) 56),Z3317⟩,⟨Z434,Z1322,Z2309,Z3651⟩,⟨(R (R Z631 u69 69) u73 73),(R u32 Z1535 32),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4006⟩,⟨(R u50 Z860 50),Z1831,Z2844,Z4117⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1110,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3376⟩,⟨Z481,(R Z1374 u123 123),(R Z2354 u62 62),Z3903⟩,⟨(R u70 Z673 70),Z1576,(R Z2645 u123 123),Z4031⟩,⟨Z919,(R u97 Z1883 97),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4159⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1153 71),Z2200,Z3425⟩,⟨(R (R Z526 u67 67) u73 73),(R u61 Z1443 61),(R u48 Z2389 48),Z3947⟩,⟨(R u71 Z717 71),(R u97 (R u65 Z1673 65) 97),Z2739,Z4053⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u6 Z1925 6),(R u61 (R u57 Z3116 57) 61),(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1263 u73 73) u81 81),Z2263,Z3517⟩,⟨Z575,(R u32 Z1482 32),(R Z2432 u112 112),Z3984⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1745 u66 66) u114 114),(R u126 Z2788 126),Z4079⟩,⟨Z1002,(R u7 Z1973 7),Z3211,Z1002⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1077 6),(R (R Z2062 u112 112) u120 120),Z3321⟩,⟨Z443,(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),(R Z2325 u125 125),Z3746⟩,⟨(R u6 Z644 6),(R u32 Z1539 32),Z2613,Z4014⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1839,Z2849,Z4123⟩⟩,⟨⟨(R u6 Z259 6),(R u7 Z1120 7),Z2156,Z3384⟩,⟨Z490,Z1409,(R u126 Z2363 126),Z3911⟩,⟨(R u70 Z679 70),(R Z1584 u96 96),Z2683,(R Z4036 u36 36)⟩,⟨Z933,(R u97 Z1890 97),(R u121 Z2944 121),Z933⟩⟩,⟨⟨(R u7 Z296 7),Z1163,Z2214,Z3443⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1460,Z2395,Z3957⟩,⟨(R u71 Z726 71),(R u97 (R u65 Z1681 65) 97),(R Z2750 u125 125),Z4060⟩,⟨Z985,(R u70 Z1944 70),(R u61 (R u57 Z3123 57) 61),Z985⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R Z2270 u112 112),Z3602⟩,⟨Z580,(R u32 Z1492 32),(R u48 Z2444 48),Z3988⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1769 u33 33) u36 36),(R u56 Z2808 56),Z4085⟩,⟨(R Z1027 u5 5),(R u71 Z1988 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1093 70),(R u121 (R u97 Z2098 97) 121),Z3328⟩,⟨Z466,Z1359,Z2329,Z3854⟩,⟨(R u6 Z651 6),(R u32 Z1544 32),Z2621,Z4018⟩,⟨Z902,Z1847,(R Z2857 u120 120),Z4131⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1130 7),(R Z2167 u122 122),Z3390⟩,⟨Z500,Z1416,(R Z2377 u112 112),Z3921⟩,⟨(R u7 Z691 7),(R u32 Z1595 32),(R (R Z2696 u114 114) u120 120),Z4042⟩,⟨(R (R Z950 u67 67) u81 81),Z1905,Z3096,(R (R Z950 u67 67) u81 81)⟩⟩,⟨⟨(R u71 Z303 71),(R u56 (R u32 Z1178 32) 56),(R Z2221 u123 123),Z3489⟩,⟨Z557,Z1468,Z2421,Z3969⟩,⟨(R u71 Z732 71),(R u97 Z1687 97),(R u56 (R u50 Z2754 50) 56),Z4066⟩,⟨Z992,(R u70 Z1950 70),(R u126 Z3199 126),Z992⟩⟩,⟨⟨(R u1 Z379 1),Z1307,(R Z2275 u112 112),Z3633⟩,⟨(R Z601 u5 5),Z1513,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3994⟩,⟨(R u1 Z804 1),Z1777,(R u56 Z2812 56),(R Z4103 u36 36)⟩,⟨Z1039,(R u71 Z1997 71),Z3257,Z1039⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u70 Z1100 70),Z2117,Z3359⟩,⟨Z474,(R Z1370 u123 123),Z2334,Z3868⟩,⟨(R u70 Z664 70),Z1571,Z2639,Z4023⟩,⟨Z909,Z1851,(R u56 Z2875 56),Z4139⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1146 71),Z2188,Z3417⟩,⟨Z519,(R Z1423 u96 96),(R u48 Z2385 48),Z3937⟩,⟨(R u7 Z704 7),(R (R (R u32 Z1611 32) u64 64) u160 160),Z2729,Z4048⟩,⟨Z963,(R u6 Z1920 6),(R (R Z3100 u122 122) u123 123),Z963⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R (R Z1214 u96 96) u120 120),Z2253,Z3498⟩,⟨Z567,(R Z1478 u125 125),Z2427,Z3980⟩,⟨(R u32 Z745 32),(R u97 Z1720 97),(R u50 Z2760 50),Z4072⟩,⟨Z998,(R u7 Z1965 7),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z998⟩⟩,⟨⟨Z425,(R Z1318 u122 122),(R (R Z2298 u41 41) u173 173),Z3642⟩,⟨Z616,(R u126 Z1525 126),(R u121 (R u97 Z2528 97) 121),Z3998⟩,⟨(R u50 Z852 50),(R u97 Z1784 97),Z2819,(R Z4110 u36 36)⟩,⟨Z1057,(R u71 Z2003 71),(R Z3261 u125 125),Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u6 Z1073 6),(R u56 (R u48 Z2025 48) 56),Z3318⟩,⟨Z437,Z1339,Z2311,Z3661⟩,⟨(R (R Z632 u69 69) u73 73),(R u32 Z1536 32),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4009⟩,⟨(R u50 Z863 50),Z1833,Z2845,Z4118⟩⟩,⟨⟨(R u6 Z255 6),(R u7 Z1113 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3378⟩,⟨Z484,Z1403,Z2360,Z3905⟩,⟨(R u70 Z674 70),Z1578,(R Z2646 u123 123),Z4032⟩,⟨Z921,(R u97 Z1884 97),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4161⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1155 71),Z2203,Z3427⟩,⟨Z527,(R (R Z1449 u25 25) u157 157),(R u48 Z2390 48),Z3949⟩,⟨(R u71 Z720 71),(R u97 (R u65 Z1675 65) 97),Z2742,Z4054⟩,⟨Z979,(R u70 Z1935 70),(R u61 (R u57 Z3117 57) 61),Z979⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1269,Z2264,Z3519⟩,⟨Z577,(R u32 Z1483 32),(R Z2433 u112 112),Z3985⟩,⟨(R u48 (R u32 Z758 32) 48),Z1746,(R (R Z2802 u114 114) u120 120),Z4080⟩,⟨Z1003,(R u7 Z1976 7),(R u61 Z3225 61),Z1003⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1086 70),(R (R Z2063 u112 112) u120 120),Z3323⟩,⟨Z459,Z1350,(R Z2326 u125 125),Z3756⟩,⟨(R u6 Z647 6),(R u32 Z1540 32),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4015⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1841,Z2850,Z4126⟩⟩,⟨⟨(R u6 Z261 6),(R u7 Z1122 7),Z2161,Z3385⟩,⟨Z493,Z1410,(R u126 Z2365 126),(R Z3915 u36 36)⟩,⟨Z682,(R Z1585 u96 96),Z2693,Z4037⟩,⟨Z942,Z1892,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z942⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u56 Z1170 56),(R Z2217 u123 123),Z3445⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1462,Z2401,Z3959⟩,⟨(R u71 Z727 71),(R u97 (R u65 Z1682 65) 97),(R Z2751 u125 125),Z4062⟩,⟨Z986,(R u70 Z1946 70),(R u61 (R u57 Z3124 57) 61),Z986⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R Z2271 u112 112),Z3611⟩,⟨Z581,(R u32 Z1493 32),(R u48 Z2450 48),(R Z3991 u36 36)⟩,⟨(R (R Z791 u96 96) u112 112),(R u97 Z1773 97),(R u56 Z2809 56),Z4087⟩,⟨(R Z1028 u5 5),(R u71 Z1991 71),Z3245,(R Z1028 u5 5)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1095 70),(R u121 Z2102 121),Z3351⟩,⟨(R (R Z468 u66 66) u73 73),Z1360,(R u48 Z2330 48),Z3865⟩,⟨(R u6 Z653 6),Z1552,Z2626,(R Z4020 u36 36)⟩,⟨Z903,Z1848,(R u56 Z2862 56),Z4134⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1139 71),(R Z2168 u122 122),Z3412⟩,⟨Z506,Z1417,Z2382,Z3927⟩,⟨(R u7 Z694 7),(R u32 Z1601 32),(R (R Z2699 u114 114) u120 120),Z4043⟩,⟨Z951,(R u6 Z1909 6),Z3097,Z951⟩⟩,⟨⟨(R u71 Z311 71),(R u56 (R u32 Z1181 32) 56),(R Z2222 u123 123),Z3491⟩,⟨Z561,Z1471,Z2422,Z3973⟩,⟨Z735,Z1693,(R u56 Z2756 56),Z4067⟩,⟨Z993,(R u70 Z1951 70),(R u126 Z3200 126),Z993⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1309,Z2276,Z3635⟩,⟨(R Z602 u5 5),(R u126 Z1514 126),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3995⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1778,(R u56 Z2813 56),(R Z4104 u36 36)⟩,⟨Z1045,(R u71 Z1999 71),(R (R Z3258 u123 123) u125 125),Z1045⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1102 70),Z2135,Z3372⟩,⟨Z477,(R Z1371 u123 123),Z2336,Z3870⟩,⟨(R u70 Z667 70),Z1572,(R Z2641 u123 123),Z4026⟩,⟨Z911,Z1852,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4153⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1148 71),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3420⟩,⟨(R (R Z521 u67 67) u73 73),(R Z1426 u96 96),(R u48 Z2386 48),Z3940⟩,⟨(R u7 Z706 7),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2730,Z4049⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u6 Z1921 6),(R (R Z3101 u122 122) u123 123),(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z315,(R u121 Z1246 121),Z2257,Z3500⟩,⟨Z568,(R Z1479 u125 125),(R Z2429 u112 112),Z3981⟩,⟨(R u48 Z746 48),(R u97 Z1721 97),(R u56 (R u50 Z2765 50) 56),Z4074⟩,⟨Z999,(R u7 Z1967 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z999⟩⟩,⟨⟨Z428,(R Z1319 u122 122),Z2303,Z3644⟩,⟨Z622,(R u126 Z1526 126),(R u121 (R u97 Z2531 97) 121),Z4003⟩,⟨(R u50 Z854 50),(R u97 Z1786 97),Z2824,(R Z4112 u36 36)⟩,⟨(R u6 Z1060 6),(R u71 Z2004 71),(R (R Z3263 u123 123) u125 125),(R u6 Z1060 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1074 6),Z2038,Z3319⟩,⟨Z440,(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),Z2317,Z3663⟩,⟨Z633,(R u32 Z1537 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4010⟩,⟨Z866,Z1834,Z2846,Z4120⟩⟩,⟨⟨(R u6 Z256 6),(R u7 Z1116 7),Z2147,Z3380⟩,⟨Z486,Z1404,(R u126 Z2361 126),Z3907⟩,⟨(R u70 Z676 70),Z1579,Z2681,Z4033⟩,⟨Z929,Z1886,(R u121 Z2942 121),Z4166⟩⟩,⟨⟨(R u7 Z287 7),(R u71 Z1156 71),Z2205,Z3430⟩,⟨Z528,Z1456,(R u48 Z2392 48),Z3951⟩,⟨(R u71 Z721 71),(R u97 (R u65 Z1676 65) 97),(R Z2747 u125 125),Z4057⟩,⟨Z980,(R u70 Z1940 70),(R u61 (R u57 Z3118 57) 61),Z980⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1286,Z2265,Z3521⟩,⟨Z578,(R u32 Z1484 32),(R u48 Z2437 48),Z3986⟩,⟨(R Z787 u112 112),Z1763,Z2806,Z4081⟩,⟨Z1004,(R u7 Z1977 7),(R u61 Z3226 61),Z1004⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1089 70),(R u121 Z2093 121),Z3326⟩,⟨Z460,Z1353,(R Z2327 u125 125),Z3823⟩,⟨(R u6 Z648 6),(R u32 Z1541 32),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4016⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1842,(R Z2855 u120 120),Z4127⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1127 7),(R Z2164 u122 122),Z3386⟩,⟨Z495,Z1411,(R u126 Z2372 126),Z3917⟩,⟨Z686,(R u32 Z1589 32),(R (R Z2694 u114 114) u120 120),Z4038⟩,⟨(R (R Z945 u67 67) u81 81),(R u97 Z1895 97),Z3052,(R (R Z945 u67 67) u81 81)⟩⟩,⟨⟨(R u71 Z301 71),(R u56 (R u32 Z1172 32) 56),(R Z2219 u123 123),Z3446⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z1465,Z2419,Z3961⟩,⟨(R u71 Z729 71),(R u97 (R u65 Z1684 65) 97),(R Z2752 u125 125),Z4063⟩,⟨Z987,(R u70 Z1947 70),(R (R u61 Z3129 61) u62 62),Z987⟩⟩,⟨⟨(R u1 Z370 1),(R (R (R Z1295 u28 28) u58 58) u154 154),(R Z2272 u112 112),Z3613⟩,⟨Z583,(R Z1506 u62 62),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R Z3992 u36 36)⟩,⟨(R u1 Z795 1),(R u97 Z1774 97),(R u56 Z2810 56),Z4089⟩,⟨Z1032,(R u71 Z1993 71),Z3246,Z1032⟩⟩⟩,⟨⟨⟨Z141,(R u70 Z1097 70),(R u121 (R u97 Z2104 97) 121),Z3352⟩,⟨(R (R Z469 u66 66) u73 73),Z1362,(R u48 Z2331 48),Z3866⟩,⟨(R Z656 u142 142),Z1553,Z2627,Z4021⟩,⟨Z905,Z1849,(R u56 Z2863 56),Z4135⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1142 71),(R Z2169 u122 122),Z3413⟩,⟨Z507,Z1421,(R u48 Z2383 48),Z3929⟩,⟨(R u7 Z695 7),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2700,Z4045⟩,⟨Z952,(R u6 Z1912 6),Z3098,Z952⟩⟩,⟨⟨(R u71 Z312 71),Z1190,Z2251,Z3495⟩,⟨Z562,(R Z1476 u125 125),Z2424,Z3977⟩,⟨Z739,(R u50 Z1710 50),(R u56 Z2757 56),Z4068⟩,⟨Z995,Z1952,(R u126 Z3204 126),Z995⟩⟩,⟨⟨Z421,Z1312,(R u61 Z2279 61),Z3639⟩,⟨(R Z604 u5 5),(R u126 Z1516 126),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3996⟩,⟨Z845,Z1780,(R u56 Z2814 56),(R Z4107 u36 36)⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z2000 71),(R (R Z3259 u123 123) u125 125),(R (R Z1051 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u70 Z1103 70),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3373⟩,⟨Z478,(R Z1372 u123 123),(R u48 Z2340 48),Z3871⟩,⟨(R u70 Z668 70),Z1573,(R Z2642 u123 123),Z4027⟩,⟨Z913,(R (R Z1874 u5 5) u33 33),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4155⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1150 71),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3422⟩,⟨(R (R Z522 u67 67) u73 73),(R Z1427 u96 96),(R u48 Z2387 48),Z3943⟩,⟨(R Z709 u143 143),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2733,(R Z4051 u36 36)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u6 Z1923 6),(R (R Z3102 u122 122) u123 123),(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z1249 121),Z2258,Z3501⟩,⟨Z569,(R Z1480 u125 125),(R Z2430 u112 112),Z3982⟩,⟨(R u48 (R u32 Z749 32) 48),(R u97 Z1724 97),(R u56 (R u50 Z2766 50) 56),Z4076⟩,⟨Z1000,(R u7 Z1968 7),(R u126 (R Z3208 u125 125) 126),Z1000⟩⟩,⟨⟨Z431,(R Z1320 u122 122),Z2304,Z3645⟩,⟨(R (R Z627 u69 69) u73 73),(R Z1528 u96 96),(R u50 Z2560 50),Z4004⟩,⟨Z856,Z1789,Z2832,Z4113⟩,⟨(R u6 Z1063 6),Z2005,(R u126 Z3291 126),(R u6 Z1063 6)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
