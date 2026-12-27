import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s2107574 : Store4 := (node (node (node (node (node (lf 548883) (lf 401453) (lf 122609976631447) (lf 3277083)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 140202699612375) (lf 14362001415)) (node (lf 6375858207) (lf 56630151028807) (lf 1941613) (lf 102266795671606)) (node (lf 101716168335497) (lf 15906611405) (lf 876603) (lf 101716168335497))) (node (node (lf 13422952585) (lf 32988905898004) (lf 1794139) (lf 3178821)) (node (lf 84023517546408279781031942) (lf 1564735) (lf 6308986912) (lf 13422362641)) (node (lf 270365) (lf 44535120453701) (lf 8523735143) (lf 139650460008506)) (node (lf 12550774955) (lf 16040714443) (lf 69826438225983) (lf 12550774955))) (node (node (lf 9961593105864873607174) (lf 34088551759894) (lf 999919527894007962) (lf 3211631)) (node (lf 10404369013426501156891) (lf 140200551866543) (lf 6912786470) (lf 11274616856)) (node (lf 3557105701) (lf 8560226109437932765320) (lf 140203773452463) (lf 128657222615126)) (node (lf 7315365933) (lf 14698586323) (lf 3219847) (lf 7315365933))) (node (node (lf 1712273) (lf 136351858475176) (lf 995415378645057692) (lf 12482723845)) (node (lf 6241361941) (lf 40686628405315) (lf 136355080093864) (lf 116559507521576)) (node (lf 12282306727) (lf 5167996997) (lf 1859763) (lf 12282306727)) (node (lf 4228243495) (lf 972894631594852500) (lf 3162383) (lf 4228243495)))) (node (node (node (lf 303109) (lf 97318323159184) (lf 999917878962176150) (lf 3309861)) (node (lf 1237015) (lf 33539064504349) (lf 140202699579599) (lf 16643981319)) (node (lf 10671579287) (lf 56630687883331) (lf 7315742797) (lf 119858981978166)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 17248919741) (lf 6789194545579406164104))) (node (node (lf 630829) (lf 101716973625493) (lf 122610379350171) (lf 3162439)) (node (lf 14362787991) (lf 8523341883) (lf 15772475619) (lf 14362001425)) (node (lf 1368229) (lf 43985364631560) (lf 8523735087) (lf 126457259802696)) (node (lf 15772016811) (lf 8781650092566125297862) (lf 141304358756543) (lf 15772016811))) (node (node (lf 1433759) (lf 105015642742935) (lf 6241869853) (lf 3252619)) (node (lf 120409073901723) (lf 860289795624386718) (lf 128108608413863) (lf 13422362648)) (node (lf 12148088997) (lf 1663051) (lf 1144045712696787118) (lf 128657491050586)) (node (lf 11879686309) (lf 51132995510293) (lf 3318163) (lf 11879686309))) (node (node (lf 14295127719955) (lf 279256166205571098) (lf 8523604059) (lf 14630469637)) (node (lf 12684861595) (lf 5167947843) (lf 495455339819909162) (lf 128654135607336)) (node (lf 127005875314855) (lf 6241755205) (lf 141303956185305) (lf 127005875314855)) (node (lf 16040468655) (lf 52232641372183) (lf 3293455) (lf 16040468655)))) (node (node (node (lf 319495) (lf 12550856883) (lf 119311441764553) (lf 3227943)) (node (lf 47830836387863) (lf 103916399665325) (lf 1144036915530088606) (lf 11274616849)) (node (lf 14966579351) (lf 118211393167559) (lf 15906726093) (lf 139650191573046)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 17181802684) (lf 8560118009301034123400))) (node (node (lf 1679505) (lf 828761849185206420) (lf 122610245066955) (lf 3342663)) (node (lf 17593863946248) (lf 8523341871) (lf 884804) (lf 15435874321)) (node (lf 1400999) (lf 110514274869385) (lf 69826438291503) (lf 117661971955796)) (node (lf 1417261) (lf 5436448841) (lf 140754602934462) (lf 1417261))) (node (node (lf 1187857) (lf 855785096552431766) (lf 12839352759550854397980) (lf 3219847)) (node (lf 119859250970779) (lf 4094042145) (lf 1044962122311188646) (lf 15435874328)) (node (lf 1368103) (lf 120410416455883) (lf 7449747505) (lf 136354877866086)) (node (lf 15906218149) (lf 50583239688212) (lf 3227913) (lf 15906218149))) (node (node (lf 46731190509587) (lf 103916399583387) (lf 6376054815) (lf 17046683653)) (node (lf 14832607389) (lf 5704884293) (lf 130307900137643) (lf 109963242962996)) (node (lf 127005875364007) (lf 14027432139) (lf 140754200363224) (lf 127005875364007)) (node (lf 12819226791) (lf 51682885550102) (lf 3227925) (lf 12819226791)))) (node (node (node (lf 79790579942186610048679940) (lf 33538661720085) (lf 119311374647496) (lf 3309867)) (node (lf 47832446984211) (lf 12685107357) (lf 6376103969) (lf 12214255633)) (node (lf 2214846489) (lf 117661570236615) (lf 7449960551) (lf 119859250413626)) (node (lf 1342130966160048171) (lf 14966989007) (lf 2089087) (lf 1342130966160048171))) (node (node (lf 112161730035856) (lf 34638307581975) (lf 999920078253867210) (lf 3342667)) (node (lf 32437673631771) (lf 96114251522628260181950494) (lf 1892455) (lf 16643981329)) (node (lf 1859755) (lf 119310502125705) (lf 131407411994799) (lf 136353669906516)) (node (lf 4094042157) (lf 114912791199888) (lf 17249059064) (lf 4094042157))) (node (node (lf 663569) (lf 136901614297257) (lf 14832853197) (lf 196613)) (node (lf 2214830101) (lf 4161142816) (lf 136904835915945) (lf 98967321215016)) (node (lf 56628540203047) (lf 119860593524939) (lf 60480387940400) (lf 139654620758136)) (node (lf 3288719403) (lf 119311307415701) (lf 3244301) (lf 3288719403))) (node (node (lf 46732801155093) (lf 855787295844221082) (lf 52232909938719) (lf 12214255623)) (node (lf 4228128799) (lf 14228717765) (lf 1071986469458690218) (lf 126455917625396)) (node (lf 26940786647049) (lf 14027432133) (lf 1040491) (lf 26940786647049)) (node (lf 1450033) (lf 122610110881991) (lf 3227927) (lf 1450033))))) (node (node (node (node (lf 1161964988953313284) (lf 401449) (lf 118211661586583) (lf 3178789)) (node (lf 117110136348821) (lf 4094124085) (lf 122610245099679) (lf 14630469639)) (node (lf 3468267126628559306774) (lf 56630687899719) (lf 893035) (lf 109963377180726)) (node (lf 128105521160359) (lf 8707854109071898132676) (lf 745531) (lf 128105521160359))) (node (node (lf 368645) (lf 101716973740197) (lf 6376104027) (lf 3195205)) (node (lf 118209782210711) (lf 4228341815) (lf 51683221176352) (lf 13422960712)) (node (lf 270361) (lf 40136939708425) (lf 7449927759) (lf 116561655005256)) (node (lf 15772000427) (lf 14966972615) (lf 69826371108926) (lf 15772000427))) (node (node (lf 1302673) (lf 105015777091751) (lf 1810525) (lf 3285391)) (node (lf 102815008792731) (lf 140200551866527) (lf 60480052314150) (lf 12080021528)) (node (lf 3557138469) (lf 8560262138234951729288) (lf 1144045712696983758) (lf 136353804124246)) (node (lf 11611234469) (lf 14698602707) (lf 3227907) (lf 11611234469))) (node (node (lf 1543675923) (lf 136351858458792) (lf 1826911) (lf 13422362629)) (node (lf 6241624093) (lf 1613893) (lf 128108541313192) (lf 117659019165736)) (node (lf 15503532199) (lf 5436448837) (lf 1728691) (lf 15503532199)) (node (lf 7449468967) (lf 990909030104334484) (lf 3211535) (lf 7449468967)))) (node (node (node (lf 565253) (lf 12282405043) (lf 972895731106496662) (lf 3326245)) (node (lf 30238247673875) (lf 4094074925) (lf 140202699579551) (lf 17046683655)) (node (lf 12819095707) (lf 56630687948871) (lf 7315742765) (lf 126456051843126)) (node (lf 8560118009301034123428) (lf 5302214727) (lf 17248788669) (lf 8560118009301034123428))) (node (node (lf 9887797121271134814212) (lf 103915996881045) (lf 121510733439179) (lf 3211591)) (node (lf 18143619768341) (lf 4228309039) (lf 1892579) (lf 14362484822)) (node (lf 1400997) (lf 43985364615176) (lf 69826438324327) (lf 128656283091016)) (node (lf 129205167055019) (lf 1712209) (lf 140203773386943) (lf 129205167055019))) (node (node (lf 1695903) (lf 855785096552530086) (lf 51133398294605) (lf 3162491)) (node (lf 102265185861787) (lf 1144019321196232862) (lf 131407143297191) (lf 14227767320)) (node (lf 12148121765) (lf 12175256455500821782594) (lf 1144045712428351662) (lf 136354072559706)) (node (lf 12685025453) (lf 6174711876) (lf 3326211) (lf 12685025453))) (node (node (lf 1220629) (lf 105016045559979) (lf 6376087583) (lf 15435874309)) (node (lf 14832345243) (lf 5704818755) (lf 131407546245323) (lf 139649252048936)) (node (lf 12282355879) (lf 7315497029) (lf 141303956185273) (lf 12282355879)) (node (lf 11745452199) (lf 6308945990) (lf 3326223) (lf 11745452199)))) (node (node (node (lf 581639) (lf 1499315) (lf 136903762043093) (lf 3309863)) (node (lf 47832447000599) (lf 103916399665309) (lf 1144036915530023070) (lf 11275477032)) (node (lf 14966841503) (lf 127007486189767) (lf 15906726061) (lf 109963645616186)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 17181671612) (lf 8560118009301034107016))) (node (node (lf 1417373) (lf 846776247694688404) (lf 122610245066907) (lf 3162443)) (node (lf 17593863929864) (lf 8523341855) (lf 884772) (lf 15436226662)) (node (lf 1466535) (lf 119311039013063) (lf 110621361574202983892762670) (lf 119860995244116)) (node (lf 3288703019) (lf 5436448841) (lf 1153061708313116862) (lf 3288703019))) (node (node (lf 139273) (lf 855784546461073558) (lf 121510733455565) (lf 3277179)) (node (lf 1286173) (lf 4161241136) (lf 1071984270166769830) (lf 15704342552)) (node (lf 30239724216359) (lf 129206509478091) (lf 7315529777) (lf 139653412798566)) (node (lf 15906349229) (lf 121510330785941) (lf 3326217) (lf 15906349229))) (node (node (lf 46732801122323) (lf 105015911276699) (lf 8523604047) (lf 1187847)) (node (lf 8117414157133615939732) (lf 97926090784102505085681668) (lf 131407411962059) (lf 116560312827956)) (node (lf 1384489) (lf 13758980293) (lf 140754200363192) (lf 1384489)) (node (lf 16040452263) (lf 122610110882003) (lf 3326229) (lf 16040452263)))) (node (node (node (lf 79791760533807327459983364) (lf 4026966052) (lf 136354006221012) (lf 3277117)) (node (lf 47832447049751) (lf 12685058221) (lf 6376005665) (lf 12215001142)) (node (lf 2214846489) (lf 126457663258823) (lf 8523735147) (lf 126456320278586)) (node (lf 11745468587) (lf 16040730831) (lf 8523735135) (lf 11745468587))) (node (node (lf 385055) (lf 4161200166) (lf 999920078253867162) (lf 3195229)) (node (lf 32437539397651) (lf 105015911309487) (lf 61029808136231) (lf 16644186232)) (node (lf 1017911383730471076) (lf 128107668906181) (lf 140203773485263) (lf 139652204838996)) (node (lf 7315267629) (lf 114912791167120) (lf 3162371) (lf 7315267629))) (node (node (lf 1187977) (lf 136901614280873) (lf 14832853149) (lf 11274616837)) (node (lf 4093911069) (lf 4026925088) (lf 128108608430249) (lf 100066832859176)) (node (lf 10846928735012546469894) (lf 128656686547147) (lf 7382630448) (lf 10846928735012546469894)) (node (lf 3288719399) (lf 121510330671253) (lf 3260685) (lf 3288719399))) (node (node (lf 46732801187861) (lf 855787295844155546) (lf 69825364418639) (lf 12482723847)) (node (lf 6375612447) (lf 14228750533) (lf 1071986469458493610) (lf 128654940913716)) (node (lf 26391030841380) (lf 15906513101) (lf 1040475) (lf 26391030841380)) (node (lf 3288719401) (lf 122610110881943) (lf 3277079) (lf 3288719401))))) (node (node (node (node (lf 73733) (lf 97318524526761) (lf 122609976533143) (lf 3195173)) (node (lf 12080873621) (lf 4094124077) (lf 140202699612367) (lf 15435874311)) (node (lf 10805829783) (lf 47834057990211) (lf 7315742797) (lf 116560447045686)) (node (lf 128105521160357) (lf 1695823) (lf 1702429935492874298) (lf 128105521160357))) (node (node (lf 368669) (lf 103916265447589) (lf 423388948615217178) (lf 3293509)) (node (lf 12215107735) (lf 4228341807) (lf 6308888608) (lf 14227767313)) (node (lf 10805821584) (lf 43985364631620) (lf 7449927727) (lf 117661166649416)) (node (lf 129205167038635) (lf 16040714439) (lf 141304358887647) (lf 129205167038635))) (node (node (lf 1433745) (lf 105015777091735) (lf 6241869909) (lf 3309935)) (node (lf 120407194837147) (lf 140200551833775) (lf 131407277777095) (lf 12214255640)) (node (lf 10773132750418941878276) (lf 8560262142083443769480) (lf 1144045712696983726) (lf 139652339056726)) (node (lf 12684992683) (lf 119861130461395) (lf 3252619) (lf 12684992683))) (node (node (lf 1812111379) (lf 1531963) (lf 6376087639) (lf 14227767301)) (node (lf 3394471143134332141588) (lf 4899512387) (lf 136355079848104) (lf 119858042454056)) (node (lf 100617059377319) (lf 6241787981) (lf 15168323762) (lf 100617059377319)) (node (lf 7449600047) (lf 990910679573102740) (lf 3244303) (lf 7449600047)))) (node (node (node (lf 73735) (lf 12550840499) (lf 999917878962077846) (lf 3162407)) (node (lf 47830433718291) (lf 4094074909) (lf 1144036915530088654) (lf 196625)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 893005) (lf 128655075131446)) (node (lf 8560081976655523119240) (lf 6375989323) (lf 15906611389) (lf 8560081976655523119240))) (node (node (lf 1286289) (lf 846777897163571364) (lf 121510733439131) (lf 3227975)) (node (lf 17593863946260) (lf 4228309023) (lf 1925347) (lf 14630469649)) (node (lf 1466533) (lf 119310502125765) (lf 61030076833871) (lf 136352864600136)) (node (lf 15772115115) (lf 5436465225) (lf 140754603065566) (lf 15772115115))) (node (node (lf 1695919) (lf 855785096552530070) (lf 6241820749) (lf 3187075)) (node (lf 119857371906203) (lf 1144019320927797406) (lf 1071984270166999238) (lf 14362001432)) (node (lf 99517413531813) (lf 12175328513094859710530) (lf 7449976913) (lf 139652607492186)) (node (lf 15906250925) (lf 6174711828) (lf 3350935) (lf 15906250925))) (node (node (lf 29138736029715) (lf 105016045559963) (lf 6376054863) (lf 15704342533)) (node (lf 12684861589) (lf 5167980613) (lf 131407546245291) (lf 100067638165556)) (node (lf 15503581351) (lf 7315628109) (lf 141303956054201) (lf 15503581351)) (node (lf 12819226795) (lf 6308945942) (lf 3178773) (lf 12819226795)))) (node (node (node (lf 1122313) (lf 1532083) (lf 136903762043081) (lf 3162411)) (node (lf 30238650327059) (lf 12685107381) (lf 1144036915261587614) (lf 12080021521)) (node (lf 8191210140627843104918) (lf 127008023060679) (lf 130307833036972) (lf 116560715481146)) (node (lf 1400875) (lf 14027448523) (lf 140753327849660) (lf 1400875))) (node (node (lf 1679517) (lf 846777897163456660) (lf 122610245001371) (lf 3195211)) (node (lf 1269787) (lf 34638576148527) (lf 557092) (lf 15704342545)) (node (lf 1859751) (lf 128107132035271) (lf 140203773485287) (lf 126458065109076)) (node (lf 3020251173) (lf 663629) (lf 140203706269886) (lf 3020251173))) (node (node (lf 270353) (lf 101717107974313) (lf 14832853205) (lf 3309947)) (node (lf 2214830107) (lf 4161241120) (lf 1071983720075411622) (lf 16643981336)) (node (lf 56628003282983) (lf 129207314784459) (lf 7382859856) (lf 136355146301546)) (node (lf 8707709976289488486564) (lf 117112149942421) (lf 3178765) (lf 8707709976289488486564))) (node (node (lf 29139004497941) (lf 105015911211163) (lf 8523603999) (lf 196615)) (node (lf 1302559) (lf 117111747322053) (lf 131407411765419) (lf 117659824472116)) (node (lf 26940786663461) (lf 14832738507) (lf 140754200232120) (lf 26940786663461)) (node (lf 16040583343) (lf 119311441748167) (lf 3162391) (lf 16040583343)))) (node (node (node (lf 79791760605864921497911300) (lf 4026966036) (lf 136354006221000) (lf 3309887)) (node (lf 84022336846697872777953286) (lf 12685058205) (lf 6241787937) (lf 12482723857)) (node (lf 270367) (lf 126458200178887) (lf 7449960527) (lf 128655343566906)) (node (lf 102816082665643) (lf 13893198023) (lf 8523735103) (lf 102816082665643))) (node (node (lf 647199) (lf 4161200150) (lf 999920078253801626) (lf 3277149)) (node (lf 10404224882845128286226) (lf 105015911309471) (lf 7382818886) (lf 17046683665)) (node (lf 1351717) (lf 8560262142083443769540) (lf 140203773485231) (lf 119861129461846)) (node (lf 4094009381) (lf 114912656949392) (lf 3187075) (lf 4094009381))) (node (node (lf 1319057) (lf 101717040857256) (lf 14832804045) (lf 12080021509)) (node (lf 6241394717) (lf 4765294659) (lf 136904835670185) (lf 102265856147496)) (node (lf 10847144907794660253702) (lf 128657491869899) (lf 7248412720) (lf 10847144907794660253702)) (node (lf 4228259887) (lf 990910679573217476) (lf 3293453) (lf 4228259887))) (node (node (lf 83417800140907063963435012) (lf 846779546229620890) (lf 69825364418591) (lf 13422362631)) (node (lf 4228112407) (lf 1630279) (lf 1062978719843958954) (lf 136351522422836)) (node (lf 26391030841352) (lf 14832738501) (lf 1040443) (lf 26391030841352)) (node (lf 401455) (lf 119311441649815) (lf 3195163) (lf 401455))))) (node (node (node (node (lf 172037) (lf 97318457409680) (lf 999917878962176198) (lf 3227941)) (node (lf 14228357269) (lf 4094124061) (lf 140202699612319) (lf 15704342535)) (node (lf 12819112095) (lf 56630151012419) (lf 7315742765) (lf 117659958689846)) (node (lf 101716705222793) (lf 5436465223) (lf 17248919773) (lf 101716705222793))) (node (node (lf 630813) (lf 103916265447573) (lf 122610379350219) (lf 3342661)) (node (lf 14362591383) (lf 4228341791) (lf 6174670880) (lf 14228267092)) (node (lf 10805805200) (lf 40136872591368) (lf 8523735119) (lf 119860189937736)) (node (lf 12550791339) (lf 16040845519) (lf 141304358887615) (lf 12550791339))) (node (node (lf 1695889) (lf 105015642841239) (lf 6241869901) (lf 3342703)) (node (lf 120409073885339) (lf 140200551833759) (lf 131407277777063) (lf 12482723864)) (node (lf 11611218085) (lf 8560262142083443753096) (lf 1076488969238724782) (lf 126458467762266)) (node (lf 15906218155) (lf 1744981) (lf 3260675) (lf 15906218155))) (node (node (lf 1812127763) (lf 4228341787) (lf 6376087631) (lf 14362001413)) (node (lf 10537361557) (lf 46734412128323) (lf 1925227) (lf 126455112319016)) (node (lf 127005338443943) (lf 7315529805) (lf 2039929) (lf 127005338443943)) (node (lf 12819243183) (lf 1761367) (lf 3260687) (lf 12819243183)))) (node (node (node (lf 188423) (lf 1482931) (lf 999917328870719638) (lf 3211559)) (node (lf 30238650343447) (lf 11658617006051033448476) (lf 1004422578034032798) (lf 1187864)) (node (lf 12819095703) (lf 98531217785703672605851654) (lf 892973) (lf 136351656640566)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 17181802716) (lf 8560118005452542083208))) (node (node (lf 1417361) (lf 846777897163571348) (lf 121510733373595) (lf 3293511)) (node (lf 13745371906056) (lf 8523341879) (lf 7315431461) (lf 14630920282)) (node (lf 1859749) (lf 128106595147973) (lf 61030076833839) (lf 139651399532616)) (node (lf 1053944579064430763) (lf 663631) (lf 140754603065534) (lf 1053944579064430763))) (node (node (lf 113261375897744) (lf 828762948696850582) (lf 6241820701) (lf 3195259)) (node (lf 119859250954395) (lf 4228259873) (lf 1071984270166999206) (lf 14630469656)) (node (lf 98967590600869) (lf 12175328519692063703115) (lf 7449976881) (lf 128658296356966)) (node (lf 12684992677) (lf 5704810516) (lf 3211529) (lf 12684992677))) (node (node (lf 46730922074131) (lf 103916399648923) (lf 8523604055) (lf 16643981317)) (node (lf 14832345237) (lf 5704851525) (lf 130307900334283) (lf 102266661453876)) (node (lf 15503646887) (lf 3984911095072614334532) (lf 136904835801273) (lf 15503646887)) (node (lf 16040452267) (lf 5839044630) (lf 3195157) (lf 16040452267)))) (node (node (node (lf 40134926082057) (lf 1482805) (lf 136903762026697) (lf 3195179)) (node (lf 47830836371475) (lf 12685107373) (lf 6376104017) (lf 12080783412)) (node (lf 1318945) (lf 127008023109831) (lf 1957999) (lf 117660227125306)) (node (lf 1342104577880981547) (lf 14027448519) (lf 15839494332) (lf 1342104577880981547))) (node (node (lf 1679533) (lf 1499191) (lf 120410684874907) (lf 3293515)) (node (lf 17044376608787) (lf 69823216672815) (lf 7248314404) (lf 15704662122)) (node (lf 1466539) (lf 128107668906183) (lf 131407411994831) (lf 128657088397396)) (node (lf 3288703013) (lf 663625) (lf 17249067257) (lf 3288703013))) (node (node (lf 401425) (lf 136901614297269) (lf 121510733455517) (lf 1187845)) (node (lf 1946378261) (lf 34088887386144) (lf 136904835915977) (lf 17046683672)) (node (lf 56628540153895) (lf 129207314800843) (lf 7382859824) (lf 139653681234026)) (node (lf 1433647) (lf 121510599237781) (lf 3195149) (lf 1433647))) (node (node (lf 46731190542357) (lf 855787295844221098) (lf 52232909938767) (lf 12080021511)) (node (lf 2214846487) (lf 13691846853) (lf 1071986469458690250) (lf 119858847760436)) (node (lf 22542605918217) (lf 15906480331) (lf 136904768684216) (lf 22542605918217)) (node (lf 8781505959783715651750) (lf 119311441748119) (lf 3211543) (lf 8781505959783715651750)))) (node (node (node (lf 11275468937) (lf 3557064724) (lf 136354006204616) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 851282596235411612) (lf 6308986960) (lf 12483436602)) (node (lf 2214830105) (lf 1646665) (lf 7449960495) (lf 136351925076026)) (node (lf 129204361732267) (lf 14966972619) (lf 8523604031) (lf 129204361732267))) (node (node (lf 647215) (lf 3691298838) (lf 990912328639266970) (lf 3318163)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 7382818854) (lf 17046839422)) (node (lf 3020234789) (lf 7969930299079227113608) (lf 140203773452495) (lf 126458199326806)) (node (lf 7315234853) (lf 14430150867) (lf 3195139) (lf 7315234853))) (node (node (lf 1450129) (lf 136351858475188) (lf 14832803997) (lf 12214255621)) (node (lf 4093878293) (lf 5033730115) (lf 136355080093896) (lf 109962437656616)) (node (lf 11745435815) (lf 1679437) (lf 1859795) (lf 11745435815)) (node (lf 7449485359) (lf 990910679573217428) (lf 3326221) (lf 7449485359))) (node (node (lf 83418980732527781374738436) (lf 855786745484361882) (lf 122610245099727) (lf 14227767303)) (node (lf 6375596055) (lf 47834058006599) (lf 1071985919098699946) (lf 139650057355316)) (node (lf 26391030824968) (lf 15906480325) (lf 876635) (lf 26391030824968)) (node (lf 3288703017) (lf 122609976631495) (lf 3244315) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13423adc1490461 0x178c020475d82c6 0x16fc32885e28ebf 0x5643b0c0030082) (w 0x1d9618a84068ec7 0x1d9e1ab84850871 0x1da628985110071 0x16ba3b5c2fd07d5)) (q (w 0x16dc2d6476d8b6e 0x1dc609e84b28edf 0x19342ea47738a02 0x1dde01585bb0eeb) (w 0x16ec00147798006 0x1df628c84be8ef7 0x1dfe01585c10bad 0x4f409d47818bc6))) (q (q (w 0x16dc2d8478382a2 0x74c1bb80388f0b 0x1da23c3c4f909fe 0x116401c47898532) (w 0xc0a187768f17 0x1e3603983cc8eef 0x13a3c7c4a90ac9 0x16b23c8c487090a)) (q (w 0x24c1f647938b0e 0x1e5e0ab823a8f2b 0x8f23ccc2ef0795 0x122c2da479b8126) (w 0x2643b1479d8586 0x12ac2b2479f8136 0x1e8e17184b48f43 0x9ea3d2c50309d1)))) (q (q (q (w 0x9bc21d47a7833a 0xddc2c747a98ac6 0x1eb60ab84be8f57 0xe23d7c1a704fd) (w 0x13a3d8c377038e 0x136426847b383ea 0x6b427f47b582c6 0x15041d2804e8f6f)) (q (w 0x1ece1d287b28f73 0x1eee319864d0c41 0x1ef61df84130811 0x12d23d5c3750f55) (w 0x95c12747bf85de 0x104420547c18416 0xc2c1f547c3877e 0x1924316447788ee))) (q (q (w 0x1f1618a84d08c5b 0xc2c1f583930979 0x1f2618a87c28f8f 0x1f2e0048007043d) (w 0x192430847cd8cba 0x2c00484b48f9f 0x1f4e18084bc8fa3 0x15da3eac481081d)) (q (w 0x95412747d784b6 0x120c20747d98416 0x2c00383ce8fb7 0x1f7e20985748fbb) (w 0x1f8623f83570881 0x1f8e10582570499 0x5fa3f2c29504f1 0x19442fe47e78406))))) (q (q (q (q (w 0x1fa626e87d68bfb 0x2c00283b70655 0x1fb612b85748fd7 0x2ca3f7c1f1009d) (w 0x13323f8c007000a 0x14fc2d647f3862a 0x9e23fbc4890feb 0x133a3fcc211057e)) (q (w 0x148425f47fb82d2 0x1ffe29084bc8ffb 0x15da400c4730b45 0x118c252480384ae) (w 0x201e09180b2900b 0x1292404c56109f1 0x1544252480b876e 0x17342f5480d85b2))) (q (q (w 0xc0c25e45cd8082 0x156628085588bd7 0x8ea407c7dd0cc9 0x1194250481182a2) (w 0x205618984cc9027 0x32a3c5c45b0f15 0x205e220843908b6 0x20663a284130e75)) (q (w 0xd6240dc37d05f5 0x5a40c8481d8f56 0x20861e0843a903f 0x18ca411c37305f5) (w 0xf0c3f046338c9a 0x209617784b08fc3 0xfaa413c0790439 0x16f43bd48298606)))) (q (q (q (w 0x20ae21c86ae8ef7 0x1a3c416c0790799 0x20c60c68692905f 0x20ae23184691055) (w 0xaa419c5790d7d 0x160434f48358baa 0x20e626d84cc906f 0x12ca41dc5031049)) (q (w 0xa0c10d483d8a02 0x21060a884be907f 0x23c3b148438a2e 0x19cc32b80510116) (w 0x211e09180b0908b 0x48c424c28305a9 0x213603a821c9097 0x213e08e82ad05b1))) (q (q (w 0x2146156809b0479 0x18ac020815b061a 0x19cc02885e30c1e 0x38c1e645e383b6) (w 0xac1798071043a 0x16fc2eb86230006 0xc841c385e30b82 0x15542ab82dd06c6)) (q (w 0x195c02884bf097a 0x15522ebc1730ce6 0x1bc05745e3876e 0xc00e82f310a7) (w 0x21142dd85cf0c4a 0x1a6c2de85c10b92 0x180c30286090d1e 0x175c34b814504aa)))))) (q (q (q (q (q (w 0xc841c381b70312 0x155c0a882dd06c6 0x12c425f84bd0aaa 0x195c02f805b00a2) (w 0x14640b9813d0ce6 0x8fa2e4c6b70a06 0x6dc16d45d78126 0x24c1f74625837a)) (q (w 0xac3ba860c908b 0x1e063c080408eeb 0x20142da48558242 0x1a3a402c5170aa2) (w 0x215e355823f0126 0x2dc23882ad0205 0x10405bc1210132 0x16fc2f2802b0006))) (q (q (w 0x16f42e085c50baa 0x574306860f0c22 0x15540db81df0a3a 0xbb417283b70aba) (w 0x5440c684db0d46 0x16c02886ab10ae 0x4f4339865700be 0x40e25786b302e6)) (q (w 0x170603a811f0159 0x1754301802b028a 0x1a3c0ae860d0b7a 0x15742aa81b703be) (w 0x136c35182ed076e 0x16c0288151031a 0x4f4339865700be 0x184625786b302e6)))) (q (q (q (w 0x8fa42bc12305b5 0x47c40246118c22 0x17842de85d50056 0x8ec04782a10082) (w 0x146c28f868f0d7e 0xbb41db85550a3a 0x12bc339865700a2 0xc541a04805836e)) (q (w 0x2166030805b09b6 0x183c2dfc6510b7d 0x574045885b8006 0x1554402851f0d1e) (w 0x1a8c17283b70aba 0x195c081861110b2 0xb8c35981730ce6 0x2141f14103895e))) (q (q (w 0x48c25384430c23 0x1a3c01683bf076e 0x2166146821c900b 0x16f42ea802b00ea) (w 0x14404680030b76 0x2ba42ec6730cae 0xc03683ef0646 0xac2ea85bd0b76)) (q (w 0x2014355885d0b82 0xbb417281430d4e 0x1a8c34b868f104a 0x6340c484db04aa) (w 0x12bc081869b02d2 0x17c02d805105c6 0x4f435b86730cae 0x12c2057c5c90d66))))) (q (q (q (q (w 0xb9635b81038a06 0xbbc35340af815e 0x16ee20a84130d46 0x95c34d80930161) (w 0x20162db858e8b93 0x20da42ec2810459 0x48c2e4485f841a 0x20de14a88368b93)) (q (w 0x1adc42f85c9045a 0x1aac0a08697027a 0x1a4c34780170b76 0x20dc11945c9815e) (w 0x1a8c20b808710be 0x4f435b802d0b92 0x2bc34981410d2e 0x21c11a42e585ca))) (q (q (w 0xb6c0bc80b2846b 0xbbc1e745c98246 0xbc425848618d46 0x1722284c50910c7) (w 0x217c11645c98502 0xa8c16a48658d6e 0x8c410588678d36 0x172434f806b0246)) (q (w 0x4f44328281052a 0x2bc34981410d2e 0x21a6151823c90cb 0x2194347486b8d3e) (w 0x21b641286a690cb 0x129a437c1570981 0x20402080e1075a 0x16f42e285ed0bca)))) (q (q (q (w 0x7ec05085f50bf2 0xa0416a82db01fa 0x2c403580630466 0x8dc10581230166) (w 0x1a5c339865700a2 0xb8c1f14081802e 0x217c11945c58886 0x1a8c040826090bf)) (q (w 0x1aac34983c70822 0x82c13040818d1e 0x17d405048718466 0xa9c0bc85bd0162) (w 0xac16a82db0baa 0x1dc34f8123046e 0x172414a826100de 0x195c02888710502))) (q (q (w 0x142434786970ce6 0x4fc43280810d4e 0x2bc349813d0282 0x165a0bcc6b705ca) (w 0x5e22dec5010886 0x2194040802d010e 0x2bc349814105ca 0xf9c20d4081827a)) (q (w 0x50441b869682f3 0xb940bc80808b93 0x5e604988688103 0x165a172c1230159) (w 0xf5c018802f0a2a 0xbb425840818102 0x1adc040885e8bab 0x1a4c0a08697027a))))))) (q (q (q (q (q (q (w 0x12fc3594081815e 0x1a4c2e48080906f 0x1572040c6b7015e 0x5d42ab40af876e) (w 0x217e14a82328b93 0x1ada432c35b0881 0x48c40548718a06 0x21d60b784d090e7)) (q (w 0x12ca43bc16f09a9 0x15ca438c8710102 0xa042cb487984b6 0x21f628184b290f7) (w 0x207a43fc259049d 0x207e02f805b04b2 0x1592440c5170979 0x119424f4883825e))) (q (q (w 0x155a443c3b7110b 0x10c05348898406 0x1e411786969117 0x2241f6488d80d6) (w 0x224609184a0911f 0xf32449c141043d 0x80c0be489580d6 0x22660a084b4912f)) (q (w 0x110c44dc8910d1d 0x20bc34b489d88c6 0x12a427b489f841e 0x228e0a0821a9143) (w 0x1a4a452c3b7093d 0x87a453c4dd0f5a 0x10542bb48a980f2 0x135c20a83449157)))) (q (q (q (w 0x22b6030805b062a 0x12a4457c2150ac9 0x22ce25685649163 0x140425848b5842a) (w 0x1a7c10888b2916f 0x1afc2bc86b70afa 0x22ee25684f69173 0x12ca45ec2e3067d)) (q (w 0xb8c1f048bf8282 0x230e28b85ae9183 0x2302462c2a10aae 0xbf444048c180d6) (w 0x231e28085909103 0x292464c517097d 0x12b43db48cb8086 0x21ae10a886a8f6f))) (q (q (w 0x9e2466c5190979 0xf042b248cf841a 0x12ac256854691a3 0x8f2469c047008a) (w 0x234c2b248d58112 0xb8c25848d3885a 0x236619f86a291af 0x224246dc3bf0ec9)) (q (w 0x237e34788dd88ca 0x110c1df88e18d56 0x237e22188de91c7 0x1022472c13d0969) (w 0x238c46f86ab11aa 0x237e34d82a1113a 0xedc471c123094d 0x1aac20886a311cf))))) (q (q (q (q (w 0x1184347844311ba 0x2376357802d0062 0x8ea2f2c5e50081 0x1642474c23d0f3e) (w 0xefc20348eb8502 0xc0c1db832491db 0x23c60b184ce91df 0x22ca479c31d0689)) (q (w 0x16d435b88df048e 0x102425e85170a32 0x1afc1df840705fa 0x227446e86af0af6) (w 0x22ce10988ca848f 0x91c35984ab0aca 0x227446e83bf0812 0x1184357844311c2))) (q (q (w 0x1ada123c02d0062 0x232e25684bd0a32 0xc5410586b30aca 0xedc03c86a30d2e) (w 0xbf409184a7015a 0xa8416c48dd8112 0x1a3c46e80a491bf 0x101c20483c30086)) (q (w 0x91c1e184550d4e 0xc9246ec443113a 0x23d61db88e185de 0x159247bc3150d46) (w 0x23ee25588f98426 0xb6247ec5350b59 0x12b443848ff8aa2 0x24041e188f89203)))) (q (q (q (w 0x97a481c24711ba 0x1a4c0c8818d0446 0x16c260815102ae 0xc6c19b869b00be) (w 0x1acc17e8567008e 0x91c46e83c30aca 0x1a9c17e88f71206 0x103c044886a8447)) (q (w 0x91c481869b0786 0xf0c1118565113a 0x12b435b4223848e 0x88a47bc57910d7) (w 0x115446e8871095a 0x12b447c4223848e 0x1aaa481c3c311bb 0x4dc27c42238446))) (q (q (w 0x236a483c565120b 0x80c16c48db8822 0xabc46a869a9213 0x91c35583c30812) (w 0x22e435f869b113a 0x22e635582470786 0x234c2a384f30881 0x101c2b884c50ac2)) (q (w 0x22741e180470b5a 0x22e42db82470d56 0x22bc02282230d76 0x16c42ba82450592) (w 0x10c20488b90b6e 0x1aac1e1889d008a 0x22e611186bb048e 0xc92469c57d0d7d)))))) (q (q (q (q (q (w 0x105435183b70b76 0x88c35d82fd1172 0x20425a48d58d56 0x1aec45c84ad0b76) (w 0x103a111c6ab0446 0x159444e88d51166 0x91c35583c30446 0x15c42db88328447)) (q (w 0x22ce10885649067 0x20ce43888330d6d 0x1a8c281845510d9 0x91c35b883309ae) (w 0x21b62db88fc9067 0x110c2b2889f0d4d 0x91c22a88330952 0x13f42c6827c913f))) (q (q (w 0x234c34f48b9835a 0x158c215842d1172 0x20cc12384a9113e 0x20ce419889d10da) (w 0x1afa436c21104a5 0x227e28b85210b5a 0x16c17e830311b1 0x80c2ae48b980c2)) (q (w 0x1afc237889a91a7 0xb5244dc2230886 0x143c25948d58246 0xa04105888c91b3) (w 0x15bc45388d50d36 0x20bc1a0868f0d2e 0xbf418182e30d46 0x16c25e83cb079a)))) (q (q (q (w 0x88c22a86a700c2 0x20cc359889f0886 0x16dc44e85b10542 0x2382417c2471136) (w 0xf2a446c3b70606 0x11bc1f588b905c6 0xbec45c84bc9137 0x226c35f85b7113e)) (q (w 0x227422186a70062 0x20bc111824708aa 0x94a417c8330d66 0xc7419f4833857e) (w 0xf2c17182ef0d46 0xf9c030805b008e 0x16d244dc6a70972 0x190c2fd489f8542))) (q (q (w 0x17ee020809d0bce 0x20bc221841b1135 0x88c123845507ce 0x13dc21589069137) (w 0x22e6145821a914f 0x1afc2da82a11211 0xfac34980ab08de 0x131426d83cd07de)) (q (w 0x1a8c19f834705fa 0xb8c177868f0836 0x18402d84430796 0x88c22a86a707ce) (w 0x227441782470d66 0x105c39342239136 0x15fc39542478e96 0x178632685e09137))))) (q (q (q (q (w 0x1d0244ec5810e35 0x122c2d848e18b02 0x104c1ef4907858e 0xb140274909877e) (w 0x243607480ca9217 0x243e38a85830e65 0xd6a436c2bf10d9 0x244621d844108b2)) (q (w 0x160438949138216 0x1bec2c086ee922b 0x24662c18748922f 0x8ea48dc57f0e11) (w 0x3b4043491d8546 0x2486118822d123f 0xa7a491c1130595 0xfaa492c035006e))) (q (q (w 0x11b42528927870e 0x117c22e80389253 0x9f415e80cc9257 0x21d2496c21104ee) (w 0x44c3de48758956 0x1eac01c492f821e 0x24c621c81d301d2 0xf0422a85931042)) (q (w 0xd401985149267 0x24de0b78252926b 0x18a249cc1690495 0x3a43c346298c9a) (w 0xfb249dc27f04ee 0x15ec399493d88de 0x25061e18564927f 0x1cda4a1c4810b69)))) (q (q (q (w 0x251e39989458afe 0x9da4a4c4dd0aed 0x6b413b494b841a 0x253e0e18276929b) (w 0x9da4a8c0930d95 0x1cda4a9c1330262 0x13742b949558a06 0x188e328862292af)) (q (w 0x8ea4acc1ab04ed 0x9da4adc1dd03b6 0x16fc00148099012 0x257611c80ac8b7f) (w 0x1776015863f0bb9 0x257e0f281e30475 0x9da2f0c5e10081 0x1da42c84961834a))) (q (q (w 0x25962bc873692c7 0x13524b3c3c3080d 0x14dc27b49698952 0x13da4b5c3570952) (w 0xc5c26a496d86ae 0x25c61ab84fc92df 0xd6a4b9c2111271 0x17c103497586e6)) (q (w 0x49e02e8126840f 0x82202ec05d0249 0x1841dc412580be 0xee603083bc8413) (w 0x207a1ddc0610775 0x1c03e43bd89b2 0x76002801c80fb 0x6a00cc0050031)))))))) (q (q (q (q (q (q (q (w 0x12ac3da401b800a 0xbce00582f28f6b 0xc32187c013061d 0x440ad430d8026) (w 0x576008815c82b7 0x28204ec00f0139 0x240a240a1801e 0x1fe003807e828b)) (q (w 0x1f9204fc00f013d 0x84c49b47e5841a 0x24de28c85ea903f 0x1e7a3b1c0110ec5) (w 0x170c001479f801e 0x171e2e380028b87 0xaa001c5cb0005 0x176401545cb8bb6))) (q (q (w 0xae2ef802a8bb3 0x1022edc5e70081 0x19542c240418bd2 0x179e32585848bbf) (w 0x16122f4c64f0b09 0x19342fa45858ca6 0x1836326860c8beb 0x179a30ac64d0c29)) (q (w 0x19442f745e78c9a 0x181632886048bdf 0x18d230bc6510c2d 0x194431d46358ca2) (w 0x17a632885e88c77 0x17c22e8c6490ba1 0x19242fc45f18c92 0x181e32486068bf3)))) (q (q (q (w 0x171a2e1c6490b85 0x190c2e545c78c86 0x176e32185da8b97 0x18da317c63f0c5d) (w 0x18fc02046378c7e 0x17ce30f85f28083 0x182a2e9c61f0ba5 0x187c001460b8c3e)) (q (w 0xae30f802a8007 0x6200ec00d0039 0x3400d4019801a 0x76029801c8037) (w 0x6a00cc0530031 0xa8c3cb401b80a6 0x13dc0e384fe8c3f 0x190e15182d28c7f))) (q (q (w 0x192620b84d70aed 0xd5421382f707b9 0xcdc272464b8782 0xf72326c4cf09aa) (w 0x13fa327c3e101de 0x1c22328c13706b2 0x10fa329c6cf0126 0x4bc11646558196)) (q (w 0x29a4bbc20f0aca 0x12c24649798222 0x83c2b2448d8922 0x12524bdc4ad0923) (w 0xe9c2a5897d8092 0xedc00b832892ff 0x260e08680ca9303 0xeea4c2c8d30d81))))) (q (q (q (q (w 0x5b426a49878732 0x7bc0f9813a9313 0x263608680cc9317 0x1e024c7c09307e1) (w 0x24ea4c8c3b5075e 0xe8c1a2493b835a 0x67c27d43998732 0x1d14232874c833f)) (q (w 0x11a4237873c9327 0x15ec38c49939326 0xa0c45149958afa 0x1d0429a873e932f) (w 0x1bdc23286f49333 0x267617883ca9337 0x14042c7499f889a 0x268e2c1874c9343))) (q (q (w 0x1abc02749a58afa 0x16402a84a48d5f 0x26a626b8570934f 0x2ba4d5c3b70651) (w 0xe9418c49ad8406 0x26c610182d2935f 0x1caa4d9c0f108c1 0x80c2ad49b5876e)) (q (w 0x26e61018856936f 0x127a4ddc6290c41 0x26f622383b18762 0x1d824dfc2830439) (w 0x230410f49c182aa 0x1e02460c141096a 0x15c24e1c6b10d0a 0x11143cc49c58826)))) (q (q (q (w 0xec622683b0938f 0x2726227844d0efd 0x105c4e5c37f05ed 0x11541ef83e3139b) (w 0x260c21f49cf8782 0x273c07680390f56 0x163c0e983c11266 0x25d2499c4550b26)) (q (w 0x24c421d49cf873e 0x12da498c5930b1e 0xed42aa49d18282 0x5c19549d38a1a) (w 0xa2403d821c93ab 0x276608e82d493af 0x68c27c49db8506 0x10541a349dd895a))) (q (q (w 0x278625484f893bf 0x170a4f1c2e70795 0x20d44e489e30f1a 0x27962f085e50ebe) (w 0x20d44e482f107a1 0x5ea4f3c5e10ebe 0x5fa0efc1df03c6 0x1c424f4c05300ae)) (q (w 0x272441649eb8546 0x20d44f185be93db 0xf3403b806f13c7 0x27be2f0875f1392) (w 0xbac41a80710b7d 0x27241e683cb05e2 0x1b0a4f8c5e10ebe 0x146c37d49f38246)))))) (q (q (q (q (q (w 0x27de29086f893eb 0x1d7a4fcc57d0dfd 0xfaa4f1c5e113c6 0x19c1f649fb8722) (w 0x27f603183ec80cf 0xca231ec5cb0c79 0x13a1d6c3ad05fe 0xa2442649ff8d2e)) (q (w 0x344d5867c8513 0x39c042484d8026 0x280e0b5824a9403 0x1282502c17109a9) (w 0x10fa503c4a506ca 0x280421f4a09821a 0xecc28285549417 0x229406e84a4941b))) (q (q (w 0xaa44254a0f876e 0x284e03d83cc9423 0x17c403f4a15889e 0x28265048438942f) (w 0x28664848a011041 0x155a50dc32f05ed 0xe5c1044a1d8a1e 0x288614189b0943f)) (q (w 0x10e23b2c4150ec9 0x1644c84a238b0e 0xefc1e08992944b 0xf0422a83de944f) (w 0x27e031809e9453 0x28ae1df841107b9 0x28b609080e10941 0xdae1da836b0aa9)))) (q (q (q (w 0x129a517c0b50881 0x1baa518c49f01f6 0x1762519c57d132e 0xaa446a4a358ba2) (w 0x28e61b982f6946f 0x27e251dc12305b1 0x84c50149f99466 0x112e22583ca9407)) (q (w 0x2742519c3690ef1 0xfba4e8c2f10a1a 0x27a251ec013001e 0x15c2ad4a3f8282) (w 0x50443e4a4180b2 0x29161ce83189487 0xc6a523c1d3053d 0x872524c40b0746))) (q (q (w 0x78411f4a4b80da 0x4043af4a4d847a 0x4240524a4f871e 0x122429f85b494a3) (w 0x4c3bf8a4e94a7 0x295e12b824a94ab 0x9da52cc36105e5 0xab42f04a5b857e)) (q (w 0x9fa52ec23d149a 0x211252fc279038a 0x1e41e74a618606 0x299623183ea94c7) (w 0xe2533c4451059 0x163c14b829906fe 0x29a649984550b26 0x24ac01c837f0b1d))))) (q (q (q (q (w 0x1d5a535c2970532 0xa7401c4a6d8afe 0xc2c3b04a6f8536 0xe5c18e47618612) (w 0x29ce0a184b294e3 0x10fa53ac10b0591 0xbac3bc4a77873e 0x50c03d8a7985e2)) (q (w 0x135c18c4a7b8f1a 0x29fe29a85ae94fb 0xd1a540c5210f59 0x190a50fc343143e) (w 0x80c0bd4a838406 0x2a1e45b8596950b 0x8ea544c11f094d 0x6ac27c4a8b855e))) (q (q (w 0x22e60a188b8951b 0x2a3e3bf80ff0ebd 0x155a548c3b7094d 0x27c2549c1fd12be) (w 0xb3c2534a95875e 0x37c1e64a978ab6 0x3641e64a9981c6 0x2a6e54c82d501ba)) (q (w 0x2a761b183650795 0x2a7e16c80db05a5 0x276a400c5271001 0x118c2da49db854e) (w 0x2a8e16f834a9543 0x186a552c79f07d9 0xf041f1461b8b96 0xc92554c455154f)))) (q (q (q (w 0x224a1b2c2ed06ca 0x11943ca4aab80f2 0x2abe26c8576955b 0xfaa424c2a31091) (w 0xb3223dc47b05fe 0x28d400c4ab183ea 0x2ad60d5827e9567 0xb5255bc28b0439)) (q (w 0x2aee1468ab98242 0xa3410e80e11521 0x2af60b384d29523 0x86c55fc1b705a5) (w 0x216c0ae4ac18516 0xb0413b4ac3860a 0x2b1e1db855a958b 0x154c16d4ac98406))) (q (q (w 0x2b3603187789597 0xb4a567c2550495 0x1dd40ad4ad183b6 0x7860f08ad08eeb) (w 0x2352568c60f02b5 0x10c41ac4ad38542 0x48c03c80ac95ab 0x2b6615f85b495af)) (q (w 0x16d256dc1e7040d 0xfb256ec53b090a 0xacc3c04adf88ca 0x7f45124ae18562) (w 0x110c4d084b095c7 0x2b9e051825295cb 0x5ea574c2a10b61 0xfb2575c1ff027e))))))) (q (q (q (q (q (q (w 0x94a23cc09108f2 0xfaa576c1510112 0x2bc61818aef88ca 0x2a32579c109014d) (w 0x2b2546c4a90a72 0x4fc3bc4af58126 0x12fa57cc4b315ef 0x1dfa0efc15503be)) (q (w 0x27043af817b0376 0xfbc1c783ec9383 0x2be40ef89c095f7 0xd3c17041df95ee) (w 0x1dda1a7c7c70612 0x127a3bbc2f105d6 0xacc2d149c188de 0x11bc3ca447d88fa))) (q (q (w 0x12a429a84d495f3 0x2bfe07580cc95fb 0xf32580c1cb040d 0x173c00e4a7b94f6) (w 0x48c55b80b313da 0x14432b8ab780f2 0x165c14082da9607 0x1a8a582c5010a9e)) (q (w 0x1ac0598a2b0646 0x2c1e17183bf07c6 0x2c26179877b0c41 0x234191889106d2) (w 0x195c05680b307d2 0xc8e16e81230ce6 0x22444fe8a2d1465 0xf8c1e086af08ca)))) (q (q (q (w 0x11c16e832300d6 0x14402280430cae 0x48c31283c70ce6 0x1194357432385c6) (w 0x10c02383c107d6 0x25ec50043e9808a 0x20841f183dd10e2 0x2c2e16e83ea9467)) (q (w 0x118c44883691612 0xf1c33986571466 0xf9c2b3841d063e 0x48c03580ad011a) (w 0x28ce17183dd07c6 0x174c18781df0039 0xbcc31086270c52 0x224458583690892))) (q (q (w 0x1abc23283eb1252 0xc7c048808d1466 0x1ac20e80ad0166 0x195c02383e307ba) (w 0x19cc02880450086 0xf9c09183c70ace 0x8043c041df85c6 0xb5416d81dd1467)) (q (w 0x2c3643d82d49613 0x622587c2230246 0x17c02d818d0ade 0x13fc56a85649623) (w 0x1dbc09984ad0262 0xbc0188515008e 0x54426c86b31192 0x2b563cb873e9193))))) (q (q (q (q (w 0x1be4376861f0ddd 0x146437d4b138db2 0x2c5e0768084962b 0x93c58cc10f014d) (w 0x2c762b18b1b8496 0x2c7e090844f0941 0x27061da844d1381 0x29de1e08a771041)) (q (w 0x12da590c0830199 0x292591c00b0012 0x236c3e48b258222 0x2ca634d804e964f) (w 0x164a595c167099d 0xe2596c769053a 0xf72597c38101e2 0x7a598c3bf0826))) (q (q (w 0x13643eb4b3384b6 0x191e2e68646966b 0xe259bc1d30071 0x8b4149c2910526) (w 0x3b459b4b39841a 0x13f259bc231045a 0xa544a54b3b835a 0x2cf612c85729297)) (q (w 0x133a59fc46f1121 0x157c4154b419022 0x20ac256835a9057 0x1afa415c0470062) (w 0x145247bc8f70b6e 0x23dc2c78b43895a 0x23de417802f0062 0x88c2af890107b9)))) (q (q (q (w 0x2d141718102968b 0x60c1264b458d6e 0x12b45a24b4784a6 0x165c14082d2968b) (w 0x2025a4c5010a9e 0x94c34d4081895a 0x2d2e2b082a10546 0x18402d8901067d)) (q (w 0xc745a2803105f6 0x2a3a5a6c0470972 0xfbc1b280e103c6 0xf2c1e784bd0982) (w 0xbbc1818829037e 0x2d3435187bf104a 0x14432b86ab0f8e 0x2a3e5a286a70ce6))) (q (q (w 0x157c04489010811 0x1dfa5a6c463151e 0x153428789c91512 0x2d1435380510cae) (w 0x153c1694b4f8d1e 0x20ac35f85b50542 0x14042cb828108c6 0xb52415c5170446)) (q (w 0x165c140810101f6 0x7442940fb8446 0x3ec2f281550006 0x18c431685d30d1e) (w 0x20ac25e838f061a 0xf9c33980510cae 0xbac18f8b4d151e 0x14045a286a7096a)))))) (q (q (q (q (q (w 0x2d3c31540fb8966 0x130425f838f061a 0x12cc17882eb01f6 0x1a9c54783e7096a) (w 0x101a07dc31f168a 0x12f417e80818102 0x20ae2318a8f0abe 0x3ec415851910d5)) (q (w 0x1efc18d808081f7 0x157c02380fb0d46 0x2a3c25c8b450d4e 0xbf4465408188c6) (w 0x3ee547855f080e 0x20ae01780311685 0x94c34f829504bd 0x48c16a82a11696))) (q (q (w 0x1a3c14088f70ac2 0xa54321869e90a7 0x86c2a786970502 0x1a4c0c4813d0966) (w 0x214c127869b02ae 0x54441585970502 0xbf420284bd0982 0x18402f805b067e)) (q (w 0xc417d82230ac2 0x190e5a280fb151e 0x1afc22284810d5d 0xa5434f8a371122) (w 0x11c34788270d2e 0x20454780450086 0x165c1408b450d4e 0x190c35188250a02)))) (q (q (q (w 0x3ec5a286a70446 0x3ee56584a48103 0x3ea040c9010101 0x12ac35946438246) (w 0x250435740818102 0x20ae34f82110af6 0xb6a429c1510bad 0x2314169486b8406)) (q (w 0x232e11d869a918b 0x155247bc01d0165 0x8ca1c4c3890726 0x28de2b18901810e) (w 0x27ea3f3c0170fcd 0x4c413f43938726 0x7f451949fb859a 0x1aac04289089467))) (q (q (w 0x105c3f4868f0f36 0x20bc34d82af005a 0xc417b8b30951f 0x2be4347482f905e) (w 0x2a3c4178b438d56 0x2d0c34d482f8d36 0x1acc26c88f0951f 0x2042d185170a42)) (q (w 0x1f5c34b4b43855e 0x1a8c14684dd082a 0x272425383b71322 0xb640dc81fd0ebe) (w 0x2d0c239847505aa 0x19cc02886570246 0x20bc353869b055e 0x164a417c68f151e))))) (q (q (q (q (w 0x48c16a82810446 0x166441785b90d1e 0x32a417c69b055e 0x2a3e021802d035a) (w 0x20f45a1c1ad09f1 0x27fc2be81410d3e 0x1140218081008e 0x252a5a2c82f0d26)) (q (w 0x15f434f8b4b835a 0xb3428d86b7168a 0x10c02285170b32 0x2d360de84b2968b) (w 0xa042cb85010aad 0x88c34d82af05a6 0x20bc3498203168a 0x2d162878834905f))) (q (q (w 0x1abc35582111281 0x15f42bd846f0d3e 0x11402180470b46 0x20aa5a7c82f0102) (w 0x11402180470afa 0x82c52b482b8102 0x2d4e415882e96a3 0x1aaa5aac14f0275)) (q (w 0x207c41b482b9056 0xfb4044825302a2 0x1a7c108882b08de 0x20bc5a782a10552) (w 0xacc5a689909057 0x153416d82d901c6 0x48c44884a50aa2 0x195c23785290d1e)))) (q (q (q (w 0x20ae415867300a2 0x1aaa417c0e30efd 0x129a415c82b16a6 0xb6a41bc36d06ce) (w 0x27524c8c1bb0382 0x15925a7c2ef076e 0xbdc1f24b538416 0x24c3e486aa96af)) (q (w 0x263c35547c98112 0x135423182fd062a 0x1adc4c7c5350b6a 0x20441586bf10fa) (w 0x1aac1f483dc96b3 0xb8c19f82fd062a 0x16c35b88710206 0xa844c7822300c2))) (q (q (w 0x20441586bf047a 0x1f3c09f815c931f 0x2bec23885e513de 0x19cc028865707da) (w 0x2d76281855696b7 0x14d434986b702ea 0x134426a84db0a2e 0x2d645ad86ab062a)) (q (w 0x8f44c782a10d4e 0x1afc0a884b9149a 0xd1a4c7c0811056 0xfbc3554b5985c6) (w 0x21f25adc2fd062a 0x1a4c35b85030b92 0x135426d85170a6a 0x24c355831509a2))))))))) (q (q (q (q (q (q (q (q (w 0x20ac35f808102a2 0x22f408145c9931e 0x135429a86b710e2 0x20ac35f806100b6) (w 0x1f6434948bd8102 0x48c16c86970406 0xa8415f869f1096 0x2d6c109808904a6)) (q (w 0x263e41586bf117a 0x17260a885c90d36 0x155242dc85b02b5 0x2d7e1db8b5b8a06) (w 0x1a8c28b85350d6e 0x2d8641586bf0b92 0x133c26c89810d25 0x2045b084d505fa))) (q (q (w 0x26062e486a302a2 0xa84320882f05a9 0x118c1c485b50a66 0x48c10084a5094e) (w 0x139c25c80510cae 0x14ca320c55d0d7e 0xbb432046478c8e 0xbf42aa81e3064a)) (q (w 0x5440408b6109aa 0x20ac2e486a3076e 0x2a3e547843a905f 0xc641ac83bf0902) (w 0x20bc28084f709f2 0x1a9c11180470062 0x135417e832505de 0x20441586bf16c2)))) (q (q (q (w 0x172435183b702a2 0x51408f8a90905f 0x57430786050efe 0x15542ae81b703c6) (w 0x20bc35b850310fa 0x13940b9832505da 0x14432b83b71302 0x133c2e486a30972)) (q (w 0x2045b084d505fa 0xfa435545c982a2 0x190428a43e9877e 0x135417e8b0f06ca) (w 0x204017803102d2 0x7f44698693094e 0x145c2da82a10aba 0x118c41586bf0aaa))) (q (q (w 0x232c1db8123094a 0x155428b85b50542 0x118c41586bf0b92 0xbe1db8123094a) (w 0x14d42da82a11619 0xbc28085030d6e 0x88c09184a508c6 0xbe41586bf076e)) (q (w 0x172434d87c9047d 0x263a1b2c02f0d46 0xbc351836502de 0x190617d834686cb) (w 0x140c258887116b1 0x290c34984db0f93 0x1a8c030805b0d6e 0x106c320482f805e))))) (q (q (q (q (w 0x18402d80310fe6 0x2aac34946418102 0x1a8c2b3864109b6 0x14d41b286a7005e) (w 0x20be41586bf105e 0x232e1b28aab0d4d 0xef42ebc5d70d35 0x22b435588cb0d26)) (q (w 0x1a8c2e4882f0d76 0x16dc2b943bd805e 0x135c41586bf04ae 0xef434b85c90bae) (w 0xbc35188ad0d56 0x14d43e486b6905f 0x1afc030805b0c82 0xd9401786a31056))) (q (q (w 0x131445e4641905e 0x4a449047c9898e 0x5bc1308133115b 0x175a45ec08109aa) (w 0xc5426486ab131e 0xbc35186410b92 0x190426d87c9117a 0xd941de8697105e)) (q (w 0xc72017c02f0d46 0x1edc1644365808e 0xffc1ac87d90b6a 0x83c2b283c30806) (w 0x11402180470062 0xfd42b243bd8102 0x138417d820f068e 0x18402d8031077a)))) (q (q (q (w 0xef641586bf0102 0x23da1fac0470635 0x27b44f785cf0236 0x195c45f84b30286) (w 0x46e03c867300a2 0xd6424083c3151d 0x46c28084f909ee 0xfd418f83bd13fe)) (q (w 0x148c28c86b706ca 0x130425e815103c6 0x10c023803105fa 0x1afc1118081008a) (w 0xbc35985671056 0x5cc58143658d4e 0x13dc411834109c2 0x16c28085030d6e))) (q (q (w 0xbc2b3808100c2 0xf321dec31f0d4e 0x22fc58143f5888a 0x1a9c1b2831f077a) (w 0xef6353807910c2 0x13e434981310319 0x1adc280813d13aa 0x20943df83b705de)) (q (w 0x16c35184df1076 0xbc2b3808100be 0x138412a869a87ff 0x4ac1a082a31242) (w 0x1a7c4118b0f041e 0x1adc14a84f909ee 0x16c28085030b2e 0x88c017808100c2)))))) (q (q (q (q (q (w 0xf0c1ac44038ace 0x11c01884f712f6 0x2b4c2d744c98102 0x25ea2e4c2810b12) (w 0x21c426485c9146e 0x4f4171833f0836 0xffc20184b30962 0xb41b283bd0d2e)) (q (w 0x20ac35f806100b6 0xc321b2c6a70ace 0x180c20d862907ce 0x6dc0ba8145067e) (w 0x1a8c17182eb075e 0x209425885550aae 0x159c030805b0966 0x12f417e84bf0d4e))) (q (q (w 0x129a1dec02f0d66 0xb6c52a8553089e 0x48c07d81e1161e 0x140428785970502) (w 0x14432b8217077a 0x12f425f86a70446 0x1acc1b2851713a6 0x21ec41343bd805e)) (q (w 0x76c08d43ff8446 0x20942aa8557075e 0x46e01786b3097e 0x27fc08d850107fd) (w 0x1a9c1b28517077a 0x46e0228043008e 0x17042fc82390141 0x40452a85e50ec2)))) (q (q (q (w 0x3ec0f088d5071e 0x165c1408a4b0246 0x14432b85010a1e 0x12f425f82230ce6) (w 0x28601786b313a6 0xac0ad80950b81 0x189c306877b0bc2 0xebc0ed82f30c42)) (q (w 0x155c0a182dd076e 0x22fc25984b10aaa 0x12fc25e89d30142 0x1acc33980510cae) (w 0x14608d83c7005e 0x137c51581df0d55 0x54425d818d07d2 0x159c111805f00b6))) (q (q (w 0x286171802f0d66 0x48c1918b070d55 0x4f405084c10647 0x22fc25984b10d26) (w 0x46c01786b30446 0x11402189ff00a2 0x48c58240a1808e 0x11c4ff80510142)) (q (w 0x14611180450086 0x10440bb84df1061 0x77c03586ab0166 0xfa40a883e307ba) (w 0x4f417183230982 0x48c58284b30962 0x159c111805f00b6 0x28608d802f0d66))))) (q (q (q (q (w 0x5de25983230961 0x1a4c34d820b159d 0x1a7c10182a10546 0xa0414a82db05aa) (w 0x5440bb85010b2e 0x48c05084bf097a 0x1acc111811b00a2 0xfdc4454051805e)) (q (w 0x138c20b88ac8143 0x15cc05087c11192 0x82c12b87ed0aca 0x20ac35f802f0102) (w 0xa0414a869f10ce 0x88c2db858f0b26 0x206091882b0d7e 0x16c2b988c90311))) (q (q (w 0xc0c35140a180be 0xc74049834107de 0x60c2b885bb0d56 0x1acc030805b008e) (w 0xbe34d82e3005e 0xbbc353808516ad 0x63458884dd0d46 0x17c02d802d0062)) (q (w 0xb412c802e805b 0x12c4349813d0142 0x11c4ff88bf0966 0x20ac35f80450086) (w 0x16dc2c780810a02 0x1afc11180510d76 0x8342b2402d9056 0xc615682d4805f)))) (q (q (q (w 0xb43474043823a 0x1160b0824a805b 0x1f52023c5dd0bbd 0xc1c25e40518786) (w 0x17e30d828e80b7 0x165a030c01b02f9 0xa542cb4081907a 0x46e095822c8143)) (q (w 0x2b7a0bbc13109f1 0x6e40bd417d8112 0x82c49041df837a 0x84415f824a8447) (w 0xc1e1df8564851f 0xc92191c11d10a9 0xb43f743658606 0xef6016804e871f))) (q (q (w 0xe7418d43e9902a 0xffe1088a5a87ef 0x2cea16fc2df14b1 0x12ac4c44403895a) (w 0x16ee0098a4e8993 0x19422e4c66b1385 0x4c3b045d78ac2 0x190600487768c37)) (q (w 0x1512328c00915ed 0xe22a1c543009a 0x29ca2a2c02d01ce 0x122c027450b8a16) (w 0x7cc1de404f805a 0x19ce08787b28caf 0xd0c1a2837905f5 0x1a4e0fa85468d1f))))))) (q (q (q (q (q (q (w 0x16b234bc53d0b5d 0x1a5a34dc4890a76 0x65427f4697858a 0x1a8e0b2824a8d3f) (w 0x1a9e1ca83710411 0x1ca2355cb150df1 0x43c16446b391ea 0x1aee0a086dc8d6f)) (q (w 0x1bba35fc37506b5 0x10541fb47618afa 0x1f2608e8a248eef 0x7a3eac9f90ddd) (w 0x1bea0c3c02d030e 0x106c19e47ef8af2 0x20d454985e0902b 0xecc17683249057))) (q (q (w 0x20be0ab81448767 0x23a2418c5810df5 0x15fc37d483d8f8e 0x2186188840690ab) (w 0x10ea433c0c704f9 0x15ec37f48718216 0x21c608988709117 0x32a45ec5790dfd)) (q (w 0x15042da48c98212 0x1f1626d87c49197 0x16fc03880bb00d1 0xe741ac40bb8efe) (w 0xb4596858e9303 0x116c53789629313 0x8ca4c7c02d08b2 0x27b610589c38ee2)))) (q (q (q (w 0xe2431280ff13c5 0x2244091806f047a 0xf3436782a31526 0x1a0c33486ad0966) (w 0x80c51d406f8b06 0x27b4037870893df 0x3bc06985010886 0x258c22f87330b22)) (q (w 0xb42c18989131e 0x1f42f785f680df 0xfb44fe8763013a 0x28b424f873d075e) (w 0x1ab4231848b1122 0x23a251bc0f50cd2 0x29563e38a4f8546 0x12f416e8a370b61))) (q (q (w 0x1abc1e583cd097e 0x1d1c28b853d0a76 0x16bc2c189a514fe 0xb745664a37934a) (w 0x12f411e81210402 0xf2c1e682d505a6 0x1abc3a382c70e12 0x145c0fa853b0a6a)) (q (w 0x1ccc51b82a11176 0x1634495835f06ea 0x1bc140829b14de 0x160c35686690d06) (w 0x263c2218217134a 0x2872037c02d1312 0x235436346838402 0xa5414082a11177))))) (q (q (q (q (w 0xf1250ec06f0b22 0xef42d8897b0916 0x13f427b81ef0a76 0xdd414d892b095a) (w 0x263c4ca872114de 0x1bc2c882951312 0x270a037c02d143a 0x3bc2c68501041e)) (q (w 0xb44c4806f0ed2 0x16360d6827c80df 0x10fa4e1c2af0b45 0x7bc2da4a1d88a6) (w 0x21a51bc2c104ee 0x29660528409077e 0x10e452dc0eb1191 0x29ce1e1844100a2))) (q (q (w 0x19cc2674a8f8742 0x19ce016824f09a2 0xe43c583550879 0xb414c829704da) (w 0x2b36052840e9523 0x2b3e016876909f1 0x16b43fb81131215 0xd02485c02d0b5e)) (q (w 0x2bde01684d7003e 0x24aa149c02d0525 0x195c129492b805a 0x1e4601687909607) (w 0x1644582c1d10465 0x332583c02d14de 0x2e42f24b0d81d2 0x114c01c40b98bb2)))) (q (q (q (w 0x134a229c02d08ae 0x42c57f44578626 0x1e2257fc27d04ee 0xb43b44789805a) (w 0x1e1e01687868ed3 0x1eca01cc02d0071 0xb401047b3805a 0x7e016801e8043)) (q (w 0x1ee23d8c02d0f61 0xb43c547b9805a 0x24ee016893a8f17 0x24c2499c02d1265) (w 0xb44b14931805a 0x29be0168a6e92c7 0x29a2535c02d14d5 0xb459c4a69805a))) (q (q (w 0x2c460168b36961f 0x2cba58ac02d1665 0x22f437d402d805a 0xa5c0d08276917b) (w 0x2cb606680390216 0x135255fc1bd157d 0x157c29f85b50746 0x2cce130822c965f)) (q (w 0x1d0204ac09514b9 0x1cf40d68b378afe 0x8ea59cc3bf0782 0x158c2af84b30f06) (w 0xefc15f87070542 0x1d436647839672 0x2894090844901ca 0x15542ab820103fa)))))) (q (q (q (q (q (w 0x3342da80f50a2e 0xa6405a86f5131a 0x9dc13f894b0502 0x1cf434086670f06) (w 0xefc59c85630782 0x1bd409e821a8f07 0x9dc4a5813b0502 0x207425f85a702a2)) (q (w 0x100c28b853b1332 0x1404281874109f2 0xf042b1855f0f06 0x1d123c1c3bf1672) (w 0xf0439e87830af6 0xa5c01c4783877e 0x20c119481d8532 0x42c066498d8ac6))) (q (q (w 0x15042d7499984fa 0x52c14d82329673 0x160c38b4b3b8ac6 0xefc1e0873d0f06) (w 0x1b8c4dc86cc8f07 0xa8c383824b04aa 0x71c2c84b598542 0x2d8e0d483bc96c3)) (q (w 0x13425b2c01f067d 0x8b24d7c4cf135e 0x140c3a04b678292 0x2dae0e281ae96d3) (w 0x22125b6c13b045a 0x11745374885888a 0x1c6a5b7c5910b1e 0x2dc614082830ff2)))) (q (q (q (w 0x1c625b9c1611639 0x15da5bac5810afe 0x2dde26e841704b2 0x23b24b0c29712c1) (w 0x96400f4b798826 0x31c1aa803896f7 0xf044108b7d8872 0x2df65be843a96ff)) (q (w 0x2cc4076837f0071 0x5a41274b819212 0x4cc096818c9707 0x14fc2a083bc970b) (w 0x5c4162824a970f 0x2e2e26d84d29713 0x2e3610582550d45 0x81a5c7c53b0b69))) (q (q (w 0x7260c8818f0392 0x2e0a5c8c2871449 0x25ba5c1c20b04aa 0x5bc25583bd0a7e) (w 0x82c12a89389727 0x28c163881e972b 0x2e6630385d8972f 0x2e6e29c85370779)) (q (w 0x7fe55f81ff02fd 0x44c5cec1f50779 0x18b42ec4b9f874e 0xaec15e83bc9743) (w 0x2b9e1638ae6857b 0x115a5d1c0a3170d 0x21222bc4db0a7e 0x94a1f0c3e10c9e))))) (q (q (q (q (w 0x1044430464f82ca 0x2e96035821c90c3 0xef25d3c28d05b5 0xb1c1de4ba98192) (w 0x16c45d6c2c51757 0xb141638b92975f 0x16d45d1881e9763 0x2e4a5d8cbb11747)) (q (w 0x242c5d8848b0a82 0x94c20284c89217 0x1694027821302e2 0x242e244890b0b52) (w 0x2b243924b939762 0x2ece25584d49763 0x2ed624584890779 0xc545c54bb791b6))) (q (q (w 0x2ee62218b489717 0xae23e4c7c905b1 0x173c00c42b98c3a 0x4840918ab28c3b) (w 0x124625584909567 0x14d43f94bbb8786 0x15841184bbd8952 0x2f0629a85b4977f)) (q (w 0x10fa5e1cba507c5 0x2f161e08a7712ea 0xb3242fc20d10bd 0x42413f4bc783e2) (w 0xa4c4334bc9821e 0x2f2e3b1823a90cf 0xe25e6c20d1401 0x9b42cb4bcf8532)))) (q (q (q (w 0x2f4e08186fa97a3 0x10f2468c4ab11a1 0x20742cb4bd597a2 0x2f5e2428bd506a2) (w 0x1cea5ecc1030e81 0x2f4421f4bdb92ca 0x2f7e2dc858e97bb 0x2f4453b4be197ae)) (q (w 0x2f964d886ea97c7 0x1ff45f3c1030e9d 0x9ac09d815117ca 0x2842cb814f0502) (w 0x135c26e8bdd0abe 0x208c17c80370806 0x85415082e305f6 0x1d4a5ebcbe117ae))) (q (q (w 0x1d3a5f0c72f1052 0x2f843a24be58af2 0x2d9e12d8b6697c3 0x10f25ebcbe317ad) (w 0x32c1658be3890a 0x12c41182fb006a 0x1d025f4cbd7009a 0x212c3684beb9052)) (q (w 0x1be25f6c71b0df2 0x2fbe373871b1442 0x13545f8c1330ac9 0x1bec49b86f097e7) (w 0xf7a5fac6f90dea 0x52409d4bf78676 0xd40658a7697f3 0x12c5eb8be905ee)))))))) (q (q (q (q (q (q (q (w 0x2ff607380ca97f7 0x12c1e08a7707be 0x2f5c5f48bfb0676 0x44c085843c97af) (w 0x10f42d4858e97d3 0xf0c24a4bfb8196 0x32c21e8bfb087e 0xbec4118be9006a)) (q (w 0x7b427c4bfb97ae 0x40c3ab4bff83ea 0x2f762af8bdc9803 0x2f74601c8e50275) (w 0xef40d3838f042a 0xb8c4118bd50226 0xef25eacbfb17ae 0x2fee1608bdd8586))) (q (q (w 0xbda602c1a70275 0x32c5fe803517ee 0x1245ea83c1178a 0x30262568bfe980f) (w 0x42c4104c07980e 0x301c1de4c0b8226 0x301e5eb8bd51816 0x301c5ea8bd11789)) (q (w 0x2f5460583bd1812 0xcbc17c4bd197ae 0x1c842c0875697ab 0x15f42bc871c97af) (w 0x3a44644bd797ae 0x30260ab877c980f 0x2fae3958beb0e9d 0x40c38e4c0d8af2)))) (q (q (q (w 0x304635d86ee981f 0xb22118c20b0461 0x1e543634c13809a 0x1c5a60bc717182b) (w 0x2b543714c198afa 0x27d437f4ad58e0e 0x306e2be875893eb 0x1bfa60eca51081d)) (q (w 0x2ff45fb4c1f843a 0xf0421c843b1472 0x308626b854a97ef 0x32a611c2930465) (w 0x2f42612c0eb0216 0x2f465e884551036 0x206a613c8c90881 0x12b44b84c2988aa))) (q (q (w 0x1c524b8c1a3077a 0x24c3634c2b8796 0x9541184c2d8e2e 0x3bc0788232985f) (w 0x30c62be873a81e3 0x20b436b4c338e2a 0x1c8261ac73b0dfe 0xd5c2a54c3793f2)) (q (w 0x69461cc4f909fa 0x8346114c3b97fe 0x30f608187369847 0x79c0ea4c3f8796) (w 0x146c3a74c4183da 0x12c4ba4c438a42 0x311e21c8bf7188b 0x28e417b837d0871))))) (q (q (q (q (w 0x120c50183bc9893 0x5c41294a0388fe 0x10e462388229897 0x313e0868bfc989b) (w 0x3146125816b0779 0x314e2b1897904a5 0x1c4c38b88290e35 0x315e5fe823298ab)) (q (w 0x316621d89dd0a89 0x316e21c8c4f087d 0x3176084813104a5 0x317e06289dd0071) (w 0x318625681a309f9 0x318e2568b6309f1 0x25d2632c2af0e01 0x313c1ef4c678742))) (q (q (w 0x8b2623cc47178a 0x319c21c4c4f829a 0x59c26a4c698b6a 0x29c1294c6b8a82) (w 0x31be1de816518db 0x208c27e8a0916c5 0x31c6254896b1036 0x2e6c27c813109a9)) (q (w 0x2e6e25484070906 0x2bf427c81eb0779 0x25ac53f84870b4a 0x260a0f5cbc10952) (w 0xbdc6248a1d006a 0x287626d8c711472 0x3164639c0490a95 0x10e41ab83df17ee)))) (q (q (q (w 0x31d60a3813a98b3 0x1c6a0cfc53d033d 0x7bc27e4c778afa 0xe9c21e4c7989ee) (w 0x1d5263dc0cb16c6 0x15042644c7d8b02 0x10fc486859698ff 0x30a4626848512ea)) (q (w 0x32046148bde9903 0x320e2bc870c9903 0x1952642c5810da5 0x195617d8823006a) (w 0xcbc5cd81eb0929 0x28742728bf70676 0x30a45e8896b18e2 0x190c258432f9902))) (q (q (w 0x30a432a46438d8a 0x29dc2d28c628cab 0x163c5fb8bfd0b72 0x137c19d86551452) (w 0xcbe6408c29065e 0x186a32acc170e01 0x280421d4a1d8132 0xd542cb8a6f090e)) (q (w 0xcec514804b12ea 0xcbc50488231472 0x30a42c785b91852 0xcee26483bc865f) (w 0x195432187951909 0x2f641f68089168e 0x12142d2833b09c2 0xf0c2b18bd105c6)))))) (q (q (q (q (q (w 0x165c140858f17aa 0xd4065843d08c6 0xf044118c2905f6 0x13f2321cbd7065e) (w 0x30a432184f718f6 0xbec01a88230abe 0x300a321c32f0782 0x121c2da8547098e)) (q (w 0x6bc0258bd105c6 0x157c5eb8049006e 0xf0417d86430ac6 0x3841e541af865e) (w 0xa8c3824a77879e 0x2e665cc81449737 0x305e25a84b10a1e 0x9a45cd8a771482))) (q (q (w 0x30ac2278c1698e3 0x145c638869d0e2a 0x31740b982170fa2 0x10f42708925016a) (w 0x2f44171848703d6 0x165c1408bd50ac6 0x13dc61482fb06be 0x208c0d784fd032a)) (q (w 0x190c197855f0782 0x6be614858f0b72 0x94a197c5631315 0x30ae2b1864382d6) (w 0x31c638188290e15 0x1c5c38382a315a9 0x10f406280389903 0x1b8a643c4f50346)))) (q (q (q (w 0x21ac3734c8990d6 0x1b2c4dc86e09917 0x156c0dd8554991b 0x16d4633843c8377) (w 0x30ae61583bc991f 0x1d04648c7950da5 0x1cfc3ca86d09927 0x1f1c0ac8040992b)) (q (w 0x10fa64bca3d097e 0x12144ba4c99921a 0x8b264dc43b087e 0x10f264ec20b04aa) (w 0x4242074c9f8212 0x327e0888c9e9943 0x1f6a651c2a90e35 0x27ac39047db8786))) (q (q (w 0x32962be871c93d7 0x1c4a653c8c90875 0x28240654ca98552 0x1c2a655c563087e) (w 0x220c1184cad8546 0x163a118c20b04ae 0x6bc2db89331036 0x25d40258bfc9107)) (q (w 0x32be1e08c5b178a 0x1d4c375861f0e21 0x12c63d4cb18e42 0x31e427b84fd1842) (w 0xf0462d83de9843 0x25f6026897c98f3 0x329436e8a430ddd 0x30845eb4c7b93f2))))) (q (q (q (q (w 0x4bc5df4c218abe 0xbe4610856518b6 0x32ac2c7856b1106 0x165c14e8a6f06e6) (w 0xdcc63c8c29035e 0x163c2b4859714de 0x27725dfc1af1852 0x1b72501ca0312fe)) (q (w 0x2c4c4fc8c219132 0x3b462c80391406 0x28a462384dd09ae 0x249417d82f70782) (w 0x165c2b4856b177e 0x6bc4418c290b1e 0xef20d7cbd105c6 0x30141de4883890e))) (q (q (w 0x323c5f188829407 0x323a441c271034e 0x22225dfc0c9090e 0x2840d74c058a32) (w 0x280a62cc81b188f 0x834255814902c6 0xa4c4a78c22991f 0x311c1be83db08a6)) (q (w 0x6bc5e8820d18b2 0x311e0d6827e929f 0x16d2435c86b0dd1 0x9fc09d8433098e) (w 0x131e2b1855f1106 0x131c4a98b2f1405 0x7ac2b1855f177e 0x2f5441181af17a2)))) (q (q (q (w 0x253c17c84db029e 0x2f7c1e082fb006e 0x54425f8be683d7 0x10cc2da85171806) (w 0x157c5e8888304fe 0x6bc2cb83c11046 0x2f7c171856303d6 0x6bc1e088230806)) (q (w 0x1bfa263c80503d7 0x1ba2402c6eb1132 0x20142bc86fb1132 0xbe426e82e3098e) (w 0x100c1e0894f03d6 0x7ae0d783c11046 0x22ba263c1a10275 0xe9c26a48838956))) (q (q (w 0x220c0d748998746 0x228c3744a0383d6 0xa5c2cb4bbf8df6 0x7ac0d78b7d17ab) (w 0x3166064827e9807 0x8540d68ca5877a 0x32ce157870c9957 0x10ec1b980c70071)) (q (w 0x40c3694cb58872 0xbd45e98c3d104e 0x9dc14082970072 0x31a424283bd034e) (w 0x253c5e882e309be 0x31c06482151406 0x280e0d781eb1936 0x58412581850275))))))) (q (q (q (q (q (q (w 0x280e5018bde987b 0x280a634c15f03ed 0x8546234c9b9806 0x32de13884fc988f) (w 0x311a4a6c2151299 0x326c65cc403086a 0x280e50181af17a2 0x300c0d78bd11971)) (q (w 0x326e649870c9807 0x1cac3a08c430bd5 0x1d4a65cc74f0eae 0x20a43a24c0d981a) (w 0x32e460685790e5e 0x15e464d4c0d85ea 0x303417c84dd100a 0x201614b803905c6))) (q (q (w 0x30361db85190ab5 0x1d5c4da8c430ab5 0x1d4c606872e9937 0x49426e8c9b0af2) (w 0x11fc1de81f703f2 0x4d42a1824b100a 0x16dc2b585650f42 0x9bc13882970b1e)) (q (w 0x273c21f8a09018e 0x6bc4a78bd108c6 0x165c6018a0303d6 0x9bc14b8cb484df) (w 0x6be0f581af0b2e 0x1b4a0f5c29304ed 0x9be37d873715ae 0xa4e37981410dc1)))) (q (q (q (w 0x2016281851b0bc5 0x1b4a4a7c90d18ad 0x1ba437d87371556 0x2f4610a8a5e9407) (w 0x1e9a0d7cc29035d 0x4743af47a7852e 0x1ca430f87029807 0x1bca606c7130dbe)) (q (w 0x315e37087371486 0x1bac3ab8c090e21 0x70c0f54c9b8ea6 0x1c8a0f5cc23041a) (w 0x10b452f4c23876e 0xaa44f54a5f8ac6 0x32ee5378900996b 0xf7265ecac70e5d))) (q (q (w 0xfdc2074cbf883a 0x330e2b1827e9983 0x18461e084530c21 0x2ea2662c45307c5) (w 0x2ea610a827f03ee 0x33161e080831989 0xcde20783370811 0x30e6098816b1871)) (q (w 0x1c52663c9b10db5 0x186c25e4cc98afa 0x33365008aa69997 0x129a1c6c38d1545) (w 0x33464e48ccf8242 0x1dfc02f89d90ebd 0xb8c45b81ae99a7 0x335e1aa838299ab))))) (q (q (q (q (w 0x13025bec78b16f9 0xe266cc0130022 0xdb42584cdb834a 0x129c1b184b086db) (w 0x336a66ec123106e 0x336e13c8277018e 0x2f3a66fca6f0b2d 0x12f24b0ccdb12c2)) (q (w 0x15c16c4bcf870e 0x6c0bf4ce180aa 0x114e2298b7e82ff 0x24ee25682151275) (w 0xe25bfc0770159 0x13f2433c20d10ce 0x100a433c86706aa 0x641954ce386aa))) (q (q (w 0x51c0d181d499cb 0x534106822c99cf 0xc0c19442918522 0x33a602c80530d52) (w 0x129a022c2130089 0xb4a675c05900aa 0xbac53b4ced8506 0x15e43954cef861a)) (q (w 0x33ce1e083dc99e3 0x10f20cec19d04ed 0x7b413c4cf58196 0x33e610a827c99ef) (w 0x219a263c215098d 0x1b1a433c12f0256 0x6b409d4cfb8afa 0x33fe31f845299fb)))) (q (q (q (w 0x250412a812f1241 0x263e4c789889a03 0x1e2c1e6806b160d 0x1cdc2c9844308b2) (w 0x2f5c2bc8295041a 0x32ba681c5b9131e 0x28ac1ef8593052a 0x263c68184550822)) (q (w 0x340e26f83c30b72 0x10f425684f10275 0x8b4119818301ce 0x60e01a8cdf053a) (w 0x34162c9829517ad 0x15e43a08b3f0da5 0x263c682898f0886 0x8d259fcd030b72))) (q (q (w 0x5443fe4235829a 0x34163b485969a07 0x270a683c5b90b25 0x72c0c44d0988de) (w 0x26449e4189839e 0x1642685c4b30c82 0x1c52686c459103a 0x33ec3b0882d1422)) (q (w 0x115422185b91a1a 0x243421d4761967e 0x1d845ef4cfb8786 0x343e2bc86d28ec3) (w 0x1fbc687882d12c9 0x11543c585131a23 0x6dc5cc4d138886 0x1974259855713a6)))))) (q (q (q (q (q (w 0x341a68ac9f70d2a 0x342c0ad4d178f12 0x18c430982f3061a 0xac2ee82dd0c4e) (w 0x1ff40a181db075e 0x15541b58cd90ffe 0x12cc2588a410aae 0x34543fec5210fa2)) (q (w 0x14040b9876901a6 0x137c18f8b3f0ec2 0x113c4b24d0b89c2 0x34460b987fd1a22) (w 0xbcc00e85d30c4d 0x47c03a82dd0166 0x9c36984b10ffe 0x34441e387fd0af2))) (q (q (w 0x14040b98d0b0fde 0x137c18f8b3f0ec2 0x345c38d402789c2 0x1d8459f8d130afa) (w 0x9e0138be5004e 0x1d625986410961 0x116c2e9c7890b25 0x316c55347618ed2)) (q (w 0xa54537837f06ee 0x11541e085930b1e 0x1cec22a858e8fdf 0xc7c0b986d7156e) (w 0x263c37f86710d7a 0x2cfe03986408ffb 0x1ac59f8aa70e75 0x116c3908283183e)))) (q (q (q (w 0x1d8425984b101a6 0x33543fe85010ed2 0x1a2c35e898f0dfe 0x56c05b830c8ffb) (w 0x18a43bd85e10bba 0x51430186090c1a 0xbac0fe8201075e 0x155c2aa88cd0efa)) (q (w 0x1cec43e8c010a12 0x19c435e82170fde 0x1d5c28c85030d16 0x5cc55b86d6816f) (w 0x2f9633886bd063e 0x18342f0885102b5 0x28ac31087451803 0x2f9439d82f308aa))) (q (q (w 0x155c46681fd05ba 0x155417183b5075e 0x2dc37f8103097e 0x1ff43ab85030a32) (w 0xc7c27081730b72 0x1d4c34586bd09be 0x28c43af4027804e 0xf3a05bc5250a9a)) (q (w 0xd3c3bd47fd895e 0x12fc0ed8556869f 0xbac41e4a318a4a 0x2f9624085ac907b) (w 0x229a60fc0331989 0x2ff455348a7895a 0x3356160893a998b 0x2bd2685c3371981))))) (q (q (q (q (w 0x1b4c3868af58246 0x42c68584409a23 0x2192685c481021e 0x17ac3914d138196) (w 0x315268ac7350e62 0x29ec41f4c558b02 0x315662a8bea9a2f 0x1e02688cd110e81)) (q (w 0x33a43504d198136 0xa842d94ce98d62 0x34762c087169a37 0x33fa05cc6070171) (w 0x33144104cff86ae 0x2a9c0858bfc998b 0x2fdc6624d1f9042 0x348608585b497ef))) (q (q (w 0x219619b88c910c9 0x2fe2691c5470b69 0x42419b4bf9841e 0xef2692c3c30876) (w 0xf0c68587b3151e 0x18fa693c5b103ea 0x106c5b24d2986ae 0x2a3e1d28a8e96cb)) (q (w 0x34ae27580c50879 0x151a4b6c53b12d9 0x151a696c04b0092 0x253c197843d0742) (w 0x34c64db86e89a5f 0x3141aa876918bd 0x115421d8bf70872 0x28542e54c5f8782)))) (q (q (q (w 0x34ce2c2899f1172 0x1a7438a8d358dde 0x12b44a04d378cc2 0x229e2c388a69a73) (w 0x7f44f24d3b8b5a 0x34ec3b383bc9a7b 0x34ee2da82c7058a 0x162c69fc14d1939)) (q (w 0x34ec0134d418f16 0x318c28080749a77 0x2854141821d00e6 0x1c1433c86990dda) (w 0x1adc150804d047a 0xcdc4a18d0b0112 0x1bb441e84b48d6f 0x1be433b86f30dea))) (q (q (w 0x4f46a1cce1107e 0x1e2c2c3858b1882 0x29543824d458542 0xba439a867f0e62) (w 0x177428684b105e2 0x9a406c81990c32 0x338414182d5043a 0x346411e4d47957e)) (q (w 0x1bb44cf87c71536 0x1be433b86f30dea 0x33846a18abf1a8e 0x10ec05a8d198f9a) (w 0xa843e681d71a8a 0x267466e807e9a8b 0x18042f885cb00ff 0x65413480bf0bfe)))))))))) (w 0xb5410e81d501b2 0x6c4676828303f2 0x99d99c2 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008532686258180),(12,145138219417609),(13,145140366901257),(14,145140367032329),(15,1376393),(16,1638537),(19,1144050660432199899),(21,15089778950057228369924),(22,130306960498860),(23,124258908332213),(24,32989040082975),(28,13691617436),(32,14942214005766452543494),(33,4026982431),(34,104465954169001),(35,2555846080552074081696962081587204),(39,1148540514956066990),(40,1148538315932745878),(45,60480052387907),(46,1319070),(47,188185324230183448801647394820),(48,9740205156482844770328),(51,51682885197843),(55,17181794485),(58,32644133314793692962357254),(62,10182836931263069331474),(63,10183017102186467467282),(64,14765490212),(74,117570913897313209141035014),(78,10256632915856673923090),(79,10256777031044749778965),(80,129757137559733),(87,7248355376),(91,970578542513086570893582401542),(92,48684557561756347999910747042725543940),(93,65300049485937138072700971695713861636),(120,995395035397914781),(125,59929692438560),(129,876612),(141,846777897163571371),(146,11879678120),(147,1319068),(162,1315079681447624741),(173,1324087980348211239),(174,1324114368627277863),(187,1071986469458690215),(188,47832715681817),(190,10134184023),(191,9740205156482844753944),(193,39050798727331431049034912450320040093),(195,12416589961),(196,6973698017312745242760),(206,7010609527555859275949),(207,9408902456310104449197),(215,129758010237125),(221,7382630445),(228,8560118008201522495624),(239,33538124881958),(240,4026916903),(245,7527127368819182772372),(255,34087880695816),(259,11879694508),(260,14027440332),(273,954864288354705572),(280,1121511768218574996),(282,64080005244108909900538012),(291,8043757814362546061384),(311,1053958873117704214),(324,32439150026777),(327,1148520721666203814),(328,842274297536159913),(329,954862088324022309),(348,122106156644342787438133278),(350,113262516986039),(367,1459212463790161989),(370,1677901844),(377,11953868503918762827842),(387,124259244089522),(390,12027664488512367419458),(391,12027736546106405347394),(401,193141617416390632146481496068),(407,1076484569916891300),(411,8597182655677521797270),(413,1071983718733234334),(423,529534195733996837767979041589043933528068),(434,463918595744276548),(437,7382605893),(438,6241755204),(452,7248535631),(454,12175278980096028401733),(455,113262516822174),(457,7449796687),(460,8560293671679284551816),(470,47834058006536),(472,51682751389769),(473,5167980614),(476,14027423944),(477,14027440328),(478,13825851550),(496,972894631594852532),(500,71939646596776409353797790),(506,6107602964),(507,126457461932231),(511,1148521271623344298),(513,129758144315579),(549,50033483948100),(553,8670969634171584471212),(555,9408879922918737649830),(571,56630956449871),(572,50033617788953),(573,69824827482185),(574,69826371051551),(582,139652943790294),(584,15503868085),(611,1017916331734122660),(612,130857387475119),(644,7181344845),(645,7181082669),(673,139654017663206),(674,112161730027669),(684,130299510521904),(706,1801509127295025210),(710,1058449279075893402),(733,14462675234789779685392),(734,12617359453),(735,1769950938648330244),(736,29139004497942),(737,1787965337157812228),(738,959382179283705925),(739,1805979735667294212),(740,569483248557709473859642834972),(741,14794631044877875544068),(742,15089787958356128956422),(744,3252489),(745,1153051812507123899),(746,7248388169),(747,8781708644858772160691),(748,14610163604140780027908),(749,14794640053176776130566),(750,14942204997467551956996),(751,1819523525804507194),(752,14351918195407746891782),(753,7382859849),(754,14610172612439680614406),(755,1751969531393949754),(756,1769983929903431738),(757,60480052453449),(759,3219733),(760,3252501),(761,3350805),(762,3186967),(764,3252503),(765,1582161660512826952449269436645382),(766,3219739),(770,3219749),(771,3252517),(773,3350821),(774,3186983),(776,8080633278769634050204),(778,3186987),(779,3219755),(781,255041944849009795357267329028),(782,215506963595273),(783,56628808704041),(785,3219781),(786,3020202016),(788,3187015),(790,3252551),(791,3318087),(793,3187019),(794,3219787),(795,3318091),(797,3219805),(798,12876169661212082176004),(799,1071985919098699949),(800,210470662604424519479910858758),(801,855784546461147286),(803,2555858464789129534723152861593606),(804,1121523315104096440),(805,71032620136623418419798216),(806,74962182506741867878875302),(807,7010587004609718722710),(808,188186834760201105790816354310),(809,981884780365406231),(810,963872587053252666),(811,131405465313438),(825,574474002033287802400930152614),(833,901165),(839,8560262144282467025032),(841,1076488969238724799),(843,1153061708111470767),(845,1153061708111732943),(847,1071985919098699819),(849,7010591510958326538409),(851,1712331),(853,1053968768722395188),(855,981897980142665818),(857,1035937872303792198),(859,1563323565895128878241448111151400033577160741155545448507),(861,837761893560393765),(863,128657693196491),(941,828761849185247380),(942,1044962122311188649),(943,14462598659850004201478),(944,1153051812507115707),(945,2089281327771555914135819929124868),(946,9187519002281500098761),(947,9408897944465281007823),(948,15906726044),(949,13355434071),(950,140204444598462),(951,140204444598494),(952,1351788),(953,1941669),(954,1541596841306040192501829603557380),(955,9187514495933093601479),(956,188186834870841032338734891012),(957,1751936540138848260),(958,7181492262),(959,14499483139698522718212),(960,1582216129875072045039775274549252),(961,14295916630),(962,140204444467390),(963,8781708649255677542556),(964,130307900022971),(965,14832853164),(966,50583239565331),(967,129208120131762),(968,140202699612334),(969,1148548762769801437),(970,51682885427225),(971,56629010030633),(972,6174711881),(973,47832917008409),(974,1148548761293119647),(975,2089303614319446410256819423412228),(976,15503868082),(977,1613860),(978,60480320782378),(979,855786745283059866),(980,8191345281054270775475),(981,17181548747),(982,60480052191273),(983,855786745484402842),(984,130305752391836),(985,131404995747998),(986,136904701427881),(987,130857655943355),(988,1148549312122773662),(989,2711877),(990,1121518367436087446),(991,5704851492),(992,1121496924677259414),(993,968391031363518614),(994,8523413693780588830886),(995,6912925775),(996,200565026485530252135976976388),(997,434181),(998,1474565),(999,3252519),(1000,5),(1001,60480052387913),(1002,1144016572014460980),(1003,1121523865061073065),(1004,824258248953872534),(1005,986406529182982294),(1006,696325),(1007,1153058408234655928),(1008,1058466323385409690),(1009,1121500773102297238),(1010,104466155479194),(1011,40134926172185),(1012,1121515067961417897),(1013,598021),(1014,1153058408301519029),(1015,140752186941621),(1016,2147688453),(1017,8781695141208057897161),(1018,1153061707843354831),(1019,1153061707843297487),(1020,1148521271623344282),(1021,8781695141208057634985),(1022,59929088270356),(1023,8523669574),(1024,8523472958),(1025,1121523865061089461),(1026,8523702345),(1027,1677885448),(1028,71939794188723605458084010),(1029,6308831264),(1030,61029204082720),(1031,1736709),(1032,11207688247),(1033,50583642497056),(1034,614088385079247605873489002692),(1035,8191340772507713487006),(1036,9372067505057135509588),(1037,14832795845),(1038,13691756731),(1039,127006345191574),(1040,999920078253891738),(1041,14228742341),(1042,7248453705),(1043,46733271146521),(1044,56631157776457),(1045,17946160159228959439340568004702289924),(1046,50583239565337),(1047,88255385108873683681992741),(1048,128654940528692),(1049,9408681751339450286230),(1050,14315015698961427202052),(1051,7315496992),(1052,8781690634857973596329),(1053,7181344841),(1054,2089303616435177306580855751229444),(1055,3959857188),(1056,11208081511),(1057,16040386663),(1058,47833453879321),(1059,1677901832),(1060,32439284441120),(1061,34088820318233),(1062,1638407),(1063,3691380767),(1064,5838921759),(1065,91815059841049),(1066,128654940790836),(1067,4026925081),(1068,3557007380),(1069,163424407381515613988601249796),(1070,828761849185206333),(1071,102816485245076),(1072,8191322759759008489673),(1073,7248453709),(1074,318543013706612852211906151264424379760796),(1075,71335294313368899676373157),(1076,3959873558),(1077,1053934678895460384),(1078,1148520721598955670),(1079,56629546901545),(1080,990912328639176863),(1081,6308831257),(1082,127558852591799),(1083,1071983720075411639),(1084,1153058409375244457),(1085,15839494205),(1086,876580),(1087,9187302805307043135638),(1088,16040648807),(1089,15503868091),(1090,50033618231376),(1091,50583642497097),(1092,7382859817),(1093,139650057068596),(1094,56630687998025),(1095,10134208599),(1096,6308986905),(1097,3557105684),(1098,9999974485),(1099,2751774728),(1100,1040455773703495846),(1101,128656282968136),(1102,126456320319590),(1103,140203706269759),(1104,1071986469458731210),(1105,4026966057),(1106,6308986953),(1107,1157555961890316507),(1108,46732801245209),(1109,1121523864994128056),(1110,954864288220463271),(1111,15168323771),(1112,129208120131771),(1113,124258908332215),(1114,15772303547),(1115,1941572),(1116,434221),(1117,102258742624314),(1118,139653681676340),(1119,7248191529),(1120,972894631593680937),(1121,140754602672239),(1122,1153061699587637296),(1123,17181409389),(1124,102265051635863),(1125,1148544913472209071),(1126,7181492294),(1127,855787295844245658),(1128,127008291594418),(1129,7248412713),(1130,4161241113),(1131,1613932),(1132,368676),(1133,1040453574143418569),(1134,15772303543),(1135,12818186272),(1136,128657222451259),(1137,6174670873),(1138,1351748),(1139,6174613529),(1140,2089303614319446441790812438183940),(1141,17181802557),(1142,999917878962200774),(1143,56630687899716),(1144,1071984270166999209),(1145,574473699433001613256558190728),(1146,5704851526),(1147,9740205152084194172948),(1148,15168323767),(1149,15503868087),(1150,1153061708111864030),(1151,61028331667488),(1152,7822266263500544573596),(1153,129207314866359),(1154,1071986469458690227),(1155,1153061706769293471),(1156,1121517267924459668),(1157,1148544913539522743),(1158,103916332368027),(1159,119860996030548),(1160,8634076146023964197018),(1161,70730351788228314702274719),(1162,109963645902920),(1163,128655344173108),(1164,128657491050555),(1165,119858982117430),(1166,3959873574),(1167,14228627605),(1168,954864288220463268),(1169,1144036913717919918),(1170,112712626946228),(1171,51682885640271),(1172,5839118368),(1173,14832804012),(1174,8043627195683929669788),(1175,1121514519010992287),(1176,1153043565163274450),(1177,1153058408503091386),(1178,15906717853),(1179,58830785011785),(1180,8523251547150365376681),(1181,130857655845051),(1182,8523538454),(1183,119860995547220),(1184,124259512541362),(1185,1148548761561784510),(1186,128657088274516),(1187,128657491918932),(1188,1121515067961442473),(1189,104466155479210),(1190,129205368488123),(1191,6863004044820049281179),(1192,954810955395948567),(1193,104466222637223),(1194,128657088421972),(1195,1153058407294894249),(1196,8670825501939333480623),(1197,3691388975),(1198,2324537472709533310996),(1199,7449534511),(1200,8670956115124821647538),(1201,140753260478620),(1202,128657088569428),(1203,999919528296767686),(1204,1071985919434211494),(1205,1062978720179642575),(1206,9408902456311715422415),(1207,8781690634858913194150),(1208,8707921669111542030494),(1209,8523251548799699968169),(1210,128656686538949),(1211,115461338890421),(1212,14967029911),(1213,15772303541),(1214,139652943757487),(1215,1144045712428490966),(1216,119860459299015),(1217,122608030023835),(1218,92366225145880),(1219,14966989000),(1220,140753260740789),(1221,1076484567702298788),(1222,7859263338287885222045),(1223,140753260732597),(1224,7315234848),(1225,139652608213087),(1226,14631256191),(1227,3959857193),(1228,65893504672012993299824796),(1229,981902378591313972),(1230,2631743854514420028257714186484956770114617348),(1231,696397),(1232,17181671533),(1233,139652607492155),(1234,17047437371),(1235,770065),(1236,1153058409308422345),(1237,4899520520),(1238,7248355369),(1239,8560329705974331408550),(1240,4161241129),(1241,995415378645057725),(1242,128656283091025),(1243,7382630441),(1244,4026867737),(1245,2679109),(1246,51683154042953),(1247,3959857172),(1248,69824827531341),(1249,69826371108919),(1250,1153058409375523029),(1251,6107603017),(1252,14499559723433250127876),(1253,15906439365),(1254,1121526613907513541),(1255,128657827389637),(1256,46734411997225),(1257,901197),(1258,360328106927792153),(1259,46733204037661),(1260,4161241119),(1261,3959857183),(1262,130857723322541),(1263,75264192528649149941842056),(1264,1071986469458731178),(1265,125238035656502422153406953054112239894532),(1266,14124629614399364414520497145393496068),(1267,14124629597067598885097520321049706500),(1268,2751758353),(1269,1144016572148334655),(1270,846777347407511660),(1271,4161085465),(1272,210473382429295761660389146628),(1273,12080021537),(1274,1144042960293060660),(1275,1035926878865449012),(1276,139650057699387),(1277,628930063954456742795341447322),(1278,51682885148691),(1279,927840490963058740),(1280,12080865429),(1281,1053958873118212202),(1282,8781690634857772146863),(1283,6308864032),(1284,990912328639266975),(1285,8117553796212875231381),(1286,60480320806985),(1287,6308831261),(1288,69822948220953),(1289,50583239565341),(1290,5704687645),(1291,14647093112288856678418),(1292,75263823616291722141278388),(1293,128106796474565),(1294,2089303612203420357024252308881412),(1295,8560262139884420497544),(1296,34088820318249),(1297,9482693929058885583050),(1298,24482445145825900224364548),(1299,139652272644191),(1300,120411020501140),(1301,990910129817329860),(1302,6308470805),(1303,999919527894007835),(1304,7248601135),(1305,193141617527008043445176549380),(1306,9777116656828877504516),(1307,9408839380075791401135),(1308,13624737989),(1309,4161142809),(1310,712711),(1311,3557105681),(1312,901137),(1313,7181082665),(1314,117661368910023),(1315,1067457028019355804),(1316,69521462848593783112138902),(1317,32988905807891),(1318,3691372566),(1319,2089303614319446428280013556072452),(1320,12215083159),(1321,1148544913002586302),(1322,255041944664600915159088676868),(1323,9187334333254019203238),(1324,67103352950425747769753749),(1325,121508518387863),(1326,14351918200355012345862),(1327,8154447284909244899501),(1328,463918595274367001),(1329,46733808017433),(1330,14965989446),(1331,50033483751449),(1332,1153058408503091397),(1333,1153038615817199803),(1334,139653681234011),(1335,13691756725),(1336,126458200203463),(1337,77077212341207866380173498),(1338,860289795624386715),(1339,5704810525),(1340,210470662272342588258800156676),(1341,227806659448066174745609027588),(1342,9187528014428490023111),(1343,1153061708111863998),(1344,69825901027369),(1345,32989308706857),(1346,2751774756),(1347,14765490244),(1348,50582903824409),(1349,8523276326),(1350,1062978720179380399),(1351,77077839544019371282784442),(1352,8670969634170108092603),(1353,7248207919),(1354,210474289123660472632270176260),(1355,60479314198591),(1356,5704753181),(1357,5704761373),(1358,5704917069),(1359,4161142813),(1360,140203706007647),(1361,12175256455500821782597),(1362,2089320948200522271119745751318532),(1363,990912328840544404),(1364,120410819035284),(1365,46732801286169),(1366,50033617985561),(1367,1121523315305283753),(1368,1144045709810909342),(1369,22971214066318568870453252),(1370,8670825501388973662362),(1371,25692330236670256298983428),(1372,4161241117),(1373,4161183773),(1374,8781695141206178521257),(1375,4161118245),(1376,4161183789),(1377,16949421711509181412519286739407257604),(1378,9408686257138100986026),(1379,7382573104),(1380,7382573097),(1381,59928820023328),(1382,8191322758108935536798),(1383,1071985919098437788),(1384,1765440743830519847),(1385,12818284569),(1386,8486466144293484150846),(1387,46732801155094),(1388,1148548761762881719),(1389,12819243180),(1390,1148547112294277310),(1391,6107619350),(1392,2576059161281805723769204740505604),(1393,24482555826290342481674244),(1394,17180631108),(1395,9408807852129016660127),(1396,140754602934335),(1397,3020234790),(1398,855784546460033047),(1399,6107619398),(1400,56630956449865),(1401,14362566807),(1402,47832447000596),(1403,75264155603631956639121576),(1404,69824827285529),(1405,5839118358),(1406,1148547113099509926),(1407,8154442768665032409258),(1408,12685025454),(1409,72240918636317007984967830),(1410,8744603467186022228116),(1411,9445651799581023117460),(1412,1582216134105869691833208356782084),(1413,51682885541955),(1414,119859452297371),(1415,918837140670292132),(1416,8744675526429528965284),(1417,8486340043504723755060),(1418,136901614280841),(1419,12685050005),(1420,14362861719),(1421,963871487609421990),(1422,963886331083546790),(1423,6308929565),(1424,8043739782374401204373),(1425,884741),(1426,14966767767),(1427,1040449725718405302),(1428,927841590474686518),(1429,8781695141208057569449),(1430,8043699253277631938715),(1431,9408879925118163730598),(1432,1121517267924459716),(1433,74960337611633373553688740),(1434,1121523315305259177),(1435,128657222492246),(1436,1153061707843092655),(1437,116010624852116),(1438,1153058409375260841),(1439,210470662604424519480112185350),(1440,8781695141208056643639),(1441,1071986469458690235),(1442,14315164335341316472836),(1443,8597038522895112151190),(1444,120953729032254),(1445,129205368479925),(1446,7248257069),(1447,46734143463449),(1448,1121500773102297254),(1449,124258908299445),(1450,68310950437828386891301030),(1451,8117540287063394943124),(1452,529893047275268854688952844347),(1453,7382851664),(1454,7382851632),(1455,7382851657),(1456,140750106239147),(1457,129206442090654),(1458,614082944839254345500363096232),(1459,1121499673456427177),(1460,128657222639702),(1461,1053946229137195179),(1462,4746643452374087700236693711143076),(1463,140753327792309),(1464,77077507326949917331005493),(1465,963886331083546793),(1466,14631256171),(1467,1121513418693992617),(1468,1121518367436087494),(1469,136901614297225),(1470,8670969634171383144620),(1471,382823562458898454),(1472,75264377018611734270156972),(1473,1040432131384615062),(1474,1044933531653185672),(1475,140203773452446),(1476,9408879910273146044591),(1477,8781690628810659405990),(1478,855784546662473897),(1479,1148547112495603902),(1480,200564724659903718100427653124),(1481,140203236450487),(1482,1040435979809628329),(1483,1148544913002389663),(1484,188182603630526434778317717508),(1485,954863182198333499),(1486,131405465510046),(1487,16040845503),(1488,12064512921968861904900),(1489,9408879931166014554295),(1490,9999712309),(1491,29140279623709),(1492,589325654989379256912983703718),(1493,1148531167496429742),(1494,140201558532279),(1495,1153061707239243959),(1496,963880278802743337),(1497,130857387475110),(1498,140202699579566),(1499,9408879927317589729454),(1500,61030210969662),(1501,127008291610805),(1502,9408897951063156121801),(1503,1053941280126353468),(1504,1148547113099706558),(1505,8117526774614707372085),(1506,8634067138824910708890),(1507,1144019320927740062),(1508,842270998262964375),(1509,2089281327771814240610445900775428),(1510,102816350953621),(1511,60480052404303),(1512,104466155413658),(1513,128654940602420),(1514,129757137559725),(1515,17047568570),(1516,128657222451268),(1517,139653681938516),(1518,1148531167496462510),(1519,139654621659356),(1520,9371981935019914412126),(1521,9408830389920309264538),(1522,1153061708313092311),(1523,128658296324164),(1524,990912328102305951),(1525,8634112172071532183646),(1526,1035930180957028414),(1527,8486340042404406280254),(1528,15168323751),(1529,1071983720075509958),(1530,8634112172071532789812),(1531,70428120337833205308014750),(1532,1017913032997937318),(1533,140201558532283),(1534,102265185853589),(1535,1062978719843868847),(1536,963143647578501735130467532806),(1537,14462598659850205528070),(1538,59380809392169),(1539,103916332343447),(1540,58830784749609),(1541,990912328840503455),(1542,8486403096098664415304),(1543,128655343255610),(1544,837768498012176421),(1545,932350138709885086),(1546,837721213576364087),(1547,22972099564081151553437700),(1548,117660227461206),(1549,139654620708923),(1550,8191322758108935536795),(1551,986405429537317021),(1552,837761894231523381),(1553,116561655005265),(1554,121508854186139),(1555,67103463608383188885536919),(1556,14832853189),(1557,7785453845094555959446),(1558,963872578731434007),(1559,824258248953856148),(1560,139652204494907),(1561,139652205330516),(1562,1144030865665278044),(1563,1144016572014461054),(1564,628944875251336109587359522983),(1565,5152316418058945409739649749311661),(1566,70428267776658012605071529),(1567,128657088282692),(1568,8707723493685574607012),(1569,128658296529007),(1570,128656485163167),(1571,129205368479898),(1572,999919527893991621),(1573,8523251546600273993878),(1574,579426366505895801857896915130),(1575,6936804533563976687785),(1576,7600914343464887795870),(1577,8228211743205946220710),(1578,8634112172071532839006),(1579,1053958873118212180),(1580,8080529691030267969695),(1581,8117553796212875280533),(1582,7010587004609450205339),(1583,71939757286245853050871994),(1584,129758144315565),(1585,1071986469458526366),(1586,837769594772381754),(1587,131407344656581),(1588,8781505959783715651753),(1589,9408879933363896836265),(1590,7896062248094149165214),(1591,64685132263725575643144350),(1592,8486403093893734916150),(1593,1144045712428351647),(1594,8338730057169554972838),(1595,126456320483430),(1596,8117553799512148492474),(1597,9371999934023919272063),(1598,136355146301499),(1599,140203236311215),(1600,8486466146493447602262),(1601,128655075303478),(1602,15703957528),(1603,591806371361659411921072644255),(1604,963862685005873184),(1605,1035920280117542944),(1606,116559507521596),(1607,8523323606393536454814),(1608,1053900593229914167),(1609,1053959967663177783),(1610,1035945568885260343),(1611,122407797983596014106558480),(1612,66499000698575874499756190),(1613,9371999958213309300862),(1614,846777347407683748),(1615,990912328102043799),(1616,8191322758108935348379),(1617,1035930177400258623),(1618,66196289538246061134823594),(1619,67103500542408130997485719),(1620,900822188578897983),(1621,8670956116224333275310),(1622,1035927976698961979),(1623,70730278001253668527489173),(1624,9371981919625544007806),(1625,1053942376886517823),(1626,1144016572147818555),(1627,71335294344902343942168731),(1628,9371999958215457046634),(1629,7822338321094582501532),(1630,1144024264971501616),(1631,74961518347386873374638276),(1632,69521425950599286816833686),(1633,950363987530563738),(1634,67103500542409780936261790),(1635,819747495319404598),(1636,116560715833428),(1637,272377941692579388081259544580),(1638,8117553797861740019867),(1639,6174670877),(1640,118780098083942008430395396),(1641,106180727402945769490059087701140614201348),(1642,1148548762635296943),(1643,71335294317890093301997764),(1644,843783),(1645,71032472495102539003814066),(1647,129757137698997),(1648,507921),(1649,1062978719374221499),(1650,9740241199025571037208),(1651,8707921652069246017705),(1652,126458200129553),(1653,753681),(1654,34088820318256),(1655,98530627521421809893826589),(1656,128656283263048),(1657,990912329042010308),(1658,67103500542403732950991004),(1659,6936818042713390014618),(1660,103366643761306),(1661,67103500542410879978127518),(1662,8670987630975558926500),(1663,589330491430671611160809824443),(1664,66196621678716380887007401),(1665,11208220775),(1666,129207381754012),(1667,139654621528252),(1668,69826371051575),(1669,631419848451025172784362283167),(1670,1153051261811777723),(1671,15704514584),(1672,1053959972763549716),(1673,4746633558828370772311303246823580),(1674,8486466160788306247764),(1675,227806659448093205139466272772),(1676,38219645839413102226554162064273031194),(1677,1153061708313116735),(1678,117660227297366),(1679,67103500542409780936302778),(1680,1148548761762652315),(1681,77077655112609079869554862),(1682,70428120337833205442355359),(1683,5192928280196778113133111506821306),(1684,8781708649257691111597),(1685,591806976304193572902125428893),(1686,131407344877727),(1687,21833790207915923184959103951881937957432952389790),(1688,1053934679164272720),(1689,311992929754932388073148907524),(1690,3772973882778427868728297452077060),(1691,64079931439087975486144570),(1692,129207314866354),(1693,5030626912197303227197557751562423),(1694,14124629614400271108885208117274525700),(1695,846777347407716521),(1696,9482621869813164056745),(1697,4665484111256482205365722904035332),(1698,23477934937532592928446537094371521402039647944763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107574,get4 s2107574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c54d84af1055 0x1bd437683cb133e 0x267437c86770de6 0x1f346708d43027a) (w 0x229c438499d8362 0x16d46a282c919bb 0x16642738d370b5a 0x1a643204d458842)) (q (w 0xa8c50a83cb0cf2 0x351e4ce883f1736 0x351c37682a31339 0x34640ec8268933b) (w 0x35120ecc28319da 0x16642108d370d6e 0x9c62f84df09ce 0x310662082c88d6f))) (q (q (w 0x2fe2453c8a7131d 0x13c406283bd02be 0xd5466f876909de 0x229c21d87670872) (w 0x57e0138d3b0d6e 0x18fa278c1450965 0x18fe2af878b0856 0x1ade27c896d16c5)) (q (w 0x2d421b869f04d1 0x87408b806b01e6 0x45e2af828305aa 0x2afc2ec860709e1) (w 0x45c37984b3133e 0x45e3e680d319c2 0x139c2cc84211a6e 0x14043b4858902e6)))) (q (q (q (w 0xa842af82c70d6e 0xda41b6469f8c7e 0x17c42e5807f06db 0x19405f85ff0c02) (w 0x1fe55f8ce1043a 0x7f44cf87c70171 0x19dc37986f5028a 0xb4c55f807f0df2)) (q (w 0x1fe3e68d4319c2 0x1fa05cc15913e1 0x3d4134803901a6 0xa044928195038a) (w 0xa842cb84f90d6e 0x10842cc84e71a6e 0x1da42c48116838b 0x108469b81c50a02))) (q (q (w 0xf0c2af84e70b32 0x5cc34f863f0542 0x337c1aa84f6822f 0x1da40a48182838b) (w 0x16d431f8117038a 0x57c2af85630b5a 0x1b1208bc02718be 0x1c140afc6ed105a)) (q (w 0x290454a855a8bff 0xad411f8b9b0022 0x34dc3e685ff047a 0x3d40518ce703f2) (w 0x108419b8089077a 0x145c26f84e70b32 0x1154221853d0a76 0x9c3c585130362))))) (q (q (q (q (w 0x2d1a11fc58b022e 0xad62b084f3184e 0x65427a8a2f04d1 0x20fc0fc813d03aa) (w 0x23e234fcced0506 0x9c2d3845b056a 0x3d40ac8780856b 0x12fc4e987c71536)) (q (w 0x1bcc37a89ff0dda 0x1a7c67086f90cee 0x1a7e3e681b10a2e 0x1bb435bc78d1339) (w 0x1a7c5cd82a3054e 0x108411f8d37056a 0x14f429d84e70b32 0x11542218027022e))) (q (q (w 0x8fe2c5878b0a26 0x3d415ac0d900fd 0xa8416482d503b2 0xad40ec469f843a) (w 0x29ea15ac21d05aa 0xa8c1e58a410cf2 0x1f3441f82b51736 0x12fc3e380b8856b)) (q (w 0x19dc37986f50dda 0x3d415a86f90d2a 0x6c4273842112e2 0xa045d78d370f9a) (w 0x108411f8d2712c6 0x145c0b984e70b32 0x9c08b853d0a76 0x144c22d84550886)))) (q (q (q (w 0x1f1c3cf40b98f16 0xad60bc86d0847f 0x1c1a05cc97b0171 0x1cc520870b1996) (w 0x7645cd82a3054a 0x8fa453c7cd043a 0x12f4151823d0612 0x1a5437686f5097e)) (q (w 0x8fe3e688a70df2 0x84c6668d3709ce 0xa0448680f51a4a 0x15940d7859719be) (w 0x2d4279835509d6 0x108405c843b0872 0x145c26f84e70b32 0x318205cc027022e))) (q (q (w 0x13ce3c5842b0a26 0x30f2453c5991a6d 0x169c49283bd190e 0x14f429d858f0b2e) (w 0x31bc2d38592933b 0x13ac21e80c501d2 0x267629d899d0ed2 0x99c03f80d505a9)) (q (w 0x139c2108281047e 0x1da203fc0f50a2e 0xef403f85971a56 0x139c21088a7133a) (w 0x13cc2b1855f02e6 0x14f405c83c10786 0x1fe01381170a76 0x3561e1825516e5)))))) (q (q (q (q (q (w 0x1c0407a8c970bbd 0x1c6c34e83bd0e2e 0x27c211fc5170b32 0x2d6438586790f8e) (w 0x156c0dd81dd0546 0x1f441348b9b1482 0xeac05a81950262 0xd5466b843d09fa)) (q (w 0x24040d78cdf0502 0x3d40a481830ed2 0x1fc06a823f077a 0x158c1e083c309e6) (w 0x139c21080b90abe 0x45c29e853b0a2e 0x216a03fc4e1004e 0xf2c25f878d05d6))) (q (q (w 0x1bbc28c85031462 0x19ec38d87150e3a 0x33b437d40b98cc2 0x45e3558b5c81ab) (w 0x7540fc858101a9 0x84c2b28139025e 0xa842d6858b0f16 0x8dc05c80270b6a)) (q (w 0x13840b9844308aa 0x29ec43e418380fe 0x1a7438a871d0dde 0x1cda0eac00b0cf6) (w 0x160406c8687167e 0xa0c67082d501b3 0xa9c35b423f907e 0xa0c10e823f1736)))) (q (q (q (w 0xbac527423f83aa 0x19dc37986ed0dea 0x2c11f86f90d2a 0x162c61f826783aa) (w 0x60c16485b31286 0x9c210804b070a 0x1e2c22a844300fe 0x1ade16385b48307)) (q (w 0x1e3442dca1500e9 0x1c5438e86ef0a06 0x250a453c67b0d3a 0xc2c4664a2f9a16) (w 0x99c37d86f90dea 0x160434f423f847e 0xa042c585b31062 0x229c3c58421047e))) (q (q (w 0x28bc61f844308aa 0x9c0c18d130d6e 0x110c270817300fe 0x60e22d845908aa) (w 0x872133c2c50b69 0xb54670883f01b2 0xa0c2c58d1b01b3 0x110c4538831047e)) (q (w 0x1341338865187e 0x137c01384210306 0x1e2c22a844300fe 0x304a0c1c45b08b2) (w 0xa0c06c423f8096 0x60a06ccc3f1062 0x165a0c1c0270f26 0x243406585b3926a))))) (q (q (q (q (w 0x16ca3c9c6b70d3f 0xcdc51788c919f6 0x140c42d4a7b8876 0x1a7438a871d0dde) (w 0x1604386485b8cf6 0x36606c82a3152b 0x20c438682a303b1 0xf2410e41d98b02)) (q (w 0x1bbc60788a7168f 0x1a2453c1d90e2a 0x216c25982190132 0x76437787010e2e) (w 0x229c14085970a02 0x2d4666879314f6 0x9c0c18c4d0876 0x31020c1c07f09be))) (q (q (w 0x16b44a18a2f0b0e 0x11c41f6485b8f16 0x1df43e389f10f3e 0x1c5c28182eb1462) (w 0x1a7438a871d0e02 0x229e005867b0e36 0x1d0438682eb14a9 0x1d3c35a86870e6e)) (q (w 0x229c2c08a2f8016 0x9c42d8a55987e 0x6c422a844300fe 0x1e2c14d814d193a) (w 0x1b1a42dc18309c2 0x2d66380871715ea 0x2d625aec5190e7d 0x1ac5d7cd110b02)))) (q (q (q (w 0x304e6268aa717f3 0x146445381b509d1 0x1c74281810310fa 0x267c60b41b58e36) (w 0x19b439b8a2f14ee 0x6d4517c5810d6a 0x1e4c1a48c13184f 0x216c21d843914f6)) (q (w 0x137c0138183042e 0x60e270817300fe 0x1df44e48a3115a1 0x1c7405c85030a16) (w 0x198438d869d0e2a 0x7f44ed89f08f27 0x1d0406a8ac10f8e 0x1ad4343866d0e6e))) (q (q (w 0x216e2c080d58e9e 0xcdc464803506b5 0x1bec68b87369193 0x160400586b50d0e) (w 0xa6c69f400b8172 0x11543c58c3f0016 0x13840b9807f0886 0x1e4c37740b9846e)) (q (w 0x2e434f843a8f27 0x2e603f81831a5a 0x75234fca8f10c9 0x295206ccc3f01b2) (w 0x116422d81b10d3e 0x9c22184550f16 0x2e403f818309be 0x6d60ec81b483ab))))))) (q (q (q (q (q (q (w 0x2fdc0da8217184d 0x2d41a483a11192 0x2e40ea843b0872 0x34b4270817309be) (w 0x2a05cc07f0306 0x2e61f80d9046e 0x2c0a6829b1201 0x5cc221878b08b6)) (q (w 0x36642d88308017 0x303a0c1c2370f26 0x1c543808717107a 0x36433d871b0d3a) (w 0x2db206cc1830f9a 0x158c2af814902c2 0x229a0c1c26704aa 0x1c7443e8103157e))) (q (q (w 0x36410b8183145e 0xf0c0b985b50542 0x22e44f840d98782 0x276c3e382a50307) (w 0x1bec39b874101aa 0x1d3c35a86870cda 0x8dc3c980d58b02 0x142c45341b582e6)) (q (w 0x35438e86ef181e 0x52469740d5836a 0x2c06c8d2d01aa 0xf0c1e085630abe) (w 0x138403f80270172 0x9e22a8cc48017 0x1b4a03fc1230da5 0x1b1a05cc7410f36)))) (q (q (q (w 0x35638a86ef15ae 0x1b7206cc83f0df5 0x1c7428c81b59112 0x144c4ee41d58e36) (w 0x99c1de41d98f16 0x2cfc10e469f8d6e 0x8f235bc4b10966 0x182c0a247938132)) (q (w 0x20f603d8b3e8c17 0x7f4169485b879a 0x229e3c988659996 0x58463a8b6b16c1) (w 0x10e452d84409193 0x16c4547869293bb 0x14ac3974a2f8b5a 0xfdc4ee452b8e56))) (q (q (w 0x29561e18409080e 0x296e116813d0f7d 0x1d4a53dc57d0e25 0x14ec1de4a8f98ee) (w 0x43c5ff82ca95a3 0x82c61c87c114ae 0x2d861e1897a94af 0x2db639d82ef0e5d)) (q (w 0x16b4685869b1739 0x29542b485b1145e 0x310c28c8756973b 0x16b411f86929827) (w 0x4d40c44c278b62 0x30e610789770aca 0x307261ec04b18e5 0xf0c21d843907ee))))) (q (q (q (q (w 0xf0c5ce800a987f 0x1a5c1638ad0973b 0x2c72568c5b10b5a 0x295c2888b110252) (w 0x295e105897b0abe 0x1c02588c57d1961 0x2c4439086dd1502 0x263c2b58a571623)) (q (w 0x2222620c00b16c2 0x31045eb4c4d8a06 0xd422c8ca69883 0x2fa467a4c5f86b6) (w 0x1e2c0a68cba98e7 0x15a4498845908b6 0x2c26e83c314aa 0x335c66f4c878416))) (q (q (w 0x1f8c1aa8c72992f 0x296c0448a6f053a 0x1cbc39d830307de 0x20a2653c20b0e8a) (w 0x1c5c3898cb188de 0x13746538cbb8afa 0x2c4c78d4104b6 0x1cba643cc41190e)) (q (w 0x321c5eb4ca78bc6 0x1e2c5378234990f 0x137461f845908b6 0x1c4a11ac00b04b6) (w 0x1cea665c7170bd6 0x32ec3a2872f111a 0x335e2be87529977 0x2a3a643cc87151d)))) (q (q (q (w 0x32ec5474c419882 0x310426e8235151f 0x5fa11ac00b190e 0x6c417885d90ba2) (w 0x1e2c1e5882d163e 0x2b820bfc46f0886 0x2b8645f82d30a1e 0x11bc1e58b1f05e2)) (q (w 0x11345704c418406 0x2b861018c41089e 0xa042cb85010369 0xfac185817f15c2) (w 0x3044290846f0406 0x1a7438b867b0dba 0x1f544fc8c370cc2 0x27e438d417f9866))) (q (q (w 0x317a570c17f0fab 0xe741098941095a 0xcdc20a89dd080e 0x138c18f8ae10786) (w 0x306219bc2350016 0x29ec17783b706ca 0x2a3a1b2c5211a2a 0x2c19b8a7b89ba)) (q (w 0x16446818188951f 0x62629085e30a02 0x1bc4654884b0d91 0x840c48c198e26) (w 0xbbc03c83d08313 0x1cbc39d86d71867 0x328c4254c418dfe 0x62438d86f90da2)))))) (q (q (q (q (q (w 0x110c3c581899882 0xf0c52a85691262 0x96426e8235151e 0x1f5219bc00b066e) (w 0x1f5619b82351622 0x1b5a53dc00b14f6 0x2a3e37f86eb1556 0x1e2c2b785690311)) (q (w 0x137461f8a550886 0x8d40058a7b0faa 0x7442c84189866e 0x8d622c878b14de) (w 0x16c42c7893518e5 0x95c11143378b6e 0xe8419b8235184e 0x263c3b785b10d26))) (q (q (w 0x1f5600581890b6e 0x2eb252ac4190ae9 0x222436c4a7b8a76 0x11044208b1c9557) (w 0x140c37d4b11984a 0x1b8c52187409883 0x23543684c738dea 0xe8419b8d271622)) (q (w 0x2b442d882a10d26 0x6243b785170b6e 0x2dc437c4c878016 0x349c28b8b11190e) (w 0x1a4c1d08337184a 0x16c43b787d515a2 0x2c460c4800b0b6e 0x30a4588856f067d)))) (q (q (q (w 0x1a4c1d0839b066e 0xb1c3d9801f15a2 0x1dbc2db84e30b62 0x1b8a2b7c1890016) (w 0x196c34886db114e 0x258c1408bef1362 0x309c150851708b6 0x16c40fa82c901ea)) (q (w 0x1f542b7876f1a4e 0x2c4600581890b6e 0x1dbc2c784eb0879 0x42c5888b718b6e) (w 0x16c43b781f50592 0x6242db856f184e 0x16043a7456f8016 0x25c25f7c71b1623))) (q (q (w 0x1e2c22d81f50ed2 0x157c2b188c892e3 0x1a4c1d08c250882 0x1dbc0fa878b12e2) (w 0x2c2db85b1058e 0x74c4ce85149193 0x164c2af8563124a 0x1dbc46489310b1e)) (q (w 0x2c26e8b9d0b6e 0x1a8445387029193 0x1c92453c88d0cc6 0xa0468a88a70f32) (w 0x1cd43cc8728914f 0x110c22d8963114e 0xb2407a810b16e2 0x13745ce88c9184e))))) (q (q (q (q (w 0x7d415085170ade 0x6243b785b70b62 0x1b320c4c7d50016 0x32ba2b7c7171096) (w 0xf7407381af0ed2 0x11542b483df1042 0x2c0c483c11266 0x1f5607380868017)) (q (w 0x229e10588ad1639 0x42c0878cc10881 0x23261e18415077a 0x16d24b8c2a30d89) (w 0x804559499d847e 0xa0c4134b1d91a6 0x1a6c29e88c8973b 0x23262d68a2f0b62))) (q (q (w 0x1b124a8c9510e61 0x9ba517c6ed1096 0x16dc6134c258b02 0x1bcc42586ca990f) (w 0x15be2b786f49947 0x1e4c368868d10c9 0x1b0a3c9c7cb0f36 0x15bc517879302f2)) (q (w 0x1bbc3c9870090cb 0x258c14088650ade 0x3d40858b7108b6 0xa8428b8c870592) (w 0x23243b785b103ea 0x1e4e00585b70ae2 0x1dbc1d0881b066d 0x1a4c20c839b0682)))) (q (q (q (w 0x15cc5bd85711192 0x1e4c16387b30016 0x2b442db85b10ede 0x309a19bc5b70f26) (w 0x15cc19b898f04ae 0x1c0219bc00b0b6e 0x1c5c39086c715f2 0x206e19b8bd68f27)) (q (w 0x219636b884b0dfd 0x232636b8b9d0dfd 0x1e4a517c73b0e42 0xddc28a4ad18afa) (w 0x165c074829e96e3 0x5e43824c2796e2 0x1c2a643c7310d96 0x1f5421d4c95992a))) (q (q (w 0x10243bb840e9953 0x1d3c5af87288eef 0x28be19b8a2e995f 0x32ee39081790e21) (w 0x32ec52bc25714ad 0x1b5c40d8a2f0e8a 0x540594cc1866e 0x10e435388230682)) (q (w 0x20b41f5844305fa 0x1bbc237812300f2 0x15f438a87170d8e 0xc7c0bf825916e6) (w 0x2dce5ce86d082ff 0x1c6c39a8cfb8df2 0xcdc0058ad102fe 0xcdc52b417f9982)))))))) (q (q (q (q (q (q (q (w 0x148468443379036 0x15f438d87170e02 0x5fe0bf8cc1066e 0x33040bf836518ed) (w 0x162c2c38ce682ff 0x29440c3843b0f16 0x208c4ef8b7b04ba 0x15dc2b889dd0d4e)) (q (w 0x61e1e184150812 0x1dda19bc57d145d 0x10e421d8597180e 0x178c1e885010886) (w 0x1c4c290807905de 0x1c6c38a86c70dde 0xf0c0c38a2f066e 0x25ec005881b02fe))) (q (q (w 0x5fe40d817f0786 0x31f20c3c5810e6d 0x56425f433782fe 0x14c42d143658a5e) (w 0x18e41a7452f8562 0x22e459f802b106a 0x14c6039834f933e 0x86a3bbc5230ebd)) (q (w 0xd3e141821d069e 0x78629281e1097d 0x19bc1a780730439 0x1d0c3a886b90d12) (w 0x10841a7c2830e72 0x474250466f89ce 0x19ba35cc4710d13 0x1ce437e8337142a)))) (q (q (q (w 0x15c16d433782fe 0x16c3bd466f80aa 0x14344f288350a46 0x78402dc8b900ea) (w 0x1cc34086a90cce 0x276c141821d00f6 0x276615389d89037 0x6fc312849b0ab9)) (q (w 0x126c16c41bf836e 0x7f4517c55b13bf 0x11c405b89f1054a 0xf2628789fd0792) (w 0x25e2016c1d30059 0xd8455144018802 0xcbe2af832e93e3 0x33ca1b0c3610719))) (q (q (w 0x99465a438d88aa 0x21861df886094af 0x2e0243bc4ab10ed 0x83c5b34aa383a6) (w 0x2cfe25c8c1295a3 0x29ca5b3c53d19a9 0xdc0f54a738902 0x2c1e01b8b0683d7)) (q (w 0x2aca5bdc4ab17e5 0x42c62e4ab3800a 0x2fce22a8ccc9703 0x2c72596cb2d019d) (w 0x33846694b1d800a 0x20ae591882a980f 0x8f404d80991795 0x2ffc1bb89809797))))) (q (q (q (q (w 0x13541de81ed09fe 0x1fdc2d6848b071e 0x14d45f284a914fe 0x2a8e0168aa297cb) (w 0x2e02559c0551565 0xf0c4534b818426 0x2ffe2cc8c7a914f 0x5fc38f8217066d)) (q (w 0x1dfc4e48a12866f 0x822509c99f1172 0x1e3403a4c1386f6 0x31ee5cd8ca298bb) (w 0xa0c41389970d81 0x2cf626e8b3c98fb 0x2952646c2831919 0x323465ac259167a))) (q (q (w 0x30c42db821718f6 0xc2c1848bca9863 0x1a344b886c507d6 0x31f23e5c7cb173a) (w 0x1f2e2db87cb196a 0x1c1c29e8cb518e5 0xef415082a30b5e 0x16dc10b87cb0ade)) (q (w 0x121c2428c3108c6 0x1604395456f866e 0x14645af47cb9052 0x85c2be88c89797) (w 0x7522b7cc310ade 0x1c042808cb50d2e 0x16dc1de87950b1e 0x110c38b8485090e)))) (q (q (q (w 0x1c5423186c7105a 0x444109824c83ab 0xb2c02248c98226 0x23264be82591192) (w 0x1e4c464882915c1 0x118c38b821703aa 0x1e4e2f4875e83ab 0x270c3804ae18136)) (q (w 0x15bc0ea4c318a42 0x15f43a241d5866e 0x1cd45b9871a8adf 0x209c36b41d583aa) (w 0x32d626e857096e7 0x118c58f8581069d 0x1ce438f83370842 0x186c1f541d583aa))) (q (q (w 0x5940538250866f 0x2cf412c85a9077a 0x1bb43ca86c2814f 0xd3e3cf877c84a3) (w 0x96c2b984dd0f95 0x1e5430f86c08f97 0x9444c787cb152a 0x1f2e12d895684a3)) (q (w 0x140c39288890dc6 0x263c3a085191796 0x20c2128c2510dea 0x16dc12889ff0d2e) (w 0x20c62318485090e 0x8d4118891f0b25 0x20c412b8223114e 0x5fc23185b704a2)))))) (q (q (q (q (q (w 0x15f465d86d68447 0x88c2b781d50446 0x964022425183aa 0x88c464817e8adf) (w 0x27e44bc87e29063 0x88c4be89231062 0x88e0ea825102fe 0x1c4c128c5b70f95)) (q (w 0x3132418c7171052 0x16dc4c7871d0a32 0x5fc23188310dba 0x1c8429089c29063) (w 0x5fc23187011062 0x2d440f9876c9063 0x121424383bd058a 0x22449e48c982fe))) (q (q (w 0x25f439089230fc6 0x1c5c37788311192 0x88e0bf81d50446 0x1be42db898f1621) (w 0x88c38d8cd70e36 0x3244386422383aa 0x20c616380448fc7 0x10f41ab8bad18a1)) (q (w 0x82c3ad883117fa 0x7c18e868e8eb7 0x1e445c684e10836 0x1d6a418c5a9090a) (w 0xd1a3adc98f1a82 0xf2c171868f14e2 0xd417d48c9803e 0xe741cb8cf5068e)))) (q (q (q (w 0xe5e347831d0096 0x1ce444688c90e59 0x106c0c487510e86 0x6241cb48c98446) (w 0x1e2c2c3819e8313 0x1e5436a419f884e 0xe5e11187430e1e 0x622213c2550eb5)) (q (w 0x106c00f88c90886 0x88c0ea86fd084e 0x1cb41cb88310313 0x1bc3a887431052) (w 0x1bf438f85810eaa 0x1cb20eac22303aa 0x5e436a4397911a 0xe5a213c70f0e3e))) (q (q (w 0x75423184270312 0x1d443a185810eaa 0x306c11187390e3e 0x86a0c4c2230e3e) (w 0x2b0441a41d5907a 0x178434188348447 0xc2c4e0852f08fa 0xc24179439787d6)) (q (w 0x109e2f584bd13a6 0x109c1858c010c41 0x2892341c4bd097e 0x65c27446d5942a) (w 0x186431c834b0dfb 0xfac2ee802b0612 0x1b542388b1f0e1f 0x155410081fd075e))))) (q (q (q (q (w 0x34342c7472d8aae 0xa3456985b08e73 0x1ae42508a2508c6 0x170451247438246) (w 0x164c14088d5055a 0x1b2c4a887430886 0x7f46118b3d0e0a 0x315c2ab85550402)) (q (w 0x199433f87370a32 0x1d0e2db87310e6a 0x1e6c3a8c46315d1 0x17ac28b876e8eb7) (w 0x7f436a483188c6 0x14642ab85550402 0x1f7441686d30cea 0x146436a85549193))) (q (q (w 0x1ae446446d58da6 0x196402186d49193 0x173c47b40438d8a 0x1e409187f10efe) (w 0x8040fe866f0086 0x5cc18f8b3d118a 0xebc24b870e8087 0x14642ab85550402)) (q (w 0x113c22686a10e56 0x1b5641888288cb3 0x1464387c1fd0aad 0x10c331872b0cb2) (w 0x113422785930502 0x28f42db88c90886 0x155428c86e88087 0x7f40cb465991a6)))) (q (q (q (w 0x18e430c834b09d2 0x804184802b0bba 0x290c2ab83eb0cb6 0x164c140886b0a32) (w 0x127424b8443089e 0x19641d783b500b2 0x16dc36a80431192 0xd2e3ad87948087)) (q (w 0x16dc59e870b0da2 0x18e441d87288c73 0x18e452186e68c73 0x1d0c13280430e9e) (w 0x289414080308087 0x20b4221844f0b26 0x155c2aa820103fa 0x2cf438386cd0246))) (q (q (w 0x2f2c5ae872518e6 0x199c340873f0e82 0x10843a185b70086 0x16dc39c87610a02) (w 0xf32018c5670312 0x1ae4512804380ee 0x301c1568a2480ef 0x7f41d78077089e)) (q (w 0x45c4e985550402 0x1bec59e86ed0d86 0x17ac378865d0cee 0x1bcc55586f90d56) (w 0x99401886ab0dea 0x16dc39c87610a02 0x15ba018c5670312 0x168c38280778542))))))) (q (q (q (q (q (q (w 0x54058456f9386 0x11bc2b746398246 0x4845d3456f8a42 0x156c23e852f144a) (w 0x1b8410188bf0a1e 0x1cec23785210ade 0x1cc439a86650cfe 0x84443f456f8062)) (q (w 0x1d5c281872c8cb3 0x29044e98a3d0ce2 0x19b41cb465b967e 0x196c2378579163e) (w 0x196e51e8b3f1482 0x1c4432cc1610cb1 0x1b5c56b80890126 0x155424b882c8dab))) (q (q (w 0x269c3e883968e5b 0x1b542378521163e 0x28f401885670312 0x143c02346d58ade) (w 0x11e58f88bf13a6 0x15343bf8c030949 0x148c45f89d11172 0x28f458f80470a4a)) (q (w 0xa04150894c808f 0x156c24d82db05b2 0x333c3bf47438406 0x1d0c29287928eb7) (w 0x139c023846d08e2 0x19c435e86eb0cb6 0x11e51e82650842 0xe5a32dca3f0d21)))) (q (q (q (w 0x148458f8743934e 0x1b543ee804708de 0xc42b38189147a 0x196438540478ade) (w 0x1b4456b80930112 0x156a36ac5670312 0x28923f8c5a3059e 0x156c44482b10a1e)) (q (w 0x80c237847d0b46 0x21fe08e84a49063 0x12cc287854d0b92 0x270441885290a4e) (w 0x11bc58f86850cd6 0x1b5437381410ea6 0x11e2b78031008e 0x1c1a36ac5790e81))) (q (q (w 0x14844e185a300ee 0xb6203bc73f0e8a 0x143c51288318562 0x28cc2ad85570936) (w 0x274c34086a90cce 0x11cc23a873f0a42 0x2b2c39648c98e8a 0x113c14684a70d9a)) (q (w 0x1cfc29088c90242 0x258203bc74500ee 0x277c2d1472d99c6 0x1404108872d0542) (w 0x1eb445f855b0e0e 0x1dc63986e30406 0x14842b785670312 0x11c39f80310e8a))))) (q (q (q (q (w 0x1de3f884a4808f 0x11cc3af8cd11465 0x156c0fe807708ea 0x178c286850f0adf) (w 0x47c250472d876e 0x11bc58f8396823f 0x1bd437986ff13ee 0x1a5433b865d0df2)) (q (w 0x16c2018c031008e 0x12f2023c4870586 0x28cc2ad43978612 0x2326108824a8fe3) (w 0x32f2060c6010181 0x1af434586711466 0x1fc61db87f091ef 0x247e15581fd05b1))) (q (q (w 0x3ee2cb828101f5 0x165a4a8c28b1449 0xb64140849d0ab2 0x219a2acc44305a6) (w 0x31c3b489011876 0x83414a894b04fa 0x159c0c48031035a 0x16dc4c74867895a)) (q (w 0x2706018886712af 0x11bc4efcc430b45 0x2404095894b0542 0x270410680a1126a) (w 0xc42b38189052a 0x1e2c0a5890093ef 0x2cfc44449ff88b6 0x140451fc7530dd6)))) (q (q (q (w 0x2b444ff80a113ee 0x624018820d052a 0x24024fbc9c10ace 0x16442c98935046a) (w 0x8d610682950b6e 0x27da538c07f10d5 0x159c0c48031046a 0x219c36a49c19382)) (q (w 0x8d236ac9c10e8a 0x62401886d512ae 0x85469c40318ace 0x1d8439c41898062) (w 0x1b5620a8cb4846b 0x10e20f4c1e90321 0x1d861e1840707ee 0x53a433c1d1029d))) (q (q (w 0x29442204957839e 0x277c2bc8cb29383 0x1bb456b86c493ef 0x1cbc5e58756952b) (w 0x140c3864ad38ea6 0x2c4623189f695d3 0x2e9e2cb83831039 0x1bb43868a430db5)) (q (w 0x1d5c59f8c4c9803 0x1b4a601c7530dd6 0x15e437d872b1866 0x306e3b08d010886) (w 0x1a8e10882bb0d45 0x30ee23f84830779 0x30ec5ed8c1b15a5 0x9642bb84dd0d46)))))) (q (q (q (q (q (w 0x306e01882110312 0x15dc2c5824504ed 0x84427187610ae2 0x4923b0c3c30812) (w 0xaf45d482770396 0x4d409c87610622 0xf0c459821112ce 0x1cac43986d28ec3)) (q (w 0x2ea6231857912cf 0x15e462184bf0e9d 0x232615d88c902a2 0xbea628c13504a5) (w 0x1ce4609833f06fe 0x2ea4464868f0ad6 0xc461d847f003e 0xaec62884051806))) (q (q (w 0x22cc60d87611876 0x150c01883c30422 0x12c35f42fb8312 0x294405284410876) (w 0x1be219fc3c30812 0x19ac35886d1156e 0x1d4c59f84bc8d7f 0x29420582fd13ee)) (q (w 0xbec19f84630906 0xbee0c480310786 0x10e41d484590771 0x15a42178930867f) (w 0x58409c81c904fa 0xef419f8351103a 0x1054010840f0146 0x1a8c1e188b30422)))) (q (q (q (w 0xff432c433f84b2 0xee461d833e8773 0x2f4219fc2590d46 0x307420780a5021e) (w 0x1fc4da84a68773 0x310c25e8cae87fb 0x10bc17e83b8885f 0x10541e18c3f0f16)) (q (w 0x222436f43b98062 0x1ba2217c5031796 0x310c217872b1592 0x150c19f8c43195e) (w 0xc417d841515a6 0x2c441dc433f8312 0xbec20a8ad3067e 0xc20c4c1890062))) (q (q (w 0xbee0c48bd71206 0x15da19fcac90db9 0x1cb438943b989c6 0x1484330867b0d3a) (w 0x10be6648c770afa 0x276c58f87d311ed 0x150e39785e30a1a 0xb4c1d88b1f1465)) (q (w 0x150c291828313b6 0x1a2c35e872f0dfe 0x27ac3a9873b0ce2 0x30c21d8c42f0e42) (w 0x325a217cc770afa 0x25ec1d84543835e 0x118c0188bd70786 0xec60c4817f05f6))))) (q (q (q (q (w 0x12d428082e3192d 0x27ac43245698966 0x1a8e21786598e42 0xc41d884150fd2) (w 0xbec0c4817f08c6 0x5fc231842e8763 0x1c02396c2fb0312 0x326a39cc6dd0f5a)) (q (w 0xf0c3968c3712f6 0xec417d81890062 0xd0c1bc82088313 0xfdc4e042fb868a) (w 0xd161e184070812 0xde61e18c1d0881 0x14ac36f87ad0e05 0x33dc13e43b18e52))) (q (q (w 0x1cb620a89488a57 0x19b434386b50f01 0x1ecc1d083788ec3 0x16c402382bf0d26) (w 0x12042db876f046a 0xc40c4848102fe 0x5fe3cd86d68063 0x1b5a1bcc579177d)) (q (w 0x1a4e3a287110f2a 0x5fe3a2817f0e21 0x21960d38cc30875 0x9dc063812b1201) (w 0x22ce14a820d119e 0x232626783a509a1 0x233e1d0839d0999 0x134626886570999)))) (q (q (q (w 0x22ba47bc8f50e55 0x25ca481c78b14be 0x144c2cb493184b2 0x1ea62b28b7d0f52) (w 0xd542cb8cb70879 0x1ea42b189610a22 0x15dc19c81908f53 0x25ce641871092c3)) (q (w 0x11c423684991611 0x19c434586bd0d26 0x23524dac44f1a12 0x26d43a286cd055e) (w 0x342438249b592e6 0x26d44e0c7310e76 0x1bd441686cc936b 0x26d44b98c351a12))) (q (q (w 0xe4140835f1382 0x323c063827718ea 0x15240248865034e 0x158c0b184cf0a2e) (w 0x24c426c87a9115e 0xc425589030062 0x280c2bc8a8e92e7 0x4c462c49b598ae)) (q (w 0x219a4e0c4d50676 0xcbc21b8ba71296 0x27042a48865034e 0x22bc2b1831905f2) (w 0xc43d489730776 0x5b40988ca490cb 0x252c0a7416d899e 0x69c1978277052e))))))))) (q (q (q (q (q (q (q (q (w 0x22bc2b1816d0a92 0xc43d4886509ae 0xc4255890312e6 0x1ea629b893a865f) (w 0x1bfc3ab8a430dd5 0x58c4a9828106f2 0x13644da48659192 0xcbc3d488b310ca)) (q (w 0x32cc11d432f8062 0xc4255832e8f53 0x21961e18882865f 0xc2197c031065e) (w 0x49c08a48678956 0x31c3b448b38152 0x13cc0d6859704fa 0x1c32481c2151522))) (q (q (w 0x1c423d4c5790f52 0xa840a887a90476 0x8543d08903057a 0x15223d4c031065e) (w 0x1ea4267497383ea 0x8543d0890312e6 0x5fa3d4c32f0062 0x9f4140829506f2)) (q (w 0xcec26a80c90262 0x1ea426c84d70632 0x1e844a0890312e6 0xa840188215057a) (w 0x5fe01884ab065e 0x13441c787b3099d 0xe3e0d0827c86f3 0x85422c878b103a)))) (q (q (q (w 0xe841ce88768f53 0x25ce3d4843c8f67 0x2f6c2bc8a5b0e55 0x146c47b49b5994e) (w 0x146c412872e8a37 0x145c1d482fd17b6 0x14540a7837b136a 0x165c2b5850103a2)) (q (w 0x9b4216813b0b26 0x135c3d9897304ea 0xb340b788c909b2 0x240c0bf804d0096) (w 0xcbc01882150aca 0xc143bd417f90ce 0x10cc0b789fa84db 0x2fc4026804b0ac6))) (q (q (w 0xcbe0bf80311132 0x7d426b83190991 0xef40d3827f06f2 0x146e47b8736885b) (w 0x15240b68a7d1381 0x10b40248113188e 0x8543d089410866 0x5fe0bf8031065e)) (q (w 0x1a3a197c3eb0e0d 0xc5420a842d803e 0xc4255817e8a93 0x219c29f876e90cf) (w 0x232a44cc3bd0062 0xc444c89038582 0x15040b6489990ce 0x12ac10a83bd17f6))))) (q (q (q (q (w 0x258612d896082db 0x2264242816d0061 0xc6463f49b590ce 0x26d426b89c1877a) (w 0xc444c8481090a 0x16dc023489990ce 0x24e2023c8671132 0x19ce0b482590ce6)) (q (w 0x32d229cc5391655 0x2c5c1f14899882e 0x11543f7859314d2 0x16ac48949398782) (w 0x96c14849b58592 0x97427185728523 0x8d611a893293f7 0x7a2499c4170fd1))) (q (q (w 0x94a0f4c3bd0cae 0xc7417d4a5b95e6 0x29a62db893894bf 0x22ca547c1690391) (w 0x14fc4ce48b38192 0x244e48985b4933b 0x22d2548c5b70ae9 0x121c4e04ac98782)) (q (w 0x2772579c48515a7 0x25c43634b0998be 0x2bc45f86f092e3 0x26b43744b118406) (w 0x2cfe25588ce9657 0x10e25d4c3c11105 0x2bc3784b3f967e 0x12c01b835a97a3)))) (q (q (q (w 0x347c2da435b984e 0x10ec1ad802697b7 0xd6e1e084391472 0x2fc621c8a39197d) (w 0x2bce5348af30782 0x2bca489c04b1225 0x115468f4af388aa 0x2f6a601cc491782)) (q (w 0x32845fb4bdb8902 0x28e45d48bdb098a 0x12041e084390876 0x2cfa5edc45515e6) (w 0xf043ce83bd08aa 0x5b259fc4811206 0x14fc22a843b0192 0x2f6c24083c1167e))) (q (q (w 0x83c1ad416d95e6 0x12040b684ab1282 0xef20b6c45515e6 0x12044818cff0f3a) (w 0x300a1adc5350952 0x2bcc240835b0782 0xf04457416d82da 0x25062428bfa86b7)) (q (w 0x32fa535ca6b0b25 0x2bce53484810782 0x874035841d07bd 0x12041e0894b17a6) (w 0x69c13b828105c6 0xd6c2b0879115e6 0xd6e22a8a691282 0x2dc23c8c2831785)))))) (q (q (q (q (q (w 0x16cc4c1494183a6 0x24d4523490d921a 0x24364868bc49307 0x11541ad848715e6) (w 0x69c5fd827686b7 0x28ca523c215077a 0xdb428e8af3823a 0x283c5ad855d094a)) (q (w 0x1d3c1db8503114a 0x33a433586850e52 0x69c4a58084967f 0x2aa466280e70582) (w 0x10e44ba80490876 0x2f6e02683c106b6 0x9c613887b10b2d 0x29a41e0835b17e1))) (q (q (w 0x2b6451c80268f63 0x4241de8a510742 0xfdc21d87b1081e 0x5b41e0835b0872) (w 0x17ac395416d97b6 0x11540b6435b8e82 0x252c6338bf282db 0x31c1388ad9057e)) (q (w 0xf0422a84390876 0x115420e8c7884e3 0xfdc20e864a87ef 0x5b4564848114d2) (w 0xf04624802687ef 0x11542898bd48c97 0x5b41fb84530f63 0x2f560428aa688a7)))) (q (q (q (w 0x10e432580c51472 0xfdc1e084550876 0x20d418085e087ef 0x12fc4e984bd03b6) (w 0x192e1db81bb158e 0x2b1e1e08ccd0875 0x1eda1fbc45307ed 0x2f6e29d845386ae)) (q (w 0xfda5f8c607105d 0x5b60b683c112f6 0xbd41bb8bf3087d 0x207452343f78782) (w 0x121c242816d07ee 0x1cfc57a870a87ef 0x6dc4174bf38da2 0x20be28c877d0aae))) (q (q (w 0x252a403c8070d89 0xfde16083f7034e 0x1bd43618af50dd9 0xa6417a861097ef) (w 0x2842cb881d052e 0x12141de83f702da 0xbd45ea43f7890e 0x7c1a04611806a)) (q (w 0x3b42d94c0389c2 0x24342d9caa717aa 0x133a60dc3f7090e 0x30c626d81670956) (w 0xd8e1b48363093d 0x2a9c5fc820b0c85 0x16a41fb848112f2 0x121c4868c1b0fde))))) (q (q (q (q (w 0x4e42b2436987ee 0x12141b483bc87ef 0x27c21b4c455090e 0x1eec4f8438b8716) (w 0x24d406542df85be 0x2074543464399be 0x31c5ea82e30c22 0xda41e0816d0876)) (q (w 0x1eee0ca84e88c23 0x2342308c4550c21 0x28c437e48d1841a 0x180c30a86fd8a32) (w 0x2fcc68884b3028a 0xd240d88b3302e6 0x14045b881d100d6 0x28ac55482710872))) (q (q (w 0x99422a82950142 0x5b41e0820d042e 0x29a41b4861111a2 0x69e0d38ac484e3) (w 0x2820cec2c10339 0x9c41718455116e 0x34b469042718c22 0x23461ce89108c23)) (q (w 0x32a2d9c4550b65 0x25d4613804b0066 0xf0422a843b0872 0x16ce2d9827106d2) (w 0x12ac2b2820b175d 0x2aa4035816d1456 0x9c30883c108aa 0xda41e084550876)))) (q (q (q (w 0x190a013c5b304e2 0x115421d8439188a 0x9c42d982f50782 0x9e0b6802706d2) (w 0x23745ac879117ed 0x1da466f427180d6 0x316c1aa8271183e 0xf0422a8aa91592)) (q (w 0x193a138c481004e 0x9c45634369858a 0x9c601383c112f6 0x16ce0258357102d) (w 0x9c2321c02d1609 0x22dc631427188aa 0x14f41de464f85c6 0x121c242864f0f23))) (q (q (w 0xcea327c02704e2 0x1d9c60583791436 0x11545e084a90a6a 0x5b417a80270782) (w 0xe43d880ca8677 0x32c0748a868197 0x5b417a82e3004e 0x193c22a843b04e2)) (q (w 0x5e436040cb8782 0x86c64081410db6 0x62c2088b131842 0x4cc500825f07be) (w 0xa040e581cf0aca 0x1da425688dd0b2e 0x324062800b0072 0xf0422a843b0196))))))) (q (q (q (q (q (q (w 0xcec17a82e3004e 0x29a40b682710c9e 0x4ce42b86c68197 0x32c01383c112f5) (w 0x32e32d8694804f 0x5ac0b6c21304a5 0x5ac0fb41cb858a 0xb0c2da4271858a)) (q (w 0x193e46884408677 0xde232dc8410319 0x1240268bc10952 0x210608785b48f63) (w 0x1cc439189370e69 0x12142408ad2921b 0x2e9c21a87ae92f3 0x1584523858905f2))) (q (q (w 0x16bc4c38027090e 0x1eba21ac4850582 0x1e9a219c5630866 0x22ba214c78b0852) (w 0xb042148433086a 0x13a41c584b0886b 0x18cc0cb85030717 0x142c58f88350c2a)) (q (w 0xd6c25e890d0fa2 0x32bc1af8ce917ea 0x9942108593103a 0x145c2d285410852) (w 0x118c01382c1086a 0x163a1adc1d70902 0x3152214c5931306 0x1204231835b12f2)))) (q (q (q (w 0x10ce21987a086b7 0x1b8221ac2c1042a 0x1cdc3798a431862 0x136c55e47a78a82) (w 0x21f42c086ba8f5f 0xbf41f58d1c92f3 0x25e426d816709a6 0x1d7c039826c82cf)) (q (w 0x20d43bf89db043a 0xfac1418143133e 0x1d0438e80d9142a 0x75c0b3866d0d0e) (w 0x269c2a087a7122e 0xd6c013848108c6 0x14643414167886a 0x1cd428188bf0206))) (q (q (w 0xe2a136c67f0e62 0x18cc4f381970a3a 0x190441a80970c2a 0xfac1f6883d142a) (w 0x142c0818265147a 0x21f42818b230a12 0x20d4314830c8717 0x23345ad8b1f075e)) (q (w 0xbac1c5873f16ba 0x40c28585091646 0x269c13684358a06 0x260e3368d328f4f) (w 0x269c2cc87a70e6e 0x25c3bd47a784ca 0x804519883513cf 0x12f458f830b07da))))) (q (q (q (q (w 0x1bd408b89d3072e 0x19dc32e86ab0df2 0x269c3d386f30df6 0x1df23d3c1d70d57) (w 0x1c6c307809902b6 0x28542c089c90c82 0x216e51e83ed10b6 0x1a0438b883d137d)) (q (w 0x290c2858b2310b6 0x9b4281887d0206 0x14c410e485b934e 0x1c7406c8a150506) (w 0x19b434387410e9e 0x245c4d3885b0e6e 0x14c60eb87a701b3 0x1ae407e844d0445))) (q (q (w 0x88e2f385df0082 0x127a35cc1870e29 0x216e4e4877f153a 0x9c23184210a61) (w 0x12040b3835b063e 0xb04106843282cf 0x1144100863c86b7 0x10ce4528a0f015e)) (q (w 0x312a001c0990005 0x22400187050416 0x1c1231ec67f0cca 0xfb4001863d058a) (w 0x2c2c21982f30c4e 0x1994281810306c6 0x269c21087310cfe 0xe01384630902)))) (q (q (q (w 0x234c09f80971449 0xbac3d786dd0ca2 0x20ec08185090e26 0x16040eb887d0a06) (w 0x28f43ee8541163e 0x4fe1f683eb05fa 0xbfc0578af30949 0x269c09f4433876e)) (q (w 0x59c1ad800308c6 0x59c1ad84811a3a 0xfac17e84c88007 0x118c0018741027f) (w 0x1dd2001c5410902 0x155c3cf835b8402 0x140c28c877d1112 0x2c7c28487c70612))) (q (q (w 0x1f4448683eb07da 0x13264d38b3f17d6 0x155c31382010c15 0x40c28c84271112) (w 0x1cdc39a850310fa 0x217c0638086884f 0x182e16080270fca 0x59a1a7c7c7069d)) (q (w 0xd3c380460b8c16 0xd0a1a7c5810e36 0xda4270841b003e 0xbac305834f0416) (w 0x21f4081813d05c6 0x1f740eb84c9134e 0xfb404483eb05fa 0x118c0b38217084e)))))) (q (q (q (q (q (w 0xd0e00180270902 0xbea305c09b1439 0x2e34270841b003e 0x1d3c305870d058a) (w 0xfac1f682fd0686 0x121426484270fba 0x269c0b3821703ae 0x9c23180030902)) (q (w 0xc341008ba082cf 0x140c17583af0aae 0x2c7c4668b5b13a6 0x1d045ae8bd91796) (w 0x59c39f86670e62 0xc0138463134e 0x2c2c1e740038902 0x17bc316807d061e))) (q (q (w 0x28f41f5875f0bca 0xfb404c809b0f2a 0x322c0de85c882cf 0x80c0bd844d1252) (w 0x2c7c44881230122 0x5443be86d10dce 0x82c162825306d2 0xd0e1f6808903ae)) (q (w 0xda612b820b1711 0x9c00180470d71 0x17be41d89148b93 0x118c0538c150e01) (w 0x1aec25940a78e2e 0x16043778503014e 0x160432a40a78bde 0x1724053836908c6)))) (q (q (q (w 0x12042428487008e 0x29e00180270062 0x1bec313cb9d0da5 0xda43f1463d8e3a) (w 0x118c05387410c7a 0xc02380310902 0x1bca001c5c9004e 0x1c5a053c715191a)) (q (w 0x265c371436987d6 0x299439845c98dea 0x194601384810c7b 0x5443828b9b0475) (w 0x12a429e8afd140a 0x195417e86508cab 0x9c0018b670e2a 0x14f4231813e8ca3))) (q (q (w 0xa14512413f8006 0x14042ae8655909e 0x1b8c2a182031362 0x1c9426d83350b92) (w 0x2bf426782fd11ea 0x12a4151823b02a2 0xcd624086810cce 0x17242a1cc5316a5)) (q (w 0xbf447a872509b6 0x1c1c0b88969099e 0x4fc38b8b1f066a 0x75c2318a7f033e) (w 0x12a4240853d16ce 0xcd4197413f8006 0x34c22d83eb06d2 0x7b457e8acf05fa))))) (q (q (q (q (w 0x118c09f82c503e2 0x120429e8b6703ae 0x4fe32880030952 0xcda0b8c81115f9) (w 0x2e6c11e80990136 0xcd635286650e0a 0x8744ed89fd0c35 0x1a9433286f30506)) (q (w 0x12040b58542866f 0xcdc31e4543858a 0x2d9c38a83350a86 0x118c0eb84810e62) (w 0x2bb4260463d804e 0x106c216465187e2 0xcdc3918b8d09c2 0x158418e86510606))) (q (q (w 0x1c5419a82c50c7a 0x121423187310e6a 0x1204013813f03ae 0x2b8219bc00316ce) (w 0x1c041f583ed0616 0x10b633d871b0e2e 0x2b044f285230979 0x2e6231ec2a313b6)) (q (w 0x12cc2588abf06c6 0x19440cf8b488ca3 0x18f437a898f097a 0x1a04151861f163e) (w 0xfac197873f0cce 0x139c5b389a7085a 0x118c24081d70006 0x2792197c4210b32)))) (q (q (q (w 0x4c5608a211586 0xebc1c885548d77 0x267c280843302ce 0x1be44c7819f038a) (w 0x8ec04c809b0d76 0x14f40eb870b0546 0x2c7c1f687dd0026 0x27f42fd416788c6)) (q (w 0xa0c413821d13b6 0x13fa1c8c3ed0dda 0xe444bd8b630862 0x59c1858309149e) (w 0x14f424384850fba 0x139c5b389a7085a 0x118c24081d70006 0x59e00984210b32))) (q (q (w 0x67c0e285010ca1 0x187c40d86f5131e 0x199c3838b1f0546 0x10b429e81670e7e) (w 0xc2738b67134e 0x1664231848103ae 0x88a0b3c32f0842 0x1bbc1f68b1f0616)) (q (w 0x19ec38d871706d2 0x75c2cc84210cc2 0x118c5b389a709ce 0x4fc19b81670a86) (w 0x16a0cfc0030902 0xa0c4ed821d00e6 0x1a0402dc6f5163e 0x269c1f5873f0cce)))))))) (q (q (q (q (q (q (w 0xfb404481ca8447 0x1cfc333805a865f 0x75c1118013065e 0x150c2318481134e) (w 0xcdc09f819f02ce 0xfb202dc003095a 0x2bf209fc3eb0c16 0x12040f8837914fa)) (q (w 0xc42548487090a 0x136429c4167804e 0x16dc53f419f8952 0x16c013803102ce) (w 0x2b0442d40038006 0x17ec04e82a50bee 0xfb41f580730616 0xa0c4ec8827043a))) (q (q (w 0xc1de405b963e 0x1cda001c485090e 0x59e280850313c2 0xfac17e8afd030d) (w 0x22242c085328447 0x8ec3e7864502ba 0x11c423685e50082 0x1c5438281670446)) (q (w 0x75c2cc86a50cfe 0x150448184b9004e 0xb140f681f10542 0x13520b3c0031196) (w 0x7c42a084ab0ed6 0x278a111c0031196 0x8ec0ae81ff1392 0x179430985d10036)))) (q (q (q (w 0x2a6c67080410ebe 0x6e00780990126 0x267c54c82850efd 0x1c0434c8cc70ebe) (w 0xfbc00787d10036 0x270417e831f1862 0x75c02484ab09aa 0x7c416282a10972)) (q (w 0x6e02683e70a82 0x267c3bf81bf11b1 0x1dfc14282d283ff 0x278a197cce11466) (w 0x9a219bc029089a 0x6ce14282d30366 0x2a6c67081ff0ebd 0x11b423887dd147a))) (q (q (w 0xcbe54d832e86d3 0x11c400d4391933e 0x240c0b3822308da 0x2a9200dc0031196) (w 0x12c20b3c3090616 0x109c2818a430d06 0x1cdc28c867f0d4a 0x6c5b382238e6a)) (q (w 0x321a218c1d7004e 0xf9c111853d04ce 0x10c438a800303ae 0x293a218c0270036) (w 0xc7c3d34481872e 0x12161f381d70992 0x11b42858a150f01 0x121e3a786f908e2))))) (q (q (q (q (w 0xb04264c0030b69 0x1d3c28484868a67 0x6fc0a244878d62 0x30242a1c87d1426) (w 0x1bb22fdca410fba 0x1d7c30485fb1426 0x28f43ee8a410082 0x28f424387c708e2)) (q (w 0x11c40c145fb8fba 0x31b20c1c6b50df6 0x1f1c0c185fb0422 0x7bc4a58485090e) (w 0x28f429985170cae 0x12402684210fba 0xf9c00d802703ae 0x121621882c116ce))) (q (q (w 0x2892299ca0d0fe1 0x69a305c9b70a0e 0x1bba322c20d052a 0x11c43af85811426) (w 0x28f43ee81d70a62 0x146452089370f8e 0xd0c1a7465187ce 0x233418487dd07da)) (q (w 0x56a1a1c5191482 0x21f42818889105e 0x11c402086090c26 0x290432882170686) (w 0x28f40eb85190efa 0x12142108bef0f8e 0xd0e21880270036 0x1f740eb81830a61)))) (q (q (q (w 0xd3e1f387c7147a 0x99c162820b1605 0xfb409f80890e1a 0x1f740eb8049009a) (w 0xa8c1c8413f8d6a 0x31b2298c7dd0e1a 0x195c16286518416 0x11c43af853104ce)) (q (w 0x1c74446834f027e 0x2fbc3e383430d6a 0x12402680030842 0x10c42428a3d03ae) (w 0x4fe00d802707ce 0xcbe3ee832f0ebd 0xad638d82b50e15 0x2052048c0910d89))) (q (q (w 0x12c42ae82e30756 0x1d7c519877f0a1e 0x293c638899f0122 0x10b417e83090616) (w 0x2c1f683eb163e 0x99c2738a3d0fba 0x6c21880030a7a 0x16640eb802707ce)) (q (w 0xa8c1b440918842 0x16d4150832e8687 0x11b402085df133e 0xad451e809108e2) (w 0x14f4133859909ce 0x10c42428003027e 0x6e21081d70036 0x157425382a31771)))))) (q (q (q (q (w 0x15c52086990d3a 0x99c00d805900aa 0x1214001813f0a7a 0x1be4243838a8037) (w 0x28f43ee86b10e9e 0x20d40e08b4c8123 0x2b3209fc7dd1532 0x146425e82fd0092)) (q (w 0xd7c1ad82da8383 0x207409185c102e6 0xffc36582630502 0x2240e08237051e) (w 0x12f425f82fd00a2 0x250c28c865703de 0x1cd439b86f30786 0x13433286a50e62))) (q (q (w 0x2d9c00d81d70092 0xc32289030582 0x25451241c1804e 0x274c3208835075e) (w 0x21f4081850b16b6 0x285434286b10cd6 0x2563a781d70e16 0x94c0448ad70da1)) (q (w 0x145c32b80950422 0x13439f86f91286 0xb045b3801b0092 0x70400186451206) (w 0x10d424b878c812b 0x140c41d8b5b00ea 0x1bd45ae8075942a 0x108435486810e82)))) (q (q (q (w 0x6c4818b6703ae 0xd3e00186450382 0x12f417e80a500a1 0xb044a185170092) (w 0x22221a7c095069e 0x1b8c090811d0c16 0x1a043a08c6f1912 0x75c024804d0cce)) (q (w 0x45c10086fc86b7 0x183c30b8a131882 0x12fc520817302b6 0x1f4413782630692) (w 0x2241ad83c30872 0xa3c12982810b16 0x16c428b8657034e 0xd3c11b8ad90422))) (w 0x9c32281c1012a 0x6c0eb8049009a 0xc4818b6704ca 0x958582))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17114587355),(5,1049465171914481850),(12,145138219417609),(13,1148554259119595607),(14,145140367032329),(15,1376393),(16,1638537),(19,17114554581),(21,15089778950057228369924),(22,15906611389),(23,124258908332213),(24,136904634491092),(28,13691617436),(32,14942214005766452543494),(33,50583239368729),(34,104465954169001),(35,136903896236219),(39,1148540514956066990),(40,1148538315932745878),(45,17115717207660793806938369860877467652),(46,1319070),(47,188185324230183448801647394820),(48,9740205156482844770328),(51,51682885197843),(55,17181794485),(58,313095338209233607919496440074409666019334),(59,69826371108944),(62,10182836931263069331474),(63,15704342561),(64,14765490212),(72,4746653356196485508397205608374318),(74,1148554259119693999),(78,10256632915856673923090),(79,10256777031044749778965),(80,129757137559733),(83,954865387664900180),(87,7248355376),(91,970578542513086570893582401542),(92,1053959967662915639),(93,65300049485937138072700971695713861636),(96,14757800614821955338267),(101,12080971793),(106,954865387663998998),(108,4746653364357915760768517141119022),(120,995395035397914781),(125,1062970465654128672),(129,876612),(141,846777897163571371),(143,51683220758553),(146,11879678120),(147,1319068),(153,102258608390192),(159,1747443389764706320),(162,1315079681447624741),(173,1324087980348211239),(174,1324114368627277863),(175,819754094402641974),(179,255044061059602535053017612292),(182,104465886920854),(184,9408897950511184461879),(187,1071986469458690215),(188,47832715681817),(190,10134184023),(191,9372067510011179991227),(193,38883569972909450109945450417774182404),(195,128657088217147),(196,1144051209986597076),(206,9408686257138100986029),(207,1121525515335098537),(215,129758010237125),(217,34088820252698),(218,837761897050505274),(221,7382630445),(223,6375710757),(226,71939794188743398815129781),(228,8560118008201522495624),(229,140200014897302),(234,25692219587738157990412294),(236,130857656099035),(239,33538124881958),(240,6912704559),(244,72241877939066984071413896),(245,855786745685713044),(255,14499568730631431127044),(259,11879694508),(260,14027440332),(273,8634112170964437073966),(280,1121511768218574996),(282,1153058409576882389),(287,113812272791734),(291,8043757814362546061384),(296,1148554807667499177),(307,1148548761762848943),(310,569517103424525727710467964944),(311,1053958873117704214),(312,9408911434920312037546),(324,32439150026777),(327,1148520721666203814),(328,1121499123700572329),(329,954862088324022309),(346,1035930181091246167),(348,122106156644342787438133278),(350,113262516986039),(367,3320792278522405650501),(370,1677901844),(377,11953868503918762827842),(381,8560262140983932141704),(387,124259244089522),(390,12027664488512367419458),(391,12027736546106405347394),(401,193141617416390632146481496068),(407,1724197957928398740039163722203142),(410,524941586582246367568211697710),(411,14124629673820485783700903579871133700),(413,1148548761762881695),(415,837761897050218554),(417,3505273233905600094254),(418,69521425968616984666505398),(421,1153061698178310169),(432,1486240109874995269),(433,6308864069),(434,58830784749615),(436,427889799060766766),(437,7382605893),(438,761933),(444,8560329705973794463902),(452,7248535631),(453,3793075543464347007393918110515216),(454,120411020501188),(455,846779546229645466),(456,973046563429947038053867503620),(457,7449796687),(459,60480052453443),(460,8560293671679284551816),(470,47834058006536),(472,76775423657693326337179720),(473,5167980614),(476,9187514495382330998952),(477,14027440328),(478,13825851550),(484,35808005645431233665030255817890664578431697600516),(496,972894631594852532),(500,71939646596776409353797790),(506,6107602964),(507,14094319787),(510,128656283091036),(511,1148521271623344298),(512,14967005335),(513,129758144315579),(531,8634112170964437073972),(532,1153050162232770740),(535,1035930181091450974),(537,17946484705023646660994497871546990596),(549,50033483948100),(553,1071985918628978875),(555,9408879922918737649830),(571,56630956449871),(572,50033617788953),(573,69824827482185),(574,69826371051551),(576,2231320098346791069407125759377412),(582,139652943790294),(584,15503868085),(611,1017916331734122660),(612,140203706245310),(616,8560329705973794521246),(632,1315110468310106152),(633,129207449116883),(644,7181344845),(645,7181082669),(653,1053958874459881542),(661,846779546229661850),(663,69825901346863),(665,2231329999146837660256439613046788),(668,8671014676765800259753),(673,973109126411171884470838099972),(674,112161730027669),(676,75264192600710593008705704),(684,60479381159984),(692,8670960626971994136612),(695,2576138392165030415662204221177860),(706,1801509127295025210),(710,1058449279075893402),(729,8670969634171383308474),(733,14462675234789779685392),(734,12617359453),(735,1769950938648330244),(736,29139004497942),(737,1787965337157812228),(738,959382179283705925),(739,1805979735667294212),(740,963869287578779707),(741,14794631044877875544068),(742,15089787958356128956422),(744,3252489),(745,1153051812507123899),(746,7248388169),(747,8781708644858772160691),(748,14610163604140780027908),(749,14794640053176776130566),(750,14942204997467551956996),(751,1819523525804507194),(752,14351918195407746891782),(753,7382859849),(754,14610172612439680614406),(755,1751969531393949754),(756,1769983929903431738),(757,60480052453449),(759,109963645902933),(760,3252501),(761,3350805),(762,3186967),(764,3252503),(765,38884584281582209187160576366010343470),(766,3219739),(767,954863188641022006),(770,3219749),(771,3252517),(774,3186983),(776,9408893446363412684955),(778,3186987),(779,3219755),(781,255041944849009795357267329028),(782,215506963595273),(783,56628808704041),(785,3219781),(786,3020202016),(787,1053900592625705013),(788,3187015),(790,3252551),(791,3318087),(793,3187019),(794,3219787),(795,3318091),(796,9194119190),(797,3219805),(798,140210459638796627482998127514591128764420),(799,1071985918763294931),(800,210470662604424519479910858758),(801,8744752085973725454484),(803,2555858464789129534723152861593606),(804,1121523315104096440),(805,272377941175998495323708243972),(806,74962182506741867878875302),(807,8634076146023964139674),(808,7896062248094350491806),(809,981884780365406231),(810,1643026224414263318095226185236484),(812,1144016572148777086),(813,70124191552760944001925223),(823,491537),(825,75264192600716638376313001),(836,6308986911),(839,8560262144282467025032),(841,1144031965311123550),(843,1153061708111470767),(845,1153061708111732943),(847,1148548761763037367),(849,9371981919625544106078),(851,1712331),(853,347126898843718052778591208760971042029614),(855,981897980142665818),(857,1035937872303792198),(859,32644133346332634920386566),(860,128657089052756),(863,8486312977920118292520),(874,1153058408234557609),(903,7382859823),(918,1121514518205628585),(924,6863008542918494183482),(929,2576138397605713162324236069552132),(936,140754601893951),(941,118780356338376633556795396),(942,1044962122311188649),(943,14462598659850004201478),(944,579387977797812130688010534940),(945,2089281327771555914135819929124868),(946,9187519002281500098761),(947,9408897944465281007823),(948,15906726044),(949,13355434071),(950,140204444598462),(951,140204444598494),(952,1351788),(953,1941669),(955,118478825963314075041660934),(956,188186834870841032338734891012),(957,1751936540138848260),(958,7181492262),(959,14499483139698522718212),(960,1582216129875072045039775274549252),(961,14295916630),(962,140204444467390),(963,8781708649255677542556),(964,130307900022971),(965,14832853164),(966,50583239565331),(967,129208120131762),(968,1148549312391266462),(969,2555846080552147868674356565639174),(970,51682885427225),(971,56629010030633),(972,6174711881),(973,47832917008409),(974,1148548761293119647),(976,15503868082),(977,1613860),(978,60480320782378),(980,121510733242522),(981,17181548747),(982,60480052191273),(984,9408897951063156179119),(985,127007486206135),(986,136904701427881),(987,130857655943355),(988,1148549312122773662),(989,770176016668516426),(990,1121518367436087446),(991,5704851492),(992,1121496924677259414),(993,968391031363518614),(994,8523413693780588830886),(995,6912925775),(996,200565026485530252135976976388),(997,1153058407294869673),(998,1474565),(999,3252519),(1000,5),(1001,60480052387913),(1002,14228349077),(1003,1121523865061073065),(1004,824258248953872534),(1005,986406529182982294),(1006,696325),(1007,1153058408234655928),(1008,1058466323385409690),(1010,104466155479194),(1011,40134926172185),(1012,1121515067961417897),(1013,598021),(1014,1153058408301519029),(1015,140752186941621),(1016,2231258198020096198393180876488708),(1017,8781695141208057897161),(1018,1153061707843354831),(1019,1153061707843297487),(1020,1148521271623344282),(1021,8781695141208057634985),(1022,59929088270356),(1023,8523669574),(1024,8523472958),(1025,1121523865061089461),(1026,8523702345),(1027,100059182170120),(1028,71939794188723605458084010),(1029,6308831264),(1030,61029204082720),(1031,1736709),(1032,11207688247),(1033,50583642497056),(1034,614088385079247605873489002692),(1035,8191340772507713487006),(1036,9372067505057135509588),(1037,7895670381594011983925),(1038,13691756731),(1039,127006345191574),(1040,999920078253891738),(1041,14228742341),(1042,7248453705),(1044,56631157776457),(1045,2190693378812128837810127930261510),(1046,50583239565337),(1047,88255569810529639685586981),(1048,69822209974304),(1049,9408681751339450286230),(1050,14315015698961427202052),(1051,7315496992),(1052,8781690634857973596329),(1053,7181344841),(1054,25692219556204164505796614),(1055,3959857188),(1056,1148548761762652311),(1057,16040386663),(1058,47833453879321),(1059,1677901832),(1060,32439284441120),(1061,34088820318233),(1062,1638407),(1063,3691380767),(1064,5838921759),(1065,91815059841049),(1066,128654940790836),(1067,4026925081),(1068,3557007380),(1070,828761849185206333),(1071,102816485245076),(1072,999917329072120009),(1073,7248453709),(1074,127008291610811),(1075,1144051209248342203),(1076,3959873558),(1077,1053934678895460384),(1078,1148520721598955670),(1079,56629546901545),(1080,990912328639176863),(1081,6308831257),(1082,127558852591799),(1083,130857387475127),(1084,1153058409375244457),(1085,15839494205),(1086,876580),(1087,6308888607),(1088,16040648807),(1089,15503868091),(1090,50033618231376),(1091,50583642497097),(1092,7382859817),(1093,139650057068596),(1094,56630687998025),(1095,10134208599),(1096,6308986905),(1097,3557105684),(1098,9999974485),(1099,2751774728),(1100,1153058408100339881),(1101,128656282968136),(1102,126456320319590),(1103,140203706269759),(1104,1071986469458731210),(1105,4026966057),(1106,6308986953),(1107,8080628783416612413621),(1108,46732801245209),(1109,1121523864994128056),(1110,954864288220463271),(1111,15168323771),(1112,129208120131771),(1113,549711574027394993295967117468),(1114,15772303547),(1115,1941572),(1116,434221),(1117,102258742624314),(1118,139653681676340),(1119,7248191529),(1120,972894631593680937),(1121,140754602672239),(1122,1153061699587637296),(1123,17181409389),(1124,1044962122311262374),(1125,1148544913472209071),(1126,7181492294),(1127,1044962122311262411),(1128,70730351788228314501013658),(1129,7248412713),(1130,4161241113),(1131,1613932),(1132,368676),(1133,1040453574143418569),(1134,15772303543),(1135,12818186272),(1136,128657222451259),(1137,6174670873),(1138,1351748),(1139,6174613529),(1140,2089303614319446441790812438183940),(1141,17181802557),(1142,999917878962200774),(1143,56630687899716),(1144,1071984270166999209),(1145,574473699433001613256558190728),(1146,5704851526),(1147,1053952271081709638),(1148,15168323767),(1149,15503868087),(1150,1153061708111864030),(1151,61028331667488),(1152,7822266263500544573596),(1153,1148544913472184495),(1154,1071986469458690227),(1155,1153061706769293471),(1156,1121517267924459668),(1157,1148544913539522743),(1159,119860996030548),(1160,8634076146023964197018),(1161,77077802704576068928028831),(1163,128655344173108),(1164,128657491050555),(1165,119858982117430),(1166,3959873574),(1167,3691372576),(1168,954864288220463268),(1169,1144036913717919918),(1170,112712626946228),(1171,51682885640271),(1172,5839118368),(1173,14832804012),(1174,8043627195683929669788),(1175,1121514519010992287),(1176,9187518984687434784937),(1177,1121513418693976233),(1178,15906717853),(1179,58830785011785),(1180,140754200256725),(1181,130857655845051),(1182,8523538454),(1183,119860995547220),(1184,130307833028797),(1185,1148548761561784510),(1186,128657088274516),(1187,128657491918932),(1188,1121515067961442473),(1189,104466155479210),(1190,129205368488123),(1191,6863004044820049281179),(1192,200564724438542781519197421572),(1193,104466222637223),(1194,128657088421972),(1195,103915929796773),(1196,8670825501939333480623),(1197,3691388975),(1198,2324537472709533310996),(1199,7449534511),(1200,616564264678144458866598158502),(1201,140753260478620),(1202,128657088569428),(1203,128656283091038),(1204,1071985919434211494),(1205,1062978720179642575),(1206,9408902456311715422415),(1207,8781690634858913194150),(1208,102266795712536),(1209,999919527357014170),(1210,128656686538949),(1211,115461338890421),(1212,102265856548917),(1213,15772303541),(1214,139652943757487),(1215,1144045712428490966),(1216,119860459299015),(1217,579394023459990943797818597392),(1218,92366225145880),(1219,14966989000),(1220,140753260740789),(1221,1076484567702298788),(1222,7859263338287885222045),(1223,140753260732597),(1224,7315234848),(1225,139652608213087),(1226,14631256191),(1227,3959857193),(1228,65893504672012993299824796),(1229,981902378591313972),(1230,9408879931165477650614),(1231,696397),(1232,17181671533),(1233,139652607492155),(1234,17047437371),(1235,770065),(1236,1153058409308422345),(1237,4899520520),(1238,7248355369),(1239,8560329705974331408550),(1240,4161241129),(1241,995415378645057725),(1242,42373990440961601020782400536692834478),(1243,7382630441),(1244,4026867737),(1245,2679109),(1246,51683154042953),(1247,3959857172),(1249,69826371108919),(1250,1153058409375523029),(1251,6107603017),(1252,14499559723433250127876),(1253,15906439365),(1254,1121526613907513541),(1255,128657827389637),(1256,46734411997225),(1257,901197),(1258,360328106927792153),(1259,46733204037661),(1260,4027015199),(1261,3959857183),(1262,8191340772507713486999),(1263,1053968765165486142),(1266,14124629614399364414520497145393496068),(1267,117571245988246132082393092),(1268,2751758353),(1269,1144016572148334655),(1270,846777347407511660),(1271,4161085465),(1272,1486237360290619461),(1273,12080021537),(1274,1144042960293060660),(1275,1053968768856744030),(1276,139650057699387),(1277,77380439969822852211179688),(1278,51682885148691),(1279,8154447285458866446514),(1280,12080865429),(1281,1053958873118212202),(1283,6308864032),(1284,990912328639266975),(1285,8117553796212875231381),(1288,69822948220953),(1289,1769961386357686276),(1290,5704687645),(1291,14647093112288856678418),(1292,75263823616291722141278388),(1293,128106796474565),(1295,8560262139884420497544),(1297,9482693929058885583050),(1298,24482445145825900224364548),(1299,139652272644191),(1300,120411020501140),(1301,990910129817329860),(1302,6308470805),(1303,60479515377712),(1304,7248601135),(1305,193141617527008043445176549380),(1306,9777116656828877504516),(1307,9408839380075791401135),(1308,13624737989),(1309,4161142809),(1310,712711),(1311,9371999958212369432684),(1312,901137),(1313,7181082665),(1314,117661368910023),(1315,1148531167295135902),(1316,69521462848593783112138902),(1317,32988905807891),(1318,3691372566),(1319,2089303614319446428280013556072452),(1320,12215083159),(1321,1148544913002586302),(1322,9445854479708478570680),(1323,139650191056955),(1324,67103352950425747769753749),(1325,7896062248094149165211),(1326,14351918200355012345862),(1327,70126184012817579608973448),(1328,463918595274367001),(1329,46733808017433),(1330,14965989446),(1331,50033483751449),(1333,1153042465181704379),(1334,139653681234011),(1335,13691756725),(1336,128654135607356),(1337,9408825884121323061434),(1338,860289795624386715),(1339,5704810525),(1340,210470662272342588258800156676),(1341,1148549312391143607),(1343,1153061708111863998),(1344,69825901027369),(1345,32989308706857),(1346,2751774756),(1347,14765490244),(1348,50582903824409),(1349,8523276326),(1350,1062978720179380399),(1351,70126220762173494374244488),(1352,140204444418232),(1353,7248207919),(1354,819754093932625942),(1355,60479314198591),(1356,5704753181),(1357,5704761373),(1358,5704917069),(1359,4161142813),(1360,140203706007647),(1361,1121526613773295805),(1364,120410819035284),(1365,810740299286282292),(1366,50033617985561),(1367,1121523315305283753),(1368,1144045709810909342),(1369,342297763620593673),(1370,8670825501388973662362),(1371,25692330236670256298983428),(1372,4161241117),(1373,4161183773),(1374,8781695141206178521257),(1375,4161118245),(1376,4161183789),(1379,8191345281055881461940),(1380,129207314849979),(1381,59928820023328),(1382,8191322758108935536798),(1383,1071985919098437788),(1384,136901815607465),(1386,8486466144293484150846),(1387,46732801155094),(1388,1148548761762881719),(1389,12819243180),(1390,1148547112294277310),(1391,6107619350),(1393,24482555826290342481674244),(1394,17180631108),(1395,9408807852129016660127),(1396,128655075156022),(1397,3020234790),(1399,6107619398),(1400,56630956449865),(1402,47832447000596),(1403,75264155603631956639121576),(1404,69824827285529),(1405,5839118358),(1406,1148547113099509926),(1407,8154442768665032409258),(1408,12685025454),(1411,1153021022355955860),(1412,70730351788228314702233751),(1413,51682885541955),(1414,119859452297371),(1415,918837140670292132),(1416,109963243257897),(1418,136901614280841),(1419,12685050005),(1420,14362861719),(1421,963871487609421990),(1422,32643948950947293175087113),(1423,6308929565),(1424,8043739782374401204373),(1425,884741),(1426,14966767767),(1427,1040449725718405302),(1428,927841590474686518),(1429,1053934679030054985),(1430,981896880899457179),(1431,9408879925118163730598),(1432,1121517267924459716),(1433,74960337611633373553688740),(1434,1121523315305259177),(1435,128657222492246),(1436,1153061707843092655),(1437,116010624852116),(1438,1153058407294886057),(1440,8781695141208056643639),(1441,1071986469458690235),(1442,14315164335341316472836),(1443,418881499220639797),(1444,120953729032254),(1445,129205368479925),(1447,46734143463449),(1448,1121500773102297254),(1449,124258908299445),(1450,68310950437828386891301030),(1451,8117540287063394943124),(1453,7382851664),(1454,1035945569489346646),(1455,7382851657),(1456,129207314866357),(1457,129206442090654),(1458,614082944839254345500363096232),(1460,128657222639702),(1461,1053946229137195179),(1462,1144030867007455301),(1463,140753327792309),(1465,1143983580289400885),(1466,14631256171),(1467,1121513418693992617),(1468,1121518367436087494),(1469,130857387573446),(1470,8670969634171383144620),(1471,382823562458898454),(1472,100616790859931),(1473,1040432131384615062),(1474,1044933531653185672),(1475,140203773452446),(1477,8781690628810659405990),(1478,855784546662473897),(1479,1148547112495603902),(1480,200564724659903718100427653124),(1481,140203236450487),(1482,1040435979809628329),(1483,1148544913002389663),(1484,188182603630526434778317717508),(1486,46733204037657),(1487,16040845503),(1489,9408879931166014554295),(1490,9999712309),(1491,8707854109071696756923),(1492,127008291594427),(1493,1148531167496429742),(1494,140201558532279),(1496,963880278802743337),(1497,130857387475110),(1498,140202699579566),(1499,9408879927317589729454),(1501,127008291610805),(1502,9408897951063156121801),(1503,1053941280126353468),(1504,1148547113099706558),(1505,8117526774614707372085),(1506,8634067138824910708890),(1507,1144019320927740062),(1508,842270998262964375),(1509,7181492297),(1510,102816350953621),(1511,60480052404303),(1512,900818888768782384),(1513,128654940602420),(1515,17047568570),(1516,128657222451268),(1517,1148547112294277307),(1518,1148531167496462510),(1519,139654621659356),(1520,9371981935019914412126),(1521,9408830389920309264538),(1522,1153061708111864023),(1523,128658296324164),(1524,990912328102305951),(1526,1035930180957028414),(1527,128658297012326),(1528,119989687873757699518029861),(1533,140201558532283),(1534,102265185853589),(1535,1053944579467051135),(1536,1053942380443795510),(1537,74961887255240151926341800),(1538,59380809392169),(1539,12961514575554903502204478479143059460),(1540,58830784749609),(1542,8486403096098664415304),(1543,128655343255610),(1544,837768498012176421),(1545,15906513102),(1547,22972099564081151553437700),(1548,900822192136118344),(1550,8191322758108935536795),(1553,116561655005265),(1554,1053958873117319190),(1556,14832853189),(1557,7785453845094555959446),(1558,963872578731434007),(1559,824258248953856148),(1561,414377899861647385),(1562,1144030865665278044),(1564,7748461272806861381768),(1566,139654017630367),(1568,128654940938292),(1569,128658296529007),(1571,129205368479898),(1574,7382851625),(1575,6936804533563976687785),(1576,1022421581300121750),(1577,8228211743205946220710),(1581,8117553796212875280533),(1582,32644391713339657538371590),(1584,129758144315565),(1585,1071986469458526366),(1586,837769594772381754),(1588,8781505959783715651753),(1589,9408879933363896836265),(1592,8486403093893734916150),(1593,1053959972629839958),(1596,8117553799512148492474),(1597,954863188640956475),(1598,92364681470005),(1600,8486466146493447602262),(1602,15703957528),(1603,963886880704331835),(1609,1053959967663177783),(1610,1035945574254035038),(1611,71335294317890093301924021),(1612,66499000698575874499756190),(1614,846777347407683748),(1615,990912328102043799),(1617,954862082686697531),(1620,8191345281055814467733),(1621,8670956116224333275310),(1622,1035927976698961979),(1624,69825901289545),(1628,9371999958215457046634),(1631,74961518347386873374638276),(1636,116560715833428),(1637,7896107285735126392890),(1644,843783),(1645,71032472495102539003814066),(1646,77682265618885333271175327),(1647,129757137698997),(1648,507921),(1650,9740241199025571037208),(1653,753681),(1654,34088820318256),(1655,98530627521421809893826589),(1656,128656283263048),(1658,67103500542403732950991004),(1660,103366643761306),(1661,1035926877187514427),(1662,8670987630975558926500),(1666,129207381754012),(1667,139654621528252),(1671,15704514584),(1672,1053959972763549716),(1674,8486466160788306247764),(1678,117660227297366),(1681,77077655112609079869554862),(1684,8781708649257691111597),(1686,131407344877727),(1688,1053934679164272720),(1690,3772973882778427868728297452077060),(1694,14124629614400271108885208117274525700),(1695,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2107574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c08bc8e10e2d 0x20ec38941a7812a 0x1ae42f7851a8383 0x2c2402882fd062a) (w 0x2540268003004e 0x2b321a7c1a70786 0x12438d88cd05fa 0xd3c00185810786)) (q (w 0x6321adc095034e 0xb6437d81f90292 0xce4369807f1096 0x22402884090636) (w 0x1ba411d823d02a2 0x1d3c38682a30f2e 0xf0c026835b0e3a 0x69c001834f0016))) (q (q (w 0x160406a435b812a 0x107c1a0801f171a 0xbf402884070112 0x2c013889d097a) (w 0x25d43538517069e 0xd6c1628267102e 0xc04a81a70786 0x300a1a0c04d0092)) (q (w 0x224137841f171a 0x12f417e8051080e 0x145c16283c3004e 0xd3c1a0874f04ce) (w 0xd6c40b89750d4e 0xc04a81a70786 0x234a0d3c04d0092 0x1b8c54182030caa)))) (q (q (q (w 0x1c5c383831909b6 0x75c02686670d02 0x1c5447a87128683 0xca458e8848869f) (w 0x308c37980af0766 0xd6e35287050e46 0x1772216c8f50de1 0xe2430c849f089a)) (q (w 0x9a44f28a250332 0x2134216828313b6 0xd3c1ad8ce10366 0x25ec21d80b50f9a) (w 0x14041a083c3062a 0x13e417e80d308b6 0x7c40f684d5159e 0x232c25487b10542))) (q (q (w 0x25400d81d7004e 0x69c29e826709ce 0x2fc42ec41998006 0x12cc1788abf1036) (w 0x2b3c28080d30962 0x1342568b6318c6 0xa8c35486670092 0xd6e2778a228683)) (q (w 0x10c641186a71029 0x1cfc15183410475 0x6c39887170e0e 0x69c013853d04ce) (w 0x6e0018199012a 0x4f40a6878b0ad1 0xce40c8818d04be 0x144204831b0666))))) (q (q (q (q (w 0x1e5c370823d0112 0x9c00587350e0a 0x97c0c541918786 0x12cc4bd813d1822) (w 0x1240268c630a02 0x250c0f881e70786 0x99c0cc800b0036 0xc04a81a70a7a)) (q (w 0xce40c686d884bf 0x102417e831b0c7a 0x8f4008808900a2 0x75c026861f0476) (w 0x1ada008cce10786 0x4433c86ed0506 0x4b45f687cd19c2 0x1404069856512f6))) (q (q (w 0x1342568c63159e 0xf0c00582670092 0x7b40f381f10542 0x644001853d1286) (w 0x250c15081f103ce 0x14f413381990036 0xc0268095034e 0x15043b7401184be)) (q (w 0xc01380110062 0x1cdc6118b5a8023 0x25629f83bc8037 0x2442096cc411555) (w 0x4404a81918192 0x66600185b50a7e 0x23d43f882ff17b1 0x69e52087eb05de)))) (q (q (q (w 0x69e0d387a50e55 0x32413c82991165 0xc2da8011012a 0x28ca0ccc1990ac6) (w 0x2aec05782ed10a2 0x1bcc1c285030206 0xef439b87050e46 0x1994352867f0e62)) (q (w 0x7b613987a083cf 0x6640f687a90875 0x21f428d41ed8006 0x25cc13a813b027a) (w 0x58c26a82fd073a 0x7b42af8563077a 0x9c0cc82c30022 0x1b2a0f6c00309ca))) (q (q (w 0x4f442f806b15ea 0x1cc439b870510fa 0x6143ea822e84bf 0x99e10680c71202) (w 0x1c943818af50d91 0x217c0358d111076 0x99e133827d0256 0x9ce25581631191)) (q (w 0xcce1618275877a 0x140c41d8b110dbd 0xb0c0f383331406 0x9c00881990542) (w 0x2bac60341e783da 0x198c36f851f1536 0xbf447a851b133e 0x12ac46484cd02a2)))))) (q (q (q (q (q (w 0x9cc426838504ca 0x66416183bd0542 0x97c10b81ed0022 0x13920f6c02703ce) (w 0x97c14a820d04ce 0x313436f4267804e 0x133417e851b11ea 0x99c1de82730956)) (q (w 0x97c0cc82c30022 0x25401381ed03ce 0x79e0cc82c30022 0xa4c11d815108ad) (w 0x1cdc382887d04be 0x136c13a41ed877a 0x1e6c360425f8022 0xeac46986e30db6))) (q (q (w 0xd4440e827c84cf 0x99c1d44273886e 0x13540988b7b04e6 0x140c18982150956) (w 0x27444af876084cf 0x1bec54d88510516 0x1d045df870d0dd2 0xa845fd838504ce)) (q (w 0x9c00882a103da 0x66416181e704be 0x4f459942738006 0x9d614a820d10fa) (w 0x143c199cabf0965 0x26c44cf805f0673 0x19b435a86e91536 0xa840f6826504ea)))) (q (q (q (w 0x79c12f80270022 0x9cc10b81990586 0x17c0fd82d284e7 0x54c51241fb980e) (w 0x1ba4698823b0516 0x28f41338a15177e 0x1f745fd812d10a2 0x4415081ed18e6)) (q (w 0x79c12f8c01004e 0x9cc00181990586 0xeac1718b64825b 0x7ea133cb5b0206) (w 0x274c54d88890a1e 0x99c33686870dd2 0x29045fd83850626 0x4b410b82a104ca))) (q (q (w 0x9c00882a103da 0x66416181e704be 0xb0c008809504e6 0x285462040958332) (w 0x9bc42684e9034e 0x2adc366401b8036 0x1f4435487310dea 0x136c21882fd07de)) (q (w 0x5cc1a4801b063e 0xd7c147808904c6 0x654098881f12e6 0x1f943fc827f103a) (w 0x14fc1de80f50192 0x2b6415f82110a2e 0xc0138011012a 0x25628e8b5a8037))))) (q (q (q (q (w 0xbfc4cf81fd065d 0x1c7447b872b19da 0x213467085ef0e82 0x1bc41778bd2825b) (w 0x23c2096c6b9025a 0x66626d89130abe 0x245c63e89790e39 0xb2407a812d0332)) (q (w 0x4400185b50542 0x1c72096c0270d72 0x77451241998382 0x140c5ad850b0aae) (w 0x3c1f78680834f 0xa8c38640138026 0x69e00981a70e3a 0x140c5ad8ae30aad))) (q (q (w 0x1c320eec0130383 0x2b040ee81e78172 0x245c3e68a15034e 0x4b428b83bd01ea) (w 0xc4ce80110d72 0xe4c3af412d804e 0x2a6c0e0877f0a3e 0x140c591850919c2)) (q (w 0x34740d3c87d157e 0x16d415080f50026 0x44001899d077a 0x1794303814483bb) (w 0x22241d781b703fa 0x2d6c52080130aae 0x77428b850310fa 0xef407a812d042e)))) (q (q (q (w 0x4b60088003133a 0xcba0a2c5810e01 0x776151895f0726 0x1c7438682a30171) (w 0x9c00d86b9025a 0x1dec04c8afa8173 0xc3c1f5412d8bc2 0x2afc01584710c62)) (q (w 0x2a6c0d3883b05d6 0x1c74607887d133e 0x1c54330867b0e2e 0x954490402b99c2) (w 0x34f467641ed8416 0x7ee54d89db1582 0x160433686870df6 0x7b212fcce1070a))) (q (q (w 0x1b4a133c0270292 0x1604139c6e913de 0xac0c3825f04ce 0xe1429f85b50542) (w 0x2e400d80030972 0x2854377402b804e 0x155c1d78b951466 0x140c2848b5b036a)) (q (w 0x198433d869d0e3a 0x2a64435425f8e2a 0x22242878a250242 0x1bec5ca86e91a62) (w 0xa942c0866d0c4e 0xb1c2da851701ea 0x2e5413942678026 0x99c2c086270df6))))))) (q (q (q (q (q (q (w 0x16d428b825f030e 0xac1de80f5058e 0x2e400d80030022 0x3dc252401b804e) (w 0x88a015c47107da 0x2e639a870506ca 0x61e2a3833b0779 0xec238838b180d)) (q (w 0x21f428481a7157e 0xee6708a9b04ca 0x2460f285190121 0x155c0fe85fb0d55) (w 0xec04885031076 0x440018187070a 0x9c0098421101e 0x246013801b0172))) (q (q (w 0x155c2aa8a9d1465 0x150a05cca410fba 0xc0c341a78c0a 0x39c48042238022) (w 0x4f4150885f0fca 0xa54106887d0076 0x1d7a01dc7dd0842 0x5640b381a7834e)) (q (w 0x97e46688511812 0x109c11183850075 0x6c0098027042e 0x141c2ab403b8122) (w 0x108403a40918402 0x9c39886810d52 0x18bc304407596ba 0x20ec175882f061a)))) (q (q (q (w 0x23345ec850310fa 0x5640c3838500ea 0x1cc4383873f0efa 0x9c00880030076) (w 0x11b419a403b8036 0x1c1428c8481007e 0x1a9433f87350e2a 0x1f7412f403f8cca)) (q (w 0x146452087c70efa 0xfc009889d028a 0x6c013803b1a3a 0x1ad434387928077) (w 0xaac11d403f90a2 0x108401f807582b2 0xfe132874f0b32 0x2a6c0ee8001066d))) (q (q (w 0xa8c2408a4f12be 0x21443e3803f0e3a 0x1ad43a0870d0e9e 0xec39b866d0d0e) (w 0x1a201dc01b004e 0xfe03985cb0182 0x94c16a828112a5 0x4741f6808901fa)) (q (w 0x1a610882bf08e2 0x1a1433580910381 0x4c432840c1942a 0x1a406041459296) (w 0x9c39a874f0df2 0x3060018ad90a2e 0x1bcc13685031461 0xfc3bc4187804e))))) (q (q (q (q (w 0x290450a80b90a0a 0xfe66c8091072e 0x31044448a31034d 0xfb401f8cd91482) (w 0x224407818700d2 0x10843be815104a6 0x151c1c2821104ca 0x51406085171482)) (q (w 0xafc0018ad91a5a 0x9c00d803b0022 0x1cdc4c186fa807f 0x9942cc8421007e) (w 0x34b40a285171482 0xec15f800315b2 0x1b3201fc0270036 0x544129808915ae))) (q (q (w 0x1bd4398873f097e 0x145c6968145007e 0x9c56c82bf0422 0xfe01d801b0006) (w 0xcbc08e88ff0055 0x1a62a3869e8057 0x2e6013803f0d71 0x704518847101b1)) (q (w 0x285428c80910a06 0x108401387dd0026 0x6d2048c5810dde 0x21f4281813d03da) (w 0x14642c08091004e 0x16c0f081828123 0x1f7400986fb0506 0x210c328405b8d6a)))) (q (q (q (w 0x149401540c18b6a 0x4fa015c6b5070a 0x11c44ec83ed13ce 0xb6206cc99f0fba) (w 0x2a6c06c8a3300fe 0xe5c4cf86b50fba 0x267c06082a10056 0x1c7402d80130096)) (q (w 0x1a41c280b90122 0x8dc01f8bef0022 0x6e01d80030036 0x45a015ca9f0f91) (w 0x62a00dc03f0036 0x5240b08c9d1602 0x264526403b84aa 0x176441a85c3025a))) (q (q (w 0xcec22983bc807f 0x311a02dc0030022 0x2fec65540698192 0x6c008805b0a76) (w 0x180405f81b280b7 0x8f404c85c7007e 0x15641828a32807f 0xfc17583cb05c2)) (q (w 0x32b454d899f03ba 0x1f74358871b0e16 0xa8c1558792807f 0x12ec1a183ea8123) (w 0x24411d848102b2 0x1c5205cc7c70fba 0x110205fc027190e 0x2fa060cbe90c7e)))))) (q (q (q (q (q (w 0x173c03040bf80b6 0x28cc1b481ff02a6 0x136c23680930dba 0xc641f583ef11ea) (w 0x4c54d87dd05fa 0x3d40b8899f19c2 0x45e24d855a80c3 0xda44ad895f145d)) (q (w 0x54426a82fd07d6 0x2d042548061123a 0x18c1e640618952 0x17dc16c809d0932) (w 0x1b6c1c88a3313de 0xfac1f784db08da 0x197c33c82fd0632 0x4b654d899f0d32))) (q (q (w 0x58c0138b6509c9 0x9c41186a715fa 0x16c1648a750182 0x4b4001801b0022) (w 0xb24030870101ea 0x16c26482a10022 0x1b12096c0bf0036 0x2a6c51982d90246)) (q (w 0x1a6432f867901ea 0x133417e83eb08da 0xa84030899f025a 0x1324008805b0592) (w 0x18600d84a9017e 0x1c6c44684310e25 0x3d4210803e825b 0x4b405c80110592)))) (q (q (q (w 0x3d415084e719c2 0x4c00580c10692 0xc00882c914ea 0x1664013805b0036) (w 0x10c4381403f8842 0x9c01f870b111a 0x441648a750182 0x16c001800b0036)) (q (w 0x132405f8061063a 0x12f41858480807f 0x19fc38a87050e6a 0x14d428b86650d4a) (w 0x2444744061804e 0x1a7438d87c7072e 0x2e415a409190a2 0x24442882a319c2))) (q (q (w 0x4843bf40918fba 0x80c44482db0a1e 0x17843e7813f02b6 0x1f74009875f0bca) (w 0x2e64cf80f50d32 0x1de460b83c90799 0x1f741c88a9b0ab2 0x143c4cf83970f8e)) (q (w 0x28c40ed815519da 0x12fc07a80b9054a 0x1c2c3808b290f8e 0x166421080910d32) (w 0x184009851709ce 0xfc29a801100b6 0x2eac5e0403f8036 0x246001869e80c3))))) (q (q (q (q (w 0x106c36586390d1d 0xbf410982530112 0x12fc68a8151097a 0x2c1de8735058e) (w 0x18402d80910a2e 0x6c0018011007e 0x1da427e40b9804e 0x10f205fc0c51702)) (q (w 0x2fe05f844109e6 0x337a062ccfb0e35 0x3145a9812d8856 0x2fe05f835509d6) (w 0x2fa062cc610f15 0x4403083bd095a 0x441de40bf8006 0x1a3c12a801e827f))) (q (q (w 0x327a0a2cccb01aa 0x25ea0aac9dd09e6 0x4f441f86f1025a 0x13ac411813b067a) (w 0x554353835509ea 0x224256841b028a 0x12fc0a882530496 0x84c28b80270bd6)) (q (w 0x2c05f831d027e 0x18405c805b0122 0x6c0018011007e 0x71201fc03f175a) (w 0xac31f855d0a02 0x80c0a9897b050a 0x136c2e486e31506 0x54426a84cf0632)))) (q (q (q (w 0x14d425482a1123a 0x1c5c34086671782 0x12ec53b864a8123 0x9a205cc8f505de) (w 0x65427680b510f6 0x524279813b087a 0x282205fc97b0ac6 0x2fc2af835b018a)) (q (w 0x10c437a85b5131e 0xc7405c87251036 0xa8c48e8ad502a2 0x1cc434086a90cce) (w 0x1cfc005871701ea 0xef438380270122 0xc00d805b0022 0x169c4c740bf807e))) (q (q (w 0x206c21886f50182 0xc7448e80b90e4a 0x2c39f80bf14ea 0x1a0435486670122) (w 0x9c398801b0006 0x1c1c00883bd01ea 0x24602d803f0e2e 0x1bd45d882550dc5)) (q (w 0x1a9c4118ad7067a 0x2240aa841b0d9a 0xbf410982530496 0x2c25f84bd02a2) (w 0xb1c2da851700b6 0x244030873f077a 0x1cc400d80030022 0x9a201fc027007e)))))))) (q (q (q (q (q (q (q (w 0x328c048c42d0506 0x2d417e8313069e 0x4ac5f18877129e 0x25ac27f8587032a) (w 0x84c150804b0952 0xd5c2da823f0b5a 0xfc29d800300b6 0x328a05cc0270036)) (q (w 0x2f8a05fc7150542 0x13fc3c5812b129e 0xd5c29d804b1a52 0x31609582328183) (w 0x110427d858b17fa 0x3042af835b0ece 0x8fc2d682130096 0x30629d83570b6a))) (q (q (w 0x4b63ee869d1a69 0x1f7435881fb0df1 0x2b046708d3c828b 0x54e50a89db19da) (w 0x12c419782eb01b1 0x16ca06cc99f1462 0x364280896d0abe 0x14ec2da82a1070a)) (q (w 0x5143ee81530d2a 0x14ec2da82a10182 0x10840968003070a 0xc06084e70b32) (w 0x206c39f40138026 0x2fc00987170dea 0x14ec2da80270172 0x6c02d803f0182)))) (q (q (q (w 0x7541e540138006 0x145c3d2826e8037 0x2241a480270fca 0x9ec0ca88d10fb6) (w 0xf0c21d84410b16 0x250c1de80c90b62 0x2fec00180110026 0x16e5fd894c807f)) (q (w 0x2e61e18b7d052e 0x2fe38e8b5f0e25 0xc5405f85810a35 0x9c584805105fa) (w 0x151c28b803f0786 0x4400989430006 0x42c3278050807f 0xfc05fc3c3021e))) (q (q (w 0xc0098011077a 0x14d466e8be4807f 0xfc1e183bd1782 0x36600180110026) (w 0x1c6a096c4bd0e69 0x32b45f64145897a 0x5165b08145097a 0x250c28b80b905fa)) (q (w 0x36401f80030026 0x31ec4348a9482a7 0x1f6c0448b6101aa 0x4405c83bd02a6) (w 0xfc00180270026 0x4b425e86b282a7 0x28c02882fd004e 0x250c28b83bd02a6))))) (q (q (q (q (w 0x556008801301b2 0x5440b984c30d7d 0x2d84126825304c6 0x4b40aa831f0426) (w 0x54c051805105fa 0x36400883bd004e 0x4c4a18517007e 0xfc0ec8870825b)) (q (w 0x4c1e183bd025a 0x145c0a241538022 0x14417e82c702a6 0x2e409680d9021e) (w 0x4c00883bd007e 0x21944ce403f8006 0x2e60098003007e 0x14405c82491765))) (q (q (w 0x4c52983170a7e 0x107c1a240b9807e 0xc4456640d9804e 0x4c1e1800301b2) (w 0x36605c803f0096 0x1e2c2c581a107fd 0x2b642d883a10872 0xfc00983c3057e)) (q (w 0x352096c00301b2 0x107c601803b184a 0x208c02884070112 0x2c40b839d072a) (w 0x4405c80d9025a 0x4c001804b0786 0x2aca005c027007e 0x129c19483b302e6)))) (q (q (q (w 0x2446118723014e 0x6c427d8195069e 0xa8406082fd0622 0x2d4221878b0b0e) (w 0x1d9c56e8bdb14e6 0x14ec1ab869b0fc2 0xc1e180270016 0x1b1a005c03f0026)) (q (w 0x4e38b8701108a 0x32142c081790e81 0x1f2c44486da8077 0x2ba4362884b0dda) (w 0x164c4a08be8807f 0xec01f40518b1e 0xc6415085170026 0x1ee405f82c70fea))) (q (q (w 0x16c4018876f0a6a 0x11c17e80030b6e 0x4fa009c0270016 0xc400185b70fea) (w 0x26d201dc0270016 0x14d43fa80470022 0xb1c01380310ede 0x2c2db85b10076)) (q (w 0x97452a40118006 0xec16380130f6a 0xc400185b70b62 0x27fa01fc0270016) (w 0xfa048c78b0536 0x244614820915ee 0x158c3da805108b2 0x16dc3fa85b10022)))))) (q (q (q (q (q (w 0xc4001876f0a6a 0xec00980270016 0x16c429a803b017e 0xc400185b70ede) (w 0x2402001c0270016 0x136443c400b81e2 0x4e2a085ac8023 0x182013c2bf0b61)) (q (w 0x1ba201dcbc1058a 0x14f42eb403f917e 0x101c244848b077a 0x16942d3811480a3) (w 0x246001871880c3 0x175c27c837709fd 0xfaa053c1370ac2 0x16fc020846d060a))) (q (q (w 0x2e60ae860f0c26 0x2b205fc641079d 0x15b41ee40c180d6 0x1454095837f045a) (w 0x24e42cb8769038e 0x219c06384550782 0x8344a587e5052a 0xf8a06ac2a113d6)) (q (w 0xf0436b837f0182 0x219c14a84550b2e 0x20c0e880388183 0x366106822f161e) (w 0x36412d89ef0dd5 0x219c22a85970182 0x30636b8123052a 0x35406081790e41)))) (q (q (q (w 0x30638886d70126 0x28a455489cd0b2d 0xa0c5b9873b08aa 0x326206ac6ff0e42) (w 0x2aa420b8a391412 0xf0422a80d51452 0x1c841418b730e76 0x1c841418ba50dfe)) (q (w 0x299c39d40d58dfe 0x196208ac6ff0dae 0x4543a6412d90ce 0x4b209fc25b022b) (w 0x4b612c813f04b6 0x4fe0968aaf0061 0x5163a289931051 0x63a036c06d043d))) (q (q (w 0x11820a9c14902c2 0xc24a41558702 0x21f437d4159891e 0x60e088815882e3) (w 0x12a40c3c4d90ce5 0x69e26c85728317 0x2e62016c02d16dd 0x12cc2ab81b702ea)) (q (w 0x6ce16e830c82eb 0x1b5a08fc449023d 0x84c39089eb1096 0x6de2b2820f0dfe) (w 0x2d120e0c1690f89 0xefc1f041c58a1a 0x44418d8b7883ab 0x1ef20ecc0a50096))))) (q (q (q (q (w 0x9640ec81db9492 0x22644e2857509b2 0x76a0eec413077e 0x282a0edc413077e) (w 0xbda0f6ca2908aa 0xbda0fdc085006a 0x13740fd83df08ba 0xb2a0ffc3bf0826)) (q (w 0xdfc02680450142 0x87e50d831b08ba 0x124c022804d1245 0x1161bf81af0142) (w 0x1145378c4f0071 0x101c10589090106 0x13640ed80a3043e 0x7742db84dd0ad6))) (q (q (w 0x313a022c413077e 0x82c022892b0b16 0x13740ed81d903fe 0x11626c81dd0ad6) (w 0x15ac1df80211871 0x104c26e81d503ba 0x1160228b311256 0x7fe4ca89a30e41)) (q (w 0x1d2210fc215071d 0x76a111c5790af6 0x21a439041d983b2 0x284438041db8e22) (w 0x2f5a12fc6ed0d8a 0x162c2c38c61043e 0x104c1df808507be 0x260401c8a510b6e)))) (q (q (q (w 0x76417a8b2516f2 0x1594256893484cf 0x81c5c2845f0b2e 0x242458b80a50092) (w 0xcc4133803308be 0x7741df8b2516f2 0x1f5c2bb825903b2 0x2862133c0450826)) (q (w 0x1f5c1338455164a 0x104c022857704b2 0x336c29582cc84cf 0x273c3518215103a) (w 0x28a40f684831402 0xbd42db8413077e 0x6da134c46303b2 0x118c21783bf095a))) (q (q (w 0x85413c41b78f7a 0xbd40db826d903a 0x9a4249810d125e 0x1f0c18885b70f7a) (w 0x9b45eb41b783b2 0x124c497810d036e 0x1f0c3de831104d2 0x7742db82f504ce)) (q (w 0x1f5c2bb825903b2 0xefc1f080450826 0x6de20980450fae 0x1f5c59881fb1211) (w 0x15dc12c81b7164e 0xf820fdc0450826 0x117420983bf05ee 0x9640db8b2703f6))))))) (q (q (q (q (q (q (w 0x104c02285770fae 0x6de329873c808b 0x1c440fdc57d0e01 0x27ac52b8c6484cf) (w 0x9dc0858ab084d3 0x15f438c426f84fa 0x9d649f873a84e7 0x25f4491816f16a1)) (q (w 0xb1e2bd871084f7 0x119438880030e11 0xc35e42c988de 0x12ac33942e18d5a) (w 0x552182c4d90416 0x299c393431b926a 0xf1c3648c1910ce 0x134218ec72f0de2))) (q (q (w 0x2422197c4050222 0x254416d433186fa 0x2b3a19ac84f123e 0x109219bc033034a) (w 0x5040bd433b869a 0xd060ab833d8406 0x1caa103c1cd040d 0x160c36343438a06)) (q (w 0xd3622288a4868b 0x236c1a7c39905f5 0xd46209831509ae 0x252a1adc29515a1) (w 0x4ac04183659332 0x83414a822d045e 0x83414a836486d3 0x2e095800a86cb)))) (q (q (q (w 0x83457f81c71256 0xdf614a85910b26 0xc1c5c45510cd 0xa542c9837d071f) (w 0x2c0d0892a86fb 0x83414a838b15fe 0x28fa005c37d0b6e 0x297c3de846313ee)) (q (w 0x159417b804d0956 0x29441e0838d059a 0x95c2b5856d0192 0x252c13e8365003e) (w 0x144c0e3829101b2 0x83414a80370066 0x284280837d0b6e 0xdfc2a241a18016))) (q (q (w 0xf92148c3dd07be 0x133c4798b211396 0xa442af83bf0782 0xb345e3804d1826) (w 0x2c542b5856d04de 0x83413e810b04ae 0x1b4443987288523 0x2c841e089768723)) (q (w 0x9f40858291045e 0x16dc10682951296 0xdf40d0800b0142 0xa542b6811a8523) (w 0x1da208dc37d041a 0x20c5ab43958106 0xec21cbc7690a22 0x26bc5f08c430bc6))))) (q (q (q (q (w 0x157c1b4856b1006 0xe341ee835b1326 0xe5c28a837f1662 0xdf405085010b6e) (w 0xda42b58346872f 0xdec1c6835b003e 0x14521adc37d06fe 0x4c41cb835b035a)) (q (w 0x2c05082910236 0x1341ac411b8342 0xd449a82cd09fe 0x9bc1b2812f0216) (w 0xa54095894b04fa 0x14842d1412f841a 0x1f542c689348343 0x4bc11989010523))) (q (q (w 0x16dc106829504ae 0x46c023800b0142 0x15ec384412f86fa 0x8bc148808686b7) (w 0x2c050811b025e 0x1c22005c20d052a 0x95c117408795f2 0x4be02682cc8237)) (q (w 0x2cea02ec05d01e5 0x16c2148c92b07a6 0xda611f85af074e 0x10fa1bec9970dc9) (w 0x159451c8c5b179a 0xe5e1e08b311212 0x160c3a280030e79 0x21bc36c43998afa)))) (q (q (q (w 0x31ac5db43a98dda 0xdc427b43b1862a 0xf8c1df841c86e3 0x13ac26643c987ca) (w 0x106e43e874887c3 0x103c2048315083d 0x107e2228708883b 0xf82213c5830e29)) (q (w 0xf8625483771302 0xcbe205832f080d 0x1b3a215c1ad19f1 0x10b636a87271866) (w 0x1bda217c5790e91 0x110c2bd8993085a 0x1b5a216c0470016 0x1d3437f843194ce))) (q (q (w 0x11c005842d086b 0x1b3c2bf86d2885b 0x239c3784437905a 0x1b5421b843d8d86) (w 0x1b3c23286cc886f 0x14ec21b899b105a 0x16c40fa82c3077a 0x2c221842d0b5a)) (q (w 0x1b2a216c463008e 0x1cc436a872311ce 0x110c216873308ca 0x1e54398442d808e) (w 0x2cf436a86cb0e0a 0x10fe0238946886f 0x16bc220c53d1769 0x1cec34d8bfb0b62)))))) (q (q (q (q (q (w 0x114e02387330af6 0x1c8c39988870e61 0x10dc221843f08a6 0x13a21bc047085a) (w 0x1fdc5fd85b11672 0x10fe41686ce809f 0x24d42c844538dee 0x1e5441686f488af)) (q (w 0x1404475801a88db 0x1a342218c5d079a 0x2c7c00586c30cea 0x10b4005844308da) (w 0x2294364446d886e 0x1bdc1a686f088e3 0x1b541a6c471105a 0x11c005844308da))) (q (q (w 0x1de2236c437085a 0x1e341e582eb1172 0x1c9458f8885076a 0x19f433187270de2) (w 0x2c22188a50d42 0x11c60238437085a 0x57a242c82d0dd9 0x2c2218471167a)) (q (w 0xc720afc46d086e 0x110c1a6446d914a 0x10dc36a842d0016 0x1c220afc04702be) (w 0x20a439342c7858e 0x9dc08582cc869b 0x222c37b410b84fa 0x57c2db8274859b)))) (q (q (q (w 0x10c43a64275808e 0x57c13a85b70af6 0x2c2218453008e 0x16dc1668275008e) (w 0x57e023800b02be 0x5d645c850f02e9 0x2b6c0fa896109a5 0x2484087814d0596)) (q (w 0x82c5c18b9502d2 0x2c349810f89ba 0x219c06a41f58e5a 0x30d4222874d01ab) (w 0x10d213ac3c703ea 0x9d61e382750062 0xf1c166c0311349 0xf1c005872103ea))) (q (q (w 0x43c06041f584b6 0xf1c0fa89930312 0x96c39687450016 0x624499873a8313) (w 0x6244c982748313 0xf1c0c480d50e5a 0x1d3206ac3c7025a 0x9b2096c745155a)) (q (w 0xbd4500879b0542 0x76c096838d1452 0x1143a286d70126 0x1cec5bb8711082e) (w 0x1d32049c18901aa 0xc40a240d5888a 0x1a4c0608992825b 0x76e47386d68313))))) (q (q (q (q (w 0x1cbc04984d70a91 0x1d120edc3c703b6 0x9ec65441898312 0x95c453800b0462) (w 0x8c6049841883eb 0xef20fac1f50311 0x120c1fc81e9157a 0x2db419241e988fe)) (q (w 0x307417e872f078e 0x841db81e90876 0x1f5c04983050e5e 0x7d41e184d904b6) (w 0x1d341e386ff0886 0xaec55a41e9888a 0x13fc1bb835883eb 0x157c1e1826d89f2))) (q (q (w 0x9ee29b896e84eb 0x157c27c83a109f9 0xc16106827c8577 0xba62df82e90efd) (w 0x1552097c04b025d 0x94a1bbc523179e 0x29e2082c107020a 0x12bc036822101c6)) (q (w 0x1e428783cf00f2 0x41e25589ae80db 0xfe61d181110779 0x16bc69683a702b1) (w 0x27ba216c5b70b62 0x308c2aa44318542 0x163c4d98590886b 0x103402580a4886f)))) (q (q (q (w 0x1bfa052c34f05f6 0x1bd44cd846f0006 0x1a5c48383bc85f7 0xa7422b443b8d36) (w 0x164c0aa859088a7 0xa9c1428b9082ab 0x39c1b24285854a 0x83414a885f04fa)) (q (w 0x11c61018bd088af 0xc543b283a7065d 0x1c72197c41509ae 0x16b2243cb751232) (w 0x1d32247c5af0226 0x121a24ac22314da 0x97c388449b8006 0xaa6154871884bf))) (q (q (w 0x1b9a24dc49b17ad 0x12be36f86e31052 0x10da25dcb250815 0x1c5a261c591124a) (w 0x160c38043998732 0x13461d188768993 0x23f4089815906d2 0x1bba1b4ca7f0a6a)) (q (w 0x1c6438a86c714ce 0x13ae2db804e89a7 0x1b4c3a48a670df5 0x1b542db809289df) (w 0xc7618e872289eb 0x121a06ac0d50e75 0xc6c26144fb8786 0x13c27d431b8852))))))))) (q (q (q (q (q (q (q (q (w 0x21da027c5b717ca 0x1e4218bcbad062e 0x100461544298a76 0x13ee3c2848b0912) (w 0x972284cb6304e9 0x15c42ba898b030a 0x122c1de85b70b5e 0x13ec2b1855f07e6)) (q (w 0x12243c241858f0a 0x20943894185830a 0x1b3c42586f687e7 0x243c1f9858309f7) (w 0x16dc15084c30a02 0xfce1df83c3030a 0x130e1df83c3128d 0x13e02785b713f5))) (q (q (w 0xa04285c8d50d9d 0x13bc2c9857f0a37 0x130c150804f02be 0x16dc1f98bfb0d36) (w 0x13e1df83c3030a 0x13c15f843b0635 0xf0c1df81850b6e 0x158c2af8186809f)) (q (w 0x311c586894c830b 0x61e1e18509173e 0xc6e222846908d9 0x1b5c1f9c0d511cd) (w 0xbbc53186ce88d3 0xc74234893f0636 0xc7602783bf0786 0x1bdc379831b0dfd)))) (q (q (q (w 0x13c1df83c3063a 0xc6e15782d2809f 0xc762bf8c090dc9 0x9fc234c2990199) (w 0x34b42a381ef07fe 0xafc01385af074e 0xa843cd446d8422 0x1b5439e842d0d9e)) (q (w 0x1d1c18e8bcb0e4e 0x15fc2db846d0e12 0x259a18ec487092a 0x77444c874108ca) (w 0x1d242db83410dd2 0x121c00586fb092a 0x1cdc00584ee83bb 0x16dc236870d03ba))) (q (q (w 0xc7424a874f090e 0x2c52186f683bb 0x16dc1a5431d8dca 0x1fd40098bdc8683) (w 0x6dc1f640138b62 0xafc23184eb0e7a 0x12542db81dd0026 0x15fc0f3434b890e)) (q (w 0x13ac15082bf0696 0x79e243849503ba 0x299c4d484170e6d 0x774009846312ce) (w 0x1bec24a86d30b6e 0x4e243800b0afe 0x24c438483410d9d 0x4c3a4873d063a))))) (q (q (q (q (w 0x12540ee84eb03ce 0x2ea40234013890e 0x776009800317ae 0xf745148a011789) (w 0xe2c00580470782 0x79e009800317ae 0x118c21c8a39158d 0x77465c857917c2)) (q (w 0xf040f38413082e 0x2f5c00580470716 0xa7a009c0130006 0x73e07681cf0456) (w 0xeec4c3804b19e9 0x79e57c871683bb 0xa7e363822b8e02 0xc7637589ad0e5d))) (q (q (w 0xd2e39288050e81 0x1c1a197c32f0fe5 0xabc37f42c98592 0xeee09084a48717) (w 0x10b626b831510e9 0x1eda1bcc11306f1 0xda42478159073e 0x4c243c53511fa)) (q (w 0x164c22f8962891f 0x1e24495858e8987 0xd62275c4c3052e 0x144c63081a30576) (w 0x1282277c45d1256 0x93a06dc0db01c6 0xc3a295c561026a 0x257c2d145318c52)))) (q (q (q (w 0x70c1b242b7856e 0x70e077892b08aa 0x14e41de853707d1 0xe2e1c586ec86cb) (w 0x1ca21f4c4450d11 0x14e637386d10fce 0x7d22a1c5351141 0xc0bf41f58422)) (q (w 0x13be27984ee82ff 0x4fa0f6c3c103d9 0x434308413f8006 0x146001805089e7) (w 0x11b2087cb77021d 0xa40ba446d8006 0x151666c877882eb 0xac2f081c511a5))) (q (q (w 0xae101884f153e 0x1c82174c2e90961 0x200c0524549932a 0x1fa400f84d7062a) (w 0x15ec3904559882a 0xd41aa81dc8ac3 0x620eeccdf192e 0x774377814114c6)) (q (w 0x1efc258850105f2 0x66417783c70656 0x1c643bf85cf0886 0x1c4c34e8661076e) (w 0x29dc258850d0a1e 0x1c8200cc71305de 0x5a40b640918122 0xb8c45b8bde82db)))))) (q (q (q (q (q (w 0x2f7a0ccc4550ace 0x16e426142f988aa 0x2aa417c876901da 0x16645eb85670332) (w 0x12a424d4199932a 0x111447386c68ad3 0xc438c87150e26 0xb643a884a08ad7)) (q (w 0x1b7436381230406 0x15ac22285b70f96 0x15ae38a80310e32 0x134e2b5803109a5) (w 0x1c7428c85030369 0xc42698548836b 0x1140f386c689a7 0x1c6c380873903cf))) (q (q (w 0x2374009454989a6 0x23742a4456b8782 0x158438c83c10026 0x1c84269871b0a42) (w 0x130c01689888a93 0x130c1408132805b 0x134c101871b036a 0x4ce2a485b70dba)) (q (w 0x1c5c616830307dd 0x226438987010e36 0x134c02284d30266 0x6d62a485b70266) (w 0x15d42098af10e2d 0x1c4c12c80030e32 0x4cc0da85b716ee 0x4ce38d84d30a92)))) (q (q (q (w 0xcba0dac2130315 0x21d2181c4d70786 0x11bc26b829f0ed6 0x4c25483030e2e) (w 0xcbe00187210266 0x20618d82810101 0x157429485e10389 0xc6e1db8a330fe2)) (q (w 0x621f7c47510fd 0x662228719065e 0xcbe022847b0e2d 0xcbe1978527067d) (w 0x215c4c8821900bd 0x80c09180b30fce 0x19ec18d4219802e 0xcbc1f786610d3a))) (q (q (w 0xcbe00c8715076e 0x12a447c83c11329 0x4cc324825717fe 0xd4438b8af90e02) (w 0x1b1c0998173003e 0x2ddc022822a867f 0x1c4c363833f0dba 0x8ae00c8715065e)) (q (w 0x1b1a197c4171351 0x2a8c38b846510e6 0x1c4c221858f0b26 0xc38c85b7065e) (w 0x11ee09980190e2a 0x1594109826905a9 0x1c641e080130952 0x4cc22480dd01c6))))) (q (q (q (q (w 0x1c8206ec0190e2a 0xcfc1cb41e783ce 0x79c57c86dd0e2e 0x4c09984a90886) (w 0x1c6400c87150d8e 0x1c8406e822b088e 0x237438044c388f6 0x1c641e080130986)) (q (w 0x1c8406e822b088e 0x6600c871508f6 0x5bc1258b190f81 0x95c1058b3101bb) (w 0xf4c2c5822e8457 0x1fb411588fb0416 0x372115c13304ae 0x104c06ec2570416))) (q (q (w 0xbda115c1330456 0x95c32480dd0662 0x23ea12bc1330456 0x4cc115825707aa) (w 0x95e13489ee8457 0xcc636385b70456 0xf4e0018aad0e31 0x2cd4209871703ce)) (q (w 0x8ac38083310dba 0x95a198c1330d8e 0x104c36e871707a6 0x4cc1988575034e) (w 0x95e363822b0e02 0x24657c8aad0121 0xd44198c8e70e25 0x6409980910e2e)))) (q (q (q (w 0x2c5411587010d8e 0xcfc390422b84ae 0x1f9c389832f0b6e 0x304436e86c70266) (w 0x237438e422b8456 0x79c3808579030a 0x4cc0d385b70e42 0x24438082590456)) (q (w 0x8ac36380450e2e 0xa7c20a8330834f 0x15dc2b985b70e42 0x79e36382370032) (w 0x8ae36380190661 0x7c0c085690f89 0x8ac20a8315014a 0x79e0f382370266))) (q (q (w 0x1b1c0f380910e2d 0x24426b822a8123 0x2f941b440918266 0x6160c288fa83cf) (w 0x20b4377855901b9 0x1c040d387150032 0x1b1c099822b0122 0x15343ad80b68033)) (q (w 0xd9c19140918a46 0x33205bc49f0942 0x157c3ae41338212 0x752115c40b034f) (w 0x12f20eac4131006 0x207a12bc4c103c6 0x1ecc15e83bd1792 0x8445468403035a))))))) (q (q (q (q (q (q (w 0xc8e2be8018853f 0xcc636780790e65 0x1bb219fc5250eed 0x1b6437c83518f5a) (w 0x5fc1c7839686d3 0x15f437b80190606 0xda40bfc4a90af6 0x104c1dc43038026)) (q (w 0x1b0c3788a610dea 0xda6376825d0df2 0x2a041c7c5b70dfd 0xda420b83978aea) (w 0x1b6437686f904ba 0x1bb455686c286d3 0xee61b480310dee 0xee437a8415072d))) (q (q (w 0x1be412e86ed0db2 0x1bc422288e6872f 0x1bdc37986c3072e 0xe3a1b4c3690062) (w 0x15cc20a86f515f2 0x1bfa1c7c4d70aee 0xe5e36186ed15f2 0xc37b846510e5)) (q (w 0x1b0c1c786f1072e 0x111421e43978dda 0x1bdc54884130de6 0xe3e361838f0006) (w 0x1bfc181817f13e9 0xda41cb86f5071e 0x1b0a0bfc25d0dda 0x1bdc001838b13de)))) (q (q (q (w 0xda644583038db2 0x10f441b84490431 0x1a5432e86f108e2 0x5c210cc6c30246) (w 0x77c0de815115fa 0x20dc4694171862a 0x1bca0dec05f144a 0x47c23188db079a)) (q (w 0x5c40de80df0892 0xaac15188570432 0xda409189ef055a 0x1a5432e86770406) (w 0xc0c36186ed0db2 0x5c455686f482e3 0x5c618186c30dda 0xc1c587970dd9))) (q (q (w 0x6f60b886f90db2 0x224423184310b69 0x77e28b86d9088a 0x16b42d782c11769) (w 0x29417e83a88583 0x1bd410c841109c2 0x77c379861f155a 0x7c36186ed06a2)) (q (w 0x1b640bf81710df2 0x1e5a0bfc1bd0dee 0x5c437c817f0716 0x12820b8c6ed0db2) (w 0x2ae2328adf0156 0x1354129853f1755 0x46e105811a82ff 0x341a0dec4db0ff5))))) (q (q (q (q (w 0x77e00185670502 0x12cc320878d0886 0x140c35e868b051a 0x225458342198006) (w 0x77c221878b0b72 0xc2b38721041a 0x77c10c86fe83bf 0x239c39741df8006)) (q (w 0xc0e1e088dc8433 0xd4639485190e55 0x1dba191c00b0645 0x264c25243698746) (w 0x239c03585c48717 0x48c1db80b313aa 0xde43b6438f802e 0x56448143798ede))) (q (q (w 0x9da1cbc04d0092 0x7c426743a3857a 0x42e13b826f0216 0xd620f8c98b0a95) (w 0xea627c84fd0742 0x1cbc00b82fd1355 0x2de21dcc6eb0dae 0xee41df84130976)) (q (w 0xc9e17183268773 0x7561dc84e303a9 0x754109878f0025 0xbf419383b9077e) (w 0x1bac39786d7002e 0x102c044884683ab 0x5c20983bf03aa 0x5e375872f0dae)))) (q (q (q (w 0x1cbc1db8b6d13a9 0x5e00b86eb0dae 0x1d4a0eacb6d0795 0x5043f3412d825a) (w 0xc9e37586d70e5e 0x10e42808a3903b9 0x118c5138455063a 0x3020eec72f10e6)) (q (w 0x264c0ee812d01ba 0x1d14005801310e6 0x1bfc36b872f002e 0xb3400c4017864e) (w 0xa1442b40c18016 0x1b5c09184a513de 0x19c434580c1144e 0x1bac101800b0032))) (q (q (w 0x622060c01312f6 0x3042ac80c101ba 0xa0c4dc40c1802e 0x1b5c08a80470032) (w 0x45637f832f01bb 0x30437580dd0dfd 0x1a9c2658af681bb 0x100c27c82f50276)) (q (w 0x42c2c4881d12ae 0x135c4fc8019035a 0x12a437580c1022a 0x3742b180170026) (w 0xa7c3c483a28217 0x265c00c4115835a 0x42c0b788c9022a 0x30437f86eb0ac6)))))) (q (q (q (q (q (w 0x4c254801709ae 0x27e445a80188217 0x42e06080130216 0x33f208ac3c11181) (w 0x144c0a788dd0abe 0xf92096c2110b2e 0x207411082f500d6 0x4b620b812d0502)) (q (w 0x162c0c4c1a51259 0x13ac096845f1256 0x5440ab80190e22 0x4540a08a85132e) (w 0x37400b84170026 0x30437f810b0ea6 0xa5c0c440178dd6 0x7c2060c45f1256))) (q (q (w 0x157c0d687870576 0x165c1ee89570532 0xea2060c2110182 0x174c2c740dd895a) (w 0x2f0c1e084948217 0x1bfc0818b470e76 0xa0440e829506fe 0x42c2c785930eae)) (q (w 0x11542c941158886 0x99414081df0e76 0x2aa441e873a825b 0x1254096821d00d6) (w 0x1a2c08184b305c6 0x4b628184e70d7a 0x115c13e87ef0fa9 0xe40e88643038e)))) (q (q (q (w 0x114c2c885930702 0x4b437f820d052a 0x4b62dc875909ce 0x55e14088c70965) (w 0x1bc37f801b107a 0x13ac39d83cb079a 0x16e408a86bd0d16 0xf2a00dc12d0eae)) (q (w 0x1af4345864115ca 0x1cc39089d7107e 0x4563908283043a 0x2aa417c82e3116d) (w 0x1cec10e806b134a 0x16e437f8283022a 0x25208ac01b0e42 0x263c24d4095875e))) (q (q (w 0x45608a801b0b72 0xbca096c46b07d1 0x26920c4c30f1376 0x6e00d8721022a) (w 0x151208aca1514f1 0x127a0eec11f011a 0x8c20efc3af08ce 0x110c39d801703b6)) (q (w 0xc00b8031027e 0x4541e541db88aa 0x298439741158f1a 0x1c441e384171032) (w 0x8620f8c7530dae 0x2124390804701aa 0xfca118c6d70246 0x8c438888fb0062))))) (q (q (q (q (w 0x1b5c3978217009e 0xc40f482188463 0x1cec00b86d707e6 0x8c420c41e98e5e) (w 0x7a600b809303d2 0x1d4c1818af10e99 0xf1c40c84170e5e 0x7c60f481f10026)) (q (w 0x2a3c0e488530e21 0x136401083c71032 0x67c0f484170dae 0x67e0f880170026) (w 0x67c2b682350715 0x1cbc2098013076e 0x7a436b8123082e 0x35404981d4833f))) (q (q (w 0x67c00b873b027e 0x354022801681ab 0x31e44bf87b6827f 0xf041c68a390872) (w 0x24c397814503b6 0x354009819f002e 0x7b209fc13f0ea6 0xedc1c5838d1472)) (q (w 0x11409180930e5e 0x35409f8b350dae 0x1a3200bc017033e 0x1ac02980550166) (w 0x356140866e8127 0x4f4049820f0466 0x24e0b980cb13d2 0xe3a065c57d002d)))) (q (q (q (w 0x2c4ca413f877e 0x1ac06a822e828b 0x95402980550166 0x1a3410580930d22) (w 0x119423782e08127 0x103c19689ca81ab 0xefc1f183df0b2e 0x2cc04480790d4a)) (q (w 0x9e4500868d0162 0xa0c150869d0422 0x19bc16c84430502 0x118c06a86a919d6) (w 0x15c0298055134e 0x269a029c0930d2a 0x156c28b85b508c6 0x338415082af0d7a))) (q (q (w 0x14c34c805700b2 0x1562af89ae80a7 0x14c002800d0f01 0x1451a801c80af) (w 0x8440c5400580a6 0x13341b4837880b3 0x24e26c85350952 0x35627f83e109f1)) (q (w 0x211a0c5c2c31299 0x3633a800d001e 0xd92007c06f0445 0x9b20cfc4db0952) (w 0x4a0e4c4ff073e 0xdd406e41d580de 0xe5451441db8806 0x1d8a0f4c45519be)))))))) (q (q (q (q (q (q (w 0x14c41a41f180a6 0x88e029877e8433 0x172a118c0530bb1 0x14c020423580a6) (w 0x14c2ed4041801a 0x14c2e64279801a 0x342f0427d801a 0x14c2f2429780a6)) (q (w 0x14c3af42cd801a 0x343bd42e1801a 0xc0e00685c285f3 0x289218ec00d0b7d) (w 0x14c4e44327801a 0xcbe029861a865b 0x29721b2c0530b75 0x17a1b4c053001a))) (q (q (w 0x34415405f80a6 0x14c05d437580a6 0x14c55b40bb801a 0x340298a3286f3) (w 0xe2e006874286ff 0xe56029800d0add 0x1fc21d4c0530a89 0x284a1dcc00d00a6)) (q (w 0x14c29943d380a6 0x14c24043d5801a 0x3421943e1801a 0x14c0b343e580a6) (w 0xfa60298b9882cf 0x2fe029800d017d 0x2e600680530171 0xfce006805314f1)))) (q (q (q (w 0x191a19ac00d0669 0x712201c053001a 0x14c03641c580a6 0x34142406d801a) (w 0x5d60298174850b 0xae029800d0055 0xba6029800d05d1 0xc6e00680530635)) (q (w 0xcfe0068053067d 0x2de0068053016d 0x246029800d0121 0x4520eec05303b9) (w 0x862006c00d00a6 0xbe410c4053852e 0x102e2bd8016822b 0x12f215ac2b50e7d))) (q (q (w 0xfdc13f4413865e 0x12c0c881130192 0x1a2025c3c1042a 0x2082025c04b0226) (w 0x12e064804b08aa 0x1a637b894b0e31 0xbe2064c2f51455 0xdfa04bc297012e)) (q (w 0xa1416d4113823a 0x202c08980ae8323 0x10662f8823087ef 0x152083c163020d) (w 0x15647c83bf02de 0x1b1416488730e05 0xafc52d87f88863 0x10e60a48c2e8867))))) (q (q (q (q (w 0xf5221ec48910c1 0xb2a1eac121023a 0x84c58d42cb987a 0xb2e53d82ca88e3) (w 0x11ee16687cf02b5 0x566026804902b1 0x13ea240c84b0d9d 0x12263a5801300de)) (q (w 0x1b3c25dc8e70e4d 0xa8c24444c39132 0x228a244c74b0032 0x57c372814102ae) (w 0x1bdc244810b09d6 0x55e3a5801300de 0x1bc37b8b9d0d9d 0x12263a580130032))) (q (q (w 0x1a5c2d682cb0b61 0xdf444c834c8597 0x122439982cb08c6 0x10ec0f3873d0e8e) (w 0x1bdc4ca8019002e 0x55c384801300de 0x10fc39941578e96 0x42c27581e78886)) (q (w 0x4c03786f702ae 0x145c55041578e96 0x24e04980128597 0x1c9a1a6c075065d) (w 0x1bdc12d872d114a 0x16dc065443f905a 0x1cf444687270f96 0x1bdc0058019087e)))) (q (q (q (w 0x1c9a21fc747105a 0xf9c446899304a2 0x10fc3a3882d0dee 0x1cf439684ba84a3) (w 0x20b437b825b04a2 0x43c043873c84a3 0x5c4738727082a 0x9440088aaf0b6e)) (q (w 0x20b437b800b04b6 0xb4009410f8d9e 0x1c9c123894884a3 0x16400c425b8ace) (w 0x15e42be87470e92 0x1c2412c825b1962 0x1b3c087873315f2 0x1142db873d002e))) (q (q (w 0x1ccc261810f0e66 0x24c00b4059821e 0x1c9c5bb8086821f 0x16dc00b40879962) (w 0x96e022873d010e 0x1cf43848af9021d 0x1d1c087c185008a 0x2984384418584b6)) (q (w 0x43c3a381d90e7a 0x96e0c288990e4e 0xa8415f884b0031 0x230c4d085e2887f) (w 0x1cf40438017087e 0x1bdc12d82590fbe 0x226439380590886 0x9440878747030a)))))) (q (q (q (q (w 0x55a043c6cf030a 0x143c1ca410f8ace 0x16dc00b85210bc6 0x1d1c33483b7021e) (w 0x21c3998059089a 0x14bc1598296821f 0x8641d784970342 0x113422788b9072a)) (q (w 0x51437b41578a42 0x1ccc02c866902ae 0x1c220a2c017010e 0x13d459e873d0682) (w 0x5140abc5990b6e 0x1d1c08787270d9e 0x51643986ce821f 0x51423984750635))) (q (q (w 0x164226844f0cd2 0x24c00b80870e66 0x55c3674059821e 0x2e2a043c0590e4e) (w 0x4440c08493074e 0x8ac0d380a5080e 0x1cf420a872d062a 0x43c26c870915f2)) (q (w 0x5c02c87270d9e 0x6d42174059810e 0x43c043801700b2 0x148458f838a80b3) (w 0x1bdc1988892810f 0xc8c02c83c70dca 0x80c04040a5802e 0x265400586f70282)))) (q (q (w 0x20602c87090dca 0x144c0b781ad16a9 0x84400584a9053e 0x51629382e0821f) (w 0x24ac2c381a503b5 0x13ac02c810f0102 0x302040c9950026 0x1b3c3f382470f46)) (q (w 0x2a0438488bf0a02 0x1bdc0a080810e8e 0x1ccc00989950016 0x1643728567014a) (w 0x17802e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089179),(2,2804229382568962916361),(5,16711639221),(6,414377898519396356),(7,140752119570559),(8,1153058409308135593),(9,2040042),(11,139654688620634),(12,16711630906),(13,17047683198),(14,145140367032329),(15,1376393),(16,1638537),(19,1153061707239088311),(21,23576341126473680117112836),(22,140753260683445),(23,124258908332213),(24,136904634491092),(28,13691617436),(29,9408897950512796254391),(31,1053934679030054965),(32,222656339492894),(33,50583239368729),(34,136903627808937),(35,136903896236219),(37,120410818961567),(39,1121514518876848308),(40,631420452397408128887391043763),(41,23576857594774246886965252),(42,8560329705974264299703),(43,23576857594774246886965257),(44,136903828775002),(45,1148547111421706427),(46,8117414156034104311956),(47,22971841336692315527544836),(48,77682892826165798889537686),(51,51682885197843),(52,8043636193531093532724),(54,4021809089566828863492),(55,17181794485),(58,6912663599),(59,69826371108944),(62,10182836931263069331474),(63,15704342561),(67,4685936917166730944516),(72,33551713348435372535021572),(73,140204444541097),(74,876623),(75,117571246042308570607968260),(78,10256632915856673923090),(79,10256777031044749778965),(80,129757137559733),(83,1071985918561861811),(85,414381199335825429),(87,7248355376),(91,32946696986758552165384196),(92,252566063848074814472834924548),(93,973046563356178076158478434308),(95,3136185203653718736914),(98,846776247694745748),(100,990910129817362633),(101,17047691323),(106,71939757281747201695629482),(108,71636714043979869497786549),(109,6308732957),(110,1062978719307104426),(120,995395035397914781),(125,1062970465654128672),(129,876612),(130,824256599485063327),(131,1044962121505898665),(133,140753260740795),(137,2878034376010619912196),(138,2804202360970393305092),(139,60479515263009),(141,1121499673590669460),(143,51683153649689),(146,11879678120),(147,1319068),(150,6107602975),(151,139651869827254),(153,119857237680279),(159,968391022772297753),(162,1765480880367058974),(169,8560118013150130151560),(170,1153041365602893980),(172,14967029935),(173,1324087980348211239),(174,1324114368627277863),(175,1121517817478733993),(179,31133308234814762579714052),(182,1040435979809530006),(184,100067639099444),(186,495420700639854596),(187,1071986469458690215),(188,47832715681817),(190,10134184023),(191,5172586445540940346929889848639638),(193,122609909481623),(195,71032620118606270661353630),(196,252565158334463871949644275778),(197,1148547110213738655),(200,2988656299156286210052),(204,117110471647353),(206,9408686257138100986029),(207,1058472919515340958),(211,1044962121304555689),(215,129758010237125),(217,12027664488512367419461),(219,981902378725490711),(221,7382630445),(222,8781690634857973473449),(223,6375710757),(224,8523413693780588945577),(225,8154420250116736983189),(226,213312570884100),(228,8781708649257959637162),(229,140200014897302),(231,103916332425365),(234,17181909173),(236,9187514494833447731382),(237,8707921670214006562986),(238,17115717217564919211374556129112809476),(239,6174761039),(240,6912704559),(243,995415378644123701),(244,8670956121723435057333),(245,855786745685713044),(246,986407079945781428),(248,255039224581488759049782706180),(250,1058448729051619482),(253,102266796236854),(255,17047437498),(259,15906250926),(260,14027440332),(268,1747438439814627332),(271,103366643785882),(273,1769956437951479812),(280,1783467236833591300),(282,1805985234970443780),(287,113812272791734),(296,140754200207541),(299,6912786479),(303,1144016572148777014),(307,139650460467254),(308,139650460467263),(310,8781708649257623994538),(311,76775607935975732257636522),(312,9408911434920312037546),(313,119859250716762),(314,8781708643209840279722),(316,220457316237342),(317,8671010170416655884454),(318,224855362748446),(322,364826208527409156),(324,32439150026777),(327,1148520721666203814),(328,121510330785973),(329,954862088324022309),(331,213860246470686),(340,981886981871714367),(346,1035945574523125862),(347,69825297047599),(348,122106156644342787438133278),(349,1062978718837366954),(350,113262516986039),(352,1153061708313059515),(355,139652607950902),(356,117659958763574),(357,140200484135007),(358,217708537167902),(367,3320792278522405650501),(368,215509513912350),(370,1677901844),(372,14499627254886598590468),(377,11953868503918762827842),(380,213859440934916),(381,117659824545844),(385,218257487446020),(386,846779546430947482),(387,124259244089522),(390,12027664488512367419458),(391,12027736546106405347394),(395,9408911461311208480951),(397,38386272807153680855040004),(398,216058464190468),(403,2988579729715075710980),(406,1769965786551910404),(407,31133049908326391034822660),(409,7248265261),(410,24482777227761519515893764),(411,1071985919098577069),(412,507949),(413,6693457640906531112244671846826010),(414,3557105702),(415,215511728971806),(417,128656283115592),(418,12482994200),(421,1053959973971681366),(422,31133049908331338837147652),(423,8560293671678881874056),(424,1053968770064572488),(429,119858982281270),(432,1486240109874995269),(433,6308864069),(434,1765463285496799278),(436,213860246544406),(437,7382605893),(438,761933),(440,8781713157805590585549),(442,32643875163974297610076188),(443,7248601167),(444,3136270780843537145860),(446,981877083783782453),(447,2878034376010418585604),(452,7248535631),(454,120411020501188),(455,959382174250115097),(456,126457259802718),(457,7449796687),(459,1148544912935313583),(460,14362820694),(465,7600905337914900496554),(468,31132644057437671641989124),(470,47834058006536),(472,77077544414126391281918121),(473,5167980614),(476,33248338073791506862538756),(477,6308888605),(478,13825851550),(484,9150575969589370847380),(489,216059739545604),(490,4058765624262082699268),(496,33249260460537538966642692),(498,267423461452478865697897938948),(500,22971509232241996432900100),(503,8523481119),(505,3136257265096047345668),(506,6107602964),(507,32644465468803402388701188),(508,122608902586519),(510,128656283091036),(511,1148521271623344298),(512,14967005335),(513,38085258972482823352860702),(517,17047691355),(521,33249260460519944834138116),(524,1247538881176502276),(525,128657490919460),(526,74961924211786391649665174),(527,981884780566716470),(531,116560715538516),(532,140203773485214),(533,129205234262170),(534,1121523315238314167),(536,117661167435830),(537,77076917053675704140841126),(538,954873079548182612),(539,1153051261610393804),(540,100617462030484),(541,1153061708111732919),(542,1148536116775346377),(544,1148549312391405783),(549,50033483948100),(553,140753193312413),(555,981887535252062372),(564,981888635166245019),(566,9445881512302566924471),(568,117660093702310),(571,56630956449871),(572,50033617788953),(573,2877935295170020171806),(574,69826371051551),(576,981834200951250997),(578,6715425541346443051033),(579,1153061708111864022),(582,139652943790294),(583,1153061709051388118),(584,15503868085),(586,17047568602),(589,1917114),(599,8486466154189088866344),(611,1017916331734122660),(612,102266795941942),(616,1071983719874158775),(629,140753260683451),(631,129207449067731),(632,1315110468310106152),(633,1148546563276267675),(644,8781708643209840279710),(645,119852807733308),(653,119859451740222),(661,124806919282838),(663,69825901346863),(664,14352026299393808851010),(668,1035937876733116452),(673,1148547663124029642),(684,1121523315238314165),(693,136903896244407),(706,1801509127295025210),(734,12617359453),(736,29139004497942),(744,3252489),(746,7248388169),(751,1819523525804507194),(753,7382859849),(755,1751969531393949754),(756,1769983929903431738),(761,3350805),(762,3186967),(764,3252503),(766,3219739),(767,954863188641022006),(774,3186983),(778,3186987),(779,3219755),(782,215506963595273),(783,56628808704041),(785,3219781),(786,3020202016),(788,3187015),(790,3252551),(793,3187019),(794,3219787),(795,3318091),(797,3219805),(801,8744752085973725454484),(804,1121523315104096440),(806,74962182506741867878875302),(809,981884780365406231),(813,70124191552760944001925223),(841,1144031965311123550),(855,981897980142665818),(903,7382859823),(944,579387977797812130688010534940),(948,15906726044),(950,140204444598462),(952,1351788),(953,1941669),(958,7181492262),(961,14295916630),(964,130307900022971),(967,129208120131762),(970,51682885427225),(971,56629010030633),(972,6174711881),(974,1148548761293119647),(981,17181548747),(985,127007486206135),(987,130857655943355),(989,770176016668516426),(991,5704851492),(995,6912925775),(998,1474565),(1000,5),(1001,60480052387913),(1002,14228349077),(1003,1121523865061073065),(1004,824258248953872534),(1006,696325),(1010,104466155479194),(1020,1148521271623344282),(1022,59929088270356),(1023,8523669574),(1024,8523472958),(1027,100059182170120),(1028,71939794188723605458084010),(1029,6308831264),(1030,61029204082720),(1032,11207688247),(1033,50583642497056),(1038,13691756731),(1039,127006345191574),(1044,56631157776457),(1046,50583239565337),(1048,69822209974304),(1049,9408681751339450286230),(1051,7315496992),(1052,8781690634857973596329),(1055,3959857188),(1056,1148548761762652311),(1061,34088820318233),(1063,3691380767),(1064,5838921759),(1066,128654940790836),(1068,3557007380),(1070,828761849185206333),(1071,102816485245076),(1072,999917329072120009),(1073,7248453709),(1076,3959873558),(1078,1148520721598955670),(1081,6308831257),(1083,130857387475127),(1084,1153058409375244457),(1088,16040648807),(1089,15503868091),(1092,7382859817),(1095,10134208599),(1096,6308986905),(1097,3557105684),(1098,9999974485),(1099,2751774728),(1100,1153058408100339881),(1101,128656282968136),(1103,140203706269759),(1106,6308986953),(1108,46732801245209),(1109,1121523864994128056),(1110,954864288220463271),(1111,15168323771),(1112,129208120131771),(1114,15772303547),(1115,1941572),(1116,434221),(1117,102258742624314),(1118,139653681676340),(1119,7248191529),(1120,972894631593680937),(1122,1153061699587637296),(1125,1148544913472209071),(1126,7181492294),(1127,1044962122311262411),(1129,7248412713),(1130,4161241113),(1131,1613932),(1132,368676),(1133,1040453574143418569),(1134,15772303543),(1135,12818186272),(1137,6174670873),(1138,1351748),(1139,6174613529),(1142,999917878962200774),(1143,56630687899716),(1146,5704851526),(1150,1153061708111864030),(1153,1148544913472184495),(1154,1071986469458690227),(1157,1148544913539522743),(1165,119858982117430),(1167,3691372576),(1171,51682885640271),(1172,5839118368),(1173,14832804012),(1177,1121513418693976233),(1178,15906717853),(1179,58830785011785),(1181,130857655845051),(1182,8523538454),(1186,128657088274516),(1189,104466155479210),(1190,129205368488123),(1193,104466222637223),(1194,128657088421972),(1196,8670825501939333480623),(1198,2324537472709533310996),(1201,140753260478620),(1202,128657088569428),(1203,128656283091038),(1204,1071985919434211494),(1208,102266795712536),(1211,115461338890421),(1213,15772303541),(1218,92366225145880),(1220,140753260740789),(1222,7859263338287885222045),(1226,14631256191),(1231,696397),(1238,7248355369),(1240,4161241129),(1243,7382630441),(1244,4026867737),(1246,51683154042953),(1247,3959857172),(1249,69826371108919),(1250,1153058409375523029),(1251,6107603017),(1253,15906439365),(1257,901197),(1260,4027015199),(1263,1053968765165486142),(1270,846777347407511660),(1271,4161085465),(1272,1486237360290619461),(1273,12080021537),(1278,51682885148691),(1283,6308864032),(1290,5704687645),(1291,14647093112288856678418),(1295,8560262139884420497544),(1300,120411020501140),(1302,6308470805),(1303,60479515377712),(1304,7248601135),(1307,9408839380075791401135),(1308,13624737989),(1309,4161142809),(1313,7181082665),(1314,117661368910023),(1315,1148531167295135902),(1317,32988905807891),(1321,1148544913002586302),(1324,67103352950425747769753749),(1327,70126184012817579608973448),(1330,14965989446),(1333,1153042465181704379),(1335,13691756725),(1336,128654135607356),(1345,32989308706857),(1346,2751774756),(1347,14765490244),(1348,50582903824409),(1349,8523276326),(1350,1062978720179380399),(1353,7248207919),(1355,60479314198591),(1356,5704753181),(1359,4161142813),(1366,50033617985561),(1368,1144045709810909342),(1369,342297763620593673),(1372,4161241117),(1373,4161183773),(1375,4161118245),(1376,4161183789),(1380,129207314849979),(1381,59928820023328),(1383,1071985919098437788),(1388,1148548761762881719),(1391,6107619350),(1395,9408807852129016660127),(1397,3020234790),(1399,6107619398),(1400,56630956449865),(1402,47832447000596),(1405,5839118358),(1406,1148547113099509926),(1408,12685025454),(1413,51682885541955),(1414,119859452297371),(1423,6308929565),(1424,8043739782374401204373),(1425,884741),(1429,1053934679030054985),(1430,981896880899457179),(1431,9408879925118163730598),(1433,74960337611633373553688740),(1435,128657222492246),(1441,1071986469458690235),(1444,120953729032254),(1445,129205368479925),(1447,46734143463449),(1457,129206442090654),(1460,128657222639702),(1461,1053946229137195179),(1468,1121518367436087494),(1469,130857387573446),(1471,382823562458898454),(1475,140203773452446),(1478,855784546662473897),(1479,1148547112495603902),(1481,140203236450487),(1482,1040435979809628329),(1483,1148544913002389663),(1486,46733204037657),(1489,9408879931166014554295),(1491,8707854109071696756923),(1494,140201558532279),(1498,140202699579566),(1499,9408879927317589729454),(1501,127008291610805),(1502,9408897951063156121801),(1504,1148547113099706558),(1505,8117526774614707372085),(1519,139654621659356),(1523,128658296324164),(1533,140201558532283),(1537,74961887255240151926341800),(1538,59380809392169),(1542,8486403096098664415304),(1553,116561655005265),(1559,824258248953856148),(1566,139654017630367),(1568,128654940938292),(1569,128658296529007),(1571,129205368479898),(1574,7382851625),(1576,1022421581300121750),(1577,8228211743205946220710),(1585,1071986469458526366),(1588,8781505959783715651753),(1592,8486403093893734916150),(1600,8486466146493447602262),(1609,1053959967663177783),(1610,1035945574254035038),(1614,846777347407683748),(1631,74961518347386873374638276),(1636,116560715833428),(1647,129757137698997),(1650,9740241199025571037208),(1655,98530627521421809893826589),(1656,128656283263048),(1662,8670987630975558926500),(1666,129207381754012),(1671,15704514584),(1681,77077655112609079869554862),(1686,131407344877727),(1695,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2107574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c2db81e70b1d 0x25ec21d83c48103 0x2c00c861f0e12 0x150c3a380810dee) (w 0x5c2db84370f56 0x2312040c0590dca 0x16dc14080810a02 0x1643728203002e)) (q (w 0xb0424387468103 0x234c19385170a4a 0x34c334884f1112 0x643fc87090516) (w 0x164428088c50506 0x3ac02c86e50406 0x16dc040859302aa 0x28ec36740a5802e))) (q (q (w 0x46c00c87090546 0x3bc05286f70016 0x16dc040859302aa 0x1643728203002e) (w 0x1bdc1be80188103 0x16dc040802d09d6 0x5e0098059002e 0x16604f85f90599)) (q (w 0x12da025c04b033d 0x157c1ef4081827a 0x11540d180dc814b 0x87a060c45d1256) (w 0x24ac22a881d165a 0xa2438c40ef88ba 0x178c36f410f8d9e 0x25c310411b9112)))) (q (q (q (w 0x12c4518836305e6 0x1cc03d8114812f 0x4561bf82da80f7 0x2de2074c0e90265) (w 0x15044e28bb5098a 0x55615f893a8267 0x112a0abc12f04d9 0x16dc205418185e2)) (q (w 0x6863cc8702830b 0x19603280d70179 0x2f629a83171781 0x8f206bc12106fd) (w 0x233c18c41b580c6 0x1bec03c86d283cf 0xed422388e2843f 0x91e2c1871a8457))) (q (q (w 0x127416d80e30669 0xa26047836884b7 0x23541188063142d 0x8c610e8ac1047a) (w 0xcfc16980f905b5 0x13740d040f98a9e 0x107c47386c48343 0x1a4a14fc7050062)) (q (w 0x10542db89950592 0x6843eb88790016 0x1c0c3828031083e 0xc420f8485053e) (w 0x1140d0c6c50e0a 0x1c1c1648c70853f 0x544034317853e 0x28a41ab806b14be))))) (q (q (q (q (w 0xd6c20b801303da 0x137449985b70e22 0x68414f83171132 0x2244023841e802b) (w 0x69c203846304be 0x13643628415062a 0x68610b8705002a 0x11c38082691095)) (q (w 0x1c0c17783d1083e 0x11438280790342 0x2eec20f41a18d8a 0x1bb42ac870311ce) (w 0x11438286c50342 0x1c42022c599002a 0x11600a80450126 0x1364022831f020d))) (q (q (w 0x2e743804045802a 0x1b14416841f008e 0x16dc13340938e0a 0x24c37680110016) (w 0x12c0094011802a 0x16dc388826706b6 0x11438180111132 0x2c0fd4011802a)) (q (w 0x10c412e8648802b 0x5638880150022 0x11c376841f1059 0x1c1436282670016) (w 0x16dc2474015802a 0x156412e4015802a 0x4426b80151156 0x5409f86c4808b)))) (q (q (q (w 0x11438180110db6 0x545a78704802b 0x1b6c36280450e06 0x107c2ff40158022) (w 0x75400a87050062 0x1c242bd87110b6e 0x10c2018c0150062 0x56018801503b2)) (q (w 0x22fc2bb8501035d 0xbd40f486ed04ba 0x4c00a8417071a 0xb1c01880110db6) (w 0x94412e40458b32 0x16dc00a84170aea 0x11438880110062 0x193409880d48023))) (q (q (w 0x5600185350952 0x2bc43c1838f0d89 0x1c0c27280150e16 0x440b980030e12) (w 0x79445c8326802b 0x140406c88890dda 0x34143808597006a 0xa0425282850886)) (q (w 0x27bc23c811f1122 0x1c1c16489b90246 0x5420886c504c2 0xc38480110cbe) (w 0xc9c252401182e6 0x2f041bf88de802b 0x1124231846708d6 0x8ac09188e3094a)))))) (q (q (q (q (q (w 0x1c2432f8703076e 0x2bba018c6c50006 0x1c1c266804585fa 0x12a401883b109b6) (w 0x1b6c00187090a6a 0x18941d440118022 0xc632f85010966 0xc42cb82810229)) (q (w 0x48c4098a070886 0x11dc08f808d0612 0x197c56f8aef08f2 0xc38386c50e12) (w 0x4438584110592 0xedc21188e28023 0x1c0c001870910e6 0x246a008c6c50022))) (q (q (w 0x44018c70d0006 0x12e2bf870c8023 0xae2046c51f05c1 0x85467e40938082) (w 0x36619d858481ab 0xe4c1c489270aa9 0x4fe09186ce820f 0xddc306810f0389)) (q (w 0x145c25f847b02b6 0x52087c6690b6a 0x43c3a34015945a 0x118c00a410f9782) (w 0xb6c3128203021e 0x874334849b027e 0xa9c150883f0506 0xaa43a682a3054a)))) (q (q (q (w 0x94a00ac2650902 0x7cc0fa827701d2 0xcba074c21103de 0xdec1b8410f8132) (w 0x1b943cb8746827f 0x1f943ea885e82b7 0x69e14a849a8343 0x217a0d7c0150ded)) (q (w 0x4041f640e781ce 0x23c05641d581fa 0x9ec1d1408f8232 0x82c254816f035a) (w 0x5a462686e48233 0xafc5e087490a2e 0x170408a41d995b2 0x207437b835f15f6))) (q (q (w 0x1b3c1408123052a 0x94c04481090ff2 0x3d45cb873d03b2 0xafc56c853f077a) (w 0x45633489030422 0x26dc4f782851371 0x2eb45ca86e50d9e 0x1bdc33485170a7e)) (q (w 0x4f420d41d9802a 0xb543728281193a 0x5437b812313de 0x7642da82a10d9e) (w 0x13920f4c1150e32 0x13fc2c4812b193a 0x133c189839d0a86 0x7a425488fd15fa))))) (q (q (q (q (w 0x1bdc0ec85b5175a 0x45438c8017002a 0x4f442e89b083d3 0x16d40bd82a10486) (w 0x80c37b820b03b2 0x54408a8719002a 0x4560f481690dca 0x4545d685ab09a1)) (q (w 0x54419e86f682f7 0x17a0ecc1690dca 0x281c16d862501b6 0x118c3348203150a) (w 0x5a43728151022a 0x7643678123042e 0x27bc0c884a483b3 0x1b3c09181d90406))) (q (q (w 0x118c33481690dca 0x223c1294191822a 0x118c00a86f70416 0x5ec08a890b0e7a) (w 0x2e1c43b41d98322 0x844129811107f2 0x5ec0c881d90e32 0x45608a890b02b2)) (q (w 0x58c37289ef0d9d 0xa845fd839d15fa 0x56629a893b0f6e 0x1e3c36781790f05) (w 0x1c2429a823f014e 0x29e0ac8719022a 0xbf439e81b707e1 0x4c40d484d5176a)))) (q (q (q (w 0x29c5e084630392 0x29e25681150a6a 0x5c13985b909d5 0x29e05381598e9a) (w 0x2ed439e87950d9d 0x444129870908c6 0x4c409b81a9077a 0x24ec0ff84ad0392)) (q (w 0x5e6183848c8223 0x1da42c4898d035d 0x13dc0bc85af0aca 0x24ec38c8111073e) (w 0x12b40e481370256 0x5e601681ae8223 0x5ee1d38c3d0925 0x1c640bd85a502f1))) (q (q (w 0x2c32088c111014e 0x4444a68c47021a 0xc2c13c8584821b 0x12f439e80f503c2) (w 0xc1c28b84290502 0x1c6410a893b129a 0x166425684e7002a 0x3412088c0a70e8e)) (q (w 0x894114810901e6 0x4ec125810504a6 0x12fc1f081510e12 0x16d427785170852) (w 0x43433487c712f6 0x12b410783070e7a 0x2d2c38c80a70e8e 0x11ea079c1110dee))))))) (q (q (q (q (q (q (w 0xa040f086cf1372 0x3d425f83e10b2e 0x2d8c28b84ed0f8e 0x4343348b8f0b6a) (w 0x12b410783070e7a 0x2d2c38c80a70e8e 0x68c49581110dee 0x30f423440f381e6)) (q (w 0x265449d894d188e 0x3ce07980a70e9a 0x1bdc00a88af0e31 0x274a082c4ad12f6) (w 0xafc3848851067e 0x1c642f485e70432 0x19a455d80151582 0xa84053874709ce))) (q (q (w 0x1e0c0ac859901e6 0x1dcc22b410d820a 0x2632088c1ad0142 0x14042c484b3027a) (w 0x1bc13682bb159e 0x1da42c4898c82f3 0xb4c4ec80d68323 0x337c140835f05aa)) (q (w 0x5e409581910b2e 0x1f1c2d381110e32 0x19a408686f700de 0xa840538747095a) (w 0x13bc3c1815901e6 0x117c07740a7820a 0xb7c3dd813a81af 0x146425f893702a2)))) (q (q (q (w 0x3842a884a681df 0x27c410e82db09d2 0x86431a828d0242 0x145414b82e106be) (w 0x131c4288a93032a 0x4540b187090276 0x4f437280ef0e8e 0x2540818a431172)) (q (w 0xf1c334841b0a06 0x158c2af80a70e92 0x3ce00a87190f06 0xd7425383ab174d) (w 0xdd4597812101c2 0x4ec428826b043a 0x1d1c08a81630e12 0x4f417186e501de))) (q (q (w 0x2540818a431172 0x20741af841b0a06 0x35c07985970502 0x1d241e380150e32) (w 0x1e0c2b1855f014e 0x1ac57a86ce81e7 0x454384849b10be 0x40c09e80ef0e8e)) (q (w 0x1bdc20d8503012a 0x29c3a483c701e6 0x3be3c185630abe 0x1d2407785790e99) (w 0x6ac5da40a7814e 0xaea077c3ff15b2 0xcb430e40f3835a 0x50c1e5832b00da))))) (q (q (q (q (w 0xedc3df84b10282 0x204413d406d85de 0x3439941058952 0x24aa086c4431256) (w 0x4462cb8809034a 0x1b3a0a1c36305e5 0x13ca0acc06b05ca 0x4ac42f8b210316)) (q (w 0x45414a83ff0ff2 0x15742de84a682f3 0x27bc4dc8281050a 0x26da0c8c2030246) (w 0xa8414284a50596 0x48c33489ef1372 0x27c0f18240832b 0x2ae204fc5f5052e))) (q (q (w 0x17b40da807d01be 0x12b45a1409f813e 0x150c47787468353 0x126c17a83730e4e) (w 0x22dc0508cdf03fe 0x6be05383e305c6 0x12520ecc97b0935 0x76414a8d0502f2)) (q (w 0x6bc04181590ca6 0xb740f841af814e 0x1df4466808f0116 0x5e43a380950e12) (w 0x28418388b70956 0x19a43a4849b041a 0x1cf4367815900d6 0x23e053897b035e)))) (q (q (q (w 0x7fc24a82951a09 0x1b92047c083011e 0x7e42a782030cb6 0x150c16d874709be) (w 0x126c14084b111ca 0x84050859703fe 0xb8c20888b71472 0x48c04783e307be)) (q (w 0x5c0d7873d0d9e 0x83c119408f814e 0x24ac0ca86e5029a 0x1b3c047845d14de) (w 0xa840ad8708835f 0x7ac0bc878f029a 0x6bc38c820d10be 0x56e047892b014e))) (q (q (w 0x126c281877110bd 0x3720adc15b0e92 0x7fc24a81a50ed2 0x24ac22e845f02b6) (w 0x69422b40dd811e 0x24ac0ff84950386 0x7620adc0dd011e 0x56c20481b702f2)) (q (w 0x224423181590112 0x110c06e83d70d9e 0x1cca047c0a7011e 0x1f62053c08f079a) (w 0x65438c40dd82c2 0x93a0acc2270ff2 0x1b940ac820b115a 0x48c056808901ba)))))) (q (q (q (q (q (w 0x1ac04786cf0faa 0x37600b8261015b 0xa0414a8a830e31 0x2a14091895c82b3) (w 0x8b409e86cf13de 0x1ac37280dd02b2 0x142a06ec0ad0e12 0x165c38c82810546)) (q (w 0x1c2405384430142 0x126a0acc06b015a 0x56e14a8a6f0a22 0x2afc1f9808b0d9d) (w 0x19a438c88690546 0x1c241e784b3089e 0x29c0478733015a 0x2b60ac850100d6))) (q (q (w 0x48c05986250009 0x83406e81730d9e 0x56428084b3015a 0x113422783cf05de) (w 0x1ac0478733014e 0x1d342dc800e814f 0x29e00b80a7001f 0x17a007c017001d)) (q (w 0xb5416c81b91532 0x9943678123133e 0x23c39982170cd2 0xb5414383f2815b) (w 0x1b3c46c81230116 0x29c3348233027a 0x1c240568719047a 0x146c107808f0e66)))) (q (q (q (w 0x1abc1c282e08117 0x139c0c581ab0bd2 0x4f420d87190b32 0x1a438c829510be) (w 0xa8415182ab055a 0x1a600780a7042e 0x22c1e58443150d 0x23c399870900d2)) (q (w 0x1f41008418815b 0xa0416a82d30246 0x113422781b5015a 0x1a404583cb079e) (w 0x1ccc10b86690e12 0x146c1174069811e 0x1a4053820b04aa 0x12fc05d833e8117))) (q (q (w 0x934125808902a2 0x236404582a1054e 0x12d4178871905d6 0x1d1c09e822f052a) (w 0x82c08a8c2f04aa 0x23c399866900d2 0xffa045c00f014e 0x1c64140885f0256)) (q (w 0x3c05381951372 0x1a4367808b0dca 0x3d415582e0801f 0x1c9c10c819f1576) (w 0x19a41d783b7076a 0x2f02034c00f0dee 0xb0c39e82fd14ca 0x136c0cf8bbd099a))))) (q (q (q (q (w 0x3c37b80150e32 0x862045c4a90a6a 0x23e24f83bb06da 0x7141b682ed06dd) (w 0x2f041508abb0432 0x22c393808f08c6 0x1d2445c866900d2 0x1bdc00a85e90bce)) (q (w 0x4543848599001e 0x86c06f81c48117 0x29e0a088bf1126 0x23c28083610961) (w 0x1a404583490a86 0x1d2445c81150e12 0x1b942ef86370bd2 0x166400a85e7014e))) (q (q (w 0x1a6334800f0dee 0x40456c823d0e11 0x5438c846301fe 0x2162045c00f0dee) (w 0x281c250821901c2 0x474214808b015b 0x28c41bb82e101ea 0x179c2f487491172)) (q (w 0x3c37b8599002a 0x2ce03487470cd2 0x154c25e83650945 0x78416d80f901c2) (w 0xa3455d8121043a 0x1a43a380b3038a 0x5433485e70bd2 0x1a62cc800f0dee)))) (q (q (q (w 0x2aec28b89d30431 0x22e433481010116 0x1c3a059c00f0dee 0x227c11d40bb8a3e) (w 0x146456c815d0e12 0x65c1b084e90a2e 0x10430b86350c26 0x22e400a871905c2)) (q (w 0x118c05d8a430206 0x1bdc03485030712 0xd8427440dd801e 0x145c30a8633032e) (w 0x5406e808b0166 0x140c05d81031172 0x22e00786f700d2 0x18cc0cb89f109d1))) (q (q (w 0x28b410e40b38c2a 0x37600786f7051a 0x1c2206fc3630205 0x129408a8551109e) (w 0xa5c28c811d0e8e 0x37c10c80950166 0x140c05d808b01ba 0x19a445c80690206)) (q (w 0x1a600786f7002a 0x2aec10e859f1459 0x19a4086408b851a 0x164c00786f71172) (w 0x5438c85130f12 0x16e424a800f0dee 0x2f7a04ac01700d2 0x1cca059c00d0886)))))))) (q (q (q (q (q (q (q (w 0x16e404a80b309d6 0x5438c86691172 0x3c37b8069092a 0x6438f400f802e) (w 0x247c1458052802b 0x11b200bc37f05b6 0x2411040958b6e 0xacc16a40b3800e)) (q (w 0x102c00740bb823a 0x11c0b4828f01bb 0x11c06e40df84b2 0x16dc085809481c3) (w 0x2c02788b4812b 0x37c04a80e0809f 0x13c00940df82be 0x10340bd81c8809f))) (q (q (w 0xaf41ff82490622 0x157c0d680d5129a 0x144c3c4814f116a 0x3a404a854a81ab) (w 0x6b40d482bd03b6 0x11c06a88b501e6 0x1054216800b01be 0x2372005c013009e)) (q (w 0x2e023800b078a 0x4a013c5b7004d 0x60c40f400b8016 0x9c04a81330a7e) (w 0xafc00585b70eda 0x84406b402781ba 0x2c2b580270016 0x9e2148ab08017)))) (q (q (q (w 0x13aa027cac901b9 0x163a027c04f0b6e 0x6b400781db030a 0x55a04ac04f008e) (w 0x30c08585b7004e 0x1da44a6842b01d6 0x12b40d680950f12 0x4c02780470016)) (q (w 0x2c2c180188017 0x64065800300d2 0x484089400b8016 0x6603084288027) (w 0x6a001c00300d1 0x1d4209401b8016 0xad45788c80804f 0x16a44ac4047981a))) (q (q (w 0x79c266404f976a 0x1a600584e080c3 0x137a04ac00b09c9 0x2c3aa40c38016) (w 0x35600585b88197 0x98206ec00b04c5 0x2c59940df8016 0x3a60058cbe81c3)) (q (w 0x107207cc00b1805 0x2c1e440ff8016 0x562be80148017 0x35a065c5790195) (w 0x117406440d7842a 0x406254827a8193 0xfa2081c25502a5 0xb740c440098012))))) (q (q (q (q (w 0x1e003807a821b 0x10ca03dc90b0179 0x26c08740bd8422 0x1462b180508137) (w 0x5d2087cb2305d1 0xf0400740238046 0x4561e1800e8227 0x3a099c355001d)) (q (w 0xd5c007414f88fe 0x55e241800e82a7 0x3a0acc459001d 0x31c007415f88aa) (w 0x3e22d800e818f 0xf120bac42106b1 0x108406841798842 0x33621080cc81a3))) (q (q (w 0x1182067c421019d 0x94011417b8842 0x155c1b3855a8047 0x60e42a8002804b) (w 0xedc25289bd0025 0x119c2248056830b 0x2acc40584a708d6 0x26dc194832506d6)) (q (w 0xedc2ad81fd0376 0x656224837e8313 0x33920cbc4a7106e 0x65c009812306d6) (w 0x61423582cd0ba2 0x156c0fe81890602 0x6261db89b70aaa 0x1f4a02dc0f300b5)))) (q (q (q (w 0x71405740f38a5a 0x18aa0cfc297032f 0x4420d2c30d063a 0x104440e88ed0882) (w 0x11140ef41118192 0x140437a81110de6 0xe141bb830b17f6 0xbf40c186f90006)) (q (w 0x9f40e28a308223 0x694318862900e2 0xf2c175812d061a 0x22d2038c3f5088a) (w 0x6ae37981a58f06 0x60c37c865d00e2 0x160c37786f10222 0x8f437641118006))) (q (q (w 0x1bbc2da8ad90542 0x3620d7c0030b06 0x9e42fe863500ca 0xbc40968463067e) (w 0x11140d783cb05d6 0x148c0d286f307ea 0x44425e82570a2e 0x139c37c859915be)) (q (w 0xc2c186ef0306 0x4b44488058835f 0x69437983f5088a 0x1be429285230006) (w 0xc7419f40598306 0xc241fa812d13fa 0x153404741b795de 0x188c0a184b10a1e)))))) (q (q (q (q (q (w 0x1494291833f052e 0x3dc07e880c811f 0x2bbc18481b7011e 0x1bbc37c865d00b2) (w 0xc0a02cc0030b06 0xfd41e582eb036a 0x1bb437984c10472 0x2b6416681a50222)) (q (w 0x118c23584650846 0x1974291852500b2 0x160c37781830df2 0x21b437640598006) (w 0x544088846502ce 0x1be432e84bf097a 0x3f600185830dde 0x22407e851700b1))) (q (q (w 0x2bc40d54059835e 0x160c3778059138e 0x1660c186f90006 0x6141dd811d033d) (w 0x65a07ec3b71016 0x17cc3184111953e 0x2d2203ec30f00fa 0xf941dc840303ca)) (q (w 0x26f42cc8aef05fe 0x110c1db83bb0006 0x50e405811d114a 0x100a0c1c9f31015) (w 0x61605785e303fa 0x12a429a8905060d 0x271c379419780b2 0xbec0c28501032e)))) (q (q (q (w 0x139c0c1846b08ce 0x16425c80030b32 0xf54111808c8307 0x23628385050242) (w 0x178a0c2c4470329 0x21520cac3f70a3a 0x6520c1c0030306 0x1bd20cac3b70776)) (q (w 0x14d45de84cd008a 0x60c37880030952 0x116001885500b2 0xbec0b8cb9302e1) (w 0x60c378804509b6 0x136c0b8419780b2 0x1640c186f1008a 0x112406d80e482e3))) (q (q (w 0x88c03180670242 0xed4187862b063a 0x18e5778adf075e 0x26dc0e283930a61) (w 0x2bbc03183bb11a6 0x12c4280817680c7 0x54457580631616 0x1bec254853515fa)) (q (w 0x1bd457782fd0afe 0x136c36c819702e2 0xc0c186f1008a 0x11602c84b90cba) (w 0x314a02cc7b30a85 0x1645d6803b0262 0x13e4105856500f6 0x140401dc4a90a6a))))) (q (q (q (q (w 0x242c5d14059808a 0x12440bc800280c7 0x2dac09d40db80c6 0x232c2cb80a1044a) (w 0x12441258c530522 0x140406d84ab02de 0x114105806300b2 0x18c15f849a80c7)) (q (w 0x3c466f405980b2 0x4ac0d183530072 0x23742af82bb09ee 0x2ed410585b5175a) (w 0x49c067801880c7 0x4c427e8175006a 0x28c09481a1095a 0x14ec21485a715ce))) (q (q (w 0x10ec105800300c6 0x36e1df88dc80c7 0x2b6424d406380c6 0x3c6281807e81cb) (w 0x39209dc1491939 0x3965da850100c6 0x5c64aa89c70685 0x140c3a780710979)) (q (w 0x25543e88171063e 0x12d419084a682ef 0x4f429c84bd01e2 0x4ec22183d70466) (w 0x82c01b829b19be 0x29c2078c3430a02 0xa041ec84390a06 0x24ac66f85970706)))) (q (q (q (w 0x5dc43088ed01e2 0xe141d2839b0742 0x18c07285170a8e 0x2ed41f385010006) (w 0x318a072c059008a 0x3c6024804d0a7a 0x110c49581b1016d 0x49413840b787ba)) (q (w 0x2dc17b80370272 0x259c0b8839101e6 0xd3c2b283430fa2 0x94c1fd8401080a) (w 0xc2da846302d6 0x7c03481d70416 0x140407882c5171a 0x7bc4a5849a806f))) (q (q (w 0x39416280f1006e 0xde02c8501008a 0x1d3c369830903b9 0x1f44281850f0a1a) (w 0x2da42328adf15de 0x16602c80370006 0x14a05bc57f0e9d 0x10a029c121023a)) (q (w 0x28c07f4043889e 0x55c0a783bc8147 0x1e43fe88a881cb 0x1f943ea80c481e7) (w 0xc12062c2951296 0x56401c41258256 0x3ae07580cd0296 0x13da09cc2f90389))))))) (q (q (q (q (q (q (w 0x31c215413b82a6 0x13dc0998038818f 0x12a429b813a8267 0x51629481448277) (w 0x29ac0858bc31179 0x163c140815b0332 0x44c2cc80d50b26 0x165a089c57b02be)) (q (w 0xe449583df01da 0x16a42d28c6881db 0x874022414f976a 0x165c66f806b0502) (w 0x54e1df80c907be 0x2ed4102819b029d 0x2160198084829f 0x3841a3803711ad))) (q (q (w 0x83c537814b003e 0x10f41048085042e 0x236c03484110192 0x2964696884081c3) (w 0x2140a38a6f193a 0xefc46d840901c2 0xce01980c90822 0x1b72042ca6f12ed)) (q (w 0xefc52389bf1182 0x1ac245843d0822 0x162c0a940e1808a 0x37c04280e103a6) (w 0x32420883bf029e 0x38628a80ec810b 0x53411980850065 0x32410780e114de)))) (q (q (q (w 0x15a042c3bf0822 0x11ac41b8449037e 0x1fc1fe84b50962 0xc0428c852501fa) (w 0xc9419587d10312 0x12c203fcbe7076e 0x1fe001807f0686 0xb82076cabb0461)) (q (w 0x148c3e9414788d6 0x53e0b08470829b 0x54e1058565077e 0x55e01080c30325) (w 0x55c0c781651601 0x164a0adc0210186 0x37c4bb415f81aa 0x164c1df808502cb))) (q (q (w 0x2ed45db8d22810b 0x5ae21e819d17f6 0x25ea0b8c4ad005d 0x14d4030417789de) (w 0x52406f40618a86 0x2ed206fc233045e 0xcc09a85a503ee 0x2eb405281c7039a)) (q (w 0x10f418384110a2a 0x254a019c20b0192 0x2a052c0bd057e 0x165c68289cb0106) (w 0x60e06a802c817b 0x3a2031c0f100c5 0x63e28080f191ae 0x259a0c9c57b0035))))) (q (q (q (q (w 0x3c43c184650afe 0x57c2cb85010006 0x81c09a818c81e3 0x1340248a46826b) (w 0x5940a481348093 0x8425580c30092 0x83407883bf060e 0x12624d815f0b2e)) (q (w 0x5bc04a825508e1 0xe42026c55f00aa 0x11944b384af180a 0x1e0c02680c30206) (w 0x842808003031e 0x1363b88c9c8043 0x9142da85170235 0xd444d686e680ab))) (q (q (w 0x1caa061c11b119a 0x1544bb40f19656 0x3c406182fd081e 0x2e4c1df8463009a) (w 0xbf4061404d8a02 0x2e4c4b38055081e 0x1df41c84055877e 0x16a41fd825302a2)) (q (w 0x4f464e822d00aa 0xf7402689670966 0x841df8b931396 0x165c28080490416) (w 0x8605e815f0b26 0x126a024c14b0465 0xedc364404d81ae 0x1340104055930a)))) (q (q (q (w 0x24ac28980c0817b 0x57a010c0bd0042 0x1a450f404d809a 0x126107804880d3) (w 0x2bd43a040bd9256 0x1ac001857f0da6 0x126a060c04d0062 0x29602680c1014a)) (q (w 0x165c05280330109 0xce02680210b26 0x159400f84ab00d1 0x126a00fc20b1a7e) (w 0x7c060820f02d6 0x117414883db07ae 0x13401080331256 0xbd40248514803f))) (q (q (w 0x1262b180de8067 0x1242cb803307c5 0x8600f8021017a 0x4f410b80590965) (w 0x8400f820b0466 0x204119401f809a 0x1241f182e3041e 0x341404185970a02)) (q (w 0x6443684021803e 0x82019c71b0dce 0x3414280808313da 0x1c5a010c01f0b2e) (w 0x82024c6c7155a 0x1b5a00fc01f02ee 0x69c00f402191aa 0x842be88ba809b)))))) (q (q (q (q (q (w 0x7c14a82690502 0x1a615180488043 0x2acc36483ad0d99 0xb5410081230026) (w 0x4e3e889b105a6 0x4c040c3bf12f5 0x55c023401386be 0x29140058afd044e)) (q (w 0x13dc09581311472 0x2a40678019159e 0x49c0018295095a 0x134288802d053a) (w 0x7c537845d0042 0x48c16d81f90102 0x29bc026801312e2 0x4e00f82950502))) (q (q (w 0x11e16a81230689 0x224423c89290309 0xb6c03482c90e0e 0x11c4b881230fa2) (w 0x8400180130192 0x7c53782950502 0xa540c1849a8027 0x9540a74021803e)) (q (w 0x26c446a86c0808f 0x1e0c0be824c80d3 0xb8c00580e9044e 0x82c10b80590962) (w 0x26e436f400b8006 0x1e0c0198af10d92 0x14444bd84ad00c2 0x25403482a10016)))) (q (q (q (w 0xa5414087d1008e 0x840018a6f08ba 0x54a005c01f0026 0x6409f403384aa) (w 0x2b7c17e808901f2 0x1e0c01980cf15de 0x14444bd803b0abe 0x2c17a804d005a)) (q (w 0x49c0018a6f052a 0x7c0098021053a 0x22417280548017 0x73c113815b0a56) (w 0x1fc17183e300d6 0xdc06d8b93060e 0x8400583bf0192 0xa5410b80130416))) (q (q (w 0x2e00f8a6f08ba 0x13aa009c21d1179 0x44c065401981aa 0x66400cc01b0032) (w 0x5600d8019002a 0xbfc1f280f70119 0xc4de880b0286 0x48422488128033)) (q (w 0x2bbc4148018803f 0x66001801f15be 0x11dc1848139012d 0xb628685d48043) (w 0x15fc23288b50e81 0x9a019c0150006 0xde4288099011e 0xc2401b88dd0e05))))) (q (q (q (q (w 0x6439588b10e52 0xc1e38aef15be 0x1cfc19f81888077 0x112408e82231162) (w 0x1d044de88a51016 0x11445c803b0e4a 0x543e680030afe 0x2a5a01dc0330016)) (q (w 0x2aec090828d1596 0x11e0e2850d0122 0xafc0b680dd0499 0x22c4649870d0422) (w 0x2c0198adf0112 0x13600a80030afe 0x84415f8c510ac9 0x1d3c18480370096))) (q (q (w 0x2241f5831f078e 0x15fc01d803315be 0x13400587cd0006 0x27f44034055802a) (w 0x14340e2800505f2 0xdc00888c1012e 0x1141e3801f1172 0x11dc3e68adf063e)) (q (w 0x5400183eb0612 0xcc01d8c950016 0x4744064005809a 0xfac184808f03aa) (w 0x15446e80048023 0xc9c1c38288800b 0x48c08f84a5015a 0x77c1da80528077)))) (q (q (q (w 0x96a026c4a1093e 0xec25284bd0aa2 0x1d4366804d0246 0x140407d403b8cce) (w 0xec46e870680ab 0x22e459b88b10e7e 0x1140018033000a 0x652002c0150016)) (q (w 0x1d82019c9670a06 0x16d41508abb0a4a 0x2dc0c485170a32 0xcc231846b08ce) (w 0x1f4445c807f05da 0x5402280031106 0xc45a889b0016 0x11245444033802a))) (q (q (w 0x38410a816a8077 0x694064881d0822 0x5400283e70066 0xce1118146800b) (w 0xca01dc03b094a 0x14c25384a50892 0x119400c889a8067 0x5400187830fa2)) (q (w 0x2542664059800a 0x18657e853502c6 0x5440b388330e05 0x643948011097e) (w 0x2245778465078e 0x1840018adf0fa2 0xc3c18aef05fa 0x16400a85630abe))))))))) (q (q (q (q (q (q (q (w 0x5bc0bf4019800a 0xc42bf8c9280b3 0x16400184650006 0xbf456f8089072e) (w 0xda018c00315de 0x11942bf874f0612 0xa6427980cc806f 0x94c098895304fe)) (q (w 0x12a030c003057e 0xf1c0188061006e 0x6418f85630abe 0x2b7c3e8808915de) (w 0xefc3c180150006 0x4342584031800a 0x11945778425088e 0xd242158385016a))) (q (q (w 0x1edc14c8bfb0a02 0x14d4567893b0352 0x6b400183c70972 0x12c41b18374806f) (w 0xd3464a404b820e 0x2b7c23288510132 0x14c14081e080c3 0x25c28080550b2e)) (q (w 0x11dc008830913a6 0x119456f80610e16 0xc7c06b83c71172 0xdc3e880450006) (w 0x6418f8783077e 0x1401880150abe 0x1e0c0018aef0016 0x37200cc015000a)))) (q (q (q (w 0x424129824d02c2 0xafc0aa8c470852 0x158c00a80190016 0x2b7a002c031000a) (w 0x16200cc0750136 0x2b7c17e80890396 0x84c255800315de 0xde002849a8063)) (q (w 0x13fc01a839d02e9 0xc09b8b7b159e 0xd63c784a90a6a 0xc2c180490e01) (w 0xd2024c005002a 0xdc00a8049077e 0x160c0188716806b 0x1401a8b930006))) (q (q (w 0x5340194031802a 0x13fa016c3b7005a 0x159409b80511102 0x5d420883bf095a) (w 0xd621e80030192 0x1d401a802d0e25 0xc2c187010e36 0x12401b87d11172)) (q (w 0x2c0188015008a 0x2bc40104035800a 0x11945778adf003e 0x149401640218e2e) (w 0x110c06c402d8312 0x18cc1408597046a 0x71410e85010a1a 0x403389fd012e))))) (q (q (q (q (w 0x2b7c00f8af108ee 0xf1c38b802108ca 0x166438d88b901b6 0xd424d84e70fa2) (w 0xc02280050062 0xc2c1800b002a 0x1da40994001802a 0x7141998222800b)) (q (w 0x4bc0d682748017 0x155a00ac02f1276 0x8614b837f038a 0x9ba017c2950231) (w 0xa540178015035a 0x1bea00ac4a9041a 0x2a12017c579007e 0x11ea018c6e10526))) (q (q (w 0x17a01ac297014e 0x7f40f08a9f004a 0x71443140258562 0xde17082970446) (w 0x88201fc31512d1 0x12603c8a4b017e 0x14600d800112c9 0xf9202ac29502bd)) (q (w 0x267c50a88f508de 0x1661a58b2319e2 0xc7c3e883791a1d 0x22f4017817300b2) (w 0x140402a80598036 0x50405c405f80a2 0x86c54582b70132 0x272030c46f0166)))) (q (q (q (w 0x71400985f500e6 0x24f450a804900c2 0x12e402c8b690176 0xa0400d88bd0166) (w 0x35402f80a10b2a 0x2254119401380a2 0xe40e8881d041a 0x110c028850100b2)) (q (w 0x56440e85910026 0x4e06a8013001e 0x4a024c2950b21 0xde436940138326) (w 0x5cc591857900da 0xbc4b2801b117a 0x454248402f8036 0xbc02a838102f6))) (q (q (w 0x4c0008501126a 0x140c07986d28027 0x1244b2802f1882 0x35400d80010026) (w 0x11bc04340138936 0x1442bc87410e9e 0xbe00d80130fa2 0xe41e6806b0c85)) (q (w 0x114c0af83810886 0x35414a820d0092 0xb6424c83ca8073 0x200423a837f0366) (w 0xc9c03b404993be 0x12415982b10b3e 0x285403683d30c56 0x12f44e980390df6)))))) (q (q (q (q (q (w 0x15e43a784bf0046 0x1f4401783e700a2 0x126c00d80131886 0x714014804a8027) (w 0x51414b80d30016 0xabc2bd8851000a 0xcdc29485270cca 0x145c237857d0e2a)) (q (w 0x1414c80c68017 0x14a4293866501fa 0x1628b833708de 0x14342a680530949) (w 0x1bcc14988b90966 0x1439181bd00de 0x15f438a800b0e0a 0x1994254873108de))) (q (q (w 0x1629485270a2e 0x104309815d1515 0x149c1db89ad07de 0x54018400b8a52) (w 0x15f441c81510e2a 0x6c0008315007e 0x2a00ac0130952 0xfbc14b81110a9e)) (q (w 0xabc00a87231846 0x149c28b86650972 0x35400980050a52 0x2352005c0010036) (w 0xec22885a101c6 0x48c47383b31016 0x18ec4b486cb05fa 0x1b84100814502d2)))) (q (q (q (w 0xedc4d680af07de 0x14a429385170cca 0xa618a8876802b 0x129c2d080e305ad) (w 0x153c18d80530776 0x541f7850f0a1a 0x199401487231846 0x5629485270a2e)) (q (w 0x1c12014c1c10dc1 0x6c002800b002a 0x16000801301aa 0x2aec00b837f022d) (w 0x11d403786f313a6 0x199415789c31002 0x22e404582228017 0x274c1d786f305c2))) (q (q (w 0x168c03b806f0562 0x1994398846f08fa 0x22240148434802b 0x39405183bc802f) (w 0x5c2808a8d0276 0x1c1400a857b022a 0x40028cc90016 0x4c25480d50036)) (q (w 0x5645378962800b 0x129a00bc989001e 0x2032014c053065a 0x267c2598abf00a6) (w 0x166c2ce85290a4e 0x1f44014402f9646 0x14342a683ef028a 0x14a4293802f0a1e))))) (q (q (q (q (w 0x1da017c0050036 0xee2398039875e 0x167c020c37f145d 0x11d417d80498116) (w 0x82025c9d30fba 0x168c58f82b30562 0xec4e987dd0096 0x35400d857b002e)) (q (w 0xbc002803b8026 0x10650a80408097 0xb640448b7f06fd 0x118c36189f301fe) (w 0x11cc020847508e6 0x15ec08a859f08ea 0xebc010404193a6 0x1dc58f82b30562))) (q (q (w 0x1f4402080218b46 0x42bd801713a6 0x1400980d50036 0x1ba002c04b005e) (w 0x258a00bc01301aa 0x42c0078159103a 0x14842bd857d0e36 0x6c009800501aa)) (q (w 0xbe0d984b0801f 0x2c41bf883100ad 0x22436581230b82 0x118c2398475081e) (w 0xacc01c80348083 0xbf4020852f0b46 0x22e425f87ff022a 0x1bcc00a800b13a6)))) (q (q (q (w 0x2e2bd87d10e6a 0xa431883b719dd 0x9401b82e104fa 0x1be425f87ff0046) (w 0x11cc4e9857d0fa2 0x11cc23a804908ea 0xf9c01089d30fa2 0x2c3e889d30076)) (q (w 0x1400b80d5001e 0x16000801b0026 0x4ac07582c31295 0x49425985010142) (w 0xfd4035885f027a 0x126c2bf82950e6e 0x2e00280030002 0x1400082bf0189))) (q (q (w 0x1e54365400f8416 0x14001873108ca 0x39c21540138002 0x5614a81010252) (w 0x1d419c802b0011 0xe1400a87350966 0x28dc2da83bd0542 0x62c2148217009e)) (q (w 0x111c2248665041a 0x262400080050006 0x140414a800b1a0a 0x2600984430142) (w 0x4e00181790f1d 0x4c39a8011004d 0x21444528adf0132 0x1994001873108ca))))))) (q (q (q (q (q (w 0x1da402d40138e0a 0x28dc1de878f002a 0x62c21482c1009e 0x2a7a00ac295041a) (w 0x14340e280330aa6 0x11ac14b860309e2 0x1d419c804d0056 0x16d415080150e6a)) (q (w 0x10a410b82c1009e 0x199414a820d0316 0x2c001800903be 0x240098001000a) (w 0x2c10680010e0a 0x11140014009800a 0x5c2009c009000a 0x4f4259850100b6))) (q (q (w 0xa541e6806b10be 0x24002800b0026 0xb9c1bf82d88013 0x27c0f881230086) (w 0x4e0da84bd0982 0x111400ac4270005 0x2400280030002 0x7c04c807c802f)) (q (w 0xe645568aef15be 0xbac1e6879903be 0x6dc013401b8796 0x1c5c2328adf0132) (w 0x4b43ee801b0b06 0xaac06980568037 0x8ec567889715d6 0x136c0a881310dba)))) (q (q (q (w 0x160c3898bbd007e 0x77c25485350006 0xc09681810f32 0x118c06c4021800a) (w 0x145c15080650b6a 0x4c2c185fd0c6a 0x1c41708279097a 0x840ef824700ea)) (q (w 0x139c2cc801b07ce 0xf343ee81810f32 0xc1e582eb025a 0x1400184c9000a) (w 0x85c0008017002a 0x2600480050016 0xc004800f084d 0x1114009c001000a))) (q (q (w 0x1b1a00ac0050006 0x160c1e687170156 0xc00a8009001e 0x17200bc013000a) (w 0x8cc0948ae701a2 0x18c2c485870ed2 0xf3403580170876 0x2c00180150026)) (q (w 0x24007820b000a 0x2e23381468013 0x1400180011289 0x111410f83cc801f) (w 0x14001800f0afe 0xbfc07e400f8012 0x8ec26d82ab0e46 0x2bf426681510062))))) (q (q (q (q (w 0xc2328aef05fa 0x22ba009c4a90a6a 0x1e7425481050a12 0x61c45740158a6a) (w 0x541508bc114a6 0x1c5400987310f3a 0x1f3400187050b06 0x1a009c4a90a6a)) (q (w 0xfd40c082eb1172 0xc02284450796 0x2bba009c013000f 0xb4407640158032) (w 0xcfc2ad84a5059e 0x12f200bc223064e 0xcc2a88553005e 0x5400b803d109e))) (q (q (w 0xdb421182190c52 0x5645c802d00ea 0xb3c16881b50439 0x11c253855d021e) (w 0x11ac0058297064e 0x22e400a81df009a 0x18b40d9400b80ea 0x154c16684bd0962)) (q (w 0xb6c0ef82ad0aa2 0x7c55d828d094e 0x2c03a81210892 0x1c1439a88b9005a) (w 0x22e4222800c8017 0xc3e680130016 0x14000800f008a 0x2514001400b8012)))) (q (q (q (w 0x5440b48030801b 0x2bbc03d8730801f 0x340078afd05fa 0x400480050006) (w 0x24003400d8016 0x360068007800a 0x12fc0a8886d084d 0x119456f80110112)) (q (w 0x3e39a86650006 0x48c05881730039 0x94c04486cb01ba 0xcfc25f8151051e) (w 0x4615f82110b9e 0x274c40e851701dd 0x10a40aa401386be 0x4c111801101ea))) (q (q (w 0x3c3988945084e 0x199439a88b9005a 0x114005800d0006 0x3e00080050012) (w 0x78423585830125 0x2aec14684a103be 0x166400781210892 0x8dc00280450006)) (w 0x3439a80090016 0x70002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h56 h58 h59 h61 h64 h76 h81 h114 h122 h123 h126 h188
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
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2107574 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u56 (R u32 Z1178 32) 56),Z2209,Z3446⟩,⟨Z446,Z1481,Z2420,Z3959⟩,⟨(R u7 Z706 7),Z1752,Z2753,Z4063⟩,⟨Z985,(R u70 Z1951 70),(R u61 (R u57 Z3123 57) 61),Z985⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z1295 u28 28) u58 58) u154 154),Z2276,Z3632⟩,⟨Z500,Z1534,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3991⟩,⟨(R u48 (R u32 Z755 32) 48),Z1800,(R u56 Z2811 56),Z4089⟩,⟨(R u81 Z1035 81),(R u71 Z2000 71),Z3231,(R u81 Z1035 81)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1347 u28 28) u59 59) u155 155),(R Z2328 u125 125),Z3820⟩,⟨(R Z604 u5 5),Z1575,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R Z4015 u76 76)⟩,⟨(R u50 Z860 50),Z1848,Z2850,Z4127⟩,⟨(R u6 Z1077 6),(R u121 Z2096 121),Z3320,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1426 u76 76) u96 96),(R Z2377 u112 112),Z3911⟩,⟨(R u6 Z651 6),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R Z2695 u114 114) u120 120),Z4037⟩,⟨(R u81 Z926 81),(R u6 Z1912 6),(R u121 Z2943 121),(R u81 Z926 81)⟩,⟨(R u7 Z1127 7),(R Z2167 u122 122),Z3382,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1215 u96 96) u120 120),(R Z2219 u123 123),Z3495⟩,⟨Z474,Z1487,Z2425,Z3973⟩,⟨(R u71 Z723 71),Z1760,(R u50 Z2759 50),Z4068⟩,⟨Z998,(R u7 Z1967 7),(R u126 Z3199 126),Z998⟩⟩,⟨⟨(R u6 Z263 6),Z1309,Z2306,Z3642⟩,⟨(R (R (R Z524 u67 67) u73 73) u76 76),(R u32 Z1538 32),(R u121 Z2525 121),Z3995⟩,⟨(R u81 (R u65 Z821 65) 81),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u56 Z2815 56),Z4107⟩,⟨(R u81 Z1043 81),Z2005,Z3247,(R u81 Z1043 81)⟩⟩,⟨⟨(R u71 Z311 71),Z1365,(R u48 Z2333 48),Z3854⟩,⟨Z622,(R Z1581 u96 96),Z2630,(R Z4020 u76 76)⟩,⟨(R u81 Z873 81),Z1852,(R Z2856 u120 120),Z4135⟩,⟨(R u70 Z1095 70),Z2135,Z3326,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R (R Z1449 u25 25) u157 157),(R u48 Z2385 48),Z3921⟩,⟨(R u70 Z667 70),(R u50 Z1699 50),(R (R Z2723 u49 49) u181 181),Z4043⟩,⟨Z933,(R u6 Z1923 6),Z3095,Z933⟩,⟨(R u71 Z1146 71),Z2188,Z3388,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1255 121),Z2251,Z3501⟩,⟨Z481,Z1512,(R Z2431 u112 112),Z3981⟩,⟨(R u71 Z730 71),Z1777,(R u126 Z2787 126),Z4076⟩,⟨Z1002,(R u7 Z1977 7),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z1002⟩⟩,⟨⟨(R u70 Z273 70),(R Z1319 u122 122),Z2313,Z3651⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u32 Z1543 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4003⟩,⟨(R u81 (R u65 Z830 65) 81),Z1829,Z2824,Z4113⟩,⟨Z1057,(R u48 Z2022 48),(R (R Z3260 u123 123) u125 125),Z1057⟩⟩,⟨⟨Z315,(R Z1373 u123 123),(R Z2354 u62 62),Z3868⟩,⟨(R (R Z632 u69 69) u73 73),(R u32 Z1601 32),(R Z2644 u123 123),(R Z4026 u76 76)⟩,⟨Z898,Z1880,(R u56 Z2869 56),Z4155⟩,⟨(R u70 Z1102 70),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3353,(R u70 Z1102 70)⟩⟩,⟨⟨Z428,Z1462,(R u48 Z2389 48),Z3937⟩,⟨(R u70 Z679 70),(R u50 Z1710 50),Z2736,Z4051⟩,⟨Z942,(R u70 Z1935 70),(R (R Z3099 u122 122) u123 123),Z942⟩,⟨(R u71 Z1153 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3415,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨Z162,Z1286,(R (R Z2271 u76 76) u112 112),Z3524⟩,⟨Z490,(R u126 Z1517 126),(R u48 Z2439 48),Z3985⟩,⟨(R u32 Z745 32),(R (R Z1794 u67 67) u97 97),(R u56 Z2807 56),Z4081⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z1993 71),Z3211,(R (R Z1027 u5 5) u17 17)⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1339,(R Z2323 u125 125),Z3670⟩,⟨Z583,Z1560,Z2594,Z4009⟩,⟨(R u81 (R u65 Z837 65) 81),Z1834,Z2845,Z4120⟩,⟨(R u6 Z1071 6),(R (R Z2061 u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1410,(R u126 Z2363 126),(R Z3903 u76 76)⟩,⟨(R u6 Z644 6),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2682,Z4032⟩,⟨Z916,(R (R Z1900 u69 69) u97 97),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4166⟩,⟨(R u7 Z1113 7),Z2158,Z3375,(R u7 Z1113 7)⟩⟩,⟨⟨Z437,(R Z1477 u125 125),Z2395,Z3949⟩,⟨(R u7 Z694 7),(R (R (R Z1743 u66 66) u97 97) u114 114),(R Z2748 u125 125),Z4057⟩,⟨Z963,(R u70 Z1944 70),(R u61 (R u57 Z3116 57) 61),Z963⟩,⟨Z1163,Z2201,Z3425,Z1163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u56 (R u32 Z1181 32) 56),Z2211,Z3488⟩,⟨Z466,(R u32 Z1482 32),Z2421,Z3961⟩,⟨(R Z709 u143 143),Z1754,(R u56 (R u50 Z2754 50) 56),Z4065⟩,⟨Z986,Z1952,(R u61 (R u57 Z3124 57) 61),Z986⟩⟩,⟨⟨(R u6 Z259 6),Z1297,(R u61 Z2279 61),Z3633⟩,⟨Z519,(R u32 Z1535 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3992⟩,⟨(R u48 (R u32 Z758 32) 48),Z1803,(R u56 Z2812 56),Z4102⟩,⟨(R u81 Z1037 81),(R u71 Z2002 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u81 Z1037 81)⟩⟩,⟨⟨(R u71 Z301 71),Z1353,Z2329,Z3823⟩,⟨Z609,Z1576,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4016 u76 76)⟩,⟨(R u50 Z863 50),Z1849,(R Z2853 u120 120),Z4129⟩,⟨(R u70 Z1089 70),(R u121 Z2102 121),Z3321,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1427 u76 76) u96 96),Z2382,Z3915⟩,⟨(R u6 Z653 6),Z1693,(R (R Z2696 u114 114) u120 120),Z4038⟩,⟨(R u81 Z928 81),(R u6 Z1918 6),(R u121 Z2944 121),(R u81 Z928 81)⟩,⟨(R u7 Z1129 7),(R Z2168 u122 122),Z3384,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z1246 121),(R Z2220 u123 123),Z3496⟩,⟨Z477,(R u32 Z1492 32),Z2427,Z3977⟩,⟨(R u71 Z726 71),Z1763,(R u50 Z2760 50),Z4071⟩,⟨Z999,(R u7 Z1971 7),(R u126 Z3200 126),Z999⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1312,Z2307,Z3644⟩,⟨Z528,(R u32 Z1539 32),(R u121 (R u81 Z2529 81) 121),Z3996⟩,⟨(R u81 (R u65 Z824 65) 81),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2817,Z4108⟩,⟨Z1045,Z2011,Z3257,Z1045⟩⟩,⟨⟨(R u71 Z312 71),(R Z1370 u123 123),Z2334,Z3865⟩,⟨(R (R Z627 u69 69) u73 73),(R Z1584 u96 96),Z2639,(R Z4021 u76 76)⟩,⟨(R u81 Z876 81),(R Z1874 u5 5),(R Z2857 u120 120),Z4137⟩,⟨(R u70 Z1097 70),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3327,(R u70 Z1097 70)⟩⟩,⟨⟨Z421,Z1456,(R u48 Z2386 48),Z3927⟩,⟨(R u70 Z668 70),(R u50 Z1701 50),Z2729,Z4047⟩,⟨(R u81 Z935 81),(R u6 Z1924 6),Z3096,(R u81 Z935 81)⟩,⟨(R u71 Z1148 71),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3390,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 (R u81 Z1257 81) 121),Z2252,Z3505⟩,⟨Z484,Z1513,(R Z2432 u112 112),Z3982⟩,⟨(R u71 Z732 71),Z1778,(R u126 Z2788 126),Z4078⟩,⟨Z1003,(R u7 Z1978 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z1003⟩⟩,⟨⟨(R u70 Z277 70),(R Z1320 u122 122),Z2315,Z3661⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u32 Z1544 32),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4004⟩,⟨(R u81 (R u65 Z832 65) 81),Z1830,Z2832,Z4114⟩,⟨(R u6 Z1060 6),(R u56 Z2023 56),(R Z3261 u125 125),(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1374 u123 123),Z2360,Z3870⟩,⟨Z633,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),(R Z4027 u76 76)⟩,⟨Z903,Z1881,(R u56 Z2875 56),Z4157⟩,⟨(R u70 Z1103 70),Z2150,Z3359,(R u70 Z1103 70)⟩⟩,⟨⟨Z431,Z1466,(R u48 Z2390 48),Z3940⟩,⟨Z682,Z1715,Z2738,Z4052⟩,⟨Z951,(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123),Z951⟩,⟨(R u71 Z1155 71),Z2197,Z3420,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R (R Z2272 u76 76) u112 112),Z3602⟩,⟨Z493,(R u126 Z1525 126),(R u48 Z2444 48),Z3986⟩,⟨(R u48 Z746 48),(R (R Z1795 u67 67) u97 97),(R u56 Z2808 56),Z4084⟩,⟨(R u81 Z1031 81),(R u71 Z1994 71),(R u61 Z3225 61),(R u81 Z1031 81)⟩⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),(R Z2325 u125 125),Z3743⟩,⟨Z586,Z1571,Z2613,Z4010⟩,⟨(R u81 Z840 81),Z1839,Z2846,Z4122⟩,⟨(R u6 Z1073 6),(R (R Z2062 u112 112) u120 120),Z3317,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1416,(R u126 Z2365 126),Z3905⟩,⟨(R u6 Z647 6),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2683,Z4033⟩,⟨(R Z919 u17 17),(R (R Z1901 u69 69) u97 97),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z919 u17 17)⟩,⟨(R u7 Z1116 7),Z2161,Z3376,(R u7 Z1116 7)⟩⟩,⟨⟨Z440,(R Z1478 u125 125),Z2399,Z3951⟩,⟨(R u7 Z695 7),(R (R (R Z1744 u66 66) u97 97) u114 114),(R Z2750 u125 125),Z4058⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u70 Z1947 70),(R u61 (R u57 Z3117 57) 61),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1168 32),Z2203,Z3427,(R u32 Z1168 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1190,Z2214,Z3489⟩,⟨(R (R (R Z468 u66 66) u73 73) u76 76),(R u32 Z1483 32),Z2422,Z3967⟩,⟨(R u71 Z717 71),Z1757,(R u56 Z2756 56),Z4066⟩,⟨Z992,Z1958,(R (R u61 Z3129 61) u62 62),Z992⟩⟩,⟨⟨(R u6 Z261 6),Z1306,(R (R Z2298 u41 41) u173 173),Z3639⟩,⟨(R (R (R Z521 u67 67) u73 73) u76 76),(R u32 Z1536 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3993⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u56 Z2813 56),Z4103⟩,⟨Z1039,(R u71 Z2003 71),Z3245,Z1039⟩⟩,⟨⟨(R u71 Z302 71),Z1354,(R u48 Z2330 48),Z3824⟩,⟨Z610,Z1578,Z2626,(R Z4017 u76 76)⟩,⟨(R Z866 u17 17),Z1850,(R Z2854 u120 120),Z4131⟩,⟨(R u70 Z1091 70),(R (R Z2112 u73 73) u97 97),Z3322,(R u70 Z1091 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1428,(R u48 Z2383 48),Z3917⟩,⟨(R Z656 u142 142),(R u50 Z1696 50),(R (R Z2699 u114 114) u120 120),Z4039⟩,⟨Z929,(R u6 Z1920 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z929⟩,⟨(R u7 Z1130 7),(R Z2169 u122 122),Z3385,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1249 121),(R Z2221 u123 123),Z3498⟩,⟨Z478,(R u32 Z1493 32),(R Z2429 u112 112),(R Z3979 u76 76)⟩,⟨(R u71 Z727 71),Z1768,(R u56 (R u50 Z2765 50) 56),Z4072⟩,⟨Z1000,(R u7 Z1973 7),(R u126 Z3204 126),Z1000⟩⟩,⟨⟨(R u70 Z271 70),(R Z1317 u122 122),Z2309,Z3645⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u32 Z1540 32),(R u121 (R u81 Z2532 81) 121),Z3997⟩,⟨(R u81 (R u65 Z826 65) 81),Z1827,Z2818,Z4110⟩,⟨(R u81 Z1048 81),(R u48 Z2016 48),(R (R Z3258 u123 123) u125 125),(R u81 Z1048 81)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1371 u123 123),(R u48 Z2340 48),Z3866⟩,⟨(R (R Z628 u69 69) u73 73),(R Z1585 u96 96),(R Z2641 u123 123),(R Z4022 u76 76)⟩,⟨Z882,(R Z1875 u5 5),(R u56 Z2862 56),Z4139⟩,⟨(R u70 Z1099 70),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3328,(R u70 Z1099 70)⟩⟩,⟨⟨Z424,Z1457,(R u48 Z2387 48),Z3929⟩,⟨(R u70 Z676 70),(R u50 Z1705 50),Z2730,Z4048⟩,⟨(R u81 Z937 81),(R u6 Z1925 6),Z3097,(R u81 Z937 81)⟩,⟨(R u71 Z1150 71),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3412,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨Z141,(R u121 (R u81 Z1260 81) 121),Z2257,Z3517⟩,⟨Z486,(R u126 Z1514 126),(R Z2433 u112 112),Z3983⟩,⟨Z735,Z1780,(R (R Z2802 u114 114) u120 120),Z4079⟩,⟨Z1004,(R u71 Z1988 71),(R u126 (R Z3208 u125 125) 126),Z1004⟩⟩,⟨⟨(R u70 Z278 70),(R Z1321 u122 122),Z2317,Z3663⟩,⟨Z580,Z1545,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4005⟩,⟨(R u81 (R u65 Z834 65) 81),Z1831,Z2843,Z4117⟩,⟨(R u6 Z1063 6),(R u56 (R u48 Z2025 48) 56),(R (R Z3263 u123 123) u125 125),(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1403,(R u126 Z2361 126),Z3871⟩,⟨(R u6 Z635 6),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R Z2646 u123 123),(R Z4029 u76 76)⟩,⟨Z905,Z1886,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4159⟩,⟨Z1105,Z2152,Z3372,Z1105⟩⟩,⟨⟨Z433,Z1468,(R u48 Z2392 48),(R Z3943 u76 76)⟩,⟨Z686,Z1730,Z2742,Z4053⟩,⟨Z952,(R u70 Z1940 70),(R (R Z3101 u122 122) u123 123),Z952⟩,⟨(R u71 Z1156 71),Z2198,Z3422,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u112 112),Z3611⟩,⟨Z495,(R u126 Z1526 126),(R u48 Z2450 48),Z3987⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1798 u67 67) u97 97),(R u56 Z2809 56),Z4085⟩,⟨Z1032,(R u71 Z1997 71),(R u61 Z3226 61),Z1032⟩⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),(R Z2326 u125 125),Z3746⟩,⟨(R Z601 u5 5),Z1572,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4013⟩,⟨Z845,Z1846,Z2847,Z4123⟩,⟨(R u6 Z1074 6),(R (R Z2063 u112 112) u120 120),Z3318,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1422 u76 76) u96 96),(R u126 Z2372 126),Z3907⟩,⟨(R u6 Z648 6),(R u1 Z1644 1),Z2693,Z4034⟩,⟨(R Z921 u17 17),(R (R Z1904 u69 69) u97 97),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z921 u17 17)⟩,⟨(R u7 Z1118 7),(R Z2164 u122 122),Z3378,(R u7 Z1118 7)⟩⟩,⟨⟨Z442,(R Z1479 u125 125),Z2401,Z3955⟩,⟨(R u7 Z703 7),Z1746,(R Z2751 u125 125),Z4060⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u70 Z1949 70),(R u61 (R u57 Z3118 57) 61),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2205,Z3443,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1213 u96 96) u120 120),(R Z2217 u123 123),Z3491⟩,⟨(R (R (R Z469 u66 66) u73 73) u76 76),(R u32 Z1484 32),Z2424,Z3969⟩,⟨(R u71 Z720 71),Z1758,(R u56 Z2757 56),Z4067⟩,⟨Z994,(R u7 Z1965 7),(R u126 Z3198 126),Z994⟩⟩,⟨⟨(R u6 Z262 6),Z1307,Z2304,Z3641⟩,⟨(R (R (R Z522 u67 67) u73 73) u76 76),(R u32 Z1537 32),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3994⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u56 Z2814 56),Z4104⟩,⟨(R u81 Z1041 81),(R u71 Z2004 71),Z3246,(R u81 Z1041 81)⟩⟩,⟨⟨(R u71 Z303 71),Z1360,(R u48 Z2331 48),Z3825⟩,⟨Z616,Z1579,Z2627,(R Z4018 u76 76)⟩,⟨(R u81 Z872 81),Z1851,(R Z2855 u120 120),Z4134⟩,⟨(R u70 Z1093 70),Z2117,Z3323,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z379 1),(R u61 Z1444 61),(R u48 Z2384 48),Z3919⟩,⟨(R u70 Z664 70),Z1698,Z2700,Z4042⟩,⟨Z931,(R u6 Z1921 6),Z3052,Z931⟩,⟨(R u71 Z1144 71),Z2170,Z3386,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 (R u81 Z1251 81) 121),(R Z2222 u123 123),Z3500⟩,⟨Z480,(R Z1506 u62 62),(R Z2430 u112 112),(R Z3980 u76 76)⟩,⟨(R u71 Z729 71),Z1769,(R u56 (R u50 Z2766 50) 56),Z4074⟩,⟨Z1001,(R u7 Z1976 7),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z1001⟩⟩,⟨⟨(R u70 Z272 70),(R Z1318 u122 122),Z2311,Z3649⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R u32 Z1541 32),(R u50 Z2560 50),Z3998⟩,⟨(R u81 (R u65 Z828 65) 81),Z1828,Z2819,Z4112⟩,⟨(R Z1054 u69 69),(R u56 (R u48 Z2019 48) 56),(R (R Z3259 u123 123) u125 125),(R Z1054 u69 69)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z1372 u123 123),(R u48 Z2342 48),Z3867⟩,⟨(R (R Z631 u69 69) u73 73),(R u32 Z1595 32),(R Z2642 u123 123),(R Z4023 u76 76)⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1876 u5 5),(R u56 Z2863 56),Z4153⟩,⟨(R u70 Z1100 70),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3352,(R u70 Z1100 70)⟩⟩,⟨⟨Z425,Z1460,(R u48 Z2388 48),Z3933⟩,⟨(R u70 Z677 70),(R u50 Z1707 50),Z2732,Z4049⟩,⟨(R u81 Z939 81),(R Z1926 u166 166),Z3098,(R u81 Z939 81)⟩,⟨(R u71 Z1152 71),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3413,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨Z161,Z1269,Z2263,Z3519⟩,⟨Z487,(R u126 Z1516 126),(R u48 Z2437 48),Z3984⟩,⟨Z739,Z1789,Z2806,Z4080⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z1991 71),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R (R Z1025 u5 5) u17 17)⟩⟩,⟨⟨(R u70 Z279 70),Z1322,Z2320,Z3668⟩,⟨Z581,Z1552,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4006⟩,⟨(R u81 (R u65 Z835 65) 81),Z1833,Z2844,Z4118⟩,⟨(R u6 Z1069 6),(R u56 (R u48 Z2028 48) 56),(R u126 Z3291 126),(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1405,Z2362,Z3900⟩,⟨(R u6 Z638 6),(R (R (R u32 Z1611 32) u64 64) u160 160),Z2681,(R Z4031 u76 76)⟩,⟨Z907,Z1892,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4161⟩,⟨Z1110,Z2156,Z3373,Z1110⟩⟩,⟨⟨Z434,(R Z1476 u125 125),Z2393,Z3947⟩,⟨(R u7 Z691 7),(R (R (R Z1742 u66 66) u97 97) u114 114),(R Z2747 u125 125),Z4054⟩,⟨Z954,(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123),Z954⟩,⟨Z1158,Z2200,Z3424,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u112 112),Z3613⟩,⟨Z496,(R Z1528 u96 96),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3988⟩,⟨(R u48 Z752 48),Z1799,(R u56 Z2810 56),Z4087⟩,⟨Z1034,(R u71 Z1999 71),(R u61 Z3227 61),Z1034⟩⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),(R Z2327 u125 125),Z3756⟩,⟨(R Z602 u5 5),Z1573,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4014⟩,⟨(R u50 Z858 50),Z1847,Z2849,Z4126⟩,⟨(R u6 Z1076 6),(R u121 Z2093 121),Z3319,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1424 u76 76) u96 96),(R u126 Z2374 126),Z3909⟩,⟨(R u6 Z650 6),(R u1 Z1647 1),(R (R Z2694 u114 114) u120 120),Z4036⟩,⟨(R u81 Z925 81),Z1905,(R u121 Z2942 121),(R u81 Z925 81)⟩,⟨(R u7 Z1120 7),(R Z2166 u122 122),Z3380,(R u7 Z1120 7)⟩⟩,⟨⟨Z443,(R Z1480 u125 125),Z2419,Z3957⟩,⟨(R u7 Z704 7),Z1751,(R Z2752 u125 125),Z4062⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u70 Z1950 70),(R u61 (R u57 Z3122 57) 61),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1174 32),Z2207,Z3445,(R u32 Z1174 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
