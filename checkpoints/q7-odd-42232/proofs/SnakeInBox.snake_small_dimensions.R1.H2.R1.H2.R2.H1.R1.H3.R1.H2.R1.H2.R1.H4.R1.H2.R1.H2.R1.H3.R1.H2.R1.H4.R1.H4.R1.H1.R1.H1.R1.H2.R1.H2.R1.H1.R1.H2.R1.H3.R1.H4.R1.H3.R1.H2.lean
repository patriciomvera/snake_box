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
private def s2107574 : Store4 := (node (node (node (node (node (lf 548883) (lf 97318323159184) (lf 999917878962176150) (lf 3227941)) (node (lf 47832446984211) (lf 846779546229620890) (lf 122610245099679) (lf 17046683655)) (node (lf 6375612447) (lf 14228717765) (lf 7315742797) (lf 117661166649416)) (node (lf 128105521160359) (lf 14832738507) (lf 17248919741) (lf 128105521160359))) (node (node (lf 368669) (lf 103916265447573) (lf 6376104027) (lf 3342661)) (node (lf 14563844233) (lf 12685058205) (lf 51683221176352) (lf 14630920282)) (node (lf 270367) (lf 127008023060679) (lf 7449927727) (lf 139652339056726)) (node (lf 15772000427) (lf 7449862223) (lf 141304358756543) (lf 15772000427))) (node (node (lf 1695889) (lf 105015777091735) (lf 1810525) (lf 3252619)) (node (lf 120407194837147) (lf 140200551866551) (lf 131407277777095) (lf 126455112319016)) (node (lf 3557105701) (lf 128107668906181) (lf 1144045712696787118) (lf 3557105701)) (node (lf 12684992683) (lf 663629) (lf 3326211) (lf 12684992683))) (node (node (lf 1812127763) (lf 136901614280873) (lf 995415378645057692) (lf 15435874309)) (node (lf 3394471143134332141588) (lf 4026925088) (lf 136355079848104) (lf 116560447045686)) (node (lf 12282306727) (lf 129207314784459) (lf 141303956185305) (lf 12282306727)) (node (lf 12819243183) (lf 121510330785941) (lf 3326223) (lf 12819243183)))) (node (node (node (lf 303109) (lf 12550856883) (lf 119311441764553) (lf 3211559)) (node (lf 12282224791) (lf 4094124077) (lf 140202699579551) (lf 12080783412)) (node (lf 3468267126628559306774) (lf 47834058006599) (lf 893005) (lf 136352864600136)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 17181802684) (lf 6789194545579406164104))) (node (node (lf 1417361) (lf 846777897163571348) (lf 122610379350171) (lf 3293511)) (node (lf 972865490509791368) (lf 4228341807) (lf 1892579) (lf 15704662122)) (node (lf 1400997) (lf 126458200178887) (lf 69826438291503) (lf 139652607492186)) (node (lf 129205167055019) (lf 16040730831) (lf 140754602934462) (lf 129205167055019))) (node (node (lf 113261375897744) (lf 855785096552530086) (lf 51133398294605) (lf 3219847)) (node (lf 119857371906203) (lf 140200551833759) (lf 1071984270166999238) (lf 100067638165556)) (node (lf 12148088997) (lf 8560262142083443769540) (lf 7449747505) (lf 12148088997)) (node (lf 12684992677) (lf 14430150867) (lf 3227913) (lf 12684992677))) (node (node (lf 46732801122323) (lf 1531963) (lf 8523604059) (lf 1187847)) (node (lf 14832345243) (lf 40686628405315) (lf 131407546245291) (lf 128655075131446)) (node (lf 127005875314855) (lf 128657491869899) (lf 140754200363192) (lf 127005875314855)) (node (lf 16040452267) (lf 972894631594852500) (lf 3277077) (lf 16040452267)))) (node (node (node (lf 319495) (lf 33538661720085) (lf 14564384969) (lf 3195179)) (node (lf 117659959279767) (lf 4094074909) (lf 1144036915530023070) (lf 12483436602)) (node (lf 10671579287) (lf 56630151012419) (lf 130307833036972) (lf 126458065109076)) (node (lf 8560118009301034123400) (lf 1695823) (lf 2089087) (lf 8560118009301034123400))) (node (node (lf 1679533) (lf 1499191) (lf 122610245066907) (lf 3293515)) (node (lf 972878685320413320) (lf 4228309023) (lf 884772) (lf 17046839422)) (node (lf 1466535) (lf 40136872591368) (lf 131407411994799) (lf 136355146301546)) (node (lf 3288703019) (lf 14966972615) (lf 17249059064) (lf 3288703019))) (node (node (lf 401425) (lf 855784546461073558) (lf 12839352759550854397980) (lf 11274616837)) (node (lf 2214830107) (lf 4228358193) (lf 1071983720075411622) (lf 117659824472116)) (node (lf 1368103) (lf 8560262142083443769480) (lf 60480387940400) (lf 1368103)) (node (lf 1433647) (lf 1744981) (lf 3260685) (lf 1433647))) (node (node (lf 12147990677) (lf 105016045559963) (lf 6376054815) (lf 12482723847)) (node (lf 12684861589) (lf 5167947843) (lf 131407411765419) (lf 116560715481146)) (node (lf 127005875364007) (lf 6241787981) (lf 1040491) (lf 127005875364007)) (node (lf 8781505959783715651750) (lf 52232641372183) (lf 3227927) (lf 8781505959783715651750)))) (node (node (node (lf 9740205138888510980100) (lf 32988905898004) (lf 16711885013) (lf 3309887)) (node (lf 12416376969) (lf 12685107381) (lf 6376005665) (lf 14228267092)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 7449960527) (lf 119861129461846)) (node (lf 1342130966160048171) (lf 5302214727) (lf 69826438225983) (lf 1342130966160048171))) (node (node (lf 647215) (lf 3691298838) (lf 999920078253867162) (lf 3318163)) (node (lf 10404224882845128286226) (lf 69823216672815) (lf 61029808136231) (lf 109962437656616)) (node (lf 1017911383730471076) (lf 128107132035271) (lf 140203773452463) (lf 1017911383730471076)) (node (lf 4094009381) (lf 1712209) (lf 3219847) (lf 4094009381))) (node (node (lf 1450129) (lf 12416639145) (lf 14832853197) (lf 13422362629)) (node (lf 6241394717) (lf 4161241136) (lf 136904835670185) (lf 136351522422836)) (node (lf 56628540203047) (lf 12175328513094859710530) (lf 1859763) (lf 56628540203047)) (node (lf 7449485359) (lf 5704810516) (lf 3211535) (lf 7449485359))) (node (node (lf 116560313417877) (lf 105015911211163) (lf 69825364418639) (lf 14630469639)) (node (lf 1302559) (lf 5704884293) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 26391030841380) (lf 7315628109) (lf 876603) (lf 26391030841380)) (node (lf 3288703017) (lf 51682885550102) (lf 3244315) (lf 3288703017))))) (node (node (node (node (lf 1161964988953313284) (lf 12282405043) (lf 972895731106496662) (lf 3309861)) (node (lf 47832447049751) (lf 855786745484361882) (lf 140202699612367) (lf 11274616849)) (node (lf 4228112407) (lf 14228750533) (lf 7315742765) (lf 119860189937736)) (node (lf 128105521160357) (lf 15906480331) (lf 17248788669) (lf 128105521160357))) (node (node (lf 630829) (lf 101716973625493) (lf 423388948615217178) (lf 3162439)) (node (lf 14564139157) (lf 851282596235411612) (lf 6308888608) (lf 15435874321)) (node (lf 270365) (lf 127008023109831) (lf 8523735119) (lf 126458467762266)) (node (lf 129205167038635) (lf 14027448523) (lf 140203773386943) (lf 129205167038635))) (node (node (lf 1433759) (lf 101717107859607) (lf 6241869909) (lf 3162491)) (node (lf 120409073885339) (lf 140200551866543) (lf 131407277777063) (lf 128654135607336)) (node (lf 3557138469) (lf 128106595131529) (lf 1144045712428351662) (lf 3557138469)) (node (lf 15906218155) (lf 663625) (lf 3350935) (lf 15906218155))) (node (node (lf 14295127719955) (lf 16711622837) (lf 1826911) (lf 15704342533)) (node (lf 10805813403) (lf 4765294659) (lf 1925227) (lf 117659958689846)) (node (lf 15503532199) (lf 129207314800843) (lf 141303956185273) (lf 15503532199)) (node (lf 16040468655) (lf 121510330671253) (lf 3178773) (lf 16040468655)))) (node (node (node (lf 565253) (lf 1499315) (lf 136903762043093) (lf 3227943)) (node (lf 14429708439) (lf 4094124061) (lf 1144036915530088654) (lf 12214255633)) (node (lf 10805829783) (lf 56630151028807) (lf 892973) (lf 139651399532616)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 17181671612) (lf 8560118009301034123428))) (node (node (lf 1679505) (lf 828761849185206420) (lf 121510733439179) (lf 3342663)) (node (lf 972878685320429716) (lf 4228341791) (lf 1925347) (lf 16643981329)) (node (lf 1466533) (lf 1646665) (lf 110621361574202983892762670) (lf 128658296356966)) (node (lf 15772115115) (lf 13893198023) (lf 1153061708313116862) (lf 15772115115))) (node (node (lf 1187857) (lf 855785096552530070) (lf 51133398294557) (lf 3277179)) (node (lf 119859250954395) (lf 860289795624386718) (lf 1071984270166999206) (lf 102266661453876)) (node (lf 12148121765) (lf 7969930299079227113608) (lf 7315529777) (lf 12148121765)) (node (lf 15906218149) (lf 14698586323) (lf 3178765) (lf 15906218149))) (node (node (lf 46732801187861) (lf 4228341787) (lf 6376087583) (lf 11274616839)) (node (lf 10805813397) (lf 1613893) (lf 130307900334283) (lf 136351656640566)) (node (lf 12282355879) (lf 1679437) (lf 140754200232120) (lf 12282355879)) (node (lf 12819226791) (lf 990909030104334484) (lf 3326229) (lf 12819226791)))) (node (node (node (lf 581639) (lf 4026966052) (lf 16711885015) (lf 3244331)) (node (lf 10134659209) (lf 11658617006051033448476) (lf 1144036915261587614) (lf 13422362641)) (node (lf 12819095707) (lf 56630687883331) (lf 1957999) (lf 128657088397396)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 8523735135) (lf 8560118009301034107016))) (node (node (lf 112161730035856) (lf 34638307581975) (lf 122610245001371) (lf 3342667)) (node (lf 1269787) (lf 8523341879) (lf 557092) (lf 98967321215016)) (node (lf 1859751) (lf 43985364631560) (lf 140203773485263) (lf 139653681234026)) (node (lf 3020251173) (lf 16040714439) (lf 3162371) (lf 3020251173))) (node (node (lf 663569) (lf 101717107974313) (lf 121510733455565) (lf 12080021509)) (node (lf 1946378261) (lf 4228358177) (lf 136904835915977) (lf 119858847760436)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 7382630448) (lf 30239724216359)) (node (lf 3288719403) (lf 51132995510293) (lf 3293453) (lf 3288719403))) (node (node (lf 14295474325) (lf 103916399648923) (lf 8523604047) (lf 13422362631)) (node (lf 14832345237) (lf 5704818755) (lf 1071986469458690250) (lf 117660227125306)) (node (lf 1035927981531660455) (lf 7315529805) (lf 1040475) (lf 1035927981531660455)) (node (lf 1450033) (lf 6308945990) (lf 3277079) (lf 1450033)))) (node (node (node (lf 13490266249) (lf 101716973740181) (lf 16711885001) (lf 3350935)) (node (lf 14563860617) (lf 12685107373) (lf 6241787937) (lf 14362001425)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 7449960495) (lf 126458199326806)) (node (lf 102816082665643) (lf 6375989323) (lf 69826371108926) (lf 102816082665643))) (node (node (lf 9961593105864873607174) (lf 34088551759894) (lf 999920078253801626) (lf 3285391)) (node (lf 10404368998033204142098) (lf 96114251522628260181950494) (lf 7382818886) (lf 116559507521576)) (node (lf 1351717) (lf 128107668906183) (lf 1144045712696983758) (lf 1351717)) (node (lf 7315234853) (lf 663631) (lf 3227907) (lf 7315234853))) (node (node (lf 1712273) (lf 136901614297257) (lf 14832853149) (lf 14227767301)) (node (lf 4093878293) (lf 4161241120) (lf 136355080093896) (lf 139650057355316)) (node (lf 10846928735012546469894) (lf 12175328519692063703115) (lf 1728691) (lf 10846928735012546469894)) (node (lf 4228243495) (lf 50583239688212) (lf 3244303) (lf 4228243495))) (node (node (lf 1237015) (lf 855787295844221098) (lf 69825364418591) (lf 15435874311)) (node (lf 2214846491) (lf 97926090784102505085681668) (lf 1071985919098699946) (lf 136351925076026)) (node (lf 22542538801160) (lf 3984911095072614334532) (lf 745531) (lf 22542538801160)) (node (lf 401453) (lf 119311441649815) (lf 3277083) (lf 401453))))) (node (node (node (node (lf 73733) (lf 12550840499) (lf 999917878962077846) (lf 3326245)) (node (lf 10256632915856606773254) (lf 1548349) (lf 140202699612319) (lf 11275477032)) (node (lf 6375596055) (lf 1630279) (lf 7315742797) (lf 126457259802696)) (node (lf 128104447385737) (lf 14027432133) (lf 15906611389) (lf 128104447385737))) (node (node (lf 9887797121271134814212) (lf 103915996881045) (lf 122610379350227) (lf 3211591)) (node (lf 14564139145) (lf 1564735) (lf 6174670880) (lf 15436226662)) (node (lf 88521290514576) (lf 117661570236615) (lf 8523735087) (lf 128657491050586)) (node (lf 12550791339) (lf 14027448519) (lf 140754603065566) (lf 12550791339))) (node (node (lf 1695903) (lf 105015642841239) (lf 6241869901) (lf 3187075)) (node (lf 120409073901723) (lf 140200551866527) (lf 128108608413863) (lf 136350717116456)) (node (lf 10773132750418941878276) (lf 128107668971721) (lf 7449976913) (lf 10773132750418941878276)) (node (lf 11879686309) (lf 114912791199888) (lf 3178761) (lf 11879686309))) (node (node (lf 1220629) (lf 16711622825) (lf 6376087639) (lf 16643981317)) (node (lf 10537361557) (lf 5033730115) (lf 495455339819909162) (lf 119858981978166)) (node (lf 100617059377319) (lf 119860593524939) (lf 136904835801273) (lf 100617059377319)) (node (lf 11745452199) (lf 990910679573217476) (lf 3195157) (lf 11745452199)))) (node (node (node (lf 73735) (lf 1532083) (lf 14564384981) (lf 3309863)) (node (lf 14429905047) (lf 33539064504349) (lf 1004422578034032798) (lf 12215001142)) (node (lf 12819112095) (lf 56630687899719) (lf 15906726093) (lf 117661971955796)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 140753327849660) (lf 8560081976655523119240))) (node (node (lf 1417373) (lf 846776247694688404) (lf 121510733439131) (lf 3162443)) (node (lf 972878684649324680) (lf 8523341883) (lf 7315431461) (lf 16644186232)) (node (lf 1859749) (lf 44535120453701) (lf 140203773485287) (lf 136354877866086)) (node (lf 1053944579064430763) (lf 14966972619) (lf 140203706269886) (lf 1053944579064430763))) (node (node (lf 139273) (lf 828762948696850582) (lf 6241820749) (lf 3309947)) (node (lf 119859250970779) (lf 1144019321196232862) (lf 1044962122311188646) (lf 109963242962996)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 7382859856) (lf 99517413531813)) (node (lf 15906349229) (lf 14698602707) (lf 3195149) (lf 15906349229))) (node (node (lf 10182836931262867980292) (lf 279256166205571098) (lf 6376054863) (lf 12080021511)) (node (lf 12684894365) (lf 4899512387) (lf 130307900137643) (lf 139650191573046)) (node (lf 15503581351) (lf 5167996997) (lf 136904768684216) (lf 15503581351)) (node (lf 16040452263) (lf 990910679573102740) (lf 3162391) (lf 16040452263)))) (node (node (node (lf 1122313) (lf 4026966036) (lf 136903762026697) (lf 3309867)) (node (lf 12416376981) (lf 103916399665325) (lf 6376104017) (lf 13422960712)) (node (lf 14966579355) (lf 56630687948871) (lf 7449960551) (lf 136353669906516)) (node (lf 1400875) (lf 6376005711) (lf 8523735103) (lf 1400875))) (node (node (lf 385055) (lf 4161200166) (lf 120410684874907) (lf 3277149)) (node (lf 17044376608787) (lf 8523341871) (lf 7248314404) (lf 100066832859176)) (node (lf 1466539) (lf 43985364615176) (lf 140203773485231) (lf 139654620758136)) (node (lf 3288703013) (lf 16040845519) (lf 3187075) (lf 3288703013))) (node (node (lf 1187977) (lf 12416639157) (lf 14832853205) (lf 12214255621)) (node (lf 2214830101) (lf 4228259873) (lf 136904835915945) (lf 126455917625396)) (node (lf 56628003282983) (lf 1663051) (lf 7248412720) (lf 56628003282983)) (node (lf 3288719399) (lf 6174711876) (lf 3326221) (lf 3288719399))) (node (node (lf 14295670933) (lf 103916399583387) (lf 8523603999) (lf 14227767303)) (node (lf 14832607389) (lf 5167980613) (lf 1071986469458690218) (lf 119859250413626)) (node (lf 1384489) (lf 6241755205) (lf 1040443) (lf 1384489)) (node (lf 3288719401) (lf 6308945942) (lf 3162395) (lf 3288719401)))) (node (node (node (lf 109962438246537) (lf 103915996995733) (lf 1117012018962530504) (lf 3178821)) (node (lf 14564139159) (lf 12685107357) (lf 6308986960) (lf 14362484822)) (node (lf 8191210140627843104918) (lf 118211393167559) (lf 8523735143) (lf 128657222615126)) (node (lf 129204361732267) (lf 6375989319) (lf 141304358887647) (lf 129204361732267))) (node (node (lf 1302673) (lf 101717107957911) (lf 990912328639266970) (lf 3309935)) (node (lf 10404369013426501156891) (lf 105015911309487) (lf 7382818854) (lf 117659019165736)) (node (lf 29140078370853) (lf 119310502125705) (lf 1144045712696983726) (lf 29140078370853)) (node (lf 7315365933) (lf 5436448841) (lf 3252619) (lf 7315365933))) (node (node (lf 1543675923) (lf 16711622839) (lf 14832804045) (lf 14362001413)) (node (lf 6241361941) (lf 34088887386144) (lf 136355080093864) (lf 102266795671606)) (node (lf 10847144907794660253702) (lf 120410416455883) (lf 15168323762) (lf 10847144907794660253702)) (node (lf 7449468967) (lf 119311307530389) (lf 3260687) (lf 7449468967))) (node (node (lf 30238650327059) (lf 855787295844221082) (lf 122610245099727) (lf 15704342535)) (node (lf 2214846487) (lf 117111747322053) (lf 1941613) (lf 139650460008506)) (node (lf 26391030841352) (lf 14027432139) (lf 1702429935492874298) (lf 26391030841352)) (node (lf 401449) (lf 122609976533143) (lf 3178789) (lf 401449))))) (node (node (node (node (lf 172037) (lf 1482931) (lf 999917328870719638) (lf 3162407)) (node (lf 10256777031044682629126) (lf 4094124085) (lf 140202699579599) (lf 12080021521)) (node (lf 6375858207) (lf 47833655337027) (lf 7315742765) (lf 128656283091016)) (node (lf 128105521225897) (lf 15906513101) (lf 17181802716) (lf 128105521225897))) (node (node (lf 1286289) (lf 846777897163571364) (lf 122610379350219) (lf 3227975)) (node (lf 828750302433935496) (lf 4228341815) (lf 15772475619) (lf 15704342545)) (node (lf 1368229) (lf 126457663258823) (lf 61030076833839) (lf 136354072559706)) (node (lf 15772016811) (lf 14966989007) (lf 140754603065534) (lf 15772016811))) (node (node (lf 1695919) (lf 105015642742935) (lf 6241869853) (lf 3195259)) (node (lf 102265185861787) (lf 140200551833775) (lf 131407143297191) (lf 139649252048936)) (node (lf 11611218085) (lf 128107132035209) (lf 7449976881) (lf 11611218085)) (node (lf 12685025453) (lf 114912791167120) (lf 3211529) (lf 12685025453))) (node (node (lf 46731190509587) (lf 1116994424628740264) (lf 6376087631) (lf 17046683653)) (node (lf 12684861595) (lf 5033746499) (lf 131407546245323) (lf 126456051843126)) (node (lf 127005338443943) (lf 128656686547147) (lf 140754200363224) (lf 127005338443943)) (node (lf 12819226795) (lf 990910679573217428) (lf 3227925) (lf 12819226795)))) (node (node (node (lf 188423) (lf 1482805) (lf 136903762043081) (lf 3162411)) (node (lf 118209782210711) (lf 4094074925) (lf 1144036915530088606) (lf 12482723857)) (node (lf 14966595743) (lf 47834057990211) (lf 15906726061) (lf 119860995244116)) (node (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 15839494332) (lf 8560118005452542083208))) (node (node (lf 1679517) (lf 846777897163456660) (lf 122610245066955) (lf 3195211)) (node (lf 972878685320429704) (lf 4228309039) (lf 884804) (lf 17046683665)) (node (lf 1400999) (lf 43985364631620) (lf 131407411994831) (lf 139653412798566)) (node (lf 1417261) (lf 16040714443) (lf 17249067257) (lf 1417261))) (node (node (lf 270353) (lf 855785096552431766) (lf 6241820701) (lf 1187845)) (node (lf 1286173) (lf 1144019320927797406) (lf 1071984270166769830) (lf 116560312827956)) (node (lf 98967590600869) (lf 8560262138234951729288) (lf 7382859824) (lf 98967590600869)) (node (lf 8707709976289488486564) (lf 119861130461395) (lf 3244301) (lf 8707709976289488486564))) (node (node (lf 10182981046450943836164) (lf 105016045559979) (lf 8523604055) (lf 12214255623)) (node (lf 14832378013) (lf 46734412128323) (lf 131407411962059) (lf 109963645616186)) (node (lf 15503646887) (lf 5436448837) (lf 1153058409375531192) (lf 15503646887)) (node (lf 16040583343) (lf 1761367) (lf 3211543) (lf 16040583343)))) (node (node (node (lf 9740061023700435124228) (lf 3557064724) (lf 14564368585) (lf 3277117)) (node (lf 14563860629) (lf 103916399665309) (lf 6376103969) (lf 14227767313)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 8523735147) (lf 139652204838996)) (node (lf 1342104577880981547) (lf 7449747535) (lf 8523604031) (lf 1342104577880981547))) (node (node (lf 647199) (lf 4161200150) (lf 999920078253867210) (lf 3342685)) (node (lf 32437673631771) (lf 8523341855) (lf 1892455) (lf 102265856147496)) (node (lf 1859755) (lf 128106595147973) (lf 140203773452495) (lf 1859755)) (node (lf 7315267629) (lf 8781650092566125297862) (lf 3195139) (lf 7315267629))) (node (node (lf 1319057) (lf 136901614297269) (lf 121510733455517) (lf 12482723845)) (node (lf 4093911069) (lf 4094042145) (lf 128108608430249) (lf 128654940913716)) (node (lf 56628540153895) (lf 12175256455500821782594) (lf 1859795) (lf 56628540153895)) (node (lf 4228259887) (lf 6174711828) (lf 3162383) (lf 4228259887))) (node (node (lf 117110136348821) (lf 105015911276699) (lf 52232909938767) (lf 14362001415)) (node (lf 8117414157133615939732) (lf 5704851525) (lf 1071986469458493610) (lf 126456320278586)) (node (lf 26940786663461) (lf 7315497029) (lf 876635) (lf 26940786663461)) (node (lf 401455) (lf 5839044630) (lf 3195163) (lf 401455)))) (node (node (node (lf 368645) (lf 103916265447589) (lf 1794139) (lf 3195205)) (node (lf 12416360585) (lf 12685058221) (lf 6308986912) (lf 14630469649)) (node (lf 1318945) (lf 127007486189767) (lf 7449927759) (lf 136353804124246)) (node (lf 12550774955) (lf 7449731143) (lf 141304358887615) (lf 12550774955))) (node (node (lf 1433745) (lf 105015777091751) (lf 999919527894007962) (lf 3342703)) (node (lf 102815008792731) (lf 105015911309471) (lf 6912786470) (lf 119858042454056)) (node (lf 3020234789) (lf 128106595147913) (lf 1076488969238724782) (lf 3020234789)) (node (lf 11611234469) (lf 5436448841) (lf 3260675) (lf 11611234469))) (node (node (lf 1812111379) (lf 12416622761) (lf 14832803997) (lf 14630469637)) (node (lf 6241624093) (lf 4161142816) (lf 128108541313192) (lf 109963377180726)) (node (lf 11745435815) (lf 129206509478091) (lf 2039929) (lf 11745435815)) (node (lf 7449600047) (lf 121510330785989) (lf 3293455) (lf 7449600047))) (node (node (lf 47830836371475) (lf 855787295844155546) (lf 140202699612375) (lf 16643981319)) (node (lf 4228128799) (lf 13691846853) (lf 893035) (lf 116561655005256)) (node (lf 26391030824968) (lf 13758980293) (lf 17248919773) (lf 26391030824968)) (node (lf 97318457409680) (lf 999917878962176198) (lf 3195173) (lf 97318457409680))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa39bc07507d1 0x23420147398292 0x1cf60b184cc8e77 0x176239fc5d90075) (w 0xc01d85b70c92 0xffa3a1c1590e83 0x120c21b47458642 0x1434019474786c6)) (q (w 0xc141f947498a1e 0x1d362d785a68e97 0x12c23a7c5af0b49 0x1d4e27e87518276) (w 0x16cc3aac6450b95 0x1d660018757804a 0x12f23adc5b30005 0x16e42e6475d8a2a))) (q (q (w 0x1d862ec875f804a 0x1d8e0a8813b0271 0x13ec0e683830065 0xa743a4476589ea) (w 0x1da622c80328ecf 0x1d5e00181430ead 0xa3b5c06907ad 0x129c2ae476d8b6e)) (q (w 0x121424180488edf 0x1dce2bf85a48ee3 0xf523bac1570469 0x12242d6477785ee) (w 0x2043a14779858a 0x12a42ae477b8106 0x1dfe17584b28efb 0x9fa3c0c4ff09c9)))) (q (q (q (w 0x9cc21c427f8336 0xe0c2c347838ab6 0x1e1e0ab84bc8f0b 0xca3c4c1a50505) (w 0x1223c5c3830386 0x1354266478d83de 0x6ac27d478f82c6 0x14e41d980488f23)) (q (w 0x1e361d9878c8f27 0x1e5631686450c39 0x1e5e1e4840b0801 0x12ca3c2c3810f09) (w 0x95c126479985ee 0x1024201479b8406 0xc541f9479d8792 0x1904313447788ee))) (q (q (w 0x1e7e19084cc8c4f 0xc541f983a10975 0x2400382168f43 0x182a3d2c6530f47) (w 0x2425947a78c82 0xc2c25d47a98016 0x1eb623f84068f57 0x9323d7c2610ad9)) (q (w 0x101a3d8c20304a6 0xf2420147b38902 0x2c00383d88f6b 0x11f41b1843e8f6f) (w 0x80c12b824a8f73 0x1ef614c827c8f77 0x1eba2fbc6490bed 0x19142fa47bf89b2))))) (q (q (q (q (w 0x1f0617e83e48beb 0x143e1c3c30669 0x95c2b547c58016 0x1f2618284ba8f8f) (w 0x13223e5c1eb0091 0x14dc2d247cd8642 0x9f23e8c4870f9f 0x132a3e9c2090582)) (q (w 0x147425e47d582d2 0x1f6628e84ba8faf 0x128a3edc4730b35 0x156427a47dd88c6) (w 0x1f861e184a28fbf 0x1f8e16f85490945 0x170e01d85c30bc1 0x15422f0c30d0975))) (q (q (w 0x104c2b6455189fa 0x1f9e3db865a8fcb 0x15aa3f4c2630ad1 0x54411a47eb84c6) (w 0x1fbe18284d08fdb 0x9323f8c465093d 0x54426847f382de 0x1fde0b0824c8feb)) (q (w 0x1ed23fcc15f031d 0xc7c26447b5881a 0x1da622d87688ff7 0x10fc21b845b018d) (w 0x1ffe1c483028ffb 0x642400c78506c9 0xf2c21c480382d2 0x49c121822a900b)))) (q (q (q (w 0x201e1bf83028487 0x161a316c6450c59 0x20262ae88010856 0x12ba3dcc3cd0f71) (w 0xc341f9480b85ee 0x1d6e2da875a901b 0x1a42407c5cb0049 0x135c26448118af2)) (q (w 0x205622183d49027 0x1a3240bc4ff1015 0x13f425848198ef6 0x207614382129037) (w 0x207e28981510979 0xb7a410c28705b5 0x8da411c1210562 0xc5c412c2b10106))) (q (q (w 0x1824312803b02b6 0x754334804b0bb2 0x85406f83d6904f 0xc01282fb00ce) (w 0x16e42db85cd0c3e 0xdbc1968393104e 0x12ec2a6854f05c6 0x19a4327804b097a)) (q (w 0xf0c2a6432d82ea 0xcb412f8688904f 0x153c0a881b50312 0x16402a84af097a) (w 0x1aa427f85150276 0x6e40da82e0865b 0x943aa86069053 0x20ae18283f68eab)))))) (q (q (q (q (q (w 0x155434482d10429 0x1a5420e83c300ea 0x64c05384d700ca 0x20b602c805700aa) (w 0x16b42208463093d 0xb4c2a785130b1e 0x20be152828505a2 0x48c3b0c7610075)) (q (w 0xb8428c836f1063 0x16b2419c54f0aaa 0x1f7628985490fba 0x1a642dc82f30ed9) (w 0x1a5401d84170bb2 0x1f742a683c30776 0x1ac4417883305aa 0x1a240a182b3055e))) (q (q (w 0x8d4152882d04be 0x157c334864f0096 0x8e4040808300f6 0x1db634e813b095a) (w 0x2d423882b10211 0xec05ac1230102 0x16dc2ed80250006 0x16d42dc85bd0b96)) (q (w 0x57430386090c16 0x15340da81d90a32 0xbd417683c30aaa 0x5440c684d70d2a) (w 0x154025869d0eda 0x4ec334864f00b2 0x42625686a502ea 0x1a54405840d0d31)))) (q (q (q (w 0x135c190834c8b73 0x16da305c05b00aa 0xc30485b78c92 0x42430585b88edb) (w 0x42625682eb0d4a 0x6222dcc2910429 0x424346816904b2 0x15401580290a22)) (q (w 0x1a9409d86a900b2 0x13fc2574109865a 0x42608486a90c17 0x1ab426a82650325) (w 0x15419686a50212 0x161a084c13b00b2 0xa14113432d8b5e 0x1f7610288108d5b))) (q (q (w 0x89c408c2991021 0x2046408822c905b 0x12ba417c41b0d29 0x1416282883385f2) (w 0x1a4441ac2a7046d 0x20e60ab84be906f 0xf5241dc4fd0b1d 0x28c408483d85e6)) (q (w 0x1aa409d87dd105a 0x42434281410d12 0x29c10180908213 0x15401e80750456) (w 0xc1c19847dd80ae 0xbd4257481185da 0x20fe25e86a4905b 0x1f0a420c3c30aa9))))) (q (q (q (q (w 0xa6411647c385ee 0x21161b3843e9087 0x1332423c4ff0d51 0x5bc268484982de) (w 0x211c08484b09097 0x2136142858e908f 0x200a427c4ff0961 0x214602c805504b6)) (q (w 0x1272429c5130975 0x215e1e1885588ca 0xb2a42cc1fd0a9d 0xfc01e82990f8e) (w 0x13dc21383648f8f 0x13ca42dc0410056 0x216c09a81371012 0x202602085a50b0e))) (q (q (w 0x24242dc02700f1 0xf405480b10482 0x322120c05700aa 0x1a4242ec03d004e) (w 0x1094230485f850e 0x1a72212c02b004e 0x2c2430c07b07ea 0x1ec1fa486380f2)) (q (w 0x2186231886090cb 0xf5a433c141042d 0x21ae054886980ca 0x5f2436c3050695) (w 0x504259486f83fa 0x15c02a886a90e3 0x218634c88610882 0x12c42e585070049)))) (q (q (q (w 0xc2d981090b6a 0x1aa4334864f0096 0xb8c1b781230956 0xf5424e849f00ba) (w 0x1a741fa83f307ae 0x203441741098d32 0x15722d9c6a50d3a 0x218423184410212)) (q (w 0x20343524109884a 0x1040988325099a 0x106c34a85590d3a 0x24405344258aca) (w 0x1094103820b00f2 0x15c02a803d004e 0x15e40fd8198884b 0xb6413686a502b2))) (q (q (w 0xa9c14384d7046a 0x2ec346868904ce 0x16ec2de85f90c26 0xbac0358003069a) (w 0x174041830505c6 0xfd41f983d507ae 0x19a4327805b00aa 0x244053868d0d12)) (q (w 0x81c10580790d22 0x15c02a8027041a 0x107c34e84630882 0x107401e8041091a) (w 0x42421288610d32 0x13ca084c86108c6 0xbdc25a4425894e 0x16f60a082128b6b))))))) (q (q (q (q (q (q (w 0xd42430c3c30939 0x15419084d3081e 0x8342ae486b80b6 0x157243ac4a710e7) (w 0x21e610688778956 0x1aa243dc4fd095d 0x15d4348857110f2 0x9c23083cd0d62)) (q (w 0x13ca43ec1090056 0x11fc230487f8956 0xac013810910fa 0x21f6175834a8213) (w 0xfa2440c1410961 0x2343da488385d6 0x221628985a68f6b 0x20243544887854a))) (q (q (w 0xa94442854e9013 0x13fc2898808910b 0x16bc2aa855309fa 0x202634a83c303fa) (w 0x2022441c0651105 0xc14429480990d6 0x81443b851090a7 0xa43e382cb0b12)) (q (w 0x95c01f803d0056 0x16223e3c5af0ad6 0x144c25e486b89fa 0x1a340ab87c70b4e) (w 0x1f1e2d7856b04ae 0x1a34444c15702f1 0x50435281fd04ba 0x16bc2b587c70d12)))) (q (q (q (w 0x102c1e488090d4a 0x202619384028f8f 0x15ac3e382650d09 0x1e423e3c5af0816) (w 0x1aa434887918956 0x12ec2898515050e 0x1d434482150d4a 0xc84054836500ca)) (q (w 0x104015830507fa 0x222e23f805700aa 0x1574446c20d106d 0xbac30586a90956) (w 0x222c3ce834b00f6 0x1a341e4805b00aa 0x118c08488610d2a 0x218434a84090882))) (q (q (w 0x222e220810908c6 0x12ec25785450939 0xbac18283210d4a 0x154204835306a2) (w 0x1104084846300b6 0x224628a84ba911f 0x1372449c32109b9 0x1e7411e855d0952)) (q (w 0x223c44582591126 0x1f1c43086950792 0x8f6084844108c6 0xff43cec3e30695) (w 0x15c02a80af0162 0x8f4084840900b6 0x118c22088610d2a 0xf422a8490847b))))) (q (q (q (q (w 0x2ba3e3c1090082 0x154046888b84ba 0x8f43e3488f80ae 0x1f1e03a80b0847b) (w 0x10401e84550919 0x92a084c23d0212 0xf2c2ae423d90ca 0x1e763ce80a89127)) (q (w 0x15413184190f8d 0x504342489580ae 0x12a4255853e912f 0x8da44cc041007e) (w 0x22642ae489b80f6 0x83413e80c9085a 0x42401e80270b5a 0xbac25748998b06))) (q (q (w 0x227e1a58694913b 0x902450c3c90e89 0x1a52120c3e10792 0x218403d83050f3a) (w 0xf8623283f507e6 0x110402d805700aa 0x228e09d84b28f3b 0x1e7434e889b0801)) (q (w 0x1a3415281090482 0x1a7442b86948483 0x1104230840d082e 0x1e7635080270056) (w 0x2296032807b014d 0x8d22edc5db0075 0x1622453c2370ef6 0xf241ff48a9850a)))) (q (q (q (w 0xc341e1832e9157 0x22be0b184ca915b 0x1aa4120824510ed 0x12ec28985150b5a) (w 0xf241ff83050802 0x1e7435085730d62 0x225c10b42418212 0x4ac04a86890312)) (q (w 0x12a42ae8131040e 0x228417f83e900ca 0xf2420082410d4a 0x1e7402c80550056) (w 0xf8434e42418212 0x15c02a84410482 0x11843ce86a100b6 0x1aa2120c0270056))) (q (q (w 0x91625584bb0a2a 0x16a41f0c8990d21 0x1a3411b82a5054e 0xf34200807b011a) (w 0xcba3cec1090482 0x225e1e1887785ee 0x1a9444cc3210d2a 0x1a641ff83050fb2)) (q (w 0x42412083cd08aa 0x15723cec79d0d62 0x14b42d248b18416 0x22d62a482de9167) (w 0x22c245bc4ab108d 0x9043ce88b7079a 0x22ee20883269173 0xc1444c879d0082)))))) (q (q (q (q (q (w 0x1ec44648998d32 0x22e434683cd080e 0x22642ae81090482 0x1aa2446c241079a) (w 0x223244cc5710956 0x11543ce88470956 0x12ac458479d8482 0x1a7245cc3cd111b)) (q (w 0x4d427a479d8f3a 0x228245fc55d117b 0x8242ae48a18812 0x11543bb86989183) (w 0x134c34a82410882 0x15420d83529187 0x1ddc34a48c580b6 0x1a640158303118a))) (q (q (w 0x90422a88c30882 0x231610482509187 0x144c28e85a50d61 0xc14186889e918f) (w 0x155244fc05b00aa 0x232e27e88c983fa 0x1ac423783ef0b65 0x12c22d9c79d1186)) (q (w 0xc3441748cd8a16 0x1a94463879d0976 0x16cc2d781091186 0xf0c18688768b67) (w 0x227c17583d4905f 0x12ea467c46f07e6 0x16bc4638303113e 0x1a6401588cf0d62)))) (q (q (q (w 0xfcc181889e918f 0x42422088c6919f 0x16cc3ce824108aa 0x9422d9c8c30d4a) (w 0xca41a548c38582 0xf5417582f70d2a 0xfbc02d80550082 0x1ec1fb48c7896e)) (q (w 0x231e463869891a3 0x147412c88190979 0xfd403d80a709ba 0x154025864f08de) (w 0xc5425b866900ae 0x16aa40cc0650626 0x144c15282a707c2 0x1a343a184bd046a))) (q (q (w 0x29c24f82590242 0x110403d83f100ba 0x15c02a804b0c9e 0xc4c18a81090cd2) (w 0x15521f0c0650f3a 0x48c012850b03f6 0xfc6025864f0932 0xb74469c2a50b59)) (q (w 0x36c17048d58372 0x152425888d5004a 0x17341f884a50a8a 0x148401d85d90c92) (w 0x19a4025864f0a26 0x97c0a4818887e3 0x16402a806b0d12 0x76c16f45d982a2))))) (q (q (q (q (w 0x172c32285d70076 0x12c4285854b004a 0x12c32781890276 0x544334805900aa) (w 0x1a24034874291ab 0x193c12c825f0d1a 0x235246bc6690096 0xec0fb85530932)) (q (w 0x942e586450bae 0x62409d84b10a16 0x12f40a885d911ae 0xf841fa847107e2) (w 0x164025864f09ba 0xc4c18a84b70cd2 0xd341eb88190d62 0xbe402a805b05d6))) (q (q (w 0x231c20e830507aa 0x11541f786990212 0x11043ce85b30482 0x177431d85f287c3) (w 0x11c41f8c03b010a 0xfcc0ee877b00ba 0x12ec3d084bf07ee 0xf841ea82f307ae)) (q (w 0x19a4025864f0882 0x1e7412084550d32 0x13cc21588be87c3 0x14b42d2857f0b97) (w 0x9040848847094e 0x176614782128213 0x1794012806d027a 0x189434286490b9a)))) (q (q (q (w 0x3541a6831909ae 0x127c182805d0726 0x193c1f983f5093a 0x19a402d80550096) (w 0x234209ec6950d4a 0x4241a580a9060a 0x19409e846f0d62 0xbdc179869507ae)) (q (w 0x11041ea82eb05f2 0x1a6402d805700aa 0x1a943ce824108aa 0x1054381410987c2) (w 0x15dc383413d8e4e 0xf8632285d68483 0x1c722e6c5790ded 0x12242d445d78af2))) (q (q (w 0x102c1f345f38592 0xb1c024479d8792 0x22fe07380c69033 0xd9a462c2c11189) (w 0x231e21c843f08b2 0x15e437748d18226 0x1b5c2bc86ca91ab 0x236617b870291af)) (q (w 0x1b9246dc57b0e49 0xa9c11a48dd8aee 0x238608d82cc91bf 0x238e01780310545) (w 0xca472c39307e5 0x322473c45f08ba 0x82413d8281057e 0x2126254884891d3)))))))) (q (q (q (q (q (q (q (w 0x73407387850065 0x162c40288eb886e 0x1442476c3cb08aa 0x942477c02f005a) (w 0x5a412448f182de 0x188e322862291e7 0x155247ac4fd09e9 0xf842e248f789fa)) (q (w 0x39c3b248f98076 0xfd247dc28304f6 0x15cc38748fd88de 0x24061e6855c91ff) (w 0x240e0f981510311 0x1c4a482c47f0b59 0x242638789078aee 0x1002485c4d90ad9))) (q (q (w 0x81413d490d879a 0x24460d5827a921f 0x15b2489c1bf04f5 0x106c05749158836) (w 0xc1426449178036 0x4bc13d49198a26 0x6c053491b8262 0x247e0728078923b)) (q (w 0x15be26c841b0add 0x187a490c4ff0e25 0xa1413d461f8c92 0x24960d4827a9247) (w 0x249e0eb81d50469 0xa3efc7df04f5 0x1ec11c45b78b6e 0x118c406492982a2)))) (q (q (q (w 0x7cc0c9492b8b52 0x9431c85d2925b 0x20ee41d85548ba7 0x8d2497c0dd0429) (w 0xea498c1df03ba 0x68c13d43e187c2 0x24d63a485889267 0x2c249bc5710e25)) (q (w 0xf341ff49398036 0x24f625384d09277 0xd8c253852f09e5 0x25061b184f2927f) (w 0x13e24a1c32309a1 0xdfc1b3494586c6 0x49602b8124928f 0x8020ffc05903fd))) (q (q (w 0x16c1e2420180b2 0xf1e02d83c6878b 0x223a428c4d510a1 0x1c036488f8826) (w 0x5e002801680db 0x1e3a00cc0050031 0x2c17d478f8952 0xc66009831885f7)) (q (w 0xc5a18dc0130635 0x440ad43178026 0x576008815c82b7 0x512042c00f0109) (w 0x1c03741458012 0x21e007808680df 0x245a3dec2050f79 0x82c478491784ca))))) (q (q (q (q (w 0x2526132856e91e3 0x90a4a5c5150bc1 0x443a142438416 0x1dee007877a8e87) (w 0xa2ddc5bb0005 0x170400145bf8b7e 0x17062e880248007 0x922e7c5cf0049)) (q (w 0x177401d40258baa 0xee2ef803a8ba3 0x15f22eac64d0af9 0x191c2be45dd8c86) (w 0x15f6325857c8bbf 0x181a2f6c6450bd9 0x191430746078c8a 0x177632285dc8c1f))) (q (q (w 0x17fa2f2c6490bc9 0x192430845ff8c92 0x18be324862e8c23 0x17222efc6490bbd) (w 0x19042f345c98c82 0x17c632085f08bcf 0x16ea300c6410c01 0x18ec2df45bb8c82)) (q (w 0x170631d85c08b7f 0x18a22e8c63b0ba1 0x18e431846298c72 0xee31c803a8c63) (w 0x18122f5c61b0bd5 0x186c00146058c36 0x9630d80248007 0x6200bc00d002d)))) (q (q (q (w 0x13400b4019801a 0x660268018802f 0x1dd230dc13f0961 0x70c27d4639854e) (w 0xa9c16c463b89e6 0x190e269856c8c83 0xbfc1f24645882a 0x134419d84e08c8f)) (q (w 0xd9427d46498996 0x31c21e464b826a 0x7602a801c8c9b 0x89a4a6c2070451) (w 0x253e103855d025a 0x122a4a8c2fd0695 0x1572245c48f008a 0x254e255848f840e))) (q (q (w 0x150c4aac0430925 0x4540634957876a 0x256e1d383c692b3 0x4e24aec16d09a1) (w 0x3224afc1e903da 0xeec3b04961822a 0x6ac47d49638782 0xe9c1d8835091f7)) (q (w 0x6760ce84f6874f 0x259639084650e51 0x2594234846f0e31 0x15d42b986f492cb) (w 0x25a614385bc92cf 0x25ae38e852d0e35 0x25b636984650da1 0x11344b7c2f907a9)))))) (q (q (q (q (q (w 0xc64001862a92e3 0x161a4b9c0130732 0x15ec394497589fa 0x15a24bcc57512ef) (w 0x1a84024497b84ba 0x14c02784a28d43 0x25fe269856692fb 0x15aa4c0c3c30665)) (q (w 0x261620c898384ba 0x21024c3c4170691 0xecc192498983fa 0x26360fe82d89317) (w 0x203a4c7c0f508c1 0xf0c38349918c5a 0x26560fe85529327 0x92a4cbc6230c39))) (q (q (w 0xef424e4999811a 0x8524cdc445077b 0x234200499d850e 0x26861e4840d133f) (w 0x220e2598883042d 0x19ec3b049a38282 0x102c2b349a58d46 0x26a62218776934f)) (q (w 0x1d7a1dec44d0779 0xbfa4d5c44f089a 0xfac20a89ad8716 0x26be1e5845507ce) (w 0xcc3c289590879 0xf2c47689af01e2 0x11542c58587039a 0x26be1d6894691db)))) (q (q (q (w 0x162c2c388eb0871 0x1bc2f385da91d7 0x26ce0a084b49363 0x26d628483c10a99) (w 0x26de146806b0429 0x26e628483c106f5 0xa1c4ddc12105b5 0x12ac0d084f4937b)) (q (w 0x15340fa8962937f 0x103c1a941f58a9e 0x25fe20d897e9383 0xf524e1c4a709e9) (w 0x1dac2dd42ef85de 0x1cfc40789ab05de 0xf6a4e2c3e10bb6 0x1cfc40789ab05f2))) (q (q (w 0x7740bc43db87c2 0x1440bf49c783b2 0xc8420149c9809a 0xa9c37649cb8822) (w 0x203c17785b6939b 0xcc617b833085df 0xbcc40780670b6d 0x26ac1eb83d505f2)) (q (w 0x162a4e7c3e10e7e 0x147436a49d1850a 0x27562ba86da93a7 0xbbe1f082ef0e7d) (w 0x267a4ebc39f07e5 0xfd24ecc3cd0826 0x1741fa406180c2 0x27762e0863493b7))))) (q (q (q (q (w 0x277e083846d0e7d 0x24ba4f0c6890091 0x2604339428d851a 0x922497c013001a) (w 0x5040bd498182d6 0x13424f1c00d0022 0xdc424f49e582e2 0x45421e49e78946)) (q (w 0x1fbe0a887ee93d3 0x27ae1df85010a99 0xf0c43080d90945 0x27be03583d693db) (w 0x179c03749f1889e 0x27a64f4843693e7 0x153a4fac33705fd 0xa1c4c649f78a16))) (q (q (w 0x1d16207874493f3 0x222a4fdc57f086d 0x190a445c08d0826 0x14c4b146438836) (w 0xf241e5896493fb 0x28061e186b893ff 0xf9a501c3790a99 0x21a502c3cb08aa)) (q (w 0x10241f2408780ba 0x37424f4a078792 0xc1c1f94a098246 0xf041bb854c860f) (w 0x282e059843e86ef 0x40624e81010949 0x28362ba89690d8d 0x142c507c5c90b9d)))) (q (q (q (w 0xdfc17f4a118a12 0x275650689d49427 0xf524c0c20b1301 0x14244d944498892) (w 0x3c1fb4a0d85f2 0x5044e44a158026 0x14c0288552942f 0x286e0a0884e9433)) (q (w 0x66250ec1cd0545 0xbac1f24a1f8366 0x288e1d883269443 0x6c1a74a258806) (w 0x8dc0ed8238944f 0xe74083873e9453 0x121c29b85ac9457 0x28be12b8248945b))) (q (q (w 0x9ea518c36d05f5 0xac41f04a338582 0x12ba51ac2371452 0x7041414a219442) (w 0x118c1f94a3784fa 0xa741c580329473 0x11542c585870536 0xe2c2c34a3b91da)) (q (w 0xa6c14e88e70066 0x28fe2bb8732947b 0x290614f82a10065 0x1d0618983150e81) (w 0x98c521c0750451 0x291e0a184b0948b 0x10f2524c1130595 0xbcc3ac4a4b875a))))))) (q (q (q (q (q (q (w 0x50c0358a4d85f2 0x134c1924a4f8ed6 0x294e29685a694a3 0x49252ac51d0f0d) (w 0x295e05880ad0216 0x5e2320c1fd0c81 0x9942b54a5983fa 0x163a52ec41314b7)) (q (w 0x22c0924a5f90f6 0x8d2530c0b1015a 0x6a427a4a638566 0x17660a185d894cb) (w 0x299e3af81050e7d 0x12ba534c3c30949 0x24c42a74a6b87a6 0xb542524a6d83ee))) (q (q (w 0x10442004a6f8aa6 0x37c06d83d694e3 0x36406a83d694e7 0xf5253aca7305b6) (w 0x154a53bc36f06e2 0xb6253cc1f71262 0x1f6a53dc2df01ae 0xaac4de47db8a46)) (q (w 0x29f623185ac937b 0xd5a53fc6270631 0x1dec1fa4a8185ca 0x2a162e086169507) (w 0x1154543c3cb07d5 0xbd41b8832e9513 0x2a2e26a856c86e3 0x2082546c10b0121)))) (q (q (q (w 0xc241f94821854e 0x7bc167447988f2 0x283e5078016951f 0x852548c1a90505) (w 0x48c16d4a93851e 0x29a254bc291152b 0x29a6148821501ba 0xb6254cc167099d)) (q (w 0xa3c1098a9b836a 0xc3c3b6815c953b 0x2a86161827a953f 0x7f4551c3c30aa5) (w 0x20f641e85ba954b 0x2a9e2c384fd1015 0x1d62554c54b05c1 0x75416c4aab80ba))) (q (q (w 0x1d563aa815a955b 0x56a556c1db1559 0xb042d64aaf8c12 0x2ace0f081fe9563) (w 0x2ad629984830b59 0x1d8255bc46507e9 0x27f255cc2b5056e 0x25d42574abb83ee)) (q (w 0xbb42594abd8882 0x7e409f8178957f 0x54403d82509583 0x2b1624084009587) (w 0xc34563c46507e5 0x216444382d89593 0x14c4532488783fa 0x4fc3ac4a65894e))))) (q (q (q (q (w 0x5544e384bc9597 0xfdc1ce83f4959b 0xc4c1ad82e8873b 0xbcc3ab4acf8f42) (w 0x11bc24e475785f2 0x11ec15b859a95a3 0x129c29684d088f7 0x2b560e381fe95a7)) (q (w 0x2a256bc37f06c9 0x293c1eb4ad9882e 0x27464e88214949f 0x14841198a9d139d) (w 0x193c25d83f7097e 0x1e8441286690096 0x110c3b5874095b7 0xabc153873f0bbe))) (q (q (w 0x138c56d8313114e 0x135c35287a1108e 0x2094334804b0c9e 0xac20b830295b7) (w 0x15402d8305069a 0xa9451c85ac95bb 0x1a740a8868d046a 0x14b43e684cb0faa)) (q (w 0x211a56fc847094e 0x12c409684fd09ea 0x12ec09d81290a26 0x1a9425f8151031a) (w 0x16402a8add15be 0x1a7456d868c95bb 0xfca56dc41104b2 0x7ec3b04adf85c6)))) (q (q (q (w 0xb6c17081d715c3 0x12c327858f050a 0x1dd438d4ae38cd2 0x1b2431c86ca8eeb) (w 0x1b5a572c6b30daa 0x113c24f4ae78a2a 0x11345684ae98246 0x292c4024aeb8782)) (q (w 0x2425a4a4b8796 0x1a3402444b58016 0x2bbe0b384ca95db 0x2bc63a482a10b15) (w 0xca579c2051485 0xf9257ac38d01ea 0x18fa57bc3c90816 0xa5c0194af98b86))) (q (q (w 0x8141138295852a 0x2bee0d584f8852f 0xf9a487c299121d 0xac4674afd80ea) (w 0x2bfe43280a8919f 0x1a32580c05700aa 0x1a1412c87d70ef6 0x227c17584b30282)) (q (w 0x2bc1f98313062a 0x1d44f083f500f6 0xfc32788cf1602 0xf402b80550096) (w 0xd4244fc46f0082 0x11bc02d80550e96 0x1d443889e0919f 0xf402083d90d32)))))) (q (q (q (q (q (w 0xd2a580c065007e 0x2a458082eb0e96 0x11bc02d805700aa 0x1ec35284d70d0a) (w 0x11bc1fa889f119e 0x233e04880ae913f 0x2c061ec80650151 0x15cc35083cb0c8d)) (q (w 0xfc01e80410056 0x15417b8b008c8f 0x1a62580c07b00ae 0x1a540848b010c8e) (w 0x2ba44fc8fd113e 0x2c0602b805504aa 0x15c02a803d119d 0x63449480a89607))) (q (q (w 0x84c10a813b00ca 0x24a602c805700aa 0x1ac2582c7ed0995 0x144244cc8990b5e) (w 0x22642c38b078956 0x22662d980290056 0x4242ab88b707c9 0x2c24175860a9613)) (q (w 0x5440c64b098d52 0x9440c0824a9617 0x2c262558b08961b 0x2c3e2c7828505b1) (w 0xb62588c4fd0a8e 0x22dc1a54b13836e 0xac181805b00aa 0x10425b83291612)))) (q (q (q (w 0x3740ee8a66962b 0x12ec25f83f706e2 0x20340dd83d507b2 0x1e6440582f7061a) (w 0x1a743d08b150d2a 0x1a64334804b0c9e 0xc1412243719612 0x9161b8855707fe)) (q (w 0x299e014802b160d 0x194110821513c1 0xf402080af0152 0xa1402b8055007e) (w 0xd2c1fe8a670b1e 0xc0c084805b00aa 0x2c2412283710056 0x20de14c8836848b))) (q (q (w 0x50434284db1251 0x234346883713c2 0x13f403d858f050a 0xc9c3cc880b0806) (w 0xf402082450d2a 0x1a640848557007e 0xdc444c84b71612 0xdc655484a2848b)) (q (w 0x1a92122c8b70489 0x1a82122c2450952 0x1a4410485731202 0x22660fe82e0906f) (w 0x1532442c88505b1 0x275a45bc3950742 0x4bc14143a18742 0x7dc5704929859e))))) (q (q (q (q (w 0x19a4025864f13af 0x154013886294cf 0x5a4270486380ae 0x1e42570c4d10992) (w 0x10401583cb06ca 0x85403a8688960f 0x9942b64b0980ca 0x2c5e20a8b1589b2)) (q (w 0x16cc01582ff15ed 0x10641328b029633 0x132258bcb171632 0x144c352830509aa) (w 0x9142cd880d07e6 0x2c0c20d869508de 0x1a7434682b304ca 0x89409781889607))) (q (q (w 0x13fc35484f50b1e 0x150c28e882709fa 0x1efc26a86950d4a 0x104c05888630f5e) (w 0x16cc58b8b0304ca 0x15c02a803f0082 0x16ce2c8824500b2 0x202c1ea81bb1355)) (q (w 0xbdc025864f157e 0x142c227875e8f5f 0x14742a689b50eee 0x171c31187af0636) (w 0xcd419780170b8a 0x12c32783c305ee 0x135c3e6431b8fb6 0x914289851d0d4a)))) (q (q (q (w 0x1a84231890c8f5f 0x8dc2b9859b00f6 0xc6c34a84110f5e 0xfc01e804107de) (w 0x204c352431b82ea 0x107418285130a3a 0x11bc44f83f30b36 0x9141e8831b0d3a)) (q (w 0xfcc3f78a628637 0x191a3f7c24508de 0x1fbc34e840d0f5e 0x144c28e86a50212) (w 0x1a7420684008c8f 0x1ec231846f13fe 0x1a6432382370b36 0x16cc15985910636))) (q (q (w 0x6ac27a431b8d1a 0x504348881b0b67 0x91402089e10aea 0xc6c342803f007a) (w 0x1ebe0d5890e8c8f 0x1aa432385750d22 0x144c2c882cf0a2e 0x12c2323c03d007e)) (q (w 0x13f42a747ef8372 0xacc16c82850b1e 0x7f432381090d1a 0x203a18dc31b0d0a) (w 0x82448046478a16 0x11bc34886a10d3a 0x1042cd85750ae6 0x218e122803f007a))))))))) (q (q (q (q (q (q (q (q (w 0x82410189d50d21 0x218e431831a921b 0x1ec1e688fd0d39 0x49c0d5824d11d2) (w 0x9142ae8027044e 0x1042ba8836957f 0x20de122803f007a 0xc6a581c203145d)) (q (w 0x53c09c4b17906e 0x20de41b869c9633 0x9440a888f1107d 0x20dc23783f500f6) (w 0xa9415686910412 0x157241bc31b10c6 0xc14570483f960e 0x218e122832b07e6))) (q (q (w 0x5f43af85c70031 0x54434281fd1582 0xc1426484d109ae 0x1a645748aeb07e6) (w 0x914025864f082e 0x227c23788370a26 0x144c23788630d2a 0x1a72431c31b106e)) (q (w 0x1292431c863162e 0x20da44fc37906e6 0x218c3528ae18a3a 0x275441f869090c7) (w 0x29a41fc245112a 0x15c02a885b10ca 0xb3414c8abe90cb 0x21941fa807b0f76)))) (q (q (q (w 0x20fc237803f007a 0x243412e85170d52 0x218c57086a510a2 0x164418d88370a26) (w 0x20fe101855c906f 0xc6c41b888f0d39 0x22741f5431b90c6 0x159a41bc513160e)) (q (w 0x13fc2a748518b5e 0x211c43e860a90c7 0x154268852d0d52 0x91418d86b100b6) (w 0x1db63b6815a90cb 0x153243ec5131549 0x22561e1888f89fe 0x12c44ecaf90a55))) (q (q (w 0xc0c1a9490d8cd2 0x2afe22183d686a7 0x2a9a570c2050ab9 0x1d443ee4aa78212) (w 0x97c03a80b1081a 0x161c27e805700aa 0x1f7655386990212 0xa8c5838b0907d5)) (q (w 0x153428984af05d6 0x9c55386990fba 0x161c28884fd0786 0x162c14280290056) (w 0x232434247dd8212 0xf0c2c384fd0fba 0x221c35847dd8212 0x80c39c48878636))))) (q (q (q (q (w 0x2a9c41a868c954f 0x15c12f891d00f6 0x58446f868c95f3 0x2be4112818902a2) (w 0x97c348805900aa 0xa1414c88870d0a 0x4242c3858b09fa 0x153c54b8a66910f)) (q (w 0x144c1528975136a 0x1ac408485a50b52 0xfd423184710636 0x1ec208869d073a) (w 0x15c02a891d0162 0xfc01e888713c2 0x27444f049758082 0x194020803f007a))) (q (q (w 0x2be60b0824894cf 0x221c0848a6712e9 0x42403289d092eb 0x10401f803d13c2) (w 0x299e2e985d493a3 0x2a4c1eb844d0886 0x27c418d804b0c9e 0xf543ab84b0962f)) (q (w 0x12c327806914d6 0xa1c58b4b1b8cd2 0x14442718b1b042a 0x27c4014802b09fa) (w 0xf5422185dc963b 0x1d5c27f8509101e 0x9a40a180691636 0xa141518213042a)))) (q (q (q (w 0x193c4f88b1d0b1a 0x19a40258029004e 0xfc01e89e10212 0x242013c31b0082) (w 0x2b641f38b1d8792 0x27440138699082e 0x15c02a897504b2 0x9e01e88870212)) (q (w 0x4242c384fd1101 0x221c4f080270d0a 0x1a54020803f007a 0xf343d640278fba) (w 0xf9a3eec07b0f5b 0x4245104887882e 0x217413e497589fa 0x163c4ba855b0796))) (q (q (w 0x2c1c439485d8212 0x1444122885d0b3e 0x1ac401581090b1e 0x217601480270636) (w 0x1a541e188370a99 0x20de08484170146 0x163c27e851110ba 0x217608480290056)) (q (w 0xf41f38b1d0151 0x5a4bac05700aa 0xcbc19a830911f2 0xf0c53c8837095a) (w 0x105c34e8695104a 0x2c244ba8847081a 0x12c42e82850426 0x99c0ba81090cd2)))))) (q (q (q (q (q (w 0x2b7241bc231041e 0x217618d86b115b6 0x5c42e87c30d29 0x1424285875f0b8e) (w 0x211c2718b171636 0x99c0ba804b0c9e 0x1f0e4f88231041e 0xcd44058a11002d)) (q (w 0x12c32782f70786 0x154015835291f3 0xc4425d435380b6 0x28d428f85bb0623) (w 0x19403480a900f6 0x142c58b85cf101e 0x12c32784ff0a12 0x27c4334805700aa))) (q (q (w 0x1f263e4834a92eb 0x12bc58b82eb0a2a 0x135c35289751636 0x1f0c47c869506a6) (w 0x5d441b869913e2 0x16c02a820f04ce 0xa4a1a9c23104d2 0x29ec56087c3950a)) (q (w 0x193c157815305b2 0x5f241bc1fd0096 0x55c2e289758032 0x208c41b890d07c2) (w 0x210427183970782 0x13f428885550a9e 0xa64342858f03fa 0xac1a9868904be)))) (q (q (q (w 0x424334804b0052 0x1d02014c2690636 0x16b429686a5159a 0xfdc231847100d2) (w 0x281434c83f510ce 0x27434e8ab70d42 0x94403d8095011a 0x286c0bc86a902a2)) (q (w 0x2784342814103fa 0x95412c82090582 0x193c02080290d1a 0x19a4025803f007a) (w 0x1a12014c31b0d62 0x95412c89e112d2 0x25601f803d0082 0x208c2c789631195))) (q (q (w 0x54c14282890516 0x12c327864103fa 0x572145c68d0cd2 0x178c26d8607096e) (w 0xd4e34c806f082e 0xd4c42e88f90d29 0x634032805d0152 0x4ec10a8aad0246)) (q (w 0x278440e82871042 0x1ec145868504be 0xa9c11a823702a2 0xa434880950d1a) (w 0x15401f803d0082 0xa6084805900ae 0x89404ac81b0b1d 0x29c09d881d0d12))))) (q (q (q (q (w 0x8dc0a8807b0312 0x15c02a82a7046a 0xa2e014810900b2 0x1a241a9c2990129) (w 0x1ec0538065042e 0x1a440848057046e 0xa40c4813b0516 0x163a1cbc05500b2)) (q (w 0x4241a945c58532 0x83449143538276 0xd4c4f081290426 0x62409d8397054a) (w 0x15401f803d0082 0xa2c348802900b2 0xb444b1883a80b3 0x2a4c10a82850522))) (q (q (w 0x8e403d80a700ca 0x15c02a804b0c9e 0x54401481090cd2 0xb4615882af00b2) (w 0xa641028353044d 0x1a4401482d10d12 0x1640a882350516 0x232424d83d680b3)) (q (w 0x19403a84fd0d32 0xa4084894d0b1e 0x7f416c828505be 0x85a145c0590d0a) (w 0x27840a08237114a 0xfc01e80410516 0x1a14014805700aa 0xfec048428b80b2)))) (q (q (q (w 0x29c058852d09a2 0x5440ab80650d4a 0x286c0bc82170d52 0x15c02a803d0282) (w 0x7f41188029048a 0xc6c35880590d0a 0x814094822680b3 0x1643448299121e)) (q (w 0xa2c15282a70d22 0x1d4c11340598052 0x80c01481090b1e 0x137210bc0590d1a) (w 0x49c181834d10ca 0xc141e58aa7083a 0x1a7455b83f70d42 0x29c058807b011a))) (q (q (w 0xf4020802b044a 0x16c02b8055007e 0x914101855d0052 0xae10b80590d1a) (w 0x1ec04b886d07ed 0x13d202dc05b00aa 0x211c2cf828b825e 0x16c580824b049a)) (q (w 0x1a5435083cd0d3a 0xf5c17582f70886 0x19403a869907b2 0x85c2c0802b0456) (w 0xf402082030aba 0xa40138245007e 0xc6c35880590d1a 0x16e1ee885a8057))))))) (q (q (q (q (q (q (w 0x85e104885f0429 0x1a8434e807b156d 0x16c1e583c9015e 0x19410b855d10b6) (w 0xa4122805700aa 0xac4f080590d1a 0x16e020803f007a 0x12540fb88f715c5)) (q (w 0x273c226844f092e 0x12c3278a9307ae 0xac4f081090cd2 0x1a841e58699073a) (w 0xf401f8041156e 0x1a7403d83f508e2 0x15402d80a7011a 0x16434680570052))) (q (q (w 0xf5452784b0842f 0x19a4025864f14d6 0xfc01e802b13c2 0x125c41e42d18082) (w 0x14242858ae30b9e 0x1ac03482d109fa 0xfd434c8471042e 0x12c32783cb073a)) (q (w 0xac4f081090cd2 0x23434e8ab70d42 0x29c03d80590d1a 0xa402b805500b6) (w 0x22c401e803f0082 0xa602c868d048a 0x1ac401485af004d 0x97c11540278636)))) (q (q (q (w 0x932015c0750053 0xf6101808d04aa 0xfe10482c10491 0x20c2020c3c90ab9) (w 0xc34197404b8242 0x15e01387ca80ab 0x1fec02cc0270091 0x4261d5832680b7)) (q (w 0x28c210bc2091465 0x12ac57d424585ca 0xc6e254895c85a3 0x25ca1a9c0131455) (w 0x19844d242e785ce 0xf762ac864a872f 0x1d5a1fdc0130e81 0x24565464b8012))) (q (q (w 0x14ec023853c8c9f 0x9c07280328a77 0x141e2838a468a7b 0x12601384890091) (w 0x642334c1ed00b1 0x45c3c646858036 0x1a360f7853e8d13 0x1692348c5350b4d)) (q (w 0x1a4234ac4870a66 0x65427d4691858e 0x1a760b282488d33 0xdf61d1837d0789) (w 0x1c121d1cae70da9 0x45c16546a5912e 0x1ac60a086b68d53 0x27f23a0c5750d95))))) (q (q (q (q (w 0x275436547578242 0x1fee2b886d68f97 0xf8240dc01b0699 0xcba418c80f14da) (w 0x5121dfc3bf05ea 0x15e436b483782ae 0x56c30385fc9077 0x1e84453483d828a)) (q (w 0x216e00d8188908f 0xffa42ec5770dad 0x30c140485f863a 0x21b6089843890cb) (w 0x21b2452c5730db5 0x15c436d486d8236 0x23e608880c691ef 0x1e7a486c5390b59))) (q (q (w 0xeac1b2479f89ae 0x9c57885869247 0x116c520893492bb 0x8b24b1c02708b2) (w 0x269610189738ea2 0x193c4e8c05d1069 0x28462bd86790d3e 0xf5c508825f0d7d)) (q (w 0x4ec17982f9045e 0x1b942bd84b107aa 0x33c27e8441134a 0x117c387858901e6) (w 0x15ec4ae8963126a 0x17942f749a5804e 0x276c3a1808500da 0x127438c83bb07ea)))) (q (q (q (w 0x1a7c23184891412 0x229a3a1c0f90cbe 0x28863d08a11854e 0x12ec17187430b51) (w 0x1a841ea83d7097a 0x1c8c28985350a66 0x169c2bd897914a6 0xb8c555474392f2)) (q (w 0x12ec11b812303f6 0xf541eb82db05b2 0x1a8439182c90dca 0x144c0f785330a5a) (w 0x1c3c3a182a510fe 0x1614473836b0702 0x2694142829f1482 0x15ec34f865f0cf2))) (q (q (w 0x258c220820f12f2 0x27da33cc02712ba 0x1e1c35b474383f6 0xf5c032822b04be) (w 0x12ac10384f90252 0x1bdc02c82c90dba 0x144c0f785330a5a 0x29041c0844110fe)) (q (w 0x1bf414f88e70de2 0xa644ae896312ce 0x21fe01386790b12 0x16a44a98489079d) (w 0x13cc0f4853300b2 0xa7c47384ab09f2 0x259c37e8a410702 0x162414c895d12c6)))))) (q (q (q (q (q (w 0x19e6013887f0cf2 0x161427e820712e5 0x257433c874901e6 0xacc2cd4585804e) (w 0x21fe229843c8cf3 0xb0c13d81e90b59 0x269607488f892e7 0xf3421f87ad086e)) (q (w 0x132a515c3af13ef 0x9c12684cd0d12 0x1da41b0843a8d13 0xa7414d82710066) (w 0x10441ff4a31804e 0x9c3a484f49467 0x1f4408d8818948f 0x206601385a70b4a))) (q (q (w 0x29ae269841b0691 0x29e60e681cb045d 0x239a14ac0270529 0x19a412848e7804e) (w 0x1dc60138770950b 0x1624549c1cb0459 0x2662553c0271482 0x39c0644aab84b2)) (q (w 0x173c05b85da9597 0x290c2ad83e6816f 0x3be03a80ed01de 0x2b361e4840d07d1) (w 0x9c22b84530065 0x2b6618f84ce88a7 0x1d223b3c0270ecd 0x9c3b24749804e)))) (q (q (q (w 0xce01380328ecb 0x1e2a3c6c0270f19 0x9c3c9478b804e 0x1da601387688f27) (w 0x23b247dc02711f5 0x9c47548ed804e 0x24d6013893491d7 0x28f2520c0271481)) (q (w 0x9c51d4a3d804e 0xa5e01382969477 0x1b5a013c02715e9 0x67c13d48f791ee) (w 0x32401981130536 0x48c4da85d295b7 0xa9c0a282db0c06 0x82c36484b30c72))) (q (q (w 0x1b6c296855d0daa 0x12ac34386530aea 0x163c27a82850a26 0x251c25587490342) (w 0x31c4ac8045086e 0x1cc17586cb0196 0xbf41f3853d035e 0x2a6a56ec41707ca)) (q (w 0x6f458941b98372 0x16b41d884d09537 0x28d2571c5570a6e 0x15dc38e407d80fa) (w 0xf2c38c81ab146b 0x1d8c11a4ae78792 0xa942ad85570962 0x2b9c1e482c10dc6))))) (q (q (q (q (w 0x2bc620b83ec8ec7 0x48c22380e100ca 0x7dc38089fd05fa 0x15342a783c303f6) (w 0x239c2d680f90a26 0x2cc01989610192 0xa0c142829d0536 0x19dc32e876304f6)) (q (w 0x2b9c2ad83cb0e32 0x4ec10947638792 0x243c09c82850da2 0x12f42cf815104f6) (w 0x144c299896b1002 0x13fc38e84f505a2 0x156c2ab876309fa 0x1d8e1e48ae70796))) (q (q (w 0x1d8c400c5730e41 0x1d8e1e483cb0e32 0x258614e829b0065 0x25ae2ad80770459) (w 0x2b9e14081130191 0x1bca57ac5390b4d 0x1c643b18afb8af6 0x16223b1c3c90796)) (q (w 0x69c02c4b018386 0x132c4c584cc960f 0x2c260a482269317 0x6b2589c4ff0e39) (w 0x4e41138b178382 0x215622188549637 0x16242c3845d1481 0x15e42bb86f4963b)))) (q (q (q (w 0x24ce14d8932963f 0x137a590c40b1155 0x2c8e3f487eb0836 0xca592c12f09f5) (w 0x2c9e21b80c306c2 0x10e2594c3cb100a 0xe2c0194b27964e 0x2cae3ce8af701e2)) (q (w 0x632596c1690499 0x162597c1310256 0xc92598c5370a72 0x94c34e43a5874a) (w 0x14cc2d64b338406 0x63c0e281fe966b 0x94c5964b378322 0x14dc4a14b398406))) (q (q (w 0x2cee0b784a900b2 0x2cf6101825311e5 0x16259fc6010b9d 0x5fa5a0c5310a5e) (w 0x1620fcc1b903f2 0xed408d8b4383de 0x2d1e31385ce968b 0xafe15e82bf00b1)) (q (w 0x740544b498646 0x23c5984b4b84b2 0x93e044824e811f 0x14dc56c4b4d8592) (w 0x9645a64ad989ae 0x217e204885e969b 0xb825a7c0650429 0x31402c4b518522)))))))) (q (q (q (q (q (q (q (w 0x2d56164805896a7 0x2d662d48b57858e 0x2d6e16382c91675 0x2d6c2d6808f11e1) (w 0x122429c8b3a811f 0xb1c02c4b3b811e 0x206659d881896b7 0x5c412883fd0635)) (q (w 0x16740248b3b8416 0x206624388190b42 0x12a4268408f811e 0x1224243805896bb) (w 0xd32450c8a116bf 0x1104588434d900e 0x1d5e3ab82de96c3 0xaea566c0751599))) (q (q (w 0x171c00b42bb8c32 0x283e0918a0e8c33 0xc8c5b1c08b00b1 0x8ba5b2c3ff0802) (w 0x239c520822f829a 0x2b3403a83e70712 0x103457e4b67881a 0x12a42474b698ec6)) (q (w 0x129c29687cc891f 0x2db62ac822a96d7 0xfaa5b7c52d0b59 0x251c21e4b71969e) (w 0x210a5b9c3cb1496 0x4440484843840a 0x45c088828296eb 0x219614a886496ef)))) (q (q (q (w 0x163a5bcc29d0065 0x182c36b4b7b84e2 0x2dfe5bd843a96fb 0xd745c0c9610b1d) (w 0x1c725c1c48316fe 0x24dc38b4b858c16 0x2e2612f8226970f 0x161a5c5cb7b0879)) (q (w 0x2e3e5c18b8d8b62 0x1b1a5c8cb7b1495 0x182c3954b93931a 0x5445c987d7172b) (w 0x53c142826f0272 0x2e2c2ab85c50b1e 0xc416884d309b2 0xbac18188070602))) (q (q (w 0x2e3c5c1820d054a 0x2e3e2b8872a9707 0x2e0a584c2611611 0x5043614b839722) (w 0x2e5e241843a9723 0xc0c01780c7059a 0x2e0c0238045100e 0x2e6e406871c9733)) (q (w 0x2b405780eb00f1 0x1bdc4fc86d4973b 0x4c42ae4b9f8d82 0x1b325d1c4d11743) (w 0x1b5436886d71296 0x2e9e1a083e6974b 0x292a5d4c1490271 0x2e6417f802f018e))))) (q (q (q (q (w 0x31a5d5c0451706 0x292c1f38bad81ca 0x2eac1a080450796 0x10ea5c1cb831732) (w 0x161a5ccc11b0226 0x2eae063843b0b42 0x2eac21e83cd0925 0x2e6401780c70876)) (q (w 0x2eae5c18303100e 0x2ebe0f781e709e9 0x2e2a5d8c60b0e65 0x228c09c4b8b8aae) (w 0x15c1068b8b1147 0x2dfc08d8059034a 0x2eac5c182eb100e 0xb0c162805896ff))) (q (q (w 0x2eae0d281389717 0x2eb40178ba705fd 0x2dfc1e58b73018e 0x12ac5d74bb38086) (w 0x20125d9cbb3176b 0x1625dbc11b0226 0x2e0c5bf8bb71766 0x2dfc5bd8b729767)) (q (w 0x2edc02c8bb51766 0xc025bdcb8316fe 0x15e43994b7f866e 0x15c437c4b838dfa) (w 0x2e0e5c18bb38aea 0x1caa5dac1570eb9 0x15c45cdc7071736 0x2ee612f8228976f)))) (q (q (q (w 0xc925ddc60b0df1 0x1ac43654bbd866e 0x8ae101822a977f 0x1bca5e0c0470595) (w 0x1dd435e4bc38aea 0x15d439a47758dc6 0x2f1e20983fe978b 0x2e9a5e4c2150db5)) (q (w 0x10dc21c8a13175a 0x134c2a14ba78796 0x2f3614a822c9797 0x2f3e0748113018d) (w 0x2dec22a87ff16f5 0x2f4647c843e96f7 0x25125e9c4550ffd 0x25160d080590956))) (q (q (w 0x16925eac2550455 0x94c1154bd783de 0x3cc07a822c97b3 0x2f6e2ba871681eb) (w 0x275437e4bdd8de2 0x13e41b1854297bf 0x2ebc0d18be189ea 0x2f361028bcc97c7)) (q (w 0x1c4a49dc47f1275 0x73a5f2c3d50c16 0x1caa5f3c1e703c2 0x251a5f4c51d0a2e) (w 0x10dc5d38beb808a 0xbfc1c4843697db 0x2a340564bef9426 0x260402c4a8d8162)))))) (q (q (q (q (q (w 0x9425f8c47d0902 0x2fb44034bf382e2 0x4545d64bf5886e 0x9240b5805897ef) (w 0x2fee12a824897f3 0x203437b4bfd8ab6 0x8b25ffc6ef0de6 0x26fc29e4c01975a)) (q (w 0x2fdc21e4c038872 0x4bc1284c05886e 0x26fc0194c078222 0x13e2605c0c11813) (w 0x13d2606c4ab0342 0x1b72607c4ab160e 0xebc4a34c118566 0x2dcc5fb83e69827))) (q (q (w 0x304c21b4bed97da 0x59c2684bf78b5a 0x9641244c158a72 0x2c1a0b2c05902ca) (w 0x1ffc40384f913d2 0x134260bc4a7127e 0x12045a084f5025e 0x16260cc4a707fe)) (q (w 0x167456984f503ca 0x129c49f8a53090a 0xbc4ac41e596de 0x284c17f8bef10fe) (w 0x150a43fc4d7182e 0x2e9c6018c1b8086 0x300e21b836307ce 0x6720a3c1470271)))) (q (q (q (w 0x15d437b419d8a6a 0x13e260fc51d183b 0x10ea610c4f303d2 0x308e0638b07076a) (w 0xc6a612c5790e61 0x22fc2c74c278a72 0x2fd42418947087a 0x2f4c5c64c2997a6)) (q (w 0xbc3264c299852 0x124a326c303100e 0xd0419b8c1903ca 0x305c43f84e1174e) (w 0x30a45e98b7b127e 0x19365e9864c90ff 0x16c4525859d181d 0x28142c38ba7175a))) (q (q (w 0x21fc26d83410c9a 0xfea326cc2917a6 0x85456e487f8102 0xa1452084850872) (w 0x1144a383610b1e 0x284c1a08a0500ca 0x2f4c32689e9100e 0x19365e985870b62)) (q (w 0x2e12525c31b00b1 0x2fe44674aff95fe 0x4944718aff0442 0x156c5bd82eb0906) (w 0xd0c1a0858f079a 0x31c21d84630602 0x201c5e98303005e 0x2bfe5c1864d0796))))) (q (q (q (q (w 0x2bfc2798c2309f1 0xbc403855717a6 0x2bfe32683cb0606 0x16b429f84c31145) (w 0x1145bd82eb090a 0x2e0c0218031035a 0xc0c57f855b0aae 0xf520d6c64d0796)) (q (w 0x1b825fcc3d901ba 0x2cfc0a24c17854e 0x12cc257850b167f 0x30a612f81889833) (w 0x79426e88e315aa 0xd0c2c78b7f16f6 0x4bc5e983030602 0x201c0d684f90252))) (q (q (w 0x10c32685570796 0x2f4c2c385b115fe 0x19362ad895e835b 0x1c44386880d0dfd) (w 0x1b7c40686e695ff 0x20e618688389857 0x1b9c374894b0dc5 0x3040194c2d8dbe)) (q (w 0x30be27881a10876 0x1532618c8990d79 0x10ea0dbc553036e 0x1baa609c5ad1826) (w 0x1b14375c72d0c72 0x10f424189469867 0x94c1134c358872 0x1cc1f34c378406)))) (q (q (q (w 0x30ee08884069873 0x1bf23d9c3cd0f65 0x23e421c49cd939a 0x10f44f480c6987b) (w 0x98c1134c3f8ab6 0x310e15386e69883 0x311636089690da9 0x16bc47687ff0b0d)) (q (w 0x1145d64c47835a 0xf2c6028b73128e 0x1b1c31c86ec9893 0x1ad2625c6fd0e5e) (w 0x1146114c4d93f2 0x308427984f91796 0xf2c60283e69797 0x255602389549843))) (q (q (w 0x2f2e2ab8bcb1705 0x1574602812d16d9 0x158c62383011796 0x29041bf8c3f0b0e) (w 0x2f4c0d6858f0542 0x163c520837f1842 0x6b45e985870ac2 0x2fc44ab89be96db)) (q (w 0x2f2e43886b6937f 0xcc4df8ae513aa 0x136426980f11806 0xbfc1e58a0517da) (w 0x158c5b688e30606 0x2f4c2c3858f0ac2 0x2dec17581ad188e 0x26fe2428058835b))))))) (q (q (q (q (q (q (w 0x26fa5b6cbab00b1 0x9d40d28c13172e 0x3142428c12937f 0x2fb62e281ac9757) (w 0x2fc611680a3044d 0x2f323ffc7ff17d9 0xf8c22982951226 0x8143ff8bed0712)) (q (w 0xa0a1c4c1ad16f6 0x226436143e38356 0x226661586e28fff 0x4e421884c30b59) (w 0x156c2ab89bf0506 0x246c5718b6c9227 0x156c2ab8bab1226 0x201c0d68b7b03ca))) (q (q (w 0xc0426b814f16fe 0xf2c18180310712 0x12f45ca41e5971a 0x16b428988a302a2) (w 0x2dec4df82830862 0x163c1e588070aae 0xbac2ad81e5035a 0xf2c40382d1171a)) (q (w 0xcb619681e5835a 0x228e36388710db5 0x15c436b88710d85 0x1364175832d1146) (w 0xf2c1c481e50602 0x6b41e5880705a2 0xcb60cf813883cb 0x1342451c4a910e5)))) (q (q (q (w 0x6b2489c3b1076a 0x1b0a4dfc1e51146 0x163a5b6c6d70b7a 0x6b45938b7f8536) (w 0x3141414b9583ca 0x6ac5f6c0591757 0xacc3744c03841a 0xdfc06180329827)) (q (w 0x2a2611c4370872 0xbf403c816516ea 0x9ec14d8033024a 0x2fdc2418059034a) (w 0xd041a183371276 0xe245bd84dd09b6 0x30c062820d137e 0xcde0d681e5186a))) (q (q (w 0x58412481830271 0xcde19b8b8c8683 0x8341f149bf972a 0x2dd613a84f887c7) (w 0xf8a488c20d1221 0x26fc5fbc2d10866 0xcde19b81ad16f6 0x2e540d68b7b17ed)) (q (w 0x1c745f485e0937f 0x2e5639587330e0e 0x1c825dbcbb70e5d 0x2edc2b8870b101a) (w 0x2b25cac2fd172a 0x2e5418080790686 0xd0e14d80330122 0x2e561e185150aa5))))) (q (q (q (q (w 0x1ccc4c98be90aa5 0x1cbc5ca870a976f 0x80426c8bb70ae2 0x11f402c81f103e6) (w 0x4cc29d82490686 0x15842b1855d0efa 0x9d414d85870b5e 0x10f44f480c304e6)) (q (w 0xe245bd8463135e 0x26fc19b81e5035a 0xa6c61142018b1e 0x7940d6858f0402) (w 0x79614a827a835b 0x1aea100cc1509c1 0x209a139c6cf0282 0x300214ac4ff0a2e))) (q (q (w 0x2f4c0d64337917e 0x9fe14d827e835b 0x1b7a1a1c1210e7d 0x1bbc35c87050c72) (w 0x1c4c50d86ce8713 0x2ed4376453b8d76 0x26be39786c70e66 0x2f3410281bf03c9)) (q (w 0x1aec0ab86e0837f 0x26fe1e186fe83cb 0x2dee2ad842d146d 0x2e5637c85710df9) (w 0x1c2a5dbc2ad1399 0x1d41f54bcd9546 0x3006084840697ef 0xf9260ac55b0505)))) (q (q (q (w 0xf2c2298c23882e 0xa0c0f88b52986b 0xcec20041f1841a 0x5ac5f04b53880e) (w 0xf2c39b4be1825e 0x2e5261fc4170e6f 0x263435a4b958aea 0x313e4c9854c988f)) (q (w 0x12ea628c5750de1 0xe6c5404c5387f6 0x315609184a48737 0x11d44e74c579356) (w 0x1f0c4dd873e98b3 0x21ec0d64c5b8ebe 0xd841c74c5d85d6 0x2c9e3b48b2698bf))) (q (q (w 0x31860098011097d 0x12ba631c1a30065 0x30c6314c6586f2 0x163a631c27d04f6) (w 0x24cc5bc4c679482 0xe4c25d493398c6 0x13c02882de96f3 0x31a600c817e98c7)) (q (w 0x23ea594c4531651 0xca47dc4ab041a 0x13e2432c20510ca 0x21964328c6b86c2) (w 0xcd2636c36105a1 0xc341994c6f802e 0x136029804d0d36 0xb6257cc20b15f1)))))) (q (q (q (q (q (w 0xbcc5fc4c71850e 0x15c43834c73862e 0x31de1e583e498eb 0x10ea0cdc19b04f5) (w 0x8341404c79818e 0xcb6106832c98f7 0x2196096812910c9 0x8a263ec41715f9)) (q (w 0x4e2075c0eb01da 0x29e422940ed8356 0x29e631d8b2888a7 0x1d224b1c96312b9) (w 0x13b409c4c7f80e2 0x604072843b0956 0x319c1508227045a 0xa645c14181805e))) (q (q (w 0x53414b8b949903 0x162a5cac4590ed2 0x258c12f8b951902 0x31625cac4dd0b62) (w 0x72449a4c598fb6 0x32062d8876908b6 0xacc33c815918b1 0x1bdc37886dd097a)) (q (w 0x316650c85750ce2 0x320e2d8845b1269 0x62460e81510fad 0x307c62c4c858036) (w 0x71c64282590f4a 0x6bc6408c830536 0x136c26e84550ed2 0x1d242c74c1f972a)))) (q (q (q (w 0x147462e87c898b3 0x14742a683b90f93 0x320e2d8858a9903 0x11bc33c4c85983e) (w 0x104436e86f3190f 0x6c12c87c90aea 0x307c2c347c98a3a 0x1f244814c1f8b62)) (q (w 0x32041a2854f0fae 0x13743a8851d0036 0xf2c44347c989b6 0x1d9c3e48c1c8faf) (w 0x1f266428c1f09fa 0x2ba42cd82b513f9 0x1c742378ad108f6 0x4400485710e26))) (q (q (w 0x320425e84b10822 0x110422a8769035e 0x2fa400d858b110f 0x1f242d8858909fa) (w 0x1f245c784dd09b6 0x307e1e58c229207 0x221c4b084ff0df1 0x2fa42ba858708b2)) (q (w 0x137426d87c90036 0x273a443c5b11206 0x1c741c9871308f6 0x2ab402987d90ae2) (w 0x12f42a684110022 0x30d400481431902 0xcc1c587fb0962 0x221c27e81cd11de))))) (q (q (q (w 0x2e543e48be90036 0x240c14284dd09b6 0x16223e4c7c9171e 0x10e2443c45912c2) (w 0x12ba481c3cd117e 0x162a5c7c4b10c96 0x1d2422d8b958ece 0xe0c6028a869847)) (q (w 0x161c14c8a410716 0x30d622a83cb0b16 0x26dc40e864b07a9 0x1104443876b0dfa) (w 0x258c36d86810d5e 0x115460f4c818b0e 0x32066408717190b 0x1c5a644c0690c95))) (q (q (w 0x2f240328c89150e 0x33c22d86fd050e 0x1d2461184b1095e 0x1b6c62e8c8109fa) (w 0x2f2634086af12c6 0x174c0ad80b5062d 0x181c311875b07c2 0xeec0a285fd0c06)) (q (w 0x1d7417981f703f6 0x14142a7854d1122 0x30d438b884f1762 0x1a0433386af041e) (w 0x2d6399851509fe 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008532686258180),(11,17717067785),(12,17717329929),(14,13423149193),(18,15089778950057228369924),(19,130306960498860),(20,815249400431673492),(21,959366238378991780),(25,13691617436),(29,14942214005766452543494),(30,118209782390950),(31,1148520721666203814),(32,124259244089522),(36,1148540514956066990),(37,193141617416390632146481496068),(38,117654656983057),(42,463918595744276548),(43,113262516822174),(44,13825851550),(45,71939646596776409353797790),(48,51682885197843),(54,1243022086335799314),(55,1243039678521843730),(62,117570913897313209141035014),(66,1252030385236402194),(67,1252047977422446613),(71,140203236450487),(74,14765490212),(90,5192925802805025538291045287657512),(91,65798368007487139863547262943834980356),(117,828761849185181853),(118,8670987630975558926500),(119,7969952807730373992605),(122,995395035397914781),(128,6174670879),(132,126457461932231),(146,10805821596),(158,8043757814362546061384),(162,1315079681447624741),(163,8338730057169554972838),(173,1324087980348211239),(174,1324114368627277863),(178,7600914342914796363934),(192,39050798727331431049034912450320040093),(205,7010609527555859275949),(206,9408902456310104449197),(214,129758010237125),(219,7382630445),(220,4161118245),(223,7527127368819182772372),(242,7822239234750920949799),(248,589325654989379256912983703718),(250,2231332464749866172671924014989316),(252,34087880695816),(255,11879694508),(256,631424382033583241328196108463),(267,1148521271623344298),(277,828762948898160788),(279,6936804533563641110676),(286,7010591510958325874775),(288,128656282968136),(289,824258248819531924),(290,1459212463790161989),(295,855785096552431775),(313,954862088324022309),(319,855786745283059866),(325,1071986469458690215),(326,51131250548765),(330,8523702345),(331,918837140670292132),(349,122106156644342787438133278),(351,113262516986039),(360,129758144315579),(371,3763473600595984793604),(375,125238035656502422153406953054112239894532),(381,11953868503918762827842),(387,51682885574723),(392,60480052387907),(395,12027664488512367419458),(396,12027736546106405347394),(397,130857387475119),(406,1017916331734122660),(408,46734143701000),(411,6863004044820049281179),(416,70428267776658012605071529),(417,14462598659850205528070),(422,70125519893996081396629640),(425,14462675234789779685392),(440,59929692438560),(443,7382605893),(446,1712331),(452,8486403096098664415304),(459,569483248557709473859642834972),(461,12175278980096028401733),(462,5839118358),(464,7449796687),(465,1053968768722395188),(466,117661771563207),(467,8560293671679284551816),(478,51682751389769),(479,5167980614),(482,14027440332),(483,14027440328),(493,14124629597067598885097520321049706500),(494,8781708644858772160691),(496,14351918195407746891782),(497,129205368479898),(504,193134968324319695793813585926),(509,255041944849009795357267329028),(530,1071986469458731210),(548,50033483948100),(553,71637009259452786955165844),(571,56630956449871),(572,69824827482185),(573,69826371051551),(581,139652943790294),(583,15503868085),(602,884741),(642,7181344845),(643,7181082669),(669,1053958873118212180),(670,112161730027669),(680,130299510521904),(695,1153058407294894249),(702,1801509127295025210),(706,17181794485),(729,1071986469458690235),(730,59379332751396),(731,1769950938648330244),(732,3557007380),(733,1787965337157812228),(734,4026966057),(735,1805979735667294212),(736,14794631044877875544068),(737,15089787958356128956422),(738,129757137559733),(740,3252489),(741,8781713157805590683867),(742,126456320319590),(743,14610163604140780027908),(744,14794640053176776130566),(745,14942204997467551956996),(746,1819523525804507194),(747,128657222451259),(748,434221),(749,14610172612439680614406),(750,1751969531393949754),(751,1769983929903431738),(752,60480052453449),(754,3219733),(755,3252501),(757,3350805),(758,3186967),(760,3252503),(761,1153061706769293471),(762,3186971),(763,3219739),(767,3219749),(768,3252517),(770,3350821),(771,3186983),(773,876612),(775,3186987),(776,3219755),(780,26307002377),(781,7248125993),(783,3219781),(785,3187015),(787,3252551),(788,3318087),(790,3187019),(791,3219787),(792,3318091),(796,56628808704041),(797,1071985919098699949),(800,32989308706857),(801,136904701452472),(802,1121523315104096440),(803,14315164335341316472836),(804,74962182506741867878875302),(805,210470662604424519479910858758),(806,1076484569916891300),(807,188186834760201105790816354310),(820,131405465313438),(828,69826371108919),(834,8560194574893215719590),(836,574474002033287802400930152614),(838,1076488969238724799),(840,1153061708111470767),(842,1153061708111732943),(844,1071985919098699819),(846,7010591510958326538409),(848,981897980142665818),(850,1035937872303792198),(852,860289795624386711),(854,828761849185206333),(856,837761893560393765),(885,9150620988537844490281),(923,986407079945732277),(924,828761849185247380),(925,972895731106496695),(926,1044962122311188649),(927,14462598659850004201478),(928,102266662019124),(929,901165),(930,9187519002281500098761),(931,9408897944465281007823),(932,15906726044),(933,13355434071),(934,140204444598462),(935,140204444598494),(936,1351788),(937,1941669),(938,1541596841306040192501829603557380),(939,200565026485530252135976976388),(940,188186834870841032338734891012),(941,1751936540138848260),(942,7181492262),(943,14499483139698522718212),(944,1582216129875072045039775274549252),(945,14295916630),(946,8781708649255677542556),(947,130307900022971),(948,14832853164),(949,50583239565331),(950,163424407381515613988601249796),(951,129208120131762),(952,140202699612334),(953,1148548762769801437),(954,8486466144293484150846),(955,6174711881),(956,1148548761293119647),(957,2089303614319446410256819423412228),(958,15503868082),(959,1613860),(960,60480320782378),(961,8191345281054270775475),(962,17181548747),(963,60480052191273),(964,855786745484402842),(965,130305752391836),(966,131404995747998),(967,136904701427881),(968,130857655943355),(969,1148549312122773662),(970,2711877),(971,1121518367436087446),(972,5704851492),(973,1121496924677259414),(974,1121517267924459668),(975,8523413693780588830886),(976,6912925775),(977,434181),(978,1474565),(979,3252519),(980,5),(981,60480052387913),(982,1148538315932745878),(983,129205368479925),(984,824258248953872534),(985,986406529182982294),(986,118211795796151),(987,696325),(988,1058466323385409690),(989,1121500773102297238),(990,104466155479194),(991,1121515067961417897),(992,8117540287063797637321),(993,188185324230183448801647394820),(994,598021),(995,7969952807730373984392),(996,9372063010260581572735),(997,1144016572014460980),(998,8781695141208057897161),(999,1153061707843354831),(1000,1153061707843297487),(1001,1148521271623344282),(1002,8781695141208057634985),(1003,990912328840585364),(1004,8523669574),(1005,8523472958),(1006,1148538315932745751),(1007,71939794188723605458084010),(1008,6308831264),(1009,61029204082720),(1010,136904768676024),(1011,1736709),(1012,140754200363189),(1013,140754200232117),(1014,11207688247),(1015,7248257069),(1016,50583642497056),(1017,1040432681274720406),(1018,1071983720075411495),(1019,828762948696875158),(1020,8560118008751278293128),(1021,128654941085748),(1022,8191340772507713487006),(1023,1053934678895460384),(1024,139652338770006),(1025,70126220762173494508462216),(1026,999920078253891738),(1027,14228742341),(1028,69521204589670402503540886),(1029,7248453705),(1030,56631157776457),(1031,14315015698961427202052),(1032,47833655304200),(1033,8781690634857973596329),(1034,6107603012),(1035,7181344841),(1036,1148544913539522743),(1037,8560226109437932765353),(1038,3959857188),(1039,16040386663),(1040,32439284441120),(1041,3691380767),(1042,5838921759),(1043,7382859849),(1044,3020202016),(1045,13355376662),(1046,7248388169),(1047,56630687998025),(1048,17946160159228959439340568004702289924),(1049,7248453709),(1050,3959873558),(1051,88255385108873683681992741),(1052,463918595274367017),(1053,128654940528692),(1054,16322417233370934451429413),(1055,124258908299445),(1056,7248355376),(1057,102816485245076),(1058,70730351788228314702381210),(1059,255041944664614425957970788356),(1060,127558852591799),(1061,1071983720075411639),(1062,15839494205),(1063,876580),(1064,140204444549336),(1065,16040648807),(1066,50033618231376),(1067,50583642497097),(1068,7382859817),(1069,7416419876731041923236),(1070,128654940790836),(1071,8191322759759008489673),(1072,6308986953),(1073,7382851632),(1074,71335294313368899676373157),(1075,3557105684),(1076,9999974485),(1077,17181409389),(1078,990912328639176863),(1079,2751774728),(1080,4563836969),(1081,15168323771),(1082,129208120131771),(1083,46734613487686),(1084,15772303547),(1085,1941572),(1086,16039616553),(1087,2089303612203420357024252308881412),(1088,7248191529),(1089,972894631593680932),(1090,1153061699587637296),(1091,1153051261811777723),(1092,463901001410486308),(1093,1121514516997472392),(1094,15772303543),(1095,7382851664),(1096,7181492294),(1097,124259512524978),(1098,7382851657),(1099,5704851526),(1100,8486466154190028390454),(1101,10133946423),(1102,2555858464789129534723152861593606),(1103,7315496992),(1104,9408879927317589729454),(1105,15503868091),(1106,139650057068596),(1107,2089303614319446441790812438183940),(1108,17181802557),(1109,999917878962200774),(1110,56630687899716),(1111,1071984270166999209),(1112,15168323767),(1113,1153061708111864030),(1114,61028331667488),(1115,7248535631),(1116,129207314866359),(1117,1035947225736921287),(1118,1071986469458690227),(1119,103916332368027),(1120,124258908332215),(1121,9408681751339450286230),(1122,1148520721598955670),(1123,8634076146023964197018),(1124,7248412713),(1125,15905456169),(1126,368676),(1127,65289890294415920855236744),(1128,70730351788228314702274719),(1129,140203706269759),(1130,109963645902920),(1131,128655344173108),(1132,981894675970039877),(1133,128657491050555),(1134,119858982117430),(1135,3959873574),(1136,1144036913717919918),(1137,112712626946228),(1138,51682885640271),(1139,14832804012),(1140,8043627195683929669788),(1141,1153043565163274450),(1142,1153058408503091386),(1143,15906717853),(1144,127006345191574),(1145,8523251547150365376681),(1146,1071985919098437741),(1147,139653681676340),(1148,102265051635863),(1149,130857655845051),(1150,8523538454),(1151,119860995547220),(1152,124259512541362),(1153,67103500542410879978127518),(1154,1148548761561784510),(1155,128657088274516),(1156,128657491918932),(1157,1121515067961442473),(1158,1148544913472209071),(1159,104466155479210),(1160,129205368488123),(1161,1040455773703495846),(1162,136904768561336),(1163,1121506819476553878),(1164,1044962122310475847),(1165,104466222637223),(1166,7416419872882147115156),(1167,116560313409685),(1168,128657088421972),(1169,119860459299015),(1170,8670825501939333480623),(1171,3691388975),(1172,628930063954456742795341447322),(1173,9445881488104787468361),(1174,8560118005452407636017),(1175,1638407),(1176,7449534511),(1177,8670956115124821647538),(1178,140753260478620),(1179,128657088569428),(1180,7969898764534040232084),(1181,1148538315999994054),(1182,1071985919434211494),(1183,1062978720179642575),(1184,8781713157805590667471),(1185,8781690634858913194150),(1186,8707921669111542030494),(1187,128656686538949),(1188,140754200109225),(1189,58830785011785),(1190,103366442524820),(1191,115461338890421),(1192,65289853509026811628535944),(1193,15772303541),(1194,139652943757487),(1195,1144045712428490966),(1196,122608030023835),(1197,14966989000),(1198,140753260740789),(1199,1076484567702298788),(1200,13691756731),(1201,140753260732597),(1202,139652608213087),(1203,14631256191),(1204,3959857193),(1205,7859263338287885222045),(1206,981902378591313972),(1207,6174711885),(1208,696397),(1209,9408839380075791401135),(1210,1188989887265972262),(1211,139652607492155),(1212,17047437371),(1213,140754200363191),(1214,770065),(1215,140754200355017),(1216,104465954169007),(1217,140754200232119),(1218,140754200207543),(1219,8560248631284561658052),(1220,7248355369),(1221,8560329705974331408550),(1222,4161241129),(1223,995415378645057725),(1224,12212086874558538317828),(1225,128656283091025),(1226,7382630441),(1227,2679109),(1228,968378385838825650),(1229,51683154042953),(1230,3959857172),(1231,999917878962176183),(1232,122060220833975),(1233,972894631593680937),(1234,121508518387863),(1235,1153058409375523029),(1236,6107603017),(1237,14499559723433250127876),(1238,15906439365),(1239,9371999958213309300862),(1240,1703915539256622691259447100178438),(1241,59378191736873),(1242,901197),(1243,46733204037661),(1244,50582702866500),(1245,4161241119),(1246,3959857183),(1247,116561655005265),(1248,75264192528649149941842056),(1249,1071986469458731178),(1250,14124629614399364414520497145393496068),(1251,61026049794084),(1252,2751758353),(1253,1040449725517078678),(1254,1144016572148334655),(1255,210473382429295761660389146628),(1256,32439284178963),(1257,1035926878865449012),(1258,139650057699387),(1259,193141617527008043445176549380),(1260,1121518367704539319),(1261,51682885148691),(1262,12876169661212082176004),(1263,118478235595455469220659206),(1264,927840490963058740),(1265,3557105671),(1266,8781690634857772146863),(1267,6308864032),(1268,990912328639266975),(1269,60480320806985),(1270,6308831261),(1271,50583239565341),(1272,5704687645),(1273,1787975233433673746),(1274,128106796474565),(1275,77077212341207866380173498),(1276,34088820318249),(1277,9482693929058885583050),(1278,24482445145825900224364548),(1279,139652272644191),(1280,109962437730344),(1281,60479381307469),(1282,120411020501140),(1283,990910129817329860),(1284,6308470805),(1285,999919527894007835),(1286,46734411997225),(1287,22971214066318568870453252),(1288,2089303614319446428280013556072452),(1289,13624737989),(1290,712711),(1291,3557105681),(1292,901137),(1293,7181082665),(1294,1067457028019355804),(1295,1342130966160039973),(1296,255041944664600915159088676868),(1297,126458804109511),(1298,69521462848593783112138902),(1299,8560262138234951729321),(1300,3691372566),(1301,631421661544606689548570247354),(1302,1148544913002586302),(1303,9187334333254019203238),(1304,8670969634170108092603),(1305,999917328870744262),(1306,128657222492246),(1307,855786745484386458),(1308,14965989446),(1309,1153058408503091397),(1310,1153038615817199803),(1311,139653681234011),(1312,13691756725),(1313,959370087072440498),(1314,1121513417821561010),(1315,1071985919098437788),(1316,860289795624386715),(1317,1071983718733234334),(1318,210470662272342588258800156676),(1319,227806659448066174745609027588),(1320,9187528014428490023111),(1321,1153061708111863998),(1322,69825901027369),(1323,972878685051977864),(1324,2751774756),(1325,140754200232105),(1326,140754200223913),(1327,14765490244),(1328,7969961814927950905480),(1329,8523276326),(1330,1062978720179380399),(1331,2555846080552074081696962081587204),(1332,40135731445789),(1333,9187518994583979081924),(1334,7248207919),(1335,60479314198591),(1336,999917328870744214),(1337,5704753181),(1338,5704761373),(1339,5704917069),(1340,589330491430671611160809783483),(1341,4161142813),(1342,140203706007647),(1343,14647174204573161676866),(1344,12175256455500821782597),(1345,2089320948200522271119745751318532),(1346,72240918636317007984967830),(1347,990912328840544404),(1348,120410819035284),(1349,1121523315305283753),(1350,7969957311330068365448),(1351,1144045709810909342),(1352,8670825501388973662362),(1353,8744603467186022228116),(1354,4161241117),(1355,4161183773),(1356,8781695141206178521257),(1357,7315374125),(1358,4161183789),(1359,16949421711509181412519286739407257604),(1360,9408686257138100986026),(1361,7382573104),(1362,7382573097),(1363,9445651799581023117460),(1364,59928820023328),(1365,968378385771675817),(1366,4026916903),(1367,1765440743830519847),(1368,1148548761762881719),(1369,12819243180),(1370,1148547112294277310),(1371,6107619350),(1372,2576059161281805723769204740505604),(1373,24482555826290342481674244),(1374,17180631108),(1375,6107602964),(1376,3020234790),(1377,855784546460033047),(1378,8080646800015889784982),(1379,6107619398),(1380,56630956449865),(1381,119859452297371),(1382,118211795779765),(1383,817072466263005420091039318083),(1384,69825163092048),(1385,1148547113099509926),(1386,12685025454),(1387,119860593516741),(1388,9408879922918737649830),(1389,8043699253277631938715),(1390,544758000333999636708943159348),(1391,51682885541955),(1392,124258908332213),(1393,9408879925118163730598),(1394,8486340043504723755060),(1395,65893504672012993299824796),(1396,6308929565),(1397,69824827531341),(1398,927841590474686518),(1399,8781695141208057569449),(1400,990909029500354708),(1401,959370087273791669),(1402,1153061707843092655),(1403,1121517267924459716),(1404,104465954169001),(1405,117660227166294),(1406,990910679573217461),(1407,8486466160788306116692),(1408,140750106239147),(1409,1121500773102297254),(1410,8781695141208056643639),(1411,129206442090654),(1412,1121499673456427177),(1413,8560081976655388672039),(1414,8597038522895112151190),(1415,129757136535600),(1416,120953729032254),(1417,128657222639702),(1418,136903694819497),(1419,1053946229137195179),(1420,68310950437828386891301030),(1421,4746643452374087700236693711143076),(1422,140753327792309),(1423,14631256171),(1424,1121518367436087494),(1425,1153058409241026728),(1426,1071985919098699943),(1427,8670969634171383144620),(1428,8670969634171584471212),(1429,75264377018611734270156972),(1430,8523224525002509721750),(1431,1044933531653185672),(1432,140203773452446),(1433,855784546662473897),(1434,1148547112495603902),(1435,8560118008201522495624),(1436,1040432131384615062),(1437,71939609667253416863654063),(1438,1040435979809628329),(1439,188182603630526434778317717508),(1440,131407411994782),(1441,131405465510046),(1442,16040845503),(1443,12064512921968861904900),(1444,8523364145387923792055),(1445,65289373790086006370910356),(1446,1148518521636176031),(1447,9999712309),(1448,29140279623709),(1449,8597182655677521797270),(1450,1148531167496429742),(1451,140201558532279),(1452,1153061707239243959),(1453,1148531167496429726),(1454,130857387475110),(1455,140202699579566),(1456,61030210969662),(1457,118211325837463),(1458,8523395679932775022766),(1459,7933059333876807540905),(1460,990910129817165910),(1461,9408897951063156121801),(1462,1053941280126353468),(1463,1148547113099706558),(1464,8117526774614707372085),(1465,8634067138824910708890),(1466,71335294344902343942168731),(1467,842270998262964375),(1468,60480052404303),(1469,8154447284909244899501),(1470,128654940602420),(1471,129757137559725),(1472,129757137699003),(1473,17047568570),(1474,128657222451268),(1475,139653681938516),(1476,846776247694729380),(1477,140201558532283),(1478,139654621659356),(1479,32644133314793692962357254),(1480,1053934678895403045),(1481,1144006672785063996),(1482,1153051812507123899),(1483,9408830389920309264538),(1484,990912328102305951),(1485,8634112172071532183646),(1486,7969948304130679423112),(1487,8486340042404406280254),(1488,15168323751),(1489,1071983720075509958),(1490,8634112172071532789812),(1491,576947161807529617883995259038),(1492,8338743570717216153766),(1493,8080529691030267969695),(1494,102265185853589),(1495,1062978719843868847),(1497,15704998015),(1498,58830784749609),(1499,1144016572147818555),(1500,846776247694729364),(1501,128655343255610),(1502,1049456374747553989),(1503,837768498012176421),(1504,932350138709885086),(1505,117660227461206),(1506,139654620708923),(1507,1121518367436062918),(1508,77380624459799731868606590),(1509,837761894231523381),(1510,1144024264971501616),(1511,121508854186139),(1512,67103463608383188885536919),(1513,14832853189),(1514,100617461989524),(1515,1153061707239121071),(1516,824258248953856148),(1517,139652204494907),(1518,139652205330516),(1519,1144016572014461054),(1520,628944875251336109587359522983),(1521,5152316418058945409739649749311661),(1522,128657088282692),(1523,8707723493685574607012),(1524,128658296529007),(1525,128656485163167),(1526,66196289538246061134823594),(1527,999919527893991621),(1528,977384485380571300),(1529,8523251546600273993878),(1530,579426366505895801857896915130),(1531,990909030104334517),(1532,5704810525),(1533,855784546662498470),(1534,950363987262218406),(1535,8486466154190296825914),(1536,69521425950599286816833686),(1537,8670956116224333275310),(1538,8117553796212875280533),(1539,7010587004609450205339),(1540,1071986469458509980),(1541,71939794188739549450199195),(1542,129758144315565),(1543,1071986469458526366),(1544,837769594772381754),(1545,1053942376886517823),(1546,950363987530563738),(1547,954863182198333499),(1548,22972099564081151553437700),(1549,1144045712428351647),(1550,126456320483430),(1551,990912328840585412),(1552,8117553799512148492474),(1553,1153051812507115707),(1554,136355146301499),(1555,140203236311215),(1556,6678514081137148854408),(1557,8486403093893734916150),(1558,8634112172071532806198),(1559,591806371361659411921072644255),(1560,963862685005873184),(1561,9150620988541066215483),(1563,846777347407683748),(1564,990910679573217437),(1565,8191322758108935348379),(1566,67103500542408130997485719),(1567,986405429872984245),(1568,1121499673456427172),(1569,1035927976698961979),(1570,1035926881616838715),(1571,819747495319404598),(1572,70730278001253668527489173),(1573,9371981919625544007806),(1574,6715371481656495358005),(1575,1053952271350333546),(1576,116560715833428),(1577,272377941692579388081259544580),(1578,6174670877),(1579,118780098083942008430395396),(1580,129207381754012),(1581,106180727402945769490059087701140614201348),(1583,71335294317890093301997764),(1584,843783),(1585,507921),(1586,6241755204),(1587,129757137698997),(1588,1188989887265972260),(1589,8707921672962852888746),(1590,1062978719374221499),(1591,1188994286990426152),(1592,34088820318256),(1593,98530627521421809893826589),(1594,128656283263048),(1595,990912329042010308),(1596,67103500542403732950991004),(1597,103366643761306),(1598,990909030104375477),(1599,130307899957397),(1601,139654621528252),(1602,120410819076292),(1603,69826371051575),(1604,210470662604424519480112185350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107574,get4 s2107574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb45d8c8250e41 0x6241a582590822 0x199c35789cf0036 0x20940ad4c358d02) (w 0x1c84303c60707c2 0xbec22a8a070c3a 0xc141718c350e2e 0x153c44881f303ee)) (q (w 0x5441dc83c10776 0x1534175813b0286 0x1b6c30584b1097a 0x1ccc27f8515016a) (w 0x13740ba85b11792 0x1a0435784db0656 0x1cfa05ac7c90e5e 0x40629085450202))) (q (q (w 0x1d6a3e4c4ad07b1 0x7542a74acf959e 0x211a5e4c521097a 0x11fc2d2484785e6) (w 0x172e25585ca986b 0x23ea62ecbad150d 0x2d4c6004c818586 0x11fc08b8113087e)) (q (w 0x323606388449917 0x1c4438685e10dfd 0x32462bc8bfe991f 0x2e6a649ca4f1039) (w 0x20c3b04c919922 0x1a8c0268692992b 0x325e15285aa809b 0x2da64cc5790de5)))) (q (q (q (w 0xd8c53c40b78c02 0x317662e880494f3 0x201454381131759 0x79411a86e09937) (w 0x2e9e5d38c5c83cb 0x211264ec1130b59 0x16b2422cb5311f2 0x81c5d44c9f8a7e)) (q (w 0x10e40888b529753 0x45c0574ca1879a 0x2d6c4674ca3821a 0x80c5864ca59946) (w 0x162653c0590112 0xf34645878d1456 0x18ea654c5a903de 0x14540fa4cab86c6))) (q (q (w 0x1ad4337868b0dd2 0x24ee18e893a83eb 0x32b635b88890db9 0x10ea515c3b31455) (w 0x2502657c4e70182 0x252c37c49418a66 0x32c637b86ef0de6 0x32ce02280430a7d)) (q (w 0x193421d83af0a7d 0x26543614cb5866e 0xd843a48c0a996f 0x10e45d384370182) (w 0x1702605c3cb08aa 0x15f44b885d913e2 0x1bc465dc6cb1973 0x240265ec6570d1e))))) (q (q (q (q (w 0x15fc2e54cbf8956 0x2712660c5a50b97 0x1d1c02c4cc383ee 0x16b416482c71982) (w 0x33160a68c369983 0x2e3a660ccc10169 0x8540348c0f09fa 0x1a2c36489f1050e)) (q (w 0x11c11b86e10cde 0x322c03d86a9054a 0x12ca663cb53120a 0x1b3c36886c9108e) (w 0x318c40e86d50cda 0x160c5f3813b1993 0x332e15287690afe 0x19d43868a210dc1))) (q (q (w 0x12bc17c82f10e22 0x66430a85d30a12 0xb6c10a826d01aa 0x33360dc8c63050e) (w 0x1e8453a8c95046d 0x1b3c36886c912e2 0x6e466686d50cda 0x32563d28c631992)) (q (w 0x74466584390166 0x1ba665c2a50f4a 0x179c2e0896f92de 0x9b405d85f90bf6) (w 0x8540e780d5032a 0x31c414381f305b6 0x20c2666cc63035e 0x25c43d08a75095a)))) (q (q (q (w 0x1b3c36886c907aa 0x4ec66686d50cda 0x6bc3d28c631992 0x21b62e5886c999b) (w 0x16942d68ccb0596 0x107c2c884e3197a 0x19bc345864a9997 0x305c15389f107aa)) (q (w 0x3332667cccd103a 0x333666786c9054e 0x31c464a81d304d9 0x331c66541d3850e) (w 0x138c2c8841f197a 0x325605a8c0b09b6 0x258a5f3cbe70595 0x57c5d445cb8b96))) (q (q (w 0x13ac27680c100b2 0x10dc1b08c670e92 0x32542e584390e8e 0x12c20afc0b51982) (w 0x10ac31d44ed828a 0x2c1a2e5c5570ed2 0x9b231dc4f51282 0x3dc05984350d32)) (q (w 0xb6c10a811f00ca 0x13b234cc557050e 0x25c40dc85cf0c02 0x318c34c86cf0962) (w 0x32f434cc7a5019e 0x5d42718591083e 0x18ec27e87490b02 0x172c15285570592)))))) (q (q (q (q (q (w 0x31961ba8c649753 0x17ec2f385c112de 0x85402f80bb0bf2 0x2da4b7c1b918c6) (w 0x5140fb89710f42 0x1b5433686cf0da2 0x318c16c81b912de 0x273a05bc7a51992)) (q (w 0x33c05b496f82b2 0x70407c826d0066 0x18ec14288e3032a 0x32f4152858f09ea) (w 0x70620f859109c6 0x13f43a485810d31 0x164420f8cbd0382 0xa941e6855709c6))) (q (q (w 0x7060ba8ba90b96 0x18ee633836109e5 0x18ec3a481490301 0x16942d685cb0382) (w 0x302c0af85570ab6 0x2d8c5a9415f816a 0x2d429a853309b6 0x2f4458641c182be)) (q (w 0x9b234cc55909de 0x73c0ca84f11416 0xa1c40e81f30276 0x1a6445844f198e2) (w 0x1a6605a859f08b6 0x29d407c81590ec1 0x1b2425e89b50f42 0x19b436786d113c2)))) (q (q (q (w 0x144c2788c630daa 0x3332278c7a5035e 0xaac36488b18ed6 0x1a642788c17054e) (w 0x164420f81c1197a 0x57c29a853309c6 0x143c22a8441016a 0x2da0e0c5830ed2)) (q (w 0x74c07c84f181aa 0x85415282cb05b6 0xb6c27881d28d33 0x19bc52744f1842a) (w 0x305c15383d51432 0x13c63d2881d09e2 0x1b2425e87a112dd 0x1a1c33686cf0da2))) (q (q (w 0x251407c84f10daa 0x1e940d784e3083e 0x24d41428b59197a 0x164420f81c11952) (w 0x14cc289817509c6 0x110405a815f0a6a 0x1da4287845b08aa 0x13c63d0877a8383)) (q (w 0x1b8a0e0c9530381 0x1a450c86e718a6 0x74c60b82a70552 0x13c24b7c7a5042a) (w 0x12ec15382370626 0x1a1c36486d1097a 0x13c63d2896f0daa 0x82c60f8cbd09c6))))) (q (q (q (q (w 0xa1445f80f91942 0x15740d6858f18ce 0x2cc277836109ce 0x107c0e08439086e) (w 0x144c26d84e30b22 0x30320e0c0b502be 0x13be3b4842b0a1e 0xd024b7c5911979)) (q (w 0x167c4718059185e 0x14d429985870b1e 0x5942cf858a8683 0x139c21d80c101ce) (w 0xd0629983410e92 0x9ac05b80d105b5 0x138c20f828509e2 0x1d2205bc0f90a26))) (q (q (w 0x16405b858f195e 0x138c20f896f0682 0x13bc2ad855702ea 0x14d40e083cb079a) (w 0x2de05a815f0a66 0x30a2068c36118f1 0x317c27c8347025e 0x6b46338ad506c2)) (q (w 0x5240c087491712 0x155c2ad84ef016e 0x57c29a84db0382 0x7f465640b7816a) (w 0x13720afc6f70d6e 0xbcc3b640b7816e 0x2f241ea84bd0ed6 0x1be4365851509fe)))) (q (q (q (w 0x195c33886f70de2 0x70663886d68303 0x702135c3a310c5 0x4b40e781f30af2) (w 0x1da4105855d026e 0x16b415285a50b06 0x11541188181016a 0x2dc26e81750882)) (q (w 0x1b2c527884e89e3 0x19c434786f10df2 0x3224389476d8016 0x218e2bc80d50cfa) (w 0x20741438c6305b6 0x305c15588b092df 0x1db4143821512de 0x1b441798a109163))) (q (q (w 0x1a1c33686cf0d92 0x1db400588b10daa 0x24142c18be512df 0xe4427882cb0b56) (w 0x2dc05a841f008a 0x13c63b484550882 0x2e3a505c2c90b59 0x13fc3b58a4f93e2)) (q (w 0x1a3c37886f90d96 0x322c4824b0d8ce2 0x1b4418a889096b3 0x22c44b786d70daa) (w 0x20ec2bc86989163 0x22c414285830b56 0x11545868769083e 0x282c5ac8be50882))))))) (q (q (q (q (q (q (w 0x2dc05a84f1191a 0x115422084dd02ea 0x16b2278c45b08b2 0x218c10a45ab858e) (w 0x1a6616d8c63103a 0x22c41438583192e 0x2f942208b0d1076 0x13c402385ab108a)) (q (w 0x2dc26d80b5083e 0x11643b484550882 0x1145e044f188b6 0x20ec143869890c7) (w 0x1dcc278469997ca 0x23bc2c744f1816a 0x22c645f80c70ee7 0x240c3b9496f9416))) (q (q (w 0x10e45a98b5911f2 0x1b2c27f8a4e9207 0x19c434786f10df2 0xa9c2bc86e8949f) (w 0xa9c0e946998d32 0x74e2bc883b0dd2 0x2c345b1c3d30429 0x74c37886cb1776)) (q (w 0x8440408062961b 0x1b743798a4f0962 0x163c27e81d30d96 0x25bc4818b0d050a) (w 0x2fd421c80b3183e 0x2dc26d80b509e2 0x2d642bf8be68423 0x13c63b485a5120a)))) (q (q (q (w 0x273c3bd847107e9 0xbcc5e4875d0f42 0x1be436e86f309fe 0x19c437b868f0de2) (w 0xbcc5104a4f8016 0x19f4389871d0dd2 0x2886005872b0d4e 0x2c365f28a4f0af2)) (q (w 0x110405b80b509e2 0x53461b81af08aa 0x84426e8769053e 0x2d6628a871a89e3) (w 0x145452781b309c9 0x1be427f860b109e 0x25c460c41b38dee 0x198c3898a2117f2))) (q (q (w 0x6cc510c5790d4e 0x25bc1aa8c7d1753 0x13c421c84371206 0x136c05a8211041e) (w 0x84626e8175016e 0x1d744d58bc9155d 0x1be40c084ff0a0e 0x195c37b868f0de2)) (q (w 0x7dc4de89ce89e3 0x1c740e08a9d0f42 0x1a9c33e86630e26 0x240e2bc81c18e56) (w 0x2d4c47c802f06cd 0x1b5c649871291f3 0x15e400586a70cfa 0xa7c66241818302))))) (q (q (q (q (w 0x11543b48be50302 0x13740ba80b70882 0x13c4365496f8462 0x25bc458843889e3) (w 0x22c605b82111966 0x1db2422ca2b1089 0x2c3234ccbe50d32 0x116422d81af108a)) (q (w 0x2d422084550ed2 0x22c405b821109b6 0x6ce0e981b28edb 0x2e9c0d9820f1751) (w 0x2cc1aa83af11f2 0x22c43b68439086e 0x32cc26e817509b6 0x6020d9c0b70422))) (q (q (w 0x6065f286990462 0x6040a6829f1711 0x6060ba84410ed2 0x13c40e9c9031075) (w 0x211c5dd42118462 0x1a3c37886dd0de6 0x1e940e986710dee 0x58458d41d38422)) (q (w 0x94c2ad85570292 0x6e452742118b56 0x288437c884f0c16 0xa940e9820f0422) (w 0xf2c1e681750b5a 0x8462ec89ce83a7 0x7044de87a10552 0x198c36b87130e3a)))) (q (q (q (w 0x15e439586a70cfa 0x5d411884f10383 0x2eec2838a4e89e3 0x13c40e086f90d96) (w 0x7040a48cb48383 0x155c0c081d31966 0x6cc1e683cb0ab6 0x2d626e80b7016a)) (q (w 0x1b5a05bc45518b9 0x216435b4181903a 0x282c2d580588367 0x12c464482148383) (w 0x20411b41d3895e 0x1816302814489e3 0xf5c34cc06b1911 0x314c0fb82d88edb))) (q (q (w 0x2cc136484589e2 0x51c58b8b00908f 0x269421f414782c2 0x28ac34648b1886e) (w 0x1aea47cc5a50b52 0x22c2481c6e10c72 0xf3420083ff0212 0x89c09d879892df)) (q (w 0x282e2ba86ee934b 0x1d413184191519 0x293e60e872e9443 0x28bc08b8baf0599) (w 0x1e6e1018be10f36 0x28be38b82f70e15 0x169464586951685 0x25bc2b085a911f2)))))) (q (q (q (q (q (w 0x2fa428a8732951b 0x1694431868c955f 0x11460d4b018b52 0xf3454680b4961b) (w 0x16040388228951b 0x254c2ab879b0e92 0x312a3cdc9630406 0x295436e4b178aea)) (q (w 0x2c6e58b86fd0d6e 0x2d44b185630f36 0x2ea627f88589687 0x30f25a1cb431705) (w 0x2f061b3802f08b2 0x319a5e8cb9918f1 0x11bc4064be198be 0x15d437986ef17cf))) (q (q (w 0x302e413870a97eb 0x13644b7c41312dd 0x1c5a614c0b51837 0x2fd4390870b105e) (w 0x30be2ba872e97eb 0x293a5a1cb43149d 0x13646148a4f97ea 0x260a5a1c0b51686)) (q (w 0x172463449838836 0x30f617c8c298b9e 0x1da41ea8ae9035e 0x2ae2629c46f0882) (w 0x2ae644082d90a16 0x11bc1ea8ae905f2 0x113455c4c5f83fa 0x2ae60fe8c5f089e)))) (q (q (q (w 0xa142c784fd0365 0xfcc18a8c531572 0x2efc28e846f03fa 0x1a3c37986710d6e) (w 0x1f2c4ea8bdf0cae 0x275437b47cb97ba 0x2f023e5c7cb1573 0xeac10589010956)) (q (w 0x2d4c20788b107fe 0x137c19587cb079a 0x2f0a5a9cb43016a 0x282c17b83c300aa) (w 0x293a02ac51d191e 0x2d45a98a0b89b2 0x2ae2527c0b513b2 0x293e5278b431636))) (q (q (w 0x293a505c0b51416 0x282e05a8a0b1836 0x1da452081cb0b11 0x23bc5e84a4f88b2) (w 0x2ae62d785a90b0e 0x2d450585af1645 0x2c6c61b8b009637 0x2ae422c8a4f1482)) (q (w 0x1d3c4b1868d075e 0x282c05a85af0b52 0x2c6e2998b569573 0x1b5a5a1c8590d65) (w 0x286c38e4b5389fe 0x137a5e1c6d10d7a 0x282c05a85af1306 0x1ad442286bc97a3))))) (q (q (q (q (w 0x2e7c4c686510d06 0x306e4c686b697bb 0x116c49a828517b9 0x3e458082a50a26) (w 0x32a42d481ef0596 0x16bc55c8bd10e9e 0x10ea5eec0b51416 0x16bc3a7858709ce)) (q (w 0xb2c0898bdd18a7 0x2c042d4874f03de 0x2d450585af17a2 0x2f762bc872a97a3) (w 0x1d244a24c5f8dee 0x25163b4845b03de 0x10fc2ab855b028d 0x251434683af179e))) (q (q (w 0xb243a781ef0ed2 0x51e05a85af0b52 0x238c0e683410a21 0x161c2c585570ab6) (w 0x16bc3a7814711d6 0x211436f4147816a 0xd0641786590d26 0x323c1a087770e01)) (q (w 0x1ddc382468d850a 0x116c49a868d0e22 0x3e40898c530882 0x2a340a38b010596) (w 0xa942898bd109b2 0x1d3c2d785a903de 0x51e55c80b51416 0x3940d687491891)))) (q (q (q (w 0x15841f3880507ca 0x51c1e588ed08aa 0x240c37840b5816a 0x45c600843e8d1b) (w 0xf3420780590226 0x211612b8568900b 0x283a475c8630b59 0x2012481c8c903f6)) (q (w 0x23e42d486950a6a 0x1a3438848058b4a 0x23e62d78b008d1b 0x2e7c1a0898d0d79) (w 0xa14132841b0d1a 0x44c629845b126a 0x144c47c82cb01f2 0x1d3c2d481ef054a))) (q (q (w 0x16bc2b388050ad2 0x2d44bd4341816a 0x2c021a0c5af0682 0x15a41a0896304ae) (w 0x2e0c1a0c0b50b5e 0x2016417870a8d1b 0x23e638b87210e5e 0x14424a2c0550e35)) (q (w 0x39c1514a0b8706 0x1c12546ca0b0b1e 0x245255cc72b112a 0x2fd43974b0184ca) (w 0xd0405a8bdf1602 0x1e6e12b879a979f 0x2d45e782631229 0x1f2a47cc34111f2)))))))) (q (q (q (q (q (q (q (w 0xcac1a080b51602 0x1a341a0879a922b 0x1b7428e8c868683 0xd042ba86f70de6) (w 0x30721a0c91511f2 0xd0647c834100aa 0xdf440380991381 0x103c200856d1162)) (q (w 0x2d41a0896f079a 0x1a362bc87128683 0x12f23cdc3411849 0x166a293c52702b2) (w 0x2b3a294c2b50a52 0x3224012880f0c66 0x1a4403c9710bb2 0x245628f873e91f3))) (q (q (w 0xa1c10a88070425 0x148455684bc900f 0x201c034821492df 0x1cb4355867f0cca) (w 0x199614387150e3e 0x127a33fc4e3083e 0x270623886ab8242 0x1b643cd89f10cfd)) (q (w 0xb8233fc3410e2a 0x1d6a3cdc04f00a2 0x2714407851f0622 0xc462ec8b8f0a12) (w 0x19dc34d865d12de 0xa1c10a806b00d2 0xaac4dd4acf937a 0x20a424c85549377)))) (q (q (q (w 0xb7a580c1b50376 0x2f462a98bcf8932 0x4044e782a903ee 0x142c4ed83d308e2) (w 0x9e0e6802687a7 0x19324e7c36d1501 0xdb41cd464d8aae 0x2a0622a8c768737)) (q (w 0x2da25dbc269176d 0xf2442f4b6987de 0x212e254884a90bf 0x2c22595c1cd1655) (w 0x12dc5574b09840e 0x300629a8c80955f 0x2d9a4fbc47f13ed 0x2d2c0554b678792))) (q (q (w 0x6fe01881be8157 0x2e8a553c031154d 0x14e459d4b4b8952 0x283e0028a0e9677) (w 0x2b725d1c113180d 0x2b6c0654add98fa 0x240e00289028197 0x316a534c12314d1)) (q (w 0x12d44184adb98c6 0x2ebc1c189229063 0x134402c81e709f6 0x1f442d2848900ae) (w 0x14b461a84a714a6 0x2cae0138b2a980f 0x2cea5b3c25f16cd 0x13c5074b3b858e))))) (q (q (q (q (w 0x2e8e1058ba2941f 0x19fa599cb33194d 0x19fe1a086fb041e 0x17643af89ab13dd) (w 0xe1c1e24c2592e2 0x31263b58b8e986b 0x2524629c9690d75 0x2f6c23185af15fe)) (q (w 0x2f6e2bc870695ff 0x203436f4c5b901a 0x1a4c339880698ef 0x13c4574880d0cb2) (w 0x31dc62d84e3054e 0x15e44034c779292 0x13c434186510cd6 0x201e57482a70c72))) (q (q (w 0x201c63ec9690d69 0x2f6a403c5af18ee 0x260c40680590d22 0x201e20f88070b5e) (w 0xcd25edc5151129 0x78463bc189002a 0x1c7429a85a700ae 0xbdc259813b17b6)) (q (w 0x9944a487010786 0x16bc02c86390d7a 0x1c745ed87009903 0x320437186911306) (w 0x121440385af00b2 0x19fc57f84630906 0x4640878916900f 0x6c26c83a70926)))) (q (q (q (w 0x203438543a78836 0x25143904aff8aea 0x201c4ea83a715fe 0x201e33f8463041e) (w 0x46c08c820b0495 0x25141668af8928b 0x1cfa4a2c95504b6 0x32060418aff8bbe)) (q (w 0x1e1c1fa85150a3e 0x203437789490d6e 0x321e379868f0ce2 0x321c36e898317fd) (w 0x12142d7805903a2 0x118c20f85910906 0x147433c86dc97ff 0x20341d387ca990f))) (q (q (w 0x1bf4379846300aa 0x19fc107880717fe 0x1f2e29a868c80ab 0xbdc259813b18ed) (w 0x9944a487050786 0xa9c02b81e1173e 0x1a4429a86e70b4e 0x16410785790e56)) (q (w 0x120c38886f70b5e 0x15437b8c2f090a 0x15e433240558cfe 0x19fc20f846315d2) (w 0x15602a87150df6 0x1b32332c3fb07e5 0x18e43598949101a 0x1dec3ae467f8d92)))))) (q (q (q (q (q (w 0x15a426c8c5a900f 0x19fc4b18b2304c2 0x15be130856e8cff 0x13fc38088590d7a) (w 0x258c38e851517b6 0x20ea33fc67f0da2 0x16bc33f89e10d22 0x20ee2318483090a)) (q (w 0x16bc4228b5b1665 0x16bc33f883b1646 0xd042318483090a 0x19fc1d38bf48cff) (w 0x2c5a1d3c0550682 0xe9e1d380550cfe 0xd0241dc25b15f1 0x2e0a422c67f128a))) (q (q (w 0x4bc1218071148e 0x275458187bb0266 0x25544708957108a 0x1541d383410cfe) (w 0x1bbc2d7856e8487 0x2ea21d3c6f3101a 0x16bc4b186f90a2a 0xd0423183a70d6e)) (q (w 0x1bf428e8678874f 0xd0423186dd074e 0x2c0c0f6874c874f 0x120c2428059058e) (w 0x1ec47e467f8682 0x255437e88e10f76 0x1bcc36583a70cfe 0x90e1a080550486)))) (q (q (q (w 0x1b542d7896317b9 0x90c37b8c2f0dee 0x224125424380aa 0x29021d3c2030592) (w 0x2602068c2a101a2 0x16843b8867f84aa 0x211610387388f77 0x12ac520858118d5)) (q (w 0x80c11582290252 0x52c113422b92c6 0x258c10187690b06 0x251663f858e91c3) (w 0x8ac47083a701a2 0x64c0218ad48457 0x3462c7822501a2 0x1c43a483d70882))) (q (q (w 0x1c24422801b00ca 0x97c3968147101a 0x15fc0ce43a78e2a 0x21120cec4270ed2) (w 0x1d24607442784be 0x12142ce842700e2 0x1bac36283a70906 0x1bec2bc87310b0a)) (q (w 0x90c38f80550db2 0x1b6412a822a874f 0x1eec115c24300aa 0x15e43988585074e) (w 0x90c02a86d90df6 0x5341038226874f 0x34606887690b06 0x34400d882f0e11))))) (q (q (q (q (w 0x1cb442280710e92 0x8ac37d8c3304be 0x16141d38463028e 0x1bec38f85790e62) (w 0x90c02a86d90e2a 0x15612186fb178a 0x203a068c6990425 0x1d0c4074147953a)) (q (w 0x2bac294847b07c2 0xbea0a6c3f3062a 0x178425d89b50626 0xc54303861c8457) (w 0x90e25d84bd0456 0x27f21d3c41b1629 0x65c272442793e2 0xc4c30a863306ae))) (q (q (w 0x181e1f985d3004a 0xeec213847115d2 0x153c2a681fb03ee 0x1b6644385868d8b) (w 0x14ec2a68949137d 0x16bc38887130a2a 0x1784289874e8a77 0x7dc21346eb88c6)) (q (w 0x14542a7854d03f6 0x1454213854c8e13 0x19cc3848706884f 0x20bc4e089490cb2) (w 0xeec24a86068e13 0x14542a7854d03f6 0x113c22686930e0e 0x1bae375880c8c0f)))) (q (q (q (w 0x145438ac1f70a9d 0x252432c87070c0e 0x1b0a303c5af0e12 0x7dc0fe8651084e) (w 0x1b0a213c88503f6 0x1c26464854d0a2a 0x1c7e00588710ca1 0x1c7c0fa8a6d13f9)) (q (w 0x260c213828f0522 0x7d63848a151382 0xd5c27281f7032d 0x942e986330c2a) (w 0xfcc32881fb0626 0x1ffc28a8a1b0a9e 0x1104227858b050a 0xf04029849b092a))) (q (q (w 0x1c1a1abc7090776 0xd5c0fa86b91436 0x7d62d786eb0c0e 0x1c121abc5af1291) (w 0x1b021abc357102e 0x7d439583571436 0x2f0a0fac53b04d2 0x1c745ed87011292)) (q (w 0x107c2d781f50e36 0x16bc36c8c2309fa 0x1b320fac55f00aa 0x1b541d185e11292) (w 0x7d41d186d11686 0x16bc36c8c2309fa 0x20ea0fac55f00aa 0x19e42cd86e1054a))))))) (q (q (q (q (q (q (w 0x2d421abc51d08de 0x11ec29489fd0246 0x7f4440850b0aa6 0x11bc28e83570d76) (w 0x1c4432d86750e2e 0x1b121abc1f50e1a 0x2854333873309fe 0x109e5578a19136a)) (q (w 0x15c457486630299 0x2abc50c842708de 0x19640a64427942a 0x1474574880d12fa) (w 0x7d41d3880508de 0x299a29dc357142a 0x2ba444089b50a16 0x1d7c1a184a28c0f))) (q (q (w 0x220450685d90a8a 0x2ba430385210a3e 0xa944884343942a 0x126417082df050a) (w 0x1d7a303c1fd0aa6 0x148457f463398aa 0xd0c23684710c0e 0x1abc363842709c6)) (q (w 0x2854134841f0cce 0x109e50b86828687 0x2ba4303c97d0299 0x1edc1a1846f0a3a) (w 0x157c02a8a150a76 0x1c121a1c35703ea 0xb542a9453b874e 0x142c42046518b36)))) (q (q (q (w 0x1494291839703f6 0x2bac25181210ca2 0x11bc574853b0786 0x142c4fe453b8e5e) (w 0x166c2a98859056a 0x1b160fe846f08f6 0xe5c36cc1210945 0x148c258850b0a8a)) (q (w 0x198457586c50a4a 0x1cbc2378ae90cf6 0xd0c29d86c10282 0x1c721a1c35703ea) (w 0xe9c38043978ae2 0x1b1663689328a77 0x1b141528bcf0b35 0x154c37184fd0412))) (q (q (w 0x1af40fe87871102 0x157c02a853b1786 0x1c6c0fa87210a3a 0x1944251453b8686) (w 0x1cfc62b89d68ca3 0x7dc328847508e6 0x142428586c58aa6 0x14ec375c3c3104e)) (q (w 0x19dc38d87210a3a 0x7d41a1865d0d36 0x2ba40a6434386ae 0x1b3c36d89d308de) (w 0x19b432986d50da2 0x5360fa83430d0e 0x7d624282c50b51 0x154a1a1c3130975))))) (q (q (q (q (w 0x17ec05e435793ae 0x199c4eb8bcc817b 0xd5a29dc6af0d02 0x7dc16f43578786) (w 0xa141b84709855e 0x15442c743718b1e 0xb6416f82850936 0x2f8c432449b8882)) (q (w 0xa0406187491882 0x6ac1028299121e 0x12ac2af8055029a 0x15442d789628aa3) (w 0x2fa42cd471f829a 0x243c152846f0e5b 0x1c7c1028c410252 0x5342af80550532))) (q (q (w 0x1da40a58c408e87 0x1b1c55788588f77 0x17143a184fd0e5e 0x81414c8b090f76) (w 0x1c7c2af8055029a 0x162c5278c408e3f 0x1d0e10282990b5e 0x157c02a814d0e3e)) (q (w 0x1c842a883968e3f 0x1540a687430e3e 0x11f440440558abe 0x104c1e689d9011a) (w 0x15461068cbe829b 0x21ca38fc0570499 0x154402a4743879a 0x266423e82be8aa3)))) (q (q (q (w 0x1ffe10489d904ba 0x6423fbc08d0fed 0x42421b480583c6 0x53a404c3cd07fe) (w 0x7240a7483b8396 0x1cb42b88c12908b 0x1c2c5ed873290cb 0x1d0c02a48718e5e)) (q (w 0x11c167827a8e87 0x2024193808b0b06 0x221e1e683ff0802 0x1b7a470c4ff0dd1) (w 0x21924aac6e717b6 0x21c409b888708c6 0xe3c4b048878ab2 0x221c3a1438f8b1e))) (q (q (w 0x1f9426c814d14b6 0x5362a8805504ca 0x1ba23a1c299129d 0x286c35a488792aa) (w 0x1b0a4a7c6c90dd2 0x253c2b8872b0f0e 0x2606131895597d2 0xf344c0874312a9)) (q (w 0x2abc5d447438ffe 0x1d0c39786c70e66 0x5362a88055029a 0x154610482bd0d39) (w 0x1ae234ec13304a1 0x1d0e27f8bdb10b2 0x1ffe3838aa50d85 0x53602a84130299)))))) (q (q (q (q (q (w 0x1524aac25b1215 0x22e60a68b831172 0x1bba4c0caa50d6d 0x195c338868f0dd6) (w 0x314460e85750a3a 0x2ba43d5853a8dd7 0x1c2c4138509137a 0xef457489d68a77)) (q (w 0x147c14389bd05b2 0x1abc38586db0a76 0x1cbc38b86670d02 0xef637586fd139a) (w 0x14ee60e8575190d 0xef2375c1ad17c1 0x1545c183cd12a6 0x5341a088b908c6))) (q (q (w 0x13f41758be0877b 0x1f924e9c4b10966 0x278626c89d984ca 0x1f921dec055077a) (w 0x118c29d47e584c6 0x14ee45c814d0682 0x283635b87870db9 0x14ec5ef8953135d)) (q (w 0x22e40a68055079a 0xe141e2414d877a 0x2f1a1a7c351069e 0x1c7c4cc4385879a) (w 0x1d821dec08d04ba 0x14ee331867d0d4e 0xe1238fcbb317bd 0x1d3c2d481f50f1a)))) (q (q (q (w 0x11fc1a0847f0b5e 0x2db202ac055029a 0x305421c414d8ae2 0x4a46204341834a) (w 0xe1614c820504f6 0x1a122a8c25b0aa1 0x1332342c4d904ca 0x246a45cc4cb0766)) (q (w 0x13224d7c45912c2 0x1e3a50bc3af0756 0x19a42644a4f864a 0x225c3834a67899a) (w 0x2bae41386de955f 0x2c0e3b48b7b10e5 0x163a527ca4f00a9 0x2c9c3c18b098a1e))) (q (q (w 0x2dd421d47838aba 0x24cc28683610b1e 0x1a123c1c7830ab6 0x58c265854103c6) (w 0x15452784d50f06 0x78e02a84a91606 0x1344525812f1755 0xe3c487883a8d0b)) (q (w 0xd040d2864d086a 0xc9418086850a82 0x78c1e388730ab6 0x2fb21a0c0550f06) (w 0x5b6265816d025e 0x9ec14d890f029d 0x5b42a081a50c9a 0xd0426988730ab6))))) (q (q (q (q (w 0x78e0f180550f06 0x78a1a0c5610151 0x78e02a84a91606 0x1b1a326c52f11f5) (w 0x1e0e36d87331436 0xa1414c814d829a 0x1e3c32688b91236 0x92241dc05503c6)) (q (w 0x161a499c16f04ba 0x1e41db83870682 0x258414e835d024a 0x1e3c00e84d11236) (w 0x83449980911076 0x293e0f1804500aa 0x2c5614d82751631 0x49458a83410b15))) (q (q (w 0xebc21d80c3123e 0x1e3c00e8a4f0986 0x83449980911076 0xe140f1804500aa) (w 0x246c142814c8987 0x2c20a6c8b902c6 0x2c542c585610ac6 0x53426a84c5003a)) (q (w 0x1144778125123e 0xeac1c7843b070a 0x83418084c3074a 0x2c0c02a81e30c9a) (w 0xe166098234829b 0x17143c1894f0ae2 0x1e3c53583030716 0x54418f820d1266)))) (q (q (q (w 0x16c1d4852f1172 0x11c022814d09a6 0x22e2181c1e300aa 0x78c0a684d3135e) (w 0x154254830300aa 0x78e1e688a2829b 0x1520a6c055029a 0x30c3a443038952)) (q (w 0x13bc0d5858f0502 0x1ba21d2c20d1462 0x1bb21c2c571070a 0xa940a88385046a) (w 0x8343be83a5057e 0x15021c2c055029a 0xe1426543a983de 0x8343be83a50752))) (q (q (w 0x1e121c2c14d00aa 0x1e422c843b0682 0xa0414e829912c2 0x31408b810d025e) (w 0x741928a4b09a2 0xea41c284d509a6 0x8343be8901074a 0x154254814d00aa)) (q (w 0x15c3c684ca8683 0x67c140405794ce 0x11643b48961070b 0xeac42543a9841a) (w 0xea421d44c3875e 0x15c44d28706898b 0x2aba2b0cc0b170e 0x202c38545178a2e))))))))) (q (q (q (q (q (q (q (q (w 0xedc1828b870a2e 0x53c1c385610a26 0x158c27e81cb0a22 0x10b409c858b0b1e) (w 0x130c262827904e2 0x5bc45c84d509a6 0xd040238045059e 0x154106855d074a)) (q (w 0x1d6a0a6c303029a 0x5bc4944303861e 0x11c022855b0862 0x53402a89131742) (w 0x134c192831a8683 0x694141805703de 0x2abc38941ef80b2 0x5b45288684870f))) (q (q (w 0x10c08d83e30a82 0x1df4480843103de 0x53402a8341041a 0xec41da84c8829b) (w 0xd061f986e283df 0x53602a84a90299 0x1540a685370e9d 0xb0c48643a580b2)) (q (w 0x3ae0758124885b 0x53402a842d0749 0x2e2c29c816c874b 0x5b6254820d00b2) (w 0x15228bc2630c85 0x5341d2848302da 0x1641928c268a83 0x120c2a084d30ac3)))) (q (q (q (w 0x53402a83a508fe 0xe942d781f4874b 0x1a2447941f5829a 0x2bba1d2c16904b6) (w 0x28ec54045318a62 0x311437b45418832 0xb2c2d188d08c9b 0x1a2620c8a5a8d0b)) (q (w 0x1e0e50989ad09ed 0x15b23c6c4150f7d 0x10641318737035a 0x2bf403a826308a6) (w 0x2012229c4190796 0x1b0239bc0590cd2 0x16bc2a047bf9192 0x2d0c50d8a008a83))) (q (q (w 0x23aa402cc4f0a9a 0x23442d6483b8a6e 0x247e1e5887891d7 0x120c494c4850ac1) (w 0x22c65e088b09267 0x228a4d2c4a9142d 0x269421b49af8796 0x11401883669403)) (q (w 0x326c2d64a17951a 0x234602288d09463 0x284c21c8a17016d 0x2fdc50bc3cb086e) (w 0x26bc1e584371426 0x11447549339266 0x24ce22a893291d7 0x1504192820114cd))))) (q (q (q (q (w 0x121449984a70ee2 0x115464d42018906 0x80451dcbef16de 0x80649989af0796) (w 0x2e9a499c47f1461 0x26bc49984c11876 0xf2c21b84391426 0x24ce22a820108fe)) (q (w 0x1de402c84551401 0x26be23f842d0796 0x115421c80c502d9 0x11fc1e589af0a6e) (w 0x285a0b6c2011266 0x5b42548901040e 0x5b622a820108fe 0x10b453c877900b1))) (q (q (w 0x24ce29684a708fe 0x11fc49983cb1475 0x21ca0b6c16d0402 0x120c5c542018796) (w 0x26be51e858a9267 0x854142813704f5 0x1945fb8559174a 0x24cc23f83cb150e)) (q (w 0x170209bc16d0402 0x35403785e90286 0x84c170821513b6 0x2df45c2804d0f46) (w 0x28f42ce81f103e6 0x120c23183d1121e 0xbfc1b582eb08fe 0x69413d82850266)))) (q (q (q (w 0x8042ac8771026e 0x4de22a816d1266 0x32c45d2828716e1 0x73450541f197ee) (w 0x5b41e581f0839b 0x2562100c13708fe 0x287217fc8bf0ee6 0xbfc5b945e991de)) (q (w 0x4dc242820105ff 0x2e2c13d413788aa 0x8061068059034a 0x1c7438388390d85) (w 0x4844eb47718e56 0x128c63285190ee7 0x21844f6888f0aaa 0x1c1439583c309fe))) (q (q (w 0x20e602686610cf6 0x21043df813b1259 0x1cac27f884f0786 0x13fc3b847bf8e0a) (w 0x1cdc01f894f100a 0x136c2d685130cd2 0x2841618043008e 0x694487840d0146)) (q (w 0x2a245408c5d0586 0x251c021816d0a82 0x11c1e58137086e 0x9d43c5858e917f) (w 0x25841ae805884eb 0x14543df478b84f6 0x28459b88050ee2 0x136c61681330146)))))) (q (q (q (q (q (w 0x13f45fb8a891502 0xb042ae858f135a 0x83413a878b04e2 0x10dc0b680c3018a) (w 0x150445f83cb0872 0x284c0f84271826e 0x4dc21b816d04e2 0x103440441f18796)) (q (w 0x4de0b6813703e2 0x7c638e85e10e0d 0x26c209bc455026d 0x37419789db0612) (w 0x74443089bb042a 0x1bdc02c83c3050e 0x1a8c382871b0daa 0xde44c442718cf6))) (q (q (w 0x18dc2e48451002e 0x26f418585c30bb6 0x21841978335051a 0x1bcc36881d10786) (w 0x134406867700b2 0x2a241758271083e 0xf4422a83cb180a 0x178c3d083e084eb)) (q (w 0x85450489db00de 0x16414381d11376 0x1a4c38086cd0dde 0xbac13882750ce6) (w 0x11541e58c051512 0x1d24604427187a2 0xd845098a8900e6 0x12142ce891f04e2)))) (q (q (q (w 0x5b4231847f0906 0x14ac5014271826e 0x170c31b863f08a2 0x27b425183090242) (w 0x7441e18861065e 0x1a8c382871b00b2 0x95412542758cf6 0x6ec185804a851b)) (q (w 0x274c632832f0946 0x21840e883c3095e 0x203432e867700b2 0xa41c4404b809a) (w 0x4ec2798bd50ab2 0x12c25789d309fa 0xbac5098275180a 0x167448f827117ee))) (q (q (w 0xf2c1e88591083e 0x120c231813709c6 0x256c23f816d090a 0x284c544402988aa) (w 0x1d2407380f1087a 0x115401485870b16 0x2da014c1370796 0x2dfa025c3cb17de)) (q (w 0x2ca405bc4550a1e 0x2b92138c1370052 0x4c40508b71031a 0x15744468a8707ca) (w 0xa140e381c91426 0xcc3a484ab0b1e 0x10dc02583610182 0x4dc1e584550872))))) (q (q (q (q (w 0xa60b68029016a 0x754407830b07c1 0x2a8c25e89b50976 0xa2025c3c3036e) (w 0xd8c3c8402984e2 0x20da0b6c5330143 0x254c01442718c02 0x1782014c1370796)) (q (w 0xbf464241378a26 0x9d44b0820084eb 0x9d624284830052 0x1d742a781b5106d) (w 0xbf460f43898a2a 0x150660f8028887b 0x9d613a848505fe 0x132a17fc8e30b1d))) (q (q (w 0x178626b81670952 0xdbe1ba836f0939 0x273a13ac45504e9 0x1e544e743758732) (w 0x23bc0634245848a 0x258452f439998ce 0xa460f82eb087a 0x18de0ca84e4887b)) (q (w 0x28da21ec4550879 0xa231fc2c5018a 0x6945504771987e 0x66e161819a834b) (w 0x231a3c5ccb31939 0x11542a047958756 0x11401680c68a83 0x10e421b8947151a)))) (q (q (q (w 0x10f413a83cb08aa 0x1dc63b887bf8a82 0x10e421b8beb0731 0x1efc17e83cb08aa) (w 0xa43b88275087a 0x1141b187fc84eb 0x10f60138a928733 0x1dc6175887b181d)) (q (w 0x1dc43dfc53500b1 0x9d42a084850906 0xcc05b80c68ee3 0x2dc0738a5e816f) (w 0xa417e82eb04ea 0x1dc422a84390a82 0x2d3c56e40b78796 0xf2c22a84390fae))) (q (q (w 0x3043a4858f050a 0x115421c80b7018a 0xa43b882750796 0x2de21386868053) (w 0x5ac063c20b04a1 0x6c0c64275858e 0x150620b8a26884f 0x10fa3b8c2c50b59)) (q (w 0x129c02b47d78f2a 0x2026021804716de 0x1c3437f894b0e21 0x120c23f8928906f) (w 0xe3c2198788917f 0x156410085810602 0x169c4ad8029090a 0x1e22100c4830586))))))) (q (q (q (q (q (q (w 0x9fa218c55b0862 0x21ca13fc7690852 0xb0c13f84310402 0x13941ba84ae8403) (w 0x18b40cb84ff06eb 0x141c574880f0c1e 0x7c425d88370f52 0x2ae41b5804d174a)) (q (w 0x9a420f858b12c2 0x144c2ce853904fe 0x118c01482c30402 0x161a026c1d108fe) (w 0x12c20f8c58b0bd2 0x2184366892f0eda 0x12744c989bf09fe 0x3242100cbe512fa))) (q (q (w 0x11fc231804d117e 0x10a6218877c809b 0x1aea218c2c3041a 0x1c4c3678a1b0bc2) (w 0x135c54c44338a72 0x213c2bc86b08bd3 0xc141f98c988f13 0x1e2426b8167099e)) (q (w 0x1cfc034830282cf 0x203c3af89bd042a 0xfcc143814312e2 0x1c7437c818113e2) (w 0x7440b386630cfa 0x25f429c843311ae 0x134014847f08c6 0x145412141678862)))) (q (q (q (w 0x1c4427f88810c16 0xdd2181c6750e1a 0x18b41ed81970a32 0x192c407807f0c1e) (w 0xfcc1fa869913e2 0x141c3058269142a 0x213c27f84b50a0a 0x203c311831686eb)) (q (w 0x22444478ae90776 0xbcc1ba871b16b2 0x182c2838505096a 0x25f418183db89fe) (w 0x10ce3318cb88863 0x25f42c884310e26 0x1fc3ad443184d2 0x7ec4eb880f099f))) (q (q (w 0x12ec574831507ea 0x1b4413589b50686 0x19b432983a30daa 0x25f421886cf0dae) (w 0x1d721d1c1d104d7 0x1bdc304808102b6 0x27c42bc89ab0c96 0x1db650a83f50eda)) (q (w 0x19dc37986991339 0x286c28384b50eda 0xc0c27f884f0c16 0x23e410a476d92fa) (w 0x1be40c089f1050e 0x198c33e871d0e56 0x235c4be876d0e26 0x1e260e883a30edb))))) (q (q (q (q (w 0x2704081844d028d 0x51e2ee85d50076 0x127245fc68d0de1 0x23e64d5875f14ee) (w 0xa4231841f0f11 0x11fc0b3804d0656 0xb0c1028428809b 0x11440fd89dc82cf)) (q (w 0x10a643089ed1082 0x2fca001c0810005 0x1ec00186e10406 0x1b82494c6750cb6) (w 0xfd40018929058e 0x2b7c21482fb0c42 0x196c27f860b06de 0x25f420f870d0cea))) (q (q (w 0xe014846308fe 0x232409f807f13f9 0xbcc2f486b70c9e 0x205c30585050dde) (w 0x15e40e8884f09fe 0x28543db853915d2 0x10a61fa83f3060a 0xc2442087730945)) (q (w 0x25f421445e98786 0x1340b3800308c6 0x1340b3847f1932 0xfcc182831a8007) (w 0x118c001871d02cf 0x1d52001c53908fe 0x21642a7877b03f6 0xc4c27f85150eba)))) (q (q (q (w 0xfd457485050f42 0x2e6c3d4883707e6 0x181218dc97d1072 0x21642a7862103f6) (w 0x213c30585150456 0x8ae389871109fe 0x28c04f8c350695 0x9fc42182270b1e)) (q (w 0xb0c10284830532 0x9fe3d088068147 0x1b72051c0a30099 0x9fe2bc86f704fe) (w 0x10a610182c70519 0xbac17980a304fe 0x25f4427860b0276 0xc143db81d10636))) (q (q (w 0x8ac1fa807b07e6 0x11fc231804d041e 0x21fa051c0030052 0x10a437446058106) (w 0x1ec051872b0c0a 0x8ac3db83f307ea 0x25f4026820f03a2 0x13601484630006)) (q (w 0x153c18b81fb168d 0x26d427f82f30776 0x2f6c5748891111e 0x1c3438e8b59170a) (w 0x25f4026871b0cba 0x11fc001802908c6 0xc6456f83d88007 0x176c2f2862700da)))))) (q (q (q (q (q (w 0x20c50a83f30e7e 0x10a2026c3f50102 0x2352051c3f500f6 0x31f43644429902e) (w 0x1bc462986ce8bcb 0x1d561f986f28c43 0x1dce36889690d79 0x11fc403ca390e19)) (q (w 0x305c11a48378052 0x2b4c4f281510dc2 0x20da41cc4a70a6a 0x30043788839060a) (w 0x296241bc0290006 0x179241cc6b7177e 0x59a41cc83911be 0x59e001853508c6))) (q (q (w 0x208c43fc28913f9 0x263427e855511ab 0x1dcc35e86eb03fa 0x225c38084d70672) (w 0x54456984cb060a 0x197425382a7046a 0x20fa19cc47f0cee 0x135c3b986eb97fa)) (q (w 0x132c18288970e02 0xce43718171127a 0x6740b386f315d2 0x30040e8846314a6) (w 0xc253847f0a6a 0x1d5419c834082cf 0xc14067845b07e6 0x7ac0f38ad3148e)))) (q (q (q (w 0x7442318167058e 0x129c23f85351802 0x2b4a0b3c8370006 0x20c33241718fda) (w 0x1b8460b82370102 0xfea19cc6970cb6 0xa1c10a89bd13b6 0x199634b865b0d9e)) (q (w 0x5ae163816b0dd5 0xce40b58665100d 0x11fc3868c010de2 0x1bae014846303a2) (w 0x201e1fc8ac3097d 0x1564403867f0cc9 0x1bc419c82c70dd6 0x744231870d0e22))) (q (q (w 0x300423f802902ce 0xc5464046658006 0x1bcc36e83f307ea 0x12ea33fc6710dee) (w 0x26f454e89c50a3e 0xdbc59f46eb854e 0x201e25884af0372 0x12ec403819d1621)) (q (w 0x2ba437586d112c6 0x197433b82a70c72 0x19fc1f983410e36 0xc2718c0112fa) (w 0x1644231847f03a2 0x2a7c4e24341883e 0x20de0098a9d13f2 0x1341dd839f0a99))))) (q (q (q (q (w 0x18ec4b884fd0bd2 0x20dc36a8963033a 0xa9c11a80810106 0x4c29a81d10dce) (w 0x118c57483f50f6e 0x26f44ed83f0809b 0xfd43648287042a 0x2c1c21784fa9253)) (q (w 0xc4c508892912a6 0x120c3db804d062a 0x25f433f8535090a 0x74400184e31802) (w 0x107c2c8846308fe 0x13f4403404d8026 0x1b444b1819d0c76 0x2ba41538639159e))) (q (q (w 0x13438d865d0dc6 0x30044be867f0a6a 0x11fc0e8800309c6 0xd0420f859108c6) (w 0x2ba418a8146809b 0x1bcc3aa86cb07ea 0x107c32b86710dee 0x25f427181d10b22)) (q (w 0x1340b584631802 0xc23f81670cca 0x8540348310828f 0x1b445748287137a) (w 0x1c6c32e8677033b 0x9d2188c97d07e6 0x6721a0c3f500f6 0x4c1a0871b0cba)))) (q (q (q (w 0x11fc4be81d10622 0x51c026816b08c6 0x24a2026c66502ce 0x51e18a83131422) (w 0xe00184ab0099 0x13638683390de1 0x59e1f9860507e9 0xaa42f78a9d11f1)) (q (w 0x1a418a83f1010a 0x26ec10a83f507e6 0x1620b5cae9050e 0xe24184850006) (w 0x1c4a0cec1fd18d1 0xc4627e84ff1386 0xfcc1828ad30d19 0x21642bc852a8683))) (q (q (w 0x8d43d3863d02ba 0x11c423685db0076 0x1bc437083110682 0x7442c886970cea) (w 0x14e421684b70052 0xb1c0f381eb054a 0x1342188c003121a 0x7ac29c84a90e96)) (q (w 0xbba1a0c003121a 0x8d40ae81f91356 0x176c30685c90032 0x29d4631803b0e7e) (w 0x1d7a0fcc00f0102 0x1cfc4b88a730512 0x7e436e868b188e 0x17841fb800f0f52)))))))) (q (q (q (q (q (q (w 0x13442b083050656 0x12dc0e880430952 0x14e40f582c7054a 0x23320fcc04707de) (w 0xfc64b8875f1602 0x275c3af828905b1 0x1134177442f98c6 0x6c413642ef8046)) (q (w 0x1cfa0d8c28905b2 0x285453a8c6307e2 0x11fe23684710f6e 0x25c4217ca75085d) (w 0x11b423881f88907 0x243421683110682 0xcac21841f98006 0xc461f7831b0456))) (q (q (w 0xd0618983151505 0x30040e8841f0621 0x16aa188c1f90052 0xfbc0e8804d0f96) (w 0xa400187110de2 0x12ba188c31103f2 0x8ac27f8a1b0486 0x1c4c28a86750d2e)) (q (w 0x7e460082438e22 0xd32218c1d10052 0x4b427d434d86fa 0x16b40f081e7031a) (w 0xca437f801b069a 0x79400b881102a2 0x305c31c8a1111be 0x90c29a85ab0dc2)))) (q (q (q (w 0x1c4432d83ef008e 0x19d423885db0b92 0xc44236869703a2 0x10c43788003016a) (w 0x2842096c02903f2 0xcac1d143118686 0xc6e1f781d10636 0x11b428389f10ec1)) (q (w 0xe8e39586d508e2 0xb0c218c0030b59 0x1cac28283a2890b 0x2c040a243a38d46) (w 0x2ed4295c84f184a 0x1b222b0ca190f6e 0x1cfc3018561184a 0x28543db8a190076))) (q (q (w 0x28541d187a108e2 0x11c410845618f6e 0x1d0a2f0c6a70dae 0x27404c84dd069e) (w 0x82401f825102ca 0x12ec18285e10ac2 0x243c18d83a30f42 0x1214289866903d2)) (q (w 0x11c20f87b7142a 0x7e401481d10086 0x26609682c31802 0x27f218dc9eb06ad) (w 0x692242c9950a06 0x1b2a302c2050532 0x11c439f8579184a 0x28543db81d10f12))))) (q (q (q (q (w 0x145450c894b0f42 0x28c13f463d87de 0x224418987b707ea 0x56a051c5151432) (w 0x213c27f88590712 0x11c401d86030c1a 0x286431e820f0146 0x28540e885150eba)) (q (w 0x26420f8c5f0f42 0x28e096802903f2 0x1edc0e885e10f11 0x9fe1f787a1142a) (w 0x16ac16382031509 0xfd40b3807b0dd2 0x1edc0e88043008e 0xa9c24141678d4e))) (q (q (w 0x19963db86e90c7b 0xb1c3a5c20317f5 0x1cfc33285ab0cd2 0x20bc13f816708e2) (w 0x1e8405186a70df2 0x11c001841f18be 0x26450a81d10086 0x28e0fc8029025a)) (q (w 0x13c423f883707e5 0xa9c46f8825136e 0x1a8c37b86e70daa 0xfcc0a3867e82cf) (w 0x51e50a83ef12fa 0x1754108863d0d91 0x28543db803b0e7e 0x1a3a108c46d08e2)))) (q (q (q (w 0x13c343868b1042 0x1edc0b381470422 0x1edc217873e828f 0x6c12f81908423) (w 0x154c38286c103e6 0xeec184839f132a 0x20c23f83f30422 0xa9c46f823702a2)) (q (w 0x1a8c37b86e712e2 0x6c3fc427f942a 0x4ec32786b504be 0x128c22083b913a6) (w 0xb1e09089c100fe 0xbac35a83b91035 0x142c257861b0aaa 0xb1c39f89d70ebe))) (q (q (w 0xc545088c2b12e2 0x2ba433f83050626 0x1edc05a83f507e6 0x14d42d584e3142a) (w 0xfbc0fc812d0006 0xb1e20f859103a2 0x842217c2a708fd 0x17544b885ad054a)) (q (w 0xb1c238846d0076 0x138c0a3827f142a 0x28c29a85ab0b22 0x4b404c8003016a) (w 0x4b620f81d103f2 0x155425282a716c1 0x14450c868b0d1e 0x16ac0968053009e)))))) (q (q (q (q (w 0x26400180a30a6a 0x1b541d183748133 0x28543db86a30e56 0x203c0de87ee8147) (w 0xc6a096c7b714e6 0x1bfc158830b14d2 0x196c3708a33046e 0x12ec18286750d2e)) (q (w 0x1eb403d808d0a2a 0xf3428a84bb060a 0x1c3438887130d9e 0x18142168c010132) (w 0x27f20a3c0290006 0x192c40783bb00fa 0x182c283888f136a 0x19ec3518661109e))) (q (q (w 0x1cac0e886e713e2 0x6f6046825080fb 0x144c334807d0412 0x11c38d86d5120a) (w 0xb0c60080990086 0x51c0018605085a 0xf6c24a876a80fb 0x13fc40b888f171e)) (q (w 0x1b445ac81f993e2 0x107c34d86770e3a 0x2642168c0103a2 0x51e0018605028e) (w 0x1e1c39b87430d85 0x221c26d809b013a 0xc143d683ff1466 0xf3421680430976)))) (q (q (w 0x144c02380031802 0x1f40a382c3120a 0x484242885880fb 0x59461886bd0246) (w 0x11c32e86770e3a 0xa1404681d10086 0x144c33481a504a2 0x11c03e8ab10412)) (q (w 0xc60080990086 0x175c379407d8586 0x59603e8099028f 0xe1a0d2c8170ddd) (w 0xc1419088bf0852 0xc01488b10f5a 0x5941e6807d008e 0x58f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17114587355),(11,17717067785),(12,17717329929),(14,13423149193),(18,15089778950057228369924),(19,15906611389),(20,17114554581),(21,959366238378991780),(25,13691617436),(29,14942214005766452543494),(30,118209782390950),(31,1148520721666203814),(32,124259244089522),(36,1148540514956066990),(37,272377941175998495323708243972),(38,529902416745590840186376978478),(42,136904634491092),(43,8560329705973794463902),(44,13825851550),(45,71939646596776409353797790),(48,51682885197843),(54,1243022086335799314),(55,1243039678521843730),(62,1148554259119693999),(66,1252030385236402194),(67,1252047977422446613),(71,140203236450487),(74,14765490212),(76,1148554259119595607),(80,1071985918628978875),(81,4746653356196485508397205608374318),(85,7969894260384052986004),(90,1049465171914481850),(91,12080971793),(94,14757800614821955338267),(99,104465886920854),(101,981896880899457179),(104,25692219587738157990412294),(117,828761849185181854),(118,8670987630975558926500),(119,7969952807730373992605),(122,995395035397914781),(128,970578542513086570893582401542),(132,126457461932231),(146,10805821596),(150,1747443389764706320),(155,131398552445001),(158,8043757814362546061384),(162,1315079681447624741),(163,128657223270486),(166,1144051209248342203),(173,1324087980348211239),(174,1324114368627277863),(175,8486340043503917547556),(178,9408956498957018251439),(179,4665414777547264438717289609936900),(181,17115717207660793806938369860877467652),(182,1148547112294277307),(184,9408897950511184461879),(192,1053941275965218852),(205,9408686257138100986029),(206,145140367040548),(210,900822187236827194),(214,129758010237125),(216,34088820252698),(217,837761897050505274),(219,7382630445),(220,4161118245),(222,968378385771675814),(223,855786745685713044),(224,1148548761763037367),(230,130307833028797),(233,32644133346332634920386566),(241,127008291610811),(242,7822239234750920949822),(247,1044962122311393487),(248,1153050162232770740),(250,136903896236219),(252,313095338209233607919496440074409666019334),(255,11879694508),(256,8634031099580315844700),(264,1724197957928398740039163722203142),(267,1148521271623344298),(277,8634112170964437073972),(279,6936804533563641110676),(286,7010591510958325874775),(288,128656282968136),(289,8634112170964437073966),(290,3320792278522405650501),(295,855785096552431775),(309,347126898843718052778591208760971042029614),(312,119989687873757699518029861),(313,954862088324022309),(314,140200014897302),(319,4706088536687024855412916282368046),(325,1071986469458690215),(326,855784546662498454),(330,8523702345),(331,918837140670292132),(349,122106156644342787438133278),(351,113262516986039),(355,9408956498957823598767),(360,129758144315579),(371,3763473600595984793604),(375,14124629673820485783700903579871133700),(381,11953868503918762827842),(383,1062970472097333428),(385,569517103424525727710467964944),(387,51682885574723),(392,2231320098346791069407125759377412),(395,12027664488512367419458),(396,12027736546106405347394),(397,2231329999146837660256439613046788),(406,1017916331734122660),(408,46734143701000),(411,6863004044820049281179),(412,524941586582246367568211697710),(416,255044061059602535053017612292),(417,60480052453443),(422,8560244124936155218056),(423,8560262140983932141704),(425,14462675234789779685392),(427,2231258198020096198393180876488708),(439,6308864069),(440,1062970465654128672),(442,3793075543464347007393918110515216),(443,7382605893),(446,1712331),(450,846779546229645466),(451,1053958874459881542),(452,88255569810529639685586981),(455,8707854109071696756923),(459,128657222787158),(460,8670969634171383308474),(461,1486240109874995269),(462,5839118358),(464,7449796687),(466,75264192600716638376313001),(467,16711753897),(468,121510733242522),(478,9187446935889221402782),(479,5167980614),(482,14027440332),(483,14027440328),(489,35808005645431233665030255817890664578431697600516),(494,8781708644858772160691),(496,14351918195407746891782),(497,129205368479898),(504,14499568730631431127044),(509,255041944849009795357267329028),(530,1071986469458731210),(531,8560194570494699421860),(532,109963645902933),(534,1148544913472184495),(535,3505273233905600094254),(536,140203706245310),(537,579394023459990943797818597392),(542,8744752085973725454484),(548,50033483948100),(553,136903896244405),(571,56630956449871),(572,69824827482185),(573,69826371051551),(575,427889799060766766),(577,973046563429947038053867503620),(581,139652943790294),(583,15503868085),(589,60479381159984),(602,884741),(609,127007486206135),(610,999919527357014170),(615,117571245988246132082393092),(630,1315110468310106152),(631,129207449116883),(642,7181344845),(643,7181082669),(651,136904701452469),(659,58830784749615),(660,69825901346863),(661,973109126411171884470838099972),(664,8671014676765800259753),(669,579387977797812130688010534940),(670,112161730027669),(672,8560248627436069617833),(680,1121499123834806441),(688,38884584281582209187160576366010343470),(695,1153058407294869673),(702,1801509127295025210),(706,17181794485),(725,1148548761762848943),(729,1071986469458690235),(730,59379332751396),(731,1769950938648330244),(732,3557007380),(733,1787965337157812228),(734,4026966057),(735,1805979735667294212),(736,14794631044877875544068),(737,15089787958356128956422),(738,129757137559733),(740,3252489),(741,1071985918763294931),(742,126456320319590),(743,14610163604140780027908),(744,14794640053176776130566),(745,14942204997467551956996),(746,1819523525804507194),(748,434221),(749,14610172612439680614406),(750,1751969531393949754),(751,1769983929903431738),(752,38883569972909450109945450417774182404),(754,819754099502702646),(755,3252501),(756,17946484705023646660994497871546990596),(757,3350805),(758,3186967),(760,3252503),(761,1153061706769293471),(762,3186971),(763,3219739),(767,3219749),(768,3252517),(771,2576138397605713162324236069552132),(773,876612),(775,3186987),(776,3219755),(780,26307002377),(783,3219781),(784,954865387664900180),(785,3187015),(787,3252551),(788,3318087),(790,3187019),(791,3219787),(792,3318091),(793,118780356338376633556795396),(795,770176016668516426),(796,56628808704041),(797,71939794188743398815129781),(799,9408825868726549455007),(800,32989308706857),(801,136904701452472),(802,1121523315104096440),(803,14315164335341316472836),(804,74962182506741867878875302),(805,210470662604424519479910858758),(806,1035930180957569126),(808,69826371108944),(828,69826371108919),(834,42373990440961601020782400536692834478),(836,140754200207529),(838,128657088217147),(840,1153061708111470767),(842,1153061708111732943),(844,25692219556204164505796614),(846,1022421581300121750),(848,981897980142665818),(850,1035937872303792198),(852,860289795624386711),(853,6308986911),(854,828761849185206333),(856,837761893560393765),(866,2576138392165030415662204221177860),(876,6308888607),(885,140210459638796627482998127514591128764420),(900,3691372576),(906,7382859823),(911,1144042960696279208),(918,1053968765165486142),(924,828761849185247380),(925,972895731106496695),(926,1044962122311188649),(927,14462598659850004201478),(928,102266662019124),(930,9187519002281500098761),(931,9408897944465281007823),(932,15906726044),(933,104465887043750),(934,140204444598462),(935,140204444598494),(936,1351788),(937,1941669),(939,200565026485530252135976976388),(940,188186834870841032338734891012),(941,1751936540138848260),(942,7181492262),(943,14499483139698522718212),(944,1582216129875072045039775274549252),(945,14295916630),(946,8781708649255677542556),(947,130307900022971),(948,14832853164),(949,50583239565331),(950,4746653364357915760768517141119022),(951,129208120131762),(952,1148548761762881695),(953,963869287578779707),(954,8486466144293484150846),(955,6174711881),(956,1148548761293119647),(957,2089303614319446410256819423412228),(958,15503868082),(959,1613860),(960,60480320782378),(961,1071985917353828522),(962,17181548747),(963,60480052191273),(965,9408893446363412684955),(966,1121513418693976233),(967,136904701427881),(968,130857655943355),(969,1148549312122773662),(970,70730351788228314501013658),(971,1121518367436087446),(972,5704851492),(973,491537),(974,1121517267924459668),(975,8523413693780588830886),(976,6912925775),(977,434181),(978,1474565),(979,3252519),(980,5),(981,60480052387913),(982,1148538315932745878),(983,129205368479925),(984,824258248953872534),(985,986406529182982294),(986,118211795796151),(987,696325),(988,1058466323385409690),(989,9187473964634146775218),(990,104466155479194),(991,1148549312391266462),(992,8117540287063797637321),(993,188185324230183448801647394820),(994,598021),(995,7969952807730373984392),(996,59929088270356),(998,8781695141208057897161),(999,1153061707843354831),(1000,1153061707843297487),(1001,1148521271623344282),(1002,8781695141208057634985),(1003,8634076146023964139674),(1004,8523669574),(1005,8523472958),(1006,1148538315932745751),(1007,71939794188723605458084010),(1008,6308831264),(1009,61029204082720),(1010,136904768676021),(1011,1736709),(1012,140754200363189),(1013,140754200232117),(1014,11207688247),(1016,50583642497056),(1017,1040432681274720406),(1018,1071983720075411495),(1019,968375087236792489),(1021,128654941085748),(1022,8191340772507713487006),(1023,1053952275242664042),(1024,139652338770006),(1025,70126220762173494508462216),(1026,8633977045388865945708),(1028,9408897951063156179119),(1029,7248453705),(1030,56631157776457),(1031,14315015698961427202052),(1033,8781690634857973596329),(1034,6107603012),(1035,7181344841),(1036,1148544913539522743),(1038,3959857188),(1039,16040386663),(1040,32439284441120),(1041,3691380767),(1042,5838921759),(1043,7382859849),(1044,3020202016),(1045,13355376662),(1046,7248388169),(1047,56630687998025),(1048,2190693378812128837810127930261510),(1049,7248453709),(1050,3959873558),(1052,837769598330011686),(1053,9408879931165477650614),(1054,16322417233370934451429413),(1055,124258908299445),(1056,7248355376),(1057,102816485245076),(1058,103915929796773),(1059,698092031129903146),(1060,127558852591799),(1061,130857387475127),(1062,15839494205),(1063,876580),(1064,140204444549336),(1065,16040648807),(1066,50033618231376),(1067,50583642497097),(1068,7382859817),(1069,7416419876731041923236),(1070,128654940790836),(1071,999917329072120009),(1072,6308986953),(1073,113812272791734),(1074,1053968768856744030),(1075,3557105684),(1076,9999974485),(1077,17181409389),(1078,77682265618885333271175327),(1079,2751774728),(1080,1144042963649233022),(1081,15168323771),(1082,129208120131771),(1083,46734613487686),(1084,15772303547),(1085,1941572),(1086,16039616553),(1087,200564724659903710403712040964),(1088,7248191529),(1089,972894631593680932),(1090,1153061699587637296),(1091,1053968770065154102),(1092,463901001410486308),(1093,1121514516997472392),(1094,15772303543),(1095,7382851664),(1096,7181492294),(1097,124259512524978),(1098,7382851657),(1099,5704851526),(1100,8486466154190028390454),(1101,10133946423),(1102,2555858464789129534723152861593606),(1103,7315496992),(1104,9408879927317589729454),(1105,15503868091),(1106,139650057068596),(1107,2089303614319446441790812438183940),(1108,17181802557),(1109,999917878962200774),(1110,56630687899716),(1111,1071984270166999209),(1112,70730351788228314702233751),(1113,1153061708111864030),(1114,61028331667488),(1115,7248535631),(1116,1044962122311262374),(1117,1035947225736921287),(1118,1071986469458690227),(1119,128657089052756),(1120,124258908332215),(1121,9408681751339450286230),(1122,1148520721598955670),(1123,8634076146023964197018),(1124,7248412713),(1125,15905456169),(1127,65289890294415920855236744),(1128,8634076146023964074143),(1129,140203706269759),(1130,1643026224414263318095226185236484),(1131,128655344173108),(1132,981894675970039877),(1133,128657491050555),(1134,119858982117430),(1135,3959873574),(1136,128655075156022),(1137,112712626946228),(1138,51682885640271),(1139,14832804012),(1140,8043627195683929669788),(1141,77077802704576068928028831),(1142,1153058408503091386),(1143,15906717853),(1144,127006345191574),(1145,8523251547150365376681),(1146,1071985919098437741),(1147,139653681676340),(1149,130857655845051),(1150,8523538454),(1151,119860995547220),(1152,124259512541362),(1153,32643948950947293175087113),(1154,1148548761561784510),(1155,128657088274516),(1156,128657491918932),(1157,1121515067961442473),(1158,1148544913472209071),(1159,104466155479210),(1160,129205368488123),(1161,1040455773703495846),(1162,118478825963314075041660934),(1163,1121506819476553878),(1164,1044962122310475847),(1165,104466222637223),(1166,7416419872882147115156),(1167,129207314849979),(1168,128657088421972),(1169,119860459299015),(1170,8670825501939333480623),(1171,3691388975),(1173,9445881488104787468361),(1175,1638407),(1176,7449534511),(1178,140753260478620),(1179,128657088569428),(1180,7969898764534040232084),(1181,9408825884671951364297),(1182,1071985919434211494),(1183,1062978720179642575),(1184,9408902456311715422415),(1185,8781690634858913194150),(1186,1058466871329071253),(1188,140754200109225),(1189,58830785011785),(1190,103366442524820),(1191,1053942380443795510),(1192,65289853509026811628535944),(1193,15772303541),(1194,1121515067961434281),(1195,1144045712428490966),(1197,14966989000),(1198,140753260740789),(1199,1076484567702298788),(1200,13691756731),(1201,140753260732597),(1202,139652608213087),(1203,14631256191),(1204,3959857193),(1205,7859263338287885222045),(1206,981902378591313972),(1207,6912704559),(1208,696397),(1209,9408839380075791401135),(1210,1188989887265972262),(1211,139652607492155),(1212,17047437371),(1213,140754200363191),(1214,770065),(1215,140754200355017),(1216,837761897050218554),(1217,140754200109239),(1218,140754200207543),(1219,8560248631284561658052),(1220,7248355369),(1221,8560329705974331408550),(1222,4161241129),(1223,995415378645057725),(1224,12212086874558538317828),(1225,128656283091025),(1226,7382630441),(1227,2679109),(1228,968378385838825650),(1229,51683154042953),(1231,999917878962176183),(1232,122060220833975),(1233,972894631593680937),(1234,127558852665547),(1235,1153058409375523029),(1236,6107603017),(1237,14499559723433250127876),(1239,1153042465181704379),(1241,59378191736873),(1242,901197),(1243,46733204037661),(1244,50582702866500),(1245,4027015199),(1246,3959857183),(1247,116561655005265),(1248,6174728223),(1250,14124629614399364414520497145393496068),(1251,61026049794084),(1252,2751758353),(1253,1040449725517078678),(1254,1144016572148334655),(1255,1486237360290619461),(1256,32439284178963),(1258,139650057699387),(1259,193141617527008043445176549380),(1260,136904768676009),(1261,51682885148691),(1263,118478235595455469220659206),(1264,136903627710633),(1265,3557105671),(1267,6308864032),(1268,990912328639266975),(1270,6308831261),(1271,50583239565341),(1272,5704687645),(1273,1787975233433673746),(1274,128106796474565),(1275,9408825884121323061434),(1276,34088820318249),(1277,9482693929058885583050),(1278,24482445145825900224364548),(1279,139652272644191),(1281,60479381307469),(1282,120411020501140),(1283,990910129817329860),(1284,6308470805),(1286,6863008542918494183482),(1287,342297763620593673),(1288,2089303614319446428280013556072452),(1289,13624737989),(1290,712711),(1292,901137),(1293,7181082665),(1295,1342130966160039973),(1296,9187442436137817645192),(1297,126458804109511),(1298,69521462848593783112138902),(1300,3691372566),(1301,77077839544019371282784442),(1302,1148544913002586302),(1303,1144030867007455301),(1305,999917328870744262),(1306,128657222492246),(1308,14965989446),(1311,139653681234011),(1312,13691756725),(1313,959370087072440498),(1314,1121513417821561010),(1315,1071985919098437788),(1316,860289795624386715),(1318,210470662272342588258800156676),(1321,1153061708111863998),(1322,69825901027369),(1323,972878685051977864),(1324,2751774756),(1326,140754200223913),(1327,14765490244),(1328,7969961814927950905480),(1329,8523276326),(1330,1062978720179380399),(1331,8560329705973794521246),(1333,9187518994583979081924),(1334,7248207919),(1335,60479314198591),(1336,999917328870744214),(1338,5704761373),(1339,5704917069),(1341,4161142813),(1342,140203706007647),(1343,14647174204573161676866),(1344,120411020501188),(1348,120410819035284),(1349,1121523315305283753),(1351,1144045709810909342),(1352,8670825501388973662362),(1354,4161241117),(1355,4161183773),(1357,7315374125),(1358,4161183789),(1362,7382573097),(1363,1153021022355955860),(1364,59928820023328),(1365,968378385771675817),(1366,4026916903),(1367,1053952271081709638),(1368,1148548761762881719),(1369,12819243180),(1370,1148547112294277310),(1371,6107619350),(1372,1053968770064564326),(1373,24482555826290342481674244),(1374,17180631108),(1375,6107602964),(1376,3020234790),(1378,8080646800015889784982),(1379,6107619398),(1380,56630956449865),(1381,119859452297371),(1382,118211795779765),(1383,7895670381594011983925),(1384,69825163092048),(1385,1148547113099509926),(1386,12685025454),(1387,119860593516741),(1388,9408879922918737649830),(1389,12961514575554903502204478479143059460),(1391,51682885541955),(1392,124258908332213),(1393,9408879925118163730598),(1395,65893504672012993299824796),(1396,6308929565),(1397,900819988415086646),(1398,927841590474686518),(1400,990909029500354708),(1401,959370087273791669),(1402,1153061707843092655),(1403,1121517267924459716),(1404,104465954169001),(1405,117660227166294),(1407,2555846080552147868674356565639174),(1410,8781695141208056643639),(1411,129206442090654),(1412,129207381754029),(1413,8560081976655388672039),(1414,139654017630367),(1415,129757136535600),(1416,120953729032254),(1417,128657222639702),(1420,68310950437828386891301030),(1421,1148549312391143607),(1422,140753327792309),(1423,14631256171),(1424,1121518367436087494),(1425,1153058409241026728),(1426,1071985919098699943),(1429,1121526613773295805),(1430,8523224525002509721750),(1431,1044933531653185672),(1432,140203773452446),(1434,1148547112495603902),(1435,8560118008201522495624),(1436,1040432131384615062),(1437,9408879931715770310831),(1438,1040435979809628329),(1439,188182603630526434778317717508),(1440,131407411994782),(1442,16040845503),(1444,8523364145387923792055),(1445,130857387573446),(1446,1148518521636176031),(1449,128654940938292),(1450,1148531167496429742),(1451,140201558532279),(1452,1035945569489346646),(1454,130857387475110),(1455,140202699579566),(1457,418881499220639797),(1458,8523395679932775022766),(1459,118211795656873),(1460,120960709206197),(1461,9408897951063156121801),(1462,1053941280126353468),(1463,1148547113099706558),(1464,8117526774614707372085),(1465,8634067138824910708890),(1467,842270998262964375),(1468,60480052404303),(1470,128654940602420),(1472,129757137699003),(1473,17047568570),(1474,128657222451268),(1476,846776247694729380),(1477,140201558532283),(1478,139654621659356),(1480,1053934678895403045),(1481,1144006672785063996),(1482,1153051812507123899),(1483,9408830389920309264538),(1484,990912328102305951),(1486,7969948304130679423112),(1489,100616790859931),(1492,7382851625),(1494,102265185853589),(1495,1062978719843868847),(1496,1144031961552445471),(1498,58830784749609),(1499,139650191056955),(1500,846776247694729364),(1501,128655343255610),(1502,1049456374747553989),(1503,837768498012176421),(1505,1053959972629839958),(1508,7248601135),(1509,837761894231523381),(1512,60479515377712),(1513,14832853189),(1514,100617461989524),(1515,1153061707239121071),(1516,824258248953856148),(1517,7181492297),(1519,1144016572014461054),(1520,71335294317890093301924021),(1522,128657088282692),(1523,69825901289545),(1524,128658296529007),(1528,977384485380571300),(1531,990909030104334517),(1532,5704810525),(1534,950363987262218406),(1537,8670956116224333275310),(1539,1153061708111864023),(1542,129758144315565),(1543,1071986469458526366),(1544,837769594772381754),(1547,954863182198333499),(1548,22972099564081151553437700),(1549,837761893828886586),(1552,8117553799512148492474),(1554,1769961386357686276),(1555,140203236311215),(1556,1541641407751917380500990919311364),(1563,846777347407683748),(1564,990910679573217437),(1566,14124507959556428224589473567998083076),(1569,1035927976698961979),(1570,1035926881616838715),(1571,819747495319404598),(1572,32644391713339657538371590),(1573,9371981919625544007806),(1574,6715371481656495358005),(1576,116560715833428),(1580,129207381754012),(1583,128658297012326),(1584,843783),(1585,507921),(1586,761933),(1587,129757137698997),(1591,1188994286990426152),(1592,34088820318256),(1593,98530627521421809893826589),(1594,128656283263048),(1596,67103500542403732950991004),(1597,103366643761306),(1599,130307899957397),(1601,139654621528252),(1612,117660227297366),(1615,77077655112609079869554862),(1617,972882535221813384),(1618,631414709925937440260623696008),(1621,8781708649257691111597),(1624,8634112172071532838970),(1625,131407344877727),(1627,1053934679164272720),(1629,3772973882778427868728297452077060),(1633,14124629614400271108885208117274525700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2107574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224411b83050fb9 0x1c443788c170dc2 0xc1451943a38052 0xf3437b81a51122) (w 0xb1c00183a30af2 0x10021d1c07d02ca 0x8dc03d87ad1176 0x1be437482a707b7)) (q (w 0xb1c1e680470746 0xe8e03e81650006 0xc14242c08d0f59 0xb1c2e684f18976) (w 0x5941d185ab0a26 0x13c22ebc00300fa 0x175c39585ab0a26 0xc0b283a3058e))) (q (q (w 0x7f446a88c882cb 0xc9426b86bd0c82 0x197433b86f30dc6 0x1bba163c1d1008e) (w 0x20821d1c6f1112e 0x21041df83331206 0x1b8437f89bf0d9e 0x225c36644f18d2e)) (q (w 0x127422685d28baf 0x27f40cc88b70c2a 0xa1c4de826d138a 0x318c0d8892f0bae) (w 0x2cc3d283a309e2 0xf3419089530872 0x33c22d84fd058e 0x134452384f5060a)))) (q (q (q (w 0x202415281eb03ce 0x744014890d094e 0x16ac271807d0132 0x66600181650a6a) (w 0x6e456782710b9d 0x33c25784b105f2 0x2c1c6078a4709fa 0x197402180470956)) (q (w 0x27ea138c2a70d36 0x6c1a642c789d6 0xa9c138823489d7 0x1c3437986e30e36) (w 0xa429a85ab0132 0xc0cc807d02ca 0xa41ed86e08133 0x6c5974271879a))) (q (q (w 0x15744a98bbf0dde 0x303c27e84b11016 0xf3402180470956 0x241415281e104e2) (w 0x16ac0cc80b50132 0x11c03e81650a6a 0x29420043db8006 0x8dc597818b00f6)) (q (w 0x29609586e7188a 0x1bac19e818d0d65 0x1eb42008305064e 0x8d411b801100f6) (w 0xf340e880470c72 0xa1c0e9418d98c6 0x318c0c6866f0d92 0x254c09580a50f4a))))) (q (q (q (q (w 0x291c27e80cf0aba 0x10c02384ab181e 0xa941e680b50b56 0x24140f381e103d6) (w 0xa9413880030a6a 0x16ac0cc8099120a 0x11c03e81650a6a 0x1d3a03ec3db0006)) (q (w 0xa403e80550a72 0x26fc447407d8006 0x27c436640998e26 0x129438483c313fa) (w 0x238457540a5925e 0x474537889a8257 0x4ac052811f0932 0x2c07c80990402))) (q (q (w 0x14dc02c400b97ca 0x29406288c6814b 0xc2d6853700fa 0xd5c1848b84823b) (w 0x28643e282f7112e 0x5943c0870682cb 0x84227800a831b 0x26407c892f031a)) (q (w 0xd541b3819506d6 0x31426287bd0506 0x144c014807d00b2 0x16b429b811d0ab6) (w 0x1e045b6400b8006 0x6320ccc4d7031b 0x4bc1428199084e 0x7fc1aa81950252)))) (q (q (q (w 0x13143de828304fa 0x1f405280c50c7e 0x156c00185ad0a26 0x1df2005c00b023a) (w 0xea421c411d84ee 0x476001800b023a 0x4e409d884f070d 0xc141d584c504f2)) (q (w 0x156c02c816309a2 0xb1403e811d0aae 0xc27080290016 0x213c09d8b88823b) (w 0x63614c82050e26 0x2e240c18185119d 0x60e10280c3024a 0x60c14081291711))) (q (q (w 0x12a40b188b88307 0xb140ccc059030b 0x116c4d2843a83a3 0x99c46741d38186) (w 0x49420e81d1003a 0x2c162805903a6 0x474014807d0006 0x6344c486ba83a3)) (q (w 0x74e38986ff09fe 0x146c53a8ac115b5 0xe1c4b886590d72 0x13240a88305112e) (w 0xe4413484a91172 0x1641528185125e 0x47403e800b058a 0xa40e881d3041e)))))) (q (q (q (q (q (w 0x10740c184e0823b 0x60e0148299040a 0xe1c44b8ba90d71 0x61425484c9060a) (w 0xb1403e818300b2 0x4740e881d30016 0xb1403e80a50052 0x54456c411d8016)) (q (w 0x1f0a0c1c273046a 0x26344648a7b0782 0x83c0c686bb03fa 0x13fc42781b90306) (w 0x1a5c02c87130dc2 0x6620c1c2690cb6 0x2e720c6c07d09ae 0xa020ccc345068e))) (q (q (w 0x74621a835d12c2 0x2d2c0e88199076d 0x83425484d1025e 0x66618f80290122) (w 0x2e2c0cc84a900b5 0x63403e8267058a 0xc00582c5023a 0x1f0c11a8c468333)) (q (w 0x6d40a883d7089e 0x12a42aa84d100a2 0x2fc404f834b0772 0xbac421822700ca) (w 0x182c28284b50276 0x83c13484ff109e 0x27e18f8299040a 0x142c0e8c1b90961)))) (q (q (q (w 0x26344b887c303a7 0x198c35386c314ea 0x60c1348b8b013e 0x634014807d054a) (w 0x83c00582c5023a 0xb1403e80a50332 0x224478400b8016 0x2ac4160853700b2)) (q (w 0x2e001807d0016 0x84204fc519111d 0x31c4184897103ee 0x1c7437c8aaf0e0e) (w 0x2964978c630852 0x29436682f716f9 0x155c45740a5917e 0x328a08ec4d711d6))) (q (q (w 0x132c2688649067e 0x155c133883902a2 0x3e4052811d11a2 0xc2d682a50596) (w 0x1be208ec02900fa 0x2941538183834a 0x22fc095805901f2 0x153c0eb89fc814b)) (q (w 0x4ae27f888f0a0e 0x4c00783f70ced 0x1be415386e8831b 0x153a095c18d0256) (w 0x66627f888f1576 0x7cc58541a5831a 0x31c411a801b0276 0x69437c86e90302))))) (q (q (q (q (w 0x1e944f8812b153a 0x4ac54e81a48303 0x135c0c0412b93e2 0x4ac37c828716da) (w 0x29402c80f911ae 0x1e9445f811d0a26 0xa4001883b00fa 0x146c1d0873e814b)) (q (w 0x318c53a81990ebe 0x6e427f84b50a0a 0x63464c811d909e 0x1642d682a501f2) (w 0x4ae03e80031076 0x7dc2ed86010289 0x153c42c83bb036a 0x213c4478a19031a))) (q (q (w 0x83c095851309fe 0x20ec02c80f9014a 0x1b72095c07d0006 0xe8410841458af2) (w 0x21fa0c0c2a71262 0x1b0c65b898d02a6 0x696153867d0cc6 0x6c26b825f166d)) (q (w 0x6040b28707034a 0x25c411a8a7502a2 0x1c7437c86e9054e 0x3e4095867d0d4e) (w 0x1f405288bf00b2 0xa400580031076 0x1d6c040839c814b 0xc641f9412b87c2)))) (q (q (q (w 0x6e401284710c56 0x29d408e881705e6 0x1be45dd884f12e2 0x1bc432b86710de6) (w 0x2b540c4402598c6 0x2f6461b82530126 0x31c2049cb3902d2 0x29d44de8a9d1986)) (q (w 0x198c33e86d702cb 0x62663183910af2 0x62049c1490125 0x4ec0bf89c706ae) (w 0x9542e483e1044e 0xa242e7880f0242 0x29d44b882df050a 0x1b0c33181fd131a))) (q (q (w 0x80c049818d0af2 0x318c012868d0312 0xe4429b85ad054a 0x2c00184b700fa) (w 0x1b2a00cc029014a 0xeec59e89d713e2 0x141444781b30a9e 0x19c434786f909fe)) (q (w 0x2d32012c6f10cae 0x24e4b486c302d2 0x5fe10180890519 0x942bc80930dae) (w 0x3e416485ad0a26 0xc03e801900b2 0x2e01480a50016 0x11c41fa80fd0945))))))) (q (q (q (q (q (q (w 0x1b8429382428033 0x1dc402c40258e22 0xdd456d40938a7e 0x4740dc803508e2) (w 0x29d4134884f0a0a 0x1454051403598c6 0x158413540a383be 0x13fc40b854f03ee)) (q (w 0x24c1c880350146 0x107c3f3807d0006 0x2c0128029031a 0x29dc4eb40258052) (w 0x28643db854f0a9a 0x2962ff852a8147 0x47603e80030125 0x2e244d5813f0d81))) (q (q (w 0x210c39f806507ae 0x213c01a813b055e 0x81435186e7104a 0xd63db841f0532) (w 0xd04052c0a50e7d 0x22444128bb502b2 0x145450c875d0313 0x153c0fd883c834b)) (q (w 0x23842588bc910b2 0xd428a875d034a 0x4741c887b7041e 0x634014820f0456) (w 0x153a012c0250016 0x7e201ac1fb0a06 0x1c3433b869b083e 0x180a08ecb590052)))) (q (q (q (w 0xbcc1c483170c52 0x2e1427f884f102e 0x24c1c8811d1122 0x1b8c38d875d02b2) (w 0x1f400180250e1a 0xce2012c00b0052 0x1454188803908da 0x19d438886f10dc2)) (q (w 0x622049c65b0d2e 0x28643d0875d0f6e 0x6342e681450a2a 0xa40128c990126) (w 0x19f457f40258016 0x8d2049c8250d4e 0x24c08ec159055e 0x9a43958591083e))) (q (q (w 0x60400082ee8127 0xc44508893114ea 0x1e8404986f9054e 0x1c74374872b104a) (w 0x1c4c331867d0d4e 0x960058029004a 0x1a42e080bd00c5 0xb6c142891a80c7)) (q (w 0xfd403d810304a2 0x82416084710242 0x198401a81988127 0x1d2a05ec9f10cf6) (w 0x2f20a2c90f025e 0x1c4439586d50126 0xc55885130052 0xc0c27f8bc8817b))))) (q (q (q (q (w 0x1d620c4c0290d9e 0x27c4051850100c6 0x318401a83431432 0x21645e480a480c7) (w 0x18c6308a1916a6 0x1f9c0c4809307ea 0x1d740a8825100f6 0xe441048269083e)) (q (w 0x2f42898a190a7e 0xb040018ab1028a 0xa4005802500fa 0x1c4c21986d680c7) (w 0x9a42c8841f00c6 0x2ac40a285131432 0xa401282c10006 0xfc12c8bc280c7))) (q (q (w 0x18c38d84bd02a2 0x2ac41608513028a 0x18e012800b0006 0x84409088b50031) (w 0x24e29f81c08033 0x2960148063117d 0x6645e484710ed9 0x27c428a803509fe)) (q (w 0x107c01487b7031a 0xd2201ac5790d96 0xee45ec87b1012e 0x223c09d81b305d6) (w 0xd442784ff0c16 0xc140a885791962 0x2d428a88910eba 0x25bc2f040358006)))) (q (q (q (w 0x63436b828702d6 0x1d2a05ec6a70f6e 0x620a2c5ad103e 0x6635383910a42) (w 0x26ec1fa84cf0259 0x5ae4b887b708e2 0xa1436180651771 0x126c16c815507ae)) (q (w 0x29d40b589d70422 0xd0c4b886a70f6e 0x5141528019097a 0x2f4101818d12e2) (w 0xe4405280350df2 0x18c62f807d0126 0x94001800b0462 0x6653d87568017))) (q (q (w 0x2e031800b028d 0x16ec09580811451 0x162012c5cf101e 0xc03e87710142) (w 0x14cc5c58c02806b 0xd6005807d006a 0xba427582ed0dfd 0x17ec05d81b080c7)) (q (w 0x8dc04085bf004a 0x126c18789d6804b 0x9417983d505d2 0x310c53a89710302) (w 0x1edc35186f70dce 0xa9c1578afe804b 0x2865df815e8127 0x56425c842f07e5)))))) (q (q (q (q (q (w 0x1edc04982350622 0x172c31d40a58f42 0x86c038876f0e92 0x135c0548ca50c42) (w 0x132c192833b067e 0x1bc446f815109a2 0x1aa425380290dc2 0x10fa05ec2cb021a)) (q (w 0x1dea095cb990b96 0x1341fd846d00c6 0x8dc0f281590102 0x2d4194871111be) (w 0x1a5c37886e1017a 0x3e415280290cb6 0xb2c524812b06aa 0x2c218807d006a))) (q (q (w 0x171c4ba404d8006 0x275c23f83f102a6 0x225c26b846d0d6e 0x1edc182832507e6) (w 0x25c4631818d14ea 0x163c63f822c80c7 0x2f64a985cb024e 0x18e07c806302e1)) (q (w 0x2f420a2c4990aa5 0xfcc23f89271262 0x237c0a884d1060a 0x129c58284a700c6) (w 0x125c02e83d680c7 0x275c2f782df010a 0xfcc1fb846d0906 0x1a2c32a866f060a)))) (q (q (q (w 0x2f20a3ca7512e2 0x4c462386c9050a 0x2b4c01a86dd189a 0xa9456981630016) (w 0x1b7407c81470016 0xa9403e82cb00c6 0x13400580350862 0x540ab817c80c7)) (q (w 0x1bbc275834d0d6e 0x1e84417897113ae 0x107c01240bd8dee 0x29403e82cb01f2) (w 0x138c53a8c63017a 0x4ac1aa80f9054a 0x29243db818d016a 0x2c001807d0596))) (q (q (w 0x107c2c88029006a 0x7f40aa817c817b 0xd3435a80150422 0x20bc4b886df09d6) (w 0x1a2c37386dd0f42 0xa94014818d017a 0xb2c524812b01f2 0xc05a800b00fa)) (q (w 0x1340318329006a 0xc5418840158862 0x1bc437087110976 0x144c32d86970cea) (w 0x229a026c0290a5a 0x1bdc3d083430126 0x2642031c8250d1e 0x1edc051835b0a16))))) (q (q (q (q (w 0x28e13f81668127 0x28c01c80930049 0x318c53a80a512e2 0x1edc0318825054e) (w 0x142c091875e804b 0x56c0fe885905c2 0x176c1f087a7025a 0x1a2c3db818d0e7e)) (q (w 0xf5a01cc97101f2 0x126c3ac8c1907a6 0x1e843db848314ea 0x31c428589710686) (w 0xaa45e481d502aa 0x1e8425e80f90072 0x1a2c37386dd15da 0x138c2c8841f004a))) (q (q (w 0x1340c680b50a26 0x54296807d006a 0x2dba00ac00b0006 0xc0e0402596aa) (w 0x13604482508073 0x3045d1874909f1 0x10fc277843a80c7 0x96457c406380c6)) (q (w 0x10ac63340938c9a 0xd842738093107e 0x30343b4406380c6 0x16425580628127) (w 0x18e001807d004a 0x132051c07d00b1 0x82c28984bd02a2 0xe403180a3014b)))) (q (q (q (w 0x2d5c0058015006a 0x20743674015802a 0x13f431d40398de2 0xa2400c85cb0aaa) (w 0x19040fe815312a6 0xc9426b87730d7a 0x237c0a884d10996 0x2dbc29684a7054a)) (q (w 0x18e37986770cba 0xbdc25c8bf90095 0x2134136404b912e 0x10ec0ca84e90166) (w 0x156c0a484ef0272 0x24c4f440bd92a6 0x258c05e8557058e 0x2b3c27586d10b5a))) (q (q (w 0x544194804b0e02 0x197415388df0eea 0x3e438686770d36 0x18c38d80b50de6) (w 0x1f402c86e30052 0x54001800b006a 0x4ac2cf89628127 0x1c0456784eb0da2)) (q (w 0x1dd419488df0096 0x1c6c04982a51492 0x1a6c32e8063016a 0x1c3400580030cee) (w 0x1f402c80f90052 0xd400a86f30dc6 0xb2405285ac8097 0x12c012871b00b2)))))))) (q (q (q (q (q (q (q (w 0x54005800300fa 0x175c143826c802b 0xfdc03d80aa804b 0x38c182831f083a) (w 0x15fc5cb884b175a 0x1694022893f0e92 0xd41b185ad10c6 0x2c00a85330006)) (q (w 0x1074055404b8052 0x19408f82470036 0xb6c0f9818b0326 0x31c409d8259042a) (w 0x1b3c3108039050e 0x2e5a01cc6f1054a 0x13ec3b48129066e 0xd8c29980451956))) (q (q (w 0x2eb4094822c80c7 0x1d1c21f84f70b06 0x1140318557058e 0x16b443185a50416) (w 0x211a031c53306c6 0x1b440ca8b97050e 0x12c27d857f0de6 0x169415284a7127e)) (q (w 0x18c29983630b5a 0xc0058035002a 0x1edc3478cba8097 0x1a8c0b286d48127) (w 0x318c66140a58f6e 0x27c44de8c71153a 0x844179816a8157 0x2f64b88bc9095e)))) (q (q (q (w 0x13f44a085570731 0x16b41528391017a 0x1edc05586870a66 0x16b41528063014a) (w 0x24c00183910a66 0x18c2718591083e 0x1c6a049c18d0006 0x24c37986d1159e)) (q (w 0xa402580b50072 0x18c29985ad10c6 0xc0058035002a 0x5606883d48017) (w 0x1e5401ac08b0f65 0x16406283cd087e 0xe6001807d0016 0x1bba025cb8b1221))) (q (q (w 0xe1a049c6f9112a 0xc1419080930af2 0xf3401488b10f5a 0xc29f85130072) (w 0xe603e800b120a 0x45c08987d70f59 0x16401c80a5879a 0xe6001800b00fa)) (q (w 0x2dbc296886d180d 0x2c01c83cd00b2 0xe6193800300fa 0x16401c808b14e1) (w 0xc005807d079a 0x2c03e8059006a 0xd40f1883a806b 0x2d7201cc00b0006))))) (q (q (q (q (w 0x14dc3d68039048e 0xd40058a2d0646 0x1c4428a80988073 0x13fc36140998e26) (w 0x25c0df8b37100a 0x5443b4809b013a 0x10dc3d683ff0f0e 0xebc1d98ab9097a)) (q (w 0xf3403e89050a26 0x2c001803909b6 0x22443524097806a 0x2760148305070e) (w 0xa9404e889b0f59 0xa44438099012e 0x24ea01cc00b0072 0xd400580390822))) (q (q (w 0x28ac16589048073 0xc022807d0072 0x85a01cc0350016 0x10dc3b48583033e) (w 0xb0455885a9075e 0xe401a800b079a 0xeac24240978006 0xf3401c80970ffa)) (q (w 0xd40058003008a 0xefc0ba8a0e8073 0x1bfc31084a50666 0x6541d18025137e) (w 0xc1418e81af09ee 0x1da42bf82a500c6 0x5b44fb80b30882 0x1a543dc8747156a)))) (q (q (q (w 0xa401c853306c6 0xd40058003079a 0x162c0e68b988017 0x25fc19240258b0e) (w 0x14b43c980a50f9e 0x16bc2d480550e9e 0xd6014800b0006 0xc2d787cf0145)) (q (w 0xe6014800b00aa 0x1f3c0fa807d0d09 0xa402a874f0a5a 0x16bc2d480390592) (w 0x253a031c0030016 0x1594266815111be 0x116c03c80a70152 0x155c086811703e2))) (q (q (w 0x1e3c0fa8093003a 0xb242898063006a 0x14b42d785a90072 0x2c02a80030e9e) (w 0xa7c3dd40798052 0x29ac03c407d8ed2 0x116403e8bd3078a 0x16a4031855b004a)) (q (w 0x1d3c29685af0f9e 0xa400580550006 0x16a2001c039006a 0x14d42d5400b8582) (w 0xa644086c2804b 0x122402c853507b9 0x13ea01ac3ff090e 0x15641ee84f50706)))))) (q (q (q (q (q (w 0xc3c1f94039826a 0x18342db803b08da 0x152031c15d0c12 0x203203cc2651516) (w 0x2c203ec72112ca 0x1dc131841901de 0x25e1c684608127 0x26624680030925)) (q (w 0x26204ec3d90e2d 0x26c59b40a38232 0x2a2c0b48b2d09aa 0x129c26a83a48137) (w 0x29e1e7855c814b 0x160c52082fd07d9 0x15a2055ca4500ea 0x9c58e40b189aa))) (q (q (w 0x2d619f801c804f 0x153c0da8177167d 0xb8c18b40bd8962 0x3460b4879e8183) (w 0x191a071c08d1739 0x28943cb40ef8a12 0x1bf208bc40b0792 0xe12095c96712ee)) (q (w 0x15cc392412d841a 0x51e43881318ae2 0x2bdc540857f181a 0x16bc205810913ea) (w 0xeb460640318062 0x42601687490922 0x4240a4c1ad1501 0x21c2084c02d0e92)))) (q (q (q (w 0x22c231810910ca 0xf24018840307fe 0xbfa018c5af0816 0xe2c0d6814710f2) (w 0x2bdc3ce80730066 0x16bc1e4803111ce 0xc404681168063 0x1a2426c84d516ce)) (q (w 0x11a4372403193b2 0x45e5db82348213 0x1b720a3c2b30dc9 0x30420aac6ed0aea) (w 0x2a3a0acc9cd176e 0x57e140827b0226 0x1c5a0b2c5750de9 0x58c4c5416791fe))) (q (q (w 0x15cc376416b8aae 0x1bb400186e482db 0x1aba0bbc46f08ca 0x3aa0bec69f0006) (w 0x80c4458999021a 0x1d453040eb84c6 0x60620582630126 0x299a0c4c5730e15)) (q (w 0x12fa0c5c3fd0232 0x68c52341998ef6 0xd64211402d805a 0x7f40a08178833f) (w 0x1c1a0d8c157034b 0x2b9c48741b389fe 0x6fe1e18854836b 0x6d610282990369))))) (q (q (q (q (w 0x2bcc0fa80710252 0xa641318229044e 0x11540a641c1840a 0x73628e859a829b) (w 0x1c620eac5730dc9 0x15cc39141d79002 0x11c16741e18e5e 0x169c1da85a883c7)) (q (w 0x25a435f41e590c6 0x4411c866e83cf 0x9544cc400f801e 0x1c84001871883f3) (w 0x24fa0ffc5750af6 0xf3421b80e90e92 0x8063dc836308fa 0x1c92108c4e70991))) (q (q (w 0x110c372421b909e 0x90e2bd86f08457 0x129c1c189230421 0x14b45928ad28423) (w 0x7bc5334267894e 0x100c0c583fe83df 0x9ae0d58c7a8317 0xbdc38184650e01)) (q (w 0x110452e894907aa 0x2974386427183ea 0x7d4138870f08ca 0x9de0fa890884e3) (w 0x169c13cc53516bd 0x1c5c34a8b8b0b52 0x9f60fa870f0ae6 0x1bfc38788570e19)))) (q (q (q (w 0x2524220827704fa 0x2bd4024427783ea 0x1263e88b8b0b52 0x1622058c2650161) (w 0x541eb427d91de 0x13f4454801484ff 0x1cca144cc4907ae 0x1f42b887250ae6)) (q (w 0x19cc5748288851b 0xa264a488610d26 0x1b54366880d0da1 0x2c44a48a5d0512) (w 0x9dc13881c10882 0x1abc340827e84e3 0xd641dd885484ef 0xdb4172880f0c5a))) (q (q (w 0x17ec4b885c084ff 0x9fc2118bb10172 0x15cc3578277051e 0x27c43b587b712ca) (w 0x110413885af07aa 0x16bc400826903ea 0x1ddc381427f84e2 0x7343918643053f)) (q (w 0x9fc39482650566 0x110413885af12ca 0x5b437241cd83ea 0x9c42d781cd04ff) (w 0x9c42d7816703ea 0x20340c441cd83ea 0xb1c4068702858f 0x75e4b281e103ae))))))) (q (q (q (q (q (q (w 0xe9c0eb82650135 0x16bc0e682090aa2 0xb3a04dc1f504e2 0x736140827b0226) (w 0x7820c4c1890e05 0xe9c2718189051a 0x26c0fa82710b5e 0x110443081888137)) (q (w 0x7d413885af12ca 0x26e132809b0c86 0x70404d88a50da5 0x26e0fa82710b5e) (w 0x7d413885af02cd 0x14741e1865082cf 0x6262b987030e46 0x7d40c488610e15))) (q (q (w 0x75e3bb870a8313 0x6240eb8469053d 0x9944f084131516 0x7d413885af0882) (w 0x2f204dc1670136 0x25e205ec5d90a16 0x62620a816780aa 0x1cbc18682eb065d)) (q (w 0x784540807c83c3 0x1c2c39783c30832 0x1ca20f0c721074e 0x15403e42718886) (w 0xe9c385872f03c2 0x11402382cc83c3 0xaf615e8a90851b 0xd92163c3ab09f5)))) (q (q (q (w 0xb2627a84fb0706 0x250a167c557079a 0xebc27c42e58a5e 0xa02174c55709ea) (w 0xbc43af42ed840a 0x1140f142ef8b6e 0x147c5bc854c83c7 0x434085825085ff)) (q (w 0x93e12c824e8217 0xc0e1d8811900b1 0x8a2187c4d513b1 0x153218fc07104aa) (w 0x263c2c44327937e 0x46c04c43378b0e 0x11bc00186da8673 0x16219ec6d112da))) (q (q (w 0xcfe34a86910be6 0x162213ec2a104f9 0x6d204bc58b012e 0xa64421828101ca) (w 0xed40c541b5840a 0x103c26983210e8a 0x2c7c46d86f88317 0x169c08d85a48503)) (q (w 0x4c451f87288543 0xd1600182808687 0x2e0a156c2ad0de9 0x7fc3794345868a) (w 0xd1e2bd86dc83ff 0x7941a4c3b11095 0x14b4459811b0132 0x16bc024434b94a6))))) (q (q (q (q (w 0x9c613887168093 0xd365ab83231095 0xb3a1acc5330f7d 0x2b2c488435b960e) (w 0xf341ad8b4507c6 0xd8e15982d886bb 0x104c1e4825d01c5 0x38c3fb801c81c7)) (q (w 0x5ca071c55b04ba 0x2ed435f436783d6 0xa74064436d8aee 0x7a410b828306eb) (w 0x169c1da8cb30a7e 0xe0e10482c10016 0x16bc22184650511 0xa040e086d70686))) (q (q (w 0x252438142898aee 0x1b94391836d17b6 0xd0c2bb85af0706 0x1a24361436d8502) (w 0x1b5c1a185af0362 0x1c721c2c2810382 0x1c4c392828914ba 0x16bc1c186e9070a)) (q (w 0xdb41a1872b0502 0x70436b81b10d86 0xa042d783830dd2 0xa261b683430e56) (w 0x1afc0e08a1b0da5 0xa241b6c7250162 0xe1614083430b5e 0xb6414288cb0b11)))) (q (q (q (w 0x1c4c34486c303fa 0x1c744bf899310aa 0x12415283850aee 0xa041a185af0512) (w 0x25fc05887fe8093 0x1242bb85a70a26 0xdb41a185af0512 0xa041a185af0512)) (q (w 0x1b1c27f89b28093 0x1b0a058c8f70ae2 0x2c647b80b110ce 0x1c1c48b89550121) (w 0x15c438e872b17ce 0xc41328a8b03c2 0x30c06281250162 0x28141758b7300ca))) (q (q (w 0x7040fa83cb07ca 0x1240018b83029a 0xc5c181f50832 0x89415140498092) (w 0x1ce2048c0f10392 0x11463c40b184c2 0x1c72022c3c712b6 0x1f32062c701052a)) (q (w 0x22c562414d8316 0x2a2a0c5c3cd0826 0x1b8a0e4c41904ca 0x48c251417782ee) (w 0x98603a8a56844b 0xa0626983211091 0x23c202bc11b00ad 0x82c1de428987fa)))))) (q (q (q (q (q (w 0x1cec191899f0236 0x267c39d82890826 0x156c3f942898826 0xa2612e808d0512) (w 0x53626984a90299 0x1e4214ac4190ad5 0xd2c1508099075a 0x3162191c52d1166)) (q (w 0x12422a8a0500e6 0x1cc092436d8832 0x92c05780ad1946 0xe1e03983ec870b) (w 0xe262c5845f1269 0xa6c3b388e70b0d 0x1d45ea43998712 0x740c08a20873b))) (q (q (w 0x6841748364874b 0x1174473850f181a 0x1cc22b83e68753 0x740758b9c8767) (w 0x127a075c08d04ba 0x93206bc0d701be 0xc62099c5590266 0x24c42cd43b78c46)) (q (w 0x14bc02d42b98572 0x1aaa02dc53100b2 0x104420243bd8886 0x14b421243bf863a) (w 0x7e610181f8878b 0xc7a15ec2090579 0x81c058431f8406 0xea627783a88163)))) (q (q (q (w 0x1fda1d9c3cb0765 0xf340b543c78416 0xf4e08a878a82d7 0xd208bc231022d) (w 0xc1c140358006 0x2f601180bc8707 0x23221edcc610eb1 0x29ec00c83e101de)) (q (w 0x12ba1eec1fd1046 0x259c37e42ef85de 0xfde2b986fc87e3 0xff6285813f0b69) (w 0x2f8401783610089 0x50400b404598ce 0x13f418080450d96 0xf4419a8799095e))) (q (q (w 0x171c220818305ee 0x195c1e186f50ebe 0x142428586ef0d1e 0x1bbc17b8bf9095e) (w 0x31e0b480c6802f 0x157c175887b1719 0x11545c6418388aa 0x3c42d883888803)) (q (w 0x60c54484010e92 0x259c2c88b830abe 0x25240d886b68307 0xfc42d789830dba) (w 0x1520d8c6f700aa 0x6c509440b88a6 0xa8c0d681c70326 0x281461087490122))))) (q (q (q (q (w 0x1241b684551502 0x64e20c83b304ca 0x259c0d6c0550816 0x6fc37841c78dfa) (w 0x297414a86ef0de6 0x9940e385af074e 0x15b20dfc1ad0dea 0x2f2c36541c78832)) (q (w 0xbdc0df84df0fca 0x20bc37986f10dde 0xa5637786f10dee 0xa542d7856f1645) (w 0xa8c0d886ca8547 0x6c602a83f1052a 0x6b637b81ad1419 0xa561e5888d0091))) (q (q (w 0xf2c024888d0359 0x1bdc28e83f70dea 0x25720d6c6fd0362 0x6b2013c389004e) (w 0x1fac05042a38b5e 0x6c420a82a3130a 0x16bc20c85668143 0x6b40d880a109be)) (q (w 0x104c07540a1837e 0xd8c142809481d7 0x9740fe86dd012b 0xe9c3218bbf0d6e) (w 0x28400186fd0a2e 0x14941f080ee835b 0xf0c4eb83570aaa 0x6fe23a86d88363)))) (q (q (q (w 0x110c37a81ad002d 0x11e437940178882 0x148c4c041ad8062 0x19c40d841ad835a) (w 0x6b40df86570d1e 0x6b600b86f10786 0xa8e142836d12cd 0x72435b81fd05b2)) (q (w 0x56405080170de2 0x1bc4322859104ba 0x6b437780a1002e 0xd2c3f581f0835b) (w 0x11042c3858b1656 0x28400b86f10b5e 0x7c600b86f10832 0x1574105815905b5))) (q (q (w 0x1bd41e58049094e 0x28422380d901be 0x28206cc0170de2 0xa140ac8c1b0392) (w 0x1574220858f0416 0x1bd41e58049094e 0x1bf406c81ad088a 0x5c37880a103e2)) (q (w 0xe242c0836c8713 0x1bd400b86f111da 0x1bf406c81ad088a 0x224092401783e2) (w 0x7405680930f8e 0x19140e4841900ea 0xe92056c0a104ae 0x2b40e480d98a2e))))))))) (q (q (q (q (q (q (q (q (w 0xa8c1b140ad8142 0x2840e486b703fa 0x301c19141258dba 0x1bf42d78a1b0df2) (w 0x1adc05686cb024a 0x2b42056c0a10392 0x4962d786fd0786 0x6b637786f3002e)) (q (w 0x9744c282890c8a 0x159a056c0a1015a 0xa3c61e41ad835a 0x1a3c5df836307aa) (w 0x1bf435b81fd041e 0x2b437880170b5e 0x2ba40d6832b0cae 0x9942d786fd08de))) (q (q (w 0x1bc4379856d0ace 0x1ddc37741ad815a 0x1bc400b81ad0836 0xc141d141ad815a) (w 0x1bd40c5820114ce 0x2b438f84a70ae6 0x16bc37e830f041e 0x62e05084130ace)) (q (w 0x62c0a683cd12cd 0x104c2b385af0dfa 0x1bba0a6c1ad0142 0x1fa428b86f3024a) (w 0x2840a686cb0fca 0xeb419c4125802e 0x1bc400b8776829b 0x134c00bc6ef015a)))) (q (q (q (w 0xd2a056c0a1024a 0x9743214125980e 0x2b436e80170317 0x18cc08040178142) (w 0x322050c51f0a8a 0x155c39e40ad8222 0x22c25481ee8203 0x406080840307fe)) (q (w 0x290a0d6c9d5002d 0x77425d41ef84aa 0x2ddc47841f1897e 0x6ac26182bf00b2) (w 0x8061048a6505a2 0x2d7a144c5211229 0xa8e2d285a70586 0x1344128853716a9))) (q (q (w 0xc3e44981f48587 0x200a19cc4d70fa9 0xa14641434b89ae 0x11041b6c0030abe) (w 0xa44258864b0ed6 0xc27f86af0d02 0x16c44348aa68713 0x8141b684410ed2)) (q (w 0xdb6001855f0dfa 0xc1b683890db5 0x129c103890086db 0x2d141d684fa8713) (w 0x4cc0d582bf077e 0xe8e104808d1332 0x98c20c809304c1 0x9861d8874e8127))))) (q (q (q (q (w 0x1d320e3c25d038d 0x10b202bc74f00ae 0xec602380430132 0x132a1d9c2bf04f5) (w 0x9ec0af81cd03d6 0xfc64af8542839b 0x13d427c83af06c9 0x1541c48bde875f)) (q (w 0x28bc1ea438983ea 0x75c1c4827087ef 0x31c20ebc3d10092 0x268c363415982b2) (w 0x60436d83c90826 0x60600e81d70e2e 0x6b625388c10359 0xc9426187910519))) (q (q (w 0x9240448b411096 0x6b42ad816f070a 0x24c20c825d0302 0x71c26f8049003a) (w 0x741fb8716803b 0xc040228bde8113 0x9c40fa88c909fa 0x12436380890882)) (q (w 0x76385801d0786 0x173c2f389d100d9 0x113422783fd013a 0x5c5ef820f07aa) (w 0x28bc42a872903ea 0x1b1c35786670786 0x74376870b0e42 0xc3a022c7170302)))) (q (q (q (w 0x215a044c4a7041a 0xe1c52340938882 0x24c0d5887d0f06 0x275400b80890e52) (w 0x604390870b094e 0x1141d286c70832 0x2032044c049003a 0x22439789a313fe)) (q (w 0x10640c0870b0e42 0x1141d286db0d8e 0x59c00b401d803a 0x742b580ab0382) (w 0x70400b818904ae 0x7046254045803a 0x7428b8207008a 0x640a98a58808b))) (q (q (w 0x215413b828f05a6 0x5043338681093e 0x259413886c703fa 0x1bb45ef81f50e52) (w 0x1b6c00e87210316 0x296200cc717008a 0x6419084cd02a2 0x1b1c00e84d30282)) (q (w 0x12425380450db6 0xdf42638a6a8033 0xb4427a82fd0272 0x7342c08961108a) (w 0x134c4ea80170356 0x124253804512fe 0x6600c855b003a 0x6ac10087670765)))))) (q (q (q (q (q (w 0x2244b480168113 0x156c00c816f1172 0x134c02286db0d8e 0x6602484a7003a) (w 0x644ea8879002d 0x1bb200cc0450092 0x7f436d81411112 0x142c61440898d8e)) (q (w 0x24e44081fd0282 0x25941ea8ae905f2 0x2f7c044825d0746 0xcac35786670092) (w 0x1b1c02286db003a 0x15413887170e5e 0xf2c4d140898032 0x22342ab80ec813b))) (q (q (w 0x8242c7850f029e 0xbf403283ec82cf 0x59c14289610432 0x68c4744167882a) (w 0x117c47385830303 0x5c376839902ce 0x29644b4815102ae 0x1054024809d0282)) (q (w 0x643978089003a 0x6636380450db6 0x117c473829b0301 0x1d9417483f0803b) (w 0x211414e85570356 0x82400e858f07ca 0x11625583ae803b 0x2262e785c90339)))) (q (q (q (w 0xd0a04ecb950b0d 0x2d8c38b8b710796 0xa641c586db0c16 0x162c399828512c2) (w 0x59e220809d0b0e 0xdb438b84550b15 0x1c5a0c0c269050a 0x8540328a890d32)) (q (w 0x12c417583430302 0x138c35786810c16 0x97c5c9418989fe 0x243c152860b0302) (w 0x72c0e18297036a 0x16242c5838d0066 0x62436d829904fa 0x6062d8873509c6))) (q (q (w 0x626142886b0961 0x161436d80150d32 0xe6438b83d507ae 0x16c40b386af0d02) (w 0xf5200ac1810e66 0x1abc340864b157a 0x1a437e89b7103a 0x59e37e8287042a)) (q (w 0x10040c0c2eb10f5 0x85403289791512 0x1b6c14381670e2e 0x59e00a86fd0b62) (w 0xd1204fc3bb013d 0x59c00a85b112c6 0x67623583bc82cf 0x6b618c899705f5))))) (q (q (q (q (w 0x5437e816712f1 0x59e4f88a4c802b 0x70e1dd84670939 0x1c5c220841b07ed) (w 0x736001801900f2 0x7320ebc4151215 0x59c1ea41cd88aa 0x54408b41678ed6)) (q (w 0x1bf444686ed1316 0x215439481f502d6 0x12426a83c3094e 0x1c2c38b801903c2) (w 0x641d384130e42 0xe9c1fb41178832 0x6438b807904e2 0xc400c4079822e))) (q (q (w 0x255c3c8416b80f2 0x2a0450984371842 0x1c2c03e81cd0796 0x12408b8019074e) (w 0x7240b5872f00f2 0x155200cc01900f2 0x1a5c3e4805100a6 0x27240ba80b700ea)) (q (w 0xa143cd407980ca 0x4ec03c8207045a 0x1e60ba80b71392 0x5f203ec5750031) (w 0x45e23280b788de 0x1a5c34d8855016d 0xa1415281ef03f2 0x14c251879b05be)))) (q (q (q (w 0x2de1018051009e 0xa9434782091555 0x1a6c3cd82df050e 0x144027897d022e) (w 0x2dc34380790d06 0x16b4231897c809f 0xacc35785530a26 0x1440298c63054a)) (q (w 0x1d82027c04f0d16 0x160278005001a 0x2d92028c2090149 0x98402b405396be) (w 0x135429684a70992 0x13ec10884f480af 0x296162891080f3 0xf1a05bc5750ce1))) (q (q (w 0x2ebc5af411784b2 0x21ba0b5c5a70b4a 0x4020bec011001a 0x40626b83210822) (w 0x19cc00680130661 0x318433d818d0202 0x4e0be866b0cea 0x2da0bec08d0319)) (q (w 0x5f412c8b2d0412 0xe7205bcc610cf6 0x278c0bd866d0276 0x19ac0098011001a) (w 0x2cec029400d816e 0x19ec009840d1342 0x634006868118c2 0x3450a8762801b))))))) (q (q (q (q (q (q (w 0x4c2006c00f0026 0x129c02d400f8b0a 0xeb4164401189ae 0x44c066401389f6) (w 0xb441c0804480a7 0x1b240c98c4c80b7 0x203a05bc017176e 0x13c3af40cd809e)) (q (w 0x4c602785ce8227 0x17020bdc04f0ba5 0x13c01d417d809e 0x13c2e8403b801a) (w 0x13c2e1418d801a 0x341f04193801a 0x13c2ed41cd809e 0x13c39f41e1801a))) (q (q (w 0x343ad41ef801a 0x95e00685ba8423 0x277a130c00d0b6d 0x27f2138c00d009e) (w 0x13c4e24277801a 0x13c4d5428d801a 0xa6e02783fa852f 0x192a169c04f06a5)) (q (w 0x1f0a180c00d009e 0x34418430f809e 0x13c4eb4331809e 0x343034353801a) (w 0x13c00686c486db 0xe1e02783da870b 0xd5e006804f06ad 0xc6a1c4c04f1849)))) (q (q (q (w 0xc4218dc00d009e 0x17a2188c00d009e 0xd021c5c04f001a 0x13c0314341809e) (w 0x13c0cc4063801a 0x13c006889c8333 0x3be02780ee875f 0xf7205ec04f0179)) (q (w 0xbba1dec04f001a 0x6c2177c04f001a 0xa220d8c00d009e 0x282144c00d009e) (w 0x222050c04f001a 0x13c0494089809e 0x3402781668127 0x13e0e680cc801b))) (q (q (w 0x620b3c2110199 0xa6c25d43c78ae6 0x1b4c48786f487b7 0xf8617e8a0687bb) (w 0x1fe0e6807f0421 0x3da1f2c12106a5 0x179c09843f180e6 0x1645eb85a887ef)) (q (w 0x73c47343fb8132 0x30e43a441cf8b1e 0x97c11743fd8afe 0xffe243885e845f) (w 0x1d44738583045d 0x48c090831a8803 0x2c8c10380aa8637 0xb32055c78d082a))))) (q (q (q (q (w 0x1d3400c42cd961a 0xb32201c5130a3a 0x1e9c0ad42cd9636 0x10c04c415b83c2) (w 0x4dc1504099808e 0x252438c83fb0e06 0x1afc02b872314ba 0x16143698287131a)) (q (w 0xa9c0f287270092 0x8c44b380170032 0x6242de41378e4e 0xe6404d86bf0282) (w 0x16143698137013a 0x169209bc7270092 0x20344958463059a 0x1c6434889830e06))) (q (q (w 0x640928723067e 0x12409b86e512ce 0x260c14f41258e4e 0x2741cc84410e1e) (w 0x12409b86e5024a 0x53427941258e4e 0x144c53e41378b4e 0x15e02b8048829b)) (q (w 0x242a0c4c3a7053d 0x4f62af8703027a 0x72409e8be70e45 0x16bc38c801904ca) (w 0x1a240c4870f0062 0x1a220c4c1890e1e 0xc438c41e58b5e 0x4f40f2801917ce)))) (q (q (q (w 0x4f60e4872304ca 0xe12092c55f0249 0x6428e88270a16 0x197c1e181250b5e) (w 0x1c3c0c4844d0e46 0xe9c3814125827a 0x24641f94125824a 0x259a09ec1470b36)) (q (w 0x129c09e812500a2 0x1c644b285710e4a 0x276400c812509aa 0x49402b812509aa) (w 0x1474574836c80a3 0x62c391865f00af 0x4964b287190032 0x129c0b28209014d))) (q (q (w 0x2f9c2b887230e4a 0x6438c81250e06 0xcac07540a787a2 0x1c92075c3d100a2) (w 0x9740b285710746 0x29c07587030032 0xf5417c8088814f 0x5041b18291051e)) (q (w 0x704369877703fa 0x1b9435f865f12ce 0x22600c8051014e 0x1b4c0a081fd0129) (w 0x1b9435f89670382 0x224220809580a2 0x2c62044c019014e 0x804287816f0356)))))) (q (q (q (q (q (w 0x29e10481c1094e 0x16a075c52303dd 0x254473857f0346 0x1241cc8051014e) (w 0xf7c43c409592ce 0x7417e89610b1e 0x70420c81c709be 0x2954372888109fa)) (q (w 0x70436980950e46 0x224387804912ce 0x6600c80510d7e 0x1e1c16c82a50805) (w 0x137c4bd401d83fa 0x1afc00e86e51306 0xf14391828500a2 0x642d783370f0a))) (q (q (w 0x7427e8884803b 0x7f400c85af050a 0x1c8a00ec0510d7e 0x144c29082a30646) (w 0x208c42c88c904ee 0x1b9414780cf0cbe 0x221414380170fa6 0x1afc0fe858909fa)) (q (w 0x162c04b80e900a2 0x22600c85af003a 0x22436982631299 0x742c5809701e6) (w 0x5a00ec0190b5e 0x9c1cc86d303ce 0x14400c85af003a 0x96449c40198092)))) (q (q (q (w 0x63c0e28190803b 0x21c2f881e080a3 0x11540d080448113 0x4b204ac45d11ce) (w 0x239c22a89610196 0x1fc30e409788ba 0x12bc5e4836f05f6 0x1a4035816680ff)) (q (w 0x32e07380ac814f 0x269c5af84c11641 0xb0447d40e78a72 0x4960f182c881e7) (w 0xf1a096c2f90891 0x34c05c413d8b5e 0xd345b740b980be 0x48c1a940d38a5a))) (q (q (w 0xd9c0f688fa828f 0x17411b416782e6 0x6262bd86f682e7 0x8dc098805d13e5) (w 0xb820c5c215153a 0x151c14482d901fe 0x5560fa815481ff 0x2154372418f8006)) (q (w 0x1b720c7c6e3031e 0x2da0acc1f502b2 0xc131804910f2 0x214413f40b78796) (w 0x56205bc0b70832 0x7f413186c90006 0x29a0acc2650d6a 0xbe417988670bb2))))) (q (q (q (q (w 0x564115865507aa 0x99435a82630d92 0x1540ea41598dc2 0x5562d7815480ab) (w 0x55411581090939 0x56432186df0786 0x15437085af0dda 0x63a02ac5af0dda)) (q (w 0x104c36f86e10786 0x56402a856b0836 0x1a242f286dc80ab 0xe6402a84190fd6) (w 0x62084c0550092 0x220427e816d0292 0x1ad42d780550832 0x2dc2b641498212))) (q (q (w 0x52405bc0550832 0x1bb45f386e28293 0x1b7c37385af0062 0x10640a481d71516) (w 0x42405b856300aa 0x15403a80b08063 0x36405583a48163 0x1b2202ac0550162)) (q (w 0x1e2018c0550062 0x14b42538649025e 0x103437140558006 0x138402a86e71592) (w 0x5d400186e50dbe 0x176413b40318062 0xc620b803080ab 0x2b1a03cc2770945)))) (q (q (q (w 0x58c56940ab860a 0x1b8c5638899060a 0x10340bb80030dca 0xc601886b5082e) (w 0xc4374800311b9 0x2c62bb86e88063 0xaea05bc51b03dd 0x83407640d98076)) (q (w 0x4260cf857c81db 0xe8445b88e50a99 0x197c146806e8293 0x287a0aac1cd0bc6) (w 0x55402f826d0af2 0xb640fb803b0c2a 0x85440e8a97153a 0x280c2524155850e))) (q (q (w 0x56632f82770226 0x1c0c00d841714ad 0x1c3c25282590786 0x56406789f101ba) (w 0x7f40fd82d50d7e 0xa1c10a80651376 0x1bd415386e50552 0x125c24c8a6e82b3)) (q (w 0x16b4289815905c2 0x55415282a904e2 0xa1c4b289bb08da 0x5561f784630dea) (w 0x20d437284170039 0x1c3c12b870300ba 0x12bc17c82f105ea 0x184c307817b01de)))))))) (q (q (q (q (q (q (w 0x76032865f0c2a 0x5f407782f1095d 0x17e42fd85f504ae 0x9b407d805f0176) (w 0xa1c32f801d143e 0x7dc2bc811f01aa 0xb6c16c89f90d7e 0x20741438215153a)) (q (w 0xe7c43b8450803b 0x3340be81cd0c6a 0x16b4231886106f2 0xf0c0dd85530a26) (w 0xfd202fc65f1082 0x247438c807b02aa 0x8540328259022e 0xa9c372811f050e))) (q (q (w 0x1c0c0f38269003a 0xaac152881d00be 0x9a415687290552 0xb54143821501aa) (w 0x544127405f803a 0x2cd42898059097a 0x1afc37285ad004a 0x1e65048078804b)) (q (w 0x965b780250e45 0x7f4012846300f1 0xd1402f82e11052 0x207414382150cbe) (w 0xa9c15482ab054a 0x9a400e82ad0e52 0x9ec0658250803b 0x8240f481ed057a)))) (q (q (q (w 0x17e040829a804b 0x1e6369801d0de9 0x12ec1fc851f0331 0x1e205dc307061a) (w 0x14f4078807704d6 0x1e600e86d280ef 0xfd2065c0e51085 0xeca06ac103020e)) (q (w 0x129c0b781ab05ca 0x2ea435f40e58406 0x2dbc392851302d2 0x1640268ab10582) (w 0x8241608ab10a6e 0x5fc02c404d885a 0x1b4c29b853916ae 0x4ec10d40fb803a))) (q (q (w 0x1ec415884a82ab 0xf412a8719049a 0x74369820301f6 0x5b602686f502b3) (w 0x8fc09d86ad1319 0x3ec2d68179054a 0x740fe86d30406 0x1afc0a8804d0dea)) (q (w 0xd22026c16d02d2 0x3ee0268b570b46 0x1c6423182030479 0x5b607d804d1032) (w 0x7437a82090479 0x1c64231816d0da6 0x5b607d804d1032 0x1afc0a881a50da5))))) (q (q (q (q (w 0x5b60b6825502d2 0x2cc4425415982b2 0x82412881190606 0x3ec0b681590dea) (w 0x13602688190132 0x6ac27a80730e91 0x1b4a039c52d0956 0x1cc37a801d00ea)) (q (w 0x4bc4898b0680e7 0xe6204cc0130236 0x1ca400c81650b62 0x4d4163803881f7) (w 0x14b4255876f1696 0x1340b886e48073 0xcec1f6411b81f6 0xe0409784cb00e6))) (q (q (w 0x248c164832515ae 0x3ec29684ab0756 0xb2c08683f082b3 0x1341d487490b02) (w 0x69c3c88053078a 0x22cc08d815909f6 0x14b401c83c9054a 0x12ac04c84ab01f6)) (q (w 0xfb201cc0fb0a5a 0xf1419d80730afe 0x2d7c0ac8325177a 0x69c56984cb1226) (w 0x2dbc5298013025e 0x12ac07d852d0072 0x160403b80f68073 0x15741d4850d0e92)))) (q (q (q (w 0x14e09a81a10956 0x238c31c802b0d7d 0xd94017838118b2 0x4a42d3805309e6) (w 0x9443728115021e 0xe439180590232 0x4c0978135034e 0x4ac47d86f50956)) (q (w 0x104245402b91f6 0x16044b5807880a7 0x14c2d3855d0e92 0x1bd401583ad09e6) (w 0x4c09a812911f6 0x9c03c402b8956 0xed4586849080a7 0x1cc2ce805280e7))) (q (q (w 0xae01580390dea 0x24441f181151595 0x6342be402b8056 0x1c6407c896f062a) (w 0x144c1ac82850976 0x83447d89110082 0x12ac271801d0dea 0x14e01c87230b22)) (q (w 0x88c08880f718b1 0x9240858251043e 0xc440a886e50272 0xea42898359097a) (w 0x197c3d089530b5a 0x81c02087190056 0x1bd401c87230956 0x1de02986d30f5e)))))) (q (q (q (q (w 0x1e84188817f0dc9 0x2cd42d68b070a26 0x10438c802b0cbe 0xe439184ab040e) (w 0x14c36987af0dea 0x2c341ba402b80ee 0x259c47d891107c6 0xae01580390e52)) (q (w 0x1b4c00e88730de9 0x26d2029c4ab12a6 0xb0437288250512 0x1bd42ef85dd019a) (w 0x197c54b801d153a 0xa9401c872309c6 0x1d8c07d85910056 0x1d4c0da407780a6))) (q (q (w 0x25aa03cc1ab0b8a 0x13f42c084b10276 0x161416482e9148e 0x1d242c0896a8133) (w 0xb644dd814681ef 0x319c142836b05b6 0x26409480f70b1e 0x1e842cf80790dea)) (q (w 0x197c03b86d30b0a 0xa9401c87230956 0xea43b180fb0056 0x117c04b402b80a6) (w 0x91431b81388073 0x145425e894b02a2 0x3742a484a480a7 0x273c10a82e109ca)))) (q (q (w 0x33431782910246 0x14440e681ef06d6 0xcb44128a6d032a 0x1340b186e50272) (w 0x4ec35f80530e46 0x27c3058a1b0bb2 0xf4432f821b09fe 0x156c2ab802b0e4a)) (w 0x1de00e86f50ec6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089179),(2,23576857594774246886965257),(5,1153061707239088311),(6,414377898519396356),(7,140752119570559),(8,1058472919515340958),(9,8781708649257959637162),(10,17047683198),(11,16711630906),(12,16711893082),(14,119852807708725),(18,72241988673577921600217263),(19,140753260683445),(20,1053934679030054965),(21,129207247741018),(22,1071985919098577069),(24,1148537216286769206),(25,13691617436),(26,631420452397408128887391043763),(28,121510330589362),(29,222656339492894),(30,118209782390950),(31,1148520721666203814),(32,124259244089522),(34,1062978719307104426),(36,2040042),(37,1148547111421706427),(38,1148544913203716186),(39,23576857594774246886965252),(40,8560118007651766681736),(41,307644838346017187738988455834452570521669),(42,2988611256011978932228),(43,4685936917166730944516),(44,13825851550),(45,8707921670214006562986),(47,255041944849050336550812049412),(48,51682885197843),(49,252566063848074814472834924548),(54,1243022086335799314),(55,1243039678521843730),(57,1144045712428490970),(59,77077765739025379130818613),(62,17047691323),(63,17946667264044565027887496487239868420),(66,1252030385236402194),(67,1252047977422446613),(68,3173191286739758669845),(71,140203236450487),(72,103916332425365),(73,2804229387516832350212),(74,129758144471253),(77,1121517817478733993),(78,140753260740795),(79,876623),(80,33551713348435372535021572),(81,122609909481623),(82,1148547110213738655),(83,25692477869176789231902724),(85,13355409495),(86,119857237680279),(88,128655075008566),(90,128106460676233),(91,1765472084005863454),(92,1270046982769172501),(93,3800452665382795665412),(94,495420700639854596),(96,12027664488512367419461),(98,1053959973971681366),(99,1040435979809530006),(101,842272647127736475),(102,1747438439814627332),(104,8523413693780588945577),(105,9408897950512796328119),(106,5838987295),(107,6308732957),(108,38084041293694983679098910),(113,9187446938639141363892),(114,71032915266498804355358901),(115,77380661416341573411201237),(117,1765480880367058974),(118,1058470169796722852),(119,213312570884100),(121,1148548762635296951),(122,995395035397914781),(123,77682228725393887384215716),(127,1765472084140286012),(128,127008023060649),(132,544506620284173751082746941143602948423706),(137,1769956437951479812),(139,14429905065),(142,6912663599),(146,628945479714227898103511826602),(149,17047437498),(150,6107603021),(152,1783467236833591300),(153,124806919282838),(155,633902377916828291163829821654),(158,17249017947),(162,60479515263009),(164,7248470095),(166,140200484135007),(170,128657491533914),(173,2877935295170020171806),(174,1324114368627277863),(175,76775607935975732257636522),(179,8671005645374336860327),(181,77380661366800328511209687),(185,34088551620627),(190,1805985234970443780),(191,104465887043743),(192,1941701),(193,117110471647353),(194,127558852665513),(196,126456320278619),(197,207996898478183075495125680132),(198,220457316237342),(201,224855362748446),(205,9408686257138100986029),(206,6107602975),(214,252565158334463871949644275778),(216,38386272807153680855040004),(217,128656283115592),(219,7382630445),(220,4161118245),(222,968378385771675814),(223,8523481119),(224,16711639221),(225,6174761039),(230,213860246470686),(231,8707822572877443842212),(232,7248265261),(233,507949),(240,217708537167902),(241,139651869827254),(247,215509513912350),(248,6912786479),(250,136903896236219),(252,118210252169397),(255,14362820694),(264,213859440934916),(267,1148521271623344298),(269,128657490919460),(274,6308888605),(279,846776247359185044),(288,128656282968136),(289,116560715538516),(299,218257487446020),(304,216058464190468),(307,1148547113099542726),(309,129205234262170),(313,954862088324022309),(314,140200014897302),(315,2988579729715075710980),(316,1148549312391405783),(318,140753193312413),(320,1121523315238314167),(324,215511728971806),(325,1071986469458690215),(330,136903896244407),(331,1769965786551910404),(337,1153061708313059515),(348,69825297047599),(351,113262516986039),(353,5172586445540940346929889848639638),(359,8781708643209840279722),(360,129758144315579),(361,1765463285496799278),(370,8671010170416655884454),(371,3763473600595984793604),(372,1062978718837366954),(374,846779546430947482),(375,14499627254886598590468),(381,11953868503918762827842),(383,7248601167),(384,3136257270044453732370),(391,22971841336692315527544836),(395,12027664488512367419458),(396,12027736546106405347394),(397,4058765624262082699268),(399,103366375415965),(403,954873079548182612),(408,32643875163974297610076188),(412,8781690634857973473449),(414,117659824545844),(415,1153061708111732919),(416,31133308234814762579714052),(417,17047568602),(418,1917114),(419,102266795941942),(421,69822882502625414641688712),(423,8560262140983932141704),(425,2878034376010418585604),(427,33248338073791506862538756),(428,140203773485214),(429,8781708643209840279710),(430,71032620118606270661353630),(439,6308864069),(440,1062970465654128672),(443,7382605893),(446,1712331),(449,9445881512302566924471),(451,31132644057437671641989124),(452,216059739545604),(453,267423461452478865697897938948),(455,8707854109071696756923),(459,128657222787158),(460,140753260683451),(461,1486240109874995269),(462,117110270763172),(464,7449796687),(471,38085258972482823352860702),(472,1148544912935313583),(475,14352026299393808851010),(478,23576341126473680117112836),(479,999917328669417622),(482,1148547663124029642),(483,17047691355),(489,1148546563276267675),(493,33249260460519944834138116),(494,8043636193531093532724),(496,990910129817362633),(497,129205368479898),(498,2878034376010619912196),(507,1247538881176502276),(510,9482693936205509861586),(511,1148536116775346377),(512,1157546614564757673),(542,8744752085973725454484),(571,56630956449871),(573,69826371051551),(583,15503868085),(602,884741),(609,127007486206135),(630,1315110468310106152),(660,69825901346863),(669,579387977797812130688010534940),(672,8560248627436069617833),(706,17181794485),(729,1071986469458690235),(732,3557007380),(738,129757137559733),(740,3252489),(746,1819523525804507194),(747,900818887225425972),(748,434221),(750,1751969531393949754),(751,1769983929903431738),(755,3252501),(757,3350805),(758,3186967),(763,3219739),(773,876612),(775,3186987),(776,3219755),(780,26307002377),(783,3219781),(785,3187015),(787,3252551),(790,3187019),(791,3219787),(792,3318091),(796,56628808704041),(800,32989308706857),(804,74962182506741867878875302),(808,69826371108944),(828,69826371108919),(846,1022421581300121750),(848,981897980142665818),(856,837761893560393765),(900,3691372576),(906,7382859823),(918,1053968765165486142),(928,102266662019124),(932,15906726044),(934,140204444598462),(936,1351788),(945,14295916630),(947,130307900022971),(949,50583239565331),(951,129208120131762),(955,6174711881),(956,1148548761293119647),(959,1613860),(968,130857655943355),(972,5704851492),(976,6912925775),(977,434181),(978,1474565),(980,5),(981,60480052387913),(986,118211795796151),(987,696325),(992,8117540287063797637321),(1001,1148521271623344282),(1004,8523669574),(1005,8523472958),(1007,71939794188723605458084010),(1008,6308831264),(1009,61029204082720),(1014,11207688247),(1016,50583642497056),(1018,1071983720075411495),(1021,128654941085748),(1030,56631157776457),(1033,8781690634857973596329),(1034,6107603012),(1036,1148544913539522743),(1041,3691380767),(1042,5838921759),(1043,7382859849),(1046,7248388169),(1049,7248453709),(1050,3959873558),(1055,124258908299445),(1056,7248355376),(1057,102816485245076),(1058,103915929796773),(1061,130857387475127),(1062,15839494205),(1065,16040648807),(1066,50033618231376),(1068,7382859817),(1069,7416419876731041923236),(1070,128654940790836),(1072,6308986953),(1073,113812272791734),(1075,3557105684),(1076,9999974485),(1079,2751774728),(1081,15168323771),(1082,129208120131771),(1084,15772303547),(1085,1941572),(1088,7248191529),(1089,972894631593680932),(1094,15772303543),(1099,5704851526),(1103,7315496992),(1104,9408879927317589729454),(1105,15503868091),(1109,999917878962200774),(1110,56630687899716),(1113,1153061708111864030),(1115,7248535631),(1118,1071986469458690227),(1121,9408681751339450286230),(1122,1148520721598955670),(1124,7248412713),(1129,140203706269759),(1132,981894675970039877),(1135,3959873574),(1139,14832804012),(1143,15906717853),(1144,127006345191574),(1145,8523251547150365376681),(1146,1071985919098437741),(1147,139653681676340),(1149,130857655845051),(1150,8523538454),(1155,128657088274516),(1159,104466155479210),(1160,129205368488123),(1165,104466222637223),(1166,7416419872882147115156),(1167,129207314849979),(1168,128657088421972),(1170,8670825501939333480623),(1178,140753260478620),(1179,128657088569428),(1182,1071985919434211494),(1186,1058466871329071253),(1192,65289853509026811628535944),(1198,140753260740789),(1200,13691756731),(1207,6912704559),(1208,696397),(1209,9408839380075791401135),(1219,8560248631284561658052),(1220,7248355369),(1226,7382630441),(1229,51683154042953),(1232,122060220833975),(1233,972894631593680937),(1236,6107603017),(1239,1153042465181704379),(1242,901197),(1244,50582702866500),(1247,116561655005265),(1248,6174728223),(1251,61026049794084),(1253,1040449725517078678),(1255,1486237360290619461),(1261,51682885148691),(1267,6308864032),(1270,6308831261),(1271,50583239565341),(1272,5704687645),(1284,6308470805),(1287,342297763620593673),(1293,7181082665),(1297,126458804109511),(1302,1148544913002586302),(1306,128657222492246),(1308,14965989446),(1312,13691756725),(1315,1071985919098437788),(1324,2751774756),(1327,14765490244),(1329,8523276326),(1330,1062978720179380399),(1334,7248207919),(1335,60479314198591),(1338,5704761373),(1341,4161142813),(1343,14647174204573161676866),(1351,1144045709810909342),(1354,4161241117),(1355,4161183773),(1357,7315374125),(1362,7382573097),(1364,59928820023328),(1366,4026916903),(1368,1148548761762881719),(1369,12819243180),(1371,6107619350),(1375,6107602964),(1376,3020234790),(1379,6107619398),(1380,56630956449865),(1382,118211795779765),(1385,1148547113099509926),(1391,51682885541955),(1392,124258908332213),(1393,9408879925118163730598),(1396,6308929565),(1400,990909029500354708),(1405,117660227166294),(1412,129207381754029),(1415,129757136535600),(1416,120953729032254),(1417,128657222639702),(1432,140203773452446),(1444,8523364145387923792055),(1445,130857387573446),(1449,128654940938292),(1451,140201558532279),(1455,140202699579566),(1460,120960709206197),(1461,9408897951063156121801),(1463,1148547113099706558),(1464,8117526774614707372085),(1472,129757137699003),(1476,846776247694729380),(1477,140201558532283),(1478,139654621659356),(1480,1053934678895403045),(1500,846776247694729364),(1501,128655343255610),(1508,7248601135),(1512,60479515377712),(1514,100617461989524),(1516,824258248953856148),(1524,128658296529007),(1531,990909030104334517),(1534,950363987262218406),(1539,1153061708111864023),(1543,1071986469458526366),(1555,140203236311215),(1576,116560715833428),(1580,129207381754012),(1586,761933),(1587,129757137698997),(1591,1188994286990426152),(1592,34088820318256),(1593,98530627521421809893826589),(1594,128656283263048),(1615,77077655112609079869554862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2107574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xda425283b9071d 0xcc4571812301ba 0x4e4412826f042a 0x1c8c02681630dca) (w 0x4ec17586bf00a6 0x27c3058a1b0bb2 0x25841b5821b09fe 0xe403b858f050a)) (q (w 0x1c941e8801d0dea 0x1d8c2ad85570056 0x1de03a884280a7 0x1b4c10d813b068a) (w 0x1ca2029c02b00a6 0xac39280530ae2 0x2ac40d48b5e8057 0x6ac1744053842e))) (q (q (w 0xcd414b861880f3 0x1e640a0814307aa 0xb9204bc2f70786 0x1c3a04cc4a70fda) (w 0x3ee22088e7001a 0x163c3ef81a311cd 0x4361b782fa8217 0x43e09080d505b5)) (q (w 0x73455681d90979 0xb6454d8a75019a 0xfd40a684bc822b 0x92c124807b02a2) (w 0x1e840878115054a 0x13439189710cbe 0x48c0ec804e821f 0xb6454d83910242)))) (q (q (q (w 0xa945ab84bd05b6 0x1c6401e81f902a2 0x13412a8723021e 0x92a087c9710cbe) (w 0xb0418f87d3015a 0x8ea056c20504aa 0x17b40e6808703ba 0x1b406d8a94810f)) (q (w 0x21e04385e302e6 0x2342038b4911e1 0x46625585b2822b 0x1c0c1e288ad0e45) (w 0x4ac1a282fd06fe 0xbac43d85c518ce 0x46e03a802b07d6 0x46e08d8b690e31))) (q (q (w 0x12cc09d82070459 0x290456682eb0273 0x4e20a1c11b08ba 0x4e608d845d1482) (w 0x28425689c7075d 0x2184552898908da 0xfa420b870305ea 0x8bc35f813905d6)) (q (w 0x1174520802b0cbe 0x27042c888e7035e 0x50c38c811b0882 0x1d44421402b89c6) (w 0x1c941a284ff0273 0x1d24022402b8056 0xac09583430346 0x46c473845d08be))))) (q (q (q (q (w 0xf5c387402b80ea 0xa5c14440458056 0xd4c2aa85530a16 0x113c226849508e2) (w 0x14cc523411b87ea 0xb045ab812f068a 0x155c1e781f9007a 0x1e8408d412b8056)) (q (w 0x4cc03d808d0e32 0x954038812b107e 0x114015870f0cbe 0x46e026872300ca) (w 0x29b409f882304ed 0x316410d81fd1192 0x8842c7807109fa 0x11422784410cbe))) (q (q (w 0x1c3c08d86e500ca 0x552095c6bf0056 0x1bd2099c22718b2 0x4fe14282990c82) (w 0x4ac09f80710265 0x19402284410d7e 0x216a095c11b0dca 0x4ac0a882d903e6)) (q (w 0x87404888df054e 0x163c37a82850442 0x110417b87030b8a 0x46c37283d9008a) (w 0x246015870f00ca 0xa64520850d0689 0x46c4a283448237 0x24403280450882)))) (q (q (q (w 0x8145c4812a808b 0x46c258813b008a 0x3a022c09109fa 0x114007c7290b62) (w 0x6400740458032 0x81c0228bb8801f 0x97c48e88d88123 0x24414282db023e)) (q (w 0x1b94022823700f6 0x7ba048c02b0e1e 0x6a42ef86a10722 0x1bd42c884e3014a) (w 0xa64421813b0436 0xabc15883dd0dea 0x11410782a5054e 0x110452f412b801e))) (q (q (w 0x1b94095809107aa 0xfda099c02b0e1e 0xa1416c806d03f6 0x113422781730266) (w 0x4ac04883d507b2 0x1c3c107865f0dca 0x43c25840918056 0xa145ec813b021f)) (q (w 0x11410182530452 0x3c048802b0e1e 0x4ec142810e8123 0x11412a8bd50452) (w 0x3c101802b0e1e 0x132c05a80a88057 0x129c2968ad30c92 0x1ec16f8723023e)))))) (q (q (q (q (q (w 0x20d4153863902a2 0x11437a834511be 0xac37281fd0032 0x2a600780910d7e) (w 0x12c4253852d11e9 0x1c8c00781290436 0x210c09d817902ae 0x1afc0fe80450152)) (q (w 0x3e01586e50122 0x2a5c07c82af03dd 0xf0438180cd0022 0x1b4c32f83bb0786) (w 0x28e45b7402b801e 0x13241628719060a 0x1bd426b801116d6 0x14b400786d3003a))) (q (q (w 0x31940664011894e 0xdea022c49d044a 0x3340778c6505ea 0x118c5b782a5152e) (w 0xac0088703008a 0x177439285d90cbe 0x3c369801d0bbe 0x4602686e50b22)) (q (w 0x219c10980db01dd 0x12ba048c1411102 0xf1402284fd0736 0x1b94015801106aa) (w 0x177c39285d9009a 0x24435f85d50c62 0x1b4c2c8801d0bba 0x1b92008c65f001e)))) (q (q (q (w 0x4140838ab1046e 0x1b4c00e86f508c6 0x3742dc402b801e 0xac4f3849f019a) (w 0x7bc07c812106b2 0x1c942ec8bc905fe 0x164400e85dd0bbe 0x1c8c32f800f0da6)) (q (w 0xb4c25040a98022 0x3fc06e854b0976 0x48c10a896f05c2 0x2a40778291152e) (w 0x17742ef80110e46 0x3c369801d0cbe 0x26d406640118b22 0x41c0158a970a26))) (q (q (w 0x3c36985d90cbe 0x2d628d87148153 0x57437288d30469 0x139428985151562) (w 0x18bc30681970736 0x1bd40f7803b0c22 0x286c30585d9003a 0x13fc45b8463016a)) (q (w 0x36e00786d30022 0x18b40cb839b09c9 0xac05485130c1e 0x182c2ec801d01b6) (w 0x1b4c00884ff016a 0x273c272402b801e 0x2a6307862d032e 0x1b4c1488a090429))))) (q (q (q (q (w 0xdbc30540db801e 0x152441186e481bb 0x48439184a3009a 0x27c05481cd0a2a) (w 0xac06d80dd019a 0x4430584ff016a 0x1b4c00e865f0bb2 0x165c5044011801e)) (q (w 0xae1488a97042a 0x1b4c2ec865f01f5 0x143c3b3858b001e 0x3c369801d0dea) (w 0x6400885b10686 0x342208b8c809b 0x2a41cc870e8153 0x197c2ec85b1009a))) (q (q (w 0x441a1801d0dea 0x3e00c800f0da6 0x13a00cc0170df5 0xd4c1708709051e) (w 0x1362d78382803b 0x2600380090431 0x2a609082b705b5 0xfc05ac3c7001d)) (q (w 0xfe12d81f502d2 0x13206dc1f50169 0x21e2026c5af013a 0x36a06ec1c101c6) (w 0xfe04d803f009a 0x4a04dc0dd0091 0x91c18e840500e6 0x3b448882bf042e)))) (q (q (q (w 0x53c43c85570356 0x150a009c50f0ece 0xafc02d8025009a 0x21e403c81ab0232) (w 0x70401f81f50026 0x12404d840f0502 0x4c1e7888c8027 0x16bc005401383ea)) (q (w 0x4e00980488017 0x53a012c4ab01d9 0x9601288451612 0x39c29b80a311e1) (w 0x16bc3a6800b009a 0x2e05a82c10026 0x2c00982090071 0x2a3a005c013052a))) (q (q (w 0x247c05a401386b2 0xfc2d78398807f 0x16c09e8586807f 0xfc0fa81ab001e) (w 0x16bc0098124809b 0x9ac07480bf013a 0x1343b387491222 0x7d400584ab0356)) (q (w 0x5a005c049007e 0xc008800b0af6 0xc2bd80108027 0x5c009807c807f) (w 0x48c1f2400b8016 0x4600180108027 0xf6a00ac00b0029 0x5ac09b4017823a))))))) (q (q (q (q (q (q (w 0x2d7c2d089248093 0x16e00584dc809b 0x1cc2039c00b09c1 0x2c2d8407d8016) (w 0x662ba80188017 0x23ca03ec57100f9 0x82c1a580511566 0x14600d84d702d2)) (q (w 0xf8201cc20d0071 0x129c172409b88ba 0x2d617181ac8147 0x34a003c007014d) (w 0xc05640a79032 0x17e041805e8007 0xbba01ac55b0069 0x7c05e4083896a))) (q (q (w 0x2b61e5800e803f 0x3a05ec3cd001d 0x11f400740bf86c2 0x36e240800e81a7) (w 0x3a06ec459001d 0x30c00740e388aa 0x3e22d800e8187 0xf3a073c41f06c9)) (q (w 0x107c06440ed883e 0x3ee20f84608193 0x7e200fc021003d 0x154a010c03d03d6) (w 0x4201ec54f06e6 0x266c00940ff90ba 0x12082c3c30946 0x12942358467088e)))) (q (q (q (w 0xcbc1bb8a0f0fc2 0x7dc0db89950666 0xd4a083c3c30aa6 0x43e252889f088e) (w 0x43c009837718dd 0x41423581e10b92 0x154c0fb81070616 0x4e1e189950a9a)) (q (w 0x2102025c0790095 0x41e0e6807981de 0x43e18b82610c49 0x258445582790215) (w 0x70a085c09b0812 0x1b4408586cf0886 0xbfc18a8b8b09fa 0x3fc36a80110722))) (q (q (w 0x3bc5e4410b860a 0x18ac31180670326 0xbcc0ce8317021e 0x19e55f844307aa) (w 0x1b3c087c76310f1 0x1b543298067024b 0x1b2c366810b01fe 0x1b22085c0110af6)) (q (w 0x16b455882a5046e 0x4ae008857b0d96 0x17dc31780b90211 0x6742318289031a) (w 0x4ac1ea82f305f2 0x43c3678abf0886 0x12ec0f885130a3e 0x1b542c88ab70216))))) (q (q (q (q (w 0x15ec36580ff09c6 0x674044412b8022 0x4408786cf157e 0x3fc36a85210a3e) (w 0x276c13082888113 0x2b1c1898abf033a 0x142c2a280448267 0x73430f810d095e)) (q (w 0x116290851f0512 0x11407e81030fc5 0x22456383130266 0x15ec36586d50ca6) (w 0x5cc12b40898022 0x8cc55f83d505e6 0x42c36486cf097e 0x108455881e1021e))) (q (q (w 0x224231846b08ca 0x1b54329851f0a42 0x442bd86cb01fe 0xd0446286c88113) (w 0x12ec0a8810b08ca 0x1b2c36a8653097a 0x222081c0110af6 0x4ac03d81030a26)) (q (w 0x26a456481248113 0x442bd86cb0112 0x41a044c0ff0daa 0x1f8408282250242) (w 0x29ec03c40ff8786 0x1b42f5862a80f3 0x13f41c5406d8632 0x1244f68ac71336)))) (q (q (q (w 0x301c45986d1067a 0x14b425386530022 0x77c58840498112 0xc241c58357075e) (w 0x444cd8591158e 0x218422083c3044a 0x22f2081c7e10242 0x1d8c020840d07fa)) (q (w 0x110c36781030da2 0x12dc329801110c2 0x22429684a709c6 0x7dc1d740498092) (w 0x102082c841104e 0x224253852d117a 0x1044d486ce8083 0x119c19e810509fa))) (q (q (w 0x1644271804908d6 0x10604484b70022 0x48c18d8113016d 0x2172024c5030a02) (w 0x1b42020c0110082 0x14b45b584c90156 0x1043668011094e 0x2ae008885d0112)) (q (w 0x22c11c8b310fe9 0x12a4202808b80f6 0xc8404786c90822 0x1043668463067a) (w 0x309c5af40b78112 0x1044254808b080a 0x1b34190808f0d92 0x39a045c0890082)))))) (q (q (q (q (q (w 0x13d427d850d075a 0x35c0704105825e 0x1740308123088e 0xc6431282610226) (w 0x2b1c55b83bb0782 0x3bc1d083b680bb 0x17411288c9132a 0x13f4145405d958e)) (q (w 0x2b0402e8adf095e 0x129c2968ad302a2 0x2b1c18285770dae 0x1acc05b808b0da2) (w 0x10436680ab09ae 0x22425b86530022 0x22626183c48083 0x2245ab812f17f9))) (q (q (w 0x14b427a82030aba 0x22602084fd094e 0x1040b78bfd091d 0x2ae16083448117) (w 0x319a044c0890116 0x6841af803301ea 0x155c17484f30252 0x80c2d68b57111a)) (q (w 0x167c0bf408b96be 0x22e19f808b06b2 0xd1205bc3c91119 0x2d7c27e808b1562) (w 0x161c220877681af 0xefc2cf89210366 0x13f40fc808d1342 0x13f404580d70a7e)))) (q (q (q (w 0x226044804116be 0x10c0238535181d 0x10401080888087 0x1ec055824a8043) (w 0x80c12a8011156e 0x8601080411626 0x932023c5770e55 0x1ec5ea8089824e)) (q (w 0x80c1eb83f500ca 0x48402740ab84aa 0x105c3e0404f8246 0x36c069805881af) (w 0x36e09482ec81a7 0x3240a580dd0065 0x288c4d040e181d2 0x84407740e98f6a))) (q (q (w 0x30e061826a81eb 0xca083c3050bad 0x3aa05fc4f3017e 0x2dc447b40eb8a4a) (w 0x46c0c189af013a 0x2c2c58587050a 0x2b607180ad0b22 0x2b2071c36f0169)) (q (w 0x3c42c740ad8ae6 0x144401988e707ce 0x42e40a801081e3 0x7ba086ca970315) (w 0xe45dd411b88d6 0xa14143858f024b 0x1ba095c4fd042a 0x54c361406f82e6))))) (q (q (q (q (w 0x104149840111be 0xa142c4806f0256 0x13f437482af05b2 0x185c09885e703ee) (w 0x1424285866302fa 0x492037c10b1242 0x84085892118e2 0x12cc0638b908217)) (q (w 0x1c7423283f500f6 0x77c25e872b011e 0x2132092c2a503b6 0x8409282d90216) (w 0x2c3a010c1f709fa 0x84374806f055e 0x1eaa010c1f709fa 0xbf4578406f8a3e))) (q (q (w 0x496005858a8217 0x2e2c5af88a1193d 0x2b82095c3ff0336 0x2c01341378956) (w 0x10e021808a827b 0x52045c0750215 0x1d4403b410b8ae6 0x1de1a2858f09fa)) (q (w 0x3da09fc1810b1d 0x9c09f8bf70ea2 0x9e03b858f09fa 0x1de01380390689) (w 0x9c473850f0129 0x4f41a2402780ee 0x40a03bc0270532 0x195c36e86ef0176)))) (q (q (q (w 0xfc04ac01108ca 0x1dc14c834509c6 0x9c520845d0116 0x1dc5b4801115f6) (w 0x9c14c8a4108ba 0x22e55b8010807f 0x22c3b1877f07d5 0x95409d808900f6)) (q (w 0x1dc01f8203073a 0x9c520845d00ea 0x35c1fe8b80804f 0x85447b403f8732) (w 0x14612c805080eb 0x1f203bc00b0731 0x1de00a8077015a 0x5403b80190306))) (q (q (w 0xe2c07e80488033 0x266c3f081030612 0x111c3f840498022 0x203402440778246) (w 0x4403b8ab7158e 0xc4c07a807e8093 0x1424416407d88ee 0x119443c871c8113)) (q (w 0x22e00c80110aee 0x20940408045002d 0x2b444686de815b 0x1c1c43a87050626) (w 0xf445638ab70092 0xa2400940bb8022 0x48408988750e36 0x266c43087e1088e)))))))) (q (q (q (q (q (q (q (w 0x176405d87010e3a 0x1e9400885770082 0x2ee04580270032 0x48c1488aa914dd) (w 0x3bc28480a1152e 0x2bc0c383508143 0x6c08f83b9039e 0x4ec3f8849d0346)) (q (w 0x84284853a815f 0xd3c1758391095e 0x1b0c26b801b0a82 0x4441284171346) (w 0x1b0c20b89a28043 0x8437482c1018e 0x1ec43a85d900ee 0xc1402080bb156e))) (q (q (w 0x15dc013808b07e6 0x1572010c0190022 0x2c410482c10d3a 0xf443958313015a) (w 0x2adc03d83f30656 0x442bb80bb0116 0x6401080270f4a 0x160c05786c0818f)) (q (w 0x268c441844111ce 0x1ec20b83fd007e 0xe641f98305156e 0x424220803e815f) (w 0x5f4316821100c2 0xc403f850901de 0xf4403b85d9015a 0xcac13480410b22)))) (q (q (q (w 0x11dc3d28577156e 0x6400883f30626 0x10405d80af004e 0x8401380110116) (w 0x1f8a010c0c70032 0xc4c02280d50242 0x2234010403187e6 0xf040274021818e)) (q (w 0x11624f849d0386 0x1142208417007d 0xdc201fc65d023a 0x223437140af89fa) (w 0x28d443a871b007e 0x4404580210bb2 0x2ec00c80270082 0x1294223801c8043))) (q (q (w 0x3fc02786e908d6 0x4c03785210a2a 0x176404483c3008e 0x21e407482410f52) (w 0x8400c80410022 0x4aa01fc8a3004e 0x258420480f1041a 0xfbc01f810f0136)) (q (w 0x46a010c0190042 0x129425184470226 0x27c071403f809e 0x12412040478c16) (w 0x443b187a908ca 0x1322045c0210032 0x2b4c296816300e6 0xd0446186de80e7))))) (q (q (q (q (w 0x1c1401884bd02a2 0x2b1c23283d10092 0x4455b87a900f6 0x1d8c563830500e6) (w 0x642ad85570022 0xb0a024c0210116 0x6141a7407382de 0x26e2045c01b09ae)) (q (w 0x17404982e3088a 0xb9c23280770bb2 0x20404586c3158e 0xf4420b80470dd2) (w 0x2adc3d484650656 0x10425b8ac7060a 0x1ec1d880730022 0x445638305156e))) (q (q (w 0x17618980ac808f 0x22e23285770e56 0xa0c14e83d30191 0xb04128812f1236) (w 0x22c058409f8022 0x155c1e88047013e 0x2b1c024832b0ab6 0x4455b87a900f6)) (q (w 0xf2401387630032 0x2d425740478042 0x11945638423088a 0xd5413583910166) (w 0x1e4414e8b8b09fa 0x14b452388fb0232 0x6ac00883d1096e 0x12bc1b783308117)))) (q (q (q (w 0x25444b0409f8292 0x13f4168858f06fa 0x105c01c801b013e 0xe40b380248037) (w 0xc14412801a804b 0x6e03b84650bb2 0x163c027828512dd 0x26d403f84fd015e)) (q (w 0x1b9c23b80310626 0x17642328ab70036 0x44195803907a2 0x22c01287a90082) (w 0x155c024832b0ec6 0x9c01080470032 0x843b18011158e 0x16c4c3401b8032))) (q (q (w 0xb44128837d02c2 0x1d9c088832905fa 0xf8c1ac853312c2 0x6ac16080f3042e) (w 0x643b1808b0036 0x841e4855b0aae 0x6e02380490656 0x8608e805f156d)) (q (w 0xc1403d827500e5 0x12a40088ac7156e 0x6c1a240258416 0x11e08086c28073) (w 0x13ec01783ab01cd 0x4409a8b4b148e 0x1263b784a70a5a 0xc1444188130d61)))))) (q (q (q (q (q (w 0x1bcc04a8ac7082e 0x14b427180110af6 0x218c073405b894e 0x4145238b6f005e) (w 0xc141338ad3025e 0x14b40088763158e 0x64020805b094e 0xbe01c80270036)) (q (w 0x6401783c90091 0x94379402f8072 0xbc04780110af6 0x172012c0190036) (w 0x11945638ab70656 0x1bcc36e80950dee 0x138c2bd801107a2 0x10400887a30072))) (q (q (w 0x6c01380250032 0x224037803e805f 0x214c27d40498786 0x12ac2ae8135006a) (w 0x26c07384090792 0x1bba01ac3ff0022 0x1bdc08e80350092 0x1764008857b0dba)) (q (w 0x10401780390f52 0x6c01380250032 0x1dc564807c805f 0x1bcc2328ac7156e) (w 0x4c2908048806b 0x5f422081088027 0x142431682850b1e 0x1fc077821509fa)))) (q (q (q (w 0x11dc000806113b6 0x119455b80771592 0x2dc1e886f3006a 0x1ea42c886f70bb2) (w 0x94017834509c6 0x6400880410036 0x64008857b004e 0x663a480be8003)) (q (w 0x6e07781d10225 0x23ec0f181ab059d 0x3bc2a7402595c2 0x392013c1cd06a6) (w 0x6ac0af402f8532 0x81414c802f004a 0xa436b4025894e 0x9cc52c40298ae2))) (q (q (w 0x2440ad402f8d76 0xf41874035839a 0xad40fb896f14f6 0x44c07788328073) (w 0xfca01ec1ef039a 0x24f2024c393072a 0x112c4f7405b8642 0x54000893680bb)) (q (w 0x18614c812480bf 0x27c444b846f0715 0xcc2037cc7512e2 0x15c40a486e9104a) (w 0xe5c4b889f10bb2 0x1ba039c0150ff6 0xa402880c5096a 0x14600a88f700e6))))) (q (q (q (q (w 0x1be02f84fd00c2 0xae4040814100c5 0x11bc004821314c6 0x17b4034808480c7) (w 0x27c403180ef00ea 0x14458980a911fa 0x5447b8009096e 0x1bc2e2858d050a)) (q (w 0x8b2004c05f0016 0x72c4b0820510d2 0x17c27e80510066 0x25842c480090882) (w 0x2c004800f01ba 0x14614c85888013 0x1c1a004c10b0011 0x12d42b880970202))) (q (q (w 0xa449b801511ee 0x2f42474029802a 0xa4030838d01f6 0x2400084fd11de) (w 0x6cc049804680c3 0x1424331802b012e 0x24dc0148b5309fe 0x54000806100a2)) (q (w 0x261a280090016 0x1c74395846f00ad 0x243d4805f0ae2 0x19421e4029802a) (w 0xe34220803307ae 0x814028827d024a 0xf52019c00b0532 0xd4c06082df092e)))) (q (q (q (w 0x11e39687db08ea 0xad42cb82770ca1 0xe243128047056e 0xcc36b89f1012e) (w 0x12f400f84bb136a 0xfbc02f85710e56 0x245f487a90052 0x27a004c345002a)) (q (w 0x33c00d80ef0046 0x209400c80eb039a 0x148c32d82b30ae6 0x15d4378802d0a4a) (w 0x30a00dc51308de 0x196c07f8019053a 0xb423785250a46 0x13c25140198a26))) (q (q (w 0x176425885090a8a 0xce42c286cf04e6 0x6c37080190dfe 0x1c3423785750de2) (w 0x148c289865b094e 0x57453140198a4a 0x26240df803b0c1a 0x6e29285230786)) (q (w 0x5443788025005d 0xc8402d85751026 0x2425380150002 0x1e42a3801a8047) (w 0x1bfc4df81bf039a 0x196c25b82b30046 0x6429285230a26 0x400a800b0012))))))) (q (q (q (q (q (q (w 0x262408b86ba8037 0x96190884a8047 0x12942cc80df05b9 0x151c0d8804f044a) (w 0x8c0df850b0a12 0x196c01286ff137e 0x8e29285230a26 0x1b82012c0d10d75)) (q (w 0x5400c801b0046 0x6600080090016 0x2a5c00e83530289 0x11d42c286cf136a) (w 0x196c15986790fb6 0x176401581128037 0x26d41dd86cf03de 0x166c3288585056a))) (q (q (w 0x196c386846f08f6 0x21640128326803b 0x299406981148047 0x15cc05e802309fa) (w 0x314400d86e1003a 0x2c00a80010032 0x24d200cc009094e 0x257400780dd1482)) (q (w 0x13c14b84a48047 0x6e402787e2804b 0x149429189710962 0xa625a85930b2a) (w 0x6fc07587a90049 0xa428585090a8a 0x6400a85250a46 0xb61dd86508053)))) (q (q (q (w 0xd4c5e8403388e6 0xae01585970077 0x26d43db8475067a 0xadc15a8026808f) (w 0x1edc023859b15d2 0x15cc0118033136a 0xce004800b002a 0x41a023c0290032)) (q (w 0x8dc03d84071396 0x27c401d404f8d92 0x15cc05e804f0077 0x165c23a847308c6) (w 0xad402a404f936a 0x194457486c9056e 0x1e9402786790b36 0x118c08a8740809f))) (q (q (w 0x165c23a84730076 0xee4da8573017a 0xadc15a83bb004d 0x9e2cd865115d2) (w 0x26d402787a90076 0x2c00a85730046 0x11c01480190012 0x2400585848033)) (q (w 0x3744b089348047 0x15d437b809d001e 0x64005851d0ae6 0x12ba007c0150012) (w 0x23420340298182 0xb401a403b88c6 0xec294859b056e 0x1f6405e86e1060a))))) (q (q (q (q (w 0x1b3c00e801b097a 0x6e2b987a90e22 0x9431583c318e5 0xe401e81ef0326) (w 0x1b5425e87d9003e 0x11cc4da85750f52 0x11cc23a802b08ea 0xfbc01389b50f52)) (q (w 0x6c3d489b50066 0x64011800b001e 0x2600080150012 0x4a407082c5121d) (w 0x36c25884fd0b8a 0x2afc03288430276 0xd142bb82990e26 0x2e00480110002))) (q (q (w 0xe00482990005 0xa6462c80710271 0x9aa007c5c509fa 0xa6405181270196) (w 0x2c220800e802b 0x44076876e801f 0x1c4401880168033 0x218455b80810032)) (q (w 0x443868465104a 0x12a00cc6e10cb6 0x1643b780150e92 0xd64151804d12e6) (w 0x5614c8205014a 0x3bc01f854b14f5 0x7342fe84ed0a12 0x74c02283bd08d6)))) (q (q (q (w 0xa9400a8711023a 0x83c151804d0b5a 0xa6410280a506b2 0x4400781c30cb6) (w 0x6400080090016 0x81400086e1001e 0x42007c0090016 0x5600780090886)) (q (w 0x12c427e804b026d 0xf5c03288430276 0x2400580150532 0x21c25d400f801e) (w 0x661218010802b 0x2400880010886 0x204036401b801e 0x7fc5638ab700ee))) (q (q (w 0xbcc1eb87770386 0x4cc00b401d87aa 0x1bcc2328ab70102 0x6743db801d0af6) (w 0xabc0678004802f 0x8d4523886f1582 0x135c0a8812f0d6e 0x15ec3778b6b00b6)) (q (w 0x70c253852d0022 0x440ce812d0eee 0x118c08440058012 0x144c15280b90b5a) (w 0x542bd85f70c5e 0x19c0f7818d0976 0x140e18189023a 0x138c2c8801707de)))))) (q (q (q (q (q (w 0xf5c3db812d0eee 0x441ea82f3033a 0x2400883470012 0x83c000801b0032) (w 0x1600780090016 0x4400280030485 0x110c007c0010012 0x2aa00ac0090022)) (q (w 0xc2bd86f308ca 0x240088015000a 0xc7c3a44003801e 0xc19f80430b02) (w 0xe00280090016 0x29fa002c4670235 0xa3c42a81310092 0xbcc18083f30426))) (q (q (w 0x1dac232806b05f2 0x1c743bb83d707aa 0x241c2bb84430cc6 0x2402080110002) (w 0x241a005c4b70006 0x3e00480110002 0x40417c80930d85 0xf5c383806b07aa)) (q (w 0x15dc22186630eee 0x104008800b001e 0xe1a005c0030012 0xf542ec812d05e6) (w 0x15dc221872b0ed6 0x4400787b700ba 0x2c00180090082 0x1bfc18480fe8017)))) (q (q (q (w 0xbc11a84d7055e 0xc1456984c902a2 0x14b40088465158e 0xd6c439400f894e) (w 0x14b43bc84a70132 0x28b41ae8872802b 0x1de400a82a516de 0x15ec378800f0e1a)) (q (w 0x14b43d280110dc2 0x1764003400f894e 0xf5455f812d05e6 0x1e00880410886) (w 0x84563400f801e 0xb5416b810c802b 0x9dc14485530946 0xa425d40178226))) (q (q (w 0x208c01f85490a96 0x188c00a8017006e 0x4746328421019a 0x85200ac5d90026) (w 0x20c16a82d702e6 0x9dc05084a50aaa 0x1142358005039a 0x4742ec80150386)) (q (w 0x12bc31380c0800b 0x15242a581e10976 0x129417081c30562 0x111c03b8a970522) (w 0x4c002811d0246 0x1637087110bb2 0x142ec84430019 0x10400887a5001e))))) (q (q (q (w 0xc00480010016 0x2e4838010800b 0x360a88169005d 0xc1456380a70e19) (w 0x44005800d15a6 0x1400080030012 0x2400180068017 0x90a005c00b000f)) (q (w 0x1ec25e8151118a 0x442328ab70062 0x6f2006c7110cb6 0x82414484bd02a2) (w 0x144c029400f8582 0x561b589b512c2 0x3c07c835901e5 0x241c12180150226))) (q (q (w 0x1764009800d0e1a 0x2c008865b0e22 0x240018041000a 0x15ec06c400d8002) (w 0x127c0e1896f08d6 0x48c2238a970522 0x1040088591001a 0xc00282310012)) (w 0x1c000800b0e22 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z527 76)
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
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
  have good : Claims4 f s2107574 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1215 u96 96) u120 120),(R Z2219 u123 123),Z3491⟩,⟨Z490,(R Z1479 u125 125),Z2421,Z3977⟩,⟨(R u7 Z695 7),(R (R (R Z1743 u66 66) u97 97) u114 114),(R u56 Z2756 56),Z4103⟩,⟨Z986,(R u70 Z1940 70),(R u126 Z3199 126),Z986⟩⟩,⟨⟨(R u6 Z261 6),Z1307,(R u61 Z2279 61),Z3641⟩,⟨(R u76 Z568 76),(R u126 Z1526 126),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3998⟩,⟨(R u48 (R u32 Z749 32) 48),Z1780,(R u56 Z2813 56),Z4131⟩,⟨(R u81 Z1037 81),(R u7 Z1978 7),Z3247,(R u81 Z1037 81)⟩⟩,⟨⟨(R u71 Z303 71),Z1354,Z2329,Z3854⟩,⟨Z610,Z1573,Z2626,Z4042⟩,⟨(R u50 Z860 50),Z1839,(R Z2856 u120 120),(R u50 Z860 50)⟩,⟨(R u70 Z1091 70),(R u56 (R u48 Z2025 48) 56),Z3327,(R u70 Z1091 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1416,(R Z2377 u112 112),Z3927⟩,⟨(R Z656 u142 142),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R (R Z2699 u114 114) u120 120),Z4066⟩,⟨(R u81 Z926 81),Z1886,Z3095,(R u81 Z926 81)⟩,⟨(R u71 Z1144 71),Z2150,Z3390,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z1255 121),Z2251,Z3500⟩,⟨(R u76 Z506 76),(R u32 Z1483 32),Z2427,Z3984⟩,⟨(R Z709 u143 143),Z1751,(R u56 (R u50 Z2765 50) 56),Z4110⟩,⟨Z998,(R u70 Z1949 70),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z998⟩⟩,⟨⟨(R u70 Z272 70),(R Z1318 u122 122),Z2306,Z3649⟩,⟨(R u76 Z575 76),(R u32 Z1536 32),(R u121 (R u81 Z2529 81) 121),Z4006⟩,⟨(R u81 (R u65 Z824 65) 81),(R (R Z1798 u67 67) u97 97),Z2824,Z4139⟩,⟨Z1045,(R u71 Z1994 71),(R (R Z3260 u123 123) u125 125),Z1045⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z1370 u123 123),Z2334,Z3868⟩,⟨(R (R Z628 u69 69) u73 73),Z1579,(R Z2641 u123 123),Z4048⟩,⟨(R u81 Z873 81),Z1846,(R u56 Z2869 56),(R u81 Z873 81)⟩,⟨(R u70 Z1100 70),(R u121 Z2093 121),Z3353,(R u70 Z1100 70)⟩⟩,⟨⟨Z431,Z1428,(R u48 Z2385 48),Z3940⟩,⟨(R u70 Z668 70),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2730,Z4072⟩,⟨Z933,(R (R Z1904 u69 69) u97 97),(R (R Z3100 u122 122) u123 123),Z933⟩,⟨(R u71 Z1152 71),(R Z2167 u122 122),Z3417,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1286,(R u76 Z2258 76),Z3519⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1493 32),(R Z2432 u112 112),Z3988⟩,⟨(R u71 Z723 71),Z1758,(R (R Z2802 u114 114) u120 120),Z4117⟩,⟨Z1002,Z1958,Z3211,Z1002⟩⟩,⟨⟨(R u70 Z279 70),Z1322,Z2315,Z3668⟩,⟨(R u76 Z579 76),(R u32 Z1540 32),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4014⟩,⟨(R u81 (R u65 Z832 65) 81),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2845,Z4159⟩,⟨(R u6 Z1060 6),(R u71 Z2002 71),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1374 u123 123),(R Z2354 u62 62),Z3905⟩,⟨(R u6 Z635 6),(R u32 Z1589 32),(R Z2646 u123 123),Z4053⟩,⟨Z898,Z1850,(R (R (R u56 Z2883 56) u64 64) u184 184),Z898⟩,⟨Z1110,Z2117,Z3376,Z1110⟩⟩,⟨⟨(R u76 Z459 76),Z1457,(R u48 Z2389 48),Z3951⟩,⟨(R u70 Z676 70),(R u50 Z1699 50),Z2742,Z4079⟩,⟨Z942,(R u6 Z1920 6),(R u61 (R u57 Z3116 57) 61),Z942⟩,⟨Z1158,Z2188,Z3425,Z1158⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z1295 u28 28) u58 58) u154 154),(R u76 Z2265 76),Z3611⟩,⟨(R u76 Z561 76),(R u126 Z1514 126),(R u48 Z2444 48),Z3994⟩,⟨(R u71 Z730 71),Z1769,(R u56 Z2809 56),Z4123⟩,⟨(R (R Z1027 u5 5) u17 17),(R u7 Z1971 7),Z3231,(R (R Z1027 u5 5) u17 17)⟩⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),(R Z2325 u125 125),Z3756⟩,⟨(R Z601 u5 5),Z1552,Z2613,Z4036⟩,⟨(R u81 Z840 81),Z1831,Z2850,(R u81 Z840 81)⟩,⟨(R u6 Z1074 6),Z2011,Z3320,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u76 Z1409 76),(R u126 Z2363 126),Z3915⟩,⟨(R u6 Z648 6),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2693,Z4060⟩,⟨Z916,(R Z1875 u5 5),(R u121 Z2943 121),Z916⟩,⟨(R u7 Z1120 7),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3384,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z1468,Z2399,Z3961⟩,⟨Z686,(R u50 Z1710 50),(R Z2751 u125 125),Z4085⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u6 Z1925 6),(R u61 (R u57 Z3123 57) 61),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1174 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3445,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u121 Z1246 121),(R Z2220 u123 123),Z3495⟩,⟨Z493,(R Z1480 u125 125),Z2422,Z3981⟩,⟨(R u7 Z703 7),(R (R (R Z1744 u66 66) u97 97) u114 114),(R u56 Z2757 56),Z4104⟩,⟨Z992,(R u70 Z1941 70),(R u126 Z3200 126),Z992⟩⟩,⟨⟨(R u6 Z263 6),Z1309,(R (R Z2298 u41 41) u173 173),Z3642⟩,⟨(R u76 Z569 76),(R Z1528 u96 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4003⟩,⟨(R u48 (R u32 Z755 32) 48),Z1789,(R u56 Z2814 56),Z4134⟩,⟨Z1039,(R u71 Z1988 71),Z3257,Z1039⟩⟩,⟨⟨(R u71 Z311 71),Z1356,(R u48 Z2330 48),Z3865⟩,⟨Z616,Z1575,Z2627,Z4043⟩,⟨(R u50 Z863 50),Z1841,(R Z2857 u120 120),(R u50 Z863 50)⟩,⟨(R u70 Z1093 70),(R u56 (R u48 Z2028 48) 56),Z3328,(R u70 Z1093 70)⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u76 Z1417 76),Z2382,Z3929⟩,⟨(R u70 Z661 70),(R u1 Z1644 1),Z2700,Z4067⟩,⟨(R u81 Z928 81),Z1892,Z3096,(R u81 Z928 81)⟩,⟨(R u71 Z1146 71),Z2161,Z3412,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 (R u81 Z1257 81) 121),Z2252,Z3501⟩,⟨(R u76 Z507 76),(R u32 Z1484 32),(R Z2429 u112 112),Z3985⟩,⟨(R u71 Z717 71),Z1752,(R u56 (R u50 Z2766 50) 56),Z4112⟩,⟨Z999,(R u70 Z1950 70),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z999⟩⟩,⟨⟨(R u70 Z273 70),(R Z1319 u122 122),Z2307,Z3651⟩,⟨(R u76 Z576 76),(R u32 Z1537 32),(R u121 (R u81 Z2532 81) 121),Z4009⟩,⟨(R u81 (R u65 Z826 65) 81),Z1799,Z2832,Z4153⟩,⟨(R u81 Z1048 81),(R u71 Z1997 71),(R Z3261 u125 125),(R u81 Z1048 81)⟩⟩,⟨⟨Z315,(R Z1371 u123 123),Z2336,Z3870⟩,⟨(R (R Z631 u69 69) u73 73),(R Z1581 u96 96),(R Z2642 u123 123),Z4049⟩,⟨(R u81 Z876 81),Z1847,(R u56 Z2875 56),(R u81 Z876 81)⟩,⟨(R u70 Z1102 70),(R u121 Z2096 121),Z3372,(R u70 Z1102 70)⟩⟩,⟨⟨Z440,(R u61 Z1444 61),(R u48 Z2386 48),Z3945⟩,⟨(R u70 Z670 70),Z1693,Z2732,Z4074⟩,⟨(R u81 Z935 81),Z1905,(R (R Z3101 u122 122) u123 123),(R u81 Z935 81)⟩,⟨(R u71 Z1153 71),(R Z2168 u122 122),Z3420,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R u76 Z2259 76),Z3521⟩,⟨(R u76 Z555 76),(R Z1506 u62 62),(R Z2433 u112 112),Z3991⟩,⟨(R u71 Z726 71),Z1760,Z2806,Z4118⟩,⟨Z1003,(R u7 Z1965 7),(R u61 Z3225 61),Z1003⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1339,Z2317,Z3670⟩,⟨Z580,(R u32 Z1541 32),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4032⟩,⟨(R u81 (R u65 Z834 65) 81),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2846,Z4161⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z3317,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1403,Z2360,Z3907⟩,⟨(R u6 Z638 6),(R u32 Z1590 32),Z2681,Z4054⟩,⟨Z903,Z1851,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z903⟩,⟨(R u7 Z1113 7),Z2135,Z3378,(R u7 Z1113 7)⟩⟩,⟨⟨(R u76 Z460 76),Z1460,(R u48 Z2390 48),Z3955⟩,⟨(R u70 Z677 70),(R u50 Z1701 50),(R Z2747 u125 125),Z4080⟩,⟨(R Z949 u67 67),(R u6 Z1921 6),(R u61 (R u57 Z3117 57) 61),(R Z949 u67 67)⟩,⟨Z1163,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3427,Z1163⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z1298,(R u76 Z2269 76),Z3613⟩,⟨(R u76 Z562 76),(R u126 Z1516 126),(R u48 Z2450 48),Z3995⟩,⟨(R u71 Z732 71),Z1772,(R u56 Z2810 56),Z4126⟩,⟨Z1032,(R u7 Z1973 7),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1032⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1347 u28 28) u59 59) u155 155),(R Z2326 u125 125),Z3823⟩,⟨(R Z602 u5 5),Z1560,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4037⟩,⟨Z845,Z1833,(R Z2853 u120 120),Z845⟩,⟨(R u6 Z1076 6),(R u56 (R u48 Z2019 48) 56),Z3321,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1410,(R u126 Z2365 126),Z3917⟩,⟨(R u6 Z650 6),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R (R Z2694 u114 114) u120 120),Z4062⟩,⟨(R Z919 u17 17),(R Z1876 u5 5),(R u121 Z2944 121),(R Z919 u17 17)⟩,⟨(R u7 Z1127 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3385,(R u7 Z1127 7)⟩⟩,⟨⟨Z474,(R Z1476 u125 125),Z2401,Z3967⟩,⟨(R u7 Z688 7),Z1715,(R Z2752 u125 125),Z4087⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R Z1926 u166 166),(R u61 (R u57 Z3124 57) 61),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2205,Z3446,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z1249 121),(R Z2221 u123 123),Z3496⟩,⟨(R Z495 u12 12),Z1481,Z2424,Z3982⟩,⟨(R u7 Z704 7),Z1746,(R u50 Z2759 50),Z4107⟩,⟨Z993,(R u70 Z1944 70),(R u126 Z3204 126),Z993⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1312,Z2303,Z3644⟩,⟨(R u76 Z573 76),Z1534,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z4004⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1794 u67 67) u97 97),(R u56 Z2815 56),Z4135⟩,⟨(R u81 Z1041 81),(R u71 Z1991 71),(R (R Z3258 u123 123) u125 125),(R u81 Z1041 81)⟩⟩,⟨⟨(R u71 Z312 71),Z1360,(R u48 Z2331 48),Z3866⟩,⟨Z622,Z1576,Z2630,Z4045⟩,⟨(R Z866 u17 17),Z1842,(R u56 Z2862 56),(R Z866 u17 17)⟩,⟨(R u70 Z1095 70),(R (R Z2061 u112 112) u120 120),Z3351,(R u70 Z1095 70)⟩⟩,⟨⟨Z421,(R u76 Z1421 76),(R u48 Z2383 48),Z3933⟩,⟨(R u70 Z664 70),(R u1 Z1647 1),(R (R Z2723 u49 49) u181 181),Z4068⟩,⟨Z929,(R (R Z1900 u69 69) u97 97),Z3098,Z929⟩,⟨(R u71 Z1148 71),(R Z2164 u122 122),Z3413,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 (R u81 Z1260 81) 121),(R u76 Z2253 76),Z3505⟩,⟨(R u76 Z510 76),Z1487,(R Z2430 u112 112),Z3986⟩,⟨(R u71 Z720 71),Z1754,(R u126 Z2787 126),Z4113⟩,⟨Z1000,(R u70 Z1951 70),(R u126 (R Z3208 u125 125) 126),Z1000⟩⟩,⟨⟨(R u70 Z277 70),(R Z1320 u122 122),Z2309,Z3661⟩,⟨(R u76 Z577 76),(R u32 Z1538 32),(R u50 Z2560 50),Z4010⟩,⟨(R u81 (R u65 Z828 65) 81),Z1800,Z2843,Z4155⟩,⟨(R Z1054 u69 69),(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125),(R Z1054 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1372 u123 123),(R u48 Z2340 48),Z3871⟩,⟨(R (R Z632 u69 69) u73 73),(R Z1584 u96 96),(R Z2644 u123 123),Z4051⟩,⟨Z882,Z1848,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z882⟩,⟨(R u70 Z1103 70),(R u121 Z2102 121),Z3373,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z442 u12 12),(R (R Z1449 u25 25) u157 157),(R u48 Z2387 48),Z3947⟩,⟨(R u70 Z673 70),(R u50 Z1696 50),Z2736,Z4076⟩,⟨(R u81 Z937 81),(R u6 Z1912 6),(R (R Z3102 u122 122) u123 123),(R u81 Z937 81)⟩,⟨(R u71 Z1155 71),(R Z2169 u122 122),Z3422,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),Z2263,Z3524⟩,⟨(R u76 Z556 76),Z1512,(R u48 Z2437 48),Z3992⟩,⟨(R u71 Z727 71),Z1763,(R u56 Z2807 56),Z4120⟩,⟨Z1004,(R u7 Z1967 7),(R u61 Z3226 61),Z1004⟩⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),Z2320,Z3746⟩,⟨Z581,(R u32 Z1543 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4033⟩,⟨(R u81 (R u65 Z835 65) 81),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2847,Z4166⟩,⟨(R u6 Z1069 6),(R u71 Z2004 71),Z3318,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u76 Z1404 76),(R u126 Z2361 126),Z3909⟩,⟨(R u6 Z644 6),(R u32 Z1595 32),Z2682,Z4057⟩,⟨Z905,Z1852,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z905⟩,⟨(R u7 Z1116 7),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3380,(R u7 Z1116 7)⟩⟩,⟨⟨(R u76 Z463 76),Z1462,(R u48 Z2392 48),Z3957⟩,⟨(R u70 Z679 70),(R u50 Z1705 50),(R Z2748 u125 125),Z4081⟩,⟨Z951,(R u6 Z1923 6),(R u61 (R u57 Z3118 57) 61),Z951⟩,⟨(R u56 Z1170 56),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3441,(R u56 Z1170 56)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1301,(R Z2270 u112 112),Z3632⟩,⟨(R u76 Z563 76),(R u126 Z1517 126),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3996⟩,⟨Z735,Z1777,(R u56 Z2811 56),Z4127⟩,⟨Z1034,(R u7 Z1976 7),Z3245,Z1034⟩⟩,⟨⟨(R u71 Z301 71),Z1351,(R Z2327 u125 125),Z3824⟩,⟨(R Z604 u5 5),Z1571,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4038⟩,⟨Z856,Z1834,(R Z2854 u120 120),Z856⟩,⟨(R u6 Z1077 6),(R u48 Z2022 48),Z3322,(R u6 Z1077 6)⟩⟩,⟨⟨(R u1 Z370 1),(R u76 Z1411 76),(R u126 Z2372 126),Z3919⟩,⟨(R u6 Z651 6),(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R Z2695 u114 114) u120 120),Z4063⟩,⟨(R Z921 u17 17),Z1880,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z921 u17 17)⟩,⟨(R u7 Z1129 7),Z2147,Z3386,(R u7 Z1129 7)⟩⟩,⟨⟨Z486,(R Z1477 u125 125),Z2419,Z3969⟩,⟨(R u7 Z691 7),Z1730,Z2753,Z4089⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u70 Z1935 70),(R (R u61 Z3129 61) u62 62),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2214,Z3488,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 (R u81 Z1251 81) 121),(R Z2222 u123 123),Z3498⟩,⟨(R Z496 u12 12),(R u32 Z1482 32),Z2425,Z3983⟩,⟨(R u7 Z706 7),Z1748,(R u50 Z2760 50),Z4108⟩,⟨Z995,(R u70 Z1947 70),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z995⟩⟩,⟨⟨(R u70 Z271 70),(R Z1317 u122 122),Z2304,Z3645⟩,⟨(R u76 Z574 76),(R u32 Z1535 32),(R u121 Z2525 121),Z4005⟩,⟨(R u81 (R u65 Z821 65) 81),(R (R Z1795 u67 67) u97 97),Z2819,Z4137⟩,⟨(R u81 Z1043 81),(R u71 Z1993 71),(R (R Z3259 u123 123) u125 125),(R u81 Z1043 81)⟩⟩,⟨⟨(R u71 Z313 71),Z1365,(R u48 Z2333 48),Z3867⟩,⟨(R (R Z627 u69 69) u73 73),Z1578,Z2639,Z4047⟩,⟨(R u81 Z872 81),Z1844,(R u56 Z2863 56),(R u81 Z872 81)⟩,⟨(R u70 Z1097 70),(R (R Z2062 u112 112) u120 120),Z3352,(R u70 Z1097 70)⟩⟩,⟨⟨Z428,(R Z1423 u96 96),(R u48 Z2384 48),Z3937⟩,⟨(R u70 Z667 70),(R u1 Z1653 1),Z2729,Z4071⟩,⟨Z931,(R (R Z1901 u69 69) u97 97),(R (R Z3099 u122 122) u123 123),Z931⟩,⟨(R u71 Z1150 71),(R Z2166 u122 122),Z3415,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1269,Z2257,Z3517⟩,⟨Z519,(R u32 Z1492 32),(R Z2431 u112 112),Z3987⟩,⟨(R u71 Z721 71),Z1757,(R u126 Z2788 126),Z4114⟩,⟨Z1001,Z1952,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z1001⟩⟩,⟨⟨(R u70 Z278 70),(R Z1321 u122 122),Z2313,Z3663⟩,⟨(R u76 Z578 76),(R u32 Z1539 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4013⟩,⟨(R u81 (R u65 Z830 65) 81),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2844,Z4157⟩,⟨Z1057,(R u71 Z2000 71),(R u126 Z3291 126),Z1057⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1373 u123 123),(R u48 Z2342 48),Z3900⟩,⟨Z633,(R Z1585 u96 96),(R Z2645 u123 123),Z4052⟩,⟨(R (R Z897 u66 66) u114 114),Z1849,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R (R Z897 u66 66) u114 114)⟩,⟨Z1105,(R (R Z2112 u73 73) u97 97),Z3375,Z1105⟩⟩,⟨⟨(R Z443 u12 12),Z1456,(R u48 Z2388 48),Z3949⟩,⟨(R u70 Z674 70),Z1698,Z2738,Z4078⟩,⟨(R u81 Z939 81),(R u6 Z1918 6),(R Z3103 u123 123),(R u81 Z939 81)⟩,⟨(R u71 Z1156 71),Z2170,Z3424,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u76 Z2264 76),Z3602⟩,⟨(R u76 Z557 76),Z1513,(R u48 Z2439 48),Z3993⟩,⟨(R u71 Z729 71),Z1768,(R u56 Z2808 56),Z4122⟩,⟨(R (R Z1025 u5 5) u17 17),(R u7 Z1968 7),(R u61 Z3227 61),(R (R Z1025 u5 5) u17 17)⟩⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),(R Z2323 u125 125),Z3749⟩,⟨Z583,(R u32 Z1544 32),Z2594,Z4034⟩,⟨(R u81 (R u65 Z837 65) 81),Z1828,Z2849,(R u81 (R u65 Z837 65) 81)⟩,⟨(R u6 Z1073 6),Z2005,Z3319,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1405,Z2362,Z3911⟩,⟨(R u6 Z647 6),(R u32 Z1601 32),Z2683,Z4058⟩,⟨Z907,(R Z1874 u5 5),(R u121 Z2942 121),Z907⟩,⟨(R u7 Z1118 7),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3382,(R u7 Z1118 7)⟩⟩,⟨⟨Z466,Z1466,Z2393,Z3959⟩,⟨Z682,(R u50 Z1707 50),(R Z2750 u125 125),Z4084⟩,⟨Z952,(R u6 Z1924 6),(R u61 (R u57 Z3122 57) 61),Z952⟩,⟨(R u56 (R u32 Z1172 32) 56),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3443,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z1306,Z2276,Z3633⟩,⟨(R u76 Z567 76),(R u126 Z1525 126),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3997⟩,⟨Z739,Z1778,(R u56 Z2812 56),Z4129⟩,⟨(R u81 Z1035 81),(R u7 Z1977 7),Z3246,(R u81 Z1035 81)⟩⟩,⟨⟨(R u71 Z302 71),Z1353,(R Z2328 u125 125),Z3825⟩,⟨Z609,Z1572,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4039⟩,⟨(R u50 Z858 50),Z1835,(R Z2855 u120 120),(R u50 Z858 50)⟩,⟨(R u70 Z1089 70),(R u56 Z2023 56),Z3323,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z373 1),(R u76 Z1415 76),(R u126 Z2374 126),Z3921⟩,⟨(R u6 Z653 6),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R (R Z2696 u114 114) u120 120),Z4065⟩,⟨(R u81 Z925 81),Z1881,Z3052,(R u81 Z925 81)⟩,⟨(R u7 Z1130 7),Z2148,Z3388,(R u7 Z1130 7)⟩⟩,⟨⟨Z487,(R Z1478 u125 125),Z2420,Z3973⟩,⟨(R u7 Z694 7),(R (R (R Z1742 u66 66) u97 97) u114 114),(R u56 (R u50 Z2754 50) 56),Z4102⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u70 Z1938 70),(R u126 Z3198 126),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z2217 u123 123),Z3489,(R (R Z1213 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
